/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.FaceSum
import Canon.Lemmas.SimplicialComplex.Flip
import Canon.Lemmas.SimplicialComplex.OrientedFaces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Splitting a state sum along a flip

The state sum `StateSum.faceSum` of a complex and that of its flip are sums over labels
and states of the same kind; the two complexes share all simplices but a few.  This file splits
both sums into the sum over the labels and states of the shared simplices and a sum over the
remaining ones, so that the state sums are compared by comparing these local sums
(`StateSum.faceSum_flip_eq_mul`).

* `StateSum.glue`, `StateSum.sum_split`: a sum over functions on a type that is the disjoint
  union of two parts, and the abstract form of the splitting.
* `PreAbstractSimplicialComplex.OrdEdge.incl` and its analogues: the ordered simplices of a
  subcomplex.
* `PreAbstractSimplicialComplex.bijective_elim_of_flip_left` and `…_right`: for a flip whose
  two simplices are the values of an injective map `u` on complementary sets of indices (a flip
  in standard position), the simplices that are not shared are listed by sets of indices.
-/

open PreAbstractSimplicialComplex

namespace StateSum

/-! ### Gluing functions along a decomposition of the index type -/

section Glue

variable {A Ac Ao X : Type*} {ι : Ac → A} {o : Ao → A}

/-- The function on `A` that is `fc` on the image of `ι` and `fo` on the image of `o`, when the
two maps together are a bijection from the disjoint union onto `A`. -/
noncomputable def glue (ι : Ac → A) (o : Ao → A) (h : Function.Bijective (Sum.elim ι o))
    (fc : Ac → X) (fo : Ao → X) : A → X :=
  Sum.elim fc fo ∘ (Equiv.ofBijective _ h).symm

theorem glue_apply_left (h : Function.Bijective (Sum.elim ι o)) (fc : Ac → X) (fo : Ao → X)
    (a : Ac) : glue ι o h fc fo (ι a) = fc a := by
  have h1 : (Equiv.ofBijective _ h).symm (ι a) = Sum.inl a := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp [glue, h1]

theorem glue_apply_right (h : Function.Bijective (Sum.elim ι o)) (fc : Ac → X) (fo : Ao → X)
    (a : Ao) : glue ι o h fc fo (o a) = fo a := by
  have h1 : (Equiv.ofBijective _ h).symm (o a) = Sum.inr a := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp [glue, h1]

theorem glue_comp_left (h : Function.Bijective (Sum.elim ι o)) (fc : Ac → X) (fo : Ao → X) :
    glue ι o h fc fo ∘ ι = fc :=
  funext (glue_apply_left h fc fo)

/-- A sum over all functions on `A` is a double sum over the functions on the two parts. -/
theorem sum_glue {M : Type*} [AddCommMonoid M] [Fintype (A → X)] [Fintype (Ac → X)]
    [Fintype (Ao → X)] (h : Function.Bijective (Sum.elim ι o)) (F : (A → X) → M) :
    ∑ f, F f = ∑ fc : Ac → X, ∑ fo : Ao → X, F (glue ι o h fc fo) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow Ac Ao X).symm.trans
    (Equiv.arrowCongr (Equiv.ofBijective _ h) (Equiv.refl X))) _ _ fun _ => rfl).symm

/-- A product over `A` is the product of the products over the two parts. -/
theorem prod_glue {M : Type*} [CommMonoid M] [Fintype A] [Fintype Ac] [Fintype Ao]
    (h : Function.Bijective (Sum.elim ι o)) (G : A → M) :
    ∏ a, G a = (∏ a, G (ι a)) * ∏ a, G (o a) := by
  exact ((Fintype.prod_equiv (Equiv.ofBijective _ h) (fun x => G (Sum.elim ι o x)) G
    fun _ => rfl).symm).trans (Fintype.prod_sum_type _)

end Glue

/-! ### Sums over tuples -/

section Tuples

variable {X M : Type*} [Fintype X] [AddCommMonoid M]

theorem sum_fin_zero_arrow (F : (Fin 0 → X) → M) : ∑ f, F f = F ![] := by
  rw [Fintype.sum_unique]
  exact congrArg F (Subsingleton.elim _ _)

theorem sum_fin_succ_arrow {n : ℕ} (F : (Fin (n + 1) → X) → M) :
    ∑ f, F f = ∑ x, ∑ g : Fin n → X, F (Matrix.vecCons x g) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => X) _ _ fun _ => rfl).symm

end Tuples

/-! ### The abstract splitting of a state sum -/

section Abstract

variable {k : Type*} [CommSemiring k] {J I₀ : Type*}
  {E T Θ Ec Eo Tc To Θc Θo : Type*}
  [Fintype E] [Fintype Ec] [Fintype Eo] [Fintype Θ] [Fintype Θc] [Fintype Θo]
  [Fintype T] [Fintype Tc] [Fintype To]
  [Fintype (E → J)] [Fintype (Ec → J)] [Fintype (Eo → J)]
  [Fintype (T → I₀)] [Fintype (Tc → I₀)] [Fintype (To → I₀)]
  {ιE : Ec → E} {oE : Eo → E} {ιT : Tc → T} {oT : To → T} {ιΘ : Θc → Θ} {oΘ : Θo → Θ}

/-- A state sum splits along a decomposition of the edges, triangles and tetrahedra into a
common part and a rest, when the weights of the common tetrahedra and triangles depend only on
the labels of the common edges and the states of the common triangles: it is the sum over the
common labels and states of the common weight times a sum over the remaining labels and
states. -/
theorem sum_split (d : E → J → k) (w : Θ → (E → J) → (T → I₀) → k)
    (v : T → (E → J) → (T → I₀) → k)
    (wc : Θc → (Ec → J) → (Tc → I₀) → k) (vc : Tc → (Ec → J) → (Tc → I₀) → k)
    (hE : Function.Bijective (Sum.elim ιE oE)) (hT : Function.Bijective (Sum.elim ιT oT))
    (hΘ : Function.Bijective (Sum.elim ιΘ oΘ))
    (hw : ∀ θ ℓ s, w (ιΘ θ) ℓ s = wc θ (ℓ ∘ ιE) (s ∘ ιT))
    (hv : ∀ t ℓ s, v (ιT t) ℓ s = vc t (ℓ ∘ ιE) (s ∘ ιT)) :
    ∑ ℓ : E → J, (∑ s : T → I₀, (∏ θ, w θ ℓ s) * ∏ t, v t ℓ s) * ∏ e, d e (ℓ e) =
      ∑ ℓc : Ec → J, ∑ sc : Tc → I₀,
        ((∏ θ, wc θ ℓc sc) * ∏ t, vc t ℓc sc) * (∏ e, d (ιE e) (ℓc e)) *
        ∑ ℓo : Eo → J, (∏ e, d (oE e) (ℓo e)) * ∑ so : To → I₀,
          (∏ θ, w (oΘ θ) (glue ιE oE hE ℓc ℓo) (glue ιT oT hT sc so)) *
            ∏ t, v (oT t) (glue ιE oE hE ℓc ℓo) (glue ιT oT hT sc so) := by
  rw [sum_glue hE]
  refine Finset.sum_congr rfl fun ℓc _ => ?_
  simp only [sum_glue hT, prod_glue hΘ, prod_glue hT, prod_glue hE, hw, hv, glue_comp_left,
    glue_apply_left, glue_apply_right, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sc _ => Finset.sum_congr rfl fun ℓo _ =>
    Finset.sum_congr rfl fun so _ => ?_
  ring

end Abstract

end StateSum

/-! ### Ordered simplices of a subcomplex -/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [LinearOrder V] {C K : PreAbstractSimplicialComplex V}

/-- An ordered edge of a subcomplex, as an ordered edge of the complex. -/
def OrdEdge.incl (h : C ≤ K) (e : C.OrdEdge) : K.OrdEdge :=
  ⟨e.1, e.2.1, h e.2.2⟩

/-- An ordered triangle of a subcomplex, as an ordered triangle of the complex. -/
def OrdTriangle.incl (h : C ≤ K) (t : C.OrdTriangle) : K.OrdTriangle :=
  ⟨t.1, t.2.1, t.2.2.1, h t.2.2.2⟩

/-- An ordered tetrahedron of a subcomplex, as an ordered tetrahedron of the complex. -/
def OrdTetrahedron.incl (h : C ≤ K) (σ : C.OrdTetrahedron) : K.OrdTetrahedron :=
  ⟨σ.1, σ.2.1, σ.2.2.1, σ.2.2.2.1, h σ.2.2.2.2⟩

theorem OrdEdge.incl_injective (h : C ≤ K) : Function.Injective (OrdEdge.incl h) :=
  fun a b hab => Subtype.ext (show (OrdEdge.incl h a).1 = (OrdEdge.incl h b).1 from
    congrArg Subtype.val hab)

theorem OrdTriangle.incl_injective (h : C ≤ K) : Function.Injective (OrdTriangle.incl h) :=
  fun a b hab => Subtype.ext (show (OrdTriangle.incl h a).1 = (OrdTriangle.incl h b).1 from
    congrArg Subtype.val hab)

theorem OrdTetrahedron.incl_injective (h : C ≤ K) :
    Function.Injective (OrdTetrahedron.incl h) :=
  fun a b hab => Subtype.ext
    (show (OrdTetrahedron.incl h a).1 = (OrdTetrahedron.incl h b).1 from
      congrArg Subtype.val hab)

/-! ### Ordered simplices on increasing tuples of values of a strictly monotone map -/

section OfIndex

variable {n : ℕ} {u : Fin n → V} {L : PreAbstractSimplicialComplex V}

/-- The ordered edge on two values of a strictly monotone map. -/
def OrdEdge.ofIndex (hu : StrictMono u) (a b : Fin n) (hab : a < b)
    (h : Finset.image u {a, b} ∈ L.faces) : L.OrdEdge :=
  ⟨(u a, u b), hu hab, by rwa [Finset.image_insert, Finset.image_singleton] at h⟩

theorem OrdEdge.verts_eq_image {e : L.OrdEdge} {a b : Fin n} (h : e.1 = (u a, u b)) :
    e.verts = Finset.image u {a, b} := by
  rw [Finset.image_insert, Finset.image_singleton, verts, h]

/-- The ordered triangle on three values of a strictly monotone map. -/
def OrdTriangle.ofIndex (hu : StrictMono u) (a b c : Fin n) (hab : a < b) (hbc : b < c)
    (h : Finset.image u {a, b, c} ∈ L.faces) : L.OrdTriangle :=
  ⟨(u a, u b, u c), hu hab, hu hbc, by
    rwa [Finset.image_insert, Finset.image_insert, Finset.image_singleton] at h⟩

theorem OrdTriangle.verts_eq_image {t : L.OrdTriangle} {a b c : Fin n}
    (h : t.1 = (u a, u b, u c)) : t.verts = Finset.image u {a, b, c} := by
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, verts, h]

/-- The ordered tetrahedron on four values of a strictly monotone map. -/
def OrdTetrahedron.ofIndex (hu : StrictMono u) (a b c d : Fin n) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (h : Finset.image u {a, b, c, d} ∈ L.faces) : L.OrdTetrahedron :=
  ⟨(u a, u b, u c, u d), hu hab, hu hbc, hu hcd, by
    rwa [Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton] at h⟩

theorem OrdTetrahedron.verts_eq_image {σ : L.OrdTetrahedron} {a b c d : Fin n}
    (h : σ.1 = (u a, u b, u c, u d)) : σ.verts = Finset.image u {a, b, c, d} := by
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    verts, h]

end OfIndex

/-! ### Listing the simplices outside a subcomplex -/

section Listing

variable {X Xc Ao : Type*} {F : Set (Finset V)} {verts : X → Finset V} {ι : Xc → X}

omit [LinearOrder V] in
/-- Simplices that are determined by their vertex sets are those with vertex set in a family
`F`, given by an injection `ι`, together with a family `o` that lists each remaining one
once. -/
theorem bijective_elim_of_verts (hv : Function.Injective verts) (hι : Function.Injective ι)
    (hmem : ∀ c, verts (ι c) ∈ F) (hex : ∀ x, verts x ∈ F → ∃ c, ι c = x) (o : Ao → X)
    (ho : Function.Injective o) (hnot : ∀ a, verts (o a) ∉ F)
    (hsurj : ∀ x, verts x ∉ F → ∃ a, verts (o a) = verts x) :
    Function.Bijective (Sum.elim ι o) := by
  constructor
  · rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (hι hab)
    · exact absurd (show verts (o b) ∈ F from (show ι a = o b from hab) ▸ hmem a) (hnot b)
    · exact absurd (show verts (o a) ∈ F from (show o a = ι b from hab) ▸ hmem b) (hnot a)
    · exact congrArg Sum.inr (ho hab)
  · intro x
    by_cases hx : verts x ∈ F
    · obtain ⟨c, hc⟩ := hex x hx
      exact ⟨Sum.inl c, hc⟩
    · obtain ⟨a, ha⟩ := hsurj x hx
      exact ⟨Sum.inr a, hv ha⟩

end Listing

/-! ### A flip in standard position

The vertices of the two simplices `s`, `t` of a flip are the values of an injective map `u` on
two complementary sets `S`, `T` of indices.  The faces that the complex and its flip share
are, among the sets of values of `u`, those that contain neither `s` nor `t`; the faces of the
complex alone are those containing `s`, and the faces of the flip alone those containing `t`. -/

section StandardPosition

variable {n : ℕ} {u : Fin n → V} {S T : Finset (Fin n)}

/-- A set of values of `u` that contains neither `s` nor `t` is a face of the complex and of its
flip. -/
theorem image_mem_inf_flip (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ)
    {A : Finset (Fin n)} (hA : A.Nonempty) (hSA : ¬ S ⊆ A) (hTA : ¬ T ⊆ A) :
    A.image u ∈ (K ⊓ K.flip (S.image u) (T.image u)).faces := by
  have hsub : A.image u ⊆ S.image u ∪ T.image u := by
    rw [← Finset.image_union, hST]
    exact Finset.image_subset_image (Finset.subset_univ A)
  have hS : ¬ S.image u ⊆ A.image u := fun h => hSA ((Finset.image_subset_image_iff hu).1 h)
  have hT : ¬ T.image u ⊆ A.image u := fun h => hTA ((Finset.image_subset_image_iff hu).1 h)
  have hK : A.image u ∈ K := hfl.mem_of_subset_union (hA.image u) hsub hT
  exact ⟨hK, hS, Or.inl hK⟩

/-- A set of values of `u` that contains `s` and not `t` is a face of the complex. -/
theorem image_mem_of_subset (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ)
    {A : Finset (Fin n)} (hSA : S ⊆ A) (hTA : ¬ T ⊆ A) : A.image u ∈ K.faces := by
  have hsub : A.image u ⊆ S.image u ∪ T.image u := by
    rw [← Finset.image_union, hST]
    exact Finset.image_subset_image (Finset.subset_univ A)
  have hT : ¬ T.image u ⊆ A.image u := fun h => hTA ((Finset.image_subset_image_iff hu).1 h)
  exact hfl.mem_of_subset_union (hfl.nonempty_left.mono (Finset.image_subset_image hSA)) hsub hT

/-- A set of values of `u` that contains `s` is not a face of the flip. -/
theorem image_notMem_inf_flip_of_subset_left {A : Finset (Fin n)} (hSA : S ⊆ A) :
    A.image u ∉ (K ⊓ K.flip (S.image u) (T.image u)).faces :=
  fun h => h.2.1 (Finset.image_subset_image hSA)

/-- A set of values of `u` that contains `t` and not `s` is a face of the flip. -/
theorem image_mem_flip_of_subset (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ)
    {A : Finset (Fin n)} (hTA : T ⊆ A) (hSA : ¬ S ⊆ A) :
    A.image u ∈ (K.flip (S.image u) (T.image u)).faces := by
  have hsub : A.image u ⊆ S.image u ∪ T.image u := by
    rw [← Finset.image_union, hST]
    exact Finset.image_subset_image (Finset.subset_univ A)
  have hS : ¬ S.image u ⊆ A.image u := fun h => hSA ((Finset.image_subset_image_iff hu).1 h)
  exact ⟨hS, Or.inr ⟨hfl.nonempty.mono (Finset.image_subset_image hTA), hsub⟩⟩

/-- A set of values of `u` that contains `t` is not a face of the complex. -/
theorem image_notMem_inf_flip_of_subset_right (hfl : K.Flippable (S.image u) (T.image u))
    {A : Finset (Fin n)} (hTA : T ⊆ A) :
    A.image u ∉ (K ⊓ K.flip (S.image u) (T.image u)).faces :=
  fun h => hfl.not_subset_of_mem h.1 (Finset.image_subset_image hTA)

/-- A face of the complex that is not a face of the flip is a set of values of `u` that
contains `s` and not `t`. -/
theorem exists_image_eq_of_mem_of_notMem (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ) {f : Finset V}
    (hf : f ∈ K.faces) (hf' : f ∉ (K ⊓ K.flip (S.image u) (T.image u)).faces) :
    ∃ A : Finset (Fin n), S ⊆ A ∧ ¬ T ⊆ A ∧ A.image u = f := by
  have hs : S.image u ⊆ f := by
    by_contra hs
    exact hf' ⟨hf, hs, Or.inl hf⟩
  have hsub : f ⊆ (Finset.univ : Finset (Fin n)).image u := by
    have h1 := hfl.subset_union_of_mem hf hs
    rwa [← Finset.image_union, hST] at h1
  obtain ⟨A, -, rfl⟩ := Finset.subset_image_iff.1 hsub
  exact ⟨A, (Finset.image_subset_image_iff hu).1 hs,
    fun h => hfl.not_subset_of_mem hf (Finset.image_subset_image h), rfl⟩

/-- A face of the flip that is not a face of the complex is a set of values of `u` that
contains `t` and not `s`. -/
theorem exists_image_eq_of_mem_flip_of_notMem (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ) {f : Finset V}
    (hf : f ∈ (K.flip (S.image u) (T.image u)).faces)
    (hf' : f ∉ (K ⊓ K.flip (S.image u) (T.image u)).faces) :
    ∃ A : Finset (Fin n), T ⊆ A ∧ ¬ S ⊆ A ∧ A.image u = f := by
  have hK : f ∉ K.faces := fun h => hf' ⟨h, hf⟩
  obtain ⟨hs, h | ⟨hne, hsub⟩⟩ := hf
  · exact absurd h hK
  · have ht : T.image u ⊆ f := by
      by_contra ht
      exact hK (hfl.mem_of_subset_union hne hsub ht)
    rw [← Finset.image_union, hST] at hsub
    obtain ⟨A, -, rfl⟩ := Finset.subset_image_iff.1 hsub
    exact ⟨A, (Finset.image_subset_image_iff hu).1 ht,
      fun h => hs (Finset.image_subset_image h), rfl⟩

variable {X Xc : Type*} {verts : X → Finset V} {ι : Xc → X}

/-- The simplices of a given number of vertices of a complex with a flip in standard position:
those shared with the flip, and a list of the others, indexed by the sets of indices that
contain `S` and not `T`. -/
theorem bijective_elim_of_flip_left (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ)
    (hv : Function.Injective verts) (hι : Function.Injective ι)
    (hmem : ∀ c, verts (ι c) ∈ (K ⊓ K.flip (S.image u) (T.image u)).faces)
    (hex : ∀ x, verts x ∈ (K ⊓ K.flip (S.image u) (T.image u)).faces → ∃ c, ι c = x)
    (hK : ∀ x, verts x ∈ K.faces) {c : ℕ} (hcard : ∀ x, (verts x).card = c) {m : ℕ}
    (As : Fin m → Finset (Fin n)) (o : Fin m → X) (ho : ∀ i, verts (o i) = (As i).image u)
    (hinj : Function.Injective As) (hpat : ∀ i, S ⊆ As i)
    (hall : ∀ A : Finset (Fin n), S ⊆ A → ¬ T ⊆ A → A.card = c → ∃ i, As i = A) :
    Function.Bijective (Sum.elim ι o) := by
  refine bijective_elim_of_verts hv hι hmem hex o ?_ ?_ ?_
  · intro i j hij
    have h1 := congrArg verts hij
    rw [ho, ho] at h1
    exact hinj (Finset.image_injective hu h1)
  · intro i
    rw [ho]
    exact image_notMem_inf_flip_of_subset_left (hpat i)
  · intro x hx
    obtain ⟨A, hSA, hTA, hA⟩ := exists_image_eq_of_mem_of_notMem hu hfl hST (hK x) hx
    have hc : A.card = c := by rw [← Finset.card_image_of_injective A hu, hA, hcard]
    obtain ⟨i, hi⟩ := hall A hSA hTA hc
    exact ⟨i, by rw [ho, hi, hA]⟩

/-- The simplices of a given number of vertices of the flip of a complex in standard position:
those shared with the complex, and a list of the others, indexed by the sets of indices that
contain `T` and not `S`. -/
theorem bijective_elim_of_flip_right (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ)
    (hv : Function.Injective verts) (hι : Function.Injective ι)
    (hmem : ∀ c, verts (ι c) ∈ (K ⊓ K.flip (S.image u) (T.image u)).faces)
    (hex : ∀ x, verts x ∈ (K ⊓ K.flip (S.image u) (T.image u)).faces → ∃ c, ι c = x)
    (hK : ∀ x, verts x ∈ (K.flip (S.image u) (T.image u)).faces) {c : ℕ}
    (hcard : ∀ x, (verts x).card = c) {m : ℕ}
    (As : Fin m → Finset (Fin n)) (o : Fin m → X) (ho : ∀ i, verts (o i) = (As i).image u)
    (hinj : Function.Injective As) (hpat : ∀ i, T ⊆ As i)
    (hall : ∀ A : Finset (Fin n), T ⊆ A → ¬ S ⊆ A → A.card = c → ∃ i, As i = A) :
    Function.Bijective (Sum.elim ι o) := by
  refine bijective_elim_of_verts hv hι hmem hex o ?_ ?_ ?_
  · intro i j hij
    have h1 := congrArg verts hij
    rw [ho, ho] at h1
    exact hinj (Finset.image_injective hu h1)
  · intro i
    rw [ho]
    exact image_notMem_inf_flip_of_subset_right hfl (hpat i)
  · intro x hx
    obtain ⟨A, hTA, hSA, hA⟩ := exists_image_eq_of_mem_flip_of_notMem hu hfl hST (hK x) hx
    have hc : A.card = c := by rw [← Finset.card_image_of_injective A hu, hA, hcard]
    obtain ⟨i, hi⟩ := hall A hTA hSA hc
    exact ⟨i, by rw [ho, hi, hA]⟩

/-- The ordered edges of a complex with a flip in standard position. -/
theorem OrdEdge.bijective_elim_of_flip_left (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ) {m : ℕ}
    (As : Fin m → Finset (Fin n)) (o : Fin m → K.OrdEdge)
    (ho : ∀ i, (o i).verts = (As i).image u) (hinj : Function.Injective As)
    (hpat : ∀ i, S ⊆ As i)
    (hall : ∀ A : Finset (Fin n), S ⊆ A → ¬ T ⊆ A → A.card = 2 → ∃ i, As i = A) :
    Function.Bijective (Sum.elim
      (OrdEdge.incl (inf_le_left : K ⊓ K.flip (S.image u) (T.image u) ≤ K)) o) :=
  PreAbstractSimplicialComplex.bijective_elim_of_flip_left (X := K.OrdEdge) hu hfl hST
    OrdEdge.verts_injective (OrdEdge.incl_injective _)
    (fun c => c.2.2) (fun x hx => ⟨⟨x.1, x.2.1, hx⟩, rfl⟩) OrdEdge.verts_mem
    OrdEdge.card_verts As o ho hinj hpat hall

/-- The ordered triangles of a complex with a flip in standard position. -/
theorem OrdTriangle.bijective_elim_of_flip_left (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ) {m : ℕ}
    (As : Fin m → Finset (Fin n)) (o : Fin m → K.OrdTriangle)
    (ho : ∀ i, (o i).verts = (As i).image u) (hinj : Function.Injective As)
    (hpat : ∀ i, S ⊆ As i)
    (hall : ∀ A : Finset (Fin n), S ⊆ A → ¬ T ⊆ A → A.card = 3 → ∃ i, As i = A) :
    Function.Bijective (Sum.elim
      (OrdTriangle.incl (inf_le_left : K ⊓ K.flip (S.image u) (T.image u) ≤ K)) o) :=
  PreAbstractSimplicialComplex.bijective_elim_of_flip_left (X := K.OrdTriangle) hu hfl hST
    OrdTriangle.verts_injective
    (OrdTriangle.incl_injective _) (fun c => c.2.2.2)
    (fun x hx => ⟨⟨x.1, x.2.1, x.2.2.1, hx⟩, rfl⟩) OrdTriangle.verts_mem
    OrdTriangle.card_verts As o ho hinj hpat hall

/-- The ordered tetrahedra of a complex with a flip in standard position. -/
theorem OrdTetrahedron.bijective_elim_of_flip_left (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ) {m : ℕ}
    (As : Fin m → Finset (Fin n)) (o : Fin m → K.OrdTetrahedron)
    (ho : ∀ i, (o i).verts = (As i).image u) (hinj : Function.Injective As)
    (hpat : ∀ i, S ⊆ As i)
    (hall : ∀ A : Finset (Fin n), S ⊆ A → ¬ T ⊆ A → A.card = 4 → ∃ i, As i = A) :
    Function.Bijective (Sum.elim
      (OrdTetrahedron.incl (inf_le_left : K ⊓ K.flip (S.image u) (T.image u) ≤ K)) o) :=
  PreAbstractSimplicialComplex.bijective_elim_of_flip_left (X := K.OrdTetrahedron) hu hfl hST
    OrdTetrahedron.verts_injective
    (OrdTetrahedron.incl_injective _) (fun c => c.2.2.2.2)
    (fun x hx => ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, hx⟩, rfl⟩) OrdTetrahedron.verts_mem
    OrdTetrahedron.card_verts As o ho hinj hpat hall

/-- The ordered edges of the flip of a complex in standard position. -/
theorem OrdEdge.bijective_elim_of_flip_right (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ) {m : ℕ}
    (As : Fin m → Finset (Fin n)) (o : Fin m → (K.flip (S.image u) (T.image u)).OrdEdge)
    (ho : ∀ i, (o i).verts = (As i).image u) (hinj : Function.Injective As)
    (hpat : ∀ i, T ⊆ As i)
    (hall : ∀ A : Finset (Fin n), T ⊆ A → ¬ S ⊆ A → A.card = 2 → ∃ i, As i = A) :
    Function.Bijective (Sum.elim (OrdEdge.incl
      (inf_le_right : K ⊓ K.flip (S.image u) (T.image u) ≤ K.flip (S.image u) (T.image u)))
        o) :=
  PreAbstractSimplicialComplex.bijective_elim_of_flip_right
    (X := (K.flip (S.image u) (T.image u)).OrdEdge) hu hfl hST OrdEdge.verts_injective
    (OrdEdge.incl_injective _)
    (fun c => c.2.2) (fun x hx => ⟨⟨x.1, x.2.1, hx⟩, rfl⟩) OrdEdge.verts_mem
    OrdEdge.card_verts As o ho hinj hpat hall

/-- The ordered triangles of the flip of a complex in standard position. -/
theorem OrdTriangle.bijective_elim_of_flip_right (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ) {m : ℕ}
    (As : Fin m → Finset (Fin n)) (o : Fin m → (K.flip (S.image u) (T.image u)).OrdTriangle)
    (ho : ∀ i, (o i).verts = (As i).image u) (hinj : Function.Injective As)
    (hpat : ∀ i, T ⊆ As i)
    (hall : ∀ A : Finset (Fin n), T ⊆ A → ¬ S ⊆ A → A.card = 3 → ∃ i, As i = A) :
    Function.Bijective (Sum.elim (OrdTriangle.incl
      (inf_le_right : K ⊓ K.flip (S.image u) (T.image u) ≤ K.flip (S.image u) (T.image u)))
        o) :=
  PreAbstractSimplicialComplex.bijective_elim_of_flip_right
    (X := (K.flip (S.image u) (T.image u)).OrdTriangle) hu hfl hST OrdTriangle.verts_injective
    (OrdTriangle.incl_injective _) (fun c => c.2.2.2)
    (fun x hx => ⟨⟨x.1, x.2.1, x.2.2.1, hx⟩, rfl⟩) OrdTriangle.verts_mem
    OrdTriangle.card_verts As o ho hinj hpat hall

/-- The ordered tetrahedra of the flip of a complex in standard position. -/
theorem OrdTetrahedron.bijective_elim_of_flip_right (hu : Function.Injective u)
    (hfl : K.Flippable (S.image u) (T.image u)) (hST : S ∪ T = Finset.univ) {m : ℕ}
    (As : Fin m → Finset (Fin n))
    (o : Fin m → (K.flip (S.image u) (T.image u)).OrdTetrahedron)
    (ho : ∀ i, (o i).verts = (As i).image u) (hinj : Function.Injective As)
    (hpat : ∀ i, T ⊆ As i)
    (hall : ∀ A : Finset (Fin n), T ⊆ A → ¬ S ⊆ A → A.card = 4 → ∃ i, As i = A) :
    Function.Bijective (Sum.elim (OrdTetrahedron.incl
      (inf_le_right : K ⊓ K.flip (S.image u) (T.image u) ≤ K.flip (S.image u) (T.image u)))
        o) :=
  PreAbstractSimplicialComplex.bijective_elim_of_flip_right
    (X := (K.flip (S.image u) (T.image u)).OrdTetrahedron) hu hfl hST OrdTetrahedron.verts_injective
    (OrdTetrahedron.incl_injective _) (fun c => c.2.2.2.2)
    (fun x hx => ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, hx⟩, rfl⟩) OrdTetrahedron.verts_mem
    OrdTetrahedron.card_verts As o ho hinj hpat hall

end StandardPosition

end PreAbstractSimplicialComplex

namespace StateSum

variable {k : Type*} {J I₀ : Type*} {V : Type*} [LinearOrder V]
  {C K : PreAbstractSimplicialComplex V}

/-- The weight of a tetrahedron whose ordering is positive. -/
theorem tetScalar_of_mem {gp gn : TetWeights k J I₀} {P : Set (Fin 4 → V)}
    (ℓ : K.OrdEdge → J) (s : K.OrdTriangle → I₀) {σ : K.OrdTetrahedron} (h : σ.toFun ∈ P) :
    tetScalar gp gn P ℓ s σ =
      gp (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
        (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (s σ.face0) (s σ.face1) (s σ.face2) (s σ.face3) := by
  simp [tetScalar, h]

/-- The weight of a tetrahedron whose ordering is not positive. -/
theorem tetScalar_of_notMem {gp gn : TetWeights k J I₀} {P : Set (Fin 4 → V)}
    (ℓ : K.OrdEdge → J) (s : K.OrdTriangle → I₀) {σ : K.OrdTetrahedron} (h : σ.toFun ∉ P) :
    tetScalar gp gn P ℓ s σ =
      gn (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0) (ℓ σ.face0.edge0)
        (ℓ σ.face0.edge1) (ℓ σ.face1.edge1) (s σ.face0) (s σ.face1) (s σ.face2) (s σ.face3) := by
  simp [tetScalar, h]

/-- The weight of a tetrahedron depends on the set of positive orderings only through the
ordering of that tetrahedron. -/
theorem tetScalar_congr {gp gn : TetWeights k J I₀} {P P' : Set (Fin 4 → V)}
    (ℓ : K.OrdEdge → J) (s : K.OrdTriangle → I₀) {σ : K.OrdTetrahedron}
    (h : σ.toFun ∈ P' ↔ σ.toFun ∈ P) :
    tetScalar gp gn P' ℓ s σ = tetScalar gp gn P ℓ s σ := by
  unfold tetScalar
  by_cases hP : σ.toFun ∈ P
  · rw [if_pos hP, if_pos (h.2 hP)]
  · rw [if_neg hP, if_neg (mt h.1 hP)]

/-- The state sum of a complex, split along a subcomplex: the sum over the labels and
states of the subcomplex of its weight times the sum over the labels and states of the remaining
edges and triangles of the weights of the remaining simplices. -/
theorem faceSum_eq_finsum_common [Field k] [Fintype J] [Fintype I₀] (hCK : C ≤ K)
    (hfin : K.faces.Finite)
    {Eo To Θo : Type*} [Fintype Eo] [Fintype To] [Fintype Θo] [Fintype (Eo → J)]
    [Fintype (To → I₀)]
    {oE : Eo → K.OrdEdge} {oT : To → K.OrdTriangle} {oΘ : Θo → K.OrdTetrahedron}
    (hE : Function.Bijective (Sum.elim (OrdEdge.incl hCK) oE))
    (hT : Function.Bijective (Sum.elim (OrdTriangle.incl hCK) oT))
    (hΘ : Function.Bijective (Sum.elim (OrdTetrahedron.incl hCK) oΘ))
    (de : V → V → J → k) (β : FaceWeights k J I₀ V) (gp gn : TetWeights k J I₀)
    (P : Set (Fin 4 → V)) :
    faceSum gp gn de β K P =
      ∑ᶠ ℓc : C.OrdEdge → J, ∑ᶠ sc : C.OrdTriangle → I₀,
        ((∏ᶠ σ : C.OrdTetrahedron, tetScalar gp gn P ℓc sc σ) *
            ∏ᶠ t : C.OrdTriangle, faceScalar β ℓc sc t) *
          (∏ᶠ e : C.OrdEdge, de e.1.1 e.1.2 (ℓc e)) *
          ∑ ℓo : Eo → J, (∏ e, de (oE e).1.1 (oE e).1.2 (ℓo e)) * ∑ so : To → I₀,
            (∏ θ, tetScalar gp gn P (glue _ oE hE ℓc ℓo) (glue _ oT hT sc so) (oΘ θ)) *
              ∏ t, faceScalar β (glue _ oE hE ℓc ℓo) (glue _ oT hT sc so) (oT t) := by
  classical
  have hCfin : C.faces.Finite := hfin.subset hCK
  have := finite_ordEdge hfin
  have := finite_ordTriangle hfin
  have := finite_ordTetrahedron hfin
  have := finite_ordEdge hCfin
  have := finite_ordTriangle hCfin
  have := finite_ordTetrahedron hCfin
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite K.OrdTriangle
  let := Fintype.ofFinite K.OrdTetrahedron
  let := Fintype.ofFinite C.OrdEdge
  let := Fintype.ofFinite C.OrdTriangle
  let := Fintype.ofFinite C.OrdTetrahedron
  simp only [faceSum, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  exact sum_split (fun e => de e.1.1 e.1.2) (fun θ ℓ s => tetScalar gp gn P ℓ s θ)
    (fun t ℓ s => faceScalar β ℓ s t) (fun θ ℓ s => tetScalar gp gn P ℓ s θ)
    (fun t ℓ s => faceScalar β ℓ s t) hE hT hΘ (fun θ ℓ s => rfl) (fun t ℓ s => rfl)

/-- The state sums of a complex and of its flip differ by the factor by which the sums
over the labels and states of the simplices that they do not share differ, if the two sets of
positive orderings agree on the tetrahedra that they share and the triangles that they do not
share have trivial weight.  The sums over the simplices that are not shared need to be compared
only for labellings of the shared edges none of whose labels has weight zero. -/
theorem faceSum_flip_eq_mul [Field k] [Fintype J] [Fintype I₀] {s t : Finset V}
    (hfin : K.faces.Finite) (hfl : K.Flippable s t) {P P' : Set (Fin 4 → V)}
    (hout : ∀ σ : Fin 4 → V, ¬ s ⊆ Finset.univ.image σ → ¬ t ⊆ Finset.univ.image σ →
      (σ ∈ P' ↔ σ ∈ P))
    {Eo To Θo Eo' To' Θo' : Type*} [Fintype Eo] [Fintype To] [Fintype Θo] [Fintype (Eo → J)]
    [Fintype (To → I₀)] [Fintype Eo'] [Fintype To'] [Fintype Θo'] [Fintype (Eo' → J)]
    [Fintype (To' → I₀)]
    {oE : Eo → K.OrdEdge} {oT : To → K.OrdTriangle} {oΘ : Θo → K.OrdTetrahedron}
    {oE' : Eo' → (K.flip s t).OrdEdge} {oT' : To' → (K.flip s t).OrdTriangle}
    {oΘ' : Θo' → (K.flip s t).OrdTetrahedron}
    (hE : Function.Bijective (Sum.elim (OrdEdge.incl (inf_le_left : K ⊓ K.flip s t ≤ K)) oE))
    (hT : Function.Bijective
      (Sum.elim (OrdTriangle.incl (inf_le_left : K ⊓ K.flip s t ≤ K)) oT))
    (hΘ : Function.Bijective
      (Sum.elim (OrdTetrahedron.incl (inf_le_left : K ⊓ K.flip s t ≤ K)) oΘ))
    (hE' : Function.Bijective
      (Sum.elim (OrdEdge.incl (inf_le_right : K ⊓ K.flip s t ≤ K.flip s t)) oE'))
    (hT' : Function.Bijective
      (Sum.elim (OrdTriangle.incl (inf_le_right : K ⊓ K.flip s t ≤ K.flip s t)) oT'))
    (hΘ' : Function.Bijective
      (Sum.elim (OrdTetrahedron.incl (inf_le_right : K ⊓ K.flip s t ≤ K.flip s t)) oΘ'))
    (de : V → V → J → k) (β : FaceWeights k J I₀ V) (gp gn : TetWeights k J I₀) (c : k)
    (hβ : ∀ i, ∀ ℓ s, faceScalar β ℓ s (oT i) = 1)
    (hβ' : ∀ i, ∀ ℓ s, faceScalar β ℓ s (oT' i) = 1)
    (hres : ∀ (ℓc : (K ⊓ K.flip s t).OrdEdge → J) (sc : (K ⊓ K.flip s t).OrdTriangle → I₀),
      (∀ e, de e.1.1 e.1.2 (ℓc e) ≠ 0) →
      (∑ ℓo : Eo' → J, (∏ e, de (oE' e).1.1 (oE' e).1.2 (ℓo e)) * ∑ so : To' → I₀,
          ∏ θ, tetScalar gp gn P' (glue _ oE' hE' ℓc ℓo) (glue _ oT' hT' sc so) (oΘ' θ)) =
        c * ∑ ℓo : Eo → J, (∏ e, de (oE e).1.1 (oE e).1.2 (ℓo e)) * ∑ so : To → I₀,
          ∏ θ, tetScalar gp gn P (glue _ oE hE ℓc ℓo) (glue _ oT hT sc so) (oΘ θ)) :
    faceSum gp gn de β (K.flip s t) P' = c * faceSum gp gn de β K P := by
  classical
  rw [faceSum_eq_finsum_common inf_le_right (finite_faces_flip s t hfin) hE' hT' hΘ' de β gp
      gn P',
    faceSum_eq_finsum_common inf_le_left hfin hE hT hΘ de β gp gn P, mul_finsum]
  refine finsum_congr fun ℓc => ?_
  rw [mul_finsum]
  refine finsum_congr fun sc => ?_
  simp only [hβ, hβ', Finset.prod_const_one, mul_one]
  have hc : ∀ σ : (K ⊓ K.flip s t).OrdTetrahedron,
      tetScalar gp gn P' ℓc sc σ = tetScalar gp gn P ℓc sc σ := by
    intro σ
    refine tetScalar_congr ℓc sc (hout _ ?_ ?_)
    · rw [σ.image_toFun]
      exact σ.verts_mem.2.1
    · rw [σ.image_toFun]
      exact hfl.not_subset_of_mem σ.verts_mem.1
  by_cases h0 : ∀ e : (K ⊓ K.flip s t).OrdEdge, de e.1.1 e.1.2 (ℓc e) ≠ 0
  · rw [hres ℓc sc h0, finprod_congr hc]
    ring
  · obtain ⟨e, he⟩ := not_forall_not.1 h0
    have := finite_ordEdge (hfin.subset (inf_le_left : K ⊓ K.flip s t ≤ K))
    let := Fintype.ofFinite (K ⊓ K.flip s t).OrdEdge
    have hz : ∏ᶠ e : (K ⊓ K.flip s t).OrdEdge, de e.1.1 e.1.2 (ℓc e) = 0 := by
      rw [finprod_eq_prod_of_fintype]
      exact Finset.prod_eq_zero (Finset.mem_univ e) he
    simp only [hz, mul_zero, zero_mul]

end StateSum
