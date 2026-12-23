/-
The scalars of central monomials along a representation of the polynomial core.
-/
import Canon.Lemmas.QuantumTeichmuller.Shadow.CentralFlip
import Canon.Lemmas.QuantumTeichmuller.Shadow.CoreFamily

/-!
# The scalars of central monomials along the triangulations

For a set `v` of cusps invariant under the group, the ends in `v` of a lift of an edge give every
triangulation a weight.  These weights follow re-indexings and diagonal exchanges, so the
coordinate changes carry their monomials to each other, and in a compatible family of
representations these monomials act the same way at every triangulation: the scalars of the
central elements `P` of the punctures, and with the weight `1` that of `H`, do not depend on the
triangulation (Bonahon–Liu, Lemma 24).

## Main results

* `FareySet.IdealTriangulation.IsCoordinateChange.map_weight_eq`: transport of a weight family.
* `FareySet.IdealTriangulation.exists_ends_weight`: the weights of a set of cusps.
* `FareySet.IdealTriangulation.IsCoordinateChange.map_one_weight_eq`: the weight `1`.
-/

open CentralFractionEval Skein Skein.QuantumTorus

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The ends in an invariant set of cusps: every triangulation has one weight of an edge, read on
any of its lifts, and this weight follows re-indexings. -/
theorem exists_ends_weight (v : Set C) [DecidablePred (· ∈ v)]
    (hv : ∀ (g : G) (c : C), g • c ∈ v ↔ c ∈ v) :
    ∃ K : IdealTriangulation G p cusp ι → ι → ℤ,
      (∀ (T : IdealTriangulation G p cusp ι) (a b : C) (h : ι), T.label s(a, b) = some h →
        K T h = (if a ∈ v then 1 else 0) + (if b ∈ v then 1 else 0)) ∧
      ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
        K (T.reindex α) h = K T (α h) := by
  have hex : ∀ (T : IdealTriangulation G p cusp ι) (h : ι), ∃ x : ℤ, ∀ a b : C,
      T.label s(a, b) = some h → x = (if a ∈ v then 1 else 0) + (if b ∈ v then 1 else 0) := by
    intro T h
    obtain ⟨s, hs⟩ := T.exists_label_eq h
    induction s using Sym2.ind with
    | _ a₀ b₀ =>
      refine ⟨(if a₀ ∈ v then 1 else 0) + (if b₀ ∈ v then 1 else 0), fun a b hab => ?_⟩
      obtain ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩ := T.exists_smul_eq_mk hs hab
      · rw [← g1, ← g2]
        simp only [hv]
      · rw [← g1, ← g2]
        simp only [hv]
        exact add_comm _ _
  choose K hK using hex
  refine ⟨K, fun T a b h => hK T h a b, fun T α h => ?_⟩
  obtain ⟨s, hs⟩ := T.exists_label_eq (α h)
  induction s using Sym2.ind with
  | _ a b =>
    rw [hK _ h a b ((label_reindex_eq_some_iff T α _ h).2 hs), hK T (α h) a b hs]

/-- A weight that vanishes on the boundary edges is the extension of its restriction. -/
theorem innerExtend_comp_val (T : IdealTriangulation G p cusp ι) {x : ι → ℤ}
    (hx : ∀ h, ¬ T.IsInnerEdge h → x h = 0) :
    T.innerExtend (fun j => x j.1) = x := by
  funext h
  by_cases hh : T.IsInnerEdge h
  · rw [T.innerExtend_apply _ h hh]
  · rw [T.innerExtend_apply_of_not _ hh, hx h hh]

variable [Fintype ι] [DecidableEq ι]

section Reindex

variable {R : Type*} [CommRing R] [IsDomain R] {κ : Rˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- A family of coordinate changes agrees with the coordinate change of a re-indexing. -/
theorem IsCoordinateChange.apply_eq_innerReindexHom (hΘ : IsCoordinateChange κ Θ)
    (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) :
    (Θ T (T.reindex α) :
      (T.reindex α).InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ) =
      innerReindexHom κ T α := by
  have : Fintype {j : ι // (T.reindex α).IsInnerEdge j} := Fintype.ofFinite _
  refine Skein.QuantumTorus.FractionField.algHom_ext_single ?_
  rintro ⟨h, hh'⟩
  change Θ T (T.reindex α) ((T.reindex α).innerFractionGen κ h hh') =
    innerReindexHom κ T α ((T.reindex α).innerFractionGen κ h hh')
  have hh : T.IsInnerEdge (α h) := (isInnerEdge_reindex_iff T α h).1 hh'
  rw [innerReindexHom_innerFractionGen κ T α h hh hh']
  exact hΘ.2.2.1 T α h hh hh'

/-- The coordinate change of a re-indexing moves the weight of a monomial with the indices. -/
theorem IsCoordinateChange.map_monomial_of_reindex (hΘ : IsCoordinateChange κ Θ)
    (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι)
    {a : {j : ι // T.IsInnerEdge j} → ℤ} {a' : {j : ι // (T.reindex α).IsInnerEdge j} → ℤ}
    (hM : ∀ h, (T.reindex α).innerExtend a' h = T.innerExtend a (α h)) :
    Θ T (T.reindex α) (toFractionField κ (T.reindex α).edgeFormInner
        (e κ (T.reindex α).edgeFormInner a')) =
      toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a) := by
  have h1 : innerReindexHom κ T α (toFractionField κ (T.reindex α).edgeFormInner
      (e κ (T.reindex α).edgeFormInner a')) =
        toFractionField κ T.edgeFormInner (e κ T.edgeFormInner a) := by
    apply innerHom_injective κ T
    rw [innerHom_innerReindexHom, innerHom_toFractionField_e, isMonomial_reindexHom κ T α,
      innerHom_toFractionField_e]
    congr 2
    funext j
    rw [reindexMap_apply, hM, Equiv.apply_symm_apply]
  rw [← h1, ← hΘ.apply_eq_innerReindexHom T α]
  rfl

end Reindex

section Transport

variable {k : Type*} [Field k] {κ : kˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra k κ ≃ₐ[k] T.InnerFractionAlgebra k κ}
  {B : Type*} [Ring B] [Algebra k B]
  {ρ : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock k κ →ₐ[k] B}

/-- **Transport of central monomials.** A family of weights that follows re-indexings and is
carried to itself by diagonal exchanges gives monomials that act the same way at every
triangulation of a compatible family. -/
theorem IsCoordinateChange.map_weight_eq (hΘ : IsCoordinateChange κ Θ)
    (hρ : ∀ (T T' : IdealTriangulation G p cusp ι) a,
      TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) (ρ T)
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a))
    (K : IdealTriangulation G p cusp ι → ι → ℤ)
    (hK0 : ∀ T h, ¬ T.IsInnerEdge h → K T h = 0)
    (hKflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i →
      T.flipMap i (K T') = K T ∧ T.edgeForm (K T) (Pi.single i 1) = 0)
    (hKre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
      K (T.reindex α) h = K T (α h))
    (T₀ T : IdealTriangulation G p cusp ι) :
    ρ T (e κ T.edgeFormInner fun j => K T j.1) =
      ρ T₀ (e κ T₀.edgeFormInner fun j => K T₀ j.1) := by
  have := T₀.isFareyAction
  have hre : ∀ (U U' : IdealTriangulation G p cusp ι) (β : Equiv.Perm ι), U' = U.reindex β →
      ρ U' (e κ U'.edgeFormInner fun j => K U' j.1) =
        ρ U (e κ U.edgeFormInner fun j => K U j.1) := by
    rintro U U' β rfl
    refine map_eq_smul_one_of_takesValue (hρ U _ _) (hΘ.map_monomial_of_reindex U β fun h => ?_)
    rw [innerExtend_comp_val _ (hK0 _), innerExtend_comp_val _ (hK0 _), hKre]
  have hgen : ∀ U, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) T₀ U →
      ρ U (e κ U.edgeFormInner fun j => K U j.1) =
        ρ T₀ (e κ T₀.edgeFormInner fun j => K T₀ j.1) := by
    intro U hU
    induction hU with
    | refl => rfl
    | @tail U U' _ hstep ih =>
      obtain ⟨i, hf⟩ := hstep
      obtain ⟨h1, h2⟩ := hKflip U U' i hf
      refine (map_eq_smul_one_of_takesValue (hρ U U' _) (hΘ.map_monomial_of_flip hf ?_ ?_)).trans ih
      · rw [innerExtend_comp_val _ (hK0 _), innerExtend_comp_val _ (hK0 _), h1]
      · rw [innerExtend_comp_val _ (hK0 _), h2]
  obtain ⟨α, hpath⟩ := exists_reflTransGen_isFlip T₀ T
  exact (hre (T.reindex α) T α⁻¹ (eq_reindex_inv_of_eq_reindex rfl)).trans (hgen _ hpath)

/-- The monomial of the ends in an invariant set of cusps acts the same way at every
triangulation of a compatible family, all edges being inner. -/
theorem IsCoordinateChange.map_ends_weight_eq (hΘ : IsCoordinateChange κ Θ)
    (hρ : ∀ (T T' : IdealTriangulation G p cusp ι) a,
      TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) (ρ T)
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a))
    (hinner : ∀ (T : IdealTriangulation G p cusp ι) (h : ι), T.IsInnerEdge h)
    {v : Set C} [DecidablePred (· ∈ v)] {K : IdealTriangulation G p cusp ι → ι → ℤ}
    (hK : ∀ (T : IdealTriangulation G p cusp ι) (a b : C) (h : ι), T.label s(a, b) = some h →
      K T h = (if a ∈ v then 1 else 0) + (if b ∈ v then 1 else 0))
    (T₀ T : IdealTriangulation G p cusp ι) :
    ρ T (e κ T.edgeFormInner fun j => K T j.1) =
      ρ T₀ (e κ T₀.edgeFormInner fun j => K T₀ j.1) := by
  have := T₀.isFareyAction
  refine hΘ.map_weight_eq hρ K (fun U h hh => absurd (hinner U h) hh)
    (fun U U' i hf => ⟨hf.flipMap_ends (hK U) (hK U'), hf.edgeForm_ends (hK U)⟩)
    (fun U α h => ?_) T₀ T
  obtain ⟨s, hs⟩ := U.exists_label_eq (α h)
  induction s using Sym2.ind with
  | _ a b => rw [hK _ a b h ((label_reindex_eq_some_iff U α _ h).2 hs), hK U a b (α h) hs]

/-- The monomial of the weight `1` acts the same way at every triangulation of a compatible
family, all edges being inner. -/
theorem IsCoordinateChange.map_one_weight_eq (hΘ : IsCoordinateChange κ Θ)
    (hρ : ∀ (T T' : IdealTriangulation G p cusp ι) a,
      TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) (ρ T)
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a))
    (hinner : ∀ (T : IdealTriangulation G p cusp ι) (h : ι), T.IsInnerEdge h)
    (T₀ T : IdealTriangulation G p cusp ι) :
    ρ T (e κ T.edgeFormInner 1) = ρ T₀ (e κ T₀.edgeFormInner 1) := by
  have := T₀.isFareyAction
  exact hΘ.map_weight_eq hρ (fun _ _ => 1) (fun U h hh => absurd (hinner U h) hh)
    (fun U U' i hf => ⟨hf.flipMap_one, hf.edgeForm_one⟩) (fun _ _ _ => rfl) T₀ T

end Transport

end IdealTriangulation

end FareySet
