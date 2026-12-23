/-
Vertices, edges and edge form of an ideal triangulation given on the closed surface.
-/
import Canon.Lemmas.Surface.EdgeFormKernel
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Lemmas.Surface.PuncturedType

/-!
# Ideal triangulations of a closed surface with marked punctures

Let `p` points `v j` be removed from a closed surface of genus `g` and let a triangulation of the
closed surface have these points as vertices.  Its vertex classes of corners correspond to the
punctures, it has `6 g - 6 + 3 p` edges, and the lemmas on the kernel of the edge form modulo an
odd number take their form in the numbers of ends of the edges at the punctures: a family
`k : Fin p → E → ℤ` whose value `k j` on the edge of a side counts the ends of the side at `v j`.

## Main results

* `Surface.PuncturedIdealTriangulation.exists_equiv_vertices`: vertices and punctures.
* `Surface.PuncturedIdealTriangulation.card_edges_add_six`: the number of edges.
* `Surface.PuncturedIdealTriangulation.edgeForm_ends_eq_zero`: the weights of the punctures are
  in the kernel of the edge form.
* `Surface.PuncturedIdealTriangulation.forall_dvd_edgeForm_iff`: the kernel modulo an odd number.
* `Surface.PuncturedIdealTriangulation.index_eq_pow`: its index is `N ^ (2 (3 g - 3 + p))`.
* `Surface.PuncturedIdealTriangulation.edgeForm_single_mem_Icc`: the entries of the edge form.
-/

namespace Surface

namespace PuncturedIdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {F E : Type*} {g p : ℕ} {v : Fin p → Sbar}

open scoped Classical

/-- The punctured surface of a triangulation with `p` punctures on a closed surface of genus `g`
is of type `(g, 0, p)`. -/
theorem isOfType_compl_range (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v) :
    IsOfType ((Set.range v)ᶜ : Set Sbar) g 0 p := by
  have h := hS.compl_finset_of_closed (Finset.univ.image v)
  rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin] at h
  refine h.of_homeomorph ((Homeomorph.refl Sbar).subtype fun x => ?_)
  simp

/-- Two glued corners go to one point of the closed surface. -/
theorem toHomeomorph_corner_eq_of_cornerGlued {P : Set Sbar}
    (T : PuncturedIdealTriangulation Sbar P F E) {a b : F × Fin 3}
    (h : CornerGlued T.side a b) :
    T.toHomeomorph (ClosedRealization.mk T.side a.1 (triangleCorner a.2)) =
      T.toHomeomorph (ClosedRealization.mk T.side b.1 (triangleCorner b.2)) := by
  obtain ⟨f, k⟩ := a
  obtain ⟨f', m⟩ := b
  obtain ⟨hne, hside⟩ := h
  refine congrArg T.toHomeomorph (Quot.sound ⟨k, m + 2, hne, hside, ?_, ?_, ?_, ?_⟩) <;>
    fin_cases k <;> fin_cases m <;> simp [triangleCorner_apply]

variable (T : PuncturedIdealTriangulation Sbar (Set.range v) F E)

/-- The vertex classes of corners correspond to the punctures. -/
theorem exists_equiv_vertices (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v) :
    ∃ e : Quot (CornerGlued T.side) ≃ Fin p, ∀ f i,
      v (e (Quot.mk _ (f, i))) =
        T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner i)) := by
  have hcard : Nat.card (Quot (CornerGlued T.side)) = p :=
    T.toIdealTriangulation.card_vertices_of_isOfType (isOfType_compl_range hS hv)
  have := T.finite_faces
  have hex : ∀ c : F × Fin 3, ∃ j, v j =
      T.toHomeomorph (ClosedRealization.mk T.side c.1 (triangleCorner c.2)) := fun c =>
    T.range_corner.subset ⟨c, rfl⟩
  choose ix hix using hex
  let m : Quot (CornerGlued T.side) → Fin p := Quot.lift ix fun a b hab => hv (by
    rw [hix a, hix b, T.toHomeomorph_corner_eq_of_cornerGlued hab])
  have hsurj : Function.Surjective m := fun j => by
    obtain ⟨c, hc⟩ := T.range_corner.symm.subset ⟨j, rfl⟩
    exact ⟨Quot.mk _ c, hv ((hix c).trans hc)⟩
  exact ⟨Equiv.ofBijective m (Function.Surjective.bijective_of_nat_card_le hsurj (by simp [hcard])),
    fun f i => hix (f, i)⟩

include T in
/-- The number of edges is `6 g - 6 + 3 p`. -/
theorem card_edges_add_six (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v) :
    Nat.card E + 6 = 6 * g + 3 * p :=
  T.toIdealTriangulation.card_edges_add_six_of_isOfType (isOfType_compl_range hS hv)

/-- Every side is glued to another one. -/
theorem not_isBoundarySide (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v) (f : F)
    (i : Fin 3) : ¬ IdealRealization.IsBoundarySide T.side f i :=
  T.toIdealTriangulation.not_isBoundarySide_of_isOfType (isOfType_compl_range hS hv) f i

variable [Fintype F]

/-- The entries of the edge form lie between `-2` and `2`. -/
theorem edgeForm_single_mem_Icc (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v)
    (a b : E) : edgeForm T.side (Pi.single a 1) (Pi.single b 1) ∈ Set.Icc (-2 : ℤ) 2 := by
  have hb := T.not_isBoundarySide hS hv
  have htwo : ∀ c : E, ∑ f, ∑ i : Fin 3, (if T.side f i = c then (1 : ℤ) else 0) = 2 := by
    intro c
    obtain ⟨f, i, rfl⟩ := T.side_surjective c
    have h := sum_ite_side_eq T.side_le_two hb (f, i) fun _ => (1 : ℤ)
    rw [Fintype.sum_prod_type] at h
    exact h.trans (by norm_num)
  have hbound : ∀ c d : E, ∑ f, ∑ i : Fin 3,
      (if T.side f (i + 1) = c ∧ T.side f i = d then (1 : ℤ) else 0) ∈ Set.Icc (0 : ℤ) 2 := by
    intro c d
    refine ⟨Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num,
      (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ => ?_).trans (htwo d).le⟩
    split_ifs <;> simp_all
  have h1 := hbound a b
  have h2 := hbound b a
  have h3 : edgeForm T.side (Pi.single a 1) (Pi.single b 1) =
      (∑ f, ∑ i : Fin 3, if T.side f (i + 1) = a ∧ T.side f i = b then (1 : ℤ) else 0) -
        ∑ f, ∑ i : Fin 3, if T.side f (i + 1) = b ∧ T.side f i = a then (1 : ℤ) else 0 := by
    rw [edgeForm_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.single_apply, ite_and]
    split_ifs <;> simp
  rw [Set.mem_Icc] at h1 h2 ⊢
  omega

variable {k : Fin p → E → ℤ}
  (hk : ∀ j f i, k j (T.side f i) =
    (if T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner i)) = v j then 1 else 0) +
      if T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner (i + 1))) = v j then 1
        else 0)

include hk

omit [Fintype F] in
/-- The end counts of the punctures are the vertex weights. -/
theorem ends_equiv_spec (hv : Function.Injective v) {e : Quot (CornerGlued T.side) ≃ Fin p}
    (he : ∀ f i, v (e (Quot.mk _ (f, i))) =
      T.toHomeomorph (ClosedRealization.mk T.side f (triangleCorner i)))
    (w : Quot (CornerGlued T.side)) (f : F) (i : Fin 3) :
    k (e w) (T.side f i) =
      (if Quot.mk (CornerGlued T.side) (f, i) = w then 1 else 0) +
        if Quot.mk (CornerGlued T.side) (f, i + 1) = w then 1 else 0 := by
  simp only [hk, ← he, hv.eq_iff, e.injective.eq_iff]

/-- The end counts of a puncture are in the kernel of the edge form. -/
theorem edgeForm_ends_eq_zero (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v) (j : Fin p)
    (l : E → ℤ) : edgeForm T.side (k j) l = 0 := by
  obtain ⟨e, he⟩ := T.exists_equiv_vertices hS hv
  simpa using edgeForm_vertexWeight_eq_zero (T.ends_equiv_spec hk hv he) T.side_le_two
    (T.not_isBoundarySide hS hv) (e.symm j) l

/-- **The kernel modulo an odd number.**  The edge form of a weight against all weights is a
multiple of `N` exactly when the weight is, modulo `N`, a multiple of the weight `1` plus a
combination of the end counts of the punctures other than a given one. -/
theorem forall_dvd_edgeForm_iff (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v) {N : ℕ}
    (hN : Odd N) (j₀ : Fin p) (w : E → ℤ) :
    (∀ l, (N : ℤ) ∣ edgeForm T.side w l) ↔
      ∃ (c : ℤ) (r : Fin p → ℤ), r j₀ = 0 ∧ ∀ a, (N : ℤ) ∣ w a - (c + ∑ j, r j * k j a) := by
  obtain ⟨e, he⟩ := T.exists_equiv_vertices hS hv
  have := Fintype.ofEquiv _ e.symm
  rw [forall_dvd_edgeForm_iff_exists_const_add (K := fun u => k (e u))
    (T.ends_equiv_spec hk hv he) T.side_le_two (T.not_isBoundarySide hS hv) T.side_surjective hN
    (e.symm j₀)]
  constructor
  · rintro ⟨c, r, hr0, hr⟩
    refine ⟨c, r ∘ e.symm, hr0, fun a => ?_⟩
    rw [← e.sum_comp fun j => (r ∘ e.symm) j * k j a]
    simpa using hr a
  · rintro ⟨c, r, hr0, hr⟩
    refine ⟨c, r ∘ e, by simp [hr0], fun a => ?_⟩
    simp only [Function.comp_apply]
    rw [e.sum_comp fun j => r j * k j a]
    exact hr a

omit [Fintype F] in
/-- The coefficients in the description of the kernel modulo an odd number are unique. -/
theorem dvd_of_forall_dvd (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v) {N : ℕ}
    (hN : Odd N) {j₀ : Fin p} {c : ℤ} {r : Fin p → ℤ} (hr₀ : r j₀ = 0)
    (h : ∀ a, (N : ℤ) ∣ c + ∑ j, r j * k j a) : (N : ℤ) ∣ c ∧ ∀ j, (N : ℤ) ∣ r j := by
  obtain ⟨e, he⟩ := T.exists_equiv_vertices hS hv
  have := Fintype.ofEquiv _ e.symm
  obtain ⟨h1, h2⟩ := dvd_of_forall_dvd_const_add (K := fun u => k (e u))
    (T.ends_equiv_spec hk hv he) T.side_surjective hN (v₀ := e.symm j₀) (r := r ∘ e) (c := c)
    (by simp [hr₀]) fun a => by
      simp only [Function.comp_apply]
      rw [e.sum_comp fun j => r j * k j a]
      exact h a
  exact ⟨h1, fun j => by simpa using h2 (e.symm j)⟩

/-- **The index of the kernel modulo an odd number** is `N ^ (2 (3 g + p - 3))`, for a surface of
negative Euler characteristic with a puncture. -/
theorem index_eq_pow [Fintype E] (hS : IsOfType Sbar g 0 0) (hv : Function.Injective v)
    (hp : 1 ≤ p) (hgp : 2 < 2 * g + p) {N : ℕ} (hN : Odd N) (G : AddSubgroup (E → ℤ))
    (hG : ∀ w, w ∈ G ↔ ∀ l, (N : ℤ) ∣ edgeForm T.side w l) :
    G.index = (N ^ (3 * g + p - 3)) ^ 2 := by
  obtain ⟨e, he⟩ := T.exists_equiv_vertices hS hv
  have := Fintype.ofEquiv _ e.symm
  have h := index_eq_pow_card_sub_card (K := fun u => k (e u)) (T.ends_equiv_spec hk hv he)
    T.side_le_two (T.not_isBoundarySide hS hv) T.side_surjective hN G hG
  rw [Fintype.card_congr e, Fintype.card_fin] at h
  have hE := T.card_edges_add_six hS hv
  rw [Nat.card_eq_fintype_card] at hE
  have hexp : Fintype.card E = (3 * g + p - 3) * 2 + p := by omega
  rw [hexp, pow_add, pow_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hN.pos) h

end PuncturedIdealTriangulation

end Surface
