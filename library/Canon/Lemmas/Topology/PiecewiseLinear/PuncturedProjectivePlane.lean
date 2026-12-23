/-
The punctured complex projective plane as an oriented complex with eight vertices.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-!
# The punctured complex projective plane

Removing the open star of a vertex from Kühnel's nine-vertex triangulation of `ℂP²` leaves a
complex with eight vertices and sixteen 4-simplices. It has no interior edge and sixteen interior
triangles, and its alternating relative 2-cocycles are the multiples of one with values `1` and
`-1`.

## Main definitions

* `Geometry.SimplicialComplex.PuncturedProjectivePlane.complex`,
  `Geometry.SimplicialComplex.PuncturedProjectivePlane.orientation`: the oriented complex.
* `Geometry.SimplicialComplex.PuncturedProjectivePlane.cochain`: the cocycle on triples of points.
-/

noncomputable section

open Finset

namespace Geometry.SimplicialComplex.PuncturedProjectivePlane

/-- The vertices. -/
abbrev vert (i : Fin 8) : Fin 8 →₀ ℝ := Finsupp.single i 1

/-- The vertices are distinct. -/
theorem vert_injective : Function.Injective vert := Finsupp.single_left_injective one_ne_zero

/-- The sixteen 4-simplices, each listed in increasing order. -/
def facet : Fin 16 → Fin 5 → Fin 8 :=
  ![![0, 1, 2, 6, 7], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 1, 4, 5, 7],
    ![0, 1, 5, 6, 7], ![0, 2, 3, 4, 5], ![0, 2, 3, 4, 6], ![0, 2, 3, 5, 7],
    ![0, 2, 3, 6, 7], ![0, 3, 5, 6, 7], ![1, 2, 3, 4, 5], ![1, 2, 3, 4, 7],
    ![1, 2, 4, 5, 6], ![1, 2, 4, 6, 7], ![1, 4, 5, 6, 7], ![2, 3, 4, 6, 7]]

/-- Their signs. -/
def facetSign : Fin 16 → ℤ := ![-1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1]

/-- The sixteen interior triangles. -/
def triangle : Fin 16 → Fin 3 → Fin 8 :=
  ![![0, 1, 5], ![0, 2, 3], ![0, 3, 5], ![0, 3, 7], ![0, 5, 6],
    ![0, 6, 7], ![1, 2, 4], ![1, 4, 5], ![1, 4, 6], ![1, 5, 7],
    ![1, 6, 7], ![2, 3, 4], ![2, 3, 6], ![2, 4, 7], ![2, 6, 7],
    ![3, 4, 5]]

/-- A set of three labels as a number in binary. -/
def mask (w : Fin 3 → Fin 8) : ℕ := 2 ^ (w 0).val ||| 2 ^ (w 1).val ||| 2 ^ (w 2).val

/-- The labels listed lie in one of the 4-simplices. -/
def InComplex {n : ℕ} (w : Fin n → Fin 8) : Prop := ∃ k, ∀ i, ∃ j, facet k j = w i

instance {n : ℕ} (w : Fin n → Fin 8) : Decidable (InComplex w) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The complex. -/
def complex : SimplicialComplex ℝ (Fin 8 →₀ ℝ) :=
  onFinsupp
    { faces := {s | s.Nonempty ∧ ∃ k, s ⊆ univ.image (facet k)}
      isRelLowerSet_faces := fun _ hs =>
        ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp fun _ hk => hts.trans hk⟩⟩ }

/-- A set of vertices is a face when it lies in a 4-simplex. -/
theorem image_vert_mem_faces (s : Finset (Fin 8)) :
    s.image vert ∈ complex.faces ↔ s.Nonempty ∧ ∃ k, s ⊆ univ.image (facet k) :=
  image_single_mem_faces_onFinsupp _ s

/-- A list of vertices without repetition in one 4-simplex is an ordered face. -/
theorem isOrderedFace_vert_comp {n : ℕ} {w : Fin (n + 1) → Fin 8} (hw : Function.Injective w)
    (h : InComplex w) : complex.IsOrderedFace (vert ∘ w) := by
  refine ⟨vert_injective.comp hw, ?_⟩
  rw [← image_image]
  obtain ⟨k, hk⟩ := h
  refine (image_vert_mem_faces _).2 ⟨univ_nonempty.image _, k, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, hj⟩ := hk i
  exact mem_image.2 ⟨j, mem_univ _, hj⟩

/-- Every ordered face is such a list. -/
theorem exists_eq_vert_comp {n : ℕ} {v : Fin (n + 1) → Fin 8 →₀ ℝ}
    (hv : complex.IsOrderedFace v) :
    ∃ w, v = vert ∘ w ∧ Function.Injective w ∧ InComplex w := by
  obtain ⟨u, ⟨-, k, hk⟩, hu⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv.2
  have h : ∀ i, ∃ x ∈ u, vert x = v i := fun i =>
    mem_image.1 (hu.symm ▸ mem_image_of_mem v (mem_univ i) : v i ∈ u.image vert)
  choose w hwu hw using h
  refine ⟨w, funext fun i => (hw i).symm, fun i j hij => hv.1 ?_, k, fun i => ?_⟩
  · rw [← hw i, ← hw j, hij]
  · obtain ⟨j, -, hj⟩ := mem_image.1 (hk (hwu i))
    exact ⟨j, hj⟩

/-- The 4-simplices have five vertices. -/
theorem facet_injective (k : Fin 16) : Function.Injective (facet k) := fun i j =>
  (by decide +kernel : ∀ k i j, facet k i = facet k j → i = j) k i j

/-- The ordered 4-simplices are the reorderings of the sixteen listings. -/
theorem isOrderedFace_four_iff (v : Fin 5 → Fin 8 →₀ ℝ) :
    complex.IsOrderedFace v ↔ ∃ k, ∃ π : Equiv.Perm (Fin 5), v = vert ∘ facet k ∘ π := by
  constructor
  · intro hv
    obtain ⟨w, rfl, hw, k, hk⟩ := exists_eq_vert_comp hv
    choose p hp using hk
    have hpi : Function.Injective p := fun i j hij => hw (by rw [← hp i, ← hp j, hij])
    exact ⟨k, Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpi),
      funext fun i => congrArg vert (hp i).symm⟩
  · rintro ⟨k, π, rfl⟩
    exact isOrderedFace_vert_comp ((facet_injective k).comp π.injective)
      ⟨k, fun i => ⟨π i, rfl⟩⟩

/-- A reordered listing determines the 4-simplex and the reordering. -/
theorem eq_of_vert_facet_eq {k l : Fin 16} {π ρ : Equiv.Perm (Fin 5)}
    (h : vert ∘ facet k ∘ π = vert ∘ facet l ∘ ρ) : k = l ∧ π = ρ := by
  have h' : ∀ i, facet k (π i) = facet l (ρ i) := fun i => vert_injective (congrFun h i)
  obtain rfl : k = l := (by decide +kernel :
    ∀ k l, (∀ i, ∃ j, facet k i = facet l j) → k = l) k l fun i => ⟨ρ (π.symm i), by
      rw [← h' (π.symm i), Equiv.apply_symm_apply]⟩
  exact ⟨rfl, Equiv.ext fun i => facet_injective k (h' i)⟩

/-- The reorderings of the sixteen listings as the ordered 4-simplices. -/
def listEquiv : Fin 16 × Equiv.Perm (Fin 5) ≃
    {v : Fin 5 → Fin 8 →₀ ℝ // complex.IsOrderedFace v} :=
  Equiv.ofBijective
    (fun p => ⟨vert ∘ facet p.1 ∘ p.2, (isOrderedFace_four_iff _).2 ⟨p.1, p.2, rfl⟩⟩)
    ⟨fun _ _ h => Prod.ext (eq_of_vert_facet_eq (congrArg Subtype.val h)).1
        (eq_of_vert_facet_eq (congrArg Subtype.val h)).2,
      fun v => by
        obtain ⟨k, π, h⟩ := (isOrderedFace_four_iff v.1).1 v.2
        exact ⟨(k, π), Subtype.ext h.symm⟩⟩

open scoped Classical in
/-- The sign of a tuple of five points. -/
def listingSign (v : Fin 5 → Fin 8 →₀ ℝ) : ℤ :=
  ∑ p : Fin 16 × Equiv.Perm (Fin 5),
    if v = vert ∘ facet p.1 ∘ p.2 then facetSign p.1 * Equiv.Perm.sign p.2 else 0

/-- The sign of a reordered listing. -/
theorem listingSign_facet (k : Fin 16) (π : Equiv.Perm (Fin 5)) :
    listingSign (vert ∘ facet k ∘ π) = facetSign k * Equiv.Perm.sign π := by
  rw [listingSign, Finset.sum_eq_single (k, π)]
  · exact if_pos rfl
  · rintro ⟨l, ρ⟩ - hne
    refine if_neg fun h => hne ?_
    obtain ⟨h1, h2⟩ := eq_of_vert_facet_eq h
    exact Prod.ext h1.symm h2.symm
  · exact fun h => absurd (mem_univ _) h

/-- A tuple that lists no 4-simplex has sign zero. -/
theorem listingSign_eq_zero {v : Fin 5 → Fin 8 →₀ ℝ} (h : ¬ complex.IsOrderedFace v) :
    listingSign v = 0 :=
  Finset.sum_eq_zero fun p _ => if_neg fun hp =>
    h ((isOrderedFace_four_iff v).2 ⟨p.1, p.2, hp⟩)

/-- A permutation is a cyclic rearrangement followed by one that fixes the first position. -/
theorem exists_eq_cycleRange_mul (π : Equiv.Perm (Fin 5)) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ m : Fin 4, π m.succ = (π 0).succAbove (σ m)) ∧
        (Equiv.Perm.sign π : ℤ) = (-1) ^ (π 0 : ℕ) * Equiv.Perm.sign σ := by
  obtain ⟨⟨q, σ⟩, hσ⟩ := Equiv.Perm.decomposeFin.symm.surjective ((π 0).cycleRange * π)
  have hq : q = 0 := by
    have h := congrArg (fun p : Equiv.Perm (Fin 5) => p 0) hσ
    simpa [Equiv.Perm.decomposeFin_symm_apply_zero] using h
  subst hq
  refine ⟨σ, fun m => ?_, ?_⟩
  · have h := congrArg (fun p : Equiv.Perm (Fin 5) => p m.succ) hσ
    simp [Equiv.Perm.decomposeFin_symm_apply_succ] at h
    rw [← Fin.cycleRange_symm_succ, h, Equiv.symm_apply_apply]
  · have h := congrArg Equiv.Perm.sign hσ
    rw [Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul, Equiv.Perm.sign_mul,
      Fin.sign_cycleRange] at h
    rw [h, Units.val_mul, ← mul_assoc, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Two 4-simplices through one tetrahedron orient it oppositely. -/
theorem facetSign_opposite : ∀ k l : Fin 16, ∀ i j : Fin 5,
    (∀ m, facet k (i.succAbove m) = facet l (j.succAbove m)) → k ≠ l →
      facetSign k * (-1) ^ (i : ℕ) = -(facetSign l * (-1) ^ (j : ℕ)) := by
  decide +kernel

/-- Listings in increasing order with the same four labels are equal. -/
theorem succAbove_eq_of_image_eq : ∀ k l : Fin 16, ∀ i j : Fin 5,
    (∀ m, ∃ m', facet k (i.succAbove m) = facet l (j.succAbove m')) →
      ∀ m, facet k (i.succAbove m) = facet l (j.succAbove m) := by
  decide +kernel

/-- The orientation. -/
def orientation : complex.Orientation 4 where
  toFun := listingSign
  toFun_eq_zero _ := listingSign_eq_zero
  toFun_eq_one_or v hv := by
    obtain ⟨k, π, rfl⟩ := (isOrderedFace_four_iff v).1 hv
    rw [listingSign_facet]
    rcases (by decide +kernel : ∀ k, facetSign k = 1 ∨ facetSign k = -1) k with h | h <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h' | h' <;> simp [h, h']
  toFun_comp_perm v σ := by
    by_cases hv : complex.IsOrderedFace v
    · obtain ⟨k, π, rfl⟩ := (isOrderedFace_four_iff v).1 hv
      rw [show (vert ∘ facet k ∘ π) ∘ σ = vert ∘ facet k ∘ ⇑(π * σ) from rfl, listingSign_facet,
        listingSign_facet, map_mul, Units.val_mul]
      ring
    · rw [listingSign_eq_zero hv, mul_zero, listingSign_eq_zero]
      intro h
      obtain ⟨k, π, hπ⟩ := (isOrderedFace_four_iff _).1 h
      refine hv ((isOrderedFace_four_iff v).2 ⟨k, π * σ⁻¹, funext fun i => ?_⟩)
      simpa using congrFun hπ (σ.symm i)
  opposite a b g hab _ ha hb := by
    obtain ⟨k, π, h1⟩ := (isOrderedFace_four_iff _).1 ha
    obtain ⟨l, ρ, h2⟩ := (isOrderedFace_four_iff _).1 hb
    obtain ⟨σ, hσ, hπ⟩ := exists_eq_cycleRange_mul π
    obtain ⟨τ, hτ, hρ⟩ := exists_eq_cycleRange_mul ρ
    have hg : ∀ m, facet k ((π 0).succAbove (σ m)) = facet l ((ρ 0).succAbove (τ m)) := fun m => by
      rw [← hσ, ← hτ]
      exact vert_injective ((congrFun h1 m.succ).symm.trans (congrFun h2 m.succ))
    have hkl : k ≠ l := by
      rintro rfl
      have hπρ : ∀ m : Fin 4, π m.succ = ρ m.succ := fun m =>
        facet_injective k (by rw [hσ, hτ]; exact hg m)
      have h0 : π 0 = ρ 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := π.surjective (ρ 0)
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨m, rfl⟩
        · exact hne hx
        · exact (Fin.succ_ne_zero m) (ρ.injective ((hπρ m).symm.trans hx))
      exact hab ((congrFun h1 0).trans ((congrArg (vert ∘ facet k) h0).trans (congrFun h2 0).symm))
    have heq := succAbove_eq_of_image_eq k l (π 0) (ρ 0) fun m => ⟨τ (σ.symm m), by
      rw [← hg (σ.symm m), Equiv.apply_symm_apply]⟩
    have hστ : σ = τ := Equiv.ext fun m => Fin.succAbove_right_injective
      (facet_injective l ((heq (σ m)).symm.trans (hg m)))
    rw [h1, h2, listingSign_facet, listingSign_facet, hπ, hρ, hστ, ← mul_assoc, ← mul_assoc,
      facetSign_opposite k l (π 0) (ρ 0) heq hkl, neg_mul]

/-- The coefficient of a set of three labels. -/
def coefficient (n : ℕ) : ℤ :=
  if n = 35 then -1 else
  if n = 13 then 1 else
  if n = 41 then -1 else
  if n = 137 then -1 else
  if n = 97 then 1 else
  if n = 193 then -1 else
  if n = 22 then -1 else
  if n = 50 then 1 else
  if n = 82 then 1 else
  if n = 162 then -1 else
  if n = 194 then -1 else
  if n = 28 then 1 else
  if n = 76 then 1 else
  if n = 148 then -1 else
  if n = 196 then -1 else
  if n = 56 then 1 else 0

/-- The cocycle on labels. -/
def value (w : Fin 3 → Fin 8) : ℤ :=
  ((if w 1 < w 0 then -1 else if w 0 < w 1 then 1 else 0) *
      (if w 2 < w 0 then -1 else if w 0 < w 2 then 1 else 0) *
      (if w 2 < w 1 then -1 else if w 1 < w 2 then 1 else 0)) * coefficient (mask w)

/-- The cocycle on triples of points. -/
def cochain : (Fin 3 → Fin 8 →₀ ℝ) → ℝ :=
  Function.extend (fun w : Fin 3 → Fin 8 => vert ∘ w) (fun w => (value w : ℝ)) 0

/-- The value on a triple of vertices. -/
theorem cochain_vert (w : Fin 3 → Fin 8) : cochain (vert ∘ w) = (value w : ℝ) :=
  Function.Injective.extend_apply
    (fun _ _ h => funext fun i => vert_injective (congrFun h i)) _ _ _

/-- The value off the triples of vertices. -/
theorem cochain_eq_zero {v : Fin 3 → Fin 8 →₀ ℝ} (h : ¬ ∃ w, v = vert ∘ w) : cochain v = 0 :=
  Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => h ⟨w, hw.symm⟩

/-- The cocycle vanishes off the triangles. -/
theorem cochain_not_face {v : Fin 3 → Fin 8 →₀ ℝ} (h : ¬ complex.IsOrderedFace v) :
    cochain v = 0 := by
  by_cases hw : ∃ w, v = vert ∘ w
  · obtain ⟨w, rfl⟩ := hw
    rw [cochain_vert, Int.cast_eq_zero]
    by_contra hne
    have hw := (by decide +kernel : ∀ w : Fin 3 → Fin 8, value w ≠ 0 →
      (∀ i j, w i = w j → i = j) ∧ InComplex w) w hne
    exact h (isOrderedFace_vert_comp (fun i j => hw.1 i j) hw.2)
  · exact cochain_eq_zero hw

/-- The labels of a triple lie in a tetrahedron of exactly one 4-simplex. -/
def InFree (w : Fin 3 → Fin 8) : Prop :=
  ∃ k, ∃ i : Fin 5, (∀ m, ∃ m', facet k (i.succAbove m') = w m) ∧
    ∀ l, (∀ m, ∃ j, facet l j = facet k (i.succAbove m)) → l = k

instance (w : Fin 3 → Fin 8) : Decidable (InFree w) := inferInstanceAs (Decidable (∃ _, _))

/-- A triangle of the boundary is such a triple. -/
theorem inFree_of_boundary {w : Fin 3 → Fin 8}
    (h : (complex.boundary 4).IsOrderedFace (vert ∘ w)) : InFree w := by
  obtain ⟨-, -, u, hu, htu, hcard, x, ⟨hx, hux, hxc⟩, huniq⟩ := h
  obtain ⟨u₀, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hu
  obtain ⟨x₀, ⟨-, k, hk⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hx
  rw [card_image_of_injective _ vert_injective] at hcard hxc
  rw [image_subset_image_iff vert_injective] at hux
  rw [← image_image, image_subset_image_iff vert_injective] at htu
  have hfc : ∀ l, (univ.image (facet l)).card = 5 := fun l => by
    rw [card_image_of_injective _ (facet_injective l), card_univ, Fintype.card_fin]
  obtain rfl : x₀ = univ.image (facet k) := eq_of_subset_of_card_le hk (by rw [hfc, hxc])
  have hne : (univ.image (facet k) \ u₀).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hux, hxc, hcard]
    norm_num
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hy1
  have hu₀ : u₀ = univ.image (facet k ∘ i.succAbove) := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := mem_image.1 (hux hz)
      rcases eq_or_ne j i with rfl | hji
      · exact absurd hz hy2
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
        exact mem_image.2 ⟨m, mem_univ _, rfl⟩
    · rw [hcard]
      exact card_image_le.trans (by simp)
  subst hu₀
  refine ⟨k, i, fun m => ?_, fun l hl => ?_⟩
  · obtain ⟨m', -, hm'⟩ := mem_image.1 (htu (mem_image_of_mem w (mem_univ m)))
    exact ⟨m', hm'⟩
  · have hmem : (univ.image (facet l)).image vert ∈ complex.faces :=
      (image_vert_mem_faces _).2 ⟨univ_nonempty.image _, l, Subset.rfl⟩
    have hsub : univ.image (facet k ∘ i.succAbove) ⊆ univ.image (facet l) := fun z hz => by
      obtain ⟨m, -, rfl⟩ := mem_image.1 hz
      obtain ⟨j, hj⟩ := hl m
      exact mem_image.2 ⟨j, mem_univ _, hj⟩
    have e := huniq _ ⟨hmem, image_subset_image hsub, by
      rw [card_image_of_injective _ vert_injective, hfc]⟩
    have e' := image_injective vert_injective e
    refine (by decide +kernel : ∀ k l, (∀ i, ∃ j, facet k i = facet l j) → k = l) l k fun j => ?_
    obtain ⟨j', -, hj'⟩ := mem_image.1 (e' ▸ mem_image_of_mem (facet l) (mem_univ j))
    exact ⟨j', hj'.symm⟩

/-- A triangle in a free tetrahedron is a triangle of the boundary. -/
theorem boundary_of_inFree {w : Fin 3 → Fin 8} (hw : Function.Injective w) (h : InFree w) :
    (complex.boundary 4).IsOrderedFace (vert ∘ w) := by
  obtain ⟨k, i, hwk, huniq⟩ := h
  have hface : InComplex w := ⟨k, fun m => (hwk m).elim fun m' hm' => ⟨_, hm'⟩⟩
  have hinj : Function.Injective (facet k ∘ i.succAbove) :=
    (facet_injective k).comp Fin.succAbove_right_injective
  refine ⟨vert_injective.comp hw, (isOrderedFace_vert_comp hw hface).2,
    univ.image (vert ∘ facet k ∘ i.succAbove),
    (isOrderedFace_vert_comp hinj ⟨k, fun m => ⟨_, rfl⟩⟩).2, ?_, ?_,
    univ.image (vert ∘ facet k), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨m, -, rfl⟩ := mem_image.1 hz
    obtain ⟨m', hm'⟩ := hwk m
    exact mem_image.2 ⟨m', mem_univ _, congrArg vert hm'⟩
  · rw [card_image_of_injective _ (vert_injective.comp hinj), card_univ, Fintype.card_fin]
  · exact (isOrderedFace_vert_comp (facet_injective k) ⟨k, fun j => ⟨j, rfl⟩⟩).2
  · intro z hz
    obtain ⟨m, -, rfl⟩ := mem_image.1 hz
    exact mem_image.2 ⟨_, mem_univ _, rfl⟩
  · rw [card_image_of_injective _ (vert_injective.comp (facet_injective k)), card_univ,
      Fintype.card_fin]
  · rintro y ⟨hy, hsub, hycard⟩
    obtain ⟨y₀, ⟨-, l, hl⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hy
    rw [card_image_of_injective _ vert_injective] at hycard
    obtain rfl : y₀ = univ.image (facet l) := eq_of_subset_of_card_le hl (by
      rw [card_image_of_injective _ (facet_injective l), card_univ, Fintype.card_fin, hycard])
    rw [← image_image, image_subset_image_iff vert_injective] at hsub
    rw [huniq l fun m => ?_, image_image]
    obtain ⟨j, -, hj⟩ := mem_image.1 (hsub (mem_image_of_mem _ (mem_univ m)))
    exact ⟨j, hj⟩

/-- The cocycle is zero on the triples in free tetrahedra. -/
theorem value_eq_zero_of_inFree {w : Fin 3 → Fin 8} (h : InFree w) : value w = 0 := by
  rcases (by decide +kernel : ∀ w : Fin 3 → Fin 8,
    value w = 0 ∨ ∃ t, ∀ m, ∃ m', w m' = triangle t m) w with h0 | ⟨t, ht⟩
  · exact h0
  · obtain ⟨k, i, hwk, huniq⟩ := h
    exact absurd ⟨k, i, fun m => (ht m).elim fun m' e => (hwk m').imp fun _ h => h.trans e, huniq⟩
      ((by decide +kernel : ∀ t, ¬ InFree (triangle t)) t)

/-- A triangle is one of the sixteen or lies in a free tetrahedron. -/
theorem exists_perm_or_inFree {w : Fin 3 → Fin 8} (hw : Function.Injective w) (h : InComplex w) :
    (∃ t, ∃ π : Equiv.Perm (Fin 3), w = triangle t ∘ π) ∨ InFree w := by
  have key : ∀ a b : Fin 8, a ≠ b → ∀ c, a ≠ c → b ≠ c → InComplex ![a, b, c] →
      (∃ t, ∀ m, ∃ m', triangle t m' = ![a, b, c] m) ∨ InFree ![a, b, c] := by decide +kernel
  have he : ![w 0, w 1, w 2] = w := FinVec.etaExpand_eq w
  have key' := key (w 0) (w 1) (hw.ne (by decide)) (w 2) (hw.ne (by decide)) (hw.ne (by decide))
    (by rwa [he])
  rw [he] at key'
  refine key'.imp_left fun ⟨t, ht⟩ => ?_
  choose p hp using ht
  have hpi : Function.Injective p := fun i j hij => hw (by rw [← hp i, ← hp j, hij])
  exact ⟨t, Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpi),
    funext fun i => (hp i).symm⟩

/-- The cocycle vanishes on the boundary. -/
theorem cochain_boundary {v : Fin 3 → Fin 8 →₀ ℝ} (h : (complex.boundary 4).IsOrderedFace v) :
    cochain v = 0 := by
  obtain ⟨w, rfl, -⟩ := exists_eq_vert_comp (⟨h.1, h.2.1⟩ : complex.IsOrderedFace v)
  rw [cochain_vert, Int.cast_eq_zero]
  exact value_eq_zero_of_inFree (inFree_of_boundary h)

/-- The cocycle alternates. -/
theorem cochain_comp_perm (v : Fin 3 → Fin 8 →₀ ℝ) (π : Equiv.Perm (Fin 3)) :
    cochain (v ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * cochain v := by
  by_cases hw : ∃ w, v = vert ∘ w
  · obtain ⟨w, rfl⟩ := hw
    rw [show (vert ∘ w) ∘ π = vert ∘ (w ∘ π) from rfl, cochain_vert, cochain_vert,
      ← Int.cast_mul, Int.cast_inj]
    exact (by decide +kernel : ∀ w : Fin 3 → Fin 8, ∀ π : Equiv.Perm (Fin 3),
      value (w ∘ π) = (Equiv.Perm.sign π : ℤ) * value w) w π
  · rw [cochain_eq_zero hw, mul_zero, cochain_eq_zero]
    rintro ⟨w, hwπ⟩
    exact hw ⟨w ∘ π.symm, funext fun i => by simpa using congrFun hwπ (π.symm i)⟩

/-- The coboundary of the cocycle vanishes on every tetrahedron. -/
theorem coboundary_cochain {u : Fin 4 → Fin 8 →₀ ℝ} (h : complex.IsOrderedFace u) :
    ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * cochain (u ∘ i.succAbove) = 0 := by
  obtain ⟨w, rfl, hinj, hc⟩ := exists_eq_vert_comp h
  have e : ∀ i : Fin 4, cochain ((vert ∘ w) ∘ i.succAbove) = (value (w ∘ i.succAbove) : ℝ) :=
    fun i => cochain_vert _
  simp only [e]
  have h0 := (by decide +kernel : ∀ a b : Fin 8, a ≠ b → ∀ c, a ≠ c → b ≠ c →
    ∀ d, a ≠ d → b ≠ d → c ≠ d →
      value ![b, c, d] - value ![a, c, d] + value ![a, b, d] - value ![a, b, c] = 0 ∨
        ¬ InComplex ![a, b, c, d])
    (w 0) (w 1) (hinj.ne (by decide)) (w 2) (hinj.ne (by decide)) (hinj.ne (by decide)) (w 3)
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
  replace h0 := h0.resolve_right (not_not.2 (by
    rwa [show ![w 0, w 1, w 2, w 3] = w from FinVec.etaExpand_eq w]))
  have e0 : w ∘ (0 : Fin 4).succAbove = ![w 1, w 2, w 3] := by funext m; fin_cases m <;> rfl
  have e1 : w ∘ (1 : Fin 4).succAbove = ![w 0, w 2, w 3] := by funext m; fin_cases m <;> rfl
  have e2 : w ∘ (2 : Fin 4).succAbove = ![w 0, w 1, w 3] := by funext m; fin_cases m <;> rfl
  have e3 : w ∘ (3 : Fin 4).succAbove = ![w 0, w 1, w 2] := by funext m; fin_cases m <;> rfl
  rw [Fin.sum_univ_four, e0, e1, e2, e3]
  norm_num
  have h1 : ((value ![w 1, w 2, w 3] - value ![w 0, w 2, w 3] + value ![w 0, w 1, w 3] -
      value ![w 0, w 1, w 2] : ℤ) : ℝ) = 0 := by rw [h0, Int.cast_zero]
  push_cast at h1
  linarith

/-- The cup square of the cocycle on the sixteen listings, summed over their reorderings. -/
theorem sum_value_eq : ∑ k : Fin 16, ∑ π : Equiv.Perm (Fin 5),
    facetSign k * (Equiv.Perm.sign π : ℤ) *
      (value ![facet k (π 0), facet k (π 1), facet k (π 2)] *
        value ![facet k (π 2), facet k (π 3), facet k (π 4)]) = 120 := by
  decide +kernel

section Uniqueness

variable {ψ : (Fin 3 → Fin 8 →₀ ℝ) → ℝ} (hf : ∀ v, ¬ complex.IsOrderedFace v → ψ v = 0)
  (hb : ∀ v, (complex.boundary 4).IsOrderedFace v → ψ v = 0)
  (hp : ∀ v (π : Equiv.Perm (Fin 3)), ψ (v ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * ψ v)
  (hc : ∀ u : Fin 4 → Fin 8 →₀ ℝ, complex.IsOrderedFace u →
    ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * ψ (u ∘ i.succAbove) = 0)

include hb in
/-- A relative cochain vanishes on a triple in a free tetrahedron. -/
theorem apply_boundary (w : Fin 3 → Fin 8)
    (h : (∀ i j, w i = w j → i = j) ∧ InFree w) : ψ (vert ∘ w) = 0 :=
  hb _ (boundary_of_inFree (fun i j => h.1 i j) h.2)

include hc in
/-- The cocycle equation on four labels. -/
theorem cocycle_four (a b c d : Fin 8)
    (h : (∀ i j, ![a, b, c, d] i = ![a, b, c, d] j → i = j) ∧ InComplex ![a, b, c, d]) :
    ψ (vert ∘ ![b, c, d]) - ψ (vert ∘ ![a, c, d]) + ψ (vert ∘ ![a, b, d]) -
      ψ (vert ∘ ![a, b, c]) = 0 := by
  have e := hc _ (isOrderedFace_vert_comp (fun i j => h.1 i j) h.2)
  rw [Fin.sum_univ_four] at e
  have e0 : (vert ∘ ![a, b, c, d]) ∘ (0 : Fin 4).succAbove = vert ∘ ![b, c, d] := by
    funext m; fin_cases m <;> rfl
  have e1 : (vert ∘ ![a, b, c, d]) ∘ (1 : Fin 4).succAbove = vert ∘ ![a, c, d] := by
    funext m; fin_cases m <;> rfl
  have e2 : (vert ∘ ![a, b, c, d]) ∘ (2 : Fin 4).succAbove = vert ∘ ![a, b, d] := by
    funext m; fin_cases m <;> rfl
  have e3 : (vert ∘ ![a, b, c, d]) ∘ (3 : Fin 4).succAbove = vert ∘ ![a, b, c] := by
    funext m; fin_cases m <;> rfl
  rw [e0, e1, e2, e3] at e
  norm_num at e
  linarith

include hb hc in
/-- A relative cocycle on the sixteen triangles is determined by its value on one of them. -/
theorem apply_triangle (t : Fin 16) :
    ψ (vert ∘ triangle t) = (value (triangle t) : ℝ) * ψ (vert ∘ ![3, 4, 5]) := by
  set r := ψ (vert ∘ ![3, 4, 5]) with hr
  have e0345 := cocycle_four hc 0 3 4 5 (by decide +kernel)
  rw [apply_boundary hb ![0, 4, 5] (by decide +kernel),
    apply_boundary hb ![0, 3, 4] (by decide +kernel)] at e0345
  have x035 : ψ (vert ∘ ![0, 3, 5]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e0356 := cocycle_four hc 0 3 5 6 (by decide +kernel)
  rw [apply_boundary hb ![3, 5, 6] (by decide +kernel),
    apply_boundary hb ![0, 3, 6] (by decide +kernel)] at e0356
  have x056 : ψ (vert ∘ ![0, 5, 6]) = ((1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e0357 := cocycle_four hc 0 3 5 7 (by decide +kernel)
  rw [apply_boundary hb ![3, 5, 7] (by decide +kernel),
    apply_boundary hb ![0, 5, 7] (by decide +kernel)] at e0357
  have x037 : ψ (vert ∘ ![0, 3, 7]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e0367 := cocycle_four hc 0 3 6 7 (by decide +kernel)
  rw [apply_boundary hb ![3, 6, 7] (by decide +kernel),
    apply_boundary hb ![0, 3, 6] (by decide +kernel)] at e0367
  have x067 : ψ (vert ∘ ![0, 6, 7]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e1345 := cocycle_four hc 1 3 4 5 (by decide +kernel)
  rw [apply_boundary hb ![1, 3, 5] (by decide +kernel),
    apply_boundary hb ![1, 3, 4] (by decide +kernel)] at e1345
  have x145 : ψ (vert ∘ ![1, 4, 5]) = ((1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e1456 := cocycle_four hc 1 4 5 6 (by decide +kernel)
  rw [apply_boundary hb ![4, 5, 6] (by decide +kernel),
    apply_boundary hb ![1, 5, 6] (by decide +kernel)] at e1456
  have x146 : ψ (vert ∘ ![1, 4, 6]) = ((1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e1457 := cocycle_four hc 1 4 5 7 (by decide +kernel)
  rw [apply_boundary hb ![4, 5, 7] (by decide +kernel),
    apply_boundary hb ![1, 4, 7] (by decide +kernel)] at e1457
  have x157 : ψ (vert ∘ ![1, 5, 7]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e1467 := cocycle_four hc 1 4 6 7 (by decide +kernel)
  rw [apply_boundary hb ![4, 6, 7] (by decide +kernel),
    apply_boundary hb ![1, 4, 7] (by decide +kernel)] at e1467
  have x167 : ψ (vert ∘ ![1, 6, 7]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e2345 := cocycle_four hc 2 3 4 5 (by decide +kernel)
  rw [apply_boundary hb ![2, 4, 5] (by decide +kernel),
    apply_boundary hb ![2, 3, 5] (by decide +kernel)] at e2345
  have x234 : ψ (vert ∘ ![2, 3, 4]) = ((1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e2346 := cocycle_four hc 2 3 4 6 (by decide +kernel)
  rw [apply_boundary hb ![3, 4, 6] (by decide +kernel),
    apply_boundary hb ![2, 4, 6] (by decide +kernel)] at e2346
  have x236 : ψ (vert ∘ ![2, 3, 6]) = ((1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e2347 := cocycle_four hc 2 3 4 7 (by decide +kernel)
  rw [apply_boundary hb ![3, 4, 7] (by decide +kernel),
    apply_boundary hb ![2, 3, 7] (by decide +kernel)] at e2347
  have x247 : ψ (vert ∘ ![2, 4, 7]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e2367 := cocycle_four hc 2 3 6 7 (by decide +kernel)
  rw [apply_boundary hb ![3, 6, 7] (by decide +kernel),
    apply_boundary hb ![2, 3, 7] (by decide +kernel)] at e2367
  have x267 : ψ (vert ∘ ![2, 6, 7]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e0135 := cocycle_four hc 0 1 3 5 (by decide +kernel)
  rw [apply_boundary hb ![1, 3, 5] (by decide +kernel),
    apply_boundary hb ![0, 1, 3] (by decide +kernel)] at e0135
  have x015 : ψ (vert ∘ ![0, 1, 5]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e0234 := cocycle_four hc 0 2 3 4 (by decide +kernel)
  rw [apply_boundary hb ![0, 3, 4] (by decide +kernel),
    apply_boundary hb ![0, 2, 4] (by decide +kernel)] at e0234
  have x023 : ψ (vert ∘ ![0, 2, 3]) = ((1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  have e1234 := cocycle_four hc 1 2 3 4 (by decide +kernel)
  rw [apply_boundary hb ![1, 3, 4] (by decide +kernel),
    apply_boundary hb ![1, 2, 3] (by decide +kernel)] at e1234
  have x124 : ψ (vert ∘ ![1, 2, 4]) = ((-1 : ℤ) : ℝ) * r := by
    push_cast; linarith
  rw [(by decide +kernel : ∀ t,
    value (triangle t) = ![-1, 1, -1, -1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1] t) t]
  fin_cases t
  · exact x015
  · exact x023
  · exact x035
  · exact x037
  · exact x056
  · exact x067
  · exact x124
  · exact x145
  · exact x146
  · exact x157
  · exact x167
  · exact x234
  · exact x236
  · exact x247
  · exact x267
  · simp [triangle, hr]

include hf hb hp hc in
/-- Every alternating relative cocycle is a multiple of the cocycle. -/
theorem eq_smul_cochain : ψ = ψ (vert ∘ ![3, 4, 5]) • cochain := by
  funext v
  show ψ v = ψ (vert ∘ ![3, 4, 5]) * cochain v
  by_cases hv : complex.IsOrderedFace v
  · obtain ⟨w, rfl, hinj, hcx⟩ := exists_eq_vert_comp hv
    rcases exists_perm_or_inFree hinj hcx with ⟨t, π, rfl⟩ | hfree
    · rw [show vert ∘ triangle t ∘ π = (vert ∘ triangle t) ∘ π from rfl, hp, cochain_comp_perm,
        cochain_vert, apply_triangle hb hc t]
      ring
    · rw [apply_boundary hb w ⟨fun i j h => hinj h, hfree⟩, cochain_vert,
        value_eq_zero_of_inFree hfree, Int.cast_zero, mul_zero]
  · rw [hf v hv, cochain_not_face hv, mul_zero]

end Uniqueness

end Geometry.SimplicialComplex.PuncturedProjectivePlane
