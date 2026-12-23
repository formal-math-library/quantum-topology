/-
Polyhedra as simplicial complexes of bounded size.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.LowDimensionalTopology.Tower.Subdivision
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Polyhedra as complexes

The hull of finitely many points of a finite-dimensional space is a union of simplices, and a
simplex is decided by the signs of the coordinates of an affine basis through its vertices.  So
finitely many hulls and finitely many affine functions have one triangulation of bounded size, with
every hull, and the frontier of their union, a subcomplex.  A map with pieces on the union is then
affine on each simplex.

## Main results

* `LowDimensionalTopology.Tower.exists_complex_of_hulls`: the common triangulation.
* `LowDimensionalTopology.Tower.exists_affine_of_signs`: a map with pieces is affine on its simplices.
* `LowDimensionalTopology.Tower.IsPolyhedronWith.exists_complex_affine`: **a polyhedron of space with a map
  affine on the simplices**.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : ι → E →ᵃ[ℝ] ℝ} {X Y : Set E}

/-- The closed unions of cells are stable under intersection. -/
theorem IsSignClosed.inter (hX : IsSignClosed φ X) (hY : IsSignClosed φ Y) :
    IsSignClosed φ (X ∩ Y) :=
  fun x hx y h => ⟨hX x hx.1 y h, hY x hx.2 y h⟩

/-- The closed unions of cells are stable under unions. -/
theorem isSignClosed_iUnion {J : Sort*} {Z : J → Set E} (h : ∀ j, IsSignClosed φ (Z j)) :
    IsSignClosed φ (⋃ j, Z j) := fun x hx y hy => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨j, h j x hj y hy⟩

/-- A closed union of cells of some of the functions is one of all of them. -/
theorem IsSignClosed.of_comp {κ : Type*} {e : κ → ι} (h : IsSignClosed (φ ∘ e) X) :
    IsSignClosed φ X :=
  fun x hx y hy => h x hx y fun i => hy (e i)

/-- The closure of a union of cells is a closed union of cells. -/
theorem isSignClosed_closure [Finite ι] [FiniteDimensional ℝ E] {C : Set E}
    (hC : ∀ x ∈ C, ∀ y, signsAt φ y = signsAt φ x → y ∈ C) : IsSignClosed φ (closure C) := by
  intro x hx y hxy
  -- nearby points are in cells with the point as a face
  obtain ⟨z, hzC, hz⟩ : ∃ z ∈ C, IsSignFace (signsAt φ z) (signsAt φ x) := by
    have hev : ∀ᶠ z in nhds x, IsSignFace (signsAt φ z) (signsAt φ x) := by
      refine Filter.eventually_all.2 fun i => ?_
      have hc : Continuous (φ i) := (φ i).continuous_of_finiteDimensional
      rcases lt_trichotomy (φ i x) 0 with h | h | h
      · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with z hz
        exact .inl (by simp [signsAt, sign_neg h, sign_neg hz])
      · exact Filter.Eventually.of_forall fun z => .inr (by simp [signsAt, h])
      · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with z hz
        exact .inl (by simp [signsAt, sign_pos h, sign_pos hz])
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.1 hx _ hev
    exact ⟨z, hzC, hz⟩
  have h : IsSignFace (signsAt φ z) (signsAt φ y) := hz.trans hxy
  have hy : y ∈ closure ((fun u : ℝ => AffineMap.lineMap z y u) '' Ico 0 1) := by
    refine image_closure_subset_closure_image (AffineMap.lineMap_continuous) ⟨1, ?_, by simp⟩
    rw [closure_Ico zero_ne_one]
    simp
  refine closure_mono ?_ hy
  rintro _ ⟨u, hu, rfl⟩
  exact hC z hzC _ (signsAt_lineMap h hu.1 hu.2)

/-- The points near which a closed union of cells is missed form one. -/
theorem IsSignClosed.closure_compl [Finite ι] [FiniteDimensional ℝ E] (hX : IsSignClosed φ X) :
    IsSignClosed φ (closure Xᶜ) :=
  isSignClosed_closure fun x hx y e hy => hx (hX y hy x (e ▸ IsSignFace.refl _))

/-- The frontier of a closed union of cells is one. -/
theorem IsSignClosed.frontier [Finite ι] [FiniteDimensional ℝ E] (hX : IsSignClosed φ X)
    (hc : IsClosed X) : IsSignClosed φ (frontier X) := by
  rw [frontier_eq_closure_inter_closure, hc.closure_eq]
  exact hX.inter hX.closure_compl

/-- A simplex is decided by the coordinates of an affine basis through its vertices. -/
theorem exists_coords [FiniteDimensional ℝ E] {u : Finset E}
    (hu : AffineIndependent ℝ ((↑) : u → E)) :
    ∃ ψ : Fin (Module.finrank ℝ E + 1) → E →ᵃ[ℝ] ℝ, IsSignClosed ψ (convexHull ℝ (u : Set E)) := by
  classical
  obtain ⟨s, hus, hsind, hspan⟩ : ∃ s, (u : Set E) ⊆ s ∧ AffineIndependent ℝ (Subtype.val : s → E) ∧
      affineSpan ℝ s = ⊤ := exists_subset_affineIndependent_affineSpan_eq_top hu
  let b : AffineBasis s ℝ E := ⟨Subtype.val, hsind, by rw [Subtype.range_coe]; exact hspan⟩
  have := b.finite
  have := Fintype.ofFinite s
  have hcard : Fintype.card s = Module.finrank ℝ E + 1 := b.card_eq_finrank_add_one
  let e : Fin (Module.finrank ℝ E + 1) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ x, x ∈ convexHull ℝ (u : Set E) ↔
      ∀ i : s, 0 ≤ b.coord i x ∧ ((i : E) ∉ u → b.coord i x = 0) := by
    intro x
    refine ⟨fun hx => fun i => ⟨?_, fun hi => ?_⟩, fun h => ?_⟩
    · have := convexHull_mono (s := (u : Set E)) (t := range b) (fun z hz => ⟨⟨z, hus hz⟩, rfl⟩) hx
      rw [b.convexHull_eq_nonneg_coord] at this
      exact this i
    · exact convexHull_min (t := b.coord i ⁻¹' {0}) (fun z hz => by
        obtain ⟨j, rfl⟩ : ∃ j : s, b j = z := ⟨⟨z, hus hz⟩, rfl⟩
        exact b.coord_apply_ne fun e => hi (e ▸ hz)) ((convex_singleton 0).affine_preimage _) hx
    · have hsum := b.sum_coord_apply_eq_one x
      have hcomb := b.affineCombination_coord_eq_self x
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hcomb
      rw [← hcomb, ← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter fun i : s => (i : E) ∈ u))
        fun i _ hi => by rw [(h i).2 (by simpa using hi), zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => (h i).1) ?_ fun i hi => ?_
      · rw [← hsum]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => (h i).2 (by simpa using hi)
      · exact subset_convexHull ℝ _ ((Finset.mem_filter.1 hi).2 : (i : E) ∈ u)
  refine ⟨fun j => b.coord (e j), fun x hx y hy => (hmem y).2 fun i => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  obtain ⟨h0, hz⟩ := (hmem x).1 hx (e j)
  rcases hy j with hyj | hyj <;> simp only [signsAt] at hyj
  · refine ⟨?_, fun hi => ?_⟩
    · rcases h0.lt_or_eq with l | l
      · rw [sign_pos l] at hyj
        exact (sign_eq_one_iff.1 hyj).le
      · rw [← l, sign_zero] at hyj
        exact (sign_eq_zero_iff.1 hyj).ge
    · rw [hz hi, sign_zero] at hyj
      exact sign_eq_zero_iff.1 hyj
  · exact ⟨(sign_eq_zero_iff.1 hyj).ge, fun _ => sign_eq_zero_iff.1 hyj⟩

/-- The hull of at most `d` points is decided by `2 ^ d` affine bases. -/
theorem exists_hull_coords [FiniteDimensional ℝ E] {d : ℕ} {S : Finset E} (hS : S.card ≤ d) :
    ∃ ψ : Fin (2 ^ d * (Module.finrank ℝ E + 1)) → E →ᵃ[ℝ] ℝ,
      IsSignClosed ψ (convexHull ℝ (S : Set E)) := by
  classical
  set I := S.powerset.filter fun u : Finset E => AffineIndependent ℝ ((↑) : u → E)
  have hI : I.card ≤ 2 ^ d := (Finset.card_filter_le _ _).trans
    (by rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hS)
  choose ψ hψ using fun u : I => exists_coords (Finset.mem_filter.1 u.2).2
  let e := (Fintype.equivFin I).trans (finCongr (Fintype.card_coe I))
  refine ⟨fun q => if h : ((finProdFinEquiv.symm q).1 : ℕ) < I.card then
    ψ (e.symm ⟨_, h⟩) (finProdFinEquiv.symm q).2 else AffineMap.const ℝ E 0, ?_⟩
  have hhull : convexHull ℝ (S : Set E) = ⋃ u : I, convexHull ℝ ((u : Finset E) : Set E) := by
    ext x
    rw [convexHull_eq_union]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨t, ht, hind, hx⟩
      exact ⟨⟨t, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (by exact_mod_cast ht), hind⟩⟩, hx⟩
    · rintro ⟨⟨t, ht⟩, hx⟩
      obtain ⟨ht, hind⟩ := Finset.mem_filter.1 ht
      exact ⟨t, by exact_mod_cast Finset.mem_powerset.1 ht, hind, hx⟩
  rw [hhull]
  refine isSignClosed_iUnion fun u => IsSignClosed.of_comp
    (e := fun j => finProdFinEquiv (Fin.castLE hI (e u), j)) ?_
  convert hψ u using 1
  funext j
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Fin.val_castLE, dif_pos (e u).isLt,
    Fin.eta]

/-- **The triangulation of finitely many hulls**, adapted to given functions: its size is bounded in
their numbers, each hull and the frontier of the union are subcomplexes, and each function has one
weak sign on each simplex. -/
theorem exists_complex_of_hulls [FiniteDimensional ℝ E] {J : Type*} [Fintype J] [Fintype ι]
    {d : ℕ} (S : J → Finset E) (hS : ∀ j, (S j).card ≤ d) (φ : ι → E →ᵃ[ℝ] ℝ) :
    ∃ T : Finset (Finset E),
      T.card ≤ ((2 * (Fintype.card J * (2 ^ d * (Module.finrank ℝ E + 1)) + Fintype.card ι) + 1) ^
        Module.finrank ℝ E + 1) ^ (Module.finrank ℝ E + 1) ∧
      (∀ s ∈ T, s.Nonempty ∧ s.card ≤ Module.finrank ℝ E + 1 ∧
        AffineIndependent ℝ ((↑) : s → E) ∧ (∀ u ⊆ s, u.Nonempty → u ∈ T) ∧
        ∃ a ∈ s, ∀ x ∈ convexHull ℝ (s : Set E), IsSignFace (signsAt φ a) (signsAt φ x) ∧
          ∀ u : ℝ, 0 ≤ u → u < 1 → signsAt φ (AffineMap.lineMap a x u) = signsAt φ a) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ u)) ∧
      (⋃ j, convexHull ℝ (S j : Set E)) = ⋃ s ∈ T, convexHull ℝ (s : Set E) ∧
      (∀ j, ∀ x ∈ convexHull ℝ (S j : Set E), ∃ s ∈ T,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (S j : Set E) ∧ x ∈ convexHull ℝ (s : Set E)) ∧
      ∀ x ∈ frontier (⋃ j, convexHull ℝ (S j : Set E)), ∃ s ∈ T,
        convexHull ℝ (s : Set E) ⊆ frontier (⋃ j, convexHull ℝ (S j : Set E)) ∧
          x ∈ convexHull ℝ (s : Set E) := by
  classical
  choose ψ hψ using fun j => exists_hull_coords (hS j)
  let Φ : (J × Fin (2 ^ d * (Module.finrank ℝ E + 1))) ⊕ ι → E →ᵃ[ℝ] ℝ :=
    Sum.elim (fun q => ψ q.1 q.2) φ
  have hj : ∀ j, IsSignClosed Φ (convexHull ℝ (S j : Set E)) := fun j =>
    IsSignClosed.of_comp (e := fun q => Sum.inl (j, q)) (hψ j)
  set X := ⋃ j, convexHull ℝ (S j : Set E)
  have hX : IsSignClosed Φ X := isSignClosed_iUnion hj
  have hcomp : IsCompact X := isCompact_iUnion fun j => (S j).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨T, hcard, hT, hglue, hsub⟩ := exists_sign_triangulation hX hcomp.isBounded
  refine ⟨T, ?_, fun s hs => ?_, hglue, Subset.antisymm (fun x hx => ?_) ?_, fun j x hx => ?_,
    fun x hx => ?_⟩
  · simpa [Φ, Fintype.card_sum, Fintype.card_prod] using hcard
  · obtain ⟨hne, hind, hdown, -, a, ha, hsign⟩ := hT s hs
    refine ⟨hne, ?_, hind, hdown, a, ha, fun x hx => ?_⟩
    · have := hind.card_le_finrank_succ
      rw [Fintype.card_coe] at this
      exact this.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    · have h : IsSignFace (signsAt φ a) (signsAt φ x) := fun i => hsign x hx (.inr i)
      exact ⟨h, fun u h0 h1 => signsAt_lineMap h h0 h1⟩
  · obtain ⟨s, hs, -, hxs⟩ := (hsub X subset_rfl hX).2 x hx
    exact mem_iUnion₂.2 ⟨s, hs, hxs⟩
  · exact iUnion₂_subset fun s hs => (hsub X subset_rfl hX).1 s hs (hT s hs).2.2.2.1
  · have h := hsub _ (subset_iUnion (fun j => convexHull ℝ (S j : Set E)) j) (hj j)
    obtain ⟨s, hs, hsY, hxs⟩ := h.2 x hx
    exact ⟨s, hs, h.1 s hs hsY, hxs⟩
  · have h := hsub _ hcomp.isClosed.frontier_subset (hX.frontier hcomp.isClosed)
    obtain ⟨s, hs, hsY, hxs⟩ := h.2 x hx
    exact ⟨s, hs, h.1 s hs hsY, hxs⟩

/-- A map that is affine on the preconnected sets of constant signs, and continuous on a convex
set of faces of the cell of one of its points, is affine on the convex set. -/
theorem exists_affine_of_signs [FiniteDimensional ℝ E] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : E → W} {C : Set E} {a : E}
    (hφ : ∀ Z ⊆ X, Z.Nonempty → IsPreconnected Z → ContinuousOn f Z →
      (∀ q, (∀ x ∈ Z, 0 < φ q x) ∨ (∀ x ∈ Z, φ q x < 0) ∨ ∀ x ∈ Z, φ q x = 0) →
        ∃ A : E →ᵃ[ℝ] W, EqOn f A Z)
    (hC : Convex ℝ C) (hCX : C ⊆ X) (hc : ContinuousOn f C) (ha : a ∈ C)
    (hsign : ∀ x ∈ C, IsSignFace (signsAt φ a) (signsAt φ x)) :
    ∃ A : E →ᵃ[ℝ] W, EqOn f A C := by
  set Z := {x ∈ C | signsAt φ x = signsAt φ a}
  have hseg : ∀ x ∈ C, ∀ u ∈ Ico (0 : ℝ) 1, AffineMap.lineMap a x u ∈ Z := fun x hx u hu =>
    ⟨hC.lineMap_mem ha hx ⟨hu.1, hu.2.le⟩, signsAt_lineMap (hsign x hx) hu.1 hu.2⟩
  obtain ⟨A, hA⟩ := hφ Z ((sep_subset _ _).trans hCX) ⟨a, ha, rfl⟩
    (Convex.isPreconnected <| convex_iff_segment_subset.2 fun x hx y hy => by
      rw [segment_eq_image_lineMap]
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨hC.lineMap_mem hx.1 hy.1 hu, ?_⟩
      rcases hu.2.lt_or_eq with hu1 | rfl
      · rw [signsAt_lineMap (by rw [hx.2, hy.2]; exact IsSignFace.refl _) hu.1 hu1, hx.2]
      · rw [AffineMap.lineMap_apply_one, hy.2])
    (hc.mono (sep_subset _ _)) fun q => by
      rcases SignType.trichotomy (signsAt φ a q) with e | e | e
      · exact .inr (.inl fun x hx => sign_eq_neg_one_iff.1 ((congrFun hx.2 q).trans e))
      · exact .inr (.inr fun x hx => sign_eq_zero_iff.1 ((congrFun hx.2 q).trans e))
      · exact .inl fun x hx => sign_eq_one_iff.1 ((congrFun hx.2 q).trans e)
  refine ⟨A, hA.of_subset_closure hc A.continuous_of_finiteDimensional.continuousOn
    (sep_subset _ _) fun x hx => ?_⟩
  have hx1 : x ∈ closure ((fun u : ℝ => AffineMap.lineMap a x u) '' Ico 0 1) := by
    refine image_closure_subset_closure_image AffineMap.lineMap_continuous ⟨1, ?_, by simp⟩
    rw [closure_Ico zero_ne_one]
    simp
  refine closure_mono ?_ hx1
  rintro _ ⟨u, hu, rfl⟩
  exact hseg x hx u hu

/-- **A polyhedron of space as a complex.**  A polyhedron of size `t` with a continuous map of `K`
pieces into a `w`-dimensional space is a complex with at most `(128 t + 2 w K ^ 2 + 2) ^ 12`
simplices on each of which the map is affine, and the frontier is a subcomplex. -/
theorem IsPolyhedronWith.exists_complex_affine {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {t K : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → W}
    (hX : IsPolyhedronWith t X) (hf : HasPiecesOn K f X) (hc : ContinuousOn f X) :
    ∃ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))),
      T.card ≤ (128 * t + 2 * (Module.finrank ℝ W * K ^ 2) + 2) ^ 12 ∧
      (∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
        AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
        (∀ u ⊆ s, u.Nonempty → u ∈ T) ∧
        ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W, EqOn f A (convexHull ℝ (s : Set _))) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (u : Set _) ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) ∧
      X = ⋃ s ∈ T, convexHull ℝ (s : Set _) ∧
      ∀ x ∈ frontier X, ∃ s ∈ T,
        convexHull ℝ (s : Set _) ⊆ frontier X ∧ x ∈ convexHull ℝ (s : Set _) := by
  classical
  obtain ⟨r, hr, P, rfl⟩ := hX
  obtain ⟨ψ, hψ⟩ := hf.exists_functions
  obtain ⟨T, hcard, hT, hglue, hun, -, hfr⟩ := exists_complex_of_hulls (d := 4)
    (fun i => Finset.univ.image (P i))
    (fun i => Finset.card_image_le.trans (Finset.card_fin 4).le) ψ
  simp only [Finset.coe_image, Finset.coe_univ, image_univ] at hun hfr
  refine ⟨T, hcard.trans ?_, fun s hs => ?_, hglue, hun, hfr⟩
  · simp only [Fintype.card_fin, finrank_euclideanSpace]
    rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
    refine Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.pow_le_pow_left
      (?_ : _ ≤ 128 * t + 2 * (Module.finrank ℝ W * K ^ 2) + 1) 3) 1).trans
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) three_ne_zero)) 4
    omega
  · obtain ⟨hne, hc4, hind, hdown, a, ha, hsign⟩ := hT s hs
    refine ⟨hne, by simpa using hc4, hind, hdown, ?_⟩
    have hsX : convexHull ℝ (s : Set _) ⊆ ⋃ i, convexHull ℝ (range (P i)) := by
      rw [hun]
      exact subset_iUnion₂_of_subset s hs subset_rfl
    exact exists_affine_of_signs hψ (convex_convexHull ℝ _) hsX (hc.mono hsX)
      (subset_convexHull ℝ _ ha) fun x hx => (hsign x hx).1

end LowDimensionalTopology.Tower
