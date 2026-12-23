/-
Tests for the Haken normal cone and minimal vertex solutions.
-/
import Canon.NormalSurface.Cone
import Canon.Lemmas.NormalSurface.FacetComplex
import Canon.Lemmas.NormalSurface.DiscCut
import Canon.Lemmas.NormalSurface.VertexBound
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

namespace NormalSurface

namespace ConeSanity

/-! ### The seven disc types of a tetrahedron -/

/-- Type `2` is the triangle cutting off the vertex of rank `2`. -/
theorem discCut_triangle : discCut ({0, 1, 2, 3} : Finset (Fin 4)) 2 = {2} := by decide

/-- Type `0` is the triangle at the least vertex. -/
theorem discCut_zero : discCut ({0, 1, 2, 3} : Finset (Fin 4)) 0 = {0} := by decide

/-- Type `5` is the quadrilateral separating the vertices of rank `0` and `2` from the others. -/
theorem discCut_quadrilateral : discCut ({0, 1, 2, 3} : Finset (Fin 4)) 5 = {0, 2} := by decide

/-- Ranks are taken inside the tetrahedron, not in the ambient vertex set. -/
theorem discCut_rank : discCut ({1, 3, 4, 5} : Finset (Fin 6)) 1 = {3} ∧
    discCut ({1, 3, 4, 5} : Finset (Fin 6)) 6 = {1, 5} := by decide

/-- The four triangle types cut off one vertex each, the three quadrilateral types two. -/
theorem card_discCut : ∀ k : Fin 7,
    (discCut ({0, 1, 2, 3} : Finset (Fin 4)) k).card = if (k : ℕ) < 4 then 1 else 2 := by decide

/-- The seven disc types are the seven ways to split the four vertices into two nonempty sets:
every nonempty proper subset of the vertices is a side of exactly one disc type. -/
theorem card_discCut_eq : ∀ A : Finset (Fin 4), A ≠ ∅ → A ≠ Finset.univ →
    (Finset.univ.filter fun k : Fin 7 =>
      discCut Finset.univ k = A ∨ discCut Finset.univ k = Finset.univ \ A).card = 1 := by
  decide

/-- In a triangle `F` of the tetrahedron, the arcs cutting off a corner `u` come from exactly two
of the seven disc types. -/
theorem card_arc_types : ∀ F : Finset (Fin 4), F.card = 3 → ∀ u ∈ F,
    (Finset.univ.filter fun k : Fin 7 =>
      discCut Finset.univ k ∩ F = {u} ∨ F \ discCut Finset.univ k = {u}).card = 2 := by
  decide

/-- The two disc types with an arc cutting off the corner `1` of the triangle `{0, 1, 2}`: the
triangle at `1`, and the quadrilateral separating `1` and the fourth vertex `3` from `0` and
`2`. -/
theorem arc_types_example :
    (Finset.univ.filter fun k : Fin 7 =>
      discCut (Finset.univ : Finset (Fin 4)) k ∩ {0, 1, 2} = {1} ∨
        {0, 1, 2} \ discCut (Finset.univ : Finset (Fin 4)) k = {1}) = {1, 5} := by
  decide

/-! ### The Haken cone -/

/-- `7t` coordinates: seven for each tetrahedron. -/
theorem card_coordinates {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    Nat.card ({s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7) =
      7 * Nat.card {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} := by
  rw [Nat.card_prod, Nat.card_fin, mul_comm]

/-- The Haken cone contains no line: it is a pointed cone in the strict sense. -/
theorem eq_zero_of_mem_of_neg_mem {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ}
    (hx : x ∈ hakenCone K) (hx' : -x ∈ hakenCone K) : x = 0 := by
  funext i
  have h1 := hx.1 i
  have h2 := hx'.1 i
  simp only [Pi.neg_apply] at h2
  simp only [Pi.zero_apply]
  linarith

/-- With a single tetrahedron there is nothing to match. -/
theorem isMatching_top (x : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧
    s.card = 4} × Fin 7 → ℝ) : IsMatching ⊤ x := by
  intro s s' F _ _ _ u _
  rw [eq_tetTop s, eq_tetTop s']

/-- The Haken cone of a single tetrahedron is the nonnegative orthant of `ℝ⁷`. -/
theorem mem_hakenCone_top (x : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧
    s.card = 4} × Fin 7 → ℝ) : x ∈ hakenCone ⊤ ↔ ∀ i, 0 ≤ x i :=
  ⟨fun h => h.1, fun h => ⟨h, isMatching_top x⟩⟩

/-- A vector with a negative coordinate is not in the cone. -/
theorem neg_notMem :
    (fun _ => -1 : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧
      s.card = 4} × Fin 7 → ℝ) ∉ hakenCone ⊤ := by
  intro h
  have := h.1 (tetTop, 0)
  norm_num at this


/-! ### Two tetrahedra with a common face -/

/-- The arcs in the common triangle `{1, 2, 3}` of `twoTetrahedra` that cut off a corner, counted
from the first tetrahedron: they lie on the triangles at that corner and on the quadrilaterals
that separate it, together with the vertex `0`, from the other two corners. -/
theorem arcCount_tetA
    (x : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) :
    arcCount twoTetrahedra x tetA {1, 2, 3} 1 = x (tetA, 1) + x (tetA, 4) ∧
    arcCount twoTetrahedra x tetA {1, 2, 3} 2 = x (tetA, 2) + x (tetA, 5) ∧
    arcCount twoTetrahedra x tetA {1, 2, 3} 3 = x (tetA, 3) + x (tetA, 6) :=
  NormalSurface.arcCount_tetA x

/-- The same arcs counted from the second tetrahedron, where the corners `1, 2, 3` have the
ranks `0, 1, 2`. -/
theorem arcCount_tetB
    (x : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) :
    arcCount twoTetrahedra x tetB {1, 2, 3} 1 = x (tetB, 0) + x (tetB, 6) ∧
    arcCount twoTetrahedra x tetB {1, 2, 3} 2 = x (tetB, 1) + x (tetB, 5) ∧
    arcCount twoTetrahedra x tetB {1, 2, 3} 3 = x (tetB, 2) + x (tetB, 4) :=
  NormalSurface.arcCount_tetB x

/-- The Haken cone of two tetrahedra glued along a triangle: nonnegative vectors of `ℝ¹⁴` subject
to three matching equations, one for each corner of the common triangle. -/
theorem mem_hakenCone_twoTetrahedra
    (x : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) :
    x ∈ hakenCone twoTetrahedra ↔ (∀ i, 0 ≤ x i) ∧
      x (tetA, 1) + x (tetA, 4) = x (tetB, 0) + x (tetB, 6) ∧
      x (tetA, 2) + x (tetA, 5) = x (tetB, 1) + x (tetB, 5) ∧
      x (tetA, 3) + x (tetA, 6) = x (tetB, 2) + x (tetB, 4) :=
  NormalSurface.mem_hakenCone_twoTetrahedra x

/-- The link of the vertex `1` of `twoTetrahedra`, made of the triangle at `1` in each tetrahedron,
satisfies the matching equations. -/
theorem vertexLink_mem :
    (Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1 :
      {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) ∈
        hakenCone twoTetrahedra :=
  NormalSurface.vertexLink_mem

/-- A single triangle in one tetrahedron does not match across the common face. -/
theorem single_notMem :
    (Pi.single (tetA, 1) 1 :
      {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) ∉
        hakenCone twoTetrahedra := by
  rw [mem_hakenCone_twoTetrahedra]
  rintro ⟨-, h, -, -⟩
  simp [tetA_ne_tetB.symm] at h

/-- The triangle at `1` in the first tetrahedron and the triangle at `2` in the second one: each
has one arc in the common face, but the two arcs cut off different corners. -/
theorem mismatch_notMem :
    (Pi.single (tetA, 1) 1 + Pi.single (tetB, 1) 1 :
      {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) ∉
        hakenCone twoTetrahedra := by
  rw [mem_hakenCone_twoTetrahedra]
  rintro ⟨-, h, -, -⟩
  simp [tetA_ne_tetB, tetA_ne_tetB.symm] at h

/-! ### Minimal vertex solutions -/

/-- Points of the ray spanned by `v`. -/
theorem mem_hull_singleton {ι : Type*} {v x : ι → ℝ} :
    x ∈ PointedCone.hull ℝ {v} ↔ ∃ c : ℝ, 0 ≤ c ∧ x = c • v :=
  NormalSurface.mem_hull_singleton

/-- A minimal vertex solution lies in the cone. -/
theorem IsMinimalVertexSolution.mem {ι : Type*} {C : PointedCone ℝ (ι → ℝ)} {v : ι → ℤ}
    (h : IsMinimalVertexSolution C v) : (fun i => (v i : ℝ)) ∈ C :=
  h.2.1.le (Submodule.subset_span (Set.mem_singleton _))

/-- The least nonzero integral point of a ray is unique: two minimal vertex solutions on the same
ray are equal. -/
theorem IsMinimalVertexSolution.eq_of_mem_hull {ι : Type*} {C : PointedCone ℝ (ι → ℝ)}
    {v w : ι → ℤ} (hv : IsMinimalVertexSolution C v) (hw : IsMinimalVertexSolution C w)
    (h : (fun i => (w i : ℝ)) ∈ PointedCone.hull ℝ {fun i => (v i : ℝ)}) : w = v := by
  obtain ⟨m, hm⟩ := hv.2.2 w h
  -- `v` lies on the ray of `w` as well
  have hv' : (fun i => (v i : ℝ)) ∈ PointedCone.hull ℝ {fun i => (w i : ℝ)} := by
    obtain ⟨c, hc, hcw⟩ := mem_hull_singleton.mp h
    have hw0 : w ≠ 0 := hw.1
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hw0
      funext i
      have := congrFun hcw i
      simp only [zero_smul, Pi.zero_apply] at this
      exact_mod_cast this
    refine mem_hull_singleton.mpr ⟨c⁻¹, inv_nonneg.mpr hc, ?_⟩
    rw [hcw, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  obtain ⟨m', hm'⟩ := hw.2.2 v hv'
  -- `w = m • v` and `v = m' • w`, with `v ≠ 0`
  have hv0 : v ≠ 0 := hv.1
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext hcon)
  have h1 : w i = m * v i := by
    have := congrFun hm i
    simpa using this
  have h2 : v i = m' * w i := by
    have := congrFun hm' i
    simpa using this
  have h3 : (m' : ℤ) * m = 1 := by
    have : v i = (m' * m) * v i := by
      calc v i = m' * w i := h2
        _ = m' * (m * v i) := by rw [h1]
        _ = (m' * m) * v i := by ring
    have h4 : ((m' : ℤ) * m - 1) * v i = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · linarith
    · exact absurd h5 hi
  have hm1 : m = 1 := by
    have : m' * m = 1 := by exact_mod_cast h3
    exact Nat.eq_one_of_mul_eq_one_left this
  rw [hm, hm1, one_smul]

/-- A minimal vertex solution is not the sum of two nonzero integral points of the cone: it
belongs to the minimal Hilbert basis. -/
theorem IsMinimalVertexSolution.ne_add {ι : Type*} {C : PointedCone ℝ (ι → ℝ)} {v v₁ v₂ : ι → ℤ}
    (hv : IsMinimalVertexSolution C v) (h₁ : (fun i => (v₁ i : ℝ)) ∈ C)
    (h₂ : (fun i => (v₂ i : ℝ)) ∈ C) (h₁0 : v₁ ≠ 0) (h₂0 : v₂ ≠ 0) : v ≠ v₁ + v₂ := by
  intro h
  have hsum : (fun i => (v₁ i : ℝ)) + (fun i => (v₂ i : ℝ)) ∈
      PointedCone.hull ℝ {fun i => (v i : ℝ)} := by
    have : (fun i => (v₁ i : ℝ)) + (fun i => (v₂ i : ℝ)) = fun i => (v i : ℝ) := by
      funext i; simp [h]
    rw [this]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨m₁, hm₁⟩ := hv.2.2 v₁ (hv.2.1.mem_of_add_mem_left h₁ h₂ hsum)
  obtain ⟨m₂, hm₂⟩ := hv.2.2 v₂ (hv.2.1.mem_of_add_mem_right h₁ h₂ hsum)
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv.1 (funext hcon)
  have e₁ : v₁ i = m₁ * v i := by rw [hm₁]; simp
  have e₂ : v₂ i = m₂ * v i := by rw [hm₂]; simp
  have h3 : v i = (m₁ + m₂ : ℕ) * v i := by
    have := congrFun h i
    simp only [Pi.add_apply] at this
    push_cast
    linarith
  have h4 : ((m₁ + m₂ : ℕ) : ℤ) = 1 := by
    have h5 : (((m₁ + m₂ : ℕ) : ℤ) - 1) * v i = 0 := by linarith
    rcases mul_eq_zero.mp h5 with h6 | h6
    · linarith
    · exact absurd h6 hi
  have h7 : m₁ + m₂ = 1 := by exact_mod_cast h4
  have h8 : m₁ = 0 ∨ m₂ = 0 := by omega
  rcases h8 with h9 | h9
  · exact h₁0 (by rw [hm₁, h9, zero_smul])
  · exact h₂0 (by rw [hm₂, h9, zero_smul])

/-- An integral vector with a coordinate `1` whose ray is a face is a minimal vertex solution. -/
theorem isMinimalVertexSolution_of_coord_one {ι : Type*} {C : PointedCone ℝ (ι → ℝ)} {v : ι → ℤ}
    (i₀ : ι) (h1 : v i₀ = 1) (hface : (PointedCone.hull ℝ {fun i => (v i : ℝ)}).IsFaceOf C) :
    IsMinimalVertexSolution C v :=
  NormalSurface.isMinimalVertexSolution_of_coord_one i₀ h1 hface


/-- In a nonnegative orthant, the unit vectors are minimal vertex solutions. -/
theorem isMinimalVertexSolution_single {ι : Type*} [DecidableEq ι] {C : PointedCone ℝ (ι → ℝ)}
    (hC : ∀ x, x ∈ C ↔ ∀ i, 0 ≤ x i) (i : ι) :
    IsMinimalVertexSolution C (Pi.single i 1) := by
  have hcast : (fun j => ((Pi.single i 1 : ι → ℤ) j : ℝ)) = Pi.single i (1 : ℝ) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrFun h i
    simp at this
  · rw [hcast]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_hull_singleton.mp hx
      rw [hC]
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hc
      · simp [Pi.single_eq_of_ne hj]
    · intro x y a hx hy ha hxy
      obtain ⟨c, hc, hcxy⟩ := mem_hull_singleton.mp hxy
      rw [hC] at hx hy
      refine mem_hull_singleton.mpr ⟨x i, hx i, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · have := congrFun hcxy j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj, mul_zero]
          at this
        have h1 := hx j
        have h2 := hy j
        have h3 : a * x j = 0 := by nlinarith [mul_nonneg ha.le h1]
        have h4 : x j = 0 := by
          rcases mul_eq_zero.mp h3 with h | h
          · exact absurd h ha.ne'
          · exact h
        simp [Pi.single_eq_of_ne hj, h4]
  · intro w hw
    rw [hcast] at hw
    obtain ⟨c, hc, hcw⟩ := mem_hull_singleton.mp hw
    have hwi : (0 : ℝ) ≤ w i := by
      have := congrFun hcw i
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
      rw [this]; exact hc
    have hwi' : 0 ≤ w i := by exact_mod_cast hwi
    refine ⟨(w i).toNat, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp [Int.toNat_of_nonneg hwi']
    · have := congrFun hcw j
      simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero] at this
      have h0 : w j = 0 := by exact_mod_cast this
      simp [Pi.single_eq_of_ne hj, h0]

/-- In a nonnegative orthant, the minimal vertex solutions are exactly the unit vectors. -/
theorem isMinimalVertexSolution_orthant_iff {ι : Type*} [DecidableEq ι]
    {C : PointedCone ℝ (ι → ℝ)} (hC : ∀ x, x ∈ C ↔ ∀ i, 0 ≤ x i) (v : ι → ℤ) :
    IsMinimalVertexSolution C v ↔ ∃ i, v = Pi.single i 1 := by
  constructor
  · intro hv
    have hvC := (hC _).mp (IsMinimalVertexSolution.mem hv)
    have hv0 : v ≠ 0 := hv.1
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv0 (funext hcon)
    have hpos : 0 < v i := lt_of_le_of_ne (by exact_mod_cast hvC i) (Ne.symm hi)
    -- split `v` into its `i`-th part and the rest
    set x : ι → ℝ := Pi.single i (v i : ℝ) with hx
    set y : ι → ℝ := fun j => if j = i then 0 else (v j : ℝ) with hy
    have hxC : x ∈ C := by
      rw [hC]; intro j
      by_cases hj : j = i
      · subst hj; simpa [hx] using hvC j
      · simp [hx, Pi.single_eq_of_ne hj]
    have hyC : y ∈ C := by
      rw [hC]; intro j
      by_cases hj : j = i
      · simp [hy, hj]
      · simpa [hy, hj] using hvC j
    have hxy : x + y = fun j => (v j : ℝ) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hx, hy]
      · simp [hx, hy, hj]
    have hxF : x ∈ PointedCone.hull ℝ {fun j => (v j : ℝ)} :=
      hv.2.1.mem_of_add_mem_left hxC hyC (by
        rw [hxy]; exact Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨c, hc, hcx⟩ := mem_hull_singleton.mp hxF
    have hc1 : c = 1 := by
      have := congrFun hcx i
      simp only [hx, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at this
      have hvi : (v i : ℝ) ≠ 0 := by exact_mod_cast hi
      field_simp at this
      linarith
    have hrest : ∀ j, j ≠ i → v j = 0 := by
      intro j hj
      have := congrFun hcx j
      simp only [hx, Pi.single_eq_of_ne hj, Pi.smul_apply, smul_eq_mul, hc1, one_mul] at this
      exact_mod_cast this.symm
    -- so `v = (v i) • e_i`; minimality gives `v i = 1`
    have hsingle : (fun j => ((Pi.single i 1 : ι → ℤ) j : ℝ)) ∈
        PointedCone.hull ℝ {fun j => (v j : ℝ)} := by
      refine mem_hull_singleton.mpr ⟨(v i : ℝ)⁻¹, inv_nonneg.mpr (by exact_mod_cast hpos.le), ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj
        have hvi : (v j : ℝ) ≠ 0 := by exact_mod_cast hi
        simp [inv_mul_cancel₀ hvi]
      · simp [Pi.single_eq_of_ne hj, hrest j hj]
    obtain ⟨m, hm⟩ := hv.2.2 _ hsingle
    have hmi : (1 : ℤ) = m * v i := by
      have := congrFun hm i
      simpa using this
    have hvi1 : v i = 1 := by
      have h1 : v i ∣ 1 := ⟨m, by rw [hmi]; ring⟩
      exact Int.eq_one_of_dvd_one hpos.le h1
    refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [hvi1]
    · simp [Pi.single_eq_of_ne hj, hrest j hj]
  · rintro ⟨i, rfl⟩
    exact isMinimalVertexSolution_single hC i

/-- The minimal vertex solutions of the Haken cone of a single tetrahedron are the seven unit
vectors: one elementary disc. -/
theorem isMinimalVertexSolution_top_iff
    (v : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧ s.card = 4} × Fin 7 →
      ℤ) : IsMinimalVertexSolution (hakenCone ⊤) v ↔ ∃ i, v = Pi.single i 1 :=
  isMinimalVertexSolution_orthant_iff mem_hakenCone_top v

/-- The zero vector is not a minimal vertex solution. -/
theorem not_isMinimalVertexSolution_zero :
    ¬ IsMinimalVertexSolution
      (hakenCone (⊤ : AbstractSimplicialComplex (Fin 4))) 0 :=
  fun h => h.1 rfl

/-- Two parallel triangles in one tetrahedron: on an extreme ray, but not its least integral
point. -/
theorem not_isMinimalVertexSolution_two_smul_single :
    ¬ IsMinimalVertexSolution (hakenCone (⊤ : AbstractSimplicialComplex (Fin 4)))
      (2 • Pi.single (tetTop, 0) 1) := by
  rw [isMinimalVertexSolution_top_iff]
  rintro ⟨i, hi⟩
  have h0 := congrFun hi (tetTop, 0)
  by_cases h : i = (tetTop, 0)
  · subst h
    simp at h0
  · have h' : (tetTop, (0 : Fin 7)) ≠ i := fun e => h e.symm
    simp [Pi.single_eq_of_ne h'] at h0

/-- A triangle together with a quadrilateral in one tetrahedron: an integral point of the cone
with coprime coordinates, but not on an extreme ray. -/
theorem not_isMinimalVertexSolution_add_single :
    ¬ IsMinimalVertexSolution (hakenCone (⊤ : AbstractSimplicialComplex (Fin 4)))
      (Pi.single (tetTop, 0) 1 + Pi.single (tetTop, 4) 1) := by
  rw [isMinimalVertexSolution_top_iff]
  rintro ⟨i, hi⟩
  have h0 := congrFun hi (tetTop, 0)
  have h4 := congrFun hi (tetTop, 4)
  by_cases h : i = (tetTop, 0)
  · subst h
    simp at h4
  · have h' : (tetTop, (0 : Fin 7)) ≠ i := fun e => h e.symm
    simp [Pi.single_eq_of_ne h'] at h0

/-- The link of the vertex `1` of `twoTetrahedra` is a minimal vertex solution: a fundamental
vertex solution of the Haken cone. -/
theorem isMinimalVertexSolution_vertexLink :
    IsMinimalVertexSolution (hakenCone twoTetrahedra)
      (Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1) :=
  NormalSurface.isMinimalVertexSolution_vertexLink

/-- Twice the vertex link lies on an extreme ray but is not its least integral point. -/
theorem not_isMinimalVertexSolution_two_smul :
    ¬ IsMinimalVertexSolution (hakenCone twoTetrahedra)
      (2 • (Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1)) := by
  intro h
  have hmem := IsMinimalVertexSolution.mem isMinimalVertexSolution_vertexLink
  have hne : (Pi.single (tetA, 1) 1 + Pi.single (tetB, 0) 1 :
      {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℤ) ≠ 0 :=
    isMinimalVertexSolution_vertexLink.1
  exact IsMinimalVertexSolution.ne_add h hmem hmem hne hne (two_smul _ _)

section Rays

open Finset

/-! ### The least integral point of an extreme ray -/

/-- A nonnegative vector `x` of a cone that spans a face: every vector `y` with `x ± ε y` in the
cone for some `ε > 0` is a multiple of `x`. -/
theorem exists_eq_smul_of_isFaceOf {ι : Type*} {C : PointedCone ℝ (ι → ℝ)} {x y : ι → ℝ}
    (hface : (PointedCone.hull ℝ {x}).IsFaceOf C) {ε : ℝ} (hε : 0 < ε)
    (h1 : x + ε • y ∈ C) (h2 : x - ε • y ∈ C) : ∃ t : ℝ, y = t • x := by
  have hsum : (x + ε • y) + (x - ε • y) ∈ PointedCone.hull ℝ {x} := by
    have h3 : (x + ε • y) + (x - ε • y) = (2 : ℝ) • x := by
      rw [two_smul]
      abel
    rw [h3, mem_hull_singleton]
    exact ⟨2, by norm_num, rfl⟩
  obtain ⟨c, -, hc⟩ := mem_hull_singleton.mp (hface.mem_of_add_mem_left h1 h2 hsum)
  refine ⟨(c - 1) / ε, ?_⟩
  have h4 : ε • y = (c - 1) • x := by
    rw [sub_smul, one_smul, ← hc]
    abel
  rw [div_eq_inv_mul, mul_smul, ← h4, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

/-- Rationality of extreme rays.  Let a cone consist of the nonnegative vectors with a property
`P` that is kept under sums, multiples, and the application of any additive map of `ℝ` to all
coordinates, as the solutions of linear equations with integral coefficients are.  Then every
extreme ray of the cone contains a nonzero integral vector. -/
theorem exists_int_mem_hull_of_isFaceOf {ι : Type*} [Finite ι] {C : PointedCone ℝ (ι → ℝ)}
    (P : (ι → ℝ) → Prop) (hC : ∀ y, y ∈ C ↔ (∀ i, 0 ≤ y i) ∧ P y)
    (hadd : ∀ y y', P y → P y' → P (y + y')) (hsmul : ∀ (c : ℝ) y, P y → P (c • y))
    (hmap : ∀ ρ : ℝ →+ ℝ, ∀ y, P y → P fun i => ρ (y i))
    {x : ι → ℝ} (hx : x ≠ 0) (hface : (PointedCone.hull ℝ {x}).IsFaceOf C) :
    ∃ w : ι → ℤ, w ≠ 0 ∧ (fun i => (w i : ℝ)) ∈ PointedCone.hull ℝ {x} := by
  classical
  cases nonempty_fintype ι
  have hxC : x ∈ C := hface.le (Submodule.subset_span (Set.mem_singleton x))
  obtain ⟨hx0, hxP⟩ := (hC x).mp hxC
  -- vectors with the property and with support in the support of `x` are multiples of `x`
  have claimA : ∀ y, P y → (∀ i, x i = 0 → y i = 0) → ∃ t : ℝ, y = t • x := by
    intro y hyP hsupp
    have hS : (univ.filter fun i => x i ≠ 0).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hcon
      exact hx (funext fun i => not_not.mp (hcon (mem_univ i)))
    obtain ⟨i₁, hi₁, hmin⟩ := exists_min_image _ x hS
    have hm : 0 < x i₁ := lt_of_le_of_ne (hx0 i₁) (Ne.symm (mem_filter.mp hi₁).2)
    have hM : 0 < ∑ i, |y i| + 1 := by positivity
    have hε : 0 < x i₁ / (∑ i, |y i| + 1) := div_pos hm hM
    have hbound : ∀ i, x i₁ / (∑ i, |y i| + 1) * |y i| ≤ x i := by
      intro i
      by_cases hi : x i = 0
      · rw [hsupp i hi, hi, abs_zero, mul_zero]
      · have h1 : x i₁ ≤ x i := hmin i (mem_filter.mpr ⟨mem_univ i, hi⟩)
        have h2 : |y i| ≤ ∑ i, |y i| + 1 := by
          have := single_le_sum (f := fun i => |y i|) (fun j _ => abs_nonneg (y j)) (mem_univ i)
          linarith
        calc x i₁ / (∑ i, |y i| + 1) * |y i| ≤ x i₁ / (∑ i, |y i| + 1) * (∑ i, |y i| + 1) :=
              mul_le_mul_of_nonneg_left h2 hε.le
          _ = x i₁ := div_mul_cancel₀ _ hM.ne'
          _ ≤ x i := h1
    refine exists_eq_smul_of_isFaceOf hface hε ((hC _).mpr ⟨fun i => ?_, ?_⟩)
      ((hC _).mpr ⟨fun i => ?_, ?_⟩)
    · have h1 := hbound i
      have h2 := neg_abs_le (y i)
      have h3 : x i₁ / (∑ i, |y i| + 1) * y i ≥ -(x i₁ / (∑ i, |y i| + 1) * |y i|) := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left h2 hε.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · exact hadd _ _ hxP (hsmul _ _ hyP)
    · have h1 := hbound i
      have h2 := le_abs_self (y i)
      have h3 : x i₁ / (∑ i, |y i| + 1) * y i ≤ x i₁ / (∑ i, |y i| + 1) * |y i| :=
        mul_le_mul_of_nonneg_left h2 hε.le
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · rw [sub_eq_add_neg, ← neg_smul]
      exact hadd _ _ hxP (hsmul _ _ hyP)
  -- a coordinate where `x` does not vanish
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, x i₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext hcon)
  -- a rational-linear projection of `ℝ` onto `ℚ`
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  have hπ1 : ∀ q : ℚ, π (q : ℝ) = q := fun q => LinearMap.congr_fun hπ q
  have hz := claimA (fun i => ((π ((x i₀)⁻¹ * x i) : ℚ) : ℝ))
    (hmap ((algebraMap ℚ ℝ).toAddMonoidHom.comp π.toAddMonoidHom) _ (hsmul (x i₀)⁻¹ x hxP))
    (fun i hi => by simp [hi])
  obtain ⟨t, ht⟩ := hz
  have ht0 : t = (x i₀)⁻¹ := by
    have h1 := congrFun ht i₀
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [inv_mul_cancel₀ hi₀] at h1
    have h2 : π (1 : ℝ) = 1 := by simpa using hπ1 1
    rw [h2, Rat.cast_one] at h1
    field_simp at h1 ⊢
    linarith
  have hq : ∀ i, ((π ((x i₀)⁻¹ * x i) : ℚ) : ℝ) = (x i₀)⁻¹ * x i := by
    intro i
    have h1 := congrFun ht i
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, ht0]
  -- clear denominators
  set q : ι → ℚ := fun i => π ((x i₀)⁻¹ * x i) with hqdef
  have hw : ∀ i, (((q i).num * ∏ j ∈ univ.erase i, ((q j).den : ℤ) : ℤ) : ℝ) =
      ((∏ j, ((q j).den : ℝ)) * (x i₀)⁻¹) * x i := by
    intro i
    rw [mul_assoc, ← hq i, ← mul_prod_erase univ (fun j => ((q j).den : ℝ)) (mem_univ i)]
    push_cast
    have h1 : ((q i).num : ℝ) = (q i : ℝ) * ((q i).den : ℝ) := by
      have := Rat.mul_den_eq_num (q i)
      exact_mod_cast this.symm
    rw [h1]
    ring
  have hN : 0 < ∏ j, ((q j).den : ℝ) := prod_pos fun j _ => by exact_mod_cast (q j).den_pos
  have hxi₀ : 0 < x i₀ := lt_of_le_of_ne (hx0 i₀) (Ne.symm hi₀)
  refine ⟨fun i => (q i).num * ∏ j ∈ univ.erase i, ((q j).den : ℤ), ?_, ?_⟩
  · intro h0
    have h1 := hw i₀
    rw [congrFun h0 i₀, Pi.zero_apply, Int.cast_zero, mul_assoc, inv_mul_cancel₀ hi₀, mul_one] at h1
    exact hN.ne' h1.symm
  · rw [mem_hull_singleton]
    exact ⟨(∏ j, ((q j).den : ℝ)) * (x i₀)⁻¹, mul_nonneg hN.le (inv_nonneg.mpr hxi₀.le),
      funext fun i => hw i⟩



/-- A positive multiple of a vector spans the same ray. -/
theorem hull_singleton_smul {ι : Type*} {x : ι → ℝ} {c : ℝ} (hc : 0 < c) :
    PointedCone.hull ℝ {c • x} = PointedCone.hull ℝ {x} := by
  ext y
  rw [mem_hull_singleton, mem_hull_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a * c, mul_nonneg ha hc.le, by rw [mul_smul]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a / c, div_nonneg ha hc.le, by rw [smul_smul, div_mul_cancel₀ _ hc.ne']⟩

/-- An integral vector that spans an extreme ray and whose entries have greatest common divisor
`1` is the minimal vertex solution of that ray. -/
theorem isMinimalVertexSolution_of_gcd_eq_one {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (ι → ℝ)} {v : ι → ℤ}
    (hface : (PointedCone.hull ℝ {fun i => (v i : ℝ)}).IsFaceOf C) (hg : univ.gcd v = 1) :
    IsMinimalVertexSolution C v := by
  refine ⟨?_, hface, fun u hu => ?_⟩
  · rintro rfl
    have h0 : univ.gcd (0 : ι → ℤ) = 0 := Finset.gcd_eq_zero_iff.mpr fun i _ => rfl
    rw [h0] at hg
    exact zero_ne_one hg
  · obtain ⟨c, hc, hcu⟩ := mem_hull_singleton.mp hu
    obtain ⟨a, ha⟩ := Finset.gcd_eq_sum_mul univ v
    rw [hg] at ha
    have hcn : c = ((∑ i, u i * a i : ℤ) : ℝ) := by
      have h1 : (1 : ℝ) = ∑ i, (v i : ℝ) * (a i : ℝ) := by exact_mod_cast ha
      have h2 : ∀ i, (u i : ℝ) = c * (v i : ℝ) := fun i => congrFun hcu i
      calc c = c * 1 := (mul_one c).symm
        _ = ∑ i, c * (v i : ℝ) * (a i : ℝ) := by
            rw [h1, mul_sum]
            exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
        _ = ((∑ i, u i * a i : ℤ) : ℝ) := by
            push_cast
            exact sum_congr rfl fun i _ => by rw [h2 i]
    have hn : 0 ≤ ∑ i, u i * a i := by
      rw [hcn] at hc
      exact_mod_cast hc
    refine ⟨(∑ i, u i * a i).toNat, funext fun i => ?_⟩
    have h3 : (u i : ℝ) = ((∑ i, u i * a i : ℤ) : ℝ) * (v i : ℝ) := by
      rw [← hcn]
      exact congrFun hcu i
    have h4 : u i = (∑ i, u i * a i) * v i := by exact_mod_cast h3
    rw [Pi.smul_apply, nsmul_eq_mul]
    rw [← Int.toNat_of_nonneg hn] at h4
    exact h4

/-- The entries of a minimal vertex solution have greatest common divisor `1`. -/
theorem IsMinimalVertexSolution.gcd_eq_one {ι : Type*} [Fintype ι] {C : PointedCone ℝ (ι → ℝ)}
    {v : ι → ℤ} (hv : IsMinimalVertexSolution C v) : univ.gcd v = 1 := by
  obtain ⟨hv0, -, hmin⟩ := hv
  have hg0 : univ.gcd v ≠ 0 := by
    intro h
    exact hv0 (funext fun i => Finset.gcd_eq_zero_iff.mp h i (mem_univ i))
  have hgnn : 0 ≤ univ.gcd v := by
    rw [← Finset.normalize_gcd, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  have hgpos : 0 < univ.gcd v := lt_of_le_of_ne hgnn (Ne.symm hg0)
  have hdiv : ∀ i, v i = univ.gcd v * (v i / univ.gcd v) := fun i =>
    (Int.mul_ediv_cancel' (Finset.gcd_dvd (mem_univ i))).symm
  obtain ⟨m, hm⟩ := hmin (fun i => v i / univ.gcd v) (by
    rw [mem_hull_singleton]
    refine ⟨((univ.gcd v : ℤ) : ℝ)⁻¹, inv_nonneg.mpr (by exact_mod_cast hgnn), funext fun i => ?_⟩
    have h1 : (v i : ℝ) = ((univ.gcd v : ℤ) : ℝ) * ((v i / univ.gcd v : ℤ) : ℝ) := by
      exact_mod_cast hdiv i
    have h2 : ((univ.gcd v : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hg0
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h1, ← mul_assoc, inv_mul_cancel₀ h2, one_mul])
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv0 (funext hcon)
  have h3 : v i / univ.gcd v = m * v i := by
    have := congrFun hm i
    rwa [Pi.smul_apply, nsmul_eq_mul] at this
  have h4 : v i = univ.gcd v * (m : ℤ) * v i := by
    rw [mul_assoc, ← h3]
    exact hdiv i
  have h5 : univ.gcd v * (m : ℤ) = 1 := by
    have h6 : (univ.gcd v * (m : ℤ) - 1) * v i = 0 := by linarith
    rcases mul_eq_zero.mp h6 with h | h
    · linarith
    · exact absurd h hi
  exact Int.eq_one_of_mul_eq_one_right hgnn h5

/-- An integral vector divided by the greatest common divisor of its entries lies on the same
ray. -/
theorem div_gcd_mem_hull {ι : Type*} [Fintype ι] (w : ι → ℤ) :
    (fun i => ((w i / univ.gcd w : ℤ) : ℝ)) ∈ PointedCone.hull ℝ {fun i => (w i : ℝ)} := by
  have hgnn : 0 ≤ univ.gcd w := by
    rw [← Finset.normalize_gcd, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  rw [mem_hull_singleton]
  refine ⟨((univ.gcd w : ℤ) : ℝ)⁻¹, inv_nonneg.mpr (by exact_mod_cast hgnn), funext fun i => ?_⟩
  by_cases hg0 : univ.gcd w = 0
  · have hwi : w i = 0 := Finset.gcd_eq_zero_iff.mp hg0 i (mem_univ i)
    simp [hg0, hwi]
  · have h1 : (w i : ℝ) = ((univ.gcd w : ℤ) : ℝ) * ((w i / univ.gcd w : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' (Finset.gcd_dvd (f := w) (mem_univ i))).symm
    have h2 : ((univ.gcd w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hg0
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h1, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- The least integral point of an extreme ray is found by dividing any of its nonzero integral
points by the greatest common divisor of its entries. -/
theorem isMinimalVertexSolution_div_gcd {ι : Type*} [Fintype ι] {C : PointedCone ℝ (ι → ℝ)}
    {w : ι → ℤ} (hw : w ≠ 0) (hface : (PointedCone.hull ℝ {fun i => (w i : ℝ)}).IsFaceOf C) :
    IsMinimalVertexSolution C fun i => w i / univ.gcd w := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw (funext hcon)
  have hg0 : univ.gcd w ≠ 0 := fun h => hi (Finset.gcd_eq_zero_iff.mp h i (mem_univ i))
  have hgnn : 0 ≤ univ.gcd w := by
    rw [← Finset.normalize_gcd, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  have hgpos : (0 : ℝ) < ((univ.gcd w : ℤ) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne hgnn (Ne.symm hg0)
  refine isMinimalVertexSolution_of_gcd_eq_one ?_ (Finset.gcd_div_eq_one (mem_univ i) hi)
  have h1 : (fun i => (w i : ℝ)) =
      ((univ.gcd w : ℤ) : ℝ) • fun i => ((w i / univ.gcd w : ℤ) : ℝ) := by
    funext j
    have := (Int.mul_ediv_cancel' (Finset.gcd_dvd (f := w) (mem_univ j))).symm
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast this
  rw [h1, hull_singleton_smul hgpos] at hface
  exact hface

/-! ### Dimension of the Haken cone -/

/-- The dimension of the Haken cone is at most seven times the number of tetrahedra. -/
theorem finrank_span_hakenCone_le {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ
      (hakenCone K : Set ({s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ))) ≤
      7 * Nat.card {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} := by
  classical
  refine (Submodule.finrank_le _).trans ?_
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, card_coordinates]

/-- The solution attached to a tetrahedron `σ`: the three quadrilateral types of `σ`, together
with the four triangle types of every other tetrahedron. -/
def tetSolution {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (σ : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) :
    {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ :=
  fun i => if i.1 = σ then (if 4 ≤ (i.2 : ℕ) then 1 else 0) else (if (i.2 : ℕ) < 4 then 1 else 0)

/-- The solution attached to a tetrahedron has one arc of each type in every face. -/
theorem arcCount_tetSolution {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (σ s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) {F : Finset (Fin n)} (hF : F ⊆ s.1)
    (hF3 : F.card = 3) {u : Fin n} (hu : u ∈ F) : arcCount K (tetSolution K σ) s F u = 1 := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := exists_arcCount_eq_add (R := ℝ) K s hF hF3 hu
  rw [hk]
  unfold tetSolution
  by_cases hs : s = σ
  · simp only [hs, if_true]
    rw [if_neg (by omega), if_pos hk₂, zero_add]
  · simp only [hs, if_false]
    rw [if_pos hk₁, if_neg (by omega), add_zero]

/-- The solution attached to a tetrahedron lies in the Haken cone. -/
theorem tetSolution_mem {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (σ : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) : tetSolution K σ ∈ hakenCone K := by
  refine ⟨fun i => ?_, fun s s' F hF hs hs' u hu => ?_⟩
  · unfold tetSolution
    split_ifs <;> norm_num
  · rw [arcCount_tetSolution K σ s hs hF hu, arcCount_tetSolution K σ s' hs' hF hu]

/-- The dimension of the Haken cone is at least the number of tetrahedra. -/
theorem le_finrank_span_hakenCone {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    Nat.card {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} ≤
      Module.finrank ℝ (Submodule.span ℝ
      (hakenCone K : Set ({s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ))) := by
  classical
  have hli : LinearIndependent ℝ (tetSolution K) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg σ₀
    have h1 := congrFun hg (σ₀, 4)
    rw [Finset.sum_apply] at h1
    have h2 : ∀ σ : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4},
        (g σ • tetSolution K σ) (σ₀, 4) = if σ = σ₀ then g σ else 0 := by
      intro σ
      unfold tetSolution
      by_cases h : σ₀ = σ
      · subst h
        simp
      · have h' : σ ≠ σ₀ := fun e => h e.symm
        simp [h, h']
    rw [Finset.sum_congr rfl fun σ _ => h2 σ, Finset.sum_ite_eq' Finset.univ σ₀ g] at h1
    simpa using h1
  rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hli]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨σ, rfl⟩
  exact tetSolution_mem K σ

/-- The linear span of the Haken cone of the two glued tetrahedra is the solution space of the
three matching equations in `ℝ¹⁴`: the nonnegativity conditions do not lower the dimension. -/
theorem mem_span_hakenCone_twoTetrahedra
    (x : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) :
    x ∈ Submodule.span ℝ (hakenCone twoTetrahedra : Set _) ↔
      x (tetA, 1) + x (tetA, 4) = x (tetB, 0) + x (tetB, 6) ∧
      x (tetA, 2) + x (tetA, 5) = x (tetB, 1) + x (tetB, 5) ∧
      x (tetA, 3) + x (tetA, 6) = x (tetB, 2) + x (tetB, 4) := by
  classical
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun x _ =>
      x (tetA, 1) + x (tetA, 4) = x (tetB, 0) + x (tetB, 6) ∧
      x (tetA, 2) + x (tetA, 5) = x (tetB, 1) + x (tetB, 5) ∧
      x (tetA, 3) + x (tetA, 6) = x (tetB, 2) + x (tetB, 4)) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact ((mem_hakenCone_twoTetrahedra y).mp hy).2
    · simp
    · rintro y z - - ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
      simp only [Pi.add_apply]
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro c y - ⟨h1, h2, h3⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      refine ⟨by linear_combination c * h1, by linear_combination c * h2,
        by linear_combination c * h3⟩
  · rintro ⟨h1, h2, h3⟩
    have : Fintype ({s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7) :=
      Fintype.ofFinite _
    set M : ℝ := ∑ i, |x i| with hM
    have hle : ∀ i, -x i ≤ M := fun i =>
      (neg_le_abs (x i)).trans (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i))
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg (x j)
    have hone : (fun _ => 1 : {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) ∈
        hakenCone twoTetrahedra := by
      rw [mem_hakenCone_twoTetrahedra]
      exact ⟨fun _ => zero_le_one, rfl, rfl, rfl⟩
    have h₁ : x + M • (fun _ => (1 : ℝ)) ∈ hakenCone twoTetrahedra := by
      rw [mem_hakenCone_twoTetrahedra]
      refine ⟨fun i => ?_, ?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        linarith [hle i]
      all_goals simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]; linarith
    have h₂ : M • (fun _ => (1 : ℝ)) ∈ hakenCone twoTetrahedra :=
      (hakenCone twoTetrahedra).smul_mem hM0 hone
    have h := (Submodule.span ℝ (hakenCone twoTetrahedra : Set
      ({s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ))).sub_mem
      (Submodule.subset_span (SetLike.mem_coe.mpr h₁))
      (Submodule.subset_span (SetLike.mem_coe.mpr h₂))
    rwa [add_sub_cancel_right] at h

/-- The Haken cone is not full-dimensional: that of the two glued tetrahedra has dimension
`11 = 14 - 3`, between the bounds `t = 2` and `7 t = 14`. -/
theorem finrank_span_hakenCone_twoTetrahedra :
    Module.finrank ℝ (Submodule.span ℝ (hakenCone twoTetrahedra : Set
      ({s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ))) = 11 := by
  classical
  have : Fintype {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} := Fintype.ofFinite _
  have hcard : Fintype.card {s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_eq_two_iff.mpr ⟨tetA, tetB, tetA_ne_tetB, by
      ext s
      simpa [eq_comm] using eq_tetA_or_tetB s⟩
  let L : ({s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ) →ₗ[ℝ]
      Fin 3 → ℝ :=
    { toFun := fun x => ![x (tetA, 1) + x (tetA, 4) - x (tetB, 0) - x (tetB, 6),
        x (tetA, 2) + x (tetA, 5) - x (tetB, 1) - x (tetB, 5),
        x (tetA, 3) + x (tetA, 6) - x (tetB, 2) - x (tetB, 4)]
      map_add' := fun x y => by
        ext j
        fin_cases j <;> simp <;> ring
      map_smul' := fun c x => by
        ext j
        fin_cases j <;> simp <;> ring }
  have hker : Submodule.span ℝ (hakenCone twoTetrahedra : Set
      ({s : Finset (Fin 5) // s ∈ twoTetrahedra ∧ s.card = 4} × Fin 7 → ℝ)) = LinearMap.ker L := by
    ext x
    rw [mem_span_hakenCone_twoTetrahedra, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2, h3⟩
      ext j
      fin_cases j <;> simp [L] <;> linarith
    · intro h
      have h1 := congrFun h 0
      have h2 := congrFun h 1
      have h3 := congrFun h 2
      simp [L] at h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith⟩
  have hrange : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨Pi.single (tetA, 1) (y 0) + Pi.single (tetA, 2) (y 1) + Pi.single (tetA, 3) (y 2), ?_⟩
    ext j
    fin_cases j <;> simp [L, tetA_ne_tetB.symm]
  have h := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, hcard] at h
  rw [hker]
  simp at h
  omega

/-! ### Rationality of the Haken cone -/

/-- Applying an additive map of `ℝ` to every coordinate commutes with counting arcs. -/
theorem arcCount_map {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (ρ : ℝ →+ ℝ)
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) :
    arcCount K (fun i => ρ (x i)) s F u = ρ (arcCount K x s F u) := by
  unfold arcCount
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The Haken cone is rational: each of its extreme rays contains an integral vector, and so a
minimal vertex solution. -/
theorem exists_isMinimalVertexSolution_mem_hull {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    {x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℝ} (hx : x ≠ 0)
    (hface : (PointedCone.hull ℝ {x}).IsFaceOf (hakenCone K)) :
    ∃ v : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ,
      IsMinimalVertexSolution (hakenCone K) v ∧
        (fun i => (v i : ℝ)) ∈ PointedCone.hull ℝ {x} := by
  classical
  obtain ⟨w, hw0, hw⟩ := exists_int_mem_hull_of_isFaceOf (IsMatching K) (fun y => Iff.rfl)
    (fun y y' hy hy' s s' F hF hs hs' u hu => by
      rw [arcCount_add, arcCount_add, hy s s' F hF hs hs' u hu, hy' s s' F hF hs hs' u hu])
    (fun c y hy s s' F hF hs hs' u hu => by
      rw [arcCount_smul, arcCount_smul, hy s s' F hF hs hs' u hu])
    (fun ρ y hy s s' F hF hs hs' u hu => by
      rw [arcCount_map, arcCount_map, hy s s' F hF hs hs' u hu]) hx hface
  obtain ⟨c, hc, hcw⟩ := mem_hull_singleton.mp hw
  have hcpos : 0 < c := by
    refine lt_of_le_of_ne hc fun h0 => hw0 (funext fun i => ?_)
    have h1 := congrFun hcw i
    rw [← h0, zero_smul, Pi.zero_apply] at h1
    exact_mod_cast h1
  have hface' : (PointedCone.hull ℝ {fun i => (w i : ℝ)}).IsFaceOf (hakenCone K) := by
    rw [hcw, hull_singleton_smul hcpos]
    exact hface
  refine ⟨_, isMinimalVertexSolution_div_gcd hw0 hface', ?_⟩
  have h2 := div_gcd_mem_hull w
  rw [hcw, hull_singleton_smul hcpos] at h2
  exact h2

end Rays

/-! ### The size of the minimal vertex solutions -/

/-- Lemma 6.1 (1) of Hass, Lagarias and Pippenger, in general form: in a cone cut out of the
nonnegative orthant of `ℝᵐ` by integral linear equations whose coefficient vectors have squared
length at most `4`, every coordinate of a minimal vertex solution is at most `2 ^ (m - 1)`. -/
theorem le_two_pow_of_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : PointedCone ℝ (ι → ℝ)} (R : Set (ι → ℤ))
    (hC : ∀ x : ι → ℝ, x ∈ C ↔ (∀ i, 0 ≤ x i) ∧ ∀ a ∈ R, ∑ j, (a j : ℝ) * x j = 0)
    (hR : ∀ a ∈ R, ∑ j, a j ^ 2 ≤ 4) {v : ι → ℤ} (hv : IsMinimalVertexSolution C v) (i : ι) :
    v i ≤ 2 ^ (Fintype.card ι - 1) :=
  hv.le_two_pow_of_rows R hC hR i

/-- Lemma 6.1 (1) of Hass, Lagarias and Pippenger: every coordinate of a minimal vertex solution
of the Haken cone of a complex with `t` tetrahedra is at most `2 ^ (7 * t - 1)`. -/
theorem le_two_pow_of_isMinimalVertexSolution {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    {v : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ}
    (hv : IsMinimalVertexSolution (hakenCone K) v)
    (i : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7) :
    v i ≤ 2 ^ (7 * Nat.card {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} - 1) :=
  hv.le_two_pow K i

/-- Lemma 6.2 (1) of Hass, Lagarias and Pippenger: the Haken cone of a complex with `t`
tetrahedra has finitely many minimal vertex solutions, at most `2 ^ (7 * t)`. -/
theorem ncard_isMinimalVertexSolution_le {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    {v | IsMinimalVertexSolution (hakenCone K) v}.Finite ∧
      {v | IsMinimalVertexSolution (hakenCone K) v}.ncard ≤
        2 ^ (7 * Nat.card {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) :=
  NormalSurface.ncard_isMinimalVertexSolution_le K

/-- A minimal vertex solution of the Haken cone is determined by the set of its vanishing
coordinates. -/
theorem eq_of_zero_iff {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    {v v' : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ}
    (hv : IsMinimalVertexSolution (hakenCone K) v)
    (hv' : IsMinimalVertexSolution (hakenCone K) v') (h : ∀ i, v i = 0 ↔ v' i = 0) : v = v' := by
  classical
  have : Fintype {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} := Fintype.ofFinite _
  exact IsMinimalVertexSolution.eq_of_zero_iff (matchingRows K)
    (mem_hakenCone_iff_matchingRows K) hv hv' h

end ConeSanity

end NormalSurface
