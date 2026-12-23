/-
The theta graph times the circle: the three characters in the coordinates of a representation.
-/
import Canon.Lemmas.Triangulation.ThetaCircle
import Canon.Lemmas.Triangulation.ThetaCircleCertificate
import Canon.Triangulation.Torsion
import Mathlib.Data.Complex.BigOperators

/-!
# The twisted boundary in the coordinates of the characters

A homomorphism to `GL(3, ℂ)` that takes the two half turns to the matrices with the eigenvalues
`(1, -1, -1)` and `(-1, 1, -1)` on the axes `e_b`, `e_a + e_c`, `e_a - e_c` splits the twisted
complex of the theta graph times the circle into the three complexes of the certificates.

* `ThetaCircle.exists_phases`: the phases of the splitting.
* `ThetaCircle.coord_d_zero`, `ThetaCircle.coord_d_one`: the boundary in these coordinates.
-/

noncomputable section

open scoped MatrixGroups
open Matrix

namespace ThetaCircle

/-- The three axes. -/
def axis : Fin 3 → Fin 3 → ℂ :=
  ![![0, 1, 0], ![1, 0, 1], ![1, 0, -1]]

/-- The coordinates of the axes. -/
def coaxis : Fin 3 → Fin 3 → ℂ :=
  ![![0, 1, 0], ![1 / 2, 0, 1 / 2], ![1 / 2, 0, -1 / 2]]

/-- The matrices with given eigenvalues on the three axes. -/
def spectral : (Fin 3 → ℂˣ) →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun s :=
    !![((s 1 : ℂ) + s 2) / 2, 0, ((s 1 : ℂ) - s 2) / 2; 0, (s 0 : ℂ), 0;
      ((s 1 : ℂ) - s 2) / 2, 0, ((s 1 : ℂ) + s 2) / 2]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem coaxis_spectral (s : Fin 3 → ℂˣ) (c : Fin 3) (x : Fin 3 → ℂ) :
    ∑ a, coaxis c a * (spectral s *ᵥ x) a = s c * ∑ a, coaxis c a * x a := by
  fin_cases c <;>
    simp [spectral, coaxis, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem spectral_axis (s : Fin 3 → ℂˣ) (c : Fin 3) :
    spectral s *ᵥ axis c = (s c : ℂ) • axis c := by
  ext a
  fin_cases c <;> fin_cases a <;>
    simp [spectral, axis, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem coaxis_axis (c d : Fin 3) :
    ∑ a, coaxis c a * axis d a = if c = d then 1 else 0 := by
  fin_cases c <;> fin_cases d <;> simp [coaxis, axis, Fin.sum_univ_three] <;> ring

theorem sum_coaxis_smul_axis (x : Fin 3 → ℂ) (b : Fin 3) :
    ∑ c, (∑ a, coaxis c a * x a) * axis c b = x b := by
  fin_cases b <;> simp [coaxis, axis, Fin.sum_univ_three] <;> ring

/-- The signs of the first half turn on the axes. -/
def firstSigns : Fin 3 → ℂˣ :=
  ![1, -1, -1]

/-- The signs of the second half turn on the axes. -/
def secondSigns : Fin 3 → ℂˣ :=
  ![-1, 1, -1]

/-- A homomorphism with the values of the adjoint representation on the half turns acts on the
edges by signs on the axes, products of phases at the ends and the signs of the certificates. -/
theorem exists_phases
    (f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 3) ℂ)
    (hf₁ : f (halfTurn false : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      spectral.toHomUnits firstSigns)
    (hf₂ : f (halfTurn true : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      spectral.toHomUnits secondSigns)
    (γ : ∀ x, Path.Homotopic.Quotient base x) :
    ∃ φ : Fin 12 → Fin 3 → ℂˣ, (∀ v, φ v * φ v = 1) ∧
      ∀ v w : Fin 12, {v, w} ∈ triangulation.complex.faces →
        ∃ s : Fin 3 → ℂˣ,
          (f.comp fourGroupHom (triangulation.edgeLoop γ v w) : Matrix (Fin 3) (Fin 3) ℂ) =
            spectral s ∧
          ∀ c, (s c : ℂ) = φ v c * φ w c * Certificate.edgeSign c v w := by
  obtain ⟨n, hn⟩ := exists_phase (Or.inl rfl) γ
  obtain ⟨n', hn'⟩ := exists_phase (Or.inr rfl) γ
  have h₁ : firstSigns * firstSigns = 1 := by
    funext c; fin_cases c <;> simp [firstSigns]
  have h₂ : secondSigns * secondSigns = 1 := by
    funext c; fin_cases c <;> simp [secondSigns]
  refine ⟨fun v => firstSigns ^ n v * secondSigns ^ n' v, fun v => ?_, fun v w h => ?_⟩
  · rw [mul_mul_mul_comm, ← mul_zpow, ← mul_zpow, h₁, h₂, one_zpow, one_zpow, one_mul]
  have hinv : ∀ (g : Fin 3 → ℂˣ), g * g = 1 → ∀ a b : ℤ, g ^ (a - b) = g ^ a * g ^ b :=
    fun g hg a b => by
      rw [zpow_sub, ← inv_zpow, inv_eq_of_mul_eq_one_right hg]
  set d : ℕ → ℤ := fun k => if (v : ℕ) / 3 = 1 ∨ (w : ℕ) / 3 = 1 then
    (if (v : ℕ) / 3 = k then 1 else 0) - (if (w : ℕ) / 3 = k then 1 else 0) else 0 with hd
  refine ⟨firstSigns ^ (n v - n w + d 2) * secondSigns ^ (n' v - n' w + d 3), ?_, fun c => ?_⟩
  · rw [MonoidHom.comp_apply, fourGroupHom, MonoidHom.mk'_apply, map_mul, map_zpow, map_zpow, hf₁, hf₂, ← map_zpow, ← map_zpow, ← map_mul, hn v w h,
      hn' v w h]
    rfl
  · simp only [hd, zpow_add, hinv _ h₁, hinv _ h₂, Pi.mul_apply, Units.val_mul]
    unfold Certificate.edgeSign
    have hcases : ∀ k : ℕ, k = 2 ∨ k = 3 → ∀ g : ℂˣ, g * g = 1 →
        ((g ^ (if (v : ℕ) / 3 = 1 ∨ (w : ℕ) / 3 = 1 then
          (if (v : ℕ) / 3 = k then 1 else 0) - (if (w : ℕ) / 3 = k then 1 else 0) else 0 : ℤ) :
            ℂˣ) : ℂ) =
          if ((v : ℕ) / 3 = 1 ∧ (w : ℕ) / 3 = k) ∨ ((v : ℕ) / 3 = k ∧ (w : ℕ) / 3 = 1)
            then (g : ℂ) else 1 := by
      intro k hk g hg
      have hg' : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
      rcases hk with rfl | rfl <;> split_ifs <;> first | omega | simp [hg']
    simp only [Pi.pow_apply, hcases 2 (Or.inl rfl) _ (congrFun h₁ c),
      hcases 3 (Or.inr rfl) _ (congrFun h₂ c)]
    fin_cases c <;> split_ifs <;> simp [firstSigns, secondSigns] <;> ring

/-- The vertices as simplices. -/
def vertexCell (i : Fin 12) : triangulation.Simplex 0 :=
  ⟨{i}, triangulation.complex.singleton_mem i, Finset.card_singleton i⟩

theorem bijective_vertexCell : Function.Bijective vertexCell := by
  refine ⟨fun i j h => Finset.singleton_injective (Subtype.ext_iff.1 h), fun s => ?_⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 s.2.2
  exact ⟨i, Subtype.ext hi.symm⟩

theorem isFace_edges : ∀ i, IsFace (Certificate.edges i) ∧ (Certificate.edges i).card = 2 := by
  decide +kernel

theorem isFace_triangles :
    ∀ i, IsFace (Certificate.triangles i) ∧ (Certificate.triangles i).card = 3 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The edges and triangles are all the faces with more than one vertex. -/
theorem cells_complete : ∀ s : Finset (Fin 12), IsFace s → s.card ≤ 3 ∧
    (s.card = 2 → ∃ i, Certificate.edges i = s) ∧
      (s.card = 3 → ∃ i, Certificate.triangles i = s) := by
  decide +kernel

/-- The edges as simplices. -/
def edgeCell (i : Fin 42) : triangulation.Simplex 1 :=
  ⟨Certificate.edges i, (isFace_edges i).1, (isFace_edges i).2⟩

theorem bijective_edgeCell : Function.Bijective edgeCell := by
  have h : Function.Injective Certificate.edges := by decide +kernel
  refine ⟨fun i j e => h (Subtype.ext_iff.1 e), fun s => ?_⟩
  obtain ⟨i, hi⟩ := (cells_complete s.1 s.2.1).2.1 s.2.2
  exact ⟨i, Subtype.ext hi⟩

/-- The triangles as simplices. -/
def triangleCell (i : Fin 30) : triangulation.Simplex 2 :=
  ⟨Certificate.triangles i, (isFace_triangles i).1, (isFace_triangles i).2⟩

theorem bijective_triangleCell : Function.Bijective triangleCell := by
  have h : Function.Injective Certificate.triangles := by decide +kernel
  refine ⟨fun i j e => h (Subtype.ext_iff.1 e), fun s => ?_⟩
  obtain ⟨i, hi⟩ := (cells_complete s.1 s.2.1).2.2 s.2.2
  exact ⟨i, Subtype.ext hi⟩

/-- There are no simplices of dimension above two. -/
theorem isEmpty_simplex {n : ℕ} (hn : 3 ≤ n) : IsEmpty (triangulation.Simplex n) :=
  ⟨fun s => by
    have h1 := (cells_complete s.1 s.2.1).1
    have h2 : s.1.card = n + 1 := s.2.2
    omega⟩

/-- The least vertex. -/
theorem vertex_zero {d : ℕ} (s : triangulation.Simplex d) :
    s.vertex 0 = Certificate.least s.1 := by
  have h : s.1.Nonempty := Finset.card_pos.1 (by rw [s.2.2]; omega)
  rw [Certificate.least, dif_pos h]
  exact Finset.orderEmbOfFin_zero s.2.2 (Nat.succ_pos d)

local instance (d : ℕ) : Fintype (triangulation.Simplex d) :=
  TriangulationB.Simplex.instFintype triangulation d

variable (φ : Fin 12 → Fin 3 → ℂˣ)

/-- The coordinates of a chain along the axes, corrected by the phases, at listed simplices. -/
def coord {n N : ℕ} (cell : Fin N → triangulation.Simplex n)
    (x : triangulation.Simplex n × Fin 3 → ℂ) (c : Fin 3) (i : Fin N) : ℂ :=
  φ ((cell i).vertex 0) c * ∑ a, coaxis c a * x (cell i, a)

theorem coord_injective {n N : ℕ}
    {cell : Fin N → triangulation.Simplex n} (hcell : Function.Surjective cell) :
    Function.Injective (coord φ cell) := by
  intro x y h
  funext ⟨s, b⟩
  obtain ⟨i, rfl⟩ := hcell s
  rw [← sum_coaxis_smul_axis (fun a => x (cell i, a)) b,
    ← sum_coaxis_smul_axis (fun a => y (cell i, a)) b]
  refine Finset.sum_congr rfl fun c _ => congrArg (· * _) ?_
  exact mul_left_cancel₀ (Units.ne_zero _) (congrFun (congrFun h c) i)

/-- The chain with given coordinates. -/
def chainOf {n N : ℕ} (cell : Fin N → triangulation.Simplex n) (y : Fin 3 → Fin N → ℂ) :
    triangulation.Simplex n × Fin 3 → ℂ :=
  fun q => ∑ i, if cell i = q.1 then ∑ c, φ ((cell i).vertex 0) c * y c i * axis c q.2 else 0

theorem coord_chainOf (hφ : ∀ v, φ v * φ v = 1) {n N : ℕ}
    {cell : Fin N → triangulation.Simplex n} (hcell : Function.Injective cell)
    (y : Fin 3 → Fin N → ℂ) : coord φ cell (chainOf φ cell y) = y := by
  funext c i
  have hi : ∀ a, chainOf φ cell y (cell i, a) =
      ∑ d, φ ((cell i).vertex 0) d * y d i * axis d a := fun a => by
    rw [chainOf]
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj =>
      if_neg fun e => hj (hcell e)).trans (if_pos rfl)
  simp only [coord, hi, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hd : ∀ d, ∑ a, ((φ ((cell i).vertex 0) c : ℂ) *
      (coaxis c a * ((φ ((cell i).vertex 0) d : ℂ) * y d i * axis d a))) =
      (φ ((cell i).vertex 0) c : ℂ) * (φ ((cell i).vertex 0) d : ℂ) * y d i *
        ∑ a, coaxis c a * axis d a := fun d => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [hd, coaxis_axis, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [← Units.val_mul, show φ ((cell i).vertex 0) c * φ ((cell i).vertex 0) c = 1 from
    congrFun (hφ _) c, Units.val_one, one_mul]

/-- The twisted boundary of a chain at a simplex, as a sum over listed simplices. -/
theorem twistedBoundary_mulVec {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
    (ρ : FundamentalGroup X x₀ →* GL (Fin 3) ℂ) (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    {n M : ℕ} {high : Fin M → T.Simplex (n + 1)} (hhigh : Function.Bijective high)
    (x : T.Simplex (n + 1) × Fin 3 → ℂ) (p : T.Simplex n) (a : Fin 3) :
    (T.twistedBoundary ρ γ n *ᵥ x) (p, a) =
      ∑ j, ∑ v ∈ (high j).1, if (high j).1.erase v = p.1 then
        (-1 : ℂ) ^ ((high j).1.filter (· < v)).card *
          ((ρ (T.edgeLoop γ ((high j).vertex 0) (p.vertex 0)) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
            fun b => x (high j, b)) a
        else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    ← (Equiv.ofBijective high hhigh).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.ofBijective_apply, TriangulationB.twistedBoundary, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · simp

/-- The boundary in the coordinates of the axes. -/
theorem coord_twistedBoundary {ρ : FundamentalGroup Space base →* GL (Fin 3) ℂ}
    {γ : ∀ x, Path.Homotopic.Quotient base x} (hφ : ∀ v, φ v * φ v = 1)
    (hρ : ∀ v w : Fin 12, {v, w} ∈ triangulation.complex.faces →
      ∃ s : Fin 3 → ℂˣ, (ρ (triangulation.edgeLoop γ v w) : Matrix (Fin 3) (Fin 3) ℂ) =
          spectral s ∧ ∀ c, (s c : ℂ) = φ v c * φ w c * Certificate.edgeSign c v w)
    {n N M : ℕ} {low : Fin N → triangulation.Simplex n}
    {high : Fin M → triangulation.Simplex (n + 1)} (hhigh : Function.Bijective high)
    (x : triangulation.Simplex (n + 1) × Fin 3 → ℂ) (c : Fin 3) (i : Fin N) :
    coord φ low (triangulation.twistedBoundary ρ γ n *ᵥ x) c i =
      ∑ j, (Certificate.boundaryEntry c (low i).1 (high j).1 : ℂ) * coord φ high x c j := by
  have hrow := twistedBoundary_mulVec triangulation ρ γ hhigh x (low i)
  simp only [coord, hrow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Certificate.boundaryEntry, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : (high j).1.erase v = (low i).1
  · simp only [h, if_true]
    have hmem : ∀ {d : ℕ} (s : triangulation.Simplex d), s.vertex 0 ∈ s.1 :=
      fun s => Finset.orderEmbOfFin_mem _ _ _
    have hface : ({(high j).vertex 0, (low i).vertex 0} : Finset (Fin 12)) ∈
        triangulation.complex.faces :=
      (triangulation.complex.isRelLowerSet_faces (high j).2.1).2
        (Finset.insert_subset (hmem _) (Finset.singleton_subset_iff.2
          (Finset.mem_of_mem_erase (by rw [h]; exact hmem _))))
        (Finset.insert_nonempty _ _)
    obtain ⟨s, hs, hsc⟩ := hρ _ _ hface
    have key := coaxis_spectral s c fun b => x (high j, b)
    rw [hsc c] at key
    rw [← Finset.mul_sum, hs]
    simp only [← vertex_zero, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [show ∑ a, coaxis c a * ((-1 : ℂ) ^ ((high j).1.filter (· < v)).card *
        (spectral s *ᵥ fun b => x (high j, b)) a) =
        (-1 : ℂ) ^ ((high j).1.filter (· < v)).card *
          ∑ a, coaxis c a * (spectral s *ᵥ fun b => x (high j, b)) a from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring, key]
    have hu : (φ ((low i).vertex 0) c : ℂ) * φ ((low i).vertex 0) c = 1 := by
      rw [← Units.val_mul, ← Pi.mul_apply, hφ]
      rfl
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination ((-1 : ℂ) ^ ((high j).1.filter (· < v)).card * φ ((high j).vertex 0) c *
      Certificate.edgeSign c ((high j).vertex 0) ((low i).vertex 0) *
        (coaxis c a * x (high j, a))) * hu
  · simp [h]

end ThetaCircle

end
