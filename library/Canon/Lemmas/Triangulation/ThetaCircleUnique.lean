/-
Parallel vectors and fundamental cycles on the tori of the theta graph times the circle.
-/
import Canon.Lemmas.Triangulation.ThetaCircleTorsionData

/-!
# Uniqueness on the tori of the theta graph times the circle

On each torus of the theta graph times the circle the circuit acts by `-1` on two of the three
axes, so a parallel section is a multiple of the axis section, and a triangle signing whose chain
is a twisted cycle is the fundamental cycle up to sign.

* `ThetaCircle.exists_eq_smul_parallelVector`: parallel sections are multiples of one.
* `ThetaCircle.exists_sign_eq_cycleSign`: fundamental cycles agree up to sign.
-/

noncomputable section

open Matrix Set
open scoped MatrixGroups

namespace ThetaCircle

local instance (d : ℕ) : Fintype (triangulation.Simplex d) :=
  TriangulationB.Simplex.instFintype triangulation d

/-- A neighbour inside the torus `i` that is next to the vertex `0` or equal to it. -/
def parent (i : Fin 3) (v : Fin 12) : Fin 12 :=
  if InSurface i {0, v} then 0 else Fin.ofNat 12 (6 + (v : ℕ) % 3)

set_option synthInstance.maxSize 1024 in
theorem parent_edges : ∀ i v, InSurface i {v} →
    IsFace {0, parent i v} ∧ InSurface i {0, parent i v} ∧
      IsFace {parent i v, v} ∧ InSurface i {parent i v, v} := by
  decide +kernel

/-- The sign along the path from the vertex `0`. -/
def pathSign (c i : Fin 3) (v : Fin 12) : ℤ :=
  Certificate.edgeSign c 0 (parent i v) * Certificate.edgeSign c (parent i v) v

set_option synthInstance.maxSize 1024 in
theorem pathSign_self : ∀ i v, InSurface i {v} → pathSign i i v = sectionSign i v := by
  decide +kernel

set_option synthInstance.maxSize 1024 in
theorem exists_circuit_twisted : ∀ i c : Fin 3, c ≠ i → ∃ k,
    InSurface i {circuit i k} ∧ InSurface i {circuit i (k + 1)} ∧
      Certificate.edgeSign c (circuit i k) (circuit i (k + 1)) * pathSign c i (circuit i k) =
        -pathSign c i (circuit i (k + 1)) := by
  decide +kernel

theorem inSurface_zero : ∀ i, InSurface i {(0 : Fin 12)} := by
  decide +kernel

theorem exists_triangle_inSurface : ∀ i, ∃ j, InSurface i (Certificate.triangles j) := by
  decide +kernel

/-- A vertex lies in a torus exactly when the singleton does. -/
theorem vertex_mem_surface_iff (i : Fin 3) (v : Fin 12) :
    triangulation.vertex v ∈ surface i ↔ InSurface i {v} := by
  rw [← carrier_subset_iff i (triangulation.complex.singleton_mem v)]
  refine ⟨fun h => ?_, fun h => h ⟨complex.vertex v, ?_, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    have : p = complex.vertex v := by
      refine Subtype.ext (funext fun w => ?_)
      rw [AbstractSimplicialComplex.coe_vertex]
      rcases eq_or_ne w v with rfl | hw
      · rw [Pi.single_eq_same]
        refine Eq.trans ?_ hp.1.2
        exact (Finset.sum_eq_single_of_mem w (Finset.mem_univ _) fun x _ hx =>
          hp.2 x (by simpa using hx)).symm
      · rw [Pi.single_eq_of_ne hw]
        exact hp.2 w (by simpa using hw)
    rw [this]
    exact h
  · show (complex.vertex v : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace {v}
    rw [AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_singleton_self v)

variable {ρ : FundamentalGroup Space base →* GL (Fin 3) ℂ}
  {γ : ∀ x, Path.Homotopic.Quotient base x} {φ : Fin 12 → Fin 3 → ℂˣ}
  (hφ : ∀ v, φ v * φ v = 1)
  (hρ : ∀ v w : Fin 12, {v, w} ∈ triangulation.complex.faces →
    ∃ s : Fin 3 → ℂˣ, (ρ (triangulation.edgeLoop γ v w) : Matrix (Fin 3) (Fin 3) ℂ) = spectral s ∧
      ∀ c, (s c : ℂ) = φ v c * φ w c * Certificate.edgeSign c v w)

include hφ hρ

/-- **Parallel sections over a torus are multiples of the axis section.** -/
theorem exists_eq_smul_parallelVector (i : Fin 3) {U : Fin 12 → Fin 3 → ℂ}
    (hU : ∀ x y, {x, y} ∈ triangulation.complex.faces → InSurface i {x, y} →
      (ρ (triangulation.edgeLoop γ x y) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ U x = U y) :
    ∃ a : ℂ, ∀ x, InSurface i {x} → U x = a • parallelVector φ i x := by
  let w : Fin 3 → Fin 12 → ℂ := fun c x => φ x c * ∑ b, coaxis c b * U x b
  have hsq : ∀ x c, (φ x c : ℂ) * φ x c = 1 := fun x c => by
    rw [← Units.val_mul, show φ x c * φ x c = 1 from congrFun (hφ x) c, Units.val_one]
  have hstep : ∀ c x y, {x, y} ∈ triangulation.complex.faces → InSurface i {x, y} →
      w c y = Certificate.edgeSign c x y * w c x := by
    intro c x y hf hs
    obtain ⟨s, hs', hsc⟩ := hρ x y hf
    show (φ y c : ℂ) * ∑ b, coaxis c b * U y b = _
    rw [← hU x y hf hs, hs', coaxis_spectral, hsc]
    show _ = (Certificate.edgeSign c x y : ℂ) * ((φ x c : ℂ) * ∑ b, coaxis c b * U x b)
    linear_combination ((φ x c : ℂ) * Certificate.edgeSign c x y *
      ∑ b, coaxis c b * U x b) * hsq y c
  have hpath : ∀ c x, InSurface i {x} → w c x = pathSign c i x * w c 0 := by
    intro c x hx
    obtain ⟨h1, h2, h3, h4⟩ := parent_edges i x hx
    rw [hstep c _ _ h3 h4, hstep c _ _ h1 h2, pathSign, Int.cast_mul]
    ring
  have hzero : ∀ c, c ≠ i → w c 0 = 0 := by
    intro c hc
    obtain ⟨k, hk, hk', e⟩ := exists_circuit_twisted i c hc
    have h := hstep c _ _ (circuit_edge i k).1 (circuit_edge i k).2
    rw [hpath c _ hk, hpath c _ hk'] at h
    have e' := congrArg (Int.cast : ℤ → ℂ) e
    push_cast at e'
    have h' : (pathSign c i (circuit i (k + 1)) : ℂ) * w c 0 = 0 := by
      linear_combination (h + w c 0 * e') / 2
    refine (mul_eq_zero.1 h').resolve_left ?_
    have : pathSign c i (circuit i (k + 1)) ≠ 0 := by
      unfold pathSign Certificate.edgeSign
      refine mul_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_) <;> split_ifs <;>
        fin_cases c <;> simp
    exact_mod_cast this
  refine ⟨w i 0, fun x hx => funext fun b => ?_⟩
  rw [← sum_coaxis_smul_axis (U x) b, Finset.sum_eq_single i (fun c _ hc => by
    have h := hpath c x hx
    rw [hzero c hc, mul_zero] at h
    rw [(mul_eq_zero.1 h).resolve_left (Units.ne_zero _), zero_mul]) (by simp)]
  have h : (φ x i : ℂ) * ∑ a, coaxis i a * U x a = sectionSign i x * w i 0 := by
    rw [← pathSign_self i x hx]
    exact hpath i x hx
  simp only [parallelVector, Pi.smul_apply, smul_eq_mul]
  linear_combination (φ x i : ℂ) * axis i b * h - (∑ a, coaxis i a * U x a) * axis i b * hsq x i

/-- **Fundamental cycles of a torus agree up to sign.** -/
theorem exists_sign_eq_cycleSign (i : Fin 3) {U : Fin 12 → Fin 3 → ℂ}
    {ε : triangulation.Simplex 2 → ℤ} (hU0 : U 0 ≠ 0)
    (hU : ∀ x y, {x, y} ∈ triangulation.complex.faces → InSurface i {x, y} →
      (ρ (triangulation.edgeLoop γ x y) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ U x = U y)
    (hε : ∀ j, (InSurface i (Certificate.triangles j) →
      ε (triangleCell j) = 1 ∨ ε (triangleCell j) = -1) ∧
        (¬InSurface i (Certificate.triangles j) → ε (triangleCell j) = 0))
    (hz : triangulation.twistedBoundary ρ γ 1 *ᵥ
      (fun q => (ε q.1 : ℂ) * U (q.1.vertex 0) q.2) = 0) :
    ∃ κ : ℤˣ, ∀ j, ε (triangleCell j) = κ * cycleSign i j := by
  obtain ⟨b, hb⟩ := exists_eq_smul_parallelVector hφ hρ i hU
  have hb0 : b ≠ 0 := fun h => hU0 (by rw [hb 0 (inSurface_zero i), h, zero_smul])
  set z : (triangulation.twistedChainComplex ρ γ).X 2 :=
    fun q => (ε q.1 : ℂ) * U (q.1.vertex 0) q.2 with hzdef
  let y : Fin 30 → ℤ := fun j =>
    ε (triangleCell j) * sectionSign i (Certificate.least (Certificate.triangles j))
  have hY : coordMap ρ γ φ triangleCell z i = fun j => b * (y j : ℂ) := by
    funext j
    show (φ ((triangleCell j).vertex 0) i : ℂ) *
      ∑ a, coaxis i a * ((ε (triangleCell j) : ℂ) * U ((triangleCell j).vertex 0) a) = _
    by_cases hj : InSurface i (Certificate.triangles j)
    · have hmem : (triangleCell j).vertex 0 ∈ Certificate.triangles j :=
        (triangleCell j).vertex_mem 0
      have hx : InSurface i {(triangleCell j).vertex 0} :=
        ⟨fun e v hv => hj.1 e v (Finset.mem_singleton.1 hv ▸ hmem),
          fun e v hv => hj.2.1 e v (Finset.mem_singleton.1 hv ▸ hmem),
          fun e ⟨⟨v, hv, e1⟩, w, hw, e2⟩ => hj.2.2 e
            ⟨⟨v, Finset.mem_singleton.1 hv ▸ hmem, e1⟩, w, Finset.mem_singleton.1 hw ▸ hmem, e2⟩⟩
      rw [hb _ hx]
      simp only [parallelVector, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm (coaxis i _)]
      simp only [mul_assoc, ← Finset.mul_sum, coaxis_axis, mul_comm (axis i _), if_true, mul_one]
      have hsq : (φ ((triangleCell j).vertex 0) i : ℂ) * φ ((triangleCell j).vertex 0) i = 1 := by
        rw [← Units.val_mul, show φ _ i * φ _ i = 1 from congrFun (hφ _) i, Units.val_one]
      simp only [y, Int.cast_mul]
      rw [show Certificate.least (Certificate.triangles j) = (triangleCell j).vertex 0 from
        (vertex_zero (triangleCell j)).symm]
      linear_combination ((ε (triangleCell j) : ℂ) * b *
        sectionSign i ((triangleCell j).vertex 0)) * hsq
    · simp [y, (hε j).2 hj]
  have hR : castMulVec (Certificate.triangleBoundary i) (coordMap ρ γ φ triangleCell z i) = 0 := by
    have hd : ((triangulation.twistedChainComplex ρ γ).d 2 1).hom z = 0 := by
      rw [twisted_d ρ γ 1 z]
      exact hz
    rw [← coord_d_one ρ γ hφ hρ z i, hd, map_zero]
    rfl
  have hP := castMulVec_projection (Certificate.triangle_identity i)
    (coordMap ρ γ φ triangleCell z i)
  rw [castMulVec_mul, hR, map_zero] at hP
  let q : ℤ := ∑ l, Certificate.torusCoordinate i l * y l
  have hy : ∀ j, y j = q * Certificate.torusCycle i j := by
    intro j
    have h := congrFun hP j
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hY, castDot_apply] at h
    have h' : b * ((y j : ℂ) - (q : ℂ) * Certificate.torusCycle i j) = 0 := by
      simp only [q, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_sub, Finset.mul_sum]
      simp only [Finset.sum_mul] at h
      refine Eq.trans ?_ ((mul_eq_zero.1 h.symm).resolve_left two_ne_zero)
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hb0)
  have hε' : ∀ j, ε (triangleCell j) = q * cycleSign i j := fun j => by
    have h : ε (triangleCell j) * sectionSign i (Certificate.least (Certificate.triangles j)) =
      q * Certificate.torusCycle i j := hy j
    rw [cycleSign]
    linear_combination sectionSign i (Certificate.least (Certificate.triangles j)) * h -
      ε (triangleCell j) * sectionSign_mul i (Certificate.least (Certificate.triangles j))
  obtain ⟨j, hj⟩ := exists_triangle_inSurface i
  have hq : IsUnit q := by
    refine isUnit_of_mul_isUnit_left (y := cycleSign i j) ?_
    rw [← hε' j]
    exact Int.isUnit_iff.2 ((hε j).1 hj)
  exact ⟨hq.unit, hε'⟩

end ThetaCircle

end
