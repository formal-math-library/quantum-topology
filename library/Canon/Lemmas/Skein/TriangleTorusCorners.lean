/-
The reduced stated skein algebra of the ideal triangle and the quantum torus of the triangle.
-/
import Canon.Skein.ReducedStated
import Canon.Skein.TriangleQuantumTorus
import Canon.Lemmas.Skein.TriangleQuantumTorus
import Canon.Lemmas.QuantumTrace.TriangleTraceKernel
import Canon.Lemmas.QuantumTrace.BadArc.Flat
import Canon.Lemmas.Skein.BadArcs

/-!
# The reduced stated skein algebra of the ideal triangle

The stated skein algebra of a smooth ideal triangle maps to the quantum torus of the triangle
with the values of the quantum trace on the corner arcs, written in the generators of the three
corners, and every algebra map that kills the arcs with the states `(-, +)` factors through
this map.  In the model triangle these arcs are bad arcs and, conversely, every bad arc is
killed, so the reduced stated skein algebra is the quantum torus (Costantino and Lê,
Theorem 7.11).  For a space of glued triangles the triangular decomposition followed by such a
map on every face kills the bad arcs.

## Main statements

* `Skein.StatedSkein.exists_algHom_triangleTorus`: the map onto the quantum torus and its
  universal property.
* `Skein.ReducedStatedSkein.exists_algEquiv_triangleTorus`: Theorem 7.11 for the model triangle.
* `Skein.IsTriangularDecomposition.map_apply_mk_eq_zero_of_isBadArc`: the decomposition followed
  by such maps kills the bad arcs of a space of glued triangles.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function MulOpposite Surface

noncomputable section

universe u v

namespace Skein

namespace TriangleQuantumTorus

variable {R : Type*} [CommRing R]

/-- The unit of the quantum torus of the triangle whose value is the generator `i`. -/
def genUnit (q : Rˣ) (i : Fin 3) : (TriangleQuantumTorus R q)ˣ :=
  QuantumTorus.eUnit q triangleTorusForm (Pi.single i 1)

/-- The value of the unit of a generator. -/
theorem coe_genUnit (q : Rˣ) (i : Fin 3) : (genUnit q i : TriangleQuantumTorus R q) = gen q i :=
  rfl

end TriangleQuantumTorus

open TriangleQuantumTorus (genUnit coe_genUnit gen)

section Triangle

variable {R : Type*} [CommRing R] {r : Rˣ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The stated skein algebra of a triangle maps to the quantum torus.**  On the stated skein
algebra of a smooth ideal triangle there is an algebra map `T` to the quantum torus which sends
the arc around the corner opposite to the side `i`, from the side `i + 2` to the side `i + 1`, to
the power `ε` of the generator of the corner for the states `(ε, ε)`, to `0` for `(-, +)`, and to
`r⁻¹` times the next generator times the inverse of the one after for `(+, -)`; every algebra
map which kills the arcs with the states `(-, +)` factors through `T`. -/
theorem StatedSkein.exists_algHom_triangleTorus (hτ : τ.IsSmooth (𝓡∂ 2) o) :
    ∃ T : StatedSkein o R r →ₐ[R] TriangleQuantumTorus R (r ^ 2),
      (∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
        p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
        (∀ ε : ℤˣ, K.IsVerticalArc p₁ p₂ ε ε → T (StatedSkein.mk o R r K) =
          ((genUnit (r ^ 2) i ^ (ε : ℤ) : (TriangleQuantumTorus R (r ^ 2))ˣ) :
            TriangleQuantumTorus R (r ^ 2))) ∧
        (K.IsVerticalArc p₁ p₂ (-1) 1 → T (StatedSkein.mk o R r K) = 0) ∧
        (K.IsVerticalArc p₁ p₂ 1 (-1) → T (StatedSkein.mk o R r K) =
          ((r⁻¹ : Rˣ) : R) • ((genUnit (r ^ 2) (i + 1) : TriangleQuantumTorus R (r ^ 2)) *
            ((genUnit (r ^ 2) (i + 2))⁻¹ : (TriangleQuantumTorus R (r ^ 2))ˣ)))) ∧
      ∀ {B : Type*} [Ring B] [Algebra R B] (π : StatedSkein o R r →ₐ[R] B),
        (∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
          K.IsVerticalArc p₁ p₂ (-1) 1 → p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) →
          p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) → π (StatedSkein.mk o R r K) = 0) →
        ∃ f : TriangleQuantumTorus R (r ^ 2) →ₐ[R] B, f.comp T = π := by
  classical
  have hs := IdealTriangulation.side_unit_injective τ
  obtain ⟨T₀, hT₀⟩ := Skein.exists_algHom_cornerValue (R := R) r hτ
  obtain ⟨g, hg⟩ := ChekhovFock.exists_algHom_balanced_of_units r τ.side () hs
    (genUnit (r ^ 2)) fun i => (TriangleQuantumTorus.smul_e_single_mul_e_single i).symm
  obtain ⟨φ, hφ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o τ hτ () hs R r
  set T : StatedSkein o R r →ₐ[R] TriangleQuantumTorus R (r ^ 2) := g.comp T₀ with hT
  have hsame : ∀ (i : Fin 3) (ε : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      p₁.1 ∈ τ.edgeSet (τ.side () (i + 2)) → p₂.1 ∈ τ.edgeSet (τ.side () (i + 1)) →
      (K.IsVerticalArc p₁ p₂ (-1) 1 → T (StatedSkein.mk o R r K) = 0) ∧
      (K.IsVerticalArc p₁ p₂ ε ε → T (StatedSkein.mk o R r K) =
        ((genUnit (r ^ 2) i ^ (ε : ℤ) : (TriangleQuantumTorus R (r ^ 2))ˣ) :
          TriangleQuantumTorus R (r ^ 2))) := by
    intro i ε K p₁ p₂ h₁ h₂
    have h := triangleValues_of_cornerValue hT₀ i K p₁ p₂ ε h₁ h₂
    refine ⟨fun hK => ?_, fun hK => ?_⟩
    · rw [hT, AlgHom.comp_apply, h.1 hK, map_zero]
    · rw [hT, AlgHom.comp_apply, hg i ε _ (h.2 hK)]
  refine ⟨T, fun i K p₁ p₂ h₁ h₂ => ⟨fun ε hK => (hsame i ε K p₁ p₂ h₁ h₂).2 hK,
    fun hK => (hsame i 1 K p₁ p₂ h₁ h₂).1 hK, fun hK => ?_⟩, fun {B} _ _ π hπ => ?_⟩
  · have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
    rw [← hφ (i + 1) 1 (-1) K p₁ p₂ hK h₁' h₂]
    -- relation (44) gives the value for the states `(+, -)`
    have e1 : i + 1 = i + 2 + 2 := (by decide : ∀ j : Fin 3, j + 1 = j + 2 + 2) i
    have h := congrArg (fun x => T (φ x))
      (TriangleAlgebra.gen_pos_neg (R := R) (r := r) (i + 2))
    simp only [map_smul, map_sub, map_mul, ← e1] at h
    -- the values on the generators of equal states and of the states `(-, +)`
    have hgen : ∀ j : Fin 3, (∀ ε : ℤˣ, T (φ (TriangleAlgebra.gen R r (j + 1, ε, ε))) =
        ((genUnit (r ^ 2) j ^ (ε : ℤ) : (TriangleQuantumTorus R (r ^ 2))ˣ) :
          TriangleQuantumTorus R (r ^ 2))) ∧
        T (φ (TriangleAlgebra.gen R r (j + 1, -1, 1))) = 0 := by
      intro j
      refine ⟨fun ε => ?_, ?_⟩
      · obtain ⟨L, q₁, q₂, hL, g₁, g₂⟩ := exists_isVerticalArc_mem_edgeSet hτ (j + 1) ε ε
        rw [hφ (j + 1) ε ε L q₁ q₂ hL g₁ g₂]
        rw [add_assoc] at g₁
        exact (hsame j ε L q₁ q₂ g₁ g₂).2 hL
      · obtain ⟨L, q₁, q₂, hL, g₁, g₂⟩ := exists_isVerticalArc_mem_edgeSet hτ (j + 1) (-1) 1
        rw [hφ (j + 1) (-1) 1 L q₁ q₂ hL g₁ g₂]
        rw [add_assoc] at g₁
        exact (hsame j 1 L q₁ q₂ g₁ g₂).1 hL
    have a0 : i + 2 = i + 1 + 1 := (by decide : ∀ j : Fin 3, j + 2 = j + 1 + 1) i
    have b0 := (hgen (i + 1)).1 1
    have b2 := (hgen (i + 1)).2
    rw [← a0] at b0 b2
    rw [b0, (hgen (i + 2)).1 (-1), b2, zero_mul, sub_zero, Units.val_one, zpow_one,
      Units.val_neg, Units.val_one, zpow_neg, zpow_one] at h
    calc T (φ (TriangleAlgebra.gen R r (i + 1, 1, -1)))
        = ((r⁻¹ ^ 5 : Rˣ) : R) • (((r ^ 5 : Rˣ) : R) •
            T (φ (TriangleAlgebra.gen R r (i + 1, 1, -1)))) := by
          rw [smul_smul, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, one_smul]
      _ = _ := by
          rw [h, smul_smul, ← Units.val_mul]
          congr 2
          group
  · have h0 : ∀ k : Fin 3, π.comp φ.toAlgHom (TriangleAlgebra.gen R r (k, -1, 1)) = 0 := by
      intro k
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, k = j + 1 := ⟨k + 2, by revert k; decide⟩
      obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ (j + 1) (-1) 1
      change π (φ (TriangleAlgebra.gen R r (j + 1, -1, 1))) = 0
      rw [hφ (j + 1) (-1) 1 K p₁ p₂ hK h₁ h₂]
      rw [add_assoc] at h₁
      exact hπ j K p₁ p₂ hK h₁ h₂
    let w : Fin 3 → Bˣ := fun i =>
      ⟨π.comp φ.toAlgHom (TriangleAlgebra.gen R r (i + 1, 1, 1)),
        π.comp φ.toAlgHom (TriangleAlgebra.gen R r (i + 1, -1, -1)),
        TriangleAlgebra.map_gen_pos_pos_mul_map_gen_neg_neg _ h0 (i + 1),
        TriangleAlgebra.map_gen_neg_neg_mul_map_gen_pos_pos _ h0 (i + 1)⟩
    let f : TriangleQuantumTorus R (r ^ 2) →ₐ[R] B := TriangleQuantumTorus.lift w fun i =>
      (TriangleAlgebra.map_gen_pos_pos_mul_map_gen_pos_pos (π.comp φ.toAlgHom) (i + 1)).symm
    have hf : ∀ i, Units.map f.toRingHom.toMonoidHom (genUnit (r ^ 2) i) = w i :=
      fun i => Units.ext (TriangleQuantumTorus.lift_e_single w _ i)
    refine ⟨f, algHom_ext_of_cornerArcs hτ fun i K p₁ p₂ ε h₁ h₂ => ⟨fun hK => ?_, fun hK => ?_⟩⟩
    · rw [AlgHom.comp_apply, (hsame i ε K p₁ p₂ h₁ h₂).1 hK, map_zero,
        hπ i K p₁ p₂ hK h₁ h₂]
    · have h₁' : p₁.1 ∈ τ.edgeSet (τ.side () (i + 1 + 1)) := by rwa [add_assoc]
      rw [AlgHom.comp_apply, (hsame i ε K p₁ p₂ h₁ h₂).2 hK,
        ← hφ (i + 1) ε ε K p₁ p₂ hK h₁' h₂]
      have hz : f ((genUnit (r ^ 2) i ^ (ε : ℤ) : (TriangleQuantumTorus R (r ^ 2))ˣ) :
          TriangleQuantumTorus R (r ^ 2)) = ((w i ^ (ε : ℤ) : Bˣ) : B) := by
        rw [← hf i, ← map_zpow]
        rfl
      rw [hz]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [Units.val_one, zpow_one]
        rfl
      · rw [Units.val_neg, Units.val_one, zpow_neg, zpow_one]
        rfl

end Triangle

section Model

open Surface.IdealRealization Surface.IdealTriangulation

/-- Every edge label of the model triangle is a side. -/
theorem modelTriangleSide_surjective (e : Fin 3) :
    ∃ f k, modelTriangleSide.{u} f k = e :=
  ⟨PUnit.unit, e, rfl⟩

/-- The coordinate `k` of a point of the model triangle. -/
def modelCoord (k : Fin 3) : ModelTriangle.{u} → ℝ :=
  Quot.lift (fun p => (p.2 : Fin 3 → ℝ) k) fun p q h => by
    obtain ⟨a, b, hne, hab, -⟩ := h
    exact absurd (Prod.ext (Subsingleton.elim p.1 q.1) hab) hne

/-- The coordinate of a point given by a point of the triangle. -/
theorem modelCoord_mk (k : Fin 3) (f : PUnit.{u + 1}) (x : idealTriangle) :
    modelCoord k (IdealRealization.mk modelTriangleSide f x) = (x : Fin 3 → ℝ) k :=
  rfl

/-- The coordinates of the model triangle are continuous. -/
theorem continuous_modelCoord (k : Fin 3) : Continuous (modelCoord.{u} k) :=
  continuous_quot_lift _
    (continuous_sigma fun _ => (continuous_apply k).comp continuous_subtype_val)

/-- Two coordinates of a point of the triangle add up to at most `1`. -/
theorem coord_add_le_one (x : idealTriangle) {i j : Fin 3} (h : i ≠ j) :
    (x : Fin 3 → ℝ) i + (x : Fin 3 → ℝ) j ≤ 1 := by
  have hs : (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 := by
    simpa [Fin.sum_univ_three] using x.2.1.2
  have h0 := idealTriangle_nonneg x.2 0
  have h1 := idealTriangle_nonneg x.2 1
  have h2 := idealTriangle_nonneg x.2 2
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]; linarith)

/-- Near the cusps of the model triangle no coordinate is `1 / 2`. -/
theorem modelCoord_ne_half (k : Fin 3) {z : ModelTriangle.{u}}
    (hz : z ∈ cuspDomain modelTriangleSide.{u}) : modelCoord k z ≠ 1 / 2 := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨i, hi⟩ := mk_mem_cuspDomain_iff.1 hz
  have h := lt_of_norm_cornerCoord_lt x.2 i hi
  rw [modelCoord_mk]
  by_cases hik : i = k
  · rw [← hik]
    exact h.ne'
  · have := coord_add_le_one x hik
    exact (by linarith : (x : Fin 3 → ℝ) k < 1 / 2).ne

/-- **The corner arcs of the model triangle.**  For every `k` and all states `μ`, `ν` there is a
corner arc of the model triangle which is a vertical arc from the side `k`, with state `μ`, to
the side `k + 2`, with state `ν`. -/
theorem exists_isCornerArc_isVerticalArc (k : Fin 3) (μ ν : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) (p₁ p₂ : ModelTriangle.{u} × ℝ),
      K.IsCornerArc ModelTriangle.orientation.{u} μ ν ∧ K.IsVerticalArc p₁ p₂ μ ν ∧
        p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet k ∧
        p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (k + 2) := by
  have hb : IsBoundarySide modelTriangleSide.{u} PUnit.unit k := fun p hp =>
    Prod.ext (Subsingleton.elim _ _) hp
  have hsurj := modelTriangleSide_surjective.{u}
  have hc : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨ψ, h⟩ := exists_isCuspCorner hb hc le_rfl
  have hψ := h.isOrientedCorner hsurj hb hc le_rfl
  obtain ⟨x, hx0, hx1, hxe⟩ := h.isSidePoint_neg hb hc le_rfl hsurj one_pos
  obtain ⟨f', k', -, hpos⟩ := h.exists_isSidePoint_pos hb hc le_rfl hsurj
  obtain ⟨y, hy0, hy1, hye⟩ := hpos 1 one_pos
  -- the coordinate `k` stays above `1 / 2` along the arc
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  rw [Real.arctan_one] at hx1 hy1
  set γ : ℝ → ModelTriangle.{u} := fun t => ψ (arch (fun t => 2 * t - 1) t) with hγdef
  have hcont : ContinuousOn γ (Icc 0 1) :=
    (h.contMDiffOn hb hc.le).continuousOn.comp
      (by unfold arch; fun_prop : Continuous (arch fun t : ℝ => 2 * t - 1)).continuousOn
      fun t _ => PuncturedHalfPlane.arch_ne_zero t
  have hγ0 : γ 0 = IdealRealization.mk modelTriangleSide PUnit.unit x := by
    rw [hγdef]
    simp only [arch_zero_eq_halfPlanePt]
    exact hxe.symm
  have hγ1 : γ 1 = IdealRealization.mk modelTriangleSide f' y := by
    rw [hγdef]
    simp only [arch_one_eq_halfPlanePt]
    exact hye.symm
  have hk : 1 / 2 < (x : Fin 3 → ℝ) k := by
    have := idealTriangle_sum x.2 k
    linarith
  have hky : 1 / 2 < (y : Fin 3 → ℝ) k := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
      ((continuous_modelCoord k).comp_continuousOn hcont)
      (show (1 / 2 : ℝ) ∈ Icc ((modelCoord k ∘ γ) 1) ((modelCoord k ∘ γ) 0) by
        simp only [Function.comp_apply, hγ0, hγ1, modelCoord_mk, mem_Icc]
        exact ⟨hle, hk.le⟩)
    exact modelCoord_ne_half k (h _ (PuncturedHalfPlane.arch_ne_zero t)).1 e
  have hk' : k' = k + 2 := by
    by_contra hne
    have hne' : k ≠ k' + 1 := fun e =>
      hne (by rw [e]; exact (by decide : ∀ j : Fin 3, j = j + 1 + 2) k')
    have := coord_add_le_one y hne'
    linarith
  have hT := hψ.isTangleParam_arch
  refine ⟨arcTangle hT μ ν, (γ 0, 0), (γ 1, 1), isCornerArc_arcTangle_arch hψ hT _ _,
    isVerticalArc_arcTangle_verticalBand (by norm_num) hT hψ.injOn_arch _ _, ?_, ?_⟩
  · exact ⟨(), k, x, rfl, hx0, hγ0.symm⟩
  · refine ⟨(), k + 2, y, rfl, ?_, hγ1.symm⟩
    rw [← hk']
    exact hy0

/-- **The bad arcs of the model triangle.**  For every `k` there is a bad arc of the model
triangle which is a vertical arc from the side `k`, with state `-`, to the side `k + 2`, with
state `+`. -/
theorem exists_isBadArc_isVerticalArc (k : Fin 3) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) (p₁ p₂ : ModelTriangle.{u} × ℝ),
      K.IsBadArc ModelTriangle.orientation.{u} ∧ K.IsVerticalArc p₁ p₂ (-1) 1 ∧
        p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet k ∧
        p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (k + 2) :=
  let ⟨K, p₁, p₂, hK, h⟩ := exists_isCornerArc_isVerticalArc.{u} k (-1) 1
  ⟨K, p₁, p₂, hK.isBadArc, h⟩

/-- **The arcs with the states `(-, +)` of the model triangle lie in the ideal of bad arcs.** -/
theorem mk_mem_badArcIdeal_of_isVerticalArc {R : Type*} [CommRing R] {r : Rˣ} (i : Fin 3)
    {K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}} {p₁ p₂ : ModelTriangle.{u} × ℝ}
    (hK : K.IsVerticalArc p₁ p₂ (-1) 1)
    (h₁ : p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 2))
    (h₂ : p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 1)) :
    StatedSkein.mk ModelTriangle.orientation R r K ∈
      StatedSkein.badArcIdeal ModelTriangle.orientation R r := by
  obtain ⟨K', q₁, q₂, hbad, hK', g₁, g₂⟩ := exists_isBadArc_isVerticalArc.{u} (i + 2)
  rw [(by decide : ∀ j : Fin 3, j + 2 + 2 = j + 1) i] at g₂
  rw [StatedSkein.mk_eq_of_isVerticalArc ModelTriangle.orientation ModelTriangle.triangulation
    ModelTriangle.isSmooth_triangulation () (side_unit_injective _) R r
    ((by decide : ∀ j : Fin 3, j + 2 ≠ j + 1) i) hK hK' h₁ g₁ h₂ g₂]
  exact TwoSidedIdeal.subset_span ⟨K', hbad, rfl⟩

/-- The quotient map of the model triangle kills the arcs with the states `(-, +)`. -/
theorem ofStatedSkein_mk_eq_zero_of_isVerticalArc {R : Type*} [CommRing R] {r : Rˣ} (i : Fin 3)
    {K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}} {p₁ p₂ : ModelTriangle.{u} × ℝ}
    (hK : K.IsVerticalArc p₁ p₂ (-1) 1)
    (h₁ : p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 2))
    (h₂ : p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 1)) :
    ReducedStatedSkein.ofStatedSkein ModelTriangle.orientation R r
      (StatedSkein.mk ModelTriangle.orientation R r K) = 0 :=
  ((RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ _).1
    (mk_mem_badArcIdeal_of_isVerticalArc i hK h₁ h₂))).trans
      (map_zero (ReducedStatedSkein.ofStatedSkein ModelTriangle.orientation R r))

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **A tensor power of maps of the triangle kills the bad arcs of a space of glued triangles**
after the triangular decomposition, when each of the maps kills the arcs with the states
`(-, +)`. -/
theorem IsTriangularDecomposition.map_apply_mk_eq_zero_of_isBadArc {ι : Type u} [Fintype ι] {E : Type v}
    {side : ι → Fin 3 → E} [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ i k, side i k = e}
    {ρ₀ : StatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
      ⨂[R] _ : ι, StatedSkein ModelTriangle.orientation.{u} R r}
    (hρ₀ : IsTriangularDecomposition (ofSide side hsurj hs.out) ModelTriangle.triangulation.{u} ρ₀)
    {A : Type*} [Ring A] [Algebra R A]
    (φ : StatedSkein ModelTriangle.orientation.{u} R r →ₐ[R] A)
    (hφ : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u})
      (p₁ p₂ : ModelTriangle.{u} × ℝ), K.IsVerticalArc p₁ p₂ (-1) 1 →
      p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 2) →
      p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 1) →
      φ (StatedSkein.mk ModelTriangle.orientation R r K) = 0)
    {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)}
    (hT : T.IsBadArc IdealRealization.orientation) :
    PiTensorProduct.map (fun _ => φ.toLinearMap)
      (ρ₀ (StatedSkein.mk IdealRealization.orientation R r T)) = 0 := by
  have hne : Nonempty ι := by
    obtain ⟨_, ⟨ψ, -, -⟩, -⟩ := hT
    obtain ⟨f, -, -⟩ := IdealRealization.exists_rep (ψ 0)
    exact ⟨f⟩
  obtain ⟨f, i, hm, hfan⟩ := exists_mk_eq_mk_halfCircle_of_isBadArc hT R r
  have hper : (1 : ℝ) ≤ CuspCycle.per (doublePerm hs.out) (Sum.inl f, i) :=
    Nat.one_le_cast.2 (CuspCycle.per_pos (doublePerm hs.out) (Sum.inl f, i))
  have hw : 1 / (3 * (CuspCycle.per (doublePerm hs.out) (Sum.inl f, i) : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨γ, hγ, h, e⟩ := hfan (1 / 8)
    (1 / (3 * CuspCycle.per (doublePerm hs.out) (Sum.inl f, i))) (by norm_num) (by norm_num)
    (by positivity) hw
  rw [e]
  refine hρ₀.map_apply_mk_eq_zero_of_fan _ (fun _ x y K p₁ p₂ k hK h₁ h₂ => ?_) hm
    (ρ := 1 / 8) (w := 1 / (3 * CuspCycle.per (doublePerm hs.out) (Sum.inl f, i))) (by norm_num)
    (by norm_num) (by positivity) ?_ hγ h
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, k = j + 1 :=
      ⟨k + 2, (by decide : ∀ j : Fin 3, j = j + 2 + 1) k⟩
    rw [add_assoc] at h₁
    change φ (x * StatedSkein.mk ModelTriangle.orientation R r K * y) = 0
    rw [map_mul, map_mul, hφ j K p₁ p₂ hK h₁ h₂, mul_zero, zero_mul]
  · rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith

/-- The map onto the quantum torus kills the bad arcs of the model triangle. -/
theorem apply_mk_eq_zero_of_isBadArc
    (φ : StatedSkein ModelTriangle.orientation.{u} R r →ₐ[R] TriangleQuantumTorus R (r ^ 2))
    (hφ : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u})
      (p₁ p₂ : ModelTriangle.{u} × ℝ), K.IsVerticalArc p₁ p₂ (-1) 1 →
      p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 2) →
      p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 1) →
      φ (StatedSkein.mk ModelTriangle.orientation R r K) = 0)
    {T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    (hT : T.IsBadArc ModelTriangle.orientation) :
    φ (StatedSkein.mk ModelTriangle.orientation R r T) = 0 := by
  have hsurj := modelTriangleSide_surjective.{u}
  obtain ⟨ρ₀, hρ₀, -, hval⟩ := exists_isTriangularDecomposition_of_subsingleton
    (Δ := ofSide modelTriangleSide.{u} hsurj sideLeTwo_modelTriangleSide)
    (isSmooth_ofSide hsurj) ModelTriangle.isSmooth_triangulation PUnit.unit (fun _ _ e => e)
    (χ := fun _ => id) (fun _ _ => rfl) R r
  have h := hρ₀.map_apply_mk_eq_zero_of_isBadArc φ hφ hT
  rw [hval T T rfl (fun _ => rfl), PiTensorProduct.map_tprod] at h
  have h' := congrArg (PiTensorProduct.subsingletonEquiv (R := R)
    (s := fun _ : PUnit.{u + 1} => TriangleQuantumTorus R (r ^ 2)) PUnit.unit) h
  rwa [map_zero, PiTensorProduct.subsingletonEquiv_apply_tprod] at h'

variable (R r) in
/-- **Theorem 7.11 of Costantino and Lê, for the model triangle**: the reduced stated skein
algebra of the ideal triangle is the quantum torus, by an isomorphism with the values of the
quantum trace on the corner arcs. -/
theorem ReducedStatedSkein.exists_algEquiv_triangleTorus :
    ∃ e : ReducedStatedSkein ModelTriangle.orientation.{u} R r ≃ₐ[R]
        TriangleQuantumTorus R (r ^ 2),
      ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u})
        (p₁ p₂ : ModelTriangle.{u} × ℝ),
        p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 2) →
        p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (i + 1) →
        (∀ ε : ℤˣ, K.IsVerticalArc p₁ p₂ ε ε →
          e (ReducedStatedSkein.ofStatedSkein _ R r (StatedSkein.mk _ R r K)) =
            ((genUnit (r ^ 2) i ^ (ε : ℤ) : (TriangleQuantumTorus R (r ^ 2))ˣ) :
              TriangleQuantumTorus R (r ^ 2))) ∧
        (K.IsVerticalArc p₁ p₂ (-1) 1 →
          e (ReducedStatedSkein.ofStatedSkein _ R r (StatedSkein.mk _ R r K)) = 0) ∧
        (K.IsVerticalArc p₁ p₂ 1 (-1) →
          e (ReducedStatedSkein.ofStatedSkein _ R r (StatedSkein.mk _ R r K)) =
            ((r⁻¹ : Rˣ) : R) • ((genUnit (r ^ 2) (i + 1) : TriangleQuantumTorus R (r ^ 2)) *
              ((genUnit (r ^ 2) (i + 2))⁻¹ : (TriangleQuantumTorus R (r ^ 2))ˣ))) := by
  set π := ReducedStatedSkein.ofStatedSkein ModelTriangle.orientation.{u} R r with hπdef
  obtain ⟨T, hT, huniv⟩ := StatedSkein.exists_algHom_triangleTorus (R := R) (r := r)
    ModelTriangle.isSmooth_triangulation.{u}
  obtain ⟨f, hf⟩ := huniv π fun i K p₁ p₂ hK h₁ h₂ =>
    ofStatedSkein_mk_eq_zero_of_isVerticalArc i hK h₁ h₂
  have hle : StatedSkein.badArcIdeal ModelTriangle.orientation.{u} R r ≤
      TwoSidedIdeal.ker T.toRingHom := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ ⟨K, hK, rfl⟩
    exact (TwoSidedIdeal.mem_ker _).2 (apply_mk_eq_zero_of_isBadArc T
      (fun i K p₁ p₂ hK h₁ h₂ => (hT i K p₁ p₂ h₁ h₂).2.1 hK) hK)
  let g : ReducedStatedSkein ModelTriangle.orientation.{u} R r →ₐ[R]
      TriangleQuantumTorus R (r ^ 2) :=
    RingCon.liftₐ _ T fun x y hxy => by
      have h1 := (TwoSidedIdeal.mem_ker _).1 (hle ((TwoSidedIdeal.rel_iff _ x y).1 hxy))
      rw [map_sub, sub_eq_zero] at h1
      exact h1
  have hg : g.comp π = T := AlgHom.ext fun _ => rfl
  have hTf : T = (g.comp f).comp T := by
    rw [AlgHom.comp_assoc, hf, hg]
  have h₁ : g.comp f = AlgHom.id R _ := by
    refine QuantumTorus.algHom_ext_single (r ^ 2) triangleTorusForm fun i => ?_
    obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ :=
      exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation.{u} (i + 1) (1 : ℤˣ) 1
    rw [add_assoc] at h₁
    have hi := (hT i K p₁ p₂ h₁ h₂).1 1 hK
    rw [Units.val_one, zpow_one, coe_genUnit] at hi
    change g.comp f (gen (r ^ 2) i) = gen (r ^ 2) i
    rw [← hi]
    exact (DFunLike.congr_fun hTf _).symm
  have h₂ : f.comp g = AlgHom.id R _ := by
    refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ : ∃ x, π x = y := Quotient.inductionOn y fun x => ⟨x, rfl⟩
    exact (congrArg f (DFunLike.congr_fun hg x)).trans (DFunLike.congr_fun hf x)
  refine ⟨AlgEquiv.ofAlgHom g f h₁ h₂, fun i K p₁ p₂ hp₁ hp₂ => ⟨fun ε hK => ?_, fun hK => ?_,
    fun hK => ?_⟩⟩
  · exact (DFunLike.congr_fun hg _).trans ((hT i K p₁ p₂ hp₁ hp₂).1 ε hK)
  · exact (DFunLike.congr_fun hg _).trans ((hT i K p₁ p₂ hp₁ hp₂).2.1 hK)
  · exact (DFunLike.congr_fun hg _).trans ((hT i K p₁ p₂ hp₁ hp₂).2.2 hK)

end Model

end Skein
