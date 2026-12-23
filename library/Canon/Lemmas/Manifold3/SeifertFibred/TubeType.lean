import Canon.Lemmas.FurtherTheory.Manifold3.BoundaryEmbedding
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveTransition
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred

/-!
# The type of a fibre of a Seifert fibration

Two fibred solid tori of the types `(p, α)` and `(p', α')` with one core have `α = α'`, and
`p' ≡ p` or `p' ≡ -p` modulo `α`, the sign being that of the change of orientation.

## Main results

* `Manifold3.SeifertFibration.IsTubeChart.modEq_or_modEq_neg`: the statement for open tubes.
* `Manifold3.SeifertFibration.FibredTube.α_eq_and_modEq`: for fibred solid tori, also in manifolds
  with boundary.
-/

open Set Filter Topology Metric
open scoped Manifold ComplexConjugate

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {p p' : ℤ} {q q' : ℕ}
  {φ φ' : ℂ × Circle → M} {j j' : ℂ → Quotient S.fibres}

/-- An injective planar map that fixes the centre turns once around it on small circles, in one of
the two senses. -/
theorem exists_direction_degree {G : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hW0 : (0 : ℂ) ∈ W)
    (hGc : ContinuousOn G W) (hGi : InjOn G W) (hG0 : G 0 = 0) :
    ∃ ε > 0, ∀ r : ℝ, 0 < r → r < ε → ∃ f : C(Circle, Circle), (∀ u : Circle, G (r * u) ≠ 0 ∧
      G (r * u) = ‖G (r * u)‖ * f u) ∧ (Circle.degree f = 1 ∨ Circle.degree f = -1) := by
  rcases Complex.isOrientationPreservingAt_or_conj hW hGc hGi hW0 with h | h <;>
    obtain ⟨ε, hε, H⟩ := h.exists_homotopic_id_circle <;>
    refine ⟨ε, hε, fun r hr hrε => ?_⟩ <;> obtain ⟨hne, f, hf, hom⟩ := H r hr hrε <;>
    simp only [zero_add, hG0, sub_zero, map_zero] at hne hf
  · exact ⟨f, fun u => ⟨hne u, hf u⟩, .inl (by rw [Circle.degree_eq_of_homotopic hom,
      Circle.degree_id])⟩
  · refine ⟨Circle.invMap.comp f, fun u => ⟨fun h0 => hne u (by rw [h0, map_zero]), ?_⟩,
      .inr (by rw [Circle.degree_invMap_comp, Circle.degree_eq_of_homotopic hom,
        Circle.degree_id])⟩
    have := congrArg conj (hf u)
    rwa [Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.norm_conj,
      ← Circle.coe_inv_eq_conj] at this

/-- **The type of a fibre.** Two tubes over charts centred at one point have types that agree modulo
the multiplicity, up to the sign. -/
theorem SeifertFibration.IsTubeChart.modEq_or_modEq_neg (h : S.IsTubeChart p q φ j)
    (h' : S.IsTubeChart p' q' φ' j') (h0 : j 0 = j' 0) :
    p ≡ p' [ZMOD q] ∨ p ≡ -p' [ZMOD q] := by
  obtain ⟨W, G, T, hWo, hW0, hGc, hGi, hG0, -, hTc, hTi, hT⟩ := h.exists_change h' h0
  obtain ⟨ε, hε, hdir⟩ := exists_direction_degree hWo hW0 hGc hGi hG0
  obtain ⟨ρ₀, hρ₀, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hWo.mem_nhds hW0)
  obtain ⟨ρ, hρ, hρ1, hρρ, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ ρ₀ ∧ ρ < ε :=
    ⟨min 1 (min ρ₀ (ε / 2)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)⟩
  have hAρ : ∀ a : ℂ × Circle, ‖a.1‖ ≤ ρ → a ∈ tubeProj p q ⁻¹' W := fun a ha => hball <| by
    rw [mem_closedBall_zero_iff, norm_tubeProj]
    exact (pow_le_of_le_one (norm_nonneg _) (ha.trans hρ1) h.isTube.ne_zero).trans (ha.trans hρρ)
  obtain ⟨g, g₀, hcore, -, -, rfl, -⟩ :=
    h.exists_fibre_change h' hW0 hGi hG0 hTc hTi hT hρ hAρ
  have hg₀ : Circle.degree g₀ = 1 ∨ Circle.degree g₀ = -1 :=
    Circle.degree_eq_one_or_neg_one_of_injective g₀ fun u v huv => congrArg Prod.snd
      (hTi (hAρ (0, u) (by simp [hρ.le])) (hAρ (0, v) (by simp [hρ.le]))
        (by rw [hcore, hcore, huv]))
  -- a closed curve near the core which lies over a small circle
  obtain ⟨x, y, hxy⟩ := id h.isTube.isCoprime
  have hz : ∀ n : ℤ, Continuous fun u : Circle => u ^ n := continuous_zpow
  let c : Circle → ℂ × Circle := fun u => (ρ * (u ^ y : Circle), u ^ (-x))
  have hc : Continuous c :=
    (continuous_const.mul (continuous_subtype_val.comp (hz y))).prodMk (hz (-x))
  have hcn : ∀ u, ‖(c u).1‖ = ρ := fun u => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hcp : ∀ u, tubeProj p q (c u) = (ρ ^ q : ℝ) * u := fun u => by
    have : (u ^ y) ^ q * (u ^ (-x)) ^ (-p) = u := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
        show y * q + -x * -p = 1 by linarith, zpow_one]
    simp only [tubeProj, c]
    rw [mul_pow, mul_assoc, ← Circle.coe_pow, ← Circle.coe_mul, this, Complex.ofReal_pow]
  obtain ⟨f, hf, hfd⟩ := hdir (ρ ^ q) (pow_pos hρ q)
    ((pow_le_of_le_one hρ.le hρ1 h.isTube.ne_zero).trans_lt hρε)
  have hTp : ∀ u, tubeProj p' q (T (c u)) = G ((ρ ^ q : ℝ) * u) := fun u => by
    rw [(hT _ (hAρ _ (hcn u).le)).2, hcp]
  have hTcc : Continuous fun u => T (c u) := hTc.comp_continuous hc fun u => hAρ _ (hcn u).le
  -- the degrees of the two coordinates of its image
  let D₁ : C(Circle, Circle) := ⟨fun u => Jordan.dir (T (c u)).1,
    Jordan.continuousOn_dir.comp_continuous hTcc.fst fun u =>
      fst_ne_zero_of_tubeProj_eq h.isTube.ne_zero (hTp u) (hf u).1⟩
  let D₂ : C(Circle, Circle) := ⟨fun u => (T (c u)).2, hTcc.snd⟩
  have hD₂ : Circle.degree D₂ = Circle.degree g₀ * -x := by
    rw [← Circle.degree_zpow (-x), ← Circle.degree_comp]
    refine Circle.degree_eq_of_homotopic ⟨{
      toFun := fun a => (T (((1 - (a.1 : ℝ) : ℝ) : ℂ) * (c a.2).1, (c a.2).2)).2
      continuous_toFun := ?_
      map_zero_left := fun u => by simp [D₂]
      map_one_left := fun u => by simp [hcore, c] }⟩
    have hcc := hc.comp (continuous_snd : Continuous fun a : unitInterval × Circle => a.2)
    refine (hTc.comp_continuous (((Complex.continuous_ofReal.comp (by fun_prop)).mul
      hcc.fst).prodMk hcc.snd) fun a => hAρ _ ?_).snd
    simp only [Function.comp_apply, Pi.mul_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 a.1.2.2), hcn]
    exact mul_le_of_le_one_left hρ.le (sub_le_self _ a.1.2.1)
  have hfD : Circle.degree f = q * Circle.degree D₁ + -p' * Circle.degree D₂ := by
    rw [← Circle.degree_zpow_mul_zpow]
    congr 1
    ext1 u
    have h1 := dir_eq_of_tubeProj_eq h.isTube.ne_zero (hTp u) (hf u).1
    rw [(hf u).2, Jordan.dir_ofReal_mul (norm_pos_iff.2 (hf u).1)] at h1
    exact h1
  rw [hD₂] at hfD
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p * Circle.degree f - p' * Circle.degree g₀ = q * k :=
    ⟨Circle.degree D₁ * p - p' * Circle.degree g₀ * y, by
      linear_combination p * hfD + p' * Circle.degree g₀ * hxy⟩
  simp only [Int.modEq_iff_dvd]
  rcases hfd with h1 | h1 <;> rcases hg₀ with h2 | h2 <;> rw [h1, h2] at hk
  · exact .inl ⟨-k, by linear_combination -hk⟩
  · exact .inr ⟨-k, by linear_combination -hk⟩
  · exact .inr ⟨k, by linear_combination hk⟩
  · exact .inl ⟨k, by linear_combination hk⟩

namespace SeifertFibration.FibredTube

/-- The open part of a fibred solid torus is an open tube that lies over a chart centred at the
core, also when the manifold has boundary. -/
theorem exists_isTubeChart_openTube (V : S.FibredTube) :
    ∃ j, S.IsTubeChart V.p V.α V.openTube j ∧ j 0 = S.fibreMk V.centre := by
  obtain ⟨h₁, h₂, h₃, -⟩ := S.isOrientableManifold
  have hchart : ∀ a : ℂ × Circle,
      ∃ φ : OpenPartialHomeomorph (ℂ × Circle) (EuclideanSpace ℝ (Fin 3)), a ∈ φ.source :=
    fun a => TopManifold.exists_chart_prod (k := 2) (m := 1)
      ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
      (TopManifold.exists_chart_circle a.2)
  have hd := isOpenEmbedding_discMap (0 : ℂ) one_pos
  have hc : Continuous (discCoord : ℂ × Circle → _) :=
    ((hd.continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have ho : IsOpenEmbedding V.openTube := by
    refine FurtherTheory.isOpenEmbedding_of_mapsTo_boundary
      (TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart hchart)
      (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨h₂, h₁, ⟨h₃⟩⟩)
      (V.isClosedEmbedding.continuous.comp hc) (fun a b h => ?_) ?_
    · have h' := V.isClosedEmbedding.injective h
      exact Prod.ext (hd.injective (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => (b.1 : ℂ))
        h')) (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => b.2) h')
    · rw [TopManifold.boundary_eq_empty_of_forall_exists_chart hchart]
      exact fun x hx => hx.elim
  have ht : S.IsTube V.p V.α V.openTube := by
    refine ⟨ho, V.isCoprime, V.α_pos.ne', fun a x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨y, rfl⟩ := V.mem_range_of_rel _ x hx (mem_range_self _)
      obtain ⟨θ, rfl⟩ := (V.rel_toFun_iff _ y).1 hx
      exact ⟨θ, congrArg V.toFun (solidTorusAct_discCoord V.p V.α θ a)⟩
    · rintro ⟨θ, rfl⟩
      exact (V.rel_toFun_iff _ _).2 ⟨θ, (solidTorusAct_discCoord V.p V.α θ a).symm⟩
  obtain ⟨j, hj, hjφ, -⟩ := ht.exists_chart
  refine ⟨j, ⟨ht, hj, hjφ⟩, ?_⟩
  rw [← V.openTube_zero_one, ← hjφ]
  simp [tubeProj, V.α_pos.ne']

/-- **The type of a fibre.** Two fibred solid tori around one fibre have one multiplicity, and
modulo the multiplicity their twists agree up to the sign. -/
theorem α_eq_and_modEq (V W : S.FibredTube) (h : V.core = W.core) :
    V.α = W.α ∧ (V.p ≡ W.p [ZMOD V.α] ∨ V.p ≡ -W.p [ZMOD V.α]) := by
  obtain ⟨j, hj, hj0⟩ := V.exists_isTubeChart_openTube
  obtain ⟨k, hk, hk0⟩ := W.exists_isTubeChart_openTube
  have h0 : j 0 = k 0 := by
    rw [hj0, hk0, S.fibreMk_eq_iff]
    have : W.centre ∈ V.core := h ▸ ⟨_, rfl, rfl⟩
    rwa [V.core_eq_fibre_centre] at this
  exact ⟨hj.multiplicity_eq hk h0, hj.modEq_or_modEq_neg hk h0⟩

end SeifertFibration.FibredTube

end Manifold3
