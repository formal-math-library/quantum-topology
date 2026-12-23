/-
Charts about the vertices in flat position.
-/
import Canon.NormalSurfaces.Crushing.Proofs.FlatSpheres
import Canon.Lemmas.TopManifold.Closed
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Charts about the vertices

In a closed manifold each vertex has a coordinate space in which the rays from the vertex are
straight, the part at level at most `c` being the unit ball, for `c` below a bound `C < 3 / 2`.

## Main results

* `NormalSurfaces.IsFlatCoordinates.exists_vertexChart`.
-/

open Set Metric Topology NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {v : g.space}

/-- The level of a point of a vertex sphere. -/
theorem IsFlatCoordinates.vertexLevel_eq (hx : IsFlatCoordinates g x) {d : ℝ}
    (hd : d ∈ Ico (0 : ℝ) (3 / 2)) {z : g.space} (hz : z ∈ levelSphere g x v d) :
    vertexLevel g x z = d := by
  obtain ⟨t, a, y, hv, hy, rfl⟩ := mem_levelSphere_iff.1 hz
  rcases hd.1.eq_or_lt with rfl | h0
  · have hp : ¬IsOnRay x ⟨t, y⟩ := fun ⟨b, hb0, hb⟩ => by
      obtain rfl := hx.eq_of_cornerLevel_lt (hy ▸ hd.2) hb
      exact hb0.ne' hy
    exact (hx.vertexRay_mk (c := 0) (by norm_num) _).2.trans (if_neg hp)
  · exact ((hx.vertexRay_spec hv (hy.symm ▸ h0) (hy.symm ▸ hd.2)).1).trans hy

/-- The only point at level zero from the corners at a vertex is the vertex. -/
theorem IsFlatCoordinates.eq_of_mem_levelSphere_zero (hx : IsFlatCoordinates g x) {z : g.space}
    (hz : z ∈ levelSphere g x v 0) : z = v := by
  obtain ⟨t, a, y, hv, hy, rfl⟩ := mem_levelSphere_iff.1 hz
  exact (hx.toSpace_eq_vertex hy).trans hv

/-- A vertex ball consists of spheres. -/
theorem mem_levelBall_iff {c : ℝ} {z : g.space} :
    z ∈ levelBall g x v c ↔ ∃ d, 0 ≤ d ∧ d ≤ c ∧ z ∈ levelSphere g x v d := by
  simp only [levelBall, levelSphere, mem_iUnion, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨t, y, ⟨a, ha, hle⟩, e⟩ => ⟨_, Finset.sum_nonneg fun b _ =>
      mul_nonneg (coord_nonneg y b) (Nat.cast_nonneg _), hle, t, y, ⟨a, ha, rfl⟩, e⟩,
    fun ⟨d, _, hd, t, y, ⟨a, ha, he⟩, e⟩ => ⟨t, y, ⟨a, ha, he.le.trans hd⟩, e⟩⟩

/-- The cone on the vertex sphere at level `C` in polar form, read by `e` from the unit sphere. -/
private def polarCone (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (v : g.space) (C : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → g.space)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : g.space :=
  if h : (y : EuclideanSpace ℝ (Fin 3)) = 0 then v
  else vertexRay g x (C * ‖(y : EuclideanSpace ℝ (Fin 3))‖)
    (e (Homeomorph.unitDir (y : EuclideanSpace ℝ (Fin 3)) h))

variable [Fintype τ] {C : ℝ}

omit [Fintype τ] in
/-- A point of the cone has the level of its radius. -/
private theorem polarCone_mem (hx : IsFlatCoordinates g x) (hC : C ∈ Ioo (0 : ℝ) (3 / 2))
    (h0 : v ∈ levelSphere g x v 0)
    (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → levelSphere g x v C)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    polarCone g x v C (fun u => e u) y ∈
      levelSphere g x v (C * ‖(y : EuclideanSpace ℝ (Fin 3))‖) := by
  by_cases h : (y : EuclideanSpace ℝ (Fin 3)) = 0
  · simp only [polarCone, h, norm_zero, mul_zero]
    exact h0
  · simp only [polarCone, dif_neg h]
    exact ((hx.levelSphere_spec hC (e _).2).2.2 _ ⟨mul_nonneg hC.1.le (norm_nonneg _),
      (mul_le_of_le_one_right hC.1.le (mem_closedBall_zero_iff.1 y.2)).trans
        (by linarith [hC.2])⟩).1

/-- The cone is continuous. -/
private theorem continuous_polarCone (hx : IsFlatCoordinates g x) (hC : C ∈ Ioo (0 : ℝ) (3 / 2))
    (e : levelSphere g x v C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Continuous (polarCone g x v C fun u => e.symm u) := by
  have := g.t2Space_space
  let P : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval →
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p =>
    ⟨(1 - (p.2 : ℝ)) • (p.1 : EuclideanSpace ℝ (Fin 3)), by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 p.2.2.2)]
      linarith [p.2.2.1]⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hPs : Function.Surjective P := fun y => by
    have hy := mem_closedBall_zero_iff.1 y.2
    by_cases h : (y : EuclideanSpace ℝ (Fin 3)) = 0
    · exact ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 1), Subtype.ext (by simp [P, h])⟩
    · exact ⟨(Homeomorph.unitDir (y : EuclideanSpace ℝ (Fin 3)) h,
          ⟨1 - ‖(y : EuclideanSpace ℝ (Fin 3))‖, sub_nonneg.2 hy,
            sub_le_self 1 (norm_nonneg _)⟩),
        Subtype.ext (by simp [P, Homeomorph.unitDir, smul_smul, h])⟩
  refine ((show Continuous P by fun_prop).isClosedMap.isQuotientMap (by fun_prop) hPs
    ).continuous_iff.2 ?_
  refine Continuous.congr ((hx.continuousOn_vertexRay (v := v) hC).comp_continuous
    (f := fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × unitInterval =>
      (C * (1 - (p.2 : ℝ)), (e.symm p.1 : g.space)))
    (by fun_prop) fun p => ⟨⟨mul_nonneg hC.1.le (sub_nonneg.2 p.2.2.2), by
      nlinarith [p.2.2.1, p.2.2.2, hC.1, hC.2]⟩, (e.symm p.1).2⟩) fun p => ?_
  have hn : ‖(P p : EuclideanSpace ℝ (Fin 3))‖ = 1 - (p.2 : ℝ) := by
    simp only [P, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one]
    exact Real.norm_of_nonneg (sub_nonneg.2 p.2.2.2)
  show vertexRay g x (C * (1 - (p.2 : ℝ))) (e.symm p.1) = polarCone g x v C _ (P p)
  by_cases h : (P p : EuclideanSpace ℝ (Fin 3)) = 0
  · rw [h, norm_zero] at hn
    simp only [polarCone, dif_pos h, ← hn, mul_zero]
    exact (hx.levelSphere_spec hC (e.symm p.1).2).2.1
  · simp only [polarCone, dif_neg h, hn]
    congr
    refine Subtype.ext ?_
    show (p.1 : EuclideanSpace ℝ (Fin 3)) =
      ‖(P p : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (P p : EuclideanSpace ℝ (Fin 3))
    have : 1 - (p.2 : ℝ) ≠ 0 := fun h0 => h (norm_eq_zero.1 (hn.trans h0))
    rw [hn]
    simp [P, smul_smul, this]

omit [Fintype τ] in
/-- The cone is injective. -/
private theorem injective_polarCone (hx : IsFlatCoordinates g x) (hC : C ∈ Ioo (0 : ℝ) (3 / 2))
    (h0 : v ∈ levelSphere g x v 0)
    (e : levelSphere g x v C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Injective (polarCone g x v C fun u => e.symm u) := fun y y' h => by
  have hlev : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      C * ‖(y : EuclideanSpace ℝ (Fin 3))‖ ∈ Icc 0 C := fun y =>
    ⟨mul_nonneg hC.1.le (norm_nonneg _),
      mul_le_of_le_one_right hC.1.le (mem_closedBall_zero_iff.1 y.2)⟩
  have hGlev := fun y => hx.vertexLevel_eq ⟨(hlev y).1, (hlev y).2.trans_lt hC.2⟩
    (polarCone_mem hx hC h0 e.symm y)
  have hn : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = ‖(y' : EuclideanSpace ℝ (Fin 3))‖ :=
    mul_left_cancel₀ hC.1.ne' ((hGlev y).symm.trans ((congrArg _ h).trans (hGlev y')))
  by_cases h0 : (y : EuclideanSpace ℝ (Fin 3)) = 0
  · exact Subtype.ext (h0.trans (norm_eq_zero.1 (by rw [← hn, h0, norm_zero])).symm)
  · have h0' : (y' : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h' =>
      h0 (norm_eq_zero.1 (by rw [hn, h', norm_zero]))
    simp only [polarCone, dif_neg h0, dif_neg h0', ← hn] at h
    have hd : 0 < C * ‖(y : EuclideanSpace ℝ (Fin 3))‖ := mul_pos hC.1 (norm_pos_iff.2 h0)
    have key : ∀ z ∈ levelSphere g x v C, vertexRay g x C
        (vertexRay g x (C * ‖(y : EuclideanSpace ℝ (Fin 3))‖) z) = z := fun z hz => by
      obtain ⟨h1, -, h3⟩ := hx.levelSphere_spec hC hz
      rw [((h3 _ ⟨hd.le, (hlev y).2.trans (by linarith [hC.2])⟩).2 hd
        ((hlev y).2.trans_lt hC.2)).2 C ⟨hC.1.le, by linarith [hC.2]⟩, h1]
    have h' := congrArg (vertexRay g x C) h
    rw [key _ (e.symm _).2, key _ (e.symm _).2] at h'
    have hu := congrArg Subtype.val (e.symm.injective (Subtype.ext h'))
    simp only [Homeomorph.unitDir, ← hn] at hu
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 h0)) hu)

omit [Fintype τ] in
/-- The cone takes every value of level at most `C`. -/
private theorem exists_polarCone_eq (hx : IsFlatCoordinates g x) (hC : C ∈ Ioo (0 : ℝ) (3 / 2))
    (e : levelSphere g x v C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {d : ℝ}
    (hd : d ∈ Icc 0 C) {z : g.space} (hz : z ∈ levelSphere g x v d) :
    ∃ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(y : EuclideanSpace ℝ (Fin 3))‖ = d / C ∧ polarCone g x v C (fun u => e.symm u) y = z := by
  rcases hd.1.eq_or_lt with rfl | h0
  · exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp,
      (dif_pos rfl).trans (hx.eq_of_mem_levelSphere_zero hz).symm⟩
  obtain ⟨u, b, y, hb, hy, rfl⟩ := mem_levelSphere_iff.1 hz
  obtain ⟨-, h2, -, h4⟩ := hx.vertexRay_spec hb (hy.symm ▸ h0) (hy.symm ▸ hd.2.trans_lt hC.2)
  obtain ⟨hm, -, h5⟩ := h4 C ⟨hC.1.le, by linarith [hC.2]⟩
  have hnorm : ‖(d / C) • (e ⟨_, hm⟩ : EuclideanSpace ℝ (Fin 3))‖ = d / C := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (e ⟨_, hm⟩).2, mul_one,
      Real.norm_of_nonneg (div_nonneg hd.1 hC.1.le)]
  refine ⟨⟨(d / C) • (e ⟨_, hm⟩ : EuclideanSpace ℝ (Fin 3)), mem_closedBall_zero_iff.2
    (hnorm.le.trans ((div_le_one hC.1).2 hd.2))⟩, hnorm, ?_⟩
  have hne : (d / C) • (e ⟨_, hm⟩ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact (div_pos h0 hC.1).ne'
  simp only [polarCone, dif_neg hne, hnorm, mul_div_cancel₀ _ hC.1.ne']
  have hu : Homeomorph.unitDir ((d / C) • (e ⟨_, hm⟩ : EuclideanSpace ℝ (Fin 3))) hne =
      e ⟨_, hm⟩ := Subtype.ext (by
    simp [Homeomorph.unitDir, hnorm, smul_smul, h0.ne', hC.1.ne'])
  rw [hu, e.symm_apply_apply, (h5 hC.1 hC.2).2 d ⟨hd.1, by linarith [hd.2, hC.2]⟩]
  rw [hy] at h2
  exact h2

/-- A cone on a level sphere, read on the whole space, takes the unit ball to the part at level at
most `c`. -/
private theorem exists_chart_of_cone {c : ℝ} (hc : 0 < c) (hcC : c < C)
    (hM : TopManifold.IsClosedManifold 3 g.space)
    {G : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → g.space} (hcont : Continuous G)
    (hinj : Function.Injective G)
    (hG : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, G y ∈
      levelSphere g x v (C * ‖(y : EuclideanSpace ℝ (Fin 3))‖))
    (hsurj : ∀ d ∈ Icc 0 C, ∀ z ∈ levelSphere g x v d,
      ∃ y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(y : EuclideanSpace ℝ (Fin 3))‖ = d / C ∧ G y = z) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → g.space, IsOpenEmbedding F ∧ range F ⊆ levelBall g x v C ∧
      F '' closedBall 0 1 = levelBall g x v c ∧ F '' sphere 0 1 = levelSphere g x v c := by
  have := g.t2Space_space
  let := hM.chartedSpace
  have hC0 : 0 < C := hc.trans hcC
  -- the whole space onto the open unit ball
  set α := C / c - 1
  have hα : 0 < α := sub_pos.2 ((one_lt_div hc).2 hcC)
  have hC' : C = c * (α + 1) := by simp only [α]; field_simp; ring
  have hρ : ∀ z : EuclideanSpace ℝ (Fin 3), ‖(α + ‖z‖)⁻¹ • z‖ = ‖z‖ / (α + ‖z‖) := fun z => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  let ρ : EuclideanSpace ℝ (Fin 3) → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    ⟨(α + ‖z‖)⁻¹ • z, by
      rw [mem_closedBall_zero_iff, hρ, div_le_one (by positivity)]
      linarith⟩
  let F : EuclideanSpace ℝ (Fin 3) → g.space := fun z => G (ρ z)
  have hFc : Continuous F := hcont.comp (Continuous.subtype_mk
    (((continuous_const.add continuous_norm).inv₀ fun z : EuclideanSpace ℝ (Fin 3) =>
      (add_pos_of_pos_of_nonneg hα (norm_nonneg z)).ne').smul continuous_id) _)
  have hFi : Function.Injective F := fun z z' h => by
    have h' : (α + ‖z‖)⁻¹ • z = (α + ‖z'‖)⁻¹ • z' := congrArg Subtype.val (hinj h)
    have hn := congrArg norm h'
    rw [hρ, hρ, div_eq_div_iff (by positivity) (by positivity)] at hn
    have hz : ‖z‖ = ‖z'‖ := mul_left_cancel₀ hα.ne' (by linarith)
    simp only [← hz] at h'
    exact smul_right_injective _ (inv_ne_zero (by positivity)) h'
  have hFs : ∀ z, F z ∈ levelSphere g x v (C * (‖z‖ / (α + ‖z‖))) := fun z => by
    rw [← hρ z]
    exact hG (ρ z)
  have hle : ∀ z : EuclideanSpace ℝ (Fin 3), C * (‖z‖ / (α + ‖z‖)) ≤ c ↔ ‖z‖ ≤ 1 := fun z => by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), hC']
    constructor <;> intro h <;> nlinarith [mul_pos hc hα]
  have heq : ∀ z : EuclideanSpace ℝ (Fin 3), C * (‖z‖ / (α + ‖z‖)) = c ↔ ‖z‖ = 1 := fun z => by
    rw [← mul_div_assoc, div_eq_iff (by positivity), hC']
    constructor <;> intro h
    · exact mul_left_cancel₀ (mul_pos hc hα).ne' (by linarith)
    · rw [h]; ring
  have hpre : ∀ d ∈ Icc 0 c, ∀ z ∈ levelSphere g x v d,
      ∃ w, C * (‖w‖ / (α + ‖w‖)) = d ∧ F w = z := by
    intro d hd z hz
    obtain ⟨⟨y, hy1⟩, hy, hyz⟩ := hsurj d ⟨hd.1, hd.2.trans hcC.le⟩ z hz
    have h1 : ‖y‖ < 1 := hy.trans_lt ((div_lt_one hC0).2 (hd.2.trans_lt hcC))
    have h1' : (1 : ℝ) - ‖y‖ ≠ 0 := by linarith
    have hw : ‖(α / (1 - ‖y‖)) • y‖ = α / (1 - ‖y‖) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα.le (by linarith))]
    have hinv : (α + ‖(α / (1 - ‖y‖)) • y‖)⁻¹ • (α / (1 - ‖y‖)) • y = y := by
      rw [hw, smul_smul]
      convert one_smul ℝ y using 2
      field_simp
      ring
    refine ⟨(α / (1 - ‖y‖)) • y, ?_, ?_⟩
    · rw [← hρ, hinv, show ‖y‖ = d / C from hy, mul_div_cancel₀ _ hC0.ne']
    · show G (ρ _) = z
      rw [show ρ ((α / (1 - ‖y‖)) • y) = ⟨y, hy1⟩ from Subtype.ext hinv]
      exact hyz
  refine ⟨F, .of_continuous_injective_isOpenMap hFc hFi fun U hU =>
    Canon.isOpen_image_of_injOn_of_chartedSpace finrank_euclideanSpace_fin hU hFc.continuousOn
      hFi.injOn, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact mem_levelBall_iff.2 ⟨_, by positivity, mul_le_of_le_one_right hC0.le
      ((div_le_one (by positivity)).2 (by linarith)), hFs z⟩
  · ext z
    rw [mem_levelBall_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, by positivity, (hle w).2 (mem_closedBall_zero_iff.1 hw), hFs w⟩
    · rintro ⟨d, h0, hd, hz⟩
      obtain ⟨w, hw, rfl⟩ := hpre d ⟨h0, hd⟩ z hz
      exact ⟨w, mem_closedBall_zero_iff.2 ((hle w).1 (hw ▸ hd)), rfl⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have := hFs w
      rwa [(heq w).2 (mem_sphere_zero_iff_norm.1 hw)] at this
    · intro hz
      obtain ⟨w, hw, rfl⟩ := hpre c ⟨hc.le, le_rfl⟩ z hz
      exact ⟨w, mem_sphere_zero_iff_norm.2 ((heq w).1 hw), rfl⟩

/-- **The chart about a vertex.**  It takes the unit ball to the part at level at most `c` and stays
within level `C`. -/
theorem IsFlatCoordinates.exists_vertexChart (hx : IsFlatCoordinates g x)
    (hM : TopManifold.IsClosedManifold 3 g.space) {c C : ℝ} (hc : 0 < c) (hcC : c < C)
    (hC : C < 3 / 2) (t : τ) (a : Fin 4) :
    ∃ F : (EuclideanSpace ℝ (Fin 3)) → g.space, IsOpenEmbedding F ∧ range F ⊆ levelBall g x
        (g.vertex t a) C ∧
      F '' closedBall 0 1 = levelBall g x (g.vertex t a) c ∧
      F '' sphere 0 1 = levelSphere g x (g.vertex t a) c := by
  classical
  have hC' : C ∈ Ioo (0 : ℝ) (3 / 2) := ⟨hc.trans hcC, hC⟩
  obtain ⟨e⟩ := (hx.isBallPair_levelBall hM hC' t a).1
  have h0 : g.vertex t a ∈ levelSphere g x (g.vertex t a) 0 :=
    mem_levelSphere_iff.2 ⟨t, a, stdSimplex.vertex a, rfl,
      by simp [cornerLevel, Pi.single_apply, edgeGaps_self], rfl⟩
  exact exists_chart_of_cone hc hcC hM (continuous_polarCone hx hC' e)
    (injective_polarCone hx hC' h0 e) (polarCone_mem hx hC' h0 e.symm)
    fun d hd z hz => exists_polarCone_eq hx hC' e hd hz

end NormalSurfaces
