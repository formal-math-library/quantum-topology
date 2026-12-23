/-
Fibred solid tori and open tubes of a Seifert fibration.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveAt
import Canon.Lemmas.Manifold3.SeifertFibred.Tubes

/-!
# Fibred solid tori and open tubes

In a 3-manifold without boundary the open part of a fibred solid torus is an open tube, by
invariance of domain, and a round closed part of an open tube is a fibred solid torus.  Positivity
at the centre of the core is kept in both directions, as the coordinates only change by a positive
radial factor.

## Main results

* `Manifold3.IsPositiveAt.comp_radial`: a positive radial change of the disc keeps positivity.
* `Manifold3.SeifertFibration.FibredTube.isTube_openTube`,
  `Manifold3.SeifertFibration.FibredTube.range_openTube`,
  `Manifold3.SeifertFibration.FibredTube.isOpen_openPart`,
  `Manifold3.SeifertFibration.FibredTube.isPositiveAt_openTube_iff`: the open tube of a fibred
  solid torus.
* `Manifold3.SeifertFibration.FibredTube.core_eq`: the core is one fibre.
* `Manifold3.SeifertFibration.IsTube.toFibredTube`,
  `Manifold3.SeifertFibration.IsTube.isPositive_toFibredTube_iff`: the fibred solid torus of a
  tube and a radius.
-/

open Set Topology Metric Filter
open scoped Manifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

section Positive

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {ψ ψ' : ℂ × Circle → M}

/-- A map which near a point of the core is the composite of a positive map with a change of the
disc coordinate by a positive factor is positive there. -/
theorem IsPositiveAt.comp_radial {c : ℂ → ℝ}
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt c z ∧ 0 < c z) {w : Circle}
    (h : IsPositiveAt o ψ (0, w))
    (hψ' : ∀ᶠ a in 𝓝 ((0 : ℂ), w), ψ' a = ψ ((c a.1 : ℂ) * a.1, a.2)) :
    IsPositiveAt o ψ' (0, w) := by
  have h0 : ψ' (0, w) = ψ (0, w) := by rw [hψ'.self_of_nhds]; simp
  unfold IsPositiveAt at h ⊢
  rw [h0]
  obtain ⟨e, he, hG⟩ := h
  let z : (Fin 3 → ℝ) → ℂ := fun y => (y 0 : ℂ) + (y 1 : ℂ) * Complex.I
  have hz : Continuous z := by fun_prop
  have hz0 : z 0 = 0 := by simp [z]
  let D : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => ![c (z y) * y 0, c (z y) * y 1, y 2]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hz.tendsto' 0 0 hz0).eventually hc)
  have hD : IsOrientationPreservingAt D 0 := by
    refine isOrientationPreservingAt_of_segment hε (fun y hy => ?_) fun t ht y hy heq => ?_
    · have hcy : ContinuousAt (fun y => c (z y)) y :=
        (hball (mem_ball.1 hy)).1.comp hz.continuousAt
      refine (continuousAt_pi.2 fun i => ?_).continuousWithinAt
      fin_cases i
      · exact hcy.mul (continuous_apply 0).continuousAt
      · exact hcy.mul (continuous_apply 1).continuousAt
      · exact (continuous_apply 2).continuousAt
    · have hpos : 0 < (1 - t) * c (z y) + t := by
        rcases ht.1.eq_or_lt with h' | h'
        · rw [← h']
          simpa using (hball (mem_ball.1 hy.1)).2
        · nlinarith [(hball (mem_ball.1 hy.1)).2, ht.2]
      refine hy.2 (funext fun i => ?_)
      have hi := congrFun heq i
      fin_cases i <;> simp [D] at hi ⊢
      · nlinarith [mul_eq_zero.1 (show ((1 - t) * c (z y) + t) * y 0 = 0 by linarith)]
      · nlinarith [mul_eq_zero.1 (show ((1 - t) * c (z y) + t) * y 1 = 0 by linarith)]
      · linarith
  have hD0 : D 0 = 0 := by funext i; fin_cases i <;> simp [D]
  rw [← hD0] at hG
  refine ⟨e, he, (hG.comp hD).congr ?_⟩
  have ht : Tendsto (fun y => coverMap (0, w) (z y, y 2)) (𝓝 (0 : Fin 3 → ℝ))
      (𝓝 ((0 : ℂ), w)) :=
    ((continuous_coverMap _).comp (hz.prodMk (continuous_apply 2))).tendsto' _ _
      (by simp [coverMap, hz0])
  filter_upwards [ht.eventually hψ'] with y hy
  have e' : coverMap (0, w) ((D y 0 : ℂ) + (D y 1 : ℂ) * Complex.I, D y 2) =
      ((c (coverMap (0, w) (z y, y 2)).1 : ℂ) * (coverMap (0, w) (z y, y 2)).1,
        (coverMap (0, w) (z y, y 2)).2) := by
    simp [coverMap, D, z]
    ring
  simp only [Function.comp_apply]
  rw [e', hy]

end Positive

variable {S : SeifertFibration M}

/-- Continuous injective maps of the open solid torus into a 3-manifold without boundary are open
embeddings. -/
theorem isOpenEmbedding_of_injective [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {ψ : ℂ × Circle → M} (hc : Continuous ψ) (hi : Function.Injective ψ) :
    IsOpenEmbedding ψ :=
  .of_continuous_injective_isOpenMap hc hi <|
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin (2 + 1)))
      (F := EuclideanSpace ℝ (Fin 3)) rfl continuous_id Function.injective_id
      (fun a => TopManifold.exists_chart_prod
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
        (TopManifold.exists_chart_circle a.2))
      (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hc hi

namespace SeifertFibration

namespace FibredTube

variable (V : S.FibredTube)

/-- The coordinates of the open solid torus inside the closed one. -/
noncomputable def discCoord (a : ℂ × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨discMap 0 1 a.1, ball_subset_closedBall (discMap_mem_ball 0 one_pos a.1)⟩, a.2)

/-- The coordinates of the open solid torus commute with the actions. -/
theorem solidTorusAct_discCoord (p : ℤ) (q : ℕ) (θ : Circle) (a : ℂ × Circle) :
    solidTorusAct p q θ (discCoord a) = discCoord (tubeAct p q θ a) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact (discMap_mul (mul_zero ((θ ^ p : Circle) : ℂ)) a.1).symm
  · simp [solidTorusAct_snd, tubeAct, discCoord]

/-- The open part of a fibred solid torus, parametrised by the open solid torus. -/
noncomputable def openTube (a : ℂ × Circle) : M :=
  V.toFun (discCoord a)

/-- The open tube has the open part as its image. -/
theorem range_openTube : range V.openTube = V.openPart := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, mem_ball_zero_iff.1 (discMap_mem_ball 0 one_pos a.1), rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨z, -, hz⟩ : (b.1 : ℂ) ∈ discMap 0 1 '' univ := by
      rw [image_univ, discMap_eq_univBall 0 one_pos, ← image_univ,
        ← OpenPartialHomeomorph.univBall_source (0 : ℂ) 1,
        OpenPartialHomeomorph.image_source_eq_target,
        OpenPartialHomeomorph.univBall_target (0 : ℂ) one_pos]
      exact mem_ball_zero_iff.2 hb
    exact ⟨(z, b.2), congrArg V.toFun (Prod.ext (Subtype.ext hz) rfl)⟩

/-- The open tube starts at the centre of the core. -/
theorem openTube_zero_one : V.openTube (0, 1) = V.centre :=
  congrArg V.toFun (Prod.ext (Subtype.ext (discMap_zero 0 1)) rfl)

/-- Two points of a fibred solid torus lie on one fibre when they lie on one orbit. -/
theorem rel_toFun_iff (x y : closedBall (0 : ℂ) 1 × Circle) :
    S.fibres (V.toFun x) (V.toFun y) ↔ ∃ θ, y = solidTorusAct V.p V.α θ x := by
  rw [← fibredSolidTorus_rel_iff, ← V.comap_fibres]
  rfl

/-- The open part of a fibred solid torus is an open tube of the same type. -/
theorem isTube_openTube [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    S.IsTube V.p V.α V.openTube := by
  have hd := isOpenEmbedding_discMap (0 : ℂ) one_pos
  have hc : Continuous (discCoord : ℂ × Circle → _) :=
    ((hd.continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  refine ⟨isOpenEmbedding_of_injective (V.isClosedEmbedding.continuous.comp hc) fun a b h => ?_,
    V.isCoprime, V.α_pos.ne', fun a x => ⟨fun hx => ?_, ?_⟩⟩
  · have h' := V.isClosedEmbedding.injective h
    exact Prod.ext (hd.injective (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => (b.1 : ℂ)) h'))
      (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => b.2) h')
  · obtain ⟨y, rfl⟩ := V.mem_range_of_rel _ x hx (mem_range_self _)
    obtain ⟨θ, rfl⟩ := (V.rel_toFun_iff _ y).1 hx
    exact ⟨θ, congrArg V.toFun (solidTorusAct_discCoord V.p V.α θ a)⟩
  · rintro ⟨θ, rfl⟩
    exact (V.rel_toFun_iff _ _).2 ⟨θ, (solidTorusAct_discCoord V.p V.α θ a).symm⟩

/-- The open part of a fibred solid torus is open. -/
theorem isOpen_openPart [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : IsOpen V.openPart :=
  V.range_openTube ▸ V.isTube_openTube.isOpenEmbedding.isOpen_range

/-- The open tube is positive at the centre exactly when the fibred solid torus is positive. -/
theorem isPositiveAt_openTube_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} :
    IsPositiveAt o V.openTube (0, 1) ↔ V.IsPositive o := by
  classical
  let ψ : ℂ × Circle → M := fun a =>
    if h : a.1 ∈ closedBall (0 : ℂ) 1 then V.toFun (⟨a.1, h⟩, a.2) else V.centre
  rw [V.isPositive_iff_isPositiveAt (ψ := ψ) fun x _ => dif_pos x.1.2]
  have hopen : ∀ a, V.openTube a = ψ (((1 * (√(1 + ‖a.1‖ ^ 2))⁻¹ : ℝ) : ℂ) * a.1, a.2) :=
    fun a => by
    have e : ((1 * (√(1 + ‖a.1‖ ^ 2))⁻¹ : ℝ) : ℂ) * a.1 = discMap 0 1 a.1 := by simp [discMap]
    have hm := ball_subset_closedBall (discMap_mem_ball (0 : ℂ) one_pos a.1)
    simp only [ψ, e, dif_pos hm]
    rfl
  have key : ∀ᶠ a in 𝓝 ((0 : ℂ), (1 : Circle)),
      V.openTube a = ψ (((1 * (√(1 + ‖a.1‖ ^ 2))⁻¹ : ℝ) : ℂ) * a.1, a.2) :=
    Eventually.of_forall hopen
  refine ⟨fun h => ?_, fun h => IsPositiveAt.comp_radial (ψ := ψ) (ψ' := V.openTube)
    (c := fun z => 1 * (√(1 + ‖z‖ ^ 2))⁻¹) (Eventually.of_forall fun z => ⟨?_, ?_⟩) h key⟩
  · refine h.comp_radial (c := fun z => (√(1 - ‖z‖ ^ 2))⁻¹) ?_ ?_
    · filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      have h1 : 0 < 1 - ‖z‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.1 hz, norm_nonneg z]
      exact ⟨ContinuousAt.inv₀ (by fun_prop) (Real.sqrt_pos.2 h1).ne',
        inv_pos.2 (Real.sqrt_pos.2 h1)⟩
    · filter_upwards [(continuous_fst (X := ℂ) (Y := Circle)).continuousAt.preimage_mem_nhds
        (ball_mem_nhds (0 : ℂ) one_pos)] with a ha
      have h1 : 0 < 1 - ‖a.1‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.1 (show a.1 ∈ ball (0 : ℂ) 1 from ha), norm_nonneg a.1]
      rw [hopen]
      congr 1
      refine Prod.ext ?_ rfl
      set u := √(1 - ‖a.1‖ ^ 2) with hu
      have hu0 : 0 < u := Real.sqrt_pos.2 h1
      have hn : ‖((u⁻¹ : ℝ) : ℂ) * a.1‖ = u⁻¹ * ‖a.1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu0)]
      have hs : √(1 + (u⁻¹ * ‖a.1‖) ^ 2) = u⁻¹ := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.2 hu0)]
        have : u * u = 1 - ‖a.1‖ ^ 2 := Real.mul_self_sqrt h1.le
        field_simp
        nlinarith
      simp only [hn, hs, one_mul, inv_inv]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hu0.ne', Complex.ofReal_one, one_mul]
  · exact (continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by positivity)))
  · positivity

/-- The core is the fibre of each of its points. -/
theorem core_eq (w : Circle) :
    V.core = {x | S.fibres (V.toFun (⟨0, mem_closedBall_self zero_le_one⟩, w)) x} := by
  ext x
  constructor
  · rintro ⟨⟨z, u⟩, hz, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_zpow_eq (Int.natCast_ne_zero.mpr V.α_pos.ne') (u / w)
    refine (V.rel_toFun_iff _ _).2 ⟨θ, Prod.ext (Subtype.ext ?_) ?_⟩
    · simpa [solidTorusAct_fst] using hz
    · simp [solidTorusAct_snd, hθ]
  · intro hx
    obtain ⟨y, rfl⟩ := V.mem_range_of_rel _ x hx (mem_range_self _)
    obtain ⟨θ, rfl⟩ := (V.rel_toFun_iff _ y).1 hx
    exact ⟨_, mul_zero _, rfl⟩

/-- The core is the fibre of the centre. -/
theorem core_eq_fibre_centre : V.core = {x | S.fibres V.centre x} := V.core_eq 1

end FibredTube

variable {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}

/-- The closed part of radius `r` of an open tube is a fibred solid torus. -/
def IsTube.toFibredTube [T2Space M] (h : S.IsTube p q φ) {r : ℝ} (hr : 0 < r) :
    S.FibredTube where
  toFun x := φ ((r : ℂ) * x.1, x.2)
  p := p
  α := q
  isClosedEmbedding := by
    refine (h.isOpenEmbedding.continuous.comp (by fun_prop)).isClosedEmbedding fun x y hxy => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (h.isOpenEmbedding.injective hxy)
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h₁)) h₂
  isCoprime := h.isCoprime
  α_pos := Nat.pos_of_ne_zero h.ne_zero
  comap_fibres := by
    refine Setoid.ext fun x y => ?_
    rw [Setoid.comap_rel, fibredSolidTorus_rel_iff]
    refine (h.rel_iff _ _).trans (exists_congr fun θ => ?_)
    rw [h.isOpenEmbedding.injective.eq_iff, Prod.ext_iff, Prod.ext_iff]
    simp only [tubeAct, solidTorusAct_fst, solidTorusAct_snd, Subtype.ext_iff, zpow_natCast]
    rw [mul_left_comm, mul_right_inj' (Complex.ofReal_ne_zero.2 hr.ne')]
  mem_range_of_rel := by
    rintro _ y hy ⟨x, rfl⟩
    obtain ⟨θ, rfl⟩ := (h.rel_iff _ _).1 hy
    exact ⟨solidTorusAct p q θ x, congrArg φ (Prod.ext
      (by simp [tubeAct, solidTorusAct_fst, mul_left_comm]) (by simp [tubeAct, solidTorusAct_snd]))⟩
  range_mem_nhdsSet := by
    refine mem_nhdsSet_iff_exists.2 ⟨φ '' (ball 0 r ×ˢ univ),
      h.isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_univ), ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine mem_image_of_mem φ ⟨?_, trivial⟩
      simp [show (x.1 : ℂ) = 0 from hx, hr]
    · rintro _ ⟨a, ⟨ha, -⟩, rfl⟩
      have hn : ‖(r : ℂ)⁻¹ * a.1‖ ≤ 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          inv_mul_le_iff₀ hr, mul_one]
        exact (mem_ball_zero_iff.1 ha).le
      exact ⟨(⟨_, mem_closedBall_zero_iff.2 hn⟩, a.2), congrArg φ (Prod.ext
        (mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne') a.1) rfl)⟩

/-- The fibred solid torus of an open tube is positive exactly when the tube is positive at the
centre. -/
theorem IsTube.isPositive_toFibredTube_iff [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} (h : S.IsTube p q φ) {r : ℝ} (hr : 0 < r) :
    (h.toFibredTube hr).IsPositive o ↔ IsPositiveAt o φ (0, 1) := by
  rw [FibredTube.isPositive_iff_isPositiveAt _ (ψ := fun a => φ ((r : ℂ) * a.1, a.2))
    fun x _ => rfl]
  refine ⟨fun h' => h'.comp_radial (c := fun _ => r⁻¹)
      (Eventually.of_forall fun _ => ⟨continuousAt_const, inv_pos.2 hr⟩)
      (Eventually.of_forall fun a => ?_),
    fun h' => h'.comp_radial (Eventually.of_forall fun _ => ⟨continuousAt_const, hr⟩)
      (Eventually.of_forall fun a => rfl)⟩
  rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]

end SeifertFibration

end Manifold3
