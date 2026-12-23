import Canon.Other.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Integral surgery by open gluing is a Dehn filling

A surgery gluing along open tubes cuts, along the tori of radius one, into the exterior of the
closed unit tubes and closed solid tori whose meridians run along the longitudes of the tubes.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric

namespace Canon

namespace Link

/-- The covering map of the open solid torus, `(t, z) ↦ (exp (2πit), z)`. -/
def tubeCover (p : ℝ × ℂ) : Circle × ℂ := (Circle.exp (2 * Real.pi * p.1), p.2)

lemma isOpenMap_tubeCover : IsOpenMap tubeCover :=
  (Circle.isCoveringMap_exp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap).prodMap IsOpenMap.id

lemma tubeCover_arg (a : Circle) (z : ℂ) :
    tubeCover (Complex.arg a / (2 * Real.pi), z) = (a, z) := by
  simp [tubeCover, mul_div_cancel₀ _ (two_mul Real.pi ▸ ne_of_gt (by positivity) :
    2 * Real.pi ≠ 0), Circle.exp_arg]

lemma surjective_tubeCover : Function.Surjective tubeCover :=
  fun p => ⟨_, tubeCover_arg p.1 p.2⟩

lemma isQuotientMap_tubeCover : Topology.IsQuotientMap tubeCover :=
  isOpenMap_tubeCover.isQuotientMap (by unfold tubeCover; fun_prop) surjective_tubeCover

lemma exists_int_of_tubeCover_eq {s t : ℝ} {z w : ℂ} (h : tubeCover (s, z) = tubeCover (t, w)) :
    z = w ∧ ∃ k : ℤ, t = s + k := by
  simp only [tubeCover, Prod.mk.injEq] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.1
  refine ⟨h.2, -m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) ?_⟩
  push_cast
  linarith

lemma unitPoint_arg (a : Circle) : unitPoint (Complex.arg a / (2 * Real.pi)) = a :=
  congrArg (fun p : Circle × ℂ => (p.1 : ℂ)) (tubeCover_arg a 0)

/-- A periodic map of `ℝ × ℂ` read on the solid torus. -/
def onSolidTorus {X : Type*} (f : ℝ × ℂ → X) (p : Circle × ℂ) : X :=
  f (Complex.arg p.1 / (2 * Real.pi), p.2)

lemma onSolidTorus_tubeCover {X : Type*} {f : ℝ × ℂ → X}
    (hf : ∀ t z, f (t + 1, z) = f (t, z)) (p : ℝ × ℂ) : onSolidTorus f (tubeCover p) = f p := by
  obtain ⟨-, k, hk⟩ := exists_int_of_tubeCover_eq (tubeCover_arg (tubeCover p).1 p.2).symm
  have hper : Function.Periodic (fun t => f (t, p.2)) 1 := fun t => hf t p.2
  have h : f (p.1 + k * 1, p.2) = f (p.1, p.2) := hper.int_mul k p.1
  rw [mul_one, ← hk] at h
  exact h

/-- Two points of the circle whose arguments differ by a multiple of `2π` are equal. -/
lemma circle_eq_of_arg {a b : Circle} {k : ℤ}
    (h : Complex.arg b / (2 * Real.pi) = Complex.arg a / (2 * Real.pi) + k) : a = b := by
  rw [← Circle.exp_arg a, ← Circle.exp_arg b]
  refine Circle.exp_eq_exp.2 ⟨-k, ?_⟩
  field_simp at h
  push_cast
  linarith

lemma continuous_onSolidTorus {X : Type*} [TopologicalSpace X] {f : ℝ × ℂ → X}
    (hf : ∀ t z, f (t + 1, z) = f (t, z)) (hc : Continuous f) : Continuous (onSolidTorus f) :=
  isQuotientMap_tubeCover.continuous_iff.2 (by
    rwa [show onSolidTorus f ∘ tubeCover = f from funext (onSolidTorus_tubeCover hf)])

namespace IsOpenTubeFamily

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The `i`-th tube on the solid torus, in the three-sphere. -/
def sphereTube (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (i : Fin L.numComponents) : Circle × ℂ → SphereThree :=
  toSphereThree ∘ onSolidTorus (τ i)

/-- The closed unit tube. -/
def closedTube (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (i : Fin L.numComponents) (p : SolidTorus) : SphereThree :=
  sphereTube τ i (p.1, p.2)

lemma sphereTube_eq (h : L.IsOpenTubeFamily τ) {i j : Fin L.numComponents} {p q : Circle × ℂ}
    (e : sphereTube τ i p = sphereTube τ j q) : i = j ∧ p = q := by
  obtain ⟨rfl, hw, k, hk⟩ := h.eq_imp i j _ _ (toSphereThree_injective e)
  exact ⟨rfl, Prod.ext (circle_eq_of_arg hk) hw⟩

lemma isOpenEmbedding_sphereTube (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) :
    Topology.IsOpenEmbedding (sphereTube τ i) := by
  refine .of_continuous_injective_isOpenMap (continuous_toSphereThree.comp
      (continuous_onSolidTorus (h.periodic i) (h.smooth i).continuous))
    (fun p q e => (sphereTube_eq h e).2) (isOpenEmbedding_toSphereThree.isOpenMap.comp ?_)
  intro U hU
  have hτ : IsOpenMap (τ i) := isOpenMap_iff_nhds_le.2 fun p => by
    set e := (LinearEquiv.ofBijective (fderiv ℝ (τ i) p).toLinearMap
      (h.deriv_bijective i p)).toContinuousLinearEquiv
    have hd : HasStrictFDerivAt (τ i) (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) p :=
      ((h.smooth i).contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    exact hd.map_nhds_eq_of_equiv.ge
  have : onSolidTorus (τ i) '' U = τ i '' (tubeCover ⁻¹' U) := by
    rw [← surjective_tubeCover.image_preimage U, image_image, surjective_tubeCover.image_preimage]
    exact image_congr fun p _ => onSolidTorus_tubeCover (h.periodic i) p
  rw [this]
  exact hτ _ (hU.preimage (by unfold tubeCover; fun_prop))

lemma isTubeFamily_closedTube (h : L.IsOpenTubeFamily τ) : IsTubeFamily (closedTube τ) where
  isTube i := ⟨sphereTube τ i, isOpenEmbedding_sphereTube h i, fun _ => rfl⟩
  disjoint _ _ hij := Set.disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
    hij (sphereTube_eq h (hp.trans hq.symm)).1

lemma mem_sphereImage_iff (h : L.IsOpenTubeFamily τ) {q : SphereThree} :
    q ∈ L.sphereImage ↔ ∃ i a, sphereTube τ i (a, 0) = q := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine ⟨i, (tubeCover (t, 0)).1, congrArg toSphereThree ?_⟩
    exact (onSolidTorus_tubeCover (h.periodic i) (t, 0)).trans (h.core i t)
  · rintro ⟨i, a, rfl⟩
    exact ⟨_, mem_iUnion.2 ⟨i, _, rfl⟩, congrArg toSphereThree (h.core i _).symm⟩

lemma sphereTube_notMem (h : L.IsOpenTubeFamily τ) {i : Fin L.numComponents} {a : Circle} {z : ℂ}
    (hz : z ≠ 0) : sphereTube τ i (a, z) ∉ L.sphereImage := fun hm => by
  obtain ⟨j, b, e⟩ := h.mem_sphereImage_iff.1 hm
  exact hz (congrArg Prod.snd (sphereTube_eq h e).2).symm

end IsOpenTubeFamily

namespace IsSurgeryGluing

open IsOpenTubeFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

lemma onSolidTorus_eq (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents) (a b : Circle)
    {r : ℝ} (hr : 0 < r) :
    onSolidTorus (σ i) (a, r * b) = ψ (sphereTube τ i (b, r * a)) := by
  have := g.gluing i (Complex.arg a / (2 * Real.pi)) (Complex.arg b / (2 * Real.pi)) r hr
  rwa [unitPoint_arg, unitPoint_arg] at this

lemma exists_polar {z : ℂ} (hz : z ≠ 0) : ∃ (r : ℝ) (b : Circle), 0 < r ∧ z = r * b :=
  ⟨‖z‖, Circle.exp z.arg, norm_pos_iff.2 hz, by simp⟩

lemma onSolidTorus_injective (g : L.IsSurgeryGluing o τ ψ σ)
    {i j : Fin L.numComponents} {a a' : Circle} {z z' : ℂ}
    (e : onSolidTorus (σ i) (a, z) = onSolidTorus (σ j) (a', z')) :
    i = j ∧ a = a' ∧ z = z' := by
  by_cases hz : z = 0 <;> by_cases hz' : z' = 0
  · subst hz hz'
    obtain ⟨rfl, k, hk⟩ := g.core_eq_imp _ _ _ _ e
    exact ⟨rfl, circle_eq_of_arg hk, rfl⟩
  · obtain ⟨r, b, hr, rfl⟩ := exists_polar hz'
    subst hz
    rw [g.onSolidTorus_eq j a' b hr] at e
    exact (g.core_notMem i _ ⟨_, g.tubes.sphereTube_notMem (by simp [hr.ne', Circle.coe_ne_zero]),
      e.symm⟩).elim
  · obtain ⟨r, b, hr, rfl⟩ := exists_polar hz
    subst hz'
    rw [g.onSolidTorus_eq i a b hr] at e
    exact (g.core_notMem j _ ⟨_, g.tubes.sphereTube_notMem (by simp [hr.ne', Circle.coe_ne_zero]),
      e⟩).elim
  · obtain ⟨r, b, hr, rfl⟩ := exists_polar hz
    obtain ⟨r', b', hr', rfl⟩ := exists_polar hz'
    rw [g.onSolidTorus_eq i a b hr, g.onSolidTorus_eq j a' b' hr'] at e
    obtain ⟨rfl, hp⟩ := g.tubes.sphereTube_eq (g.exterior_injective
      (g.tubes.sphereTube_notMem (by simp [hr.ne', Circle.coe_ne_zero]))
      (g.tubes.sphereTube_notMem (by simp [hr'.ne', Circle.coe_ne_zero])) e)
    obtain ⟨rfl, hw⟩ := Prod.mk.inj hp
    have hn := congrArg norm hw
    simp [abs_of_pos hr, abs_of_pos hr', Circle.norm_coe] at hn
    subst hn
    exact ⟨rfl, Circle.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne') hw), rfl⟩

/-- Points of the new solid tori agree only if their parameters differ by periods. -/
lemma solid_eq_imp (g : L.IsSurgeryGluing o τ ψ σ) {i j : Fin L.numComponents} {p q : ℝ × ℂ}
    (e : σ i p = σ j q) : i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  rw [← onSolidTorus_tubeCover (g.solid_periodic i) p,
    ← onSolidTorus_tubeCover (g.solid_periodic j) q] at e
  obtain ⟨hij, ha, hz⟩ := g.onSolidTorus_injective e
  exact ⟨hij, hz.symm, (exists_int_of_tubeCover_eq (Prod.ext ha hz)).2⟩

/-- The maps of a surgery gluing, cut along the unit tori, exhibit the manifold as a Dehn filling
of the exterior of the closed unit tubes along their longitudes. -/
theorem isDehnFillingBy [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ) :
    IsDehnFillingBy g.tubes.isTubeFamily_closedTube.boundaryTorus
      (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) (fun q => ψ q)
      fun i p => onSolidTorus (σ i) (p.1, p.2) := by
  have hT := g.tubes.isTubeFamily_closedTube
  have hout : tubeExterior (closedTube τ) ⊆ L.sphereImageᶜ := fun q hq hm => by
    obtain ⟨i, a, rfl⟩ := g.tubes.mem_sphereImage_iff.1 hm
    exact hq (mem_iUnion.2 ⟨i, SolidTorus.core a, by simp [SolidTorus.openPart, SolidTorus.core],
      rfl⟩)
  have hclosed : IsClosed (tubeExterior (closedTube τ)) := by
    refine (isOpen_iUnion fun i => ?_).isClosed_compl
    have : closedTube τ i '' SolidTorus.openPart = sphereTube τ i '' (univ ×ˢ ball 0 1) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 (show ‖(p.2 : ℂ)‖ < 1 from hp)⟩, rfl⟩
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨(p.1, ⟨p.2, ball_subset_closedBall hp⟩), (mem_ball_zero_iff.1 hp : ‖p.2‖ < 1), rfl⟩
    rw [this]
    exact (isOpenEmbedding_sphereTube g.tubes i).isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hσ : ∀ i, Continuous (σ i) := fun i => continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt
  let j : tubeExterior (closedTube τ) → M := fun q => ψ q
  let f : Fin L.numComponents → SolidTorus → M := fun i p => onSolidTorus (σ i) (p.1, p.2)
  have hf : ∀ i (a b : Circle), f i (SolidTorus.boundaryMap (a, b)) = ψ (sphereTube τ i (b, a)) :=
    fun i a b => by simpa [f, SolidTorus.boundaryMap] using g.onSolidTorus_eq i a b one_pos
  have : CompactSpace (tubeExterior (closedTube τ)) :=
    isCompact_iff_compactSpace.1 hclosed.isCompact
  refine
    { isEmbedding := fun i => ?_
      isClosedEmbedding := ?_
      isClosedEmbedding_solidTorus := fun i => ?_
      disjoint := fun i k hik => Set.disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
        hik (g.onSolidTorus_injective (hp.trans hq.symm)).1
      union_eq_univ := ?_
      inter_eq := fun i => ?_
      image_torus := fun i => ?_
      meridian_slope := fun i => ?_ }
  · refine (Continuous.isClosedEmbedding ?_ fun p q e => ?_).isEmbedding
    · exact ((hT.isTube i).isEmbedding.continuous.comp
        SolidTorus.continuous_boundaryMap).subtype_mk _
    · exact SolidTorus.boundaryMap_injective
        ((hT.isTube i).isEmbedding.injective (congrArg Subtype.val e))
  · refine Continuous.isClosedEmbedding ?_ fun p q e =>
      Subtype.ext (g.exterior_injective (hout p.2) (hout q.2) e)
    exact continuous_iff_continuousAt.2 fun q =>
      (g.exterior_localDiffeomorph q
        (hout q.2)).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt
  · refine Continuous.isClosedEmbedding
      ((continuous_onSolidTorus (g.solid_periodic i) (hσ i)).comp (by fun_prop)) fun p q e => ?_
    obtain ⟨-, ha, hz⟩ := g.onSolidTorus_injective e
    exact Prod.ext ha (Subtype.ext hz)
  · refine Set.eq_univ_of_forall fun x => ?_
    rcases g.cover x with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · by_cases hx : q ∈ tubeExterior (closedTube τ)
      · exact .inl ⟨⟨q, hx⟩, rfl⟩
      · simp only [tubeExterior, mem_compl_iff, not_not, mem_iUnion] at hx
        obtain ⟨i, ⟨b, z⟩, hz, rfl⟩ := hx
        have hz0 : (z : ℂ) ≠ 0 := fun h0 => hq (g.tubes.mem_sphereImage_iff.2 ⟨i, b, by
          simp [closedTube, h0]⟩)
        obtain ⟨r, a, hr, hza⟩ := exists_polar hz0
        have hr1 : ‖(r : ℂ) * b‖ ≤ 1 := by
          have : r < 1 := by simpa [SolidTorus.openPart, hza, abs_of_pos hr,
            Circle.norm_coe] using hz
          simpa [abs_of_pos hr, Circle.norm_coe] using this.le
        refine .inr (mem_iUnion.2 ⟨i, (a, ⟨_, mem_closedBall_zero_iff.2 hr1⟩), ?_⟩)
        simp [closedTube, hza, g.onSolidTorus_eq i a b hr]
    · exact .inr (mem_iUnion.2 ⟨i, ((tubeCover (t, 0)).1, ⟨0, by simp⟩),
        onSolidTorus_tubeCover (g.solid_periodic i) (t, 0)⟩)
  · ext x
    constructor
    · rintro ⟨⟨q, rfl⟩, ⟨a, z⟩, e⟩
      have hz0 : (z : ℂ) ≠ 0 := fun h0 => g.core_notMem i _ ⟨q, hout q.2, by
        simpa [f, j, h0, onSolidTorus] using e.symm⟩
      obtain ⟨r, b, hr, hzb⟩ := exists_polar hz0
      have hr1 : r ≤ 1 := by
        simpa [hzb, abs_of_pos hr, Circle.norm_coe] using mem_closedBall_zero_iff.1 z.2
      rcases hr1.lt_or_eq with hlt | rfl
      · refine absurd ?_ q.2
        simp only [tubeExterior, mem_iUnion]
        refine ⟨i, (b, ⟨r * a, by simpa [abs_of_pos hr, Circle.norm_coe] using hr1⟩),
          by simpa [SolidTorus.openPart, abs_of_pos hr, Circle.norm_coe] using hlt, ?_⟩
        refine g.exterior_injective (g.tubes.sphereTube_notMem (by simp [hr.ne'])) (hout q.2) ?_
        rw [← g.onSolidTorus_eq i a b hr]
        simpa [f, j, hzb] using e
      · exact ⟨_, ⟨(a, b), rfl⟩, by simpa [f, hzb, SolidTorus.boundaryMap] using e⟩
    · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      exact ⟨⟨hT.boundaryTorus i (b, a), (hf i a b).symm⟩, _, rfl⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨⟨b, a⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨(a, b), rfl⟩, hf i a b⟩
    · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨(b, a), rfl⟩, (hf i a b).symm⟩
  · refine Slope.ofCoprime_isRepresentedBy _ ?_
    ext ⟨a, b⟩
    simp only [mem_preimage, mem_image, mem_range, Function.comp_apply]
    constructor
    · rintro ⟨⟨c, d⟩, hc, e⟩
      replace e := (hf i c d).symm.trans e
      have := (g.tubes.sphereTube_eq (g.exterior_injective
        (g.tubes.sphereTube_notMem (Circle.coe_ne_zero c))
        (g.tubes.sphereTube_notMem (Circle.coe_ne_zero b)) e)).2
      simp only [SolidTorus.meridian, mem_ofPred_eq] at hc
      subst hc
      simp only [Prod.mk.injEq] at this
      refine ⟨a, Prod.ext (by simp [torusCurve]) ?_⟩
      simpa [torusCurve] using Circle.ext this.2
    · rintro ⟨u, hu⟩
      simp [torusCurve] at hu
      exact ⟨(1, a), rfl, (hf i 1 a).trans (by rw [← hu.2]; rfl)⟩

/-- A surgery gluing exhibits the manifold as a Dehn surgery on the closed unit tubes along their
longitudes. -/
theorem isLinkSurgery [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ) :
    IsLinkSurgery (closedTube τ) (fun _ => Slope.ofCoprime 0 1 isCoprime_one_right) M :=
  ⟨_, _, _, g.isDehnFillingBy⟩

end IsSurgeryGluing

end Link

end Canon
