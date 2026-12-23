import Canon.Other.Proofs.Knot.Sphere.Satellite
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Taming
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedKernel
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.LoopDisc

/-!
# The torus of a companion is incompressible off the satellite

A pattern that lies in no ball and a knotted companion make the boundary torus of the companion's
tube inject, on fundamental groups, into the complement of the satellite.

## Main results

* `Canon.IsTube.isUnknotInSphere_of_nullhomotopic`
* `Canon.injective_map_companionTorus`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

open SolidTorus Smoothing

/-- Open subsets of the three-sphere have small simply connected neighbourhoods. -/
theorem exists_simplyConnected_nhds_sphereThree {V : Set SphereThree} (hV : IsOpen V) :
    ∀ x : V, ∀ O ∈ 𝓝 x, ∃ N : Set V, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N :=
  exists_simplyConnected_subtype hV fun x _ O hO => by
    obtain ⟨N, hNO, hN, hxN, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) x O hO
    exact ⟨N, hN, hxN, hNO, hs.simplyConnectedSpace⟩

/-- The squeezed plane, as a formula. -/
theorem squeezeTube_eq {r : ℝ} (hr : 0 < r) (p : Circle × ℂ) :
    squeezeTube r p = (p.1, (r * (√(1 + ‖p.2‖ ^ 2))⁻¹) • p.2) := by
  refine Prod.ext rfl ?_
  show OpenPartialHomeomorph.univBall (0 : ℂ) r p.2 = _
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  show r • ((√(1 + ‖p.2‖ ^ 2))⁻¹ • p.2) +ᵥ (0 : ℂ) = _
  simp [Complex.real_smul, mul_assoc]

/-- Squeezing twice multiplies the disc coordinate by a positive number. -/
theorem squeezeTube_squeezeTube {r : ℝ} (hr : 0 < r) (p : Circle × ℂ) :
    squeezeTube r (squeezeTube 1 p) = (p.1, (r / √(1 + 2 * ‖p.2‖ ^ 2)) • p.2) := by
  set u := √(1 + ‖p.2‖ ^ 2)
  have hu : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hu2 : u ^ 2 = 1 + ‖p.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [squeezeTube_eq one_pos, squeezeTube_eq hr, one_mul]
  refine Prod.ext rfl ?_
  show _ • u⁻¹ • p.2 = _
  rw [smul_smul]
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu),
    show 1 + (u⁻¹ * ‖p.2‖) ^ 2 = (1 + 2 * ‖p.2‖ ^ 2) / u ^ 2 by field_simp; linarith,
    Real.sqrt_div (by positivity), Real.sqrt_sq hu.le]
  field_simp

/-- A tube some essential curve of whose boundary torus is null-homotopic in the exterior has an
unknotted core. -/
theorem IsTube.isUnknotInSphere_of_nullhomotopic (hH : ∀ k ≤ 3, HandleStraightens k)
    {σ : SolidTorus → SphereThree} (hσ : IsTube σ) {γ : C(Circle, Torus)}
    (hγ : ¬ γ.Nullhomotopic) (c : C(Circle, ↥(knotExterior σ)))
    (hc : ∀ z, (c z : SphereThree) = σ (boundaryMap (γ z))) (hnull : c.Nullhomotopic) :
    IsUnknotInSphere (tubeCore σ) := by
  obtain ⟨f, hf, hfσ⟩ := hσ
  obtain ⟨Φ, hΦi, r, ⟨hr0, hr1⟩, hsm⟩ := IsTube.exists_isSmoothTube hH hf
  set σ' : SolidTorus → SphereThree := fun p => Φ (f (squeezeTube r (squeezeTube 1 (p.1, p.2))))
    with hσ'
  set S := σ' '' openPart
  set κ := r / √3 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one (by positivity)]
    have : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    linarith
  -- points at radius at least `κ` avoid the thin tube
  have hout : ∀ (q : Circle × ℂ), κ ≤ ‖q.2‖ → Φ (f q) ∈ Sᶜ := by
    rintro q hq ⟨p, hp, e⟩
    have h1 := hf.injective (Φ.injective e)
    have h2 : ‖(p.2 : ℂ)‖ < 1 := hp
    rw [← h1, squeezeTube_squeezeTube hr0, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_eq_mul_div] at hq
    rw [hκ, div_le_div_iff₀ (by positivity) (by positivity)] at hq
    have h3 : √(1 + 2 * ‖(p.2 : ℂ)‖ ^ 2) ^ 2 = 1 + 2 * ‖(p.2 : ℂ)‖ ^ 2 := Real.sq_sqrt (by positivity)
    have h4 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    have h5 : √(1 + 2 * ‖(p.2 : ℂ)‖ ^ 2) ≤ ‖(p.2 : ℂ)‖ * √3 := by
      nlinarith
    nlinarith [norm_nonneg (p.2 : ℂ), Real.sqrt_nonneg (1 + 2 * ‖(p.2 : ℂ)‖ ^ 2)]
  have hext : ∀ x ∈ knotExterior σ, Φ x ∈ Sᶜ := by
    rintro x hx ⟨p, hp, e⟩
    simp only [tubeExterior, iUnion_const, mem_compl_iff] at hx
    have h1 := Φ.injective e
    have h2 : ‖(squeezeTube r (squeezeTube 1 (p.1, (p.2 : ℂ)))).2‖ < 1 :=
      (norm_squeezeTube_lt hr0 _).trans hr1
    exact hx ⟨(_, ⟨_, mem_closedBall_zero_iff.2 h2.le⟩), h2, (hfσ _).trans h1⟩
  let c₁ : C(Circle, ↥Sᶜ) := (⟨fun x => ⟨Φ x, hext x x.2⟩,
    (Φ.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(knotExterior σ, ↥Sᶜ)).comp c
  have hc₁ : c₁.Nullhomotopic := hnull.comp_right _
  have hmem : ∀ x : Torus, σ' (boundaryMap x) ∈ Sᶜ := fun x => by
    rintro ⟨p, hp, e⟩
    obtain ⟨g, hg, -, -, hσg⟩ := hsm
    rw [IsTube.isEmbedding (τ := σ') ⟨g, hg, hσg⟩ |>.injective e] at hp
    exact boundaryMap_notMem_openPart x hp
  let c₀ : C(Circle, ↥Sᶜ) := ⟨fun z => ⟨σ' (boundaryMap (γ z)), hmem _⟩, by
    refine Continuous.subtype_mk ?_ _
    exact Φ.continuous.comp (hf.continuous.comp (((isOpenEmbedding_squeezeTube r).comp
      (isOpenEmbedding_squeezeTube 1)).continuous.comp (by fun_prop)))⟩
  have hrad : ∀ t : unitInterval, κ ≤ (1 - (t : ℝ)) + t * κ := fun t => by nlinarith [t.2.1, t.2.2]
  have hpos : ∀ t : unitInterval, 0 ≤ (1 - (t : ℝ)) + t * κ := fun t => hκ0.le.trans (hrad t)
  have hhom : c₁.Homotopic c₀ := ⟨⟨⟨fun w => ⟨Φ (f ((γ w.2).1,
      ((1 - (w.1 : ℝ)) + w.1 * κ) • ((γ w.2).2 : ℂ))), hout _ (by
        show κ ≤ ‖((1 - (w.1 : ℝ)) + w.1 * κ) • ((γ w.2).2 : ℂ)‖
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg (hpos w.1)]
        exact hrad w.1)⟩,
      (Φ.continuous.comp (hf.continuous.comp (by fun_prop))).subtype_mk _⟩,
    fun z => Subtype.ext (by simp [c₁, hc, hfσ, boundaryMap]),
    fun z => Subtype.ext (by
      show Φ (f ((γ z).1, _)) = σ' (boundaryMap (γ z))
      simp [hσ', boundaryMap, squeezeTube_squeezeTube hr0, hκ, Circle.norm_coe]
      norm_num)⟩⟩
  obtain ⟨a, ha⟩ := hc₁
  have hu := Canon.isUnknotInSphere_of_nullhomotopic hsm hγ c₀ (fun z => rfl)
    ⟨a, hhom.symm.trans ha⟩
  refine hu.trans (AreAmbientIsotopic.symm ⟨Φ, hΦi, ?_⟩)
  rw [tubeCore, tubeCore, ← range_comp]
  congr 1
  funext z
  simp [hσ', hfσ, SolidTorus.core]

/-- A homotopy off a shell about the boundary torus of a tube stays on one side of it. -/
theorem range_subset_inner_or_outer {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    {a : ℝ} (ha : a ≠ 0) (G : C(unitInterval × Circle, SphereThree))
    (havoid : ∀ w p, G w = f p → Real.exp (-|a|) < ‖p.2‖ → ¬ ‖p.2‖ < Real.exp |a|) :
    range G ⊆ f '' {p | ‖p.2‖ ≤ Real.exp (-|a|)} ∨
      range G ⊆ (f '' {p | ‖p.2‖ < Real.exp |a|})ᶜ := by
  set In := f '' {p | ‖p.2‖ ≤ Real.exp (-|a|)}
  set Out := (f '' {p | ‖p.2‖ < Real.exp |a|})ᶜ
  have hInc : IsClosed In := by
    show IsClosed (f '' {p | ‖p.2‖ ≤ Real.exp (-|a|)})
    rw [show {p : Circle × ℂ | ‖p.2‖ ≤ Real.exp (-|a|)} = univ ×ˢ closedBall 0 (Real.exp (-|a|))
      by ext p; simp]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hOutc : IsClosed Out :=
    (hf.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have hdisj : In ∩ Out = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨p, hp, rfl⟩, ho⟩
    refine ho ⟨p, lt_of_le_of_lt hp (Real.exp_lt_exp.2 ?_), rfl⟩
    linarith [abs_pos.2 ha]
  have hG : range G ⊆ In ∪ Out := by
    rintro _ ⟨w, rfl⟩
    by_contra hw
    simp only [mem_union, not_or, Out, mem_compl_iff, not_not] at hw
    obtain ⟨h1, p, hp, e⟩ := hw
    exact havoid w p e.symm (lt_of_not_ge fun h => h1 ⟨p, h, e⟩) hp
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hcon : IsPreconnected (range G) := isPreconnected_range G.continuous
  by_contra h
  simp only [not_or, not_subset] at h
  obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := h
  obtain ⟨w, -, hw⟩ := isPreconnected_closed_iff.1 hcon In Out hInc hOutc hG
    ⟨v, hv, (hG hv).resolve_right hv'⟩ ⟨u, hu, (hG hu).resolve_left hu'⟩
  exact (hdisj.le hw).elim

/-- A null-homotopy inside the tube, off the image of a pattern, of a curve just inside the
boundary torus makes the curve null-homotopic off the pattern. -/
theorem nullhomotopic_boundaryMap_of_inner {σ : SolidTorus → SphereThree}
    {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f) (hfσ : ∀ p, σ p = f (p.1, p.2))
    {P : Set SolidTorus} {ρ : ℝ} (hρ0 : 0 < ρ) (hPρ : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < ρ) {a : ℝ}
    (hρa : ρ ≤ Real.exp a) (ha : a ≠ 0) {γ : C(Circle, Torus)}
    (G : C(unitInterval × Circle, SphereThree)) (hG0 : ∀ z, G (0, z) = f (collarPoint (γ z, a)))
    (hG1 : ∀ z, G (1, z) = G (1, 1)) (hin : range G ⊆ f '' {p | ‖p.2‖ ≤ Real.exp (-|a|)})
    (hGP : ∀ w, G w ∈ (σ '' P)ᶜ) (c : C(Circle, ↥Pᶜ))
    (hc : ∀ z, (c z : SolidTorus) = boundaryMap (γ z)) : c.Nullhomotopic := by
  let e := hf.isEmbedding.toHomeomorph
  have hrg : ∀ w, G w ∈ range f := fun w => image_subset_range _ _ (hin ⟨w, rfl⟩)
  have hnorm : ∀ w, ‖(e.symm ⟨G w, hrg w⟩).2‖ ≤ 1 := fun w => by
    obtain ⟨p, hp, h⟩ := hin ⟨w, rfl⟩
    rw [show e.symm ⟨G w, hrg w⟩ = p from e.symm_apply_eq.2 (Subtype.ext h.symm)]
    exact le_trans hp (Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg a)))
  have hfe : ∀ w, f (e.symm ⟨G w, hrg w⟩) = G w := fun w =>
    congrArg Subtype.val (e.apply_symm_apply ⟨G w, hrg w⟩)
  let K : C(unitInterval × Circle, ↥Pᶜ) :=
    ⟨fun w => ⟨((e.symm ⟨G w, hrg w⟩).1, ⟨_, mem_closedBall_zero_iff.2 (hnorm w)⟩), fun h =>
      hGP w ⟨_, h, (hfσ _).trans (hfe w)⟩⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (continuous_fst.comp (by fun_prop)).prodMk
        ((continuous_snd.comp (by fun_prop)).subtype_mk _)⟩
  have hεm : a < 0 := by
    obtain ⟨p, hp, h⟩ := hin ⟨(0, 1), rfl⟩
    rw [hG0] at h
    have h2 := hp
    rw [mem_ofPred_eq, hf.injective h] at h2
    simp only [collarPoint, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_le_exp] at h2
    exact lt_of_le_of_ne (by linarith [abs_nonneg a]) ha
  have hexp : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 hεm.le
  have hrad : ∀ s : unitInterval, ρ ≤ (1 - (s : ℝ)) + s * Real.exp a ∧
      (1 - (s : ℝ)) + s * Real.exp a ≤ 1 := fun s => by
    constructor <;> nlinarith [s.2.1, s.2.2]
  let R : C(unitInterval × Circle, ↥Pᶜ) :=
    ⟨fun w => ⟨((γ w.2).1, ⟨((1 - (w.1 : ℝ)) + w.1 * Real.exp a) • ((γ w.2).2 : ℂ),
      mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (hρ0.le.trans (hrad w.1).1)]
        exact (hrad w.1).2)⟩),
      fun h => by
        have := hPρ _ h
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (hρ0.le.trans (hrad w.1).1)] at this
        linarith [(hrad w.1).1]⟩, by fun_prop⟩
  refine ⟨K (1, 1), ContinuousMap.Homotopic.trans (g := ⟨fun z => R (1, z), by fun_prop⟩)
    ⟨⟨R, fun z => Subtype.ext (by simp [R, hc, boundaryMap]), fun z => rfl⟩⟩
    ⟨⟨K, fun z => ?_, fun z => ?_⟩⟩⟩
  · refine Subtype.ext ?_
    have h : e.symm ⟨G (0, z), hrg (0, z)⟩ = collarPoint (γ z, a) :=
      e.symm_apply_eq.2 (Subtype.ext (hG0 z))
    show (((e.symm _).1, _) : SolidTorus) = _
    refine Prod.ext ?_ (Subtype.ext ?_) <;> simp [R, h, collarPoint]
  · refine Subtype.ext ?_
    show (((e.symm _).1, _) : SolidTorus) = ((e.symm _).1, _)
    simp [hG1 z]

/-- A null-homotopy outside the tube of an essential curve just outside the boundary torus makes
the core unknotted. -/
theorem isUnknotInSphere_of_outer (hH : ∀ k ≤ 3, HandleStraightens k)
    {σ : SolidTorus → SphereThree} {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hfσ : ∀ p, σ p = f (p.1, p.2)) {a : ℝ} (ha : a ≠ 0) {γ : C(Circle, Torus)}
    (hγ : ¬ γ.Nullhomotopic) (G : C(unitInterval × Circle, SphereThree))
    (hG0 : ∀ z, G (0, z) = f (collarPoint (γ z, a))) (hG1 : ∀ z, G (1, z) = G (1, 1))
    (hout : range G ⊆ (f '' {p | ‖p.2‖ < Real.exp |a|})ᶜ) : IsUnknotInSphere (tubeCore σ) := by
  have hεp : 0 < a := by
    by_contra h
    refine hout ⟨(0, 1), rfl⟩ ⟨collarPoint (γ 1, a), ?_, (hG0 1).symm⟩
    show ‖(collarPoint _).2‖ < _
    simp only [collarPoint, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_lt_exp]
    rw [abs_of_nonpos (not_lt.1 h)]
    linarith [(not_lt.1 h).lt_of_ne ha]
  let g : Circle × ℂ → SphereThree := fun p => f (p.1, Real.exp a • p.2)
  have hg : IsOpenEmbedding g := hf.comp (IsOpenEmbedding.id.prodMap
    (Homeomorph.smulOfNeZero (Real.exp a) (Real.exp_pos a).ne').isOpenEmbedding)
  let σ₁ : SolidTorus → SphereThree := fun p => g (p.1, p.2)
  have hmem : ∀ w, G w ∈ knotExterior σ₁ := fun w => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff]
    rintro ⟨p, hp, e⟩
    refine hout ⟨w, rfl⟩ ⟨(p.1, Real.exp a • (p.2 : ℂ)), ?_, e⟩
    show ‖Real.exp a • (p.2 : ℂ)‖ < _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos hεp]
    exact mul_lt_of_lt_one_right (Real.exp_pos _) hp
  have := IsTube.isUnknotInSphere_of_nullhomotopic hH (σ := σ₁) ⟨g, hg, fun p => rfl⟩ hγ
    ⟨fun z => ⟨G (0, z), hmem _⟩, (G.continuous.comp (by fun_prop)).subtype_mk _⟩
    (fun z => by simp [hG0, σ₁, g, collarPoint, boundaryMap])
    ⟨⟨G (1, 1), hmem _⟩, ⟨⟨⟨fun w => ⟨G w, hmem w⟩, G.continuous.subtype_mk _⟩, fun z => rfl,
      fun z => Subtype.ext (hG1 z)⟩⟩⟩
  rwa [show tubeCore σ = tubeCore σ₁ from congrArg range (funext fun z => by
    simp [hfσ, σ₁, g, SolidTorus.core])]

/-- The boundary torus of a tube about a knotted companion injects on fundamental groups into
the complement of a pattern image that lies in no ball of the tube. -/
theorem injective_map_companionTorus (hH : ∀ k ≤ 3, HandleStraightens k)
    {σ : SolidTorus → SphereThree} (hσ : IsTube σ) (hC : ¬ IsUnknotInSphere (tubeCore σ))
    {P : Set SolidTorus} (hP : IsCompact P) (hPo : P ⊆ openPart)
    (hball : ¬∃ b : EuclideanSpace ℝ (Fin 3) → SolidTorus, IsOpenEmbedding b ∧ P ⊆ range b)
    (ι : C(Torus, ↥(σ '' P)ᶜ)) (hι : ∀ x, (ι x : SphereThree) = σ (boundaryMap x)) (x : Torus) :
    Function.Injective (FundamentalGroup.map ι x) := by
  have hσc := hσ.isEmbedding.continuous
  obtain ⟨f, hf, hfσ⟩ := hσ
  by_contra hx
  obtain ⟨ρ, hρ0, hρ1, hPρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ p ∈ P, ‖(p.2 : ℂ)‖ < ρ := by
    obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ p ∈ P, ‖(p.2 : ℂ)‖ ≤ ρ := by
      rcases P.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
      · obtain ⟨p, hp, hmax⟩ := hP.exists_isMaxOn hne
          (f := fun p : SolidTorus => ‖(p.2 : ℂ)‖) (by fun_prop)
        exact ⟨_, hPo hp, fun q hq => hmax hq⟩
    exact ⟨(max ρ 0 + 1) / 2, by positivity, by linarith [max_lt hρ1 one_pos],
      fun p hp => by linarith [hρ p hp, le_max_left ρ 0]⟩
  set δ := -Real.log ρ with hδ
  have hδ0 : 0 < δ := neg_pos.2 (Real.log_neg hρ0 hρ1)
  have hQ : IsOpen (σ '' P)ᶜ := (hP.image hσc).isClosed.isOpen_compl
  have hlev : ∀ (a : ℝ), -δ ≤ a → ∀ x : Torus, f (collarPoint (x, a)) ∈ (σ '' P)ᶜ := by
    rintro a ha x ⟨p, hp, e⟩
    have h1 := (Prod.ext_iff.1 (hf.injective ((hfσ p).symm.trans e))).2
    have h2 := hPρ p hp
    simp only [collarPoint] at h1
    rw [h1, norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_one,
      ← Real.exp_log hρ0, Real.exp_lt_exp] at h2
    linarith [hδ]
  let c : Torus × Ioo (-1 : ℝ) 1 → ↥(σ '' P)ᶜ := fun w =>
    ⟨f (collarPoint (w.1, δ * w.2)), hlev _ (by nlinarith [w.2.2.1]) w.1⟩
  have hce : IsOpenEmbedding fun w : Torus × Ioo (-1 : ℝ) 1 =>
      f (collarPoint (w.1, δ * w.2)) :=
    hf.comp (isOpenEmbedding_collarPoint.comp (IsOpenEmbedding.id.prodMap
      ((Homeomorph.mulLeft₀ δ hδ0.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)))
  have hco : IsOpenEmbedding c := hQ.isOpenEmbedding_subtypeVal.of_comp _ hce
  have hcl : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 1 / 2}) := by
    refine (IsCompact.image ?_ hco.continuous).isClosed
    rw [show {p : Torus × Ioo (-1 : ℝ) 1 | |(p.2 : ℝ)| ≤ 1 / 2} =
      univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2)) by ext p; simp [abs_le]]
    refine isCompact_univ.prod (Subtype.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (Icc_subset_Ioo (by norm_num) (by norm_num))]
    exact isCompact_Icc
  obtain ⟨y, ε, hε, hy⟩ := exists_side_not_injective hco hcl
    (exists_simplyConnected_nhds_sphereThree hQ) ι (fun z => Subtype.ext (by
      simp [c, hι, hfσ, collarPoint, boundaryMap])) hx
  have hεc : ε = 1 ∨ ε = -1 := (abs_eq zero_le_one).1 hε
  let t : Ioo (-1 : ℝ) 1 := ⟨ε / 2, by rcases hεc with rfl | rfl <;> norm_num⟩
  set a := δ * (t : ℝ) with ha
  set slab := c '' {p | |(p.2 : ℝ)| < |(t : ℝ)|}
  let L : C(Torus, ↥slabᶜ) := ⟨fun z => ⟨c (z, t), fun ⟨p, hp, e⟩ => by
    simp [hco.injective e] at hp⟩, (hco.continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨γ, -, hγ, hnull⟩ := exists_circleMap_of_not_injective L
    (hy t (by rcases hεc with rfl | rfl <;> norm_num [t]) (by
      rcases hεc with rfl | rfl <;> norm_num [t]) L fun z => rfl)
  obtain ⟨q, ⟨H⟩⟩ := hnull
  -- the null-homotopy lies inside or outside the slab
  let G : C(unitInterval × Circle, SphereThree) :=
    ⟨fun w => ((H w).1).1, continuous_subtype_val.comp
      (continuous_subtype_val.comp H.continuous)⟩
  have hG0 : ∀ z, G (0, z) = f (collarPoint (γ z, a)) := fun z => by simp [G, L, c, ha]
  have hG1 : ∀ z, G (1, z) = G (1, 1) := fun z => by simp [G]
  have ha0 : a ≠ 0 := mul_ne_zero hδ0.ne' (by rcases hεc with rfl | rfl <;> norm_num [t])
  have havoid : ∀ w p, G w = f p → Real.exp (-|a|) < ‖p.2‖ → ¬ ‖p.2‖ < Real.exp |a| := by
    intro w p e hlo hp
    have hp0 : p.2 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hlo)
    have hl : |Real.log ‖p.2‖| < |a| := abs_lt.2
      ⟨(Real.lt_log_iff_exp_lt (norm_pos_iff.2 hp0)).2 hlo,
        (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hp0)).2 hp⟩
    rw [ha, abs_mul, abs_of_pos hδ0] at hl
    have hu : |Real.log ‖p.2‖ / δ| < |(t : ℝ)| := by
      rw [abs_div, abs_of_pos hδ0, div_lt_iff₀ hδ0]
      linarith
    have ht1 : |(t : ℝ)| < 1 := abs_lt.2 t.2
    refine (H w).2 ⟨((p.1, Manifold.CollaredDisc.direction p.2),
      ⟨_, abs_lt.1 (hu.trans ht1)⟩), hu, Subtype.ext ?_⟩
    show f (collarPoint _) = G w
    rw [e]
    simp [collarPoint, Complex.real_smul, mul_div_cancel₀ _ hδ0.ne', -Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 hp0), Manifold.PantsDomain.norm_mul_coe_direction hp0]
  rcases range_subset_inner_or_outer hf ha0 G havoid with hin | hout
  · -- the pattern would lie in a ball
    have hρa : ρ ≤ Real.exp a := by
      rw [← Real.exp_log hρ0]
      refine Real.exp_le_exp.2 ?_
      have := t.2.1
      rw [ha]
      nlinarith [hδ]
    exact hball (exists_ball_of_boundaryMap_nullhomotopic hP hPo hγ
      ⟨fun z => ⟨boundaryMap (γ z), fun h => boundaryMap_notMem_openPart _ (hPo h)⟩,
        (continuous_boundaryMap.comp γ.continuous).subtype_mk _⟩ (fun z => rfl)
      (nullhomotopic_boundaryMap_of_inner hf hfσ hρ0 hPρ hρa ha0 G hG0 hG1 hin
        (fun w => (H w).1.2) _ fun z => rfl))
  · -- the companion would be unknotted
    exact hC (isUnknotInSphere_of_outer hH hf hfσ ha0 hγ G hG0 hG1 hout)

end Canon

end
