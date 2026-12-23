/-
The tori of two tubes round one fibre.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.RegularFibre
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.PuncturedTube
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants

/-!
# Two tubes round one fibre

Two tubes round one fibre lie nested in one another after shrinking.  So in a set holding both
off the core their tori have, along some path, the same image on fundamental groups, and if the
fibre is regular their fibres the same class up to sign.

## Main results

* `LowDimensionalTopology.Chambers.exists_path_tubeTori`.

This file contains auxiliary lemmas only.
-/

open Set Topology FundamentalGroup Metric Manifold3 NormalSurfaces.SeifertClass
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Chambers

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- A small copy of a tube lies in a given neighbourhood of its core. -/
theorem exists_shrink_subset (T : S.FibredTube) {O : Set M} (hO : IsOpen O) (h : T.core ⊆ O) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ p : closedBall (0 : ℂ) 1 × Circle, ‖(p.1 : ℂ)‖ ≤ s →
      T.toFun p ∈ O := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set K := T.toFun ⁻¹' Oᶜ
  have hK : IsCompact K := (hO.isClosed_compl.preimage T.isClosedEmbedding.continuous).isCompact
  rcases K.eq_empty_or_nonempty with hK0 | hK0
  · exact ⟨1, one_pos, le_rfl, fun p _ => by_contra fun hp => hK0.subset hp⟩
  · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hK0
      (f := fun p : closedBall (0 : ℂ) 1 × Circle => ‖(p.1 : ℂ)‖) (by fun_prop)
    have hpos : (0 : ℝ) < ‖(p₀.1 : ℂ)‖ :=
      norm_pos_iff.2 fun h0 => hp₀ (h ⟨p₀, h0, rfl⟩)
    refine ⟨‖(p₀.1 : ℂ)‖ / 2, by positivity, ?_, fun p hp => by_contra fun hn => ?_⟩
    · linarith [mem_closedBall_zero_iff.1 p₀.1.2]
    · have := isMinOn_iff.1 hmin p hn
      linarith

/-- A map into a tube off its core reads in the punctured solid torus. -/
theorem exists_coordinates (T : S.FibredTube) {P : Type*} [TopologicalSpace P] (h : C(P, M))
    (hr : ∀ p, h p ∈ range T.toFun) (hc : ∀ p, h p ∉ T.core) :
    ∃ k : C(P, PuncturedTube), ∀ p, T.toFun (k p).1 = h p := by
  let e := T.isClosedEmbedding.isEmbedding.toHomeomorph
  have he : ∀ p, T.toFun (e.symm ⟨h p, hr p⟩) = h p := fun p =>
    congrArg Subtype.val (e.apply_symm_apply ⟨h p, hr p⟩)
  exact ⟨⟨fun p => ⟨e.symm ⟨h p, hr p⟩, fun h0 => hc p ⟨_, h0, he p⟩⟩,
    (e.symm.continuous.comp (h.continuous.subtype_mk _)).subtype_mk _⟩, he⟩

/-- Homotopic maps have classes that correspond along the track of the base point. -/
theorem mulEquivOfPath_mapOfEq_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) {x : X} {a b : Y} (hf : f x = a) (hg : g x = b)
    (c : Path a b) (hc : ∀ t, c t = H (t, x)) (u : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath c (mapOfEq f hf u) = mapOfEq g hg u := by
  subst hf hg
  obtain rfl : c = H.evalAt x := Path.ext (funext hc)
  rw [mapOfEq_rfl, mapOfEq_rfl, map_eq_mulEquivOfPath_evalAt H x u]

/-- **The tori of two tubes round one regular fibre.** -/
theorem exists_path_tubeTori [T2Space M] (T V : S.FibredTube) (hVp : V.p = 0) (hVα : V.α = 1)
    (hcore : T.core = V.core) {A : Set M}
    (hT : ∀ p : closedBall (0 : ℂ) 1 × Circle, (p.1 : ℂ) ≠ 0 → T.toFun p ∈ A)
    (hV : ∀ p : closedBall (0 : ℂ) 1 × Circle, (p.1 : ℂ) ≠ 0 → V.toFun p ∈ A) :
    ∃ γ : Path (boundaryMap V (boundaryPoint_mem V hV) (1, 1))
        (boundaryMap T (boundaryPoint_mem T hT) (1, 1)),
      (FundamentalGroup.map (boundaryMap V (boundaryPoint_mem V hV)) (1, 1)).range.map
          (fundamentalGroupMulEquivOfPath γ).toMonoidHom =
        (FundamentalGroup.map (boundaryMap T (boundaryPoint_mem T hT)) (1, 1)).range ∧
      (fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map
          (boundaryMap V (boundaryPoint_mem V hV)) (1, 1) (torusClass (1, 1) 0 1)) =
          FundamentalGroup.map (boundaryMap T (boundaryPoint_mem T hT)) (1, 1)
            (torusClass (1, 1) T.p T.α) ∨
        fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map
          (boundaryMap V (boundaryPoint_mem V hV)) (1, 1) (torusClass (1, 1) 0 1)) =
          (FundamentalGroup.map (boundaryMap T (boundaryPoint_mem T hT)) (1, 1)
            (torusClass (1, 1) T.p T.α))⁻¹) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let fT : C(PuncturedTube, A) := ⟨fun p => ⟨T.toFun p.1, hT p.1 p.2⟩,
    (T.isClosedEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let fV : C(PuncturedTube, A) := ⟨fun p => ⟨V.toFun p.1, hV p.1 p.2⟩,
    (V.isClosedEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfVinj : Function.Injective fV := fun p q h =>
    Subtype.ext (V.isClosedEmbedding.injective (congrArg Subtype.val h))
  have hnc : ∀ (W : S.FibredTube) (p : PuncturedTube), W.toFun p.1 ∉ W.core := fun W p => by
    rintro ⟨q, hq, he⟩
    exact p.2 (W.isClosedEmbedding.injective he ▸ hq)
  -- a small copy of the first tube lies in the second
  obtain ⟨s, hs0, hs1, hs⟩ := exists_shrink_subset T isOpen_interior
    (hcore.trans_subset (subset_interior_iff_mem_nhdsSet.2 V.range_mem_nhdsSet))
  obtain ⟨k, hk⟩ := exists_coordinates V
    ⟨fun p => T.toFun (shrink s hs0 hs1 p).1,
      T.isClosedEmbedding.continuous.comp
        (continuous_subtype_val.comp (shrink s hs0 hs1).continuous)⟩
    (fun p => interior_subset (hs _ (norm_shrink_le hs0 hs1 p))) fun p => hcore ▸ hnc T _
  -- and a smaller copy of the second in that
  obtain ⟨u, hu0, hu1, hu⟩ := exists_shrink_subset V
    (O := interior (range T.toFun) ∩ (T.toFun '' {p | s ≤ ‖(p.1 : ℂ)‖})ᶜ)
    (isOpen_interior.inter ((isClosed_le continuous_const (by fun_prop)).isCompact.image
      T.isClosedEmbedding.continuous).isClosed.isOpen_compl) (hcore ▸ fun x hx => ⟨by
      exact subset_interior_iff_mem_nhdsSet.2 T.range_mem_nhdsSet hx, by
        rintro ⟨q, hq, rfl⟩
        obtain ⟨q', hq', he⟩ := hx
        rw [T.isClosedEmbedding.injective he] at hq'
        rw [mem_ofPred_eq, show (q.1 : ℂ) = 0 from hq', norm_zero] at hq
        linarith⟩)
  obtain ⟨k₀, hk₀⟩ := exists_coordinates T
    ⟨fun p => V.toFun (shrink u hu0 hu1 p).1,
      V.isClosedEmbedding.continuous.comp
        (continuous_subtype_val.comp (shrink u hu0 hu1).continuous)⟩
    (fun p => interior_subset (hu _ (norm_shrink_le hu0 hu1 p)).1) fun p => hcore ▸ hnc V _
  obtain ⟨k', hk'⟩ : ∃ k' : C(PuncturedTube, PuncturedTube),
      ∀ p, (shrink s hs0 hs1 (k' p)).1 = (k₀ p).1 := by
    have hb : ∀ p, ‖((k₀ p).1.1 : ℂ)‖ < s := fun p => not_le.1 fun hle =>
      (hu _ (norm_shrink_le hu0 hu1 p)).2 ⟨(k₀ p).1, hle, hk₀ p⟩
    have hb' : ∀ p, ‖((s⁻¹ : ℝ) : ℂ) * ((k₀ p).1.1 : ℂ)‖ ≤ 1 := fun p => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs0.le),
        inv_mul_le_one₀ hs0]
      exact (hb p).le
    refine ⟨⟨fun p => ⟨(⟨_, mem_closedBall_zero_iff.2 (hb' p)⟩, (k₀ p).1.2),
      mul_ne_zero (Complex.ofReal_ne_zero.2 (inv_ne_zero hs0.ne')) (k₀ p).2⟩, by fun_prop⟩,
      fun p => Prod.ext (Subtype.ext ?_) rfl⟩
    show (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * ((k₀ p).1.1 : ℂ)) = _
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs0.ne', Complex.ofReal_one, one_mul]
  set σs := shrink s hs0 hs1
  set σu := shrink u hu0 hu1
  have hVk : fV.comp k = fT.comp σs := ContinuousMap.ext fun p => Subtype.ext (hk p)
  have hTk : (fT.comp σs).comp k' = fV.comp σu := ContinuousMap.ext fun p => Subtype.ext
    ((congrArg T.toFun (hk' p)).trans (hk₀ p))
  let q₀ : PuncturedTube := rimMap (1, 1)
  let b₀ : A := fV (σu q₀)
  have hb₀ : fT (σs (k' q₀)) = b₀ := DFunLike.congr_fun hTk q₀
  have hka : k (k' q₀) = σu q₀ :=
    hfVinj ((DFunLike.congr_fun hVk (k' q₀)).trans hb₀)
  have hcongr : ∀ {f g : C(PuncturedTube, A)} {p : PuncturedTube} {y : A} (e : f = g)
      (hf : f p = y) (hg : g p = y), loopImage f hf = loopImage g hg := by
    intro f g p y e hf hg
    subst e
    rfl
  -- the two images agree at a point deep inside
  have himage : loopImage fV (show fV (σu q₀) = b₀ from rfl) = loopImage fT hb₀ := by
    refine le_antisymm ?_ ?_
    · rw [← loopImage_comp_eq fV σu (nonempty_homotopy_shrink hu0 hu1).some rfl,
        ← loopImage_comp_eq fT σs (nonempty_homotopy_shrink hs0 hs1).some hb₀,
        hcongr hTk.symm rfl (DFunLike.congr_fun hTk q₀)]
      exact loopImage_comp_le (fT.comp σs) k' hb₀
    · rw [← loopImage_comp_eq fT σs (nonempty_homotopy_shrink hs0 hs1).some hb₀,
        hcongr hVk.symm hb₀ ((DFunLike.congr_fun hVk _).trans hb₀)]
      refine (loopImage_comp_le fV k ((congrArg fV hka).trans rfl)).trans (le_of_eq ?_)
      have : ∀ {p q : PuncturedTube} (_ : p = q) (hp : fV p = b₀) (hq : fV q = b₀),
          loopImage fV hp = loopImage fV hq := by
        rintro p q rfl hp hq
        rfl
      exact this hka _ _
  let Hu := (nonempty_homotopy_shrink hu0 hu1).some
  let Hs := (nonempty_homotopy_shrink hs0 hs1).some
  let ca : Path (k' q₀) q₀ := PathConnectedSpace.somePath _ _
  let c₁ : Path q₀ (σu q₀) := (Hu.evalAt q₀).symm
  let c₂ : Path (σs (k' q₀)) q₀ := (ca.map σs.continuous).trans (Hs.evalAt q₀)
  let γ₁ : Path (fV q₀) b₀ := c₁.map fV.continuous
  let γ₂ : Path b₀ (fT q₀) := (c₂.map fT.continuous).cast hb₀.symm rfl
  have h₁ := map_loopImage fV (a := q₀) (x := fV q₀) rfl (show fV (σu q₀) = b₀ from rfl) c₁ γ₁
    fun t => rfl
  have h₂ := map_loopImage fT hb₀ (show fT q₀ = fT q₀ from rfl) c₂ γ₂ fun t => rfl
  have hrim : ∀ (f : C(PuncturedTube, A)) (g : C(Circle × Circle, A)), f.comp rimMap = g →
      ∀ (h : g (1, 1) = f q₀), (mapOfEq g h).range = loopImage f (show f q₀ = f q₀ from rfl) := by
    rintro f g rfl h
    exact loopImage_rimMap f rfl
  have hTrim : fT.comp rimMap = boundaryMap T (boundaryPoint_mem T hT) := rfl
  have hVrim : fV.comp rimMap = boundaryMap V (boundaryPoint_mem V hV) := rfl
  have hrange : ∀ {X : Type} [TopologicalSpace X] (g : C(X, A)) (x : X),
      (FundamentalGroup.map g x).range = (mapOfEq g (rfl : g x = g x)).range := fun g x => by
    congr 1
    exact MonoidHom.ext fun z => (mapOfEq_rfl g z).symm
  refine ⟨γ₁.trans γ₂, ?_, ?_⟩
  · rw [hrange, hrange]
    erw [hrim fV _ hVrim rfl, hrim fT _ hTrim rfl]
    rw [← h₂, ← himage, ← h₁, Subgroup.map_map]
    congr 1
    exact MonoidHom.ext fun z => fundamentalGroupMulEquivOfPath_trans _ _ z
  -- the fibres
  let orbit : PuncturedTube → C(Circle, PuncturedTube) := fun x =>
    ⟨fun θ => ⟨solidTorusAct T.p T.α θ x.1,
      mul_ne_zero (Circle.coe_ne_zero _) x.2⟩,
      ((continuous_solidTorusAct T.p T.α).comp
        (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have horb1 : ∀ x, orbit x 1 = x := fun x => Subtype.ext (solidTorusAct_one _ _ _)
  let lineV : C(Circle, Circle × Circle) :=
    ⟨fun θ => (θ ^ (0 : ℤ), θ ^ (1 : ℤ)), Torus.continuous_slopeMap 0 1⟩
  let lineT : C(Circle, Circle × Circle) :=
    ⟨fun θ => (θ ^ T.p, θ ^ (T.α : ℤ)), Torus.continuous_slopeMap T.p T.α⟩
  have h0V : lineV 1 = (1, 1) := Prod.ext (one_zpow _) (one_zpow _)
  have h0T : lineT 1 = (1, 1) := Prod.ext (one_zpow _) (one_zpow _)
  let γ := Circle.positiveGenerator 1
  have hlineV : mapOfEq lineV h0V γ = torusClass (1, 1) 0 1 :=
    mapOfEq_torusLine 0 1 lineV (fun θ => rfl) h0V
  have hlineT : mapOfEq lineT h0T γ = torusClass (1, 1) T.p T.α :=
    mapOfEq_torusLine T.p T.α lineT (fun θ => rfl) h0T
  -- the line of the second tube runs along the orbit of the first
  let a := k' q₀
  let g₁ : C(Circle, PuncturedTube) := (k'.comp rimMap).comp lineV
  have hg₁ : g₁ 1 = a := congrArg (fun z => k' (rimMap z)) h0V
  have hrel : ∀ θ, S.fibres (T.toFun (σs (g₁ θ)).1) (T.toFun (σs a).1) := fun θ => by
    have e : ∀ x, T.toFun (σs (k' x)).1 = V.toFun (σu x).1 := fun x =>
      (congrArg T.toFun (hk' x)).trans (hk₀ x)
    rw [show σs (g₁ θ) = σs (k' (rimMap (lineV θ))) from rfl, e, e]
    refine ((Setoid.ext_iff.1 V.comap_fibres) _ _).2 ?_
    rw [hVp, hVα]
    refine ⟨(1 : Circle) / θ, ?_, ?_⟩
    · show (u : ℂ) * ((1 : Circle) : ℂ) = ((((1 : Circle) / θ) ^ (0 : ℤ) : Circle) : ℂ) *
        ((u : ℂ) * ((θ ^ (0 : ℤ) : Circle) : ℂ))
      simp
    · show (1 : Circle) = ((1 : Circle) / θ) ^ (1 : ℤ) * θ ^ (1 : ℤ)
      simp
  have horbit : range g₁ ⊆ range (orbit a) := by
    rintro _ ⟨θ, rfl⟩
    obtain ⟨η, hη⟩ := fibredSolidTorus_rel_iff.1
      (((Setoid.ext_iff.1 T.comap_fibres) (σs a).1 (σs (g₁ θ)).1).1 (S.fibres.symm (hrel θ)))
    refine ⟨η, Subtype.ext (Prod.ext (Subtype.ext ?_) (congrArg Prod.snd hη).symm)⟩
    have h1 : (s : ℂ) * ((g₁ θ).1.1 : ℂ) = ((η ^ T.p : Circle) : ℂ) * ((s : ℂ) * (a.1.1 : ℂ)) :=
      congrArg (fun z : closedBall (0 : ℂ) 1 × Circle => (z.1 : ℂ)) hη
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs0.ne') ?_
    rw [h1]
    show (s : ℂ) * (((η ^ T.p : Circle) : ℂ) * (a.1.1 : ℂ)) = _
    ring
  have hg₁inj : Function.Injective g₁ := fun θ θ' h => by
    have h1 : fT (σs (g₁ θ)) = fT (σs (g₁ θ')) := by rw [h]
    have h2 : σu (rimMap (lineV θ)) = σu (rimMap (lineV θ')) := hfVinj
      ((DFunLike.congr_fun hTk _).symm.trans (h1.trans (DFunLike.congr_fun hTk _)))
    have h3 : θ ^ (1 : ℤ) = θ' ^ (1 : ℤ) := congrArg (fun z : PuncturedTube => z.1.2) h2
    simpa using h3
  have horbinj : Function.Injective (orbit a) := fun θ θ' h =>
    solidTorusAct_injective T.isCoprime a.2 (congrArg Subtype.val h)
  -- the two transports
  have hV₁ : fundamentalGroupMulEquivOfPath γ₁ (FundamentalGroup.map
      (boundaryMap V (boundaryPoint_mem V hV)) (1, 1) (torusClass (1, 1) 0 1)) =
      mapOfEq (fT.comp σs) hb₀ (mapOfEq g₁ hg₁ γ) := by
    rw [← mapOfEq_rfl (boundaryMap V (boundaryPoint_mem V hV)), ← hlineV]
    have e1 : mapOfEq (boundaryMap V (boundaryPoint_mem V hV))
        (rfl : boundaryMap V (boundaryPoint_mem V hV) (1, 1) = fV q₀) (mapOfEq lineV h0V γ) =
        mapOfEq fV (rfl : fV q₀ = fV q₀) (mapOfEq rimMap (rfl : rimMap (1, 1) = q₀)
          (mapOfEq lineV h0V γ)) :=
      (mapOfEq_mapOfEq fV rimMap rfl rfl _).symm
    rw [e1, mulEquivOfPath_mapOfEq fV rfl (show fV (σu q₀) = b₀ from rfl) c₁ γ₁ fun t => rfl]
    have e2 : fundamentalGroupMulEquivOfPath c₁ (mapOfEq rimMap rfl (mapOfEq lineV h0V γ)) =
        mapOfEq σu (rfl : σu q₀ = σu q₀) (mapOfEq rimMap rfl (mapOfEq lineV h0V γ)) := by
      have h := mulEquivOfPath_mapOfEq_homotopy Hu.symm (rfl : ContinuousMap.id _ q₀ = q₀)
        (rfl : σu q₀ = σu q₀) c₁ (fun t => rfl)
        (mapOfEq rimMap rfl (mapOfEq lineV h0V γ))
      rwa [mapOfEq_rfl (ContinuousMap.id PuncturedTube), map_id_apply] at h
    rw [e2]
    simp only [mapOfEq_mapOfEq]
    exact mapOfEq_congr (ContinuousMap.ext fun θ =>
      (DFunLike.congr_fun hTk (rimMap (lineV θ))).symm) _ _ _
  have hT₂ : fundamentalGroupMulEquivOfPath γ₂ (mapOfEq (fT.comp σs) hb₀
      (mapOfEq (orbit a) (horb1 a) γ)) = FundamentalGroup.map
      (boundaryMap T (boundaryPoint_mem T hT)) (1, 1) (torusClass (1, 1) T.p T.α) := by
    have e3 : fundamentalGroupMulEquivOfPath ca (mapOfEq (orbit a) (horb1 a) γ) =
        mapOfEq (orbit q₀) (horb1 q₀) γ := by
      let F : (orbit a).Homotopy (orbit q₀) :=
        { toFun := fun z => ⟨solidTorusAct T.p T.α z.2 (ca z.1).1,
            mul_ne_zero (Circle.coe_ne_zero _) (ca z.1).2⟩
          continuous_toFun := ((continuous_solidTorusAct T.p T.α).comp (continuous_snd.prodMk
            (continuous_subtype_val.comp (ca.continuous.comp continuous_fst)))).subtype_mk _
          map_zero_left := fun θ => by simp [orbit, a]
          map_one_left := fun θ => by simp [orbit] }
      exact mulEquivOfPath_mapOfEq_homotopy F (horb1 a) (horb1 q₀) ca
        (fun t => (horb1 (ca t)).symm) γ
    have e4 : fundamentalGroupMulEquivOfPath c₂ (mapOfEq σs (rfl : σs a = σs a)
        (mapOfEq (orbit a) (horb1 a) γ)) = mapOfEq (orbit q₀) (horb1 q₀) γ := by
      refine (fundamentalGroupMulEquivOfPath_trans (ca.map σs.continuous) (Hs.evalAt q₀) _).trans ?_
      rw [mulEquivOfPath_mapOfEq σs (rfl : σs a = σs a) (rfl : σs q₀ = σs q₀) ca
        (ca.map σs.continuous) fun t => rfl, e3]
      exact (mulEquivOfPath_mapOfEq_homotopy Hs rfl (rfl : ContinuousMap.id _ q₀ = q₀)
        (Hs.evalAt q₀) (fun t => rfl) _).trans ((mapOfEq_rfl _ _).trans (map_id_apply _ _))
    refine ((congrArg (fundamentalGroupMulEquivOfPath γ₂)
      (mapOfEq_mapOfEq fT σs (rfl : σs a = σs a) hb₀ _).symm).trans
        ((mulEquivOfPath_mapOfEq fT hb₀ (rfl : fT q₀ = fT q₀) c₂ γ₂ (fun t => rfl) _).trans
          (congrArg (mapOfEq fT _) e4))).trans ?_
    rw [← hlineT, ← mapOfEq_rfl (boundaryMap T (boundaryPoint_mem T hT))]
    simp only [mapOfEq_mapOfEq]
    refine mapOfEq_congr (ContinuousMap.ext fun θ => Subtype.ext (congrArg T.toFun ?_)) _ _ _
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((θ ^ T.p : Circle) : ℂ) * ((1 : Circle) : ℂ) = ((θ ^ T.p : Circle) : ℂ)
      simp
    · show θ ^ (T.α : ℤ) * (1 : Circle) = θ ^ (T.α : ℤ)
      rw [mul_one]
  erw [fundamentalGroupMulEquivOfPath_trans, hV₁]
  rcases NormalSurfaces.SeifertBase.mapOfEq_eq_or_inv hg₁inj horbinj horbit hg₁ (horb1 a) with
    h | h
  · exact Or.inl ((congrArg (fun z => fundamentalGroupMulEquivOfPath γ₂
      (mapOfEq (fT.comp σs) hb₀ z)) h).trans hT₂)
  · refine Or.inr ((congrArg (fun z => fundamentalGroupMulEquivOfPath γ₂
      (mapOfEq (fT.comp σs) hb₀ z)) h).trans ?_)
    exact ((congrArg _ (map_inv _ _)).trans (map_inv _ _)).trans (congrArg (·⁻¹) hT₂)

end LowDimensionalTopology.Chambers
