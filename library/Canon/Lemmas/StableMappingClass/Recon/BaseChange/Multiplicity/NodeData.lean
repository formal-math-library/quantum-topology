/-
Transversal points from two hyperplanes of a chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveHolomorphic
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Point
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Transversal points from two hyperplanes

Let `A` and `B` be the zero sets of two independent forms of a chart of `Y` whose group fixes
`A ⊓ B` and keeps the translates of `B` transversal to `A`.  Holomorphic maps of `A` and `B`
into charts of `X` and `P` over the chart map, taking `A ⊓ B` into the zero set of a form whose
derivative
restricts to the second, respectively first, form, are one to one near the centre, and so is any
map of `A ⊓ B` into a chart of `Z` over it; near the centre the three commute, as the chart of `X`
has only one point over a point which the group fixes.

## Main results

* `StableMappingClass.Recon.nonempty_transversalPoint_of_forms`.
-/

open Set Filter Topology Function Module
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {d e m : ℕ}

/-- A form with a value different from zero has a zero set of dimension one less. -/
private theorem finrank_ker_form {l : (Fin d → ℂ) →L[ℂ] ℂ} {v : Fin d → ℂ} (hv : l v ≠ 0) :
    finrank ℂ (LinearMap.ker l.toLinearMap) + 1 = d := by
  have hs : LinearMap.range l.toLinearMap = ⊤ := LinearMap.range_eq_top.2 fun c =>
    ⟨(c / l v) • v, by simp [div_mul_cancel₀ c hv]⟩
  have h := LinearMap.finrank_range_add_finrank_ker l.toLinearMap
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- The common zero set of two independent forms. -/
private theorem finrank_ker_inf {la lb : (Fin d → ℂ) →L[ℂ] ℂ}
    (h : Surjective fun v => (la v, lb v)) :
    finrank ℂ ↥(LinearMap.ker la.toLinearMap ⊓ LinearMap.ker lb.toLinearMap) + 2 = d := by
  have hs : LinearMap.range (la.toLinearMap.prod lb.toLinearMap) = ⊤ :=
    LinearMap.range_eq_top.2 h
  have h' := LinearMap.finrank_range_add_finrank_ker (la.toLinearMap.prod lb.toLinearMap)
  rw [hs, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun,
    LinearMap.ker_prod] at h'
  omega

/-- **A map of a hyperplane into a space of its dimension** which is one to one on a hyperplane of
it, taking it into the zeros of a form whose derivative restricts to the form of that hyperplane,
is one to one near `0` and takes neighbourhoods there onto neighbourhoods. -/
private theorem exists_injOn_image_mem_nhds {la lb : (Fin d → ℂ) →L[ℂ] ℂ}
    (hab : Surjective fun v => (la v, lb v)) (hde : e + 1 = d) {W : Set (Fin d → ℂ)}
    (hW : IsOpen W) (h0 : 0 ∈ W) {ψ : (Fin d → ℂ) → Fin e → ℂ} (hψ : DifferentiableOn ℂ ψ W)
    (hψ0 : ψ 0 = 0) {m : (Fin e → ℂ) →L[ℂ] ℂ}
    (hzero : ∀ v ∈ W, la v = 0 → lb v = 0 → m (ψ v) = 0)
    (hder : ∀ u, la u = 0 → m (fderiv ℂ ψ 0 u) = lb u)
    (hinj : InjOn ψ {v | v ∈ W ∧ la v = 0 ∧ lb v = 0}) :
    ∃ N ⊆ W, IsOpen N ∧ 0 ∈ N ∧ InjOn ψ {v | v ∈ N ∧ la v = 0} ∧
      ∀ U ∈ 𝓝 (0 : Fin d → ℂ), ψ '' {v | v ∈ U ∧ la v = 0} ∈ 𝓝 0 := by
  obtain ⟨v₁, hv₁⟩ := hab (0, 1)
  obtain ⟨v₂, hv₂⟩ := hab (1, 0)
  simp only [Prod.mk.injEq] at hv₁ hv₂
  set A := LinearMap.ker la.toLinearMap
  set K := A ⊓ LinearMap.ker lb.toLinearMap
  have hA : finrank ℂ A + 1 = d := finrank_ker_form (v := v₂) (by simp [hv₂.1])
  have hK : finrank ℂ K + 2 = d := finrank_ker_inf hab
  have hm : ∃ u, m u ≠ 0 := ⟨fderiv ℂ ψ 0 v₁, by rw [hder v₁ hv₁.1, hv₁.2]; exact one_ne_zero⟩
  obtain ⟨u, hu⟩ := hm
  set L := LinearMap.ker m.toLinearMap
  have hL : finrank ℂ L + 1 = e := finrank_ker_form hu
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
  let P : (Fin e → ℂ) →L[ℂ] L := LinearMap.toContinuousLinearMap R
  have hP : ∀ x : L, P x.1 = x := fun x => LinearMap.congr_fun hR x
  have hd0 : HasFDerivAt ψ (fderiv ℂ ψ 0) 0 :=
    (hψ.differentiableAt (hW.mem_nhds h0)).hasFDerivAt
  -- on the smaller hyperplane
  have hmem : ∀ k : K, k.1 ∈ W → ψ k.1 ∈ L := fun k hk => hzero _ hk k.2.1 k.2.2
  have hbij := bijective_fderiv_of_injOn (f := fun k : K => P (ψ k.1)) (U := K.subtypeL ⁻¹' W)
    (by omega) (hW.preimage K.subtypeL.continuous)
    (P.differentiable.comp_differentiableOn
      (hψ.comp K.subtypeL.differentiable.differentiableOn fun k hk => hk))
    (fun k hk k' hk' h => by
      have h' : (⟨_, hmem k hk⟩ : L) = ⟨_, hmem k' hk'⟩ :=
        ((hP ⟨_, hmem k hk⟩).symm.trans h).trans (hP ⟨_, hmem k' hk'⟩)
      exact Subtype.ext (hinj ⟨hk, k.2.1, k.2.2⟩ ⟨hk', k'.2.1, k'.2.2⟩ (congrArg Subtype.val h')))
    (x := 0) (show K.subtypeL 0 ∈ W by simpa using h0)
  rw [show fderiv ℂ (fun k : K => P (ψ k.1)) 0 = P.comp ((fderiv ℂ ψ 0).comp K.subtypeL) from
    (P.hasFDerivAt.comp (0 : K) ((show HasFDerivAt ψ (fderiv ℂ ψ 0) (K.subtypeL 0) by
      simpa using hd0).comp (0 : K) K.subtypeL.hasFDerivAt)).fderiv] at hbij
  -- on the hyperplane
  set D : A →L[ℂ] Fin e → ℂ := (fderiv ℂ ψ 0).comp A.subtypeL
  have hDinj : Injective D.toLinearMap := LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2
    fun a ha => by
      have hb : lb a.1 = 0 := (hder a.1 a.2).symm.trans
        ((congrArg m (show fderiv ℂ ψ 0 a.1 = 0 from ha)).trans (map_zero m))
      have h0' : P (fderiv ℂ ψ 0 a.1) = 0 := by
        rw [show fderiv ℂ ψ 0 a.1 = 0 from ha, map_zero]
      have hk : (⟨a.1, a.2, hb⟩ : K) = 0 := hbij.1 (h0'.trans (map_zero _).symm)
      exact Subtype.ext (congrArg (fun k : K => k.1) hk)
  let E := ((LinearEquiv.ofBijective D.toLinearMap ⟨hDinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun]; omega)).1 hDinj⟩)).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (fun a : A => ψ a.1) (E : A →L[ℂ] Fin e → ℂ) 0 := by
    have h : HasStrictFDerivAt ψ (fderiv ℂ ψ 0) (A.subtypeL 0) := by
      simpa using ((contDiffOn_of_differentiableOn hW hψ).contDiffAt
        (hW.mem_nhds h0)).hasStrictFDerivAt' hd0 (by simp)
    exact h.comp (0 : A) A.subtypeL.hasStrictFDerivAt
  let H := hstrict.toOpenPartialHomeomorph _
  obtain ⟨O, hO, hOH⟩ := isOpen_induced_iff.1 H.open_source
  refine ⟨W ∩ O, inter_subset_left, hW.inter hO, ⟨h0, ?_⟩, fun v hv w hw h => ?_, fun U hU => ?_⟩
  · have : (0 : A) ∈ H.source := hstrict.mem_toOpenPartialHomeomorph_source
    rw [← hOH] at this
    simpa using this
  · have h1 : (⟨v, hv.2⟩ : A) ∈ H.source := by rw [← hOH]; exact hv.1.2
    have h2 : (⟨w, hw.2⟩ : A) ∈ H.source := by rw [← hOH]; exact hw.1.2
    exact congrArg Subtype.val (H.injOn h1 h2 h)
  · have h1 : A.subtypeL ⁻¹' U ∈ 𝓝 (0 : A) :=
      A.subtypeL.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
    have h2 := image_mem_map (m := fun a : A => ψ a.1) h1
    rw [hstrict.map_nhds_eq_of_equiv] at h2
    simp only [ZeroMemClass.coe_zero, hψ0] at h2
    refine Filter.mem_of_superset h2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.1, ⟨ha, a.2⟩, rfl⟩

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Near the centre a point which the group fixes has, through the map of the hyperplane, only
one preimage, so a second map onto its preimages agrees with that map. -/
private theorem exists_nhd_apply_eq {cY : OrbifoldChart d Y} {cX : OrbifoldChart e X}
    {cZ : OrbifoldChart m Z} (f : X → Y) {q : Z → X} (hq : Continuous q)
    (hqc : q (cZ.toFun 0) = cX.toFun 0) {la lb : (Fin d → ℂ) →L[ℂ] ℂ}
    (hfix : ∀ γ v, la v = 0 → lb v = 0 → cY.act γ v = v) {W : Set (Fin d → ℂ)} (hW : IsOpen W)
    (h0 : 0 ∈ W) (hWs : W ⊆ cY.source) {ψ : (Fin d → ℂ) → Fin e → ℂ}
    (hψU : ∀ U ∈ 𝓝 (0 : Fin d → ℂ),
      ψ '' {v | v ∈ U ∧ la v = 0} ∈ 𝓝 0)
    (hψ : ∀ v ∈ W, la v = 0 → f (cX.toFun (ψ v)) = cY.toFun v)
    {φ : (Fin d → ℂ) → Fin m → ℂ} (hφ : DifferentiableOn ℂ φ W) (hφ0 : φ 0 = 0)
    (hφm : MapsTo φ W cZ.source)
    (hqφ : ∀ v ∈ W, la v = 0 → lb v = 0 → f (q (cZ.toFun (φ v))) = cY.toFun v) :
    ∃ V ⊆ W, IsOpen V ∧ 0 ∈ V ∧
      ∀ v ∈ V, la v = 0 → lb v = 0 → q (cZ.toFun (φ v)) = cX.toFun (ψ v) := by
  obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.1
    (inter_mem (cX.isOpen_source.mem_nhds cX.zero_mem) (hψU W (hW.mem_nhds h0)))
  have hTo : IsOpen (cX.toFun '' T) := cX.isOpen_image T (fun x hx => (hTsub hx).1) hT
  have hcont : ContinuousOn (fun v => q (cZ.toFun (φ v))) W :=
    hq.comp_continuousOn (cZ.continuousOn.comp hφ.continuousOn hφm)
  refine ⟨W ∩ (fun v => q (cZ.toFun (φ v))) ⁻¹' (cX.toFun '' T), inter_subset_left,
    hcont.isOpen_inter_preimage hW hTo, ⟨h0, 0, h0T, by simp only [hφ0, hqc]⟩, ?_⟩
  rintro v ⟨hv, t, ht, htv⟩ ha hb
  obtain ⟨u, ⟨hu, hua⟩, rfl⟩ := (hTsub ht).2
  obtain ⟨γ, hγ⟩ := (cY.eq_iff v (hWs hv) u (hWs hu)).1
    (((hqφ v hv ha hb).symm.trans (congrArg f htv.symm)).trans (hψ u hu hua))
  rw [hfix γ v ha hb] at hγ
  subst hγ
  exact htv.symm

variable {P : Type u} [TopologicalSpace P] {dX dP : ℕ}

/-- **A transversal point from two hyperplanes of a chart.** -/
theorem nonempty_transversalPoint_of_forms {dY : ℕ} (hdX : dX + 1 = dY) (hdP : dP + 1 = dY)
    (hdm : m + 2 = dY) {wX : X → ℕ} {chartX : X → OrbifoldChart dX X} {wY : Y → ℕ}
    {chartY : Y → OrbifoldChart dY Y} {wP : P → ℕ} {chartP : P → OrbifoldChart dP P} {wZ : Z → ℕ}
    {chartZ : Z → OrbifoldChart m Z} (f : C(X, Y)) (g : C(P, Y)) (q : C(Z, X)) (η : C(Z, P))
    {z : Z} {cY : OrbifoldChart dY Y} {cX : OrbifoldChart dX X} {cP : OrbifoldChart dP P}
    {cZ : OrbifoldChart m Z} (hY : cY.IsChartOf wY chartY) (hX : cX.IsChartOf wX chartX)
    (hP : cP.IsChartOf wP chartP) (hZ : cZ.IsChartOf wZ chartZ)
    (hcX : cX.toFun 0 = q z) (hcP : cP.toFun 0 = η z)
    (hcZ : cZ.toFun 0 = z) {la lb : (Fin dY → ℂ) →L[ℂ] ℂ}
    (hab : Surjective fun v => (la v, lb v))
    (hfix : ∀ γ v, la v = 0 → lb v = 0 → cY.act γ v = v)
    (hsup : ∀ γ, LinearMap.ker la.toLinearMap ⊔
      (LinearMap.ker lb.toLinearMap).map (cY.act γ).toLinearEquiv.toLinearMap = ⊤)
    {W : Set (Fin dY → ℂ)} (hW : IsOpen W)
    (h0 : 0 ∈ W) (hWs : W ⊆ cY.source) {toX : (Fin dY → ℂ) → Fin dX → ℂ}
    {toP : (Fin dY → ℂ) → Fin dP → ℂ} {toZ : (Fin dY → ℂ) → Fin m → ℂ}
    (dtX : DifferentiableOn ℂ toX W) (dtP : DifferentiableOn ℂ toP W)
    (dtZ : DifferentiableOn ℂ toZ W) (X0 : toX 0 = 0) (P0 : toP 0 = 0) (Z0 : toZ 0 = 0)
    (mX : MapsTo toX W cX.source) (mP : MapsTo toP W cP.source) (mZ : MapsTo toZ W cZ.source)
    (fX : ∀ v ∈ W, la v = 0 → f (cX.toFun (toX v)) = cY.toFun v)
    (gP : ∀ v ∈ W, lb v = 0 → g (cP.toFun (toP v)) = cY.toFun v)
    (fZ : ∀ v ∈ W, la v = 0 → lb v = 0 → f (q (cZ.toFun (toZ v))) = cY.toFun v)
    (gZ : ∀ v ∈ W, la v = 0 → lb v = 0 → g (η (cZ.toFun (toZ v))) = cY.toFun v)
    {bX : (Fin dX → ℂ) →L[ℂ] ℂ} {aP : (Fin dP → ℂ) →L[ℂ] ℂ}
    (zX : ∀ v ∈ W, la v = 0 → lb v = 0 → bX (toX v) = 0)
    (zP : ∀ v ∈ W, la v = 0 → lb v = 0 → aP (toP v) = 0)
    (derX : ∀ u, la u = 0 → bX (fderiv ℂ toX 0 u) = lb u)
    (derP : ∀ u, lb u = 0 → aP (fderiv ℂ toP 0 u) = la u)
    (heq : ∀ z', q z' = q z → η z' = η z → z' = z)
    (hcard : Nat.card cY.G * Nat.card cZ.G = Nat.card cX.G * Nat.card cP.G) :
    Nonempty (TransversalPoint wX chartX wY chartY wP chartP wZ chartZ f g q η z) := by
  have hba : Surjective fun v => (lb v, la v) := fun x =>
    (hab (x.2, x.1)).imp fun v hv => Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)
  -- equal images of fixed points come from one point
  have key : ∀ v ∈ W, la v = 0 → lb v = 0 → ∀ w ∈ W, cY.toFun v = cY.toFun w → v = w :=
    fun v hv ha hb w hw h => by
      obtain ⟨γ, rfl⟩ := (cY.eq_iff v (hWs hv) w (hWs hw)).1 h
      exact (hfix γ v ha hb).symm
  obtain ⟨NX, -, hNX, h0NX, iX, nX⟩ := exists_injOn_image_mem_nhds hab hdX hW h0 dtX X0 zX derX
    fun v hv w hw h => key v hv.1 hv.2.1 hv.2.2 w hw.1
      ((fX v hv.1 hv.2.1).symm.trans ((congrArg (fun x => f (cX.toFun x)) h).trans
        (fX w hw.1 hw.2.1)))
  obtain ⟨NP, -, hNP, h0NP, iP, nP⟩ := exists_injOn_image_mem_nhds hba hdP hW h0 dtP P0
    (fun v hv hb ha => zP v hv ha hb) derP
    fun v hv w hw h => key v hv.1 hv.2.2 hv.2.1 w hw.1
      ((gP v hv.1 hv.2.1).symm.trans ((congrArg (fun x => g (cP.toFun x)) h).trans
        (gP w hw.1 hw.2.1)))
  obtain ⟨VX, hVXW, hVX, h0VX, eX⟩ := exists_nhd_apply_eq f q.continuous
    (by rw [hcZ, hcX]) hfix hW h0 hWs nX fX dtZ Z0 mZ fZ
  obtain ⟨VP, -, hVP, h0VP, eP⟩ := exists_nhd_apply_eq g η.continuous
    (by rw [hcZ, hcP]) (fun γ v hb ha => hfix γ v ha hb) hW h0 hWs nP gP dtZ Z0 mZ
    fun v hv hb ha => gZ v hv ha hb
  have hN : VX ∩ VP ∩ (NX ∩ NP) ⊆ W := fun v hv => hVXW hv.1.1
  obtain ⟨va, hva⟩ := hab (1, 0)
  obtain ⟨vb, hvb⟩ := hab (0, 1)
  simp only [Prod.mk.injEq] at hva hvb
  have hfA : finrank ℂ (LinearMap.ker la.toLinearMap) + 1 = dY :=
    finrank_ker_form (v := va) (by simp [hva.1])
  have hfB : finrank ℂ (LinearMap.ker lb.toLinearMap) + 1 = dY :=
    finrank_ker_form (v := vb) (by simp [hvb.2])
  have hfI := finrank_ker_inf hab
  exact ⟨
    { cY := cY, cX := cX, cP := cP, cZ := cZ
      isChartOf_Y := hY, isChartOf_X := hX, isChartOf_P := hP, isChartOf_Z := hZ
      centre_X := hcX, centre_P := hcP, centre_Z := hcZ
      A := LinearMap.ker la.toLinearMap
      B := LinearMap.ker lb.toLinearMap
      finrank_A := by omega
      finrank_B := by omega
      finrank_inf := by omega
      sup_act := hsup
      act_eq_self := fun γ v hv => hfix γ v hv.1 hv.2
      nhd := VX ∩ VP ∩ (NX ∩ NP)
      isOpen_nhd := (hVX.inter hVP).inter (hNX.inter hNP)
      zero_mem := ⟨⟨h0VX, h0VP⟩, h0NX, h0NP⟩
      nhd_subset := hN.trans hWs
      toX := toX, toP := toP, toZ := toZ
      differentiableOn_toX := dtX.mono hN
      differentiableOn_toP := dtP.mono hN
      differentiableOn_toZ := dtZ.mono hN
      toX_zero := X0, toP_zero := P0, toZ_zero := Z0
      mapsTo_toX := mX.mono hN Subset.rfl
      mapsTo_toP := mP.mono hN Subset.rfl
      mapsTo_toZ := mZ.mono hN Subset.rfl
      injOn_toX := fun v hv w hw h => iX ⟨hv.1.2.1, hv.2⟩ ⟨hw.1.2.1, hw.2⟩ h
      injOn_toP := fun v hv w hw h => iP ⟨hv.1.2.2, hv.2⟩ ⟨hw.1.2.2, hw.2⟩ h
      injOn_toZ := fun v hv w hw h => key v (hN hv.1) hv.2.1 hv.2.2 w (hN hw.1)
        ((fZ v (hN hv.1) hv.2.1 hv.2.2).symm.trans
          ((congrArg (fun x => f (q (cZ.toFun x))) h).trans (fZ w (hN hw.1) hw.2.1 hw.2.2)))
      map_toX := fun v hv ha => fX v (hN hv) ha
      map_toP := fun v hv hb => gP v (hN hv) hb
      fst_toZ := fun v hv h => eX v hv.1.1 h.1 h.2
      snd_toZ := fun v hv h => eP v hv.1.2 h.2 h.1
      eq_of_eq := heq
      card_eq := hcard }⟩

end StableMappingClass.Recon
