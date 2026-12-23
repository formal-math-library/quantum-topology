/-
The splitting of a knot exterior along a level above the knot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelCollar
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelOff
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelTransport
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.SplitUnion
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Splitting

/-!
# The splitting along a level above a knot

A knot on a level of genus two that is a member of a basis below splits, seen from a higher level
of a band, the group of its exterior: the side below without the knot has the group `ℤ² ∗ ℤ` with
the small torus for lattice, the side above is free, and the level fills both.

## Main results

* `Manifold3.SeifertIsotopy.CoreCollar.exists_latticeEquiv`
* `Manifold3.SeifertIsotopy.CoreCollar.exists_splitGroups`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology FundamentalGroup Monoid
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A level of genus two is path connected. -/
theorem GenusTwoSides.isPathConnected {M : Type} [TopologicalSpace M] {h : M → ℝ} {t : ℝ}
    (hG : GenusTwoSides h t) : IsPathConnected {x | h x = t} := by
  have : LocallyPathConnectedSpace {x | h x = t} := hG.isOfType.locallyPathConnectedSpace
  have : ConnectedSpace {x | h x = t} := hG.isOfType.connectedSpace
  exact isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_iff_connectedSpace.2 inferInstance)

/-- Injectivity on fundamental groups passes along paths. -/
theorem injective_map_of_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {a b : X} (p : Path a b) (hf : Injective (FundamentalGroup.map f a)) :
    Injective (FundamentalGroup.map f b) := fun z z' e => by
  obtain ⟨z, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective z
  obtain ⟨z', rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective z'
  rw [map_fundamentalGroupMulEquivOfPath, map_fundamentalGroupMulEquivOfPath] at e
  rw [hf ((fundamentalGroupMulEquivOfPath (p.map f.continuous)).injective e)]

namespace CoreCollar

variable {M : Type} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ s : ℝ}
  (C : CoreCollar h Θ t δ s) {u : ℝ}

/-- The middle of the band as a loop of the level. -/
def coreLoop : C(Circle, {x | h x = s}) :=
  ⟨fun v => C.band (v, 0), C.isOpenEmbedding_band.continuous.comp (by fun_prop)⟩

theorem injective_coreLoop : Injective C.coreLoop := fun _ _ e =>
  congrArg Prod.fst (C.isOpenEmbedding_band.injective e)

theorem height_core {x : M} (hx : x ∈ C.core) : h x = s := by
  obtain ⟨v, rfl⟩ := hx
  exact (C.band (v, 0)).2

/-- The space off the circle is the side below without the knot. -/
def restHomeo (hu : s + C.η ≤ u) (hu' : u ≤ t + δ) :
    (C.collarBand hu hu').Rest ≃ₜ ↥({x | h x ≤ u} \ C.core) where
  toFun y := ⟨y.1.1, y.1.2, fun hc => y.2 ((C.circle_eq hu hu').symm.subset hc)⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, fun hc => y.2.2 ((C.circle_eq hu hu').subset hc)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable [T2Space M] [CompactSpace M]

omit [T2Space M] in
include C in
theorem compactSpace_level : CompactSpace {x | h x = s} :=
  isCompact_iff_compactSpace.1 (isClosed_eq C.continuous continuous_const).isCompact

/-- **The group below without the knot is `ℤ² ∗ ℤ`.** -/
theorem exists_latticeEquiv (hu : s + C.η ≤ u) (hu' : u ≤ t + δ)
    [PathConnectedSpace {x | h x ≤ u}]
    (hp : IsPrimitivePowerIn {x | h x ≤ u} (fun v => C.coreLoop v) 1) :
    ∃ Ψ : CoprodI CoprodI.LatticeFactor ≃*
        FundamentalGroup (C.collarBand hu hu').Rest (C.collarBand hu hu').restBase,
      ∀ x, Ψ (CoprodI.of (i := true) x) =
        FundamentalGroup.map (C.collarBand hu hu').boxMap boxBase (CollarBand.boxLattice x) := by
  have := C.compactSpace_level
  set D := C.collarBand hu hu'
  obtain ⟨ρ, hσ, e, he⟩ := hp
  let γ : C(Circle, {x | h x ≤ u}) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(D.Rest, {x | h x ≤ u})).comp
      (D.boxMap.comp CollarBand.boxLongitudeCircle)
  have hγ : ∀ z, (γ z : M) = C.band (z, 1) := fun z => by
    show Θ (collarHeight C.η (u - s) (1 : ℂ).im) (C.band (z, (1 : ℂ).re) : M) = _
    rw [Complex.one_im, Complex.one_re, collarHeight_of_le (by norm_num), mul_zero,
      C.flow.map_zero]
  obtain ⟨q, hq⟩ := (representsLoop_circleClass ρ).of_homotopic (γ' := γ) ⟨{
    toFun := fun x => ⟨C.band (x.2, (x.1 : ℝ)), (C.band _).2.le.trans (by linarith [C.η_pos])⟩
    continuous_toFun := (continuous_subtype_val.comp (C.isOpenEmbedding_band.continuous.comp
      (by fun_prop))).subtype_mk _
    map_zero_left := fun z => Subtype.ext ((hσ z).trans rfl).symm
    map_one_left := fun z => Subtype.ext (hγ z).symm }⟩
  refine D.exists_latticeEquiv ((fundamentalGroupMulEquivOfPath q).symm.trans e) ?_
  rw [zpow_one] at he
  rw [← CollarBand.map_boxLongitudeCircle]
  refine Eq.trans (congrArg e ((MulEquiv.symm_apply_eq _).2 ?_)) he
  refine ((congrArg _ (map_comp_apply D.boxMap CollarBand.boxLongitudeCircle 1 _).symm).trans
    (map_comp_apply _ (D.boxMap.comp CollarBand.boxLongitudeCircle) 1 _).symm).trans hq.symm

omit [T2Space M] [CompactSpace M] in
include C in
theorem pathConnectedSpace_lower [PathConnectedSpace M]
    (hS : IsPathConnected {x | h x = u}) : PathConnectedSpace {x | h x ≤ u} := by
  have h1 := isPathConnected_superlevel (M := M) (h := fun x => -h x) (u := -u) C.continuous.neg
    (by rwa [show {x | -h x = -u} = {x | h x = u} from Set.ext fun x => neg_inj])
  rw [show {x | -u ≤ -h x} = {x | h x ≤ u} from Set.ext fun x => by simp] at h1
  exact isPathConnected_iff_pathConnectedSpace.1 h1

/-- **The splitting along the level.** -/
theorem exists_splitGroups [PathConnectedSpace M] (hu : s + C.η ≤ u) (hu' : u < t + δ)
    (hG : GenusTwoSides h s)
    (hp : IsPrimitivePowerIn {x | h x ≤ s} (fun v => C.coreLoop v) 1)
    (hper : ∀ a, Injective (FundamentalGroup.map
      (offCore C.isOpenEmbedding_tube C.image_tube_core.symm) a))
    (htf : ∀ (x : ↥C.coreᶜ) (g : FundamentalGroup ↥C.coreᶜ x) (n : ℤ), n ≠ 0 → g ^ n = 1 → g = 1)
    (hab : ∀ x : ↥C.coreᶜ, ∃ g g' : FundamentalGroup ↥C.coreᶜ x, ¬Commute g g')
    {U : Set M} {A : ℂ × ℝ → M} (hA : IsCablingAnnulus C.core U A) :
    ∃ D : SplitGroups {x | h x = u} ({x | h x ≤ u} \ C.core) {x | u ≤ h x}
        (fun ζ => A ((ζ : ℂ), 0)),
      ∃ e : FundamentalGroup {x | u ≤ h x} ⟨D.base, D.base.2.ge⟩ ≃* FreeGroup (Fin 2),
        D.fF = e.toMonoidHom.comp (FundamentalGroup.map
          (ContinuousMap.inclusion (fun y (hy : h y = u) => hy.ge)) D.base) := by
  have := C.compactSpace_level
  have huI : u ∈ Icc (t - δ) (t + δ) := ⟨by linarith [C.lower_le, C.η_pos], hu'.le⟩
  have hsu : s < u := by linarith [C.η_pos]
  have hGu := hG.shift C.continuous C.flow C.mem_Icc huI
  have hpu : IsPrimitivePowerIn {x | h x ≤ u} (fun v => C.coreLoop v) 1 :=
    hp.shift C.continuous C.flow C.mem_Icc huI hsu.le
  have := C.pathConnectedSpace_lower hGu.isPathConnected
  set D := C.collarBand hu hu'.le
  obtain ⟨Ψ, hΨ⟩ := C.exists_latticeEquiv hu hu'.le hpu
  have hcore : ∀ x ∈ C.core, h x < u := fun x hx => (C.height_core hx).trans_lt hsu
  -- the level, the two sides and the exterior
  let Lo : Set M := {x | h x ≤ u} \ C.core
  let T : C({x | h x = u}, ↥Lo) := ContinuousMap.inclusion
    fun y (hy : h y = u) => ⟨hy.le, fun hk => (hcore y hk).ne hy⟩
  let J : C({x | h x = u}, {x | u ≤ h x}) := ContinuousMap.inclusion fun y (hy : h y = u) => hy.ge
  let lo : C(↥Lo, ↥C.coreᶜ) := ContinuousMap.inclusion fun y hy => hy.2
  let hi : C({x | u ≤ h x}, ↥C.coreᶜ) :=
    ContinuousMap.inclusion fun y hy hk => (hcore y hk).not_ge hy
  let E : D.Rest ≃ₜ ↥Lo := C.restHomeo hu hu'.le
  let φ : C({x | h x = s}, {x | h x = u}) := levelHomeo C.flow C.mem_Icc huI
  have htop : (E : C(D.Rest, ↥Lo)).comp D.top = T.comp φ := ContinuousMap.ext fun p =>
    Subtype.ext (by
      show Θ (collarHeight C.η (u - s) 1) (p : M) = Θ (u - s) p
      rw [collarHeight_one])
  -- the level fills the side below
  obtain ⟨hc, hoff⟩ := surjective_map_off_of_isPrimitivePowerIn hG C.coreLoop
    C.injective_coreLoop hp
  let j : C({x | h x ≤ s}, {x | h x ≤ u}) :=
    ContinuousMap.inclusion fun y (hy : h y ≤ s) => hy.trans hsu.le
  let ι : C(↥(D.core)ᶜ, {x | h x ≤ s}) :=
    (ContinuousMap.inclusion fun x (hx : h x = s) => hx.le :
      C({x | h x = s}, {x | h x ≤ s})).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hgen : Surjective (FundamentalGroup.map (D.belowIncl.comp D.topRim) D.topBase) := by
    have hmem : ∀ x : I × ↥(D.core)ᶜ, h (Θ ((x.1 : ℝ) * (u - s)) (x.2.1 : M)) ≤ u := fun x => by
      have h0 := x.1.2.1
      have h1 := x.1.2.2
      rw [C.height_push x.2.1.2 (by nlinarith [C.η_pos]) (by nlinarith)]
      nlinarith
    let H : (j.comp ι).Homotopy (D.belowIncl.comp D.topRim) :=
      { toFun := fun x => ⟨Θ ((x.1 : ℝ) * (u - s)) (x.2.1 : M), hmem x⟩
        continuous_toFun := (C.flow.continuous.comp (Continuous.prodMk (by fun_prop)
          (by fun_prop))).subtype_mk _
        map_zero_left := fun p => Subtype.ext (by simp [C.flow.map_zero]; rfl)
        map_one_left := fun p => Subtype.ext (by
          show Θ (((1 : I) : ℝ) * (u - s)) (p.1 : M) = Θ (collarHeight C.η (u - s) 1) (p.1 : M)
          rw [collarHeight_one, Icc.coe_one, one_mul]) }
    intro z
    obtain ⟨z', hz'⟩ := (bijective_map_lower C.continuous C.flow C.mem_Icc huI hsu.le
      (ι D.topBase)).2 ((fundamentalGroupMulEquivOfPath (H.evalAt D.topBase)).symm z)
    obtain ⟨w, hw⟩ := hoff D.topBase z'
    refine ⟨w, (map_eq_mulEquivOfPath_evalAt H D.topBase w).trans ?_⟩
    refine (congrArg _ (((map_comp_apply j ι D.topBase w).trans
      (congrArg (FundamentalGroup.map j _) hw)).trans hz')).trans ?_
    exact MulEquiv.apply_symm_apply _ _
  let base : {x | h x = u} := φ D.topBase
  have hfill : Surjective (FundamentalGroup.map T base) := by
    have h1 : Surjective (FundamentalGroup.map ((E : C(D.Rest, ↥Lo)).comp D.top) D.topBase) :=
      fun z => by
      obtain ⟨z', rfl⟩ := (map_homeomorph_bijective E (D.top D.topBase)).2 z
      obtain ⟨w, rfl⟩ := D.surjective_map_top hc hgen z'
      exact ⟨w, map_comp_apply _ _ _ w⟩
    rw [htop] at h1
    exact Surjective.of_comp (g := FundamentalGroup.map φ D.topBase.1)
      (fun z => (h1 z).imp fun w hw => (map_comp_apply T φ D.topBase.1 w).symm.trans hw)
  have : PathConnectedSpace D.Rest := pathConnectedSpace_iff_univ.2 <| by
    rw [← D.below_union_beside]
    exact D.isPathConnected_below.union D.isPathConnected_beside
      D.isPathConnected_below_inter_beside.nonempty
  have : PathConnectedSpace ↥Lo := E.surjective.pathConnectedSpace E.continuous
  have : PathConnectedSpace {x | h x = u} :=
    isPathConnected_iff_pathConnectedSpace.1 hGu.isPathConnected
  have hgF := surjective_map_upper_compl C.continuous C.flow
    ⟨by linarith [C.lower_le, C.η_pos], hu'⟩ hcore hGu.isPathConnected
    (isPathConnected_iff_pathConnectedSpace.2 ‹PathConnectedSpace ↥Lo›)
    (fun x => SkeinStructure.surjective_map_of_path T (PathConnectedSpace.somePath base x) hfill)
    base
  -- the two free products
  let v : Path (E D.restBase) (T base) := PathConnectedSpace.somePath _ _
  let Ψ' : CoprodI CoprodI.LatticeFactor ≃* FundamentalGroup ↥Lo (T base) :=
    (Ψ.trans (MulEquiv.ofBijective _ (map_homeomorph_bijective E D.restBase))).trans
      (fundamentalGroupMulEquivOfPath v)
  obtain ⟨eF⟩ := hGu.free_hi ⟨base, base.2.ge⟩
  -- the small torus injects
  let m : C(puncturedBox, ↥C.coreᶜ) := lo.comp ((E : C(D.Rest, ↥Lo)).comp D.boxMap)
  let sh : C(puncturedTorus, puncturedBox) := shrinkPuncturedBox
  have hmsh : m.comp sh = offCore C.isOpenEmbedding_tube C.image_tube_core.symm :=
    ContinuousMap.ext fun a => Subtype.ext (C.box_shrinkBox hu hu'.le a.1)
  have hminj : Injective (FundamentalGroup.map m boxBase) := by
    let a₀ : puncturedTorus := torusMap (1, 1)
    have h1 : Injective (FundamentalGroup.map m (sh a₀)) := fun z z' e => by
      obtain ⟨w, rfl⟩ := surjective_map_shrinkPuncturedBox a₀ z
      obtain ⟨w', rfl⟩ := surjective_map_shrinkPuncturedBox a₀ z'
      have e' := ((map_comp_apply m sh a₀ w).trans e).trans (map_comp_apply m sh a₀ w').symm
      have hi' : Injective (FundamentalGroup.map (m.comp sh) a₀) := by rw [hmsh]; exact hper a₀
      rw [hi' e']
    have : PathConnectedSpace puncturedBox :=
      isPathConnected_iff_pathConnectedSpace.1 isPathConnected_puncturedBox
    obtain ⟨p⟩ := PathConnectedSpace.joined (sh a₀) boxBase
    exact injective_map_of_path m p h1
  refine ⟨{
    isOfType := hGu.isOfType
    base := base
    G := FundamentalGroup ↥C.coreᶜ (lo (T base))
    fC := Ψ'.symm.toMonoidHom.comp (FundamentalGroup.map T base)
    fF := eF.toMonoidHom.comp (FundamentalGroup.map J base)
    gC := (FundamentalGroup.map lo (T base)).comp Ψ'.toMonoidHom
    gF := (FundamentalGroup.map hi ⟨base, base.2.ge⟩).comp eF.symm.toMonoidHom
    surjective_fC := Ψ'.symm.surjective.comp hfill
    surjective_fF := eF.surjective.comp (hGu.surjective_hi base)
    surjective_gF := hgF.comp eF.symm.surjective
    comm := MonoidHom.ext fun g => by
      exact (((congrArg (FundamentalGroup.map lo _) (Ψ'.apply_symm_apply _)).trans
        (map_comp_apply lo T base g).symm).trans (map_comp_apply hi J base g)).trans
          (congrArg (FundamentalGroup.map hi _) (eF.symm_apply_apply _)).symm
    injective_lattice := fun x y e => by
      have hval : ∀ x, FundamentalGroup.map lo (T base) (Ψ' (CoprodI.of (i := true) x)) =
          fundamentalGroupMulEquivOfPath (v.map lo.continuous)
            (FundamentalGroup.map m boxBase (CollarBand.boxLattice x)) := fun x => by
        show FundamentalGroup.map lo (T base) (fundamentalGroupMulEquivOfPath v
          (FundamentalGroup.map (E : C(D.Rest, ↥Lo)) D.restBase (Ψ (CoprodI.of x)))) = _
        refine (map_fundamentalGroupMulEquivOfPath lo v _).trans (congrArg _ ?_)
        rw [hΨ]
        exact ((map_comp_apply lo _ D.restBase _).symm.trans
          (map_comp_apply (lo.comp (E : C(D.Rest, ↥Lo))) D.boxMap boxBase _).symm)
      refine CollarBand.boxLattice.injective (hminj
        ((fundamentalGroupMulEquivOfPath (v.map lo.continuous)).injective ?_))
      rw [← hval, ← hval]
      exact e
    torsionFree := htf _
    not_comm := hab _
    null_lo := fun γ g hg hn => Ψ'.symm.map_eq_one_iff.2
      ((hg.map T).eq_one_iff_nullhomotopic.2 (hn (T.comp γ) fun _ => rfl))
    null_hi := fun γ g hg hn => eF.map_eq_one_iff.2
      ((hg.map J).eq_one_iff_nullhomotopic.2 (hn (J.comp γ) fun _ => rfl))
    core := fun γ g hg ⟨σ₀, σ₁, h0, h1, hhom⟩ => by
      obtain rfl : σ₁ = T.comp γ := ContinuousMap.ext fun ζ => Subtype.ext (h1 ζ)
      have heq : FundamentalGroup.map hi ⟨base, base.2.ge⟩
          (eF.symm (eF (FundamentalGroup.map J base g))) =
            FundamentalGroup.map (hi.comp J) base g :=
        (congrArg (FundamentalGroup.map hi _) (eF.symm_apply_apply _)).trans
          (map_comp_apply hi J base g).symm
      have hrep : RepresentsLoop (FundamentalGroup.map (hi.comp J) base g) (lo.comp σ₀) :=
        (hg.map (hi.comp J)).of_homotopic ((ContinuousMap.Homotopic.refl lo).comp hhom.symm)
      obtain ⟨hne, hcen⟩ := (ne_one_and_central_iff hrep).1 (hA.central (lo.comp σ₀) h0)
      exact ⟨fun e => hne (heq.symm.trans e), heq.symm ▸ hcen⟩ }, eF, rfl⟩

end CoreCollar

end Manifold3.SeifertIsotopy

end
