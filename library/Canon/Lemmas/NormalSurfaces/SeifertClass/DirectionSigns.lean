/-
The loops of the base which keep the direction of the fibres.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold.Orientation.PlanarChartLocalSign
import Canon.Lemmas.Manifold3.SeifertFibred.PositiveTransition
import Canon.Lemmas.NormalSurfaces.SeifertClass.SectionGroup
import Canon.Lemmas.Topology.PlanarSignConstant

/-!
# Loops which keep the direction of the fibres

A class keeps the direction when a loop representing it lifts closed to the directions.  In an
oriented manifold a sign for the discs of an open part of the base, which changes with the local
sign, selects the positive direction over that part, so its loops keep the direction.  Such signs
are given by one chart and by an orientation of the base.

## Main results

* `NormalSurfaces.SeifertClass.IsRoundSection.keepsDirection_iff_lift`: the criterion.
* `NormalSurfaces.SeifertClass.IsRoundSection.exists_directionSection`: the positive direction.
* `NormalSurfaces.SeifertClass.IsRoundSection.keepsDirection_of_chart`,
  `NormalSurfaces.SeifertClass.IsRoundSection.keepsDirection_of_orientation`: loops which keep.
-/

open Set Filter Topology Manifold3 FundamentalGroup Module
open scoped Manifold unitInterval

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} {T : Set (ℂ × Circle → M)}
  {R : Set (Quotient S.fibres)} {s : Quotient S.fibres → M}

namespace IsRoundSection

variable (hs : IsRoundSection S T R s) {x₀ : directions S T R s}
include hs

/-- A fibre has two directions. -/
theorem eq_or_eq {x y z : directions S T R s} (hxy : x ≠ y)
    (hy : directionMap y = directionMap x) (hz : directionMap z = directionMap x) :
    z = x ∨ z = y := by
  obtain ⟨ψ, j, hψ, hj⟩ := hs.exists_disc (directionMap x).2
  obtain ⟨k, hk⟩ := hs.exists_eq_turnBy hψ hj.symm
  obtain ⟨l, hl⟩ := hs.exists_eq_turnBy hψ ((congrArg Subtype.val hy).trans hj.symm)
  obtain ⟨m, hm⟩ := hs.exists_eq_turnBy hψ ((congrArg Subtype.val hz).trans hj.symm)
  have hkl : k ≠ l := fun e => hxy (Subtype.ext (hk.trans ((e ▸ hl).symm)))
  rcases eq_or_ne m k with e | e
  · exact Or.inl (Subtype.ext (hm.trans (e ▸ hk.symm)))
  · have e' : m = l := by cases k <;> cases l <;> cases m <;> simp_all
    exact Or.inr (Subtype.ext (hm.trans (e' ▸ hl.symm)))

/-- **The criterion**: a class keeps the direction exactly when one lift of a loop which represents
it is closed. -/
theorem keepsDirection_iff_lift {g : FundamentalGroup R (directionMap x₀)} {c : C(Circle, R)}
    (hg : RepresentsLoop g c) (Γ : C(I, directions S T R s))
    (hΓ : ∀ t : I, directionMap (Γ t) = c (Circle.exp (2 * Real.pi * t))) :
    KeepsDirection hs x₀ g ↔ Γ 1 = Γ 0 := by
  have covp := hs.isCoveringMap_directionMap
  obtain ⟨q, hq⟩ := hg
  set y := covp.monodromy (Path.Homotopic.Quotient.mk q) ⟨x₀, rfl⟩
  set F := covp.monodromy (Path.Homotopic.Quotient.mk (circleLoop c))
  have h0 : directionMap (Γ 0) = c 1 := (hΓ 0).trans (by simp)
  have h1 : directionMap (Γ 1) = c 1 := (hΓ 1).trans (by simp)
  have hF : F ⟨Γ 0, h0⟩ = ⟨Γ 1, h1⟩ := by
    refine covp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk ⟨Γ, rfl, rfl⟩) ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hΓ))
  have hy : F y = covp.monodromy (Path.Homotopic.Quotient.mk q)
      (covp.monodromy (toPath g) ⟨x₀, rfl⟩) := by
    have h : Path.Homotopic.Quotient.mk (circleLoop c) =
        (Path.Homotopic.Quotient.mk q).symm.trans
          ((toPath g).trans (Path.Homotopic.Quotient.mk q)) := by
      have := hq.symm
      rwa [fundamentalGroupMulEquivOfPath_eq_comp] at this
    have hid : covp.monodromy (Path.Homotopic.Quotient.mk q).symm y = ⟨x₀, rfl⟩ := by
      rw [← covp.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, covp.monodromy_refl]
      rfl
    show covp.monodromy _ y = _
    rw [h, covp.monodromy_trans_apply, covp.monodromy_trans_apply, hid]
  have hiff : KeepsDirection hs x₀ g ↔ F y = y := by
    rw [hy]
    refine ⟨fun h => congrArg _ (Subtype.ext h), fun h => congrArg Subtype.val
      ((covp.monodromy_bijective _).1 h)⟩
  have hFi : Function.Injective F := (covp.monodromy_bijective _).1
  rw [hiff]
  by_cases hne : (⟨Γ 0, h0⟩ : directionMap ⁻¹' {c 1}) = y
  · rw [← hne, hF]
    exact Subtype.ext_iff
  · have htwo : ∀ z : directionMap ⁻¹' {c 1}, z = ⟨Γ 0, h0⟩ ∨ z = y := fun z =>
      (hs.eq_or_eq (fun e => hne (Subtype.ext e)) (y.2.trans h0.symm) (z.2.trans h0.symm)).imp
        Subtype.ext Subtype.ext
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases htwo (F ⟨Γ 0, h0⟩) with e | e
      · exact congrArg Subtype.val (hF.symm.trans e)
      · exact absurd (hFi (e.trans h.symm)) hne
    · have e0 : F ⟨Γ 0, h0⟩ = ⟨Γ 0, h0⟩ := hF.trans (Subtype.ext h)
      rcases htwo (F y) with e | e
      · exact absurd (hFi (e0.trans e.symm)) hne
      · exact e

/-- A loop with a lift keeps the direction. -/
theorem keepsDirection_of_lift {g : FundamentalGroup R (directionMap x₀)} {c : C(Circle, R)}
    (hg : RepresentsLoop g c) (Γ : C(Circle, directions S T R s))
    (hΓ : ∀ z, directionMap (Γ z) = c z) : KeepsDirection hs x₀ g :=
  (hs.keepsDirection_iff_lift hg ⟨fun t => Γ (Circle.exp (2 * Real.pi * t)), by fun_prop⟩
    fun t => hΓ _).2 (by simp)

/-- Over a set with a section of the directions every class keeps the direction. -/
theorem keepsDirection_of_section (σd : C(R, directions S T R s))
    (hσd : ∀ b, directionMap (σd b) = b) (g : FundamentalGroup R (directionMap x₀)) :
    KeepsDirection hs x₀ g := by
  have covp := hs.isCoveringMap_directionMap
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
  set F := covp.monodromy (Path.Homotopic.Quotient.mk γ)
  let y : directionMap ⁻¹' {directionMap x₀} := ⟨σd (directionMap x₀), hσd _⟩
  have hy : F y = y := by
    refine covp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk (γ.map σd.continuous)) ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hσd _))
  by_cases hx : (⟨x₀, rfl⟩ : directionMap ⁻¹' {directionMap x₀}) = y
  · exact congrArg Subtype.val ((congrArg F hx).trans (hy.trans hx.symm))
  · rcases hs.eq_or_eq (fun e => hx (Subtype.ext e.symm)) y.2.symm
      ((F ⟨x₀, rfl⟩).2.trans y.2.symm) with e | e
    · exact absurd ((covp.monodromy_bijective _).1 ((Subtype.ext e).trans hy.symm)) hx
    · exact e

/-- The same data over a smaller open set. -/
theorem mono {U : Set (Quotient S.fibres)} (hU : IsOpen U) (hUR : U ⊆ R) :
    IsRoundSection S T U s :=
  ⟨hs.isTube, hs.cover, hs.change, hU, hUR.trans hs.subset, hs.continuousOn.mono hUR,
    fun b hb => hs.fibreMk_eq b (hUR hb)⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  (o : Manifold.Orientation (𝓡 3) M)

/-- Every point of an open part is the centre of a positive normal disc in it. -/
theorem exists_positive_disc {U : Set (Quotient S.fibres)} (hU : IsOpen U) (hUR : U ⊆ R)
    {b : Quotient S.fibres} (hb : b ∈ U) :
    ∃ ψ j, S.IsNormalDisc T R s ψ j ∧ (∀ a, IsPositiveAt o ψ a) ∧ range j ⊆ U ∧ j 0 = b := by
  obtain ⟨ψ, j, hψ, hj⟩ := (hs.mono hU hUR).exists_disc hb
  have hψ' : S.IsNormalDisc T R s ψ j :=
    { hψ with subset := hψ.subset.trans hUR }
  rcases forall_isPositiveAt_or_invTorus o hψ.isTube.isOpenEmbedding with h | h
  · exact ⟨ψ, j, hψ', h, hψ.subset, hj⟩
  · exact ⟨_, j, hψ'.flip, h, hψ.subset, hj⟩

include o in
open Classical in
/-- **The positive direction**: a sign of the discs which changes with the local sign gives one
direction over each fibre. -/
theorem exists_directionSection {U : Set (Quotient S.fibres)} (hU : IsOpen U) (hUR : U ⊆ R)
    (d : (ℂ → Quotient S.fibres) → ℂ → ℝ) (hd : ∀ j v, d j v = 1 ∨ d j v = -1)
    (hloc : ∀ j, IsOpenEmbedding j → range j ⊆ U → ∀ v, ∀ᶠ w in 𝓝 v, d j w = d j v)
    (hcomp : ∀ i j G W v, IsOpenEmbedding i → range i ⊆ U → IsOpenEmbedding j → range j ⊆ U →
      IsOpen W → v ∈ W → ContinuousOn G W → InjOn G W → (∀ w ∈ W, i (G w) = j w) →
        d j v = d i (G v) * Complex.localSign G v) :
    ∃ σd : C(U, directions S T R s), ∀ b, (directionMap (σd b) : Quotient S.fibres) = b := by
  choose ψ j hψ hpos hjU hj0 using fun b : U => hs.exists_positive_disc o hU hUR b.2
  let f : U → directions S T R s := fun b =>
    ⟨_, turnBy_mem_directions (hψ b) 0 (decide (d (j b) 0 = 1))⟩
  -- the direction read in any positive disc
  have key : ∀ χ i, S.IsNormalDisc T R s χ i → (∀ a, IsPositiveAt o χ a) → range i ⊆ U →
      ∀ v (b : U), (b : Quotient S.fibres) = i v →
        (f b : M) = χ (v, turnBy (decide (d i v = 1)) quarter) := by
    intro χ i hχ hχp hiU v b hb
    show ψ b (0, turnBy (decide (d (j b) 0 = 1)) quarter) = _
    let e := (hψ b).isOpenEmbedding.toOpenPartialHomeomorph (j b)
    let G : ℂ → ℂ := fun w => e.symm (i w)
    let W : Set ℂ := i ⁻¹' range (j b)
    have hW : IsOpen W := (hψ b).isOpenEmbedding.isOpen_range.preimage hχ.isOpenEmbedding.continuous
    have hvW : v ∈ W := ⟨0, (hj0 b).trans hb⟩
    have hGW : ∀ w ∈ W, j b (G w) = i w := fun w ⟨z, hz⟩ => by
      rw [show G w = z by
        show e.symm (i w) = z
        rw [← hz]
        exact (hψ b).isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hz
    have hGi : InjOn G W := fun w hw w' hw' h =>
      hχ.isOpenEmbedding.injective (by rw [← hGW w hw, h, hGW w' hw'])
    have hGc : ContinuousOn G W := fun w hw => ((e.symm.continuousAt (by
      simpa [e, W] using hw)).comp hχ.isOpenEmbedding.continuous.continuousAt).continuousWithinAt
    have hG0 : G v = 0 := (hψ b).isOpenEmbedding.injective
      ((hGW v hvW).trans (hb.symm.trans (hj0 b).symm))
    have hdd : d i v = d (j b) 0 * Complex.localSign G v :=
      hG0 ▸ hcomp (j b) i G W v (hψ b).isOpenEmbedding (hjU b) hχ.isOpenEmbedding hiU hW hvW hGc
        hGi hGW
    obtain ⟨ε, hε, hu⟩ := hχ.exists_sign (hψ b) hs.change (w := G v) (hGW v hvW).symm
    have hsign := hχ.isTube.sign_transition (hψ b).isTube (hχp (v, 1)) (hpos b (G v, 1)) hW hvW hGc
      (fun w hw => by rw [(hψ b).fibreMk_eq, hχ.fibreMk_eq]; exact hGW w hw)
      (g := ⟨fun u => u ^ ε, continuous_zpow ε⟩) hu
    rw [Circle.degree_zpow] at hsign
    rw [hG0] at hu
    rcases hε with rfl | rfl
    · have h1 : Complex.localSign G v = 1 := by
        rw [Complex.localSign, if_pos (hsign.resolve_right fun h => absurd h.1 (by norm_num)).2]
      rw [h1, mul_one] at hdd
      simpa [hdd] using hu (turnBy (decide (d (j b) 0 = 1)) quarter)
    · have h1 : Complex.localSign G v = -1 := by
        rw [Complex.localSign, if_neg fun h => Complex.not_isOrientationPreservingAt_conj h
          (hsign.resolve_left fun h => absurd h.1 (by norm_num)).2]
      rw [h1, mul_neg, mul_one] at hdd
      have h2 := hu (turnBy (decide (d i v = 1)) quarter)
      rw [← h2]
      rcases hd (j b) 0 with h | h <;> norm_num [hdd, h, turnBy]
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun b => ?_⟩, fun b =>
    ((hψ b).fibreMk_eq _).trans (hj0 b)⟩
  let e := (hψ b).isOpenEmbedding.toOpenPartialHomeomorph (j b)
  have he0 : e.symm b.1 = 0 := by
    rw [← hj0 b]
    exact (hψ b).isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hec : ContinuousAt (fun b' : U => e.symm b'.1) b :=
    (e.symm.continuousAt (by simpa [e] using ⟨0, hj0 b⟩)).comp continuous_subtype_val.continuousAt
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  have hev : ∀ᶠ b' : U in 𝓝 b, (b' : Quotient S.fibres) ∈ range (j b) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hψ b).isOpenEmbedding.isOpen_range.mem_nhds ⟨0, hj0 b⟩)
  have hev' : ∀ᶠ b' : U in 𝓝 b, d (j b) (e.symm b'.1) = d (j b) 0 :=
    (by simpa only [ContinuousAt, he0] using hec : Tendsto _ _ (𝓝 (0 : ℂ))).eventually
      (hloc (j b) (hψ b).isOpenEmbedding (hjU b) 0)
  refine ContinuousAt.congr ((hψ b).isTube.isOpenEmbedding.continuous.continuousAt.comp
    (hec.prodMk (continuousAt_const (y := turnBy (decide (d (j b) 0 = 1)) quarter)))) ?_
  filter_upwards [hev, hev'] with b' hb' hd'
  show ψ b (e.symm b'.1, _) = (f b' : M)
  rw [key (ψ b) (j b) (hψ b) (hpos b) (hjU b) (e.symm b'.1) b'
    (by obtain ⟨w, hw⟩ := hb'
        rw [← hw]
        exact congrArg (j b) (hψ b).isOpenEmbedding.toOpenPartialHomeomorph_left_inv.symm), hd']

include o in
/-- The loops of a part with a sign of its discs keep the direction. -/
theorem keepsDirection_of_sign {U : Set (Quotient S.fibres)} (hU : IsOpen U) (hUR : U ⊆ R)
    (d : (ℂ → Quotient S.fibres) → ℂ → ℝ) (hd : ∀ j v, d j v = 1 ∨ d j v = -1)
    (hloc : ∀ j, IsOpenEmbedding j → range j ⊆ U → ∀ v, ∀ᶠ w in 𝓝 v, d j w = d j v)
    (hcomp : ∀ i j G W v, IsOpenEmbedding i → range i ⊆ U → IsOpenEmbedding j → range j ⊆ U →
      IsOpen W → v ∈ W → ContinuousOn G W → InjOn G W → (∀ w ∈ W, i (G w) = j w) →
        d j v = d i (G v) * Complex.localSign G v)
    {g : FundamentalGroup R (directionMap x₀)} {c : C(Circle, R)} (hg : RepresentsLoop g c)
    (hc : ∀ z, (c z : Quotient S.fibres) ∈ U) : KeepsDirection hs x₀ g := by
  obtain ⟨σd, hσd⟩ := hs.exists_directionSection o hU hUR d hd hloc hcomp
  exact hs.keepsDirection_of_lift hg (σd.comp ⟨fun z => ⟨(c z).1, hc z⟩, by fun_prop⟩)
    fun z => Subtype.ext (hσd _)

include o in
/-- Loops in one chart keep the direction. -/
theorem keepsDirection_of_chart {D : ℂ → Quotient S.fibres} (hD : IsOpenEmbedding D)
    {g : FundamentalGroup R (directionMap x₀)} {c : C(Circle, R)} (hg : RepresentsLoop g c)
    (hc : ∀ z, (c z : Quotient S.fibres) ∈ range D) : KeepsDirection hs x₀ g := by
  let E := hD.toOpenPartialHomeomorph D
  have hE : ∀ {j : ℂ → Quotient S.fibres}, IsOpenEmbedding j → range j ⊆ range D ∩ R →
      Continuous (fun v => E.symm (j v)) ∧ Function.Injective fun v => E.symm (j v) := by
    intro j hj hjU
    have ht : ∀ v, j v ∈ E.symm.source := fun v => by simpa [E] using (hjU (mem_range_self v)).1
    exact ⟨continuous_iff_continuousAt.2 fun v =>
      (E.symm.continuousAt (ht v)).comp hj.continuous.continuousAt,
      fun v w h => hj.injective (E.symm.injOn (ht v) (ht w) h)⟩
  refine hs.keepsDirection_of_sign o (hD.isOpen_range.inter hs.isOpen) inter_subset_right
    (fun j v => Complex.localSign (fun w => E.symm (j w)) v)
    (fun j v => Complex.localSign_eq_one_or _ v)
    (fun j hj hjU v => Complex.eventually_localSign_eq isOpen_univ (hE hj hjU).1.continuousOn
      (hE hj hjU).2.injOn (mem_univ v))
    (fun i j G W v hi hiU hj hjU hW hv hGc hGi hG => ?_) hg fun z => ⟨hc z, (c z).2⟩
  rw [← Complex.localSign_comp hW hGc hGi isOpen_univ (hE hi hiU).1.continuousOn
    (hE hi hiU).2.injOn hv (mem_univ _)]
  exact Complex.localSign_congr (eventually_of_mem (hW.mem_nhds hv) fun w hw => by
    simp [Function.comp_apply, hG w hw])

include o in
open Manifold in
/-- **An orientation of the base makes every class keep the direction.** -/
theorem keepsDirection_of_orientation {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) 1 X]
    (oX : Manifold.Orientation (𝓡 2) X) {f : Quotient S.fibres → X} (hf : IsOpenEmbedding f)
    (g : FundamentalGroup R (directionMap x₀)) : KeepsDirection hs x₀ g := by
  let ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := oX.toFun (f (directionMap x₀))
  have hmem : ∀ x : X, x ∈ (planarChart (𝓡 2) x).source := fun x =>
    mem_planarChart_source.2 ⟨mem_chart_source _ x, BoundarylessManifold.isInteriorPoint⟩
  have hread : ∀ {F : ℂ → X}, IsOpenEmbedding F → ∀ x : X,
      IsOpen (F ⁻¹' (planarChart (𝓡 2) x).source) ∧
      ContinuousOn (planarChart (𝓡 2) x ∘ F) (F ⁻¹' (planarChart (𝓡 2) x).source) ∧
      InjOn (planarChart (𝓡 2) x ∘ F) (F ⁻¹' (planarChart (𝓡 2) x).source) := fun hF x =>
    ⟨(planarChart (𝓡 2) x).open_source.preimage hF.continuous,
      (planarChart (𝓡 2) x).continuousOn.comp hF.continuous.continuousOn fun _ h => h,
      fun v hv w hw h => hF.injective ((planarChart (𝓡 2) x).injOn hv hw h)⟩
  refine (hs.exists_directionSection o hs.isOpen Subset.rfl
    (fun j v => Complex.localSign (planarChart (𝓡 2) (f (j v)) ∘ fun w => f (j w)) v *
      oX.sign ω (f (j v)))
    (fun j v => sign_unit_mul (Complex.localSign_eq_one_or _ v) (oX.sign_eq_one_or ω _))
    (fun j hj _ v => ?_) (fun i j G W v hi _ hj _ hW hv hGc hGi hG => ?_)).elim
      fun σd hσd => hs.keepsDirection_of_section σd (fun b => Subtype.ext (hσd b)) g
  · set F : ℂ → X := fun w => f (j w)
    have hF : IsOpenEmbedding F := hf.comp hj
    set Φ := planarChart (𝓡 2) (F v)
    filter_upwards [(hread hF (F v)).1.mem_nhds (hmem _),
      hF.continuous.continuousAt.eventually (oX.eventually_sign_mul_det_pos ω (F v)),
      Complex.eventually_localSign_eq (hread hF (F v)).1 (hread hF (F v)).2.1 (hread hF (F v)).2.2
        (hmem (F v))] with w hw hdet heq
    set P := planarChart (𝓡 2) (F w)
    have hjac := localSign_planarChart_mul_det_pos (hmem (F w)) (hw : F w ∈ Φ.source)
    change 0 < Complex.localSign (Φ ∘ P.symm) (P (F w)) * _ at hjac
    have hfac : Complex.localSign (Φ ∘ F) w =
        Complex.localSign (Φ ∘ P.symm) (P (F w)) * Complex.localSign (P ∘ F) w := by
      refine (Complex.localSign_congr ?_).trans (Complex.localSign_comp (k := Φ ∘ P.symm)
        (hread hF (F w)).1 (hread hF (F w)).2.1
        (hread hF (F w)).2.2 (P.symm.continuousOn.isOpen_inter_preimage P.open_target Φ.open_source)
        (Φ.continuousOn.comp (P.symm.continuousOn.mono inter_subset_left) fun z hz => hz.2)
        (fun z hz z' hz' h => P.symm.injOn hz.1 hz'.1 (Φ.injOn hz.2 hz'.2 h)) (hmem (F w))
        ⟨P.map_source (hmem (F w)), by
          show P.symm (P (F w)) ∈ Φ.source
          rw [P.left_inv (hmem (F w))]; exact hw⟩)
      exact eventually_of_mem ((hread hF (F w)).1.mem_nhds (hmem _))
        fun z hz => by simp [Function.comp_apply, P, P.left_inv hz]
    rw [sign_unit_eq_of_mul_pos (Complex.localSign_eq_one_or _ _)
      (sign_unit_mul (oX.sign_eq_one_or ω (F w)) (oX.sign_eq_one_or ω (F v))) hjac hdet,
      heq] at hfac
    show Complex.localSign (P ∘ F) w * oX.sign ω (F w) =
      Complex.localSign (Φ ∘ F) v * oX.sign ω (F v)
    linear_combination (-oX.sign ω (F v)) * hfac -
      (Complex.localSign (P ∘ F) w * oX.sign ω (F w)) *
        mul_self_eq_one_iff.2 (oX.sign_eq_one_or ω (F v))
  · have hFi : IsOpenEmbedding fun w => f (i w) := hf.comp hi
    obtain ⟨hV, hVc, hVi⟩ := hread hFi (f (j v))
    have hVv : G v ∈ (fun w => f (i w)) ⁻¹' (planarChart (𝓡 2) (f (j v))).source := by
      simp [mem_preimage, hG v hv, hmem]
    show _ = _ * oX.sign ω (f (i (G v))) * _
    rw [hG v hv, mul_right_comm,
      ← Complex.localSign_comp hW hGc hGi hV hVc hVi hv hVv]
    congr 1
    exact Complex.localSign_congr (eventually_of_mem (hW.mem_nhds hv) fun w hw => by
      simp [Function.comp_apply, hG w hw])

end IsRoundSection

end NormalSurfaces.SeifertClass
