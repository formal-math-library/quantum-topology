import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.BentCollar

/-!
# Sides bent over a plane of their surface

An embedded `ℝ² × ℝ` astride the frontier of a side, meeting it in the plane over an embedded
plane of the surface, in which a second side is the negative set of a bent plane, the two agreeing
off the ball. A collar of the second side parametrises the bent level in the product of the first
surface with the line; conversely such a parametrisation gives a collar in space.

## Main definitions

* `IsBentOver C U V π e h B`: the data;
* `bentSide U e h B`: the side bent in this way;
* `bentOutside π B`: the part of the surface over which nothing is bent.

## Main results

* `IsBentOver.mem_frontier_iff`, `IsBentOver.mem_closure_iff_off`;
* `IsBentOver.exists_levelMap`: the bent level parametrised by the surface of the second side;
* `IsSideCollar.exists_layerCollar`: the collar in space of the bent side.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- In the copy `e` of `ℝ² × ℝ`, over the plane `π` of the frontier of `U`, the set `U` is the
lower half space and `V` the negative set of `h`; outside the ball they agree. -/
structure IsBentOver (C : F × ℝ → X) (U V : Set X) (π : EuclideanSpace ℝ (Fin 2) → F)
    (e : PlaneLine → X) (h : PlaneLine → ℝ) (B : ℝ) : Prop where
  isLocalDiffeomorph_plane : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π
  injective_plane : Injective π
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e
  injective : Injective e
  plane : ∀ u, e (u, 0) = C (π u, 0)
  isBentPlane : IsBentPlane h B
  mem_iff : ∀ z, e z ∈ U ↔ z.2 < 0
  mem_bent : ∀ z, e z ∈ V ↔ h z < 0
  eqOff : ∀ x, (∀ z, planeLineSq z ≤ B → x ≠ e z) → (x ∈ V ↔ x ∈ U)

/-- The set bent in the copy of `ℝ² × ℝ`. -/
def bentSide (U : Set X) (e : PlaneLine → X) (h : PlaneLine → ℝ) (B : ℝ) : Set X :=
  (U \ e '' {z | planeLineSq z ≤ B}) ∪ e '' {z | h z < 0}

/-- The part of a surface over which nothing is bent. -/
def bentOutside (π : EuclideanSpace ℝ (Fin 2) → F) (B : ℝ) : Set F :=
  (π '' {x | ‖x‖ ^ 2 ≤ B + 2})ᶜ

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- Nothing of the bend is over the outside. -/
theorem notMem_bendDisc_of_mem_bentOutside {π : EuclideanSpace ℝ (Fin 2) → F} {B : ℝ} {p : F}
    (hp : p ∈ bentOutside π B) : p ∉ bendDisc π B :=
  fun ⟨x, hx, e⟩ => hp ⟨x, le_of_lt (show ‖x‖ ^ 2 < B + 2 from hx), e⟩

namespace IsBentOver

variable {C : F × ℝ → X} {U V : Set X} {π : EuclideanSpace ℝ (Fin 2) → F} {e : PlaneLine → X}
  {h : PlaneLine → ℝ} {B : ℝ}

/-- The copy is an open embedding. -/
theorem isOpenEmbedding (H : IsBentOver C U V π e h B) : IsOpenEmbedding e :=
  .of_continuous_injective_isOpenMap H.isLocalDiffeomorph.contMDiff.continuous H.injective
    H.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

/-- Near a point off the ball the two sets agree. -/
theorem eventually_eqOff [T2Space X] (H : IsBentOver C U V π e h B) {x : X}
    (hx : ∀ z, planeLineSq z ≤ B → x ≠ e z) :
    ∀ᶠ y in 𝓝 x, (∀ z, planeLineSq z ≤ B → y ≠ e z) ∧ (y ∈ V ↔ y ∈ U) := by
  filter_upwards
    [((isCompact_planeLineSq_le B).image H.isLocalDiffeomorph.contMDiff.continuous).isClosed
    |>.isOpen_compl.mem_nhds (fun ⟨z, hz, hzx⟩ => hx z hz hzx.symm)] with y hy
  exact ⟨fun z hz e' => hy ⟨z, hz, e'.symm⟩, H.eqOff y fun z hz e' => hy ⟨z, hz, e'.symm⟩⟩

/-- Off the ball the two sets have the same closure. -/
theorem mem_closure_iff_off [T2Space X] (H : IsBentOver C U V π e h B) {x : X}
    (hx : ∀ z, planeLineSq z ≤ B → x ≠ e z) : x ∈ closure V ↔ x ∈ closure U := by
  rw [mem_closure_iff_frequently, mem_closure_iff_frequently]
  exact frequently_congr ((H.eventually_eqOff hx).mono fun y hy => hy.2)

/-- In the copy the closure of the bent set is where the level is not positive. -/
theorem mem_closure_iff (H : IsBentOver C U V π e h B) (z : PlaneLine) :
    e z ∈ closure V ↔ h z ≤ 0 := by
  constructor
  · intro hcl
    by_contra! hpos
    obtain ⟨_, ⟨w, hw, rfl⟩, hwV⟩ := _root_.mem_closure_iff.1 hcl _ (H.isOpenEmbedding.isOpenMap _
      (isOpen_lt continuous_const H.isBentPlane.contDiff.continuous)) ⟨z, hpos, rfl⟩
    exact lt_asymm (show 0 < h w from hw) ((H.mem_bent w).1 hwV)
  · intro hle
    rcases hle.lt_or_eq with hlt | h0
    · exact subset_closure ((H.mem_bent z).2 hlt)
    · have hz : z ∈ closure {w | h w < 0} := by
        by_contra hn
        refine H.isBentPlane.regular z h0 (IsLocalMin.fderiv_eq_zero ?_)
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with w hw
        rw [h0]
        exact not_lt.1 fun hlt => hw (subset_closure hlt)
      refine closure_mono ?_ (image_closure_subset_closure_image
        H.isLocalDiffeomorph.contMDiff.continuous ⟨z, hz, rfl⟩)
      rintro _ ⟨w, hw, rfl⟩
      exact (H.mem_bent w).2 hw

/-- In the copy the closure of the first set is the closed lower half space. -/
theorem mem_closure_base_iff (H : IsBentOver C U V π e h B) (z : PlaneLine) :
    e z ∈ closure U ↔ z.2 ≤ 0 := by
  constructor
  · intro hcl
    by_contra! hpos
    obtain ⟨_, ⟨w, hw, rfl⟩, hwU⟩ := _root_.mem_closure_iff.1 hcl _ (H.isOpenEmbedding.isOpenMap _
      (isOpen_lt continuous_const continuous_snd)) ⟨z, hpos, rfl⟩
    exact lt_asymm (show 0 < w.2 from hw) ((H.mem_iff w).1 hwU)
  · intro hle
    have ht : Tendsto (fun t => e (z.1, z.2 - t)) (𝓝[>] (0 : ℝ)) (𝓝 (e z)) := by
      refine ((H.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_const.prodMk
        (continuous_const.sub continuous_id))).tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
      simp
    refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
    exact (H.mem_iff _).2 (show z.2 - t < 0 by linarith)

/-- A point of the level zero of the first surface in the copy is on the plane over it. -/
theorem eq_of_apply_eq (H : IsBentOver C U V π e h B) (hC : IsSideCollar C U) {p : F}
    {z : PlaneLine} (he : C (p, 0) = e z) : z.2 = 0 ∧ π z.1 = p := by
  have hfr : C (p, 0) ∈ frontier U := hC.frontier_eq.symm ▸ ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩
  rw [he, hC.isOpen.frontier_eq, Set.mem_sdiff, H.mem_closure_base_iff, H.mem_iff, not_lt] at hfr
  have h2 : z.2 = 0 := le_antisymm hfr.1 hfr.2
  rw [show z = (z.1, 0) from Prod.ext rfl h2, H.plane] at he
  exact ⟨h2, (Prod.ext_iff.1 (hC.injective he)).1.symm⟩

/-- The level zero over the outside misses the ball. -/
theorem ne_of_mem_bentOutside (H : IsBentOver C U V π e h B) (hC : IsSideCollar C U) {p : F}
    (hp : p ∈ bentOutside π B) (z : PlaneLine) (hz : planeLineSq z ≤ B) : C (p, 0) ≠ e z := by
  intro he
  obtain ⟨h2, rfl⟩ := H.eq_of_apply_eq hC he
  refine hp ⟨z.1, show ‖z.1‖ ^ 2 ≤ B + 2 from ?_, rfl⟩
  simp only [planeLineSq, h2] at hz
  linarith

/-- A point off the ball is on the frontier of both sets or of neither, one in the copy on that of
the bent set where the level vanishes. -/
theorem mem_frontier_iff [T2Space X] (H : IsBentOver C U V π e h B) (hV : IsOpen V)
    (hU : IsOpen U) :
    (∀ x, (∀ z, planeLineSq z ≤ B → x ≠ e z) → (x ∈ frontier V ↔ x ∈ frontier U)) ∧
      ∀ z, e z ∈ frontier V ↔ h z = 0 := by
  constructor
  · intro x hx
    rw [hV.frontier_eq, hU.frontier_eq, Set.mem_sdiff, Set.mem_sdiff, H.mem_closure_iff_off hx,
      H.eqOff x hx]
  · intro z
    rw [hV.frontier_eq, Set.mem_sdiff, H.mem_closure_iff, H.mem_bent, not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- Bending a half space in a copy of `ℝ² × ℝ` gives such data. -/
theorem of_bentSide {C : F × ℝ → X} {U : Set X} {π : EuclideanSpace ℝ (Fin 2) → F}
    {e : PlaneLine → X} {h : PlaneLine → ℝ} {B : ℝ}
    (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) (hπi : Injective π)
    (he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e) (hei : Injective e)
    (hplane : ∀ u, e (u, 0) = C (π u, 0)) (hh : IsBentPlane h B)
    (hU : ∀ z, e z ∈ U ↔ z.2 < 0) : IsBentOver C U (bentSide U e h B) π e h B := by
  refine ⟨hπ, hπi, he, hei, hplane, hh, hU, fun z => ⟨?_, fun hz => .inr ⟨z, hz, rfl⟩⟩,
    fun x hx => ⟨?_, fun hxU => .inl ⟨hxU, fun ⟨z, hz, e'⟩ => hx z hz e'.symm⟩⟩⟩
  · rintro (⟨hzU, hzB⟩ | ⟨w, hw, hwz⟩)
    · exact (hh.neg_iff z (le_of_not_ge fun hle => hzB ⟨z, hle, rfl⟩)).2 ((hU z).1 hzU)
    · exact hei hwz ▸ hw
  · rintro (⟨hxU, -⟩ | ⟨w, hw, rfl⟩)
    · exact hxU
    · exact (hU w).2 ((hh.neg_iff w (le_of_not_ge fun hle => hx w hle rfl)).1 hw)

/-- A bent open half space is open. -/
theorem isOpen_bentSide [T2Space X] (he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e)
    (hU : IsOpen U) (hh : Continuous h) : IsOpen (bentSide U e h B) :=
  (hU.sdiff ((isCompact_planeLineSq_le B).image he.contMDiff.continuous).isClosed).union
    (he.isLocalHomeomorph.isOpenMap _ (isOpen_lt hh continuous_const))

variable {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  {C' : F' × ℝ → X}

/-- A collar of the bent side parametrises the bent level. -/
theorem exists_levelMap [T2Space X] [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 3) ∞ X]
    [IsManifold (𝓡 2) ∞ F']
    (H : IsBentOver C U V π e h B) (hC : IsSideCollar C U) (hC' : IsSideCollar C' V) :
    ∃ k : F' → F × ℝ, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ k ∧ Injective k ∧
      (∀ q, Injective (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) k q)) ∧
      range k = {y | bentLevel π h y = 0} ∧
      (∀ q z, C' (q, 0) = e z → k q = (π z.1, z.2)) ∧
      ∀ q, C' (q, 0) ∉ range e → C' (q, 0) = C (k q) ∧ (k q).2 = 0 ∧ (k q).1 ∉ range π := by
  classical
  obtain ⟨hoff, hon⟩ := H.mem_frontier_iff hC'.isOpen hC.isOpen
  have hi := H.injective_plane
  have hfr : ∀ q, C' (q, 0) ∈ frontier V := fun q =>
    hC'.frontier_eq.symm ▸ ⟨(q, 0), ⟨trivial, rfl⟩, rfl⟩
  have hne : ∀ q : F', Nonempty (F × ℝ) := fun _ => ⟨(π 0, 0)⟩
  have hout : ∀ q, C' (q, 0) ∉ range e → ∃ p, C' (q, 0) = C (p, 0) ∧ p ∉ range π := by
    intro q hq
    have hq' := (hoff _ fun z _ e' => hq ⟨z, e'.symm⟩).1 (hfr q)
    rw [hC.frontier_eq] at hq'
    obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, hp⟩ := hq'
    exact ⟨p, hp.symm, fun ⟨u, hu⟩ => hq ⟨(u, 0), by rw [H.plane, hu, hp]⟩⟩
  let k : F' → F × ℝ := fun q =>
    if C' (q, 0) ∈ range e then (π (invFun e (C' (q, 0))).1, (invFun e (C' (q, 0))).2)
    else @invFun _ _ (hne q) C (C' (q, 0))
  let Ψ : F × ℝ → X := fun y => if y.1 ∈ range π then e (invFun π y.1, y.2) else C y
  have hin : ∀ q z, C' (q, 0) = e z → k q = (π z.1, z.2) := fun q z hz => by
    simp only [k, hz, mem_range_self, if_pos, leftInverse_invFun H.injective z]
  have hnot : ∀ q p, C' (q, 0) ∉ range e → C' (q, 0) = C (p, 0) → k q = (p, 0) :=
    fun q p hq hp => by
    have : Nonempty (F × ℝ) := hne q
    simp only [k, hq, if_false]
    rw [hp, leftInverse_invFun hC.injective (p, 0)]
  have hΨ : ∀ q, Ψ (k q) = C' (q, 0) := fun q => by
    by_cases hq : C' (q, 0) ∈ range e
    · obtain ⟨z, hz⟩ := hq
      simp only [Ψ, hin q z hz.symm, mem_range_self, if_pos, leftInverse_invFun hi z.1]
      exact hz
    · obtain ⟨p, hp, hpπ⟩ := hout q hq
      simp only [Ψ, hnot q p hq hp, hpπ, if_false, hp]
  have hline : ContMDiff (𝓡 2) (𝓡 3) ∞ fun q : F' => C' (q, 0) :=
    hC'.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hlineinj : ∀ q, Injective (mfderiv (𝓡 2) (𝓡 3) (fun q : F' => C' (q, 0)) q) := by
    intro q
    have hd := ((hC'.isLocalDiffeomorph.mdifferentiable (by simp) _).hasMFDerivAt).comp q
      ((hasMFDerivAt_id q).prodMk (hasMFDerivAt_const (0 : ℝ) q))
    rw [show mfderiv (𝓡 2) (𝓡 3) (fun q : F' => C' (q, 0)) q = _ from hd.mfderiv]
    exact fun a b hab => congrArg Prod.fst
      ((bijective_differential (hC'.isLocalDiffeomorph (q, 0)) (by simp)).1 hab)
  -- near every point one of the two formulas holds
  have hloc : ∀ q, ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ k q ∧
      ∃ Φ : F × ℝ → X, MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) Φ (k q) ∧
        (fun q' => C' (q', 0)) =ᶠ[𝓝 q] Φ ∘ k := by
    intro q
    by_cases hq : C' (q, 0) ∈ range e
    · obtain ⟨z, hz⟩ := hq
      have hev : ∀ᶠ q' in 𝓝 q, C' (q', 0) ∈ range e :=
        hline.continuous.continuousAt.eventually_mem
          (H.isOpenEmbedding.isOpen_range.mem_nhds ⟨z, hz⟩)
      have hinv : ContMDiffAt (𝓡 3) 𝓘(ℝ, PlaneLine) ∞ (invFun e) (C' (q, 0)) :=
        (H.isLocalDiffeomorph.toPartialDiffeomorphOfInjective H.injective).contMDiffOn_invFun.contMDiffAt
          (H.isOpenEmbedding.isOpen_range.mem_nhds ⟨z, hz⟩)
      have hz' := hinv.comp q hline.contMDiffAt
      refine ⟨(((H.isLocalDiffeomorph_plane.contMDiff _).comp q
          (contDiff_fst.contMDiff.contMDiffAt.comp q hz')).prodMk
            (contDiff_snd.contMDiff.contMDiffAt.comp q hz')).congr_of_eventuallyEq
              (hev.mono fun q' hq' => if_pos hq'), fun y => e (invFun π y.1, y.2), ?_,
        hev.mono fun q' hq' => ?_⟩
      · have hπ' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (invFun π) (k q).1 := by
          rw [hin q z hz.symm]
          exact (H.isLocalDiffeomorph_plane.toPartialDiffeomorphOfInjective hi).contMDiffOn_invFun.contMDiffAt
            (H.isLocalDiffeomorph_plane.isOpen_range.mem_nhds (mem_range_self z.1))
        exact ((H.isLocalDiffeomorph.contMDiff _).comp (k q)
          ((hπ'.comp (k q) contMDiffAt_fst).prodMk_space contMDiffAt_snd)).mdifferentiableAt
            (by simp)
      · obtain ⟨w, hw⟩ := hq'
        show C' (q', 0) = e (invFun π (k q').1, (k q').2)
        rw [hin q' w hw.symm, leftInverse_invFun hi w.1, hw]
    · have hoffq : ∀ z, planeLineSq z ≤ B → C' (q, 0) ≠ e z := fun z _ e' => hq ⟨z, e'.symm⟩
      have : Nonempty (F × ℝ) := hne q
      have hev : ∀ᶠ q' in 𝓝 q, k q' = invFun C (C' (q', 0)) ∧ C' (q', 0) = C (k q') := by
        filter_upwards [hline.continuous.continuousAt.eventually
          (H.eventually_eqOff hoffq)] with q' hq'
        have hfr' := (hoff _ hq'.1).1 (hfr q')
        rw [hC.frontier_eq] at hfr'
        obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, hp⟩ := hfr'
        have hk : k q' = (p, 0) := by
          by_cases hq'' : C' (q', 0) ∈ range e
          · obtain ⟨w, hw⟩ := hq''
            obtain ⟨h2, hπw⟩ := H.eq_of_apply_eq hC (hp.trans hw.symm)
            rw [hin q' w hw.symm, hπw, h2]
          · exact hnot q' p hq'' hp.symm
        rw [hk, ← hp, leftInverse_invFun hC.injective (p, 0)]
        exact ⟨rfl, rfl⟩
      obtain ⟨p, hp, -⟩ := hout q hq
      have hinv : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun C) (C' (q, 0)) :=
        (hC.isLocalDiffeomorph.toPartialDiffeomorphOfInjective
          hC.injective).contMDiffOn_invFun.contMDiffAt
            (hC.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨(p, 0), hp.symm⟩)
      have hinvline : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ (fun q' => invFun C (C' (q', 0))) q :=
        hinv.comp q hline.contMDiffAt
      refine ⟨hinvline.congr_of_eventuallyEq (hev.mono fun q' h => h.1),
        C, hC.isLocalDiffeomorph.mdifferentiable (by simp) _, hev.mono fun q' h => h.2⟩
  refine ⟨k, fun q => (hloc q).1, fun a b hab => ?_, fun q => ?_, ?_, hin, fun q hq => ?_⟩
  · have := hΨ a
    rw [hab, hΨ b] at this
    exact (Prod.ext_iff.1 (hC'.injective this)).1.symm
  · obtain ⟨hk, Φ, hΦ, heq⟩ := hloc q
    have h1 := hlineinj q
    rw [heq.mfderiv_eq, mfderiv_comp q hΦ (hk.mdifferentiableAt (by simp))] at h1
    exact Injective.of_comp h1
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨q, rfl⟩
      by_cases hq : C' (q, 0) ∈ range e
      · obtain ⟨z, hz⟩ := hq
        rw [mem_ofPred_eq, hin q z hz.symm, bentLevel_plane hi]
        exact (hon z).1 (hz ▸ hfr q)
      · obtain ⟨p, hp, hpπ⟩ := hout q hq
        rw [mem_ofPred_eq, hnot q p hq hp]
        simp [bentLevel, hpπ]
    · rw [mem_ofPred_eq] at hy
      obtain ⟨p, t⟩ := y
      by_cases hpπ : p ∈ range π
      · obtain ⟨u, rfl⟩ := hpπ
        have hy' : e (u, t) ∈ frontier V := (hon _).2 ((bentLevel_plane hi (u, t)).symm.trans hy)
        rw [hC'.frontier_eq] at hy'
        obtain ⟨⟨q, s⟩, ⟨-, rfl : s = 0⟩, hq⟩ := hy'
        exact ⟨q, hin q (u, t) hq⟩
      · obtain rfl : t = 0 := by simpa [bentLevel, hpπ] using hy
        have hnr : C (p, 0) ∉ range e := fun ⟨z, hz⟩ =>
          hpπ ⟨z.1, (H.eq_of_apply_eq hC hz.symm).2⟩
        have hy' : C (p, 0) ∈ frontier V := (hoff _ fun z _ e' => hnr ⟨z, e'.symm⟩).2
          (hC.frontier_eq.symm ▸ ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩)
        rw [hC'.frontier_eq] at hy'
        obtain ⟨⟨q, s⟩, ⟨-, rfl : s = 0⟩, hq⟩ := hy'
        exact ⟨q, hnot q p (hq ▸ hnr) hq⟩
  · obtain ⟨p, hp, hpπ⟩ := hout q hq
    rw [hnot q p hq hp]
    exact ⟨hp, rfl, hpπ⟩

end IsBentOver

variable {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F'] [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- A parametrisation of the bent level gives a collar in space of the bent side. -/
theorem IsSideCollar.exists_layerCollar {c : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    {L : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsSideCollar c L)
    {π : EuclideanSpace ℝ (Fin 2) → F} {h : PlaneLine → ℝ} {B : ℝ}
    (hπ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π) (hi : Injective π) (hh : IsBentPlane h B)
    {k : F' → F × ℝ} (hk : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) ∞ k) (hki : Injective k)
    (hkd : ∀ q, Injective (mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) k q))
    (hrange : range k = {y | bentLevel π h y = 0}) :
    IsBentOver c L (bentSide L (fun z => c (π z.1, z.2)) h B) π (fun z => c (π z.1, z.2)) h B ∧
      ∃ J : F' × ℝ → F × ℝ, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ J ∧
        IsSideCollar (c ∘ J) (bentSide L (fun z => c (π z.1, z.2)) h B) ∧ (∀ q, J (q, 0) = k q) ∧
        ∀ q, (k q).1 ∈ bentOutside π B → ∀ t, J (q, t) = ((k q).1, t) := by
  set e : PlaneLine → EuclideanSpace ℝ (Fin 3) := fun z => c (π z.1, z.2)
  have he : IsLocalDiffeomorph 𝓘(ℝ, PlaneLine) (𝓡 3) ∞ e := fun z => by
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, PlaneLine) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (fun z : PlaneLine => (π z.1, z.2)) z := by
      refine isLocalDiffeomorphAt_of_injOn isOpen_univ
        ((hπ.contMDiff.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff).contMDiffOn
        (fun a _ b _ hab => Prod.ext (hi (Prod.ext_iff.1 hab).1)
          (show a.2 = b.2 from (Prod.ext_iff.1 hab).2)) (fun w _ => ?_) (mem_univ z)
      have hd := ((hπ.mdifferentiable (by simp) w.1).hasMFDerivAt.comp w
        (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).hasMFDerivAt).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).hasMFDerivAt
      rw [show mfderiv 𝓘(ℝ, PlaneLine) ((𝓡 2).prod 𝓘(ℝ)) (fun z : PlaneLine => (π z.1, z.2)) w = _
        from hd.mfderiv]
      have hb := bijective_differential (hπ w.1) (by simp)
      exact ⟨fun a b hab => Prod.ext (hb.1 (Prod.ext_iff.1 hab).1) (Prod.ext_iff.1 hab).2,
        fun y => by
          obtain ⟨a, ha⟩ := hb.2 y.1
          exact ⟨(a, y.2), Prod.ext ha rfl⟩⟩
    exact h1.comp _ _ (hc.isLocalDiffeomorph _)
  have hei : Injective e := fun a b hab =>
    Prod.ext (hi (Prod.ext_iff.1 (hc.injective hab)).1) (Prod.ext_iff.1 (hc.injective hab)).2
  have H : IsBentOver c L (bentSide L e h B) π e h B :=
    IsBentOver.of_bentSide hπ hi he hei (fun u => rfl) hh fun z => hc.mem_iff _ _
  refine ⟨H, ?_⟩
  have hk0 : ∀ q, bentLevel π h (k q) = 0 := fun q => hrange.le (mem_range_self q)
  obtain ⟨J, hJl, hJi, hJ0, hJout, hJcross⟩ :=
    IsBentPlane.exists_bentCollar hh hπ hi hk hki hkd hk0
  have hsign : ∀ y : F × ℝ, c y ∈ bentSide L e h B ↔ bentLevel π h y < 0 := by
    rintro ⟨p, t⟩
    by_cases hp : p ∈ range π
    · obtain ⟨u, rfl⟩ := hp
      rw [show c (π u, t) = e (u, t) from rfl, H.mem_bent]
      exact iff_of_eq (congrArg (· < (0 : ℝ)) (bentLevel_plane hi (u, t)).symm)
    · rw [H.eqOff _ fun z _ e' => hp ⟨z.1, (Prod.ext_iff.1 (hc.injective e')).1.symm⟩, hc.mem_iff]
      simp [bentLevel, hp]
  refine ⟨J, hJl, ⟨fun z => (hJl z).comp _ _ (hc.isLocalDiffeomorph _), hc.injective.comp hJi,
    fun q t => ?_, IsBentOver.isOpen_bentSide he hc.isOpen hh.contDiff.continuous, ?_⟩, hJ0,
    fun q hq => hJout q (notMem_bendDisc_of_mem_bentOutside hq)⟩
  · rw [comp_apply, hsign]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact iff_of_true (neg_neg t ▸ (hJcross q (-t) (by linarith)).2) ht
    · exact iff_of_false (by simp [hJ0, hk0]) (lt_irrefl _)
    · exact iff_of_false (not_lt.2 (hJcross q t ht).1.le) (not_lt.2 ht.le)
  · obtain ⟨hoff, hon⟩ :=
      H.mem_frontier_iff (IsBentOver.isOpen_bentSide he hc.isOpen hh.contDiff.continuous) hc.isOpen
    ext x
    simp only [mem_image, mem_prod, mem_univ, true_and, mem_singleton_iff, Prod.exists,
      comp_apply]
    constructor
    · intro hx
      obtain ⟨y, rfl, hy⟩ : ∃ y, c y = x ∧ bentLevel π h y = 0 := by
        by_cases hxe : ∃ z, planeLineSq z ≤ B ∧ x = e z
        · obtain ⟨z, -, rfl⟩ := hxe
          exact ⟨(π z.1, z.2), rfl, (bentLevel_plane hi z).trans ((hon z).1 hx)⟩
        · push Not at hxe
          have hx' := (hoff x hxe).1 hx
          rw [hc.frontier_eq] at hx'
          obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hx'
          refine ⟨(p, 0), rfl, ?_⟩
          by_cases hp : p ∈ range π
          · obtain ⟨u, rfl⟩ := hp
            exact (bentLevel_plane hi (u, 0)).trans ((hon (u, 0)).1 hx)
          · simp [bentLevel, hp]
      obtain ⟨q, rfl⟩ : y ∈ range k := hrange.ge hy
      exact ⟨q, 0, rfl, by rw [hJ0]⟩
    · rintro ⟨q, t, rfl, rfl⟩
      rw [hJ0]
      have hy := hk0 q
      generalize k q = y at hy ⊢
      obtain ⟨p, t⟩ := y
      by_cases hp : p ∈ range π
      · obtain ⟨u, rfl⟩ := hp
        exact (hon (u, t)).2 ((bentLevel_plane hi (u, t)).symm.trans hy)
      · obtain rfl : t = 0 := by simpa [bentLevel, hp] using hy
        refine (hoff _ fun z _ e' => hp ⟨z.1, (Prod.ext_iff.1 (hc.injective e')).1.symm⟩).2 ?_
        exact hc.frontier_eq.symm ▸ ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩

end Canon
