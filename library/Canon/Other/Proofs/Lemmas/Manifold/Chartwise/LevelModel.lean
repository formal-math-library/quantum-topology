import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.Flow.Clock
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Flow
import Canon.Other.Proofs.Lemmas.Manifold.ProductFactorOrientation
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# A regular level as a surface with a collar

The regular zero level of a smooth function on a closed oriented 3-manifold is a closed oriented
surface, and its product with the line is a neighbourhood of it, the function being positive
exactly at positive times: a field raising the function, slowed down so as to stop at two nearby
levels, has a flow with a clock in between. A diffeomorphism of two such surfaces extends along
the collars to a germ which keeps the sides.

## Main definitions

* `Canon.Chartwise.LevelModel`: such a surface with collar.

## Main results

* `Canon.Chartwise.nonempty_levelModel`: it exists;
* `Canon.Chartwise.LevelModel.exists_isSideGerm`: extension of diffeomorphisms of the levels.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A closed oriented surface with an orientation-preserving open embedding of its product with
the line, the function being zero at time zero and having the sign of the time, onto a
neighbourhood of all its zeros. -/
structure LevelModel (o : ManifoldOrientation (𝓡 3) N) (g : N → ℝ) where
  /-- The surface. -/
  surface : ClosedOrientedManifold 2
  /-- The collar. -/
  collar : surface.carrier × ℝ → N
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collar
  injective : Injective collar
  pos_iff : ∀ p t, 0 < g (collar (p, t)) ↔ 0 < t
  zero_iff : ∀ p t, g (collar (p, t)) = 0 ↔ t = 0
  zeros_subset : {x | g x = 0} ⊆ range collar
  preservesOrientation : ∀ z, PreservesOrientation
    (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) collar z).toLinearMap
    (prodOrientation (surface.orientation.orient z.1) realOrientation)
    (o.orient (collar z))

/-- A regular zero level in an oriented 3-manifold, with a compact band about it, has a model. -/
theorem nonempty_levelModel_of_isCompact [T2Space N] (o : ManifoldOrientation (𝓡 3) N)
    {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) {b : ℝ} (hb : 0 < b)
    (hB : IsCompact {x | |g x| ≤ b}) : Nonempty (LevelModel o g) := by
  obtain ⟨X, K, V, hX, hK, hXK, hV, hCV, -, hXg⟩ := exists_field_mfderiv_eq_one isOpen_univ
    hg.contMDiffOn (C := {x | g x = 0})
    (hB.of_isClosed_subset (isClosed_eq hg.continuous continuous_const)
      fun x (hx : g x = 0) => show |g x| ≤ b by simp [hx, hb.le])
    (subset_univ _) hreg
  -- a band in which the field raises the function at unit speed
  obtain ⟨δ, hδ, hband⟩ : ∃ δ > 0, ∀ x, |g x| ≤ δ → x ∈ V := by
    rcases ({x | |g x| ≤ b} \ V).eq_empty_or_nonempty with h | h
    · exact ⟨b, hb, fun x hx => sdiff_eq_empty.1 h hx⟩
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        (hB.diff hV).exists_isMinOn h hg.continuous.abs.continuousOn
      have : 0 < |g x₀| := abs_pos.2 fun h0 => hx₀.2 (hCV h0)
      refine ⟨|g x₀| / 2, by linarith, fun x hx => by_contra fun hxV => ?_⟩
      have := isMinOn_iff.1 hmin x
        ⟨show |g x| ≤ b by linarith [show |g x₀| ≤ b from hx₀.1], hxV⟩
      linarith
  let Y : (x : N) → TangentSpace (𝓡 3) x := fun x => (δ * (1 - (g x / δ) ^ 2)) • X x
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => δ * (1 - (g x / δ) ^ 2) :=
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.div_const δ).pow 2))).comp_contMDiff hg
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N) :=
    hρ.smul_section hX
  have hYK : ∀ x ∉ K, Y x = 0 := fun x hx => by simp [Y, hXK x hx]
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hK hYK
  have hΦ := contMDiff_flow_of_eq_zero hY hΦ0 hint hK hYK
  let Z : N → EuclideanSpace ℝ (Fin 3) := fun x => Y x
  have hflow : IsFlowOf Φ Z := ⟨hΦ, hΦ0, hadd, hint⟩
  have hΦc : ∀ x, Continuous fun t => Φ t x := fun x =>
    hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  -- the two ends of the band stand still
  have hfix : ∀ x, |g x| = δ → ∀ t, Φ t x = x := fun x hx t => by
    have h0 : Y x = 0 := by
      have h1 : (g x / δ) ^ 2 = 1 := by rw [div_pow, ← sq_abs (g x), hx, div_self (by positivity)]
      simp [Y, h1]
    have hc : IsMIntegralCurve (fun _ : ℝ => x) Y := fun s => by
      have h2 : ((1 : ℝ →L[ℝ] ℝ).smulRight (Y x) : ℝ →L[ℝ] TangentSpace (𝓡 3) x) = 0 := by
        rw [h0]
        ext
        simp
      rw [h2]
      exact hasMFDerivAt_const x s
    exact congrFun (isMIntegralCurve_eq_of_contMDiff (t₀ := (0 : ℝ))
      (fun _ => BoundarylessManifold.isInteriorPoint) (hY.of_le (by simp)) (hint x) hc (hΦ0 x)) t
  have hmaps : ∀ x, |g x| < δ → ∀ t, |g (Φ t x)| < δ := fun x hx t => by
    by_contra hcon
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := 0) (b := t)
      ((hg.continuous.comp (hΦc x)).abs.continuousOn) (show δ ∈ uIcc _ _ by
        simp only [comp_apply, hΦ0]
        exact mem_uIcc.2 (.inl ⟨hx.le, not_lt.1 hcon⟩))
    have h1 := hfix _ hu (-u)
    rw [← hadd, neg_add_cancel, hΦ0] at h1
    exact absurd hx (h1 ▸ hu.ge.not_gt)
  let τ : N → ℝ := fun x => (1 / 2) * (Real.log (1 + g x / δ) - Real.log (1 - g x / δ))
  have hu : ∀ x, |g x| < δ → 0 < 1 + g x / δ ∧ 0 < 1 - g x / δ := fun x hx => by
    have h1 := abs_lt.1 hx
    constructor
    · rw [one_add_div hδ.ne']
      exact div_pos (by linarith) hδ
    · rw [one_sub_div hδ.ne']
      exact div_pos (by linarith) hδ
  have hτ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ {x | |g x| < δ} := fun x hx => by
    obtain ⟨h1, h2⟩ := hu x hx
    have hc : ContDiffAt ℝ ∞ (fun s : ℝ => (1 / 2) * (Real.log (1 + s / δ) - Real.log (1 - s / δ)))
        (g x) :=
      contDiffAt_const.mul (((contDiffAt_const.add (contDiffAt_id.div_const δ)).log h1.ne').sub
        ((contDiffAt_const.sub (contDiffAt_id.div_const δ)).log h2.ne'))
    exact (hc.contMDiffAt.comp x hg.contMDiffAt).contMDiffWithinAt
  have hτflow : ∀ x, |g x| < δ → ∀ t, τ (Φ t x) = τ x + t := fun x hx => by
    have hd : ∀ t, HasDerivAt (fun t => τ (Φ t x) - t) 0 t := fun t => by
      set y := Φ t x
      have hy : |g y| < δ := hmaps x hx t
      obtain ⟨h1, h2⟩ := hu y hy
      have hcomp := ((hg.contMDiffAt (x := y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        (hint x t)
      let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (Y y))
      have hL : L 1 = δ * (1 - (g y / δ) ^ 2) := by
        refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y) (one_smul ℝ (Y y))).trans ?_
        refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y) _ _).trans ?_
        rw [hXg y (hband y hy.le)]
        exact mul_one (δ * (1 - (g y / δ) ^ 2))
      have hgd : HasDerivAt (fun t => g (Φ t x)) (δ * (1 - (g y / δ) ^ 2)) t := by
        have h4 : HasFDerivAt (fun t => g (Φ t x)) L t := hcomp.hasFDerivAt
        simpa [hL] using h4.hasDerivAt
      have hlog := ((((hgd.div_const δ).const_add 1).log h1.ne').fun_sub
        (((hgd.div_const δ).const_sub 1).log h2.ne')).const_mul (1 / 2 : ℝ)
      refine (hlog.fun_sub (hasDerivAt_id' t)).congr_deriv ?_
      change (1 / 2 : ℝ) * (δ * (1 - (g y / δ) ^ 2) / δ / (1 + g y / δ) -
        -(δ * (1 - (g y / δ) ^ 2) / δ) / (1 - g y / δ)) - 1 = 0
      rw [mul_div_cancel_left₀ _ hδ.ne']
      generalize g y / δ = u at h1 h2 ⊢
      field_simp [h1.ne', h2.ne']
      ring
    intro t
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simp only [hΦ0] at this
    linarith
  have hτsign : ∀ x, |g x| < δ → ((0 < τ x ↔ 0 < g x) ∧ (τ x = 0 ↔ g x = 0)) := fun x hx => by
    obtain ⟨h1, h2⟩ := hu x hx
    constructor
    · rw [show (0 < τ x) = (0 < 1 / 2 * (Real.log (1 + g x / δ) - Real.log (1 - g x / δ))) from rfl,
        mul_pos_iff_of_pos_left (by norm_num), sub_pos, Real.log_lt_log_iff h2 h1]
      constructor <;> intro h
      · exact (div_pos_iff_of_pos_right hδ).1 (by linarith)
      · linarith [div_pos h hδ]
    · rw [show (τ x = 0) = (1 / 2 * (Real.log (1 + g x / δ) - Real.log (1 - g x / δ)) = 0) from rfl,
        mul_eq_zero, or_iff_right (by norm_num), sub_eq_zero]
      constructor <;> intro h
      · have h3 := Real.log_injOn_pos h1 h2 h
        have : g x / δ = 0 := by linarith
        simpa [hδ.ne'] using this
      · simp [h]
  let c : FlowClock (n := 2) Φ Z :=
    { domain := {x | |g x| < δ}
      time := τ
      isFlow := hflow
      isOpen_domain := isOpen_lt hg.continuous.abs continuous_const
      mapsTo := hmaps
      contMDiffOn_time := hτ
      time_flow := hτflow }
  have : CompactSpace c.Section := FlowClock.compactSpace_section
    (hB.of_isClosed_subset (isClosed_eq hg.continuous continuous_const)
      fun x (hx : g x = 0) => show |g x| ≤ b by simp [hx, hb.le])
    (fun x (hx : g x = 0) => show |g x| < δ by simpa [hx] using hδ)
    fun x hx => ⟨-τ x, (hτsign _ (hmaps x hx _)).2.1 (by rw [hτflow x hx]; ring)⟩
  set C : c.Section × ℝ → N := c.flowOut
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C :=
    FlowClock.isLocalDiffeomorph_flowOut
  have hbij : ∀ z, Bijective (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C z) := fun z =>
    bijective_differential (hC z) (by simp)
  obtain ⟨oS, hoS⟩ := ManifoldOrientation.exists_prod_eq ManifoldOrientation.real (0 : ℝ)
    (fun s t u => by
      rw [tangentCoordChange, tangentBundleCore_coordChange_model_space])
    (fun _ => rfl) (o.comap C (hC.contMDiff.of_le (by simp)) hbij)
  have hmem : ∀ p t, |g (C (p, t))| < δ ∧ τ (C (p, t)) = t := fun p t =>
    ⟨(FlowClock.range_flowOut (c := c)).subset (mem_range_self (p, t)),
      FlowClock.time_flowOut (c := c) (p, t)⟩
  exact ⟨{
    surface := { carrier := c.Section, orientation := oS }
    collar := C
    isLocalDiffeomorph := hC
    injective := FlowClock.injective_flowOut
    pos_iff := fun p t => by
      rw [← (hτsign _ (hmem p t).1).1, (hmem p t).2]
    zero_iff := fun p t => by
      rw [← (hτsign _ (hmem p t).1).2, (hmem p t).2]
    zeros_subset := fun x hx => by
      rw [FlowClock.range_flowOut]
      change |g x| < δ
      simpa [show g x = 0 from hx] using hδ
    preservesOrientation := fun z => by
      have h := o.isOrientationPreserving_comap C (hC.contMDiff.of_le (by simp)) hbij z
      rw [show (o.comap C _ hbij).orient z = (oS.prod ManifoldOrientation.real).orient z
        from congrArg (·.orient z) hoS.symm, ManifoldOrientation.prod_orient] at h
      exact h }⟩

/-- A regular zero level in a compact oriented 3-manifold has a model. -/
theorem nonempty_levelModel [T2Space N] [CompactSpace N] (o : ManifoldOrientation (𝓡 3) N)
    {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) : Nonempty (LevelModel o g) :=
  nonempty_levelModel_of_isCompact o hg hreg one_pos
    (isClosed_le hg.continuous.abs continuous_const).isCompact

variable {o : ManifoldOrientation (𝓡 3) N} {g : N → ℝ} (m : LevelModel o g)

/-- The collar is an open embedding. -/
theorem LevelModel.isOpenEmbedding : IsOpenEmbedding m.collar :=
  .of_continuous_injective_isOpenMap m.isLocalDiffeomorph.contMDiff.continuous m.injective
    m.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

/-- Time zero of the collar is the zero level. -/
theorem LevelModel.range_zero : range (fun p => m.collar (p, 0)) = {x | g x = 0} := by
  refine Subset.antisymm (range_subset_iff.2 fun p => (m.zero_iff p 0).2 rfl) fun x hx => ?_
  obtain ⟨⟨p, t⟩, rfl⟩ := m.zeros_subset hx
  obtain rfl := (m.zero_iff p t).1 hx
  exact ⟨p, rfl⟩

/-- Time zero of the collar is a homeomorphism of the surface onto the zero level. -/
def LevelModel.zeroHomeomorph : m.surface.carrier ≃ₜ {x | g x = 0} :=
  ((m.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph).trans
    (Homeomorph.setCongr m.range_zero)

/-- A diffeomorphism of two level surfaces extends along the collars to a germ keeping sides. -/
theorem LevelModel.exists_isSideGerm {N' : Type} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {o' : ManifoldOrientation (𝓡 3) N'} {g' : N' → ℝ} (m' : LevelModel o' g')
    (φ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m'.surface.carrier) [Nonempty m.surface.carrier] :
    ∃ ψ : OpenPartialHomeomorph N N', IsSideGerm g g' ψ ∧ ψ.source = range m.collar ∧
      ∀ p t, ψ (m.collar (p, t)) = m'.collar (φ p, t) := by
  have : Nonempty m'.surface.carrier := ⟨φ (Classical.arbitrary _)⟩
  let A : OpenPartialHomeomorph (m.surface.carrier × ℝ) N :=
    m.isOpenEmbedding.toOpenPartialHomeomorph _
  let Q := φ.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  let B : OpenPartialHomeomorph (m.surface.carrier × ℝ) N' :=
    (m'.isOpenEmbedding.comp Q.isOpenEmbedding).toOpenPartialHomeomorph _
  let ψ := A.symm.trans B
  have hψ : ∀ q, ψ (m.collar q) = m'.collar (Q q) := fun q => by
    change B (A.symm (A q)) = _
    rw [A.left_inv (mem_univ q)]
    rfl
  have hB : ∀ q, B.symm (m'.collar (Q q)) = q := fun q => B.left_inv (mem_univ q)
  have hsource : ψ.source = range m.collar := by
    ext x
    simp [ψ, A, B]
  have hQ : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ Q :=
    (φ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hQ' : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ Q.symm :=
    (φ.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨ψ, ⟨fun x hx => ?_, fun y hy => ?_, ?_, ?_, fun x hx => ?_⟩, hsource,
    fun p t => hψ (p, t)⟩
  · obtain ⟨q, rfl⟩ := hsource.subset hx
    obtain ⟨F, hqF, hF⟩ := m.isLocalDiffeomorph q
    have hev : ∀ᶠ y in 𝓝 (m.collar q), ψ y = m'.collar (Q (F.symm y)) := by
      filter_upwards [F.open_target.mem_nhds (hF hqF ▸ F.map_source hqF)] with y hy
      have h1 : m.collar (F.symm y) = y := (hF (F.map_target hy)).trans (F.right_inv hy)
      exact (congrArg ψ h1).symm.trans (hψ (F.symm y))
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.congr_of_eventuallyEq ?_ hev)
    exact (m'.isLocalDiffeomorph.contMDiff.comp hQ).contMDiffAt.comp _
      (F.contMDiffOn_invFun.contMDiffAt (F.open_target.mem_nhds (hF hqF ▸ F.map_source hqF)))
  · obtain ⟨q, rfl⟩ : y ∈ range m'.collar := by
      have := ψ.map_target hy
      obtain ⟨q, hq⟩ := hsource.subset this
      exact ⟨Q q, by rw [← hψ, hq, ψ.right_inv hy]⟩
    obtain ⟨F, hqF, hF⟩ := m'.isLocalDiffeomorph q
    have hev : ∀ᶠ z in 𝓝 (m'.collar q), ψ.symm z = m.collar (Q.symm (F.symm z)) := by
      filter_upwards [F.open_target.mem_nhds (hF hqF ▸ F.map_source hqF)] with z hz
      have h1 : m'.collar (F.symm z) = z := (hF (F.map_target hz)).trans (F.right_inv hz)
      change A (B.symm z) = _
      conv_lhs => rw [← h1, ← Q.apply_symm_apply (F.symm z)]
      exact congrArg A (hB _)
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.congr_of_eventuallyEq ?_ hev)
    exact (m.isLocalDiffeomorph.contMDiff.comp hQ').contMDiffAt.comp _
      (F.contMDiffOn_invFun.contMDiffAt (F.open_target.mem_nhds (hF hqF ▸ F.map_source hqF)))
  · rw [← m.range_zero, hsource]
    exact range_subset_iff.2 fun p => mem_range_self _
  · rw [← m.range_zero, ← m'.range_zero, ← range_comp]
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨φ p, (hψ (p, 0)).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨φ.symm p, (hψ (φ.symm p, 0)).trans (congrArg (fun z => m'.collar (z, 0))
        (φ.apply_symm_apply p))⟩
  · obtain ⟨⟨p, t⟩, rfl⟩ := hsource.subset hx
    rw [hψ]
    exact (m'.pos_iff _ t).trans (m.pos_iff p t).symm

end Canon.Chartwise
