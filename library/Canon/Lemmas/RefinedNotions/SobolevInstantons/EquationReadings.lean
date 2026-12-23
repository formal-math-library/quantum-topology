/-
The equation of a cobordism of singular instanton homology over its orbifold, at each point.
-/
import Canon.Lemmas.RefinedNotions.SobolevInstantons.Basic
import Canon.Lemmas.FurtherProofs.Excision.CobordismSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsValues
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FormFamilies

/-!
# The equation of a cobordism at each point

The left side `F⁺ + V` of the perturbed equation over a cobordism with data of singular instanton
homology is at each point the left side of the equation over the orbifold with its ends.

## Main results

* `RefinedNotions.selfDualCurvature_read`: the curvature over a bifold with ends.
* `RefinedNotions.readValue_perturb`: the perturbation of a cobordism.
* `RefinedNotions.exists_enorm_equation_le`: the left side of the equation at a point.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set InstantonWeb FarTopology.Excision FarTopology.Excision.CobordismData
open FarTopology.Excision.EndsFormUnique (twoForm_eq)
open GaugeAnalysis (isConnection_add isOneForm_sub)
open FurtherProofs FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace RefinedNotions

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions}
  {δ : ℝ}

/-- **The self-dual curvature** over the orbifold. -/
theorem selfDualCurvature_read (m : D.Model ho hA S δ) {B : FrameOneForm A}
    (hB : P.IsConnection B) (a : Fin 3) (x : Bifold A) :
    m.bundle.selfDualCurvature (m.read (B - m.form)) a x =
      m.readValue (0, curvature B) x a.succ := by
  have h1 := m.isBundleMap.selfDualCurvature_eq
    (fun x _ => m.isBundleMap.mem_specialOrthogonalGroup m.isIsometry (mem_univ x)) (mem_univ x)
      ((isSmooth_toForm g ho hA m.isConnection (isOneForm_sub hB m.isConnection)).isDiffAt x) a
  simp only [Pi.zero_apply, add_zero] at h1
  rw [m.readValue_apply_succ]
  refine h1.trans (congrArg _ (Finset.sum_congr rfl fun b _ => congrArg _ ?_))
  exact congrArg (PropertyP.selfDual · b)
    (funext₂ fun j k => curvature_toForm g ho hA m.isConnection hB j k x)

end Model

variable {L L' : TwistedLink} [Nonempty L.Y] [Nonempty L'.Y] {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄}
  {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄} {hα : X.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : X.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (X.slices α β e).quaternions}
  {δ : ℝ} [LindelofSpace W]

/-- **The perturbation** of a cobordism over its orbifold. -/
theorem readValue_perturb (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)
    {Q : (Bifold X.atlas → FormSpace) → Bifold X.atlas → FormSpace}
    (hQ : m.IsTermOf Q (X.endTerm α β)) {B : FrameOneForm X.atlas} (hB : c.bundle.IsConnection B) :
    m.readValue (0, X.perturb α β c B) = Q (m.read (B - m.form)) := by
  obtain ⟨h₁, h₂, hs, h0, hl', hr'⟩ := X.isEndsForm_perturb hα hβ hB
  set V := X.perturb α β c B
  let D := X.bifoldEnds hα hβ
  have h1 (e : Fin 1 ⊕ Fin 1) {t : ℝ} (ht : 1 < Sum.elim (fun _ => -1) (fun _ => 1) e * t)
      {i : (X.slices α β e).atlas.Index} {x : Coord 3} (hx : x ∈ (X.slices α β e).atlas.domain i) :
      (2 : ℝ) • timeContraction (D.index e) V t i x =
        X.endTerm α β e t (slicePart (D.index e) B t) i x := by
    rcases e with j | j
    · exact (congrArg ((2 : ℝ) • ·) (hl' i t (by linarith [show 1 < -1 * t from ht]) x hx).2).trans
        (smul_inv_smul₀ two_ne_zero _)
    · exact (congrArg ((2 : ℝ) • ·) (hr' i t (by linarith [show 1 < 1 * t from ht]) x hx).2).trans
        (smul_inv_smul₀ two_ne_zero _)
  funext x
  by_cases hx : m.ends.time x ≤ 0
  · rw [(hQ B hB).1 x hx]
    suffices h : ∃ i, ∃ z ∈ X.atlas.domain i, X.atlas.chart i z = x ∧ V i z = 0 by
      obtain ⟨i, z, hz, rfl, hV⟩ := h
      obtain ⟨C, hC⟩ := (m.isReadAt_readValue hz).exists_orderSize_le m.isSmooth_readValue 0
      have h2 := hC.self_of_nhds ⟨(0, V), h₁, h₂, hs⟩
      have h3 : ‖iteratedFDeriv ℝ 0 (fun z => ((0 : FrameZeroForm X.atlas) i z, V i z)) z‖ₑ =
          0 := by
        rw [← ofReal_norm, norm_iteratedFDeriv_zero, hV]
        simp
      rw [zero_add, Finset.sum_range_one, h3, mul_zero] at h2
      exact enorm_eq_zero.1 (le_zero_iff.1 h2)
    by_cases hi : ∃ e, ∃ p : ℝ × (X.slices α β e).Space,
      1 < Sum.elim (fun _ => -1) (fun _ => 1) e * p.1 ∧ D.collar e p = x
    · obtain ⟨e, ⟨t, y⟩, ht, rfl⟩ := hi
      obtain ⟨i, y, hy, rfl⟩ := (X.slices α β e).atlas.exists_chart y
      refine ⟨D.index e i, timeCons t y, (D.isPiece e).timeCons_mem ht hy,
        (D.isPiece e).chart_timeCons i ht hy, ?_⟩
      have h2 := h1 e ht hy
      rw [X.endTerm_eq_zero] at h2
      · have h3 (μ : Fin 3) : V (D.index e i) (timeCons t y) 0 μ.succ = 0 :=
          ((smul_eq_zero (R := ℝ) (M := End3)).1 (congrFun h2 μ)).resolve_left two_ne_zero
        have h4 (μ ν : Fin 4) : V (D.index e i) (timeCons t y) ν μ =
            -V (D.index e i) (timeCons t y) μ ν := h₂.2.2.2.1 _ _ μ ν
        have h5 := hs _ _ ((D.isPiece e).timeCons_mem ht hy)
        have h6 (z : Coord 4) (i : X.atlas.Index) (μ ν : Fin 4) :
            selfDual X.metric 0 i z μ ν = 0 := by simp [selfDual, FlatModel.smul_zero_end]
        rcases e with e | e
        · exact twoForm_eq X.leftEnd (show t < -1 by linarith [show 1 < -1 * t from ht]) hy
            (γ := 0) h4 (fun _ _ => neg_zero.symm) h5 (h6 _ _) h3
        · exact twoForm_eq X.rightEnd (show 1 < t by linarith [show 1 < 1 * t from ht]) hy
            (γ := 0) h4 (fun _ _ => neg_zero.symm) h5 (h6 _ _) h3
      · have h3 := (m.time_collar_pos_iff hδ e ht).not.1 hx.not_gt
        linarith
    · obtain ⟨i, z, hz, rfl⟩ := X.atlas.exists_chart x
      refine ⟨i, z, hz, rfl, (h0 i z hz ?_ ?_).2⟩
      · rintro ⟨p, hp, hpz⟩
        exact hi ⟨.inl 0, p, show 1 < -1 * p.1 by linarith [show p.1 < -1 from hp.1], hpz⟩
      · rintro ⟨p, hp, hpz⟩
        exact hi ⟨.inr 0, p, show 1 < 1 * p.1 by linarith [show 1 < p.1 from hp.1], hpz⟩
  · obtain ⟨e, p, hp, rfl⟩ := m.ends.isEndSystem.exists_map_eq (not_le.1 hx)
    have hp' := ((m.ends.endAt e).mem_source_map p).1 hp
    have ht : 1 < Sum.elim (fun _ => -1) (fun _ => 1) e * D.time δ e p.1 := by
      rw [D.sign_mul_time]
      linarith
    refine (m.readValue_map h₁ h₂ hs e hp').trans (Eq.trans ?_ ((hQ B hB).2 e p hp').symm)
    have h2 := toForm_congr (X.slices α β e).metric (X.slices α β e).convex_domain
      (b := (2 : ℝ) • timeContraction (D.index e) V (D.time δ e p.1)) fun i x hx => h1 e ht hx
    exact PiLp.ext (Fin.cases ((congrArg Neg.neg (map_zero ParallelFrame.spinCLM)).trans neg_zero)
      fun k => congrArg (fun f : (X.slices α β e).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
        f p.2 k) h2)

variable [MeasurableSpace W] [BorelSpace W]

/-- **The left side of the equation at a point** is bounded by its components in a chart. -/
theorem exists_enorm_equation_le (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)
    {P : FurtherProofs.Orbifold.Perturbation m.bundle}
    (hP : m.IsTermOf P.toFun (X.endTerm α β)) (x : Bifold X.atlas) :
    ∃ i z, ∃ C : ℝ≥0, ∀ u, c.bundle.IsOneForm u →
      ‖P.equation (m.read (c.form + u - m.form)) x‖ₑ ≤
        C * ‖valueAt (equationAt X α β c u) i z‖ₑ := by
  obtain ⟨i, z, hz, rfl⟩ := X.atlas.exists_chart x
  obtain ⟨C, hC⟩ := (m.isReadAt_readValue hz).exists_orderSize_le m.isSmooth_readValue 0
  refine ⟨i, z, C, fun u hu => ?_⟩
  have hB := isConnection_add c.isConnection hu
  set B := c.form + u
  obtain ⟨h₀, hV, hVs, -⟩ := X.isEndsForm_perturb hα hβ hB
  have hA := m.isConnection_read (isOneForm_sub hB m.isConnection)
  set γ : FrameTwoForm X.atlas := fun i => (X.atlas.domain i).indicator (curvature B i)
  have hw : c.bundle.IsTwoForm (γ + (1 : ℝ) • X.perturb α β c B) :=
    Official.isTwoForm_add_smul (isTwoForm_curvature X.metric X.isOriented X.isConvex hB) hV 1
  have h1 (y : Bifold X.atlas) : P.equation (m.read (B - m.form)) y =
      m.readValue (0, γ + (1 : ℝ) • X.perturb α β c B) y := by
    have h2 : ((0, γ + (1 : ℝ) • X.perturb α β c B) :
        FrameZeroForm X.atlas × FrameTwoForm X.atlas) = (0, γ) + (0, X.perturb α β c B) :=
      Prod.ext (zero_add 0).symm (congrArg (γ + ·) (one_smul ℝ (X.perturb α β c B)))
    rw [h2, m.readValue_add, readValue_perturb hδ hδ' m hP hB]
    refine PiLp.ext (Fin.cases ?_ fun k => ?_)
    · have h3 : toSection (0 : FrameZeroForm X.atlas) y = 0 := map_zero ParallelFrame.spinCLM
      show 0 + _ = m.readValue (0, γ) y 0 + _
      rw [m.readValue_apply_zero, h3, map_zero, neg_zero]
    · show m.bundle.selfDualCurvature (m.read (B - m.form)) k y + _ =
        m.readValue (0, γ) y k.succ + _
      rw [selfDualCurvature_read m hB k y, m.readValue_apply_succ, m.readValue_apply_succ,
        toTwoForm_congr X.metric X.isConvex (β := curvature B) (β' := γ) fun i x hx =>
          (indicator_of_mem hx _).symm]
  obtain ⟨v, hv⟩ := m.exists_readValue_eq (y := P.equation (m.read (B - m.form)))
    ((QuaternionBundle.isSmooth_selfDualCurvature hA.1).add (P.isSmooth hA)) fun y k =>
      (congrArg (fun q : FormSpace => (q k).re) (h1 y)).trans (m.re_readValue _ y k)
  have h2 : v.1.1 = 0 := by
    have h3 : toSection v.1.1 = toSection 0 := funext fun y => by
      have h4 := congrArg (fun q : FormSpace => q 0) ((congrFun hv y).trans (h1 y))
      rw [m.readValue_apply_zero, m.readValue_apply_zero, neg_inj] at h4
      exact (m.turn y).symm.injective h4
    rw [← ofSection_toSection v.2.1, h3, ofSection_toSection h₀]
  have h3 : valueAt v.1 i z = valueAt (equationAt X α β c u) i z := by
    refine Prod.ext (congrFun₂ h2 i z) (funext₂ fun μ ν => ?_)
    have h4 := (m.readValue_succ_eq_iff (v := v.1) (w := (0, γ + (1 : ℝ) • X.perturb α β c B))
      v.2.2.1 hw hz).1 (fun k => congrArg (fun q : FormSpace => q k.succ)
        ((congrFun hv _).trans (h1 _))) μ ν
    rw [v.2.2.2 i z hz, Official.selfDual_add_smul, hVs i z hz, one_smul] at h4
    refine h4.trans (Eq.trans ?_ (if_pos hz).symm)
    simp only [γ, selfDual, indicator_of_mem hz]
    rfl
  have h4 := hC.self_of_nhds v
  have h5 : ‖iteratedFDeriv ℝ 0 (fun z => (v.1.1 i z, v.1.2 i z)) z‖ₑ =
      ‖valueAt (equationAt X α β c u) i z‖ₑ := by
    rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm, ← h3]
    rfl
  rw [zero_add, Finset.sum_range_one, h5, hv] at h4
  exact h4

end RefinedNotions
