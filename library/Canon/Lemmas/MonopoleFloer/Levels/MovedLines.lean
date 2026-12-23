/-
Continuation maps of moving cylinders whose lines are moved.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Control
import Canon.Lemmas.MonopoleFloer.Levels.LinePaths
import Canon.Lemmas.MonopoleFloer.Levels.NearHomotopies
import Canon.Lemmas.MonopoleFloer.Levels.PathEquations
import Canon.Lemmas.MonopoleFloer.Levels.StandardLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Transport
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Regular

/-!
# Moving a line

Standard equations on two moving cylinders with the same ends have homotopic continuation maps, up
to a sign.  For the spin-c structures of all lines between the two are isomorphic to that of the
first one for other metrics, which gives a path of equations on the first cylinder.  All equations
on the way are near the one-forms of the path of data on the lines between, and so any control of
solutions holds for the entries of the homotopy.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_sub_eq`: the homotopy.
-/

open MonopoleFloer Set Manifold WithLp
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SpincBundle.Continuation

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

/-- Besides the perturbations of the ends, the equations are perturbed by a form. -/
private abbrev IsPlain {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : S.Family Λ)
    (W : S.Ends N ε) : Prop :=
  P.IsOver W ∧ ∀ m, ∃ k, P.neckTerm m = W.endTerm k

/-- Differences of forms. -/
private theorem isForm_sub {φ ζ : M → PairSpace} (h : S.IsForm φ) (h' : S.IsForm ζ) :
    S.IsForm fun x => φ x - ζ x := by
  refine ⟨h.isSmooth.sub h'.isSmooth, h.hasCompactSupport.sub h'.hasCompactSupport, fun x => ?_⟩
  exact ⟨(congrArg₂ (· - ·) (h.eq_zero x).1 (h'.eq_zero x).1).trans (sub_zero 0),
    (congrArg₂ (· - ·) (h.eq_zero x).2 (h'.eq_zero x).2).trans (sub_zero 0)⟩

/-- Equations with given metrics and self-dual forms. -/
private theorem exists_isPlain [Finite κ] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (hp : ∀ l x, ((G l).toFun x).PosDef) (h1 : ∀ l x, 0 < W.time x → (G l).toFun x = 1)
    {ζ : Λ → M → PairSpace} (hζ : ∀ k, ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
      (fun z : Λ × M => S.targets.read k (ζ z.1) z.2) (univ ×ˢ T.source k))
    (h0 : ∀ l x, (ζ l x).fst 0 = 0 ∧ (ζ l x).snd = 0) {K : Set M} (hK : IsCompact K)
    (hζK : ∀ l x, x ∉ K → ζ l x = 0) :
    ∃ Z : S.Family Λ, IsPlain Z W ∧ Z.metric = G ∧ Z.form = ζ := by
  obtain ⟨Z, hZ, -, -, h4⟩ := W.exists_isOver Λ (G := 1) (fun _ => .one) fun _ _ => .of_forall
    fun _ => rfl
  refine ⟨{ Z with
    metric := G
    isSmoothFamily_metric := hG
    core := {x | W.time x ≤ 0} ∪ K
    isCompact_core := (W.isEndSystem.isCompact_le 0).union hK
    metric_eq_one := fun l x hx => h1 l x (not_le.1 fun h => hx (.inl h))
    form := ζ
    contMDiffOn_form := hζ
    isForm := h0
    form_eq_zero := fun l x hx => hζK l x fun h => hx (.inr h)
    support_subset := fun m => .inr fun l l' => ?_
    isSeparated := fun l x => ?_ },
    ⟨⟨hp, hZ.exists_endTerm, hZ.isInner, hZ.disjoint⟩, h4⟩, rfl, rfl⟩
  · obtain ⟨k, hk⟩ := h4 m
    rw [hZ.coefficient_eq_one hk]
    rfl
  · have hc : Continuous fun z : Λ × M => W.time z.2 :=
      W.isEndSystem.contMDiff.continuous.comp continuous_snd
    rcases lt_or_ge 0 (W.time x) with hx | hx
    · left
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (show 0 < W.time (l, x).2 from hx)]
        with z hz using h1 z.1 z.2 hz
    · right
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
        (show W.time (l, x).2 < 1 from hx.trans_lt one_pos)] with z hz m
      obtain ⟨k, hk⟩ := h4 m
      exact .inr fun h => (SpincBundle.Ends.mem_of_mem_support_endTerm (hk ▸ h)).2.not_gt hz

/-- **A path of equations** that follows a given one between two others for the same metrics. -/
private theorem exists_plainPath [T2Space M] {Z : S.Family ℝ} {Q B : S.Family Unit}
    (hZ : IsPlain Z W) (hQ : IsPlain Q W) (hB : IsPlain B W) (h0 : Z.metric 0 = Q.metric ())
    (h1 : Z.metric 1 = B.metric ()) :
    ∃ A : S.Family ℝ, IsPlain A W ∧ A.AgreesAt 0 Q () ∧ A.AgreesAt 1 B () ∧ ∀ z,
      ∃ l ∈ Icc (0 : ℝ) 1, ∃ c ∈ Icc (0 : ℝ) 1, A.metric z = Z.metric l ∧
        (l = 0 ∧ (∀ x, A.form z x = (1 - c) • Z.form 0 x + c • Q.form () x) ∨
          (∀ x, A.form z x = Z.form l x) ∨
          l = 1 ∧ ∀ x, A.form z x = (1 - c) • Z.form 1 x + c • B.form () x) := by
  let ψ (l : ℝ) : ℝ := Real.smoothTransition (3 * l - 1)
  let α (l : ℝ) : ℝ := 1 - Real.smoothTransition (3 * l)
  let β (l : ℝ) : ℝ := Real.smoothTransition (3 * l - 2)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hα : ContDiff ℝ ∞ α :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ0 {l : ℝ} (hl : l ≤ 1 / 3) : ψ l = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ1 {l : ℝ} (hl : 2 / 3 ≤ l) : ψ l = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hα0 {l : ℝ} (hl : 1 / 3 ≤ l) : α l = 0 :=
    sub_eq_zero.2 (Real.smoothTransition.one_of_one_le (by linarith)).symm
  have hβ0 {l : ℝ} (hl : l ≤ 2 / 3) : β l = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  let A := ((Z.comp hψ).addForm hα (isForm_sub (Q.isForm_form ()) (Z.isForm_form 0))).addForm hβ
    (isForm_sub (B.isForm_form ()) (Z.isForm_form 1))
  have hA : IsPlain A W := ⟨⟨fun l => hZ.1.posDef (ψ l), (hZ.1.comp hψ).exists_endTerm,
    hZ.1.isInner, hZ.1.disjoint⟩, hZ.2⟩
  have hAf (l : ℝ) (x : M) : A.form l x = Z.form (ψ l) x +
      α l • (Q.form () x - Z.form 0 x) + β l • (B.form () x - Z.form 1 x) := rfl
  have h2 {l : ℝ} {D : S.Family Unit} (hD : IsPlain D W) (h : ∀ x, A.form l x = D.form () x) :
      A.term l = D.term () := funext₂ fun v x => by
    rw [hA.1.term_eq fun m hm => absurd (hA.2 m) (not_exists.2 hm),
      hD.1.term_eq fun m hm => absurd (hD.2 m) (not_exists.2 hm), h]
  refine ⟨A, hA, ⟨?_, h2 hQ fun x => ?_⟩, ⟨?_, h2 hB fun x => ?_⟩, fun z => ?_⟩
  · exact (congrArg Z.metric (hψ0 (by norm_num))).trans h0
  · have h4 : α 0 = 1 := by simp [α]
    rw [hAf, h4, hψ0 (by norm_num), hβ0 (by norm_num)]
    module
  · exact (congrArg Z.metric (hψ1 (by norm_num))).trans h1
  · have h4 : β 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    rw [hAf, h4, hψ1 (by norm_num), hα0 (by norm_num)]
    module
  have hl : ψ z ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rcases le_total z (1 / 3) with hz1 | hz1
  · refine ⟨ψ z, hl, α z, ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _
      (Real.smoothTransition.nonneg _)⟩, rfl, .inl ⟨hψ0 hz1, fun x => ?_⟩⟩
    rw [hAf, hψ0 hz1, hβ0 (hz1.trans (by norm_num))]
    module
  rcases le_total z (2 / 3) with hz2 | hz2
  · refine ⟨ψ z, hl, 0, ⟨le_rfl, zero_le_one⟩, rfl, .inr (.inl fun x => ?_)⟩
    rw [hAf, hα0 hz1, hβ0 hz2]
    module
  · refine ⟨ψ z, hl, β z, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl,
      .inr (.inr ⟨hψ1 hz2, fun x => ?_⟩)⟩
    rw [hAf, hψ1 hz2, hα0 hz1]
    module

end Families

section Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T} {F : S'.Transport S}

/-- Corresponding equations have corresponding self-dual forms. -/
private theorem value_form {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ}
    {W' : S'.Ends N ε} {W : S.Ends N ε} {θ} (h : F.IsFlat W' W θ) {P' : S'.Family Unit}
    {P : S.Family Unit} (hP' : IsPlain P' W') (hP : IsPlain P W) (hc : F.Carries P' P) (x : M') :
    F.value x (P.form () (F.map x)) = P'.form () x := by
  have h0 : S.pairs.IsSmooth (0 : M → PairSpace) := MetricBundle.isSmooth_zero
  have h1 := hc.term_eq () x h0
  rw [hP'.1.term_eq fun m hm => absurd (hP'.2 m) (not_exists.2 hm),
    hP.1.term_eq fun m hm => absurd (hP.2 m) (not_exists.2 hm), map_add] at h1
  have h2 : (∑ᶠ k, (W'.endTerm k).term (W'.endTerm k).weight (F.carry 0) x) =
      F.value x (∑ᶠ k, (W.endTerm k).term (W.endTerm k).weight 0 (F.map x)) := by
    simp only [h.term_carry h0]
    exact (map_finsum (F.value x) (toFinite _)).symm
  rw [h2] at h1
  exact (add_right_cancel h1).symm

end Values

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' : ℝ} {L L' : TimeLine s s'} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

section Ends

variable {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
  {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'}
  {hr : ((P.datum s).perturb hq).IsRegular} {d : ((P.datum s).perturb hq).OrientationData}
  {hr' : ((P.datum s').perturb hq').IsRegular} {d' : ((P.datum s').perturb hq').OrientationData}

/-- On the ends the line does not move. -/
private theorem bound_lt_abs {x : ℝ × Y} (hx : 0 < (P.ends L hr d hr' d').time x) :
    L.bound < |x.1| := by
  obtain ⟨k, p, hp, rfl⟩ := (P.ends L hr d hr' d').isEndSystem.exists_map_eq hx
  have h1 := ((P.ends L hr d hr' d').mem_source_map k p).1 hp
  rcases k with k | k
  · have h2 : 0 < -1 * p.1 := h1
    have h3 : (((P.ends L hr d hr' d').toEnds.map (.inl k)) p).1 = p.1 + -1 * L.bound := rfl
    rw [lt_abs]
    right
    linarith [h3]
  · have h2 : 0 < 1 * p.1 := h1
    have h3 : (((P.ends L hr d hr' d').toEnds.map (.inr k)) p).1 = p.1 + 1 * L.bound := rfl
    rw [lt_abs]
    left
    linarith [h3]

/-- Monopoles for equations on `L` are monopoles on another line. -/
private theorem of_transport {M : TimeLine s s'} {F : (P.line M).Transport (P.line L)}
    (hF : ∀ x, F.map x = x) {θ} (hθ : F.IsFlat (P.ends M hr d hr' d') (P.ends L hr d hr' d') θ)
    {A : (P.line L).Family Unit} (hA : IsPlain A (P.ends L hr d hr' d'))
    (hm : A.metric () = F.metric) {j : ℤ} {a b v} {p : Prop}
    (h : ∀ {B : (P.line M).Family Unit}, IsPlain B (P.ends M hr d hr' d') → B.metric () = 1 →
      (∀ x, B.form () x = F.value x (A.form () x)) → ∀ {v},
        v ∈ withLimits (SpincBundle.Ends.toEnd (P.ends M hr d hr' d')) (limits a b) →
        (B.problem fun _ _ => ()).IsSolution ((), v) →
        (B.problem fun _ _ => ()).HasDimension ((), v) j → p)
    (hv : v ∈ withLimits (SpincBundle.Ends.toEnd (P.ends L hr d hr' d')) (limits a b))
    (h1 : (A.problem fun _ _ => ()).IsSolution ((), v))
    (h2 : (A.problem fun _ _ => ()).HasDimension ((), v) j) : p := by
  obtain ⟨B, h3, h4, h5, h6⟩ := hθ.exists_carries_left hA.1 hm hA.2
  let e := h4.transfer.isomorphism
  refine h ⟨h3, h5⟩ (h4.metric_eq_one ()) (fun x => ?_) (v := F.carry v)
    ((hθ.carry_mem_withLimits_iff h1.isField.1).2 hv) ((e.isSolution_iff () v).2 h1)
    ((e.hasDimension_iff h1).2 h2)
  rw [h6, hF]

end Ends

/-- Equations between two near ones, with a further small form. -/
private theorem exists_isNearTerm (P : DataPath Y) (t : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
    ∀ {s s' : ℝ} {L : TimeLine s s'}, (∀ τ, |L.toFun τ - t| ≤ δ) →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} {hr d hr' d'} {ρ : ℝ}
        {n n' : ℕ} {C Q R : (P.line L).Family Unit},
        let W := P.ends (hq := hq) (hq' := hq') L hr d hr' d'
        IsPlain C W → IsPlain Q W → IsPlain R W →
        P.IsNearTerm L q q' ρ n (C.term ()) → P.IsNearTerm L q q' ρ n' (Q.term ()) →
        ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → ∀ {η : ℝ × Y → PairSpace} {a : ℝ}, (P.line L).IsForm η →
          tsupport η ⊆ Icc a (a + 1) ×ˢ univ → (∀ x, ‖η x‖ ≤ δ) →
          (∀ x, R.form () x = (1 - c) • C.form () x + c • Q.form () x + η x) →
            P.IsNearTerm L q q' (ρ + ε) (n + 1 + (n' + 1)) (R.term ()) := by
  obtain ⟨δ, hδ, h⟩ := exists_isNearTerm_add (Λ := Unit) P t hε
  refine ⟨δ, hδ, ?_⟩
  intro s s' L hL q q' hq hq' hr d hr' d' ρ n n' C Q R W hC hQ hR h1 h2 c hc η a hη ha hηδ hf
  have h3 (C : (P.line L).Family Unit) (v : ℝ × Y → PairSpace) (x : ℝ × Y) :
      (C.addForm (b := fun _ => 1) contDiff_const hη).term () v x = C.term () v x + η x :=
    (C.addForm_term contDiff_const hη () v x).trans (congrArg _ (one_smul ℝ (η x)))
  have h4 {C : (P.line L).Family Unit} {n : ℕ} (h1 : P.IsNearTerm L q q' ρ n (C.term ())) :
      P.IsNearTerm L q q' (ρ + ε) (n + 1)
        ((C.addForm (b := fun _ => 1) contDiff_const hη).term ()) :=
    (funext₂ (h3 C) : _ = fun v x => C.term () v x + η x) ▸ h hL h1 hη ha hηδ
  have h5 {C : (P.line L).Family Unit} (hC : IsPlain C W) (v : ℝ × Y → PairSpace) (x : ℝ × Y) :
      C.term () v x = C.form () x + ∑ᶠ k, (W.endTerm k).term (W.endTerm k).weight v x :=
    hC.1.term_eq (fun m hm => absurd (hC.2 m) (not_exists.2 hm)) v x
  refine (funext₂ fun v x => (h5 hR v x).trans (Eq.trans ?_ (congrArg₂ (fun y z =>
    (1 - c) • y + c • z) ((h3 C v x).trans (congrArg (· + _) (h5 hC v x)))
      ((h3 Q v x).trans (congrArg (· + _) (h5 hQ v x)))).symm) : R.term () = _) ▸
        (h4 h1).combine (h4 h2) hc
  refine (congrArg (· + _) (hf x)).trans ?_
  module

/-- The perturbations of the ends are near the forms of the path. -/
private theorem isNearForm_ends {ρ : ℝ} {n : ℕ} {T : (ℝ × Y → PairSpace) → ℝ × Y → PairSpace}
    (h : P.IsNearTerm L q q' ρ n T) : (∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) ∧
      ∀ x, IsSmoothField x → P.IsNearForm s' ρ x (q' x) := by
  obtain ⟨p, -, hp, c, h1, h2, -⟩ := h
  obtain ⟨A, hA⟩ := (finite_range c).bddBelow
  obtain ⟨B, hB⟩ := (finite_range c).bddAbove
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h4, h5⟩ := (h1 (A - 1) fun i => by linarith [hA ⟨i, rfl⟩]).2 (A - 1) self_mem_Iic
    have h6 := hp (A - 1) x hx
    rwa [h4, h5] at h6
  · obtain ⟨h4, h5⟩ := (h2 (B + 2) fun i => by linarith [hB ⟨i, rfl⟩]).2 (B + 2) self_mem_Ici
    have h6 := hp (B + 2) x hx
    rwa [h4, h5] at h6

/-- Small forms on the other side of an isomorphism. -/
private theorem isForm_value {M : TimeLine s s'} (F : (P.line M).Transport (P.line L))
    (hF : ∀ x, F.map x = x) {η : ℝ × Y → PairSpace} (hη : (P.line L).IsForm η) :
    (P.line M).IsForm (fun x => F.value x (η x)) ∧
      tsupport (fun x => F.value x (η x)) ⊆ tsupport η ∧ ∀ x, ‖F.value x (η x)‖ = ‖η x‖ := by
  have h1 : Function.support (fun x => F.value x (η x)) ⊆ Function.support η := fun x hx h =>
    hx ((congrArg (F.value x) h).trans (map_zero _))
  refine ⟨by simpa only [hF] using F.isForm_value_iff.2 hη, closure_mono h1, fun x =>
    ((turnIsometry (F.phase x)).norm_map _).trans ((F.rotation.target (F.map x)).norm_map _)⟩

/-- **The limits of monopoles are controlled** if the equations lie between two near ones, up to a
small form. -/
private theorem exists_control {t : ℝ} {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass →
    D'.CriticalClass → Prop} (hR : P.IsControl t R) (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0,
    ∀ {s s'} {M : TimeLine s s'}, (∀ τ, |M.toFun τ - t| ≤ ρ ∧ |deriv M.toFun τ| ≤ ρ) →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} {hr d hr' d'} {j k : ℕ}
        {C D A : (P.line M).Family Unit}, let W := P.ends (hq := hq) (hq' := hq') M hr d hr' d'
        IsPlain C W → IsPlain D W → IsPlain A W → A.metric () = 1 →
        P.IsNearTerm M q q' ρ j (C.term ()) → P.IsNearTerm M q q' ρ k (D.term ()) → j + k ≤ n →
        ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 → ∀ {ζ : ℝ × Y → PairSpace} {r : ℝ}, (P.line M).IsForm ζ →
          tsupport ζ ⊆ Icc r (r + 1) ×ˢ univ → (∀ x, ‖ζ x‖ ≤ ρ) →
          (∀ x, A.form () x = (1 - c) • C.form () x + c • D.form () x + ζ x) → ∀ {a b v},
            v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits a b) →
            (A.problem fun _ _ => ()).IsSolution ((), v) →
            (A.problem fun _ _ => ()).HasDimension ((), v) (-1) →
              R (P.counted hr d).toSliceDatum (P.counted hr' d').toSliceDatum 1 η a b := by
  obtain ⟨ρ, hρ, h1⟩ := hR.of_solution (n + 2) hη
  obtain ⟨δ, hδ, h2⟩ := exists_isNearTerm P t (half_pos hρ)
  have e1 : min (ρ / 2) δ ≤ ρ / 2 := min_le_left _ _
  have e2 : min (ρ / 2) δ ≤ δ := min_le_right _ _
  refine ⟨min (ρ / 2) δ, lt_min (half_pos hρ) hδ, ?_⟩
  intro s s' M hM q q' hq hq' hr d hr' d' j k C D A W hC hD hA hA1 hCn hDn hn c hc ζ r hζ hr0 hζδ hf
    a b v hv h3 h4
  exact h1 M (fun τ => ⟨(hM τ).1.trans (e1.trans (half_le_self hρ.le)),
    (hM τ).2.trans (e1.trans (half_le_self hρ.le))⟩) hr d hr' d' hA1 hA.1.isCylindrical
    ((h2 (fun τ => (hM τ).1.trans e2) hC hD hA hCn hDn hc hζ hr0 (fun x => (hζδ x).trans e2)
      hf).mono (by linarith) (by omega)) (by norm_num) hv h3 h4

/-- **The equations of the lines between two others, on the first one.** -/
private theorem exists_lines (P : DataPath Y) (t : ℝ) : ∃ δ > 0, ∀ {s s'} {L L' : TimeLine s s'}
    (hb : L.bound = L'.bound) {ρ : ℝ} {m : ℕ}, L.IsSlow t ρ m → L'.IsSlow t ρ m → ρ ≤ δ →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} hr d hr' d',
        (∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) →
        (∀ x, IsSmoothField x → P.IsNearForm s' ρ x (q' x)) → ∃ Z : (P.line L).Family ℝ,
          IsPlain Z (P.ends (hq := hq) (hq' := hq') L hr d hr' d') ∧ Z.metric 0 = 1 ∧
          (∃ C : (P.line L).Family Unit, IsPlain C (P.ends L hr d hr' d') ∧
            P.IsNearTerm L q q' ρ (m + 2) (C.term ()) ∧ ∀ x, Z.form 0 x = C.form () x) ∧
          ∀ l ∈ Icc (0 : ℝ) 1, ∃ (F : (P.line (L.between L' hb l)).Transport (P.line L)) (θ : _)
            (C : (P.line (L.between L' hb l)).Family Unit), F.metric = Z.metric l ∧
            (∀ x, F.map x = x) ∧
            F.IsFlat (P.ends (L.between L' hb l) hr d hr' d') (P.ends L hr d hr' d') θ ∧
            IsPlain C (P.ends (L.between L' hb l) hr d hr' d') ∧
            P.IsNearTerm (L.between L' hb l) q q' ρ (m + m + 2) (C.term ()) ∧
            ∀ x, F.value x (Z.form l x) = C.form () x := by
  obtain ⟨δ, hδ, h1⟩ := P.exists_formFamily t
  refine ⟨δ, hδ, ?_⟩
  intro s s' L L' hb ρ m hL hL' hρ q q' hq hq' hr d hr' d' hn hn'
  let φ (τ : ℝ) : ℝ := 1 - Real.smoothTransition (-τ - L.bound - 1) -
    Real.smoothTransition (τ - L.bound - 1)
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))).sub
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hφr (τ : ℝ) (hτ : L.bound + 2 < |τ|) : φ τ = 0 := by
    have h4 := L.one_le_bound
    rcases lt_abs.1 hτ with h5 | h5
    · simp only [φ]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
      norm_num
    · simp only [φ]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
  obtain ⟨Q, hQp, hQ1, hF⟩ := h1 L L' hb (fun τ => (hL.norm_sub_le τ).trans hρ)
    (fun τ => (hL'.norm_sub_le τ).trans hρ) hφ (.intro (isCompact_Icc (a := -(L.bound + 2))
      (b := L.bound + 2)) fun τ hτ => hφr τ (not_le.1 fun h => hτ (abs_le.1 h)))
  obtain ⟨Z, hZ, hZm, hZf⟩ := exists_isPlain (W := P.ends (hq := hq) (hq' := hq') L hr d hr' d')
    Q.isSmoothFamily_metric hQp (fun l x hx => (hQ1 l x (.inr (bound_lt_abs (P := P) hx))).1)
    Q.contMDiffOn_form Q.isForm Q.isCompact_core fun l x hx => Q.form_eq_zero l hx
  refine ⟨Z, hZ, (congrFun hZm 0).trans (MetricFrame.Stretch.ext (funext fun x =>
    (hQ1 0 x (.inl rfl)).1)), ?_, fun l hl => ?_⟩
  · obtain ⟨c, hc⟩ := hL.exists_eq
    obtain ⟨C, -, hC, hCe, hCf, hCn, -⟩ := P.exists_isOver_form (hq := hq) (hq' := hq') L hr d hr'
      d' hn hn' hc
    exact ⟨C, ⟨hC, hCe⟩, hCn, fun x => (congrFun (congrFun hZf 0) x).trans
      ((hQ1 0 x (.inl rfl)).2.trans (congrFun hCf x).symm)⟩
  · obtain ⟨F, hFm, -, hFx, hFv, hFf⟩ := hF l hl
    obtain ⟨θ, hθ⟩ := hFf hq hq'
    obtain ⟨c, hc⟩ := (hL.between hL' hb hl).exists_eq
    obtain ⟨C, -, hC, hCe, hCf, hCn, -⟩ := P.exists_isOver_form (hq := hq) (hq' := hq')
      (L.between L' hb l) hr d hr' d' hn hn' hc
    exact ⟨F, θ, C, hFm.trans (congrFun hZm l).symm, hFx, hθ, ⟨hC, hCe⟩, hCn, fun x =>
      (congrArg (F.value x) (congrFun (congrFun hZf l) x)).trans
        ((hFv x).trans (congrFun hCf x).symm)⟩

/-- Moving a line to the last one of the lines between it and another one. -/
private theorem exists_sub_eq_between {t : ℝ} {R : ∀ D D' : SliceDatum, ℤ → ℝ →
    D.CriticalClass → D'.CriticalClass → Prop} (hR : P.IsControl t R) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ {s s'} (L L' : TimeLine s s') (hb : L.bound = L'.bound), L.IsSlow t ρ m →
      L'.IsSlow t ρ m → ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} hr d hr' d' {Q Q'}
        (h : P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ (m + 3) Q)
        (h' : P.IsStandard (L.between L' hb 1) hr d hr' d' ρ (m + 3) Q'), ∃ (χ : ℤˣ)
        (H : ((P.counted hr d).CriticalClass →₀ ℤ) →ₗ[ℤ] ((P.counted hr' d').CriticalClass →₀ ℤ)),
        map _ h'.isOver.isCylindrical - χ • map _ h.isOver.isCylindrical =
            H ∘ₗ (P.counted hr d).differential + (P.counted hr' d').differential ∘ₗ H ∧
          ∀ a b, H (.single a 1) b ≠ 0 →
            R (P.counted hr d).toSliceDatum (P.counted hr' d').toSliceDatum 1 η a b := by
  obtain ⟨ρ₁, hρ₁, h1⟩ := exists_control hR (4 * m + 5) hη
  obtain ⟨ρ₂, hρ₂, h2⟩ := exists_lines P t
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun {s s'} L L' hb hL hL' {q q' hq hq'} hr d hr' d' {Q Q'} h
    h' => ?_⟩
  set ρ := min ρ₁ ρ₂
  have e1 : ρ ≤ ρ₁ := min_le_left _ _
  obtain ⟨hn, hn'⟩ := isNearForm_ends h.isNearTerm
  obtain ⟨Z, hZ, hZ0, ⟨C₀, hC₀, hn₀, hf₀⟩, hF⟩ := h2 hb hL hL' (min_le_right _ _) hr d hr' d' hn hn'
  obtain ⟨F, θ, C₁, hFm, hFx, hθ, hC₁, hn₁, hf₁⟩ := hF 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨B, hB, hBc, hBe, -⟩ := hθ.exists_carries h'.isOver h'.metric_eq_one h'.exists_eq_endTerm
  obtain ⟨χ, hχ⟩ := hθ.exists_hasSign (N := P.counted hr d) (N' := P.counted hr' d')
  have hBm : Z.metric 1 = B.metric () := hFm.symm.trans (hBc.metric_eq ()).symm
  obtain ⟨A, hA, hA0, hA1, hAz⟩ := exists_plainPath hZ ⟨h.isOver, h.exists_eq_endTerm⟩ ⟨hB, hBe⟩
    (hZ0.trans h.metric_eq_one.symm) hBm
  have hd (i) : Disjoint (Icc 0 1 ×ˢ univ) (A.neckTerm i).support := by
    obtain ⟨k, hk⟩ := hA.2 i
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h3 := (SpincBundle.Ends.mem_of_mem_support_endTerm (hk ▸ hx')).2
    have h4 := bound_lt_abs (P := P) (one_pos.trans_le h3)
    exact (h4.trans_le ((abs_of_nonneg hx.1.1).trans_le hx.1.2)).not_ge L.one_le_bound
  obtain ⟨H, hH, hH'⟩ := P.exists_map_sub_eq_of_hasNecks hA.1.hasNecks zero_lt_one hd
    h.isOver.isCylindrical hB.isCylindrical hA0 hA1
    (fun x z hz A hA hA' hi => h.isRegularOver.isRegularTo x z ⟨hz.1, hz.2, by simp⟩ A hA hA'
      (hi.trans two_pos.le))
    (fun x z hz A hA hA' hi => (hθ.isRegularOver hB hBc h'.isRegularOver).isRegularTo x z
      ⟨hz.1, hz.2, by simp⟩ A hA hA' (hi.trans two_pos.le)) hρ₁
  refine ⟨χ, χ • H, ?_, fun a b hab => ?_⟩
  · rw [hχ h'.isOver.isCylindrical hB.isCylindrical hBc, ← smul_sub, hH]
    rcases Int.units_eq_one_or χ with rfl | rfl <;> simp [LinearMap.neg_comp, LinearMap.comp_neg]
  obtain ⟨z, -, ζ, hζ, hr0, hζδ, v, hv, h5, h6⟩ := hH' a b fun h0 => hab (by
    rcases Int.units_eq_one_or χ with rfl | rfl <;> simp [h0])
  obtain ⟨l, hl, c, hc, hzl, hz⟩ := hAz z
  let S := (A.comp (f := fun _ : Unit => z) contDiff_const).addForm (b := fun _ => 1)
    contDiff_const hζ
  have hS : IsPlain S (P.ends L hr d hr' d') := ⟨⟨fun _ => hA.1.posDef z,
    (hA.1.comp contDiff_const).exists_endTerm, hA.1.isInner, hA.1.disjoint⟩, hA.2⟩
  have hSf (x : ℝ × Y) : S.form () x = A.form z x + ζ x :=
    congrArg (A.form z x + ·) (one_smul ℝ (ζ x))
  have hr1 : tsupport ζ ⊆ Icc (0 : ℝ) (0 + 1) ×ˢ univ := by rwa [zero_add]
  have hM {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (τ : ℝ) : |(L.between L' hb l).toFun τ - t| ≤ ρ₁ ∧
      |deriv (L.between L' hb l).toFun τ| ≤ ρ₁ :=
    have h3 := hL.between hL' hb hl
    ⟨(h3.norm_sub_le τ).trans e1, (h3.norm_deriv_le τ).trans e1⟩
  rcases hz with ⟨rfl, hz⟩ | hz | ⟨rfl, hz⟩
  · -- the line is still `L`
    exact h1 (fun τ => ⟨(hL.norm_sub_le τ).trans e1, (hL.norm_deriv_le τ).trans e1⟩) hC₀
      ⟨h.isOver, h.exists_eq_endTerm⟩ hS (hzl.trans hZ0) (hn₀.mono e1 le_rfl)
      (h.isNearTerm.mono e1 le_rfl) (by omega) hc hζ hr1 hζδ
      (fun x => (hSf x).trans (congrArg (· + ζ x) ((hz x).trans (congrArg (fun y => (1 - c) • y + _)
        (hf₀ x))))) hv h5 h6
  · obtain ⟨F, θ, C, hFm, hFx, hθ, hC, hCn, hCf⟩ := hF l hl
    obtain ⟨i1, i2, i3⟩ := isForm_value F hFx hζ
    refine of_transport hFx hθ hS (hzl.trans hFm.symm) (fun {B} hB hm hf {v} hv h5 h6 =>
      h1 (hM hl) hC hC hB hm (hCn.mono e1 le_rfl) (hCn.mono e1 le_rfl) (by omega)
        ⟨le_rfl, zero_le_one⟩ i1 (i2.trans hr1) (fun x => (i3 x).trans_le (hζδ x))
        (fun x => (hf x).trans ((congrArg (F.value x) ((hSf x).trans (congrArg (· + ζ x)
          (hz x)))).trans ?_)) hv h5 h6) hv h5 h6
    refine (map_add (F.value x) _ _).trans (congrArg (· + F.value x (ζ x)) ((hCf x).trans ?_))
    module
  · obtain ⟨i1, i2, i3⟩ := isForm_value F hFx hζ
    have h7 (x : ℝ × Y) : F.value x (B.form () x) = Q'.form () x :=
      (congrArg (fun y => F.value x (B.form () y)) (hFx x)).symm.trans
        (value_form hθ ⟨h'.isOver, h'.exists_eq_endTerm⟩ ⟨hB, hBe⟩ hBc x)
    refine of_transport hFx hθ hS (hzl.trans hFm.symm) (fun {B'} hB' hm hf {v} hv h5 h6 =>
      h1 (hM hl) hC₁ ⟨h'.isOver, h'.exists_eq_endTerm⟩ hB' hm (hn₁.mono e1 le_rfl)
        (h'.isNearTerm.mono e1 le_rfl) (by omega) hc i1 (i2.trans hr1)
        (fun x => (i3 x).trans_le (hζδ x)) (fun x => (hf x).trans ((congrArg (F.value x)
          ((hSf x).trans (congrArg (· + ζ x) (hz x)))).trans ?_)) hv h5 h6) hv h5 h6
    refine (map_add (F.value x) _ _).trans (congrArg (· + F.value x (ζ x)) ?_)
    refine (map_add (F.value x) _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · exact (map_smul (F.value x) _ _).trans (congrArg ((1 - c) • ·) (hf₁ x))
    · exact (map_smul (F.value x) _ _).trans (congrArg (c • ·) (h7 x))

/-- **Moving a line** changes the continuation map by a homotopy and perhaps the sign, and the
entries of the homotopy are controlled. -/
theorem exists_sub_eq {t : ℝ} {R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass →
    D'.CriticalClass → Prop} (hR : P.IsControl t R) (m : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0,
    ∀ {s s'} (L L' : TimeLine s s'), L.bound = L'.bound → L.IsSlow t ρ m → L'.IsSlow t ρ m →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} hr d hr' d' {Q Q'}
        (h : P.IsStandard (hq := hq) (hq' := hq') L hr d hr' d' ρ (m + 3) Q)
        (h' : P.IsStandard L' hr d hr' d' ρ (m + 3) Q'), ∃ (χ : ℤˣ)
        (H : ((P.counted hr d).CriticalClass →₀ ℤ) →ₗ[ℤ] ((P.counted hr' d').CriticalClass →₀ ℤ)),
        map _ h'.isOver.isCylindrical - χ • map _ h.isOver.isCylindrical =
            H ∘ₗ (P.counted hr d).differential + (P.counted hr' d').differential ∘ₗ H ∧
          ∀ a b, H (.single a 1) b ≠ 0 →
            R (P.counted hr d).toSliceDatum (P.counted hr' d').toSliceDatum 1 η a b := by
  obtain ⟨ρ, hρ, h⟩ := exists_sub_eq_between hR m hη
  refine ⟨ρ, hρ, fun {s s'} L L' hb hL hL' => ?_⟩
  have h1 := @h s s' L L' hb hL hL'
  rwa [TimeLine.between_one hb] at h1

end DataPath

end FurtherProofs.MonopoleKnot
