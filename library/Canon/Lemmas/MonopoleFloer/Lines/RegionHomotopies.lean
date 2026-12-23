/-
Homotopies between maps that count solutions in a region.
-/
import Canon.Lemmas.MonopoleFloer.Lines.CurveClocks
import Canon.Lemmas.MonopoleFloer.Lines.FunctionalChains
import Canon.Lemmas.MonopoleFloer.Lines.ShortStepMaps
import Canon.Lemmas.MonopoleFloer.Lines.StillTrajectories
import Canon.Lemmas.MonopoleFloer.Lines.UniqueCounts
import Canon.Lemmas.MonopoleFloer.Lines.WeightedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Homotopies

/-!
# Homotopies of count maps

Two weighted paths of perturbations with the same ends are joined by a homotopy.  If the monopoles
along it keep a region and do not raise labels, then the maps which count the monopoles in the
region differ by a boundary, as far as one label is concerned.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.HasFallingLabels.exists_le`: labels and the
  functional along chains of trajectories.
* `FurtherProofs.MonopoleKnot.DataPath.exists_countMap_eq_add`: **the homotopy**.
-/

open Filter Finsupp Manifold Module MonopoleFloer Relation Set
open Real (smoothTransition)
open FurtherProofs.AdmissibleFloer (mapOfMatrix)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Labels and the functional along chains of trajectories**, for the same representatives. -/
theorem SliceDatum.LabelledDatum.HasFallingLabels.exists_le {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X : D.LabelledDatum lab a}
    {l m : GradedLabel A} (hX : X.HasFallingLabels l)
    (hlab : IsLabelling D.isLocalFrameOn D.field lab) (hm : m ≤ l)
    {g g' : X.toChange.datum.CriticalClass} {k k' : ℤ}
    (h : ReflTransGen X.counted.IsLower (g, k) (g', k')) {x : MonopoleFloer.Field D.Slice}
    (hx : x ∈ lab m) (hgx : g.IsRepresentedBy x) :
    ∃ m' ≤ m, ∃ y ∈ lab m', g'.IsRepresentedBy y ∧
      X.toChange.datum.functional y ≤ X.toChange.datum.functional x ∧
      ∀ d, X.toChange.datum.HasDegree x d → X.toChange.datum.HasDegree y (d - (k - k')) := by
  obtain ⟨y, hy, h1, h2⟩ := exists_functional_le_of_isLower (D := X.toChange.datum) h hgx
  obtain ⟨m', hm', ⟨z, hz, hgz⟩, h3⟩ := hX hm ⟨x, hx, hgx⟩ h
  refine ⟨m', hm', y, ?_, hy, h1, h2⟩
  obtain ⟨γ, hγ, rfl⟩ := hgz.iff.1 hy
  obtain ⟨σ, -, hσ⟩ := hlab.exists_gaugeField_mem hγ
  have hzs := hgz.isMonopole.smooth
  have h4 := hσ _ _ hz hzs
  obtain ⟨d, hd⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum)
    hgx.isMonopole.smooth)
  obtain ⟨e, he⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hzs)
  have h5 := X.hasClusters.eq_of_mem hgx hd hx
  have h6 := X.hasClusters.eq_of_mem hgz he hz
  have h7 := X.hasClusters.eq_of_mem hy (h2 d hd) h4
  rwa [GradedLabel.ext (h7.1.symm.trans h6.1) (by omega)] at h4

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' : (P.datum s).LabelledDatum lab a} {W : (P.still s).Continuation X.counted X'.counted}
  {r r' : ℝ} {l : GradedLabel A} {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- No label lies between a label and itself. -/
private theorem eq_of_le_of_label_eq {m m' : GradedLabel A} (h : m' ≤ m) (hm : m ≤ l)
    (hl : m'.label = l.label) : m = l := by
  obtain rfl | h1 := h.trans hm
  exacts [hm.antisymm h, (h1.1.ne (congrArg A hl)).elim]

/-- **Labels do not rise along solutions** of dimension minus one in a region. -/
private theorem KeepsRegion.exists_le {b : (ℝ → MonopoleFloer.Field Y) → ℝ}
    (h : KeepsRegion X X' l p b) (hW : HasTimes W r r') {F : (P.still s).Family Unit}
    (hFW : F.IsCylindrical W) (hF : IsEquationOf F () p)
    (hb : (P.still s).theory.IsCondition fun (_ : Unit) v => b ((P.datum s).pathEquiv.symm v).2)
    {m : GradedLabel A} (hm : m ≤ l) {g : X.toChange.datum.CriticalClass}
    {g' : X'.toChange.datum.CriticalClass} (hg : ∃ y ∈ lab m, g.IsRepresentedBy y)
    {v : ℝ × Y → PairSpace}
    (hv : v ∈ withLimits (SpincBundle.Ends.toEnd W) (SpincBundle.Continuation.limits g g'))
    (hv' : (F.problem fun _ _ => ()).IsSolution ((), v))
    (hd : (F.problem fun _ _ => ()).HasDimension ((), v) (-1))
    (hbv : b ((P.datum s).pathEquiv.symm v).2 < 0) :
    ∃ m' ≤ m, ∃ y ∈ lab m', g'.IsRepresentedBy y := by
  obtain ⟨x, hx, hgx⟩ := hg
  obtain ⟨z, y, hz, hzx, hzy, hy, hzv, h1⟩ := hW.exists_isFlowOn hFW hF hv hv' hgx
  obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps
    (D := X.toChange.datum) hgx.isMonopole.smooth)
  have h2 := hb.eq_of_isGaugeEquivalent () hv'.isField hzv
  simp only [Equiv.symm_apply_apply] at h2
  have hx' := hgx.isMonopole.toIsStationary
  have hy' := hy.isMonopole.toIsStationary
  obtain ⟨m', hm', hym, -⟩ := h hz hzx hzy hx' hy' hx' hy' le_rfl le_rfl hk (h1 hd hk) le_rfl hm hx
    (h2.symm.trans_lt hbv).le le_rfl hx
  exact ⟨m', hm', y, hym, hy⟩

/-- **Monopoles along a homotopy stay in a region**, if they keep it. -/
private theorem staysIn (hW : HasTimes W r r') {F : (P.still s).Family (Unit × ℝ)}
    (hFW : F.HasRegularSlices W fun _ _ => ())
    {q : Unit × ℝ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hF : ∀ θ, IsEquationOf F θ (q θ)) {c : Unit × ℝ → (ℝ → MonopoleFloer.Field Y) → ℝ}
    (hc : (P.still s).theory.IsCondition fun θ v => c θ ((P.datum s).pathEquiv.symm v).2)
    (hlab : IsLabelling (P.datum s).isLocalFrameOn (P.datum s).field lab)
    (hX : X.HasFallingLabels l) (hX' : X'.HasFallingLabels l)
    (h : ∀ θ, KeepsRegion X X' l (q θ) (c θ)) {σ : X.toChange.datum.CriticalClass}
    (hσ : ∃ y ∈ lab l, σ.IsRepresentedBy y) {g : X'.toChange.datum.CriticalClass}
    (hg : X'.label g = l.label) :
    W.StaysIn σ g F fun θ v => c θ ((P.datum s).pathEquiv.symm v).2 := by
  intro θ _ a₁ a₂ d v ⟨k, hk, hk'⟩ hv hcv
  obtain ⟨x₀, hx₀, hσx⟩ := hσ
  obtain ⟨m, hm, x, hx, hgx, h1, h2⟩ := hX.exists_le hlab le_rfl hk hx₀ hσx
  obtain ⟨z, y, hz, hzx, hzy, hy, hzv, h3⟩ :=
    hW.exists_isFlowOn_of_mem_solutions hFW (hF _) hv hgx
  obtain ⟨y₀, hy₀, h4, h5⟩ :=
    SliceDatum.exists_functional_le_of_isLower (D := X'.toChange.datum) hk' hy
  obtain ⟨e, he⟩ := SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps
    (D := X.toChange.datum) hσx.isMonopole.smooth)
  have h6 := hc.eq_of_isGaugeEquivalent ((), θ) hv.1.isField hzv
  simp only [Equiv.symm_apply_apply] at h6
  obtain ⟨m', hm', hym, h7⟩ := h _ hz hzx hzy hgx.isMonopole.toIsStationary
    hy.isMonopole.toIsStationary hσx.isMonopole.toIsStationary hy₀.isMonopole.toIsStationary h1 h4
    he (h5 _ (h3 _ (h2 _ he))) (by
      rw [finrank_prod, finrank_zero_of_subsingleton, finrank_self]
      push_cast
      linarith) le_rfl hx₀ (h6.symm.trans_le hcv) hm hx
  obtain ⟨m'', hm'', hgm, -⟩ := hX' (hm'.trans hm) ⟨y, hym, hy⟩ hk'
  exact h6.trans_lt (h7 (eq_of_le_of_label_eq hm'' (hm'.trans hm)
    ((SliceDatum.LabelledDatum.label_eq hgm).symm.trans hg)))

/-- A value of a linear map is zero if it is so for all generators that matter. -/
private theorem apply_eq_zero {α β : Type*} (T : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) {v : α →₀ ℤ} {g : β}
    (h : ∀ a, v a ≠ 0 → T (single a 1) g = 0) : T v g = 0 := by
  conv_lhs => rw [← v.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [← mul_one (v a), ← smul_eq_mul, ← smul_single, map_smul, Finsupp.smul_apply,
    h a (mem_support_iff.1 ha), smul_zero]

/-- Two families with the same equations. -/
private theorem IsEquationOf.problem_eq {F F' : (P.still s).Family Unit} (hF : IsEquationOf F () p)
    (hF' : IsEquationOf F' () p) :
    F.problem (fun _ _ => ()) = F'.problem fun _ _ => () := by
  have h1 : F.metric = F'.metric := funext fun _ => hF.metric_eq_one.trans hF'.metric_eq_one.symm
  have h2 : F.term = F'.term := funext₂ fun _ v => (hF.term_eq v).trans (hF'.term_eq v).symm
  simp only [SpincBundle.Family.problem, h1, h2]

/-- **Homotopies and labels.**  Two maps differ by a homotopy, which does not raise labels.  Then
they differ by a boundary on generators with the label `l`. -/
private theorem exists_eq_add_of_homotopy (hX : X.HasFallingLabels l) (hX' : X'.HasFallingLabels l)
    {σ : X.toChange.datum.CriticalClass} (hσ : ∃ y ∈ lab l, σ.IsRepresentedBy y)
    (hσ' : ∀ g, X.label g = l.label → g = σ)
    {f f' H : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)}
    (hH : ∀ {m : GradedLabel A} {a c}, m ≤ l → (∃ y ∈ lab m, a.IsRepresentedBy y) →
      H (single a 1) c ≠ 0 → ∃ m' ≤ m, ∃ y ∈ lab m', c.IsRepresentedBy y)
    (h : ∀ g, X'.label g = l.label → f' (single σ 1) g - f (single σ 1) g =
      H (X.counted.differential (single σ 1)) g + X'.counted.differential (H (single σ 1)) g) :
    ∃ w : X'.toChange.datum.CriticalClass →₀ ℤ, (∀ g, w g ≠ 0 → X'.label g = l.label) ∧
      ∀ g, X'.label g = l.label →
        f' (single σ 1) g = f (single σ 1) g + X'.counted.differential w g := by
  classical
  let w := (H (single σ 1)).filter fun c => X'.label c = l.label
  refine ⟨w, fun g hg => by_contra fun h1 => hg (filter_apply_neg _ _ h1), fun g hg => ?_⟩
  have h1 : H (X.counted.differential (single σ 1)) g = 0 := apply_eq_zero H fun a ha => by
    by_contra hac
    obtain ⟨y, z, w, hy, hz, hw, h1⟩ :=
      SliceDatum.LabelledDatum.exists_isFlowLine_of_differential ha
    obtain ⟨m, hm, ham, h2⟩ := hX le_rfl hσ
      (.single ⟨y, z, w, hy, hz, hw, h1⟩ : ReflTransGen X.counted.IsLower (σ, 1) (a, 0))
    obtain ⟨m', hm', hgm⟩ := hH hm ham hac
    obtain rfl := eq_of_le_of_label_eq hm' hm
      ((SliceDatum.LabelledDatum.label_eq hgm).symm.trans hg)
    obtain rfl := hσ' a (SliceDatum.LabelledDatum.label_eq ham)
    omega
  have h2 : X'.counted.differential (H (single σ 1)) g = X'.counted.differential w g := by
    refine sub_eq_zero.1 ((congrFun (congrArg DFunLike.coe
      (map_sub X'.counted.differential (H (single σ 1)) w)) g).symm.trans ?_)
    refine apply_eq_zero _ fun c hc => by_contra fun hcg => hc ?_
    refine (Finsupp.sub_apply _ _ c).trans (sub_eq_zero.2 ?_)
    by_cases hHc : H (single σ 1) c = 0
    · exact hHc.trans (((filter_apply _ _ c).trans (if_congr Iff.rfl hHc rfl)).trans
        (ite_self 0)).symm
    obtain ⟨y, z, w', hy, hz, hw, h3⟩ :=
      SliceDatum.LabelledDatum.exists_isFlowLine_of_differential hcg
    obtain ⟨m, hm, hcm⟩ := hH le_rfl hσ hHc
    obtain ⟨m', hm', hgm, -⟩ := hX' hm hcm
      (.single ⟨y, z, w', hy, hz, hw, h3⟩ : ReflTransGen X'.counted.IsLower (c, 1) (g, 0))
    obtain rfl := eq_of_le_of_label_eq hm' hm
      ((SliceDatum.LabelledDatum.label_eq hgm).symm.trans hg)
    have h4 : X'.label c = m.label := SliceDatum.LabelledDatum.label_eq hcm
    exact (filter_apply_pos (fun c => X'.label c = m.label) (H (single σ 1)) h4).symm
  linarith [h g hg]

/-- **Homotopies of count maps.**  Count maps for two weighted paths with the same ends differ by a
boundary, between generators with the label `l`, if the monopoles in between keep the region. -/
theorem exists_countMap_eq_add [MeasurableSpace Y] [BorelSpace Y] {R R' : ℝ}
    (hp : IsWeightedPath X X' R p) {p' : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp' : IsWeightedPath X X' R' p') {w : ℝ → ℝ → Y → Fin 3 → ℝ}
    (hw : IsSmoothFunctionFamily fun x : ℝ × ℝ => w x.1 x.2) {C : ℝ}
    (hwC : ∀ u t, C < |t| → w u t = 0) (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    {b : ℝ → (ℝ → MonopoleFloer.Field Y) → ℝ}
    (hb : (P.still s).theory.IsCondition fun u v => b u ((P.datum s).pathEquiv.symm v).2)
    (hlab : IsLabelling (P.datum s).isLocalFrameOn (P.datum s).field lab)
    (hX : X.HasFallingLabels l) (hX' : X'.HasFallingLabels l)
    {σ : X.toChange.datum.CriticalClass} (hσ : ∃ y ∈ lab l, σ.IsRepresentedBy y)
    (hσ' : ∀ g, X.label g = l.label → g = σ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ ζ, IsSmallForm (P.frame s) ε (fun _ : Fin 1 => 0) ζ →
      KeepsPairs X X' (mixedPath p p' u (w u + ζ)) ∧
        KeepsRegion X X' l (mixedPath p p' u (w u + ζ)) (b u)) {f f'}
    (hf : IsCountMap X X' p (b 0) f) (hf' : IsCountMap X X' p' (b 1) f') :
    ∃ w : X'.toChange.datum.CriticalClass →₀ ℤ, (∀ g, w g ≠ 0 → X'.label g = l.label) ∧
      ∀ g, X'.label g = l.label →
        f' (single σ 1) g = f (single σ 1) g + X'.counted.differential w g := by
  borelize Y
  obtain ⟨r, r', W, F₀, hF₀W, η, hW, hη, hF₀, hF₀r, -⟩ := id hf
  obtain ⟨t, t', W', F₁, hF₁W, -, hW', -, hF₁, hF₁r, -⟩ := id hf'
  -- the equations along the homotopy
  let φ (θ : Unit × ℝ) : ℝ := smoothTransition ((1 + θ.2) / 2)
  have hφ : ContDiff ℝ ∞ φ := smoothTransition.contDiff.comp (by fun_prop)
  have hφI (θ) : φ θ ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hφ0 : φ ((), (((-1 : ℤˣ) : ℤ) : ℝ)) = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have hφ1 : φ ((), (((1 : ℤˣ) : ℤ) : ℝ)) = 1 := smoothTransition.one_of_one_le (by norm_num)
  let q (ζ : ℝ → Y → Fin 3 → ℝ) (θ : Unit × ℝ) := mixedPath p p' (φ θ) (w (φ θ) + ζ)
  have hwφ : ContMDiff (𝓘(ℝ, Unit × ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun z : (Unit × ℝ) × ℝ × Y => w (φ z.1) z.2.1 z.2.2 :=
    hw.comp (((hφ.contMDiff.comp contMDiff_fst).prodMk_space
      (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd))
  obtain ⟨F, hFW, hF, hFs⟩ := hW.exists_isEquationOf_lineMap hp hp' hφ (w := fun θ => w (φ θ)) hwφ
    fun θ => hwC (φ θ)
  replace hF (θ) : IsEquationOf F θ (q 0 θ) :=
    (congrArg (fun v => IsEquationOf F θ (mixedPath p p' (φ θ) v)) (add_zero (w (φ θ)))).mpr (hF θ)
  -- small forms may be added
  let K : Set (ℝ × Y) := Icc (1 / 4) (3 / 4) ×ˢ univ
  let c : Fin 1 → ℝ := fun _ => 0
  have hK : K ⊆ (⋃ i, Icc (c i) (c i + 1)) ×ˢ univ := prod_mono_left fun t ht =>
    mem_iUnion.2 ⟨0, show (0 : ℝ) ≤ t by linarith [ht.1], show t ≤ 0 + 1 by linarith [ht.2]⟩
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hA := isFormRange_inter_image (P := P.restPath s) (L := .rest le_rfl) (P.isLocalFrameOn s) hK
    (SpincBundle.isFormRange_norm_le (P.still s) K one_pos) hε
  have h0 : IsSmallForm (P.frame s) ε c (0 : ℝ → Y → Fin 3 → ℝ) := by
    refine ⟨contMDiff_const, fun j k t _ => ?_, fun _ => rfl⟩
    exact (congrArg (fieldNorm (P.frame s) k) (timeDeriv_eq_zero (z := fun _ => 0)
      (.of_forall fun _ => rfl) j)).trans_le ((fieldNorm_zero_right k).trans_le hε.le)
  have hk {ζ} (hζ : IsSmallForm (P.frame s) ε c ζ) {G : (P.still s).Family (Unit × ℝ)}
      (hG : ∀ θ, IsEquationOf G θ (q ζ θ)) : G.KeepsAllowed W :=
    fun θ v x hv hvx hx hax =>
      (h (φ θ) (hφI θ) ζ hζ).1 hW (F := G.comp (f := fun _ : Unit => θ) contDiff_const)
        ⟨(hG θ).1, (hG θ).2⟩ () v x ⟨hv.isField, hv.equation_eq_zero, rfl⟩ hvx hx hax
  have hFW' : F.HasRegularEnds W fun _ _ => () :=
    ⟨hasRegularSlices_still hFW.toIsCylindrical, hk h0 hF⟩
  have hKI : K ⊆ Ioo 0 1 ×ˢ univ := Set.prod_mono_left (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hKF (m) : Disjoint K (F.neckTerm m).support := (hFs m).mono_left hKI
  have hKU (U : Set (ℝ × Y)) (hU : IsClopen U) (hU' : U.Nonempty) : (U ∩ interior K).Nonempty := by
    rw [hU.eq_univ hU', univ_inter, interior_prod_eq, interior_Icc, interior_univ]
    exact (nonempty_Ioo.2 (by norm_num)).prod univ_nonempty
  have hA' {ν} (hν : (P.still s).IsForm ν) (hνA : ν ∈ formPath (P.restPath s)
      (.rest le_rfl) '' {b | IsSmallForm (P.frame s) ε c b}) : ∃ ζ, IsSmallForm (P.frame s) ε c ζ ∧
        ∀ θ, IsEquationOf (F.addForm (b := fun _ => 1) contDiff_const hν) θ (q ζ θ) := by
    obtain ⟨ζ, hζ, rfl⟩ := hνA
    refine ⟨ζ, hζ, fun θ => ?_⟩
    refine (congrArg (IsEquationOf _ θ) (funext₂ fun t x => ?_)).mp
      ((hF θ).addForm (c := fun _ => 1) contDiff_const (w := ζ) hν)
    show (1 - φ θ) • p t x + φ θ • p' t x + (w (φ θ) t + 0, 0) + ((1 : ℝ) • ζ t, 0) =
      (1 - φ θ) • p t x + φ θ • p' t x + (w (φ θ) t + ζ t, 0)
    rw [one_smul, add_zero, add_assoc]
    exact congrArg (fun v : MonopoleFloer.Field Y => (1 - φ θ) • p t x + φ θ • p' t x + v)
      (Prod.ext rfl (add_zero 0) : ((w (φ θ) t, 0) : MonopoleFloer.Field Y) + (ζ t, 0) =
        (w (φ θ) t + ζ t, 0))
  -- the ends of the homotopy
  let G (i : ℤˣ) : (P.still s).Family Unit :=
    F.comp (f := fun _ => ((), ((i : ℤ) : ℝ))) contDiff_const
  have hG (i) : IsEquationOf (G i) () (q 0 ((), ((i : ℤ) : ℝ))) := ⟨(hF _).1, (hF _).2⟩
  have hGW (i) : (G i).IsCylindrical W := (hFW'.toHasRegularSlices.comp contDiff_const
    ((P.still s).theory.isCondition_of_contDiff (f := fun _ : Unit => ())
      contDiff_const)).toIsCylindrical
  have hp0 : mixedPath p p' 0 (w 0 + 0) = p := by
    funext t x
    show (1 - 0 : ℝ) • p t x + (0 : ℝ) • p' t x + (w 0 t + 0, 0) = p t x
    rw [sub_zero, one_smul, zero_smul, add_zero, add_zero, hw0]
    exact add_zero _
  have hp1 : mixedPath p p' 1 (w 1 + 0) = p' := by
    funext t x
    show (1 - 1 : ℝ) • p t x + (1 : ℝ) • p' t x + (w 1 t + 0, 0) = p' t x
    rw [sub_self, one_smul, zero_smul, zero_add, add_zero, hw1]
    exact add_zero _
  have hG0 : IsEquationOf (G (-1)) () p := (congrArg (IsEquationOf (G (-1)) ()) <|
    (congrArg (fun u => mixedPath p p' u (w u + 0)) hφ0).trans hp0).mp (hG (-1))
  have hG1 : IsEquationOf (G 1) () p' := (congrArg (IsEquationOf (G 1) ()) <|
    (congrArg (fun u => mixedPath p p' u (w u + 0)) hφ1).trans hp1).mp (hG 1)
  have hr (i : ℤˣ) (x) : ((G i).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits (SpincBundle.Ends.toEnd W) x} 0 := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · exact (congrArg₂ (fun Q B => InstantonKnot.Problem.IsRegularTo Q {z | z.2 ∈ B} 0)
        (hG1.problem_eq hF₁) ((hW'.isShift hW).withLimits_eq x)).mpr (hF₁r x)
    · exact (congrArg (InstantonKnot.Problem.IsRegularTo · _ 0) (hG0.problem_eq hF₀)).mpr (hF₀r x)
  obtain ⟨H, hH, hH'⟩ := SpincBundle.Continuation.exists_clockEntries_sub_eq (V := W) (by simp) hFW
    hFW' (b := fun θ v => b (φ θ) ((P.datum s).pathEquiv.symm v).2) (hb.precomp hφ) hKc hKF hKU
    (fun ν hν hνK => hA.eventually_smul_mem hν hνK) (fun hν _ hνA =>
      have ⟨_, h1, h2⟩ := hA' hν hνA.2
      hk h1 h2) (F := G) hGW
    (b' := fun i v => b (φ ((), ((i : ℤ) : ℝ))) ((P.datum s).pathEquiv.symm v).2)
    (fun i => ⟨⟨rfl, rfl⟩, rfl⟩) hr
  have hT0 := hf.eq ⟨r, r', W, G (-1), hGW _, η, hW, hη, hG0, hr _, congrArg (fun u => η •
    mapOfMatrix (W.clockEntries (hGW (-1)) (fun _ => ()) fun v =>
      b u ((P.datum s).pathEquiv.symm v).2)) hφ0⟩
  have hT1 := hf'.eq ⟨r, r', W, G 1, hGW _, η, hW, hη, hG1, hr _, congrArg (fun u => η •
    mapOfMatrix (W.clockEntries (hGW 1) (fun _ => ()) fun v =>
      b u ((P.datum s).pathEquiv.symm v).2)) hφ1⟩
  refine exists_eq_add_of_homotopy hX hX' hσ hσ' (H := η • H) (fun {m a c} hm ha hac => ?_)
    fun g hg => ?_
  · -- the homotopy does not raise labels
    obtain ⟨u, -, ν, hνA, hν, -, v, hv, hbv, hv', hd⟩ := hH' a c fun h2 =>
      hac ((congrArg (η • ·) h2).trans (smul_zero η))
    obtain ⟨ζ, hζ, h1⟩ := hA' hν hνA.2
    let E : (P.still s).Family Unit :=
      (F.comp (f := fun _ => ((), u)) contDiff_const).addForm (b := fun _ => 1) contDiff_const hν
    have hE : E.IsCylindrical W :=
      ((hFW.comp contDiff_const).addForm contDiff_const hν).toIsCylindrical
    have hEq : IsEquationOf E () (q ζ ((), u)) := ⟨(h1 ((), u)).1, (h1 ((), u)).2⟩
    have hE' : (P.still s).theory.IsCondition fun (_ : Unit) v =>
      b (φ ((), u)) ((P.datum s).pathEquiv.symm v).2 := hb.precomp contDiff_const
    exact KeepsRegion.exists_le (F := E) (p := q ζ ((), u)) (b := b (φ ((), u)))
      (h _ (hφI _) ζ hζ).2 hW hE hEq hE' hm ha hv hv' hd hbv
  · have h1 := hH σ g (staysIn hW hFW'.toHasRegularSlices hF (hb.precomp hφ) hlab hX hX'
      (fun θ => (h (φ θ) (hφI θ) 0 h0).2) hσ hg)
    refine (congrArg₂ (fun T T' : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
      (X'.toChange.datum.CriticalClass →₀ ℤ) => T (single σ 1) g - T' (single σ 1) g)
        hT1 hT0).trans ?_
    refine (smul_sub η _ _).symm.trans ((congrArg (η • ·) h1).trans ((smul_add η _ _).trans ?_))
    exact congrArg (η • H (X.counted.differential (single σ 1)) g + ·) (congrFun (congrArg
      DFunLike.coe (map_smul X'.counted.differential (η : ℤ) (H (single σ 1)))) g).symm

end DataPath

end FurtherProofs.MonopoleKnot
