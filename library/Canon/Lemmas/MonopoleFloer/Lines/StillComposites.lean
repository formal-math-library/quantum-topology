/-
Composites of the maps of still cylinders that count monopoles in a region.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearTerms
import Canon.Lemmas.MonopoleFloer.Lines.RegionMaps
import Canon.Lemmas.MonopoleFloer.Lines.SmallForms
import Canon.Lemmas.MonopoleFloer.Lines.StillNecks
import Canon.Lemmas.MonopoleFloer.Lines.StillTrajectories
import Canon.Lemmas.MonopoleFloer.Lines.UniqueCounts
import Canon.Lemmas.MonopoleFloer.Lines.WeightedPaths
import Canon.Lemmas.MonopoleFloer.Signs.ComplexComposites
import Canon.Lemmas.MonopoleFloer.Signs.ComplexLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Composites

/-!
# Composites on still cylinders

Equations on a still cylinder are paths of perturbations of the slice.  If one path follows another
one after a long time, then the maps which count the monopoles are composed.  The first map may
count the monopoles in a region only.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsRegionMap.frequently_isCountMap`: the composition.
-/

open Filter MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot
open SpincBundle (Ends)
open FurtherProofs.AdmissibleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' X'' : (P.datum s).LabelledDatum lab a} {R R' : ℝ}
  {p p' : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- Equations on a still cylinder which are the same up to a translation of the time. -/
private theorem isHalf_of_isEquationOf {L L' : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup L'] [NormedSpace ℝ L'] {G : (P.still s).Family L}
    {F : (P.still s).Family L'} {f : L → L'} (hG : ∀ l, IsEquationOf G l p)
    (hF : ∀ l, IsEquationOf F l p') {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)} {c : ℝ}
    (hj : ∀ x, j x = (x.1 + c, x.2)) {σ : ℝ × Y → ℝ} (hσ : ∀ t y y', σ (t, y) = σ (t, y')) {r : ℝ}
    (h : ∀ x, σ x < 2 * r → p (x.1 + c) = p' x.1) : G.IsHalf F j σ r 0 f where
  metric_eq l x _ := by
    rw [(hG l).metric_eq_one, (hF (f l)).metric_eq_one]
    rfl
  metric_eq_one l x _ := by
    rw [(hF l).metric_eq_one]
    rfl
  term_eq l u v b _ hb hu x hx := by
    have h1 : ((P.datum s).pathEquiv.symm v).2 (x.1 + c) = ((P.datum s).pathEquiv.symm u).2 x.1 :=
      SliceDatum.slices_congr fun y =>
        ((hu (x.1, y) ((hσ _ _ _).trans_lt hx)).trans (congrArg v (hj _))).symm
    refine (congrArg _ (hj x)).trans ((congrFun ((hG l).term_eq v) _).trans (Eq.trans ?_
      (congrFun ((hF (f l)).term_eq u) x).symm))
    exact congrArg₂ (fun (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) z =>
      (P.datum s).pathEquiv (0, fun _ => q z) x) (h x (hx.trans_le hb)) h1

/-- The second half of a still cylinder begins later by this time. -/
private theorem eq_of_isNeckOf {hR : 1 ≤ R} {hR' : 1 ≤ R'} {c r : ℝ}
    {N : LongNeck ((P.restPath s).lineFrame (.rest le_rfl))
      ((P.restPath s).toLine (.rest hR)).timeAfter ((P.restPath s).lineFrame (.rest le_rfl))
      ((P.restPath s).toLine (.rest hR')).timeBefore ((P.restPath s).lineFrame (.rest le_rfl)) r}
    (hN : IsNeckOf N (P.still s) (Ends.swap (stillEnds X X' hR)) (stillEnds X' X'' hR'))
    (hl : ∀ z, N.left z = z) (hr : ∀ z, N.right z = (z.1 + c, z.2)) :
    c = R + R' + 2 * r + 46 := by
  have hr0 := N.pos
  let y := Classical.arbitrary Y
  have h1 := (hasTimes_stillEnds (X := X) (X' := X') hR).map_inr (p := (3 + r, y)) (by
    show 0 < 3 + r
    linarith)
  have h2 := (hasTimes_stillEnds (X := X') (X' := X'') hR').map_inl
    (p := (3 + r - (2 * r + 6), y)) (by
      show 3 + r - (2 * r + 6) < 0
      linarith)
  have h3 := hN.apply_neck () (3 + r) y ⟨by linarith, by linarith⟩
  simp only [one_mul] at h3
  have h4 : 3 + r + (R + 20) = 3 + r - (2 * r + 6) - (R' + 20) + c := congrArg Prod.fst
    ((hl _).symm.trans ((congrArg N.left h1.symm).trans (h3.trans
      ((congrArg N.right h2).trans (hr _)))))
  linarith

private theorem isSmooth_pairI_still (u) (hu : (P.still s).pairs.IsSmooth u) :
    (P.still s).pairs.IsSmooth fun x => pairI (u x) :=
  SpincBundle.isSmooth_pairs_stretch.2
    (SliceDatum.isSmooth_pairI (SpincBundle.isSmooth_pairs_stretch.1 hu))

/-- Composites, if the ends of the halves begin at fixed times. -/
private theorem frequently_isCountMap_still [MeasurableSpace Y] [BorelSpace Y]
    (hp : IsWeightedPath X X' R p) (hp' : IsWeightedPath X' X'' R' p')
    {F F' : (P.still s).Family Unit} (hF : IsEquationOf F () p) (hF' : IsEquationOf F' () p')
    {b : (ℝ → MonopoleFloer.Field Y) → ℝ} (hb : (stillEnds X X' hp.one_le).IsRegion F fun v =>
      b ((P.datum s).pathEquiv.symm v).2)
    (hFr : F'.IsRegularOver (stillEnds X' X'' hp'.one_le) (fun _ _ => ()) univ 0) {C : ℝ}
    (hbC : ∀ v w : ℝ → MonopoleFloer.Field Y, (∀ t ≤ C, v t = w t) → b v = b w) {ε : ℝ}
    (hε : 0 < ε) (hK : ∀ᶠ c in atTop, ∀ ζ, IsSmallForm (P.frame s) ε (fun _ : Fin 1 => 0) ζ →
      KeepsPairs X X'' fun t x => joinPath p p' (R + 1) c t x + (ζ t, 0))
    {η η' : ℤˣ} (hη : (stillEnds X X' hp.one_le).IsComplexSign η)
    (hη' : (stillEnds X' X'' hp'.one_le).IsComplexSign η') :
    ∃ᶠ c in atTop, ∃ ζ, IsSmallForm (P.frame s) ε (fun _ : Fin 1 => 0) ζ ∧
      IsCountMap X X'' (fun t x => joinPath p p' (R + 1) c t x + (ζ t, 0)) b
        ((η' • (stillEnds X' X'' hp'.one_le).map hFr.hasRegularEnds.toIsCylindrical) ∘ₗ
          (η • mapOfMatrix ((stillEnds X X' hp.one_le).clockEntries
            hb.isRegularOver.hasRegularEnds.toIsCylindrical (fun _ => ())
              fun v => b ((P.datum s).pathEquiv.symm v).2))) := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  obtain ⟨c, N, hc, hN, hW⟩ := exists_isNeckOf_still (P := P) (s := s) (lab := lab) (a := a)
    hp.one_le hp'.one_le
  obtain ⟨hV, hW⟩ := hW X X' X''
  choose W hWt hWN hWo using hW
  have hcn (n : ℕ) : c n = R + R' + 2 * (n + 1) + 46 := eq_of_isNeckOf (hWN n) (hN n).1 (hN n).2
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hc.eventually hK)
  have hj (n : ℕ) : IsWeightedPath X X'' (c n + R') (joinPath p p' (R + 1) (c n)) :=
    hp.join hp' (lt_add_one R) (by linarith [hcn n])
  -- families for the joined paths
  have h1 (n : ℕ) : ∃ Q : (P.still s).Family (Unit × Unit), Q.HasNecks (W n) ∧
      (∀ l, IsEquationOf Q l (joinPath p p' (R + 1) (c n))) ∧
      ∀ i, Disjoint (Ioo (0 : ℝ) 1 ×ˢ univ) (Q.neckTerm i).support := by
    obtain ⟨Q, h1, h2, h3⟩ := (hWt n).exists_isEquationOf_lineMap (L := Unit × Unit) (hj n) (hj n)
      (φ := fun _ => 0) contDiff_const (w := fun _ _ => 0) contMDiff_const (C := 0) fun _ _ _ => rfl
    refine ⟨Q, h1, fun l => ?_, h3⟩
    have h4 (t : ℝ) (x : MonopoleFloer.Field Y) : (1 - 0 : ℝ) • joinPath p p' (R + 1) (c n) t x +
        (0 : ℝ) • joinPath p p' (R + 1) (c n) t x + (0, 0) = joinPath p p' (R + 1) (c n) t x := by
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact add_zero _
    exact (congrArg (IsEquationOf Q l) (funext₂ h4)).mp (h2 l)
  choose Q hQ hQp hQs using h1
  have h2 (n : ℕ) (hn : m ≤ n) : (Q n).KeepsAllowed (W n) := fun l v x hv => by
    have h3 := hm n hn 0 (isSmallForm_zero hε.le) (hWt n)
      (F := (Q n).comp (f := fun _ : Unit => l) contDiff_const)
      ⟨(hQp n l).metric_eq_one, fun v => ((hQp n l).term_eq v).trans ?_⟩
    · exact h3 () v x ⟨hv.isField, hv.equation_eq_zero, rfl⟩
    · exact congrArg (P.datum s).pathEquiv (Prod.ext rfl (funext fun t => (add_zero _).symm))
  have hf (k) : (Ends.swap (stillEnds X X' hp.one_le)).toEnd k =
      Ends.toEnd (stillEnds X X' hp.one_le) k.swap := by
    rcases k with k | k <;> rfl
  have hX : IsStretching atTop (fun n => N (n + m)) (Ends.swap (stillEnds X X' hp.one_le))
      (stillEnds X' X'' hp'.one_le) (fun n => W (n + m)) (fun n => Q (n + m)) F F'
      (fun _ _ _ => ((), ())) (fun _ _ => ()) fun _ _ => () :=
    { tendsto := tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat m))
      isNeckOf := fun n => hWN (n + m)
      hasOuterEnds := fun n => hWo (n + m)
      hasRegularEnds := fun n =>
        { hasRegularSlices_still (hQ (n + m)).toIsCylindrical with
          isCondition := (P.still s).theory.isCondition_of_contDiff contDiff_const
          keepsAllowed := h2 _ (Nat.le_add_left m n) }
      hasRegularEnds_left :=
        hb.isRegularOver.hasRegularEnds.reorder (Equiv.sumComm _ _).bijective hf rfl
      hasRegularEnds_right := hFr.hasRegularEnds
      sign_eq_or := .inl fun _ _ => rfl
      exists_isHalf := by
        refine ⟨0, fun n => ⟨isHalf_of_isEquationOf (c := 0) (hQp (n + m)) (fun _ => hF)
          (fun x => ((hN _).1 x).trans (Prod.ext (add_zero _).symm rfl)) (fun _ _ _ => rfl)
          fun x hx => ?_, isHalf_of_isEquationOf (hQp (n + m)) (fun _ => hF') (hN _).2
          (fun _ _ _ => rfl) fun x hx => ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩
        · have h3 : x.1 - (R + 20) - 1 < 2 * ((n + m : ℕ) + 1) + 2 :=
            (PropertyP.lateTime_lt_iff (by positivity)).1 hx
          rw [add_zero]
          rcases le_or_gt x.1 (R + 1) with h4 | h4
          · exact if_pos h4
          · exact (if_neg h4.not_ge).trans ((hp'.eq_left _ (by linarith [hcn (n + m)])).trans
              (hp.eq_right _ ((lt_add_one R).trans h4)).symm)
        · have h3 : -R' - 20 - x.1 - 1 < 2 * ((n + m : ℕ) + 1) + 2 :=
            (PropertyP.lateTime_lt_iff (by positivity)).1 hx
          exact (if_neg (by linarith [hcn (n + m)])).trans
            (congrArg p' (add_sub_cancel_right x.1 (c (n + m)))) }
  choose θ hθ using fun n => (W n).exists_isComplexSign isSmooth_pairI_still
  have hχ : SpincBundle.Continuation.AreCompositeSigns (fun n => N (n + m))
      (fun n => (hX.hasRegularEnds n).toIsCylindrical)
      hb.isRegularOver.hasRegularEnds.toIsCylindrical hFr.hasRegularEnds.toIsCylindrical
      fun n => θ (n + m) * (η * η') :=
    SpincBundle.Continuation.signsMultiply_of_isComplexSign hX.tendsto hX.isNeckOf hX.hasOuterEnds
      isSmooth_pairI_still isSmooth_pairI_still hη hη' (fun n => hθ (n + m)) hX _ _
        hF.metric_eq_one hF'.metric_eq_one
  -- small forms are one-forms on the slices
  let B : Set (ℝ × Y → PairSpace) := (fun w => (P.datum s).pathEquiv (0, fun t => (w t, 0))) ''
    {w | IsSmallForm (P.frame s) ε (fun _ : Fin 1 => 0) w}
  have hB (n : ℕ) {ζ : ℝ × Y → PairSpace} (hζ : (P.still s).IsForm ζ) (hζB : ζ ∈ B) :
      ∃ w, IsSmallForm (P.frame s) ε (fun _ : Fin 1 => 0) w ∧
        IsEquationOf (((Q n).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm
          (b := fun _ => 1) contDiff_const hζ) () fun t x =>
            joinPath p p' (R + 1) (c n) t x + (w t, 0) := by
    obtain ⟨w, hw, rfl⟩ := hζB
    refine ⟨w, hw, ?_⟩
    have h3 : IsEquationOf ((Q n).comp (f := fun _ : Unit => ((), ())) contDiff_const) ()
      (joinPath p p' (R + 1) (c n)) := ⟨(hQp n _).metric_eq_one, (hQp n _).term_eq⟩
    simpa only [one_smul] using h3.addForm (c := fun _ => 1) contDiff_const hζ
  have h4 := SpincBundle.Continuation.exists_clockEntries_eq_comp hX (by simp) hV hb hFr hχ
    (fun n => hQ (n + m)) (K := fun _ => Icc (1 / 4) (3 / 4) ×ˢ univ)
    (fun _ => isCompact_Icc.prod isCompact_univ) (fun n i => (hQs (n + m) i).mono_left
      (prod_mono_left (Icc_subset_Ioo (by norm_num) (by norm_num))))
    (fun n U hU hne => by
      obtain rfl := hU.eq_univ hne
      rw [univ_inter, interior_prod_eq, interior_Icc, interior_univ]
      exact (nonempty_Ioo.2 (by norm_num)).prod univ_nonempty)
    (A := fun _ => B) (fun _ ζ hζ hζK => by
      obtain ⟨w, hζw, hw, h3⟩ := exists_eq_pathEquiv hζ
      refine (eventually_isSmallForm_smul (P.isLocalFrameOn s) hw (c := fun _ : Fin 1 => 0)
        (fun t ht => funext fun y => ?_) hε).mono fun r hr => ⟨_, hr, ?_⟩
      · have h4 : ζ (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          ht 0 (Icc_subset_Icc (by norm_num) (by norm_num) (hζK h).1)
        exact norm_le_zero_iff.1 ((h3 t y).trans_eq
          ((congrArg (fun x : PairSpace => 2 * ‖x‖) h4).trans (by simp)))
      · have h4 : ((0, fun t => ((r • w) t, 0)) : (ℝ → Y → ℝ) × (ℝ → MonopoleFloer.Field Y)) =
            r • (0, fun t => (w t, 0)) :=
          Prod.ext (smul_zero r).symm (funext fun t => Prod.ext rfl (smul_zero r).symm)
        exact (congrArg (P.datum s).pathEquiv h4).trans
          ((map_smul (P.datum s).pathLinear r _).trans (congrArg (r • ·) hζw.symm)))
    (fun n ζ hζ hζK hζB => by
      obtain ⟨w, hw, h5⟩ := hB (n + m) hζ hζB
      exact hm _ (Nat.le_add_left m n) w hw (hWt _) h5)
    (b := fun _ v => b ((P.datum s).pathEquiv.symm v).2) (fun _ => hb.isCondition)
    ⟨max 1 (C + 1), fun n v u _ _ hvu => hbC _ _ fun t ht => SliceDatum.slices_congr fun y =>
      (congrArg v ((hN (n + m)).1 (t, y))).symm.trans (hvu (t, y)
        ((PropertyP.lateTime_lt_iff (zero_lt_one.trans_le (le_max_left 1 (C + 1)))).2 (by
          show t - (R + 20) - 1 < max 1 (C + 1) + 2
          linarith [le_max_right 1 (C + 1), hp.one_le])))⟩ 0
  refine (hc.comp (tendsto_add_atTop_nat m)).frequently (h4.mono fun n hn => ?_).frequently
  obtain ⟨ζ, hζ, hζK, hζB, h5, h6⟩ := hn
  obtain ⟨w, hw, h7⟩ := hB (n + m) hζ hζB
  have hG := (((hQ (n + m)).comp (f := fun _ : Unit => ((), ())) contDiff_const).addForm
    (b := fun _ => 1) contDiff_const hζ).toIsCylindrical
  refine ⟨w, hw, _, _, W (n + m), _, hG, θ (n + m), hWt _, hθ _, h7, h5, Eq.trans ?_
    (congrArg (θ (n + m) • ·) (h6 hG)).symm⟩
  have h8 {V V' V'' : Type _} [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V''] (g : V →ₗ[ℤ] V')
      (g' : V' →ₗ[ℤ] V'') : (η' • g') ∘ₗ (η • g) =
        θ (n + m) • (θ (n + m) * (η * η')) • (g' ∘ₗ g) := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, smul_smul, ← mul_assoc,
      Int.units_mul_self, one_mul, mul_comm η]
  exact h8 _ _

/-- A region map comes from a cylinder whose ends begin at fixed times. -/
private theorem IsRegionMap.exists_eq_smul [MeasurableSpace Y] [BorelSpace Y] {b f}
    (hf : IsRegionMap X X' p b f) (hR : 1 ≤ R) : ∃ (F : (P.still s).Family Unit)
      (hF : (stillEnds X X' hR).IsRegion F fun v => b ((P.datum s).pathEquiv.symm v).2) (η : ℤˣ),
      IsEquationOf F () p ∧ (stillEnds X X' hR).IsComplexSign η ∧
        f = η • mapOfMatrix ((stillEnds X X' hR).clockEntries
          hF.isRegularOver.hasRegularEnds.toIsCylindrical (fun _ => ())
            fun v => b ((P.datum s).pathEquiv.symm v).2) := by
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  let _ : MeasurableSpace Y := borel Y
  have h1 := IsRegionMap.isCountMap hf
  obtain ⟨r, r', W, F, hF, -, hW, -, hFp, -⟩ := hf
  have h2 := hW.isShift (hasTimes_stillEnds hR)
  obtain ⟨η, hη⟩ := (stillEnds X X' hR).exists_isComplexSign isSmooth_pairI_still
  have h3 : (stillEnds X X' hR).IsRegion F fun v => b ((P.datum s).pathEquiv.symm v).2 :=
    { hF with
      isRegularOver :=
        { hF.isRegularOver with
          hasRegularEnds := h2.hasRegularEnds hF.isRegularOver.hasRegularEnds
          isRegularTo := fun x z hz => hF.isRegularOver.isRegularTo x z
            ⟨hz.1, (h2.withLimits_eq x).subset hz.2.1, hz.2.2⟩
          notMem_frontier := fun _ _ _ => by simp }
      isRegularTo_border := fun x z hz =>
        hF.isRegularTo_border x z ⟨hz.1, (h2.withLimits_eq x).subset hz.2⟩ }
  exact ⟨F, h3, η, hFp, hη, h1.eq (IsRegionMap.isCountMap
    ⟨_, _, _, F, h3, η, hasTimes_stillEnds hR, hη, hFp, rfl⟩)⟩

/-- **Composites on a still cylinder.**  If one path follows another one after a long time, then the
maps are composed, for some late times `c` and some small one-forms. -/
theorem IsRegionMap.frequently_isCountMap [MeasurableSpace Y] [BorelSpace Y]
    (hp : IsWeightedPath X X' R p) (hp' : IsWeightedPath X' X'' R' p')
    {b : (ℝ → MonopoleFloer.Field Y) → ℝ} {f f'} (hf : IsRegionMap X X' p b f)
    (hf' : IsRegionMap X' X'' p' (fun _ => -1) f')
    (hb : ∃ T, ∀ v w : ℝ → MonopoleFloer.Field Y, (∀ t ≤ T, v t = w t) → b v = b w) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ᶠ c in atTop, ∀ ζ, IsSmallForm (P.frame s) ε (fun _ : Fin 1 => 0) ζ →
      KeepsPairs X X'' fun t x => joinPath p p' (R + 1) c t x + (ζ t, 0)) :
    ∃ᶠ c in atTop, ∃ ζ, IsSmallForm (P.frame s) ε (fun _ : Fin 1 => 0) ζ ∧
      IsCountMap X X'' (fun t x => joinPath p p' (R + 1) c t x + (ζ t, 0)) b (f' ∘ₗ f) := by
  obtain ⟨T, hT⟩ := hb
  obtain ⟨F, hF, η, hFp, hη, rfl⟩ := hf.exists_eq_smul hp.one_le
  obtain ⟨F', hF', η', hFp', hη', rfl⟩ := hf'.exists_eq_smul hp'.one_le
  have h1 : F'.IsRegularOver (stillEnds X' X'' hp'.one_le) (fun _ _ => ()) univ 0 :=
    { hF'.isRegularOver with
      isRegularTo := fun x z hz L hL hLf hi =>
        hF'.isRegularOver.isRegularTo x z hz L hL hLf (hi.trans zero_le_one) }
  refine (frequently_isCountMap_still hp hp' hFp hFp' hF h1 hT hε h hη hη').mono
    fun c ⟨ζ, hζ, hc⟩ => ⟨ζ, hζ, (congrArg (IsCountMap X X'' _ b) ?_).mp hc⟩
  exact congrArg (fun M => (η' • mapOfMatrix M) ∘ₗ _) (funext₂ fun _ _ =>
    congrArg (fun S => InstantonKnot.Problem.number _ S _) (Set.ext fun _ =>
      and_congr_right fun _ => iff_of_true trivial neg_one_lt_zero))

end FurtherProofs.MonopoleKnot.DataPath
