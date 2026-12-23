/-
Families of monopole equations on still cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Lines.StillCylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.HasNecks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.MovingForm

/-!
# Equations for paths of perturbations

On a still cylinder the perturbations of the slice may change with the time and with a parameter.
They are finite sums with weights, up to one-forms which act for some time only.  The cylinder is a
neck as a whole, so self-dual forms make such equations regular.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.stillNeck P s`: the cylinder as a neck.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasTimes.hasNecks`: families with perturbations of the
  slices have necks.
* `FurtherProofs.MonopoleKnot.DataPath.HasTimes.exists_isEquationOf`: **the families** for paths
  of perturbations.
-/

open scoped ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y) (s : ℝ)

/-- The still cylinder is a neck as a whole. -/
def stillNeck : (P.still s).Neck where
  datum := P.datum s
  times := univ
  map := .ofSet univ isOpen_univ
  source_map := univ_prod_univ.symm
  isIdentification_plus := (((P.restPath s).comp (TimeLine.rest le_rfl).contDiff
    |>.isIdentification_lineSpinors (Q := P) rfl isOpen_univ fun _ _ => rfl)).1
  isIdentification_minus := (((P.restPath s).comp (TimeLine.rest le_rfl).contDiff
    |>.isIdentification_lineSpinors (Q := P) rfl isOpen_univ fun _ _ => rfl)).2

variable {P s} {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' : (P.datum s).LabelledDatum lab a} {W : (P.still s).Continuation X.counted X'.counted}
  {r r' : ℝ}

section Slices

variable (hW : HasTimes W r r') (v : ℝ × Y → PairSpace) {t : ℝ}
include hW

/-- Early slices are slices of the cylinder. -/
private theorem HasTimes.slice_inl (ht : t < 0) :
    (SpincBundle.Ends.toEnd W (.inl ())).slice v t = (P.stillNeck s).slice v (t - r) :=
  ((SpincBundle.Ends.toEnd W (.inl ())).time_slice_eq
    (c := fun _ => (P.stillNeck s).time v (t - r))
    (z := fun _ => (P.stillNeck s).slice v (t - r)) fun y =>
      (congrArg v (hW.map_inl (p := (t, y)) ht)).trans
        ((P.stillNeck s).toPath_time_slice v (t - r, y)).symm).2

/-- Late slices are slices of the cylinder. -/
private theorem HasTimes.slice_inr (ht : 0 < t) :
    (SpincBundle.Ends.toEnd W (.inr ())).slice v t = (P.stillNeck s).slice v (t + r') :=
  ((SpincBundle.Ends.toEnd W (.inr ())).time_slice_eq
    (c := fun _ => (P.stillNeck s).time v (t + r'))
    (z := fun _ => (P.stillNeck s).slice v (t + r')) fun y =>
      (congrArg v (hW.map_inr (p := (t, y)) ht)).trans
        ((P.stillNeck s).toPath_time_slice v (t + r', y)).symm).2

end Slices

section Necks

variable {Q : (P.still s).Family L} (h1 : ∀ l, Q.metric l = 1)
  (hN : ∀ m, (P.stillNeck s).IsPerturbation (Q.neckTerm m).toNeck)
include h1 hN

/-- The still cylinder is the neck where the perturbations act. -/
private theorem isNeckSystem (l : L) :
    Q.IsNeckSystem l {x | ∀ m, Q.coefficient m l = 0 ∨ x ∉ (Q.neckTerm m).support}
      (fun (_ : Unit) x => x.1) (fun _ => univ) fun _ => univ := by
  have h2 (m : Q.Index) (x : ℝ × Y) :
      x ∈ (Q.neckTerm m).support ↔ x.1 ∈ tsupport (Q.neckTerm m).weight :=
    (hN m).mem_support_iff.trans (and_iff_right trivial)
  refine ⟨⟨?_, fun _ => ?_, fun x => .inr ⟨(), trivial⟩,
    fun _ _ _ _ _ => rfl, fun _ => ⟨⋂ m, {t | Q.coefficient m l = 0 ∨
      t ∉ tsupport (Q.neckTerm m).weight}, ?_, ?_⟩, fun _ O _ hO _ => ?_⟩, fun _ x _ => ?_,
    fun m => ?_⟩
  · rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun m => ?_
    by_cases hm : Q.coefficient m l = 0
    · simp [hm]
    · simp only [hm, false_or]
      exact (Q.neckTerm m).isClosed_image.isOpen_compl
  · have h3 := (P.stillNeck s).isProduct (subset_univ _) isOpen_univ ordConnected_univ
    rwa [univ_prod_univ, show (P.stillNeck s).map '' univ = univ from image_id _] at h3
  · refine isOpen_iInter_of_finite fun m => ?_
    by_cases hm : Q.coefficient m l = 0
    · simp [hm]
    · simp only [hm, false_or]
      exact (isClosed_tsupport _).isOpen_compl
  · ext x
    simp only [univ_inter, mem_ofPred_eq, mem_preimage, mem_iInter]
    exact forall_congr' fun m => or_congr_right (not_congr (h2 m x))
  · rw [univ_inter, ← prod_univ]
    exact hO.isPreconnected.prod isPreconnected_univ
  · rw [h1]
    rfl
  · exact or_iff_not_imp_left.2 fun hm => ⟨disjoint_left.2 fun x hx => (hx m).resolve_left hm,
      (), subset_univ _, (hN m).target_eq.ge, fun x _ => (hN m).symm_fst x⟩

/-- **Equations on a still cylinder** with perturbations of the slices have necks. -/
theorem HasTimes.hasNecks (hW : HasTimes W r r') (hQ : Q.IsAdapted (SpincBundle.Ends.toEnd W))
    (hR : ∀ m, ∃ R, ∀ s t, (R < s ∧ R < t ∨ s < -R ∧ t < -R) →
      (Q.neckTerm m).weight s = (Q.neckTerm m).weight t) : Q.HasNecks W where
  posDef l x := by
    rw [h1]
    exact Matrix.PosDef.one
  hasEnds := by
    refine ⟨hQ, fun {v x R} hv m => ?_⟩
    obtain ⟨R', hR'⟩ := hR m
    obtain ⟨y, -, hy⟩ := hv (.inl ())
    obtain ⟨z, -, hz⟩ := hv (.inr ())
    have h2 {t : ℝ} (ht : max R 0 < t - r') : (P.stillNeck s).slice v t = z := by
      rw [← sub_add_cancel t r', ← hW.slice_inr v ((le_max_right R 0).trans_lt ht)]
      exact (hz (t - r') (((le_max_left R 0).trans_lt ht).trans_eq (one_mul _).symm)).2
    have h3 {t : ℝ} (ht : max R 0 < -(t + r)) : (P.stillNeck s).slice v t = y := by
      rw [← add_sub_cancel_right t r, ← hW.slice_inl v (by linarith [le_max_right R 0])]
      exact (hy (t + r) (show R < -1 * (t + r) by linarith [le_max_left R 0])).2
    refine ⟨max R' (max R 0 + |r| + |r'|), fun s _ t _ hst => ?_⟩
    have h4 := le_max_left R' (max R 0 + |r| + |r'|)
    have h5 := le_max_right R' (max R 0 + |r| + |r'|)
    have h6 := abs_nonneg r
    have h7 := abs_nonneg r'
    have h8 := le_abs_self r
    have h9 := le_abs_self r'
    rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact ⟨hR' s t (.inl ⟨by linarith, by linarith⟩), (hN m).slice_eq_slice
        ((h2 (by linarith)).trans (h2 (by linarith)).symm)⟩
    · exact ⟨hR' s t (.inr ⟨by linarith, by linarith⟩), (hN m).slice_eq_slice
        ((h3 (by linarith)).trans (h3 (by linarith)).symm)⟩
  isPerturbation_or_disjoint m m' := .inl ((hN m).of_left (hN m'))
  exists_isNeckSystem l := ⟨Unit, _, _, _, isNeckSystem h1 hN l⟩

end Necks

/-- Smooth families of one-forms on the slices are smooth families of self-dual forms. -/
private theorem contMDiffOn_read {J : (Fin 3 → ℝ) →ₗ[ℝ] PairSpace}
    (hJ : ∀ (b : ℝ → Y → Fin 3 → ℝ) (x : ℝ × Y),
      (P.datum s).pathEquiv (0, fun t => (b t, 0)) x = J (b x.1 x.2)) {w : L → ℝ → Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓘(ℝ, L).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun z : L × ℝ × Y => w z.1 z.2.1 z.2.2) (k) :
    ContMDiffOn (𝓘(ℝ, L).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, PairSpace) ∞
      (fun z : L × ℝ × Y => (P.still s).targets.read k (fun x => J (w z.1 x.1 x.2)) z.2)
      (univ ×ˢ ((P.restPath s).lineFrame (.rest le_rfl)).source k) := by
  have h1 (b : Fin 3 → ℝ) : (P.still s).targets.IsSmooth fun _ => J b := by
    have h2 : (P.datum s).spinc.targets.IsSmooth fun _ => J b :=
      (congrArg (P.datum s).spinc.targets.IsSmooth (funext (hJ fun _ _ => b))).mp
        (SliceDatum.isSmooth_targets.2 ((SliceDatum.isSmooth_pathEquiv (D := P.datum s)
          (w := (0, fun _ => (fun _ => b, 0)))).2 (contMDiff_const (c := (0, b, 0)))))
    exact MetricBundle.isSmooth_iff.2 fun x => ((P.stillNeck s).isIdentification_targets
      |>.isSmoothAt_comp_iff (mem_univ x)).1 (h2.isSmoothAt x)
  refine (contMDiffOn_finsetSum (t := Finset.univ) fun i _ =>
    (contMDiff_pi_space.1 hw i).contMDiffOn.smul ((h1 (fun j => if i = j then 1 else 0) k).comp
      contMDiffOn_snd fun _ hz => hz.2)).congr fun z _ => ?_
  refine (congrArg ((P.still s).targets.turn k z.2) (J.pi_apply_eq_sum_univ _)).trans ?_
  simp only [map_sum, map_smul]
  rfl

/-- The ends of equations on a still cylinder, whose perturbations are early and late those of the
data. -/
private theorem HasTimes.isAdapted (hW : HasTimes W r r') {F : (P.still s).Family L}
    {p : L → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hF : ∀ l v, F.term l v =
      (P.datum s).pathEquiv (0, fun t => p l t (((P.datum s).pathEquiv.symm v).2 t))) {R : ℝ}
    (hX : ∀ l t, t < -R → p l t = X.perturbation) (hX' : ∀ l t, R < t → p l t = X'.perturbation) :
    F.IsAdapted (SpincBundle.Ends.toEnd W) := by
  refine ⟨max R 0 + |r| + |r'|, ?_⟩
  have h1 := le_max_left R 0
  have h2 := le_max_right R 0
  have h3 := neg_abs_le r
  have h4 := neg_abs_le r'
  have h5 := abs_nonneg r
  have h6 := abs_nonneg r'
  rintro (k | k) l v t y ht
  · have ht : max R 0 + |r| + |r'| < -1 * t := ht
    have h7 : t < 0 := by linarith
    refine Eq.trans ?_ ((SpincBundle.Ends.toEnd W (.inl ())).term_one_map v
      (((SpincBundle.Ends.toEnd W (.inl ())).mem_times t).2 (neg_one_mul t ▸ neg_pos.2 h7)) y).symm
    refine (congrArg _ (hW.map_inl (p := (t, y)) h7)).trans ((congrFun (hF l v) _).trans ?_)
    exact congrArg (fun x => (P.datum s).pathEquiv (0, fun _ => x) (0, y))
      ((congrFun (hX l (t - r) (by linarith)) _).trans
        (congrArg X.perturbation (hW.slice_inl v h7).symm))
  · have ht : max R 0 + |r| + |r'| < 1 * t := ht
    have h7 : 0 < t := by linarith
    refine Eq.trans ?_ ((SpincBundle.Ends.toEnd W (.inr ())).term_one_map v
      (((SpincBundle.Ends.toEnd W (.inr ())).mem_times t).2 ((one_mul t).symm ▸ h7)) y).symm
    refine (congrArg _ (hW.map_inr (p := (t, y)) h7)).trans ((congrFun (hF l v) _).trans ?_)
    exact congrArg (fun x => (P.datum s).pathEquiv (0, fun _ => x) (0, y))
      ((congrFun (hX' l (t + r') (by linarith)) _).trans
        (congrArg X'.perturbation (hW.slice_inr v h7).symm))

/-- **Equations for families of paths of perturbations** of the slice: finite sums of perturbations
with weights, and one-forms which act for some time only.  The ends are those of the data `X` and
`X'`. -/
theorem HasTimes.exists_isEquationOf (hW : HasTimes W r r') {J : Type} [Fintype J]
    {q : J → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : ∀ j, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (q j)) {β : J → ℝ → ℝ}
    (hβ : ∀ j, ContDiff ℝ ∞ (β j)) {c : J → L → ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hβc : ∀ j, HasCompactSupport (β j) ∨ ∀ l l', c j l = c j l') {w : L → ℝ → Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓘(ℝ, L).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun z : L × ℝ × Y => w z.1 z.2.1 z.2.2)
    {p : L → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : ∀ l t x, p l t x = ∑ j, (c j l * β j t) • q j x + (w l t, 0)) {R : ℝ}
    (hβR : ∀ j t t', (R < t ∧ R < t' ∨ t < -R ∧ t' < -R) → β j t = β j t')
    (hwR : ∀ l t, R < |t| → w l t = 0) (hX : ∀ l t, t < -R → p l t = X.perturbation)
    (hX' : ∀ l t, R < t → p l t = X'.perturbation) :
    ∃ F : (P.still s).Family L, F.HasNecks W ∧ (∀ l, IsEquationOf F l (p l)) ∧
      ∀ m, ∃ j, (F.neckTerm m).support = tsupport (β j) ×ˢ univ := by
  obtain ⟨J₀, hJ, hJw⟩ := (P.datum s).exists_linearMap_form
  let F : (P.still s).Family L :=
    { metric := fun _ => 1
      isSmoothFamily_metric := MetricFrame.isSmoothFamily_const 1
      core := Icc (-R) R ×ˢ univ ∪ ⋃ j ∈ {i | HasCompactSupport (β i)}, tsupport (β j) ×ˢ univ
      isCompact_core := (isCompact_Icc.prod isCompact_univ).union
        ((toFinite _).isCompact_biUnion fun _ hj => hj.isCompact.prod isCompact_univ)
      metric_eq_one := fun _ _ _ => rfl
      form := fun l x => J₀ (w l x.1 x.2)
      contMDiffOn_form := contMDiffOn_read (Y := Y) (P := P) (s := s) hJw hw
      isForm := fun _ _ => hJ _
      form_eq_zero := fun l x hx => by
        have h1 : R < |x.1| := not_le.1 fun h1 => hx (.inl ⟨abs_le.1 h1, mem_univ _⟩)
        exact (congrArg J₀ (congrFun (hwR l _ h1) _)).trans (map_zero J₀)
      Index := J
      neckTerm := fun j =>
        { toNeck := (P.stillNeck s).perturb (hq j)
          weight := β j
          contDiff_weight := hβ j
          tsupport_weight_subset := subset_univ _
          isClosed_image := (image_id _).symm ▸ (isClosed_tsupport (β j)).prod isClosed_univ }
      coefficient := c
      contDiff_coefficient := hc
      support_subset := fun j => (hβc j).imp_left fun hj => (image_id _).subset.trans
        (subset_union_of_subset_right
          (subset_biUnion_of_mem (u := fun j => tsupport (β j) ×ˢ univ) hj) _)
      isSeparated := fun _ _ => .inl (.of_forall fun _ => rfl) }
  have hF (l v) : F.term l v =
      (P.datum s).pathEquiv (0, fun t => p l t (((P.datum s).pathEquiv.symm v).2 t)) := by
    funext x
    let z : ℝ → MonopoleFloer.Field Y := ((P.datum s).pathEquiv.symm v).2
    let f : (ℝ → MonopoleFloer.Field Y) →ₗ[ℝ] ℝ × Y → PairSpace :=
      (P.datum s).pathLinear.toLinearMap ∘ₗ .inr ℝ _ _
    have h1 (j : J) : c j l • ((P.stillNeck s).perturb (hq j)).term (β j) v x =
        f ((c j l * β j x.1) • fun t => q j (z t)) x := by
      rw [map_smul, mul_smul]
      exact congrArg _ ((P.stillNeck s).term_perturb_map (hq j) (β j) v (p := x) (mem_univ x))
    refine Eq.trans (congrArg₂ (· + ·) (hJw (w l) x).symm ((Finset.sum_congr rfl fun j _ =>
      h1 j).trans ((Finset.sum_apply x _ _).symm.trans (congrFun (map_sum f _ _) x).symm))) ?_
    refine (congrFun (map_add f (fun t => (w l t, 0)) _) x).symm.trans
      ((P.datum s).pathEquiv_congr rfl ?_)
    refine (add_comm _ _).trans (Eq.trans ?_ (hp l x.1 (z x.1)).symm)
    exact congrArg (· + ((w l x.1, 0) : MonopoleFloer.Field Y)) (Finset.sum_apply x.1 _ _)
  exact ⟨F, hW.hasNecks (fun _ => rfl) (fun j => ⟨_, hq j, rfl⟩) (hW.isAdapted hF hX hX')
    fun j => ⟨R, hβR j⟩, fun l => ⟨rfl, hF l⟩, fun j => ⟨j, image_id _⟩⟩

end FurtherProofs.MonopoleKnot.DataPath
