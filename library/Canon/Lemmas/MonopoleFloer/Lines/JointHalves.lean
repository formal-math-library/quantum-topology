/-
Monopoles on the halves of joined lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.JointFamily
import Canon.Lemmas.MonopoleFloer.Lines.LineRates
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.HalfPair

/-!
# Monopoles on the halves of joined lines

Monopoles on a line which is joined from two others are monopoles on both of them, until a time
before the end of the neck.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.exists_solvesUntil_left`: the first line.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.Joint.exists_solvesUntil_right`: the second line.
-/

open scoped Manifold ContDiff Topology
open Set MonopoleFloer Filter
open Real (smoothTransition)
open FurtherProofs.PropertyP (lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot
open SpincBundle.Ends (toEnd partTerm)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' D'' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f'' : D''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f')
  {x : ℝ × Y}

/-- The time on the first end. -/
private theorem time_inl (hx : x.1 < V.start - 20) :
    x ∈ (V.ends.map (.inl ())).target ∧ V.ends.time x = V.start - 20 - x.1 := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (V.ends.map (.inl ())).source, V.ends.map (.inl ()) p = x :=
    ⟨(x.1 - (V.start - 20), f.symm x.2), mem_source_inl.2 (sub_neg.2 hx),
      (V.map_inl (x.1 - (V.start - 20) + -1 * 20) (f.symm x.2) (by linarith)).trans
        (Prod.ext (by ring) (f.apply_symm_apply _))⟩
  refine ⟨(V.ends.map (.inl ())).map_source hp,
    (V.ends.isEndSystem.apply_map (.inl ()) _ hp).trans ?_⟩
  rw [ends_inl (mem_source_inl.1 hp), sub_add_cancel_left]
  exact neg_one_mul _

/-- The time on the second end. -/
private theorem time_inr (hx : V.stop + 20 < x.1) :
    x ∈ (V.ends.map (.inr ())).target ∧ V.ends.time x = x.1 - (V.stop + 20) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (V.ends.map (.inr ())).source, V.ends.map (.inr ()) p = x :=
    ⟨(x.1 - (V.stop + 20), f'.symm x.2), mem_source_inr.2 (sub_pos.2 hx),
      (V.map_inr (x.1 - (V.stop + 20) + 1 * 20) (f'.symm x.2) (by linarith)).trans
        (Prod.ext (by ring) (f'.apply_symm_apply _))⟩
  refine ⟨(V.ends.map (.inr ())).map_source hp,
    (V.ends.isEndSystem.apply_map (.inr ()) _ hp).trans ?_⟩
  rw [ends_inr (mem_source_inr.1 hp), add_sub_cancel_left]
  exact one_mul _

namespace Joint

variable {V} {V' : D'.Line D'' f' f''} (J : V.Joint V') {c : D'.Slice → Fin 3 → ℝ}
  (hc : IsTame D'.isLocalFrameOn D'.field fun _ => (c, 0))

/-- The one-form on the neck is on both halves one of an end. -/
private theorem middle_perturb_term {β : ℝ → ℝ} {v u : ℝ × Y → PairSpace} {x : ℝ × Y} :
    (x ∈ J.neck.left.source → (∀ x ∈ J.neck.left.source, u x = v (J.neck.left x)) →
      (J.middle.perturb hc).term β v (J.neck.left x) =
        ((V.ends.toEnd (.inr ())).toNeck.perturb hc).term β u x) ∧
    (x ∈ J.neck.right.source → (∀ x ∈ J.neck.right.source, u x = v (J.neck.right x)) →
      (J.middle.perturb hc).term β v (J.neck.right x) =
        ((V'.ends.toEnd (.inl ())).toNeck.perturb hc).term
          (fun t => β (t + (2 * J.radius + 6))) u x) :=
  (J.change ⟨_, D.isTame, D.allowed, D.gaugeField_mem⟩ ⟨_, hc, ∅, fun _ _ _ => id⟩
    ⟨_, D''.isTame, D''.allowed, D''.gaugeField_mem⟩).middle_term

/-- The perturbation of a neck for another weight. -/
private theorem term_congr {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {S : SpincBundle T}
    (n : S.Neck) {β β' : ℝ → ℝ} (u : ℝ × Y → PairSpace) {x : ℝ × Y}
    (h : x ∈ n.map.target → β (n.map.symm x).1 = β' (n.map.symm x).1) :
    n.term β u x = n.term β' u x := by
  by_cases hx : x ∈ n.map.target
  · rw [n.term_eq_smul β, n.term_eq_smul β', h hx]
  · simp [SpincBundle.Neck.term, hx]

private theorem weight_zero {t : ℝ} (ht : t ≤ 2 * J.radius + 4) :
    J.weight 0 0 t = smoothTransition (t - 1) ∧
      J.weight 0 0 (2 * J.radius + 6 - t) = smoothTransition (t - 1) := by
  have h1 : smoothTransition (2 * J.radius + 5 - t) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  constructor <;> rw [weight, sub_zero, one_mul, zero_mul, add_zero]
  · rw [h1, mul_one]
  · rw [show 2 * J.radius + 6 - t - 1 = 2 * J.radius + 5 - t by ring, h1, one_mul]
    exact congrArg smoothTransition (by ring)

variable {c₀ : D.Slice → Fin 3 → ℝ} (hc₀ : IsTame D.isLocalFrameOn D.field fun _ => (c₀, 0))
  {c₁ : D''.Slice → Fin 3 → ℝ} (hc₁ : IsTame D''.isLocalFrameOn D''.field fun _ => (c₁, 0))
  {β w : ℝ → ℝ} {b : ℝ} {u v : ℝ × Y → PairSpace}

/-- The equation on the left half. -/
private theorem equation_term_left (hb : b ≤ 2 * J.radius + 4) (hw : ∀ t ≤ b, β t = w t)
    (hx : x ∈ J.neck.left.source) (hxb : x ∈ (V.ends.map (.inr ())).target → V.ends.time x ≤ b)
    (huv : ∀ x ∈ J.neck.left.source, u x = v (J.neck.left x)) :
    (J.equation hc β).term v (J.neck.left x) = V.base x +
      (partTerm V.ends (.inl ()) hc₀ (fun t => smoothTransition (t - 1)) u x +
        partTerm V.ends (.inr ()) hc w u x) := by
  have h0 (h : x ∈ (V.ends.map (.inr ())).target) : ((V.ends.map (.inr ())).symm x).1 ≤ b := by
    have h1 := V.ends.isEndSystem.apply_map (.inr ()) _ ((V.ends.map (.inr ())).map_target h)
    exact (one_mul _).symm.trans_le ((h1.symm.trans (congrArg V.ends.time
      ((V.ends.map (.inr ())).right_inv h))).trans_le (hxb h))
  have h1 := (J.outer_term (β := fun t => smoothTransition (-1 * t - 1))).1 hx huv
  have h2 := (J.outer_term (β := fun t => smoothTransition (1 * t - 1))).1 hx huv
  have h3 : J.middle.term β v (J.neck.left x) =
      (toEnd V.ends (.inr ())).term (fun t => w (1 * t)) u x :=
    (J.middle_term.1 hx huv).trans (term_congr _ u fun h =>
      (hw _ (h0 h)).trans (congrArg w (one_mul _).symm))
  have h4 (t : ℝ) (ht : t ≤ b) :
      J.weight 0 0 t - β t = smoothTransition (1 * t - 1) - w (1 * t) := by
    rw [one_mul, (J.weight_zero (ht.trans hb)).1, hw t ht]
  have h5 : (J.middle.perturb hc).term (fun t => J.weight 0 0 t - β t) v (J.neck.left x) =
      ((toEnd V.ends (.inr ())).toNeck.perturb hc).term
        (fun t => smoothTransition (1 * t - 1) - w (1 * t)) u x :=
    ((J.middle_perturb_term hc).1 hx huv).trans (term_congr _ u fun h => h4 _ (h0 h))
  have h6 := V.ends.partTerm_smoothTransition (.inl ()) hc₀ u x
  have h7 (a b c d : PairSpace) : a + 0 + b + c + d = b + (a + (c + d)) := by abel
  show ((J.line.equation 1).term v (J.neck.left x) + _) + _ = _
  rw [equation_one_term, J.base_left x hx, h3, h5]
  exact (congrArg₂ (fun p q => p + q + V.base x + _ + _) (h1.1.trans h6.symm) h2.2).trans
    (h7 _ _ _ _)

/-- The equation on the right half. -/
private theorem equation_term_right (hb : b ≤ 2 * J.radius + 4)
    (hw : ∀ t ≤ b, β (2 * J.radius + 6 - t) = w t) (hx : x ∈ J.neck.right.source)
    (hxb : x ∈ (V'.ends.map (.inl ())).target → V'.ends.time x ≤ b)
    (huv : ∀ x ∈ J.neck.right.source, u x = v (J.neck.right x)) :
    (J.equation hc β).term v (J.neck.right x) = V'.base x + (partTerm V'.ends (.inl ()) hc w u x +
      partTerm V'.ends (.inr ()) hc₁ (fun t => smoothTransition (t - 1)) u x) := by
  have h0 (h : x ∈ (V'.ends.map (.inl ())).target) :
      -1 * ((V'.ends.map (.inl ())).symm x).1 ≤ b := by
    have h1 := V'.ends.isEndSystem.apply_map (.inl ()) _ ((V'.ends.map (.inl ())).map_target h)
    exact (h1.symm.trans (congrArg V'.ends.time ((V'.ends.map (.inl ())).right_inv h))).trans_le
      (hxb h)
  have h1 := (J.outer_term (β := fun t => smoothTransition (1 * t - 1))).2 hx huv
  have h2 := (J.outer_term (β := fun t => smoothTransition (-1 * t - 1))).2 hx huv
  have h3 (t : ℝ) (ht : -1 * t ≤ b) : β (t + (2 * J.radius + 6)) = w (-1 * t) := by
    rw [← hw _ ht]
    exact congrArg β (by ring)
  have h4 (t : ℝ) (ht : -1 * t ≤ b) : J.weight 0 0 (t + (2 * J.radius + 6)) -
      β (t + (2 * J.radius + 6)) = smoothTransition (-1 * t - 1) - w (-1 * t) := by
    rw [h3 t ht, ← (J.weight_zero (ht.trans hb)).2]
    exact congrArg (J.weight 0 0 · - w (-1 * t)) (by ring)
  have h5 : J.middle.term β v (J.neck.right x) =
      (toEnd V'.ends (.inl ())).term (fun t => w (-1 * t)) u x :=
    (J.middle_term.2 hx huv).trans (term_congr _ u fun h => h3 _ (h0 h))
  have h6 : (J.middle.perturb hc).term (fun t => J.weight 0 0 t - β t) v (J.neck.right x) =
      ((toEnd V'.ends (.inl ())).toNeck.perturb hc).term
        (fun t => smoothTransition (-1 * t - 1) - w (-1 * t)) u x :=
    ((J.middle_perturb_term hc).2 hx huv).trans (term_congr _ u fun h => h4 _ (h0 h))
  have h7 := V'.ends.partTerm_smoothTransition (.inr ()) hc₁ u x
  have h8 (a b c d : PairSpace) : 0 + a + b + c + d = b + (c + d + a) := by abel
  show ((J.line.equation 1).term v (J.neck.right x) + _) + _ = _
  rw [equation_one_term, J.base_right x hx, h5, h6]
  exact (congrArg₂ (fun p q => p + q + V'.base x + _ + _) h2.2 (h1.1.trans h7.symm)).trans
    (h8 _ _ _ _)

omit hc₀ hc₁ in
/-- Far out on the second end of a joined line the equation is that of the datum. -/
theorem equation_term_map_inr {t : ℝ} (ht : 2 < t) (y : D''.Slice) :
    (J.equation hc β).term v (J.line.ends.map (.inr ()) (t, y)) =
      (toEnd J.line.ends (.inr ())).term 1 v (J.line.ends.map (.inr ()) (t, y)) := by
  have ht0 : 0 < t := two_pos.trans ht
  obtain ⟨hx, h1⟩ := J.outer_right (p := (t, y)) ht0
  have h2 : V'.ends.map (.inr ()) (t, y) ∉ (V'.ends.map (.inl ())).target := fun h =>
    disjoint_left.1 (V'.ends.isEndSystem.disjoint (by simp : Sum.inl () ≠ Sum.inr ())) h
      ((V'.ends.map (.inr ())).map_source (mem_source_inr.2 ht0))
  have h3 := ((J.middle_term (β := β) (v := v)).2 hx fun _ _ => rfl).trans (if_neg h2)
  have h4 := ((J.middle_perturb_term hc (β := fun t => J.weight 0 0 t - β t) (v := v)).2 hx
    fun _ _ => rfl).trans (if_neg h2)
  have h5 := ((J.outer_term (β := fun t => smoothTransition (-1 * t - 1)) (v := v)).2 hx
    fun _ _ => rfl).2
  have h6 : J.line.base (J.neck.right (V'.ends.map (.inr ()) (t, y))) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => by
      have h6 : J.line.stop + 20 + t ≤ J.line.stop + 22 := ((ends_inr (V := J.line) (p := (t, y))
        ht0).symm.trans (congrArg Prod.fst h1)).trans_le (J.line.tsupport_base_subset h).1.2
      linarith
  have h7 : (J.line.ends.endTerm (.inr ())).term (J.line.ends.endTerm (.inr ())).weight v
      (J.neck.right (V'.ends.map (.inr ()) (t, y))) = (toEnd J.line.ends (.inr ())).term 1 v
        (J.neck.right (V'.ends.map (.inr ()) (t, y))) := by
    refine term_congr _ v fun _ => smoothTransition.one_of_one_le ?_
    have h7 :
        ((J.line.ends.map (.inr ())).symm (J.neck.right (V'.ends.map (.inr ()) (t, y)))).1 = t :=
      (congrArg (fun z => ((J.line.ends.map (.inr ())).symm z).1) h1.symm).trans
        (congrArg Prod.fst ((J.line.ends.map (.inr ())).left_inv (mem_source_inr.2 ht0)))
    show 1 ≤ 1 * ((J.line.ends.map (.inr ())).symm (J.neck.right _)).1 - 1
    linarith
  refine (congrArg ((J.equation hc β).term v) h1).trans (Eq.trans ?_
    (congrArg ((toEnd J.line.ends (.inr ())).term 1 v) h1.symm))
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) ((equation_one_term v _).trans (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) h5 h7) h6)) h3) h4).trans ?_
  rw [add_zero, add_zero, add_zero, zero_add]
  rfl

private theorem partTerm_congr {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4}
    {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) {k : κ}
    {c : (N k).Slice → Fin 3 → ℝ} (hc : IsTame (N k).isLocalFrameOn (N k).field fun _ => (c, 0))
    (h : x ∈ (W.map k).target → ∀ y, u (W.map k (((W.map k).symm x).1, y)) =
      v (W.map k (((W.map k).symm x).1, y))) : W.partTerm k hc w u x = W.partTerm k hc w v x :=
  congrArg₂ (· + ·) (SpincBundle.Neck.term_congr _ fun hx _ => h hx)
    (SpincBundle.Neck.term_congr _ fun hx _ => h hx)

/-- The equations agree where the pairs do. -/
private theorem theory_equation_eq {T T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4}
    {S : SpincBundle T} {S' : SpincBundle T'} {j : OpenPartialHomeomorph (ℝ × Y) (ℝ × Y)}
    (hp : S'.plus.IsIdentification S.plus j) (hx : x ∈ j.source) (hu : S'.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) (h : u =ᶠ[𝓝 x] v ∘ j) :
    S'.theory.equation 1 u x = S.theory.equation 1 v (j x) := by
  rw [S'.theory_equation_eq hu (.of_forall fun _ => rfl), S.theory_equation_eq hv
    (.of_forall fun _ => rfl), ← SpincBundle.equation_comp hp hx (hv.isDiffAt _)]
  exact SpincBundle.equation_congr h

variable {η ζ : ℝ × Y → PairSpace} (hb0 : 0 ≤ b) (hb : b + 4 ≤ 2 * J.radius)
  (hv : (J.line.bundle.problem ((J.equation hc β).add fun _ => η)).IsSolution ((), v))
include hb0 hb hv

/-- **Monopoles on the left half** of a joined line. -/
theorem exists_solvesUntil_left (hη : ∀ x ∈ J.neck.left.source, η (J.neck.left x) = ζ x)
    (hw : ∀ t ≤ b + 5, β t = w t) :
    ∃ u, V.bundle.pairs.IsSmooth u ∧ (∀ a, V.SolvesUntil hc₀ hc 1
        (fun t => smoothTransition (t - 1)) w a b ζ u) ∧
      (∀ t < 0, (toEnd V.ends (.inl ())).slice u t = (toEnd J.line.ends (.inl ())).slice v t) ∧
      ∀ t ∈ Ioo 0 (b + 6), (toEnd V.ends (.inr ())).slice u t = J.middle.slice v t := by
  have hp := J.isNeckOf.isIdentification_plus_left
  obtain ⟨u, hu, huv⟩ := J.neck.exists_isSmooth_left (SpincBundle.isIdentification_pairs hp)
    hv.isField.1 (b := b + 3) (by linarith)
  have h1 (x : ℝ × Y) (hx : x.1 < V.stop + (b + 26)) : u x = v (J.neck.left x) :=
    huv x ((lateTime_lt_iff (by linarith)).2 (by linarith)).le
  refine ⟨u, hu, fun a x _ hx => ?_, fun t ht => slices_congr fun y => ?_,
    fun t ht => slices_congr fun y => ?_⟩
  rotate_left
  · exact (h1 _ ((ends_inl (p := (t, y)) ht).trans_lt (by linarith [V.start_lt_stop]))).trans
      (congrArg v (J.outer_left (p := (t, y)) ht).2.symm)
  · exact (h1 _ ((ends_inr (p := (t, y)) ht.1).trans_lt (by linarith [ht.2]))).trans
      (congrArg v (J.middle_eq_left (p := (t, y)) ⟨ht.1, by linarith [ht.2]⟩).2.symm)
  have hx1 : x.1 < V.stop + (b + 26) := by
    by_contra! h
    have h2 := V.time_inr (x := x) (by linarith)
    linarith [hx h2.1]
  have hxs : x ∈ J.neck.left.source := J.mem_left.2 (by linarith)
  have h2 := theory_equation_eq hp hxs hu hv.isField.1 (by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx1] with y hy
    exact h1 y hy)
  have h3 := J.equation_term_left hc hc₀ (v := v) (by linarith) hw hxs hx fun _ _ => rfl
  have h4 : J.line.bundle.theory.equation 1 v (J.neck.left x) +
    ((J.equation hc β).term v (J.neck.left x) + η (J.neck.left x)) = 0 :=
      congrFun hv.equation_eq_zero (J.neck.left x)
  have h5 : partTerm V.ends (.inl ()) hc₀ (fun t => smoothTransition (t - 1)) u x =
      partTerm V.ends (.inl ()) hc₀ (fun t => smoothTransition (t - 1))
        (fun x => v (J.neck.left x)) x :=
    partTerm_congr V.ends (k := .inl ()) hc₀ fun h y => h1 _ (by
      have h5 := mem_source_inl.1 ((V.ends.map (.inl ())).map_target h)
      exact (ends_inl (p := (_, y)) h5).trans_lt (by linarith [V.start_lt_stop]))
  have h6 : partTerm V.ends (.inr ()) hc w u x =
      partTerm V.ends (.inr ()) hc w (fun x => v (J.neck.left x)) x :=
    partTerm_congr V.ends (k := .inr ()) hc fun h y => h1 _ (by
      have h6 := mem_source_inr.1 ((V.ends.map (.inr ())).map_target h)
      exact (((ends_inr (p := (_, y)) h6).trans (ends_inr h6).symm).trans
        (congrArg Prod.fst ((V.ends.map (.inr ())).right_inv h))).trans_lt hx1)
  rw [h5, h6, h2, ← h3, ← hη x hxs, add_assoc]
  exact h4

/-- **Monopoles on the right half** of a joined line. -/
theorem exists_solvesUntil_right (hη : ∀ x ∈ J.neck.right.source, η (J.neck.right x) = ζ x)
    (hw : ∀ t ≤ b + 5, β (2 * J.radius + 6 - t) = w t) :
    ∃ u, V'.bundle.pairs.IsSmooth u ∧ (∀ a, V'.SolvesUntil hc hc₁ 1 w
        (fun t => smoothTransition (t - 1)) b a ζ u) ∧
      (∀ t ∈ Ioo 0 (b + 6), (toEnd V'.ends (.inl ())).slice u (-t) =
        J.middle.slice v (2 * J.radius + 6 - t)) ∧
      ∀ t > 0, (toEnd V'.ends (.inr ())).slice u t = (toEnd J.line.ends (.inr ())).slice v t := by
  have hp := J.isNeckOf.isIdentification_plus_right
  obtain ⟨u, hu, huv⟩ := J.neck.swap.exists_isSmooth_left (SpincBundle.isIdentification_pairs hp)
    hv.isField.1 (b := b + 3) (by linarith)
  have h1 (x : ℝ × Y) (hx : V'.start - (b + 26) < x.1) : u x = v (J.neck.right x) :=
    huv x ((lateTime_lt_iff (by linarith)).2 (by linarith)).le
  refine ⟨u, hu, fun a x hx _ => ?_, fun t ht => slices_congr fun y => ?_,
    fun t ht => slices_congr fun y => ?_⟩
  rotate_left
  · have h2 : -t < 0 := neg_neg_of_pos ht.1
    refine (h1 _ (lt_of_lt_of_eq (by linarith [ht.2]) (ends_inl (p := (-t, y)) h2).symm)).trans
      (congrArg v ((J.middle_eq_right (p := (-t, y)) ⟨by linarith [ht.2], h2⟩).2.symm.trans ?_))
    exact congrArg J.middle.map (Prod.ext (neg_add_eq_sub _ _) rfl)
  · exact (h1 _ (lt_of_lt_of_eq (by linarith [V'.start_lt_stop])
      (ends_inr (p := (t, y)) ht).symm)).trans (congrArg v (J.outer_right (p := (t, y)) ht).2.symm)
  have hx1 : V'.start - (b + 26) < x.1 := by
    by_contra! h
    have h2 := V'.time_inl (x := x) (by linarith)
    linarith [hx h2.1]
  have hxs : x ∈ J.neck.right.source := J.mem_right.2 (by linarith)
  have h2 := theory_equation_eq hp hxs hu hv.isField.1 (by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hx1] with y hy
    exact h1 y hy)
  have h3 := J.equation_term_right hc hc₁ (v := v) (by linarith) hw hxs hx fun _ _ => rfl
  have h4 : J.line.bundle.theory.equation 1 v (J.neck.right x) +
    ((J.equation hc β).term v (J.neck.right x) + η (J.neck.right x)) = 0 :=
      congrFun hv.equation_eq_zero (J.neck.right x)
  have h5 : partTerm V'.ends (.inr ()) hc₁ (fun t => smoothTransition (t - 1)) u x =
      partTerm V'.ends (.inr ()) hc₁ (fun t => smoothTransition (t - 1))
        (fun x => v (J.neck.right x)) x :=
    partTerm_congr V'.ends (k := .inr ()) hc₁ fun h y => h1 _ (by
      have h5 := mem_source_inr.1 ((V'.ends.map (.inr ())).map_target h)
      exact lt_of_lt_of_eq (by linarith [V'.start_lt_stop]) (ends_inr (p := (_, y)) h5).symm)
  have h6 : partTerm V'.ends (.inl ()) hc w u x =
      partTerm V'.ends (.inl ()) hc w (fun x => v (J.neck.right x)) x :=
    partTerm_congr V'.ends (k := .inl ()) hc fun h y => h1 _ (by
      have h6 := mem_source_inl.1 ((V'.ends.map (.inl ())).map_target h)
      exact hx1.trans_eq (((ends_inl (p := (_, y)) h6).trans (ends_inl h6).symm).trans
        (congrArg Prod.fst ((V'.ends.map (.inl ())).right_inv h))).symm)
  rw [h5, h6, h2, ← h3, ← hη x hxs, add_assoc]
  exact h4

end Joint

end FurtherProofs.MonopoleKnot.SliceDatum.Line
