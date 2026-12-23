/-
Lines between data with hills keep the allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.HillEnds
import Canon.Lemmas.MonopoleFloer.Lines.LineRates
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Lines between data with hills

A closed range of the classes of a datum with hills is sent into one of the other datum by the
monopoles on a line between the two data.  The bounds depend on the line and on the depth of the
hills only.  Between the cylinders every metric and every form in a compact family is allowed, and
small forms may be added.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_keeps_of_family`: for a family of metrics and
  forms between the cylinders.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_keeps`: for a family of metrics.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.Line

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (V : D.Line D' f f')

/-- Far out on the second end the equation is that of the datum. -/
private theorem exists_term_eq : ∃ a, ∀ {G : V.frame.Stretch} (v : ℝ × Y → PairSpace) (t : ℝ)
    (y : D'.Slice), a < t → V.ends.map (.inr ()) (t, y) ∉ V.core ∧
      (V.equation G).term v (V.ends.map (.inr ()) (t, y)) =
        (SpincBundle.Ends.toEnd V.ends (.inr ())).term 1 v (V.ends.map (.inr ()) (t, y)) := by
  obtain ⟨P, hP, -, hf, hm⟩ := V.ends.exists_isOver Unit (G := 1) (fun _ => Matrix.PosDef.one)
    fun _ _ => .of_forall fun _ => rfl
  obtain ⟨a, ha⟩ := hP.isAdapted
  refine ⟨max a 2, fun {G} v t y ht => ?_⟩
  obtain ⟨hta, ht2⟩ := max_lt_iff.1 ht
  have h1 : (V.ends.map (.inr ()) (t, y)).1 = V.stop + (t + 1 * 20) :=
    congrArg Prod.fst (V.map_inr (t + 1 * 20) y (add_pos (zero_le_two.trans_lt ht2) (by norm_num)))
  refine ⟨fun h => ?_, (congrArg₂ (· + ·) (Eq.trans ?_ (ha (.inr ()) () v t y
    (by simpa using hta))) (image_eq_zero_of_notMem_tsupport fun h => ?_)).trans (add_zero _)⟩
  · linarith [h.1.2]
  · rw [hP.term_eq (fun m hm' => absurd (hm m) (not_exists.2 hm')), hf, finsum_eq_sum_of_fintype]
    rw [Pi.zero_apply, zero_add]
    exact Finset.sum_apply (V.ends.map (.inr ()) (t, y)) Finset.univ fun k =>
      (V.ends.endTerm k).term (V.ends.endTerm k).weight v
  · linarith [(V.tsupport_base_subset h).1.2]

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {c : D.Slice → Fin 3 → ℝ}
  {c' : D'.Slice → Fin 3 → ℝ} (hf : HasFlatConnection D.isLocalFrameOn D.field)
  (hf' : HasFlatConnection D'.isLocalFrameOn D'.field)
  (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0))
  (hc' : IsTame D'.isLocalFrameOn D'.field fun _ => (c', 0)) (hV : V.HasBase c c')
  (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (ha' : IsAdmissiblePerturbation D'.isLocalFrameOn D'.field D'.perturbation) {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Z : Set Λ} (hZ : IsCompact Z)
include hf hf' hc hc' hV ha ha' hZ

/-- **Lines between data with hills** keep the allowed pairs.  Between the cylinders the metrics and
the forms of the family `Q` act. -/
theorem exists_keeps_of_family {Q : V.bundle.Family Λ}
    (hQ : ∀ l, ∀ x ∉ V.core, (Q.metric l).toFun x = 1 ∧ Q.form l x = 0) : ∃ K : ℝ → ℝ, ∀ L, ∃ B,
      V.bundle.IsFormRange V.core B ∧ ∃ R, ∀ {k : ℝ → ℝ} {K₀ K₁ : ℝ}, IsHillProfile k K₀ K₁ →
        R ≤ K₀ → ∀ {p σ p' σ'} (P : D.Push p σ k) (P' : D'.Push p' σ' k),
          ∀ᶠ n in atTop, ∀ {R₀ L' : ℝ} {A : Set (P.datum n).BlownUpClass}
            {A' : Set (P'.datum n).BlownUpClass} (h : P.IsClosedRange R₀ L A)
            (h' : P'.IsClosedRange (K L) L' A') (d : (P.datum n).OrientationData)
            (d' : (P'.datum n).OrientationData),
            let W := V.change (P.change n A) (P'.change n A')
            ∀ η ∈ B, ∀ l ∈ Z, SpincBundle.Continuation.Keeps (N := h.counted d)
              (N' := h'.counted d') W.ends univ
                ((W.equation (Q.metric l)).add fun _ => Q.form l + (2 : ℝ) • η) := by
  obtain ⟨C, hC⟩ := Push.exists_keeps_of_hasRate (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := ℝ × Y) hf hf'
  have hw := isLateWeight_smoothTransition Z
  obtain ⟨_, hr⟩ := V.exists_rate_le_of_family hc hc' hV ha ha' hZ hQ hw hw 0
  choose L' B hB hr using hr (2 * C)
  choose R hR using hC
  refine ⟨fun L => R (L' (L + C)), fun L => ⟨B (L + C), hB _, R (L' (L + C)),
    fun {k K₀ K₁} hk hK p σ p' σ' P P' => ?_⟩⟩
  filter_upwards [hR (L' (L + C)) hk hK P P',
    ((P.tendsToPerturbation hk).tendsto_nearHills.prodMk
      (P'.tendsToPerturbation hk).tendsto_nearHills).eventually (hr (L + C))]
    with n h1 h2 R₀ L₁ A A' h h' d d'
  intro W η hη l hl
  obtain ⟨a, ha⟩ := W.exists_term_eq
  have hη0 {x : ℝ × Y} (hx : x ∉ V.core) : Q.form l x + (2 : ℝ) • η x = 0 := by
    rw [(hQ l x hx).2, zero_add, image_eq_zero_of_notMem_tsupport fun h =>
      hx ((hB _).tsupport_subset hη h), smul_zero]
  refine h1 h h' d d' W.ends (a := max a 0)
    (fun x hx => (hQ l x (V.time_pos_iff.1 (by
      have h3 : 0 < V.cylinders.time x - 20 := (max_lt_iff.1 hx).2
      exact h3.trans_le (sub_le_self _ (by norm_num))))).1)
    (fun v t y ht => ?_) fun v hv hs hev => ?_
  · obtain ⟨h3, h4⟩ := ha (G := Q.metric l) v t y (max_lt_iff.1 ht).1
    exact (congrArg₂ (· + ·) h4 (hη0 h3)).trans (add_zero _)
  · filter_upwards [hev, (tendsto_atTop_add_const_right atTop 4 tendsto_id).eventually hev,
      eventually_ge_atTop 1] with t ht ht4 ht1
    have h3 : Real.smoothTransition (2 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    have h4 : Real.smoothTransition (t + 4 - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.2 (add_le_add ht1 (by norm_num)))
    refine (h2 (P.change n A) (P'.change n A') rfl η hη l hl t t ht1 ht1 (.inl h3) (.inl h3) v hv
      (solvesUntil_of_isSolution hs t t)).2 ?_ ht.1
    have h5 : (P.change n A).datum.weighted c (Real.smoothTransition (t + 4 - 1)) =
        (P.datum n).perturbation := (congrArg _ h4).trans (weighted_one _ _)
    have h6 : (P'.change n A').datum.weighted c' (Real.smoothTransition (t + 4 - 1)) =
        (P'.datum n).perturbation := (congrArg _ h4).trans (weighted_one _ _)
    refine le_trans ((congrArg₂ (perturbedValue D.isLocalFrameOn D.field) h5 (congrArg
      ((W.ends.toEnd (.inl ())).slice v) (neg_one_mul (t + 4)).symm)).trans_le ht4.2.1) ?_
    refine (by linarith : C ≤ -C + 2 * C).trans (add_le_add (ht4.2.2.trans_eq ?_) le_rfl)
    exact (congrArg₂ (perturbedValue D'.isLocalFrameOn D'.field) h6 (congrArg
      ((W.ends.toEnd (.inr ())).slice v) (one_mul (t + 4)).symm)).symm

/-- Lines between data with hills keep the allowed pairs, for a family of metrics between the
cylinders. -/
theorem exists_keeps {G : Λ → V.frame.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (hG1 : ∀ l, ∀ x ∉ V.core, (G l).toFun x = 1) : ∃ K : ℝ → ℝ, ∀ L, ∃ B,
      V.bundle.IsFormRange V.core B ∧ ∃ R, ∀ {k : ℝ → ℝ} {K₀ K₁ : ℝ}, IsHillProfile k K₀ K₁ →
        R ≤ K₀ → ∀ {p σ p' σ'} (P : D.Push p σ k) (P' : D'.Push p' σ' k),
          ∀ᶠ n in atTop, ∀ {R₀ L' : ℝ} {A : Set (P.datum n).BlownUpClass}
            {A' : Set (P'.datum n).BlownUpClass} (h : P.IsClosedRange R₀ L A)
            (h' : P'.IsClosedRange (K L) L' A') (d : (P.datum n).OrientationData)
            (d' : (P'.datum n).OrientationData),
            let W := V.change (P.change n A) (P'.change n A')
            ∀ η ∈ B, ∀ l ∈ Z, SpincBundle.Continuation.Keeps (N := h.counted d)
              (N' := h'.counted d') W.ends univ
                ((W.equation (G l)).add fun _ => (2 : ℝ) • η) := by
  let Q := V.ends.family hG V.isCompact_core hG1 V.disjoint_core_endTerm (J := Empty)
    (R := Empty.elim) (fun j => j.elim) (fun j => j.elim) (b := Empty.elim) fun j => j.elim
  have h1 (l : Λ) (η : ℝ × Y → PairSpace) : Q.form l + (2 : ℝ) • η = (2 : ℝ) • η := zero_add _
  have h2 := V.exists_keeps_of_family hf hf' hc hc' hV ha ha' hZ (Q := Q)
    fun l x hx => ⟨hG1 l x hx, rfl⟩
  simp only [h1] at h2
  exact h2

end FurtherProofs.MonopoleKnot.SliceDatum.Line
