import Canon.Other.Proofs.Knot.Surface.BandLink
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy

/-!
# Isotopy of band links is given by one smooth family

A band link may be renumbered, some of its components reversed and some of its vectors negated.
With this, smooth families of band links can be inverted and concatenated, so isotopic band links
are joined by one family, which may be taken constant before time zero and after time one.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Negation keeps the point of a vector. -/
@[simp] lemma proj_negVector (x : TangentBundle I M) : (negVector I x).proj = x.proj := rfl

/-- Negation of vectors is an involution. -/
@[simp] lemma negVector_negVector (x : TangentBundle I M) :
    negVector I (negVector I x) = x := by
  obtain ⟨p, v⟩ := x
  show (⟨p, - -v⟩ : TangentBundle I M) = ⟨p, v⟩
  rw [neg_neg]

variable [IsManifold I ∞ M]

/-- Negation of tangent vectors is smooth. -/
lemma contMDiff_negVector : ContMDiff I.tangent I.tangent ∞ (negVector I (M := M)) := by
  intro x
  have h := Bundle.contMDiffAt_totalSpace.1
    (contMDiff_id (I := I.tangent) (n := ∞) x : ContMDiffAt I.tangent I.tangent ∞ _ x)
  refine Bundle.contMDiffAt_totalSpace.2
    ⟨h.1, (contDiff_neg.contMDiff.contMDiffAt.comp x h.2).congr_of_eventuallyEq ?_⟩
  have hmem : ∀ᶠ y in 𝓝 x,
      y.proj ∈ (trivializationAt E (TangentSpace I) x.proj).baseSet :=
    (FiberBundle.continuous_proj E _).continuousAt.eventually_mem
      ((trivializationAt E (TangentSpace I) x.proj).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' x.proj))
  filter_upwards [hmem] with y hy
  exact ((trivializationAt E (TangentSpace I) x.proj).linear ℝ hy).map_neg y.2

namespace IsBandFamily

/-- The core of a component of a family of bands is smooth. -/
lemma contMDiff_proj {n : ℕ} {band : Fin n → ℝ → TangentBundle I M} (hb : IsBandFamily band)
    (i : Fin n) : ContMDiff 𝓘(ℝ) I ∞ fun t => (band i t).proj :=
  (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp (hb.smooth i)

/-- Renumbering, reversing some components and negating some of the vectors keep a family of
bands. -/
lemma reindex {m n : ℕ} {band : Fin n → ℝ → TangentBundle I M} (hb : IsBandFamily band)
    {σ : Fin m → Fin n} (hσ : Function.Injective σ) (r s : Fin m → Bool) :
    IsBandFamily fun i t => if s i then negVector I (band (σ i) (if r i then -t else t))
      else band (σ i) (if r i then -t else t) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j a b h => ?_, fun i t => ?_⟩
  · have hsm : ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => band (σ i) (if r i then -t else t) := by
      refine (hb.smooth (σ i)).comp (contMDiff_iff_contDiff.2 ?_)
      cases r i <;> simp [contDiff_fun_id, contDiff_neg]
    cases s i
    · simpa using hsm
    · simpa [Function.comp_def] using contMDiff_negVector.comp hsm
  · rcases hb.periodic (σ i) with hp | hp
    · refine .inl fun t => ?_
      cases r i <;> simp [hp]
      rw [← hp (-1 + -t), show -1 + -t + 1 = -t by ring]
    · refine .inr fun t => ?_
      cases s i <;> cases r i <;> simp [hp]
      all_goals rw [show -t = -1 + -t + 1 by ring, hp]; simp
  · have h' : (band (σ i) (if r i then -a else a)).proj =
        (band (σ j) (if r j then -b else b)).proj := by
      cases hi : s i <;> cases hj : s j <;> simpa [hi, hj] using h
    obtain ⟨hij, k, hk⟩ := hb.injective _ _ _ _ h'
    obtain rfl := hσ hij
    refine ⟨rfl, ?_⟩
    cases hr : r i <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at hk
    · exact ⟨k, hk⟩
    · exact ⟨-k, by push_cast; linarith⟩
  · set γ : ℝ → M := fun y => (band (σ i) y).proj with hγ
    set u : ℝ → ℝ := fun y => if r i then -y else y with hu
    set c : ℝ := if r i then -1 else 1 with hc
    set d : ℝ := if s i then -1 else 1 with hd
    have hdu : HasDerivAt u c t := by
      simp only [hu, hc]
      cases r i <;> simp [hasDerivAt_id', hasDerivAt_neg']
    have hv : curveVelocity I (γ ∘ u) t = c • curveVelocity I γ (u t) := by
      rw [curveVelocity_comp ((hb.contMDiff_proj (σ i)).mdifferentiableAt (by simp))
        hdu.differentiableAt, hdu.deriv]
    have hne : c ≠ 0 ∧ d ≠ 0 := by simp only [hc, hd]; cases r i <;> cases s i <;> simp
    have hli := (hb.independent (σ i) (u t)).units_smul ![Units.mk0 c hne.1, Units.mk0 d hne.2]
    have e : (![Units.mk0 c hne.1, Units.mk0 d hne.2] •
        ![curveVelocity I γ (u t), (band (σ i) (u t)).2] : Fin 2 → TangentSpace I (γ (u t))) =
        ![curveVelocity I (γ ∘ u) t, d • (band (σ i) (u t)).2] := by
      rw [hv]; funext j; fin_cases j <;> simp [Units.smul_def]
    rw [e] at hli
    cases hs : s i <;> simp only [hd, hs, Bool.false_eq_true, if_false, if_true, one_smul,
      neg_one_smul] at hli ⊢ <;> exact hli

end IsBandFamily

namespace BandLink

/-- A band link is joined to itself in one step. -/
lemma IsotopyStep.refl (L : BandLink I M) : L.IsotopyStep L :=
  ⟨Equiv.refl _, fun _ => false, fun _ => false, fun i p => L.band i p.2,
    fun i => (L.isBandFamily.smooth i).comp (contMDiff_iff_contDiff.2 contDiff_snd),
    fun _ => L.isBandFamily, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A family of band links may be run backwards. -/
lemma IsotopyStep.symm {L L' : BandLink I M} (h : L.IsotopyStep L') : L'.IsotopyStep L := by
  obtain ⟨e, r, s, Φ, hs, hb, h0, h1⟩ := h
  refine ⟨e.symm, fun i => r (e.symm i), fun i => s (e.symm i),
    fun i p => if s (e.symm i)
      then negVector I (Φ (e.symm i) (1 - p.1, if r (e.symm i) then -p.2 else p.2))
      else Φ (e.symm i) (1 - p.1, if r (e.symm i) then -p.2 else p.2),
    fun i => ?_, fun u => (hb (1 - u)).reindex e.symm.injective _ _, fun i t => ?_,
    fun i t => ?_⟩
  · have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        fun p : ℝ × ℝ => Φ (e.symm i) (1 - p.1, if r (e.symm i) then -p.2 else p.2) := by
      refine (hs _).comp (contMDiff_iff_contDiff.2 ?_)
      cases r (e.symm i) <;> simp <;> fun_prop
    dsimp only
    cases s (e.symm i)
    · simpa using hsm
    · simpa [Function.comp_def] using contMDiff_negVector.comp hsm
  · simp only [sub_zero, h1, e.apply_symm_apply]
    cases r (e.symm i) <;> cases s (e.symm i) <;> simp
  · simp only [sub_self, h0]

/-- Two families of band links may be concatenated. -/
lemma IsotopyStep.trans {L L' L'' : BandLink I M} (h : L.IsotopyStep L')
    (h' : L'.IsotopyStep L'') : L.IsotopyStep L'' := by
  obtain ⟨e, r, s, Φ, hs, hb, h0, h1⟩ := h
  obtain ⟨e', r', s', Ψ, hs', hb', h0', h1'⟩ := h'
  let a : ℝ → ℝ := fun u => Real.smoothTransition (3 * u)
  let b : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hbb : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp (by fun_prop)
  let F : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun i p => Φ i (a p.1, p.2)
  let G : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    if s i then negVector I (Ψ (e i) (b p.1, if r i then -p.2 else p.2))
    else Ψ (e i) (b p.1, if r i then -p.2 else p.2)
  have hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (F i) := fun i =>
    (hs i).comp (contMDiff_iff_contDiff.2 ((ha.comp contDiff_fst).prodMk contDiff_snd))
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (G i) := fun i => by
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        fun p : ℝ × ℝ => Ψ (e i) (b p.1, if r i then -p.2 else p.2) := by
      refine (hs' _).comp (contMDiff_iff_contDiff.2 ?_)
      cases r i <;> simp <;> fun_prop
    simp only [G]
    cases s i
    · simpa using hsm
    · simpa [Function.comp_def] using contMDiff_negVector.comp hsm
  have hmid : ∀ i p, 1 / 3 < p.1 → p.1 < 2 / 3 → F i p = G i p := fun i p l u => by
    simp only [F, G, a, b, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 3 * p.1),
      Real.smoothTransition.zero_of_nonpos (by linarith : 3 * p.1 - 2 ≤ 0), h1, h0']
  refine ⟨e.trans e', fun i => xor (r i) (r' (e i)), fun i => xor (s i) (s' (e i)),
    fun i p => if p.1 ≤ 1 / 2 then F i p else G i p, fun i p => ?_, fun u => ?_, fun i t => ?_,
    fun i t => ?_⟩
  · rcases lt_or_ge p.1 (2 / 3) with hp | hp
    · refine (hF i p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
      split_ifs with hq'
      · rfl
      · exact (hmid i q (by linarith) hq).symm
    · refine (hG i p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 / 3 : ℝ) < p.1 by linarith)] with q hq
      split_ifs with hq'
      · exact hmid i q hq (by linarith)
      · rfl
  · by_cases h2 : u ≤ 1 / 2
    · simpa only [h2, if_true] using hb (a u)
    · simpa only [h2, if_false] using (hb' (b u)).reindex e.injective r s
  · simp only [F, a, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero,
      Real.smoothTransition.zero]
    exact h0 i t
  · simp only [G, b, if_neg (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), h1']
    rcases Bool.eq_false_or_eq_true (r i) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (r' (e i)) with hy | hy <;>
      rcases Bool.eq_false_or_eq_true (s i) with hz | hz <;>
      rcases Bool.eq_false_or_eq_true (s' (e i)) with hw | hw <;> simp [hx, hy, hz, hw]

variable (I M) in
/-- Being joined by one family of band links is an equivalence relation. -/
lemma isotopyStep_equivalence : Equivalence (IsotopyStep (I := I) (M := M)) :=
  ⟨IsotopyStep.refl, IsotopyStep.symm, IsotopyStep.trans⟩

/-- Band links are isotopic exactly when one smooth family of band links joins them. -/
lemma isIsotopic_iff_isotopyStep {L L' : BandLink I M} :
    L.IsIsotopic L' ↔ L.IsotopyStep L' :=
  (isotopyStep_equivalence I M).eqvGen_iff

/-- Isotopic band links are joined by one family which is constant before time zero and after
time one. -/
lemma IsIsotopic.exists_stationary_family {L L' : BandLink I M} (h : L.IsIsotopic L') :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (r s : Fin L.numComponents → Bool)
      (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
      (∀ u, IsBandFamily fun i t => Φ i (u, t)) ∧
      (∀ i, ∀ u ≤ (0 : ℝ), ∀ t, Φ i (u, t) = L.band i t) ∧
      ∀ i, ∀ u ≥ (1 : ℝ), ∀ t, Φ i (u, t) =
        if s i then negVector I (L'.band (e i) (if r i then -t else t))
        else L'.band (e i) (if r i then -t else t) := by
  obtain ⟨e, r, s, Φ, hs, hb, h0, h1⟩ := isIsotopic_iff_isotopyStep.1 h
  refine ⟨e, r, s, fun i p => Φ i (Real.smoothTransition p.1, p.2), fun i => (hs i).comp
      (contMDiff_iff_contDiff.2 ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)), fun u => hb (Real.smoothTransition u), fun i u hu t => ?_,
        fun i u hu t => ?_⟩
  · simp only [Real.smoothTransition.zero_of_nonpos hu, h0]
  · simp only [Real.smoothTransition.one_of_one_le hu, h1]

end BandLink

end Canon
