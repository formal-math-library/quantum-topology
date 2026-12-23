/-
The maps of equations on cylinders that are constant outside of a slab.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ConstantSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Differential
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Homotopic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.DimensionBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Growth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.StartPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.RegularPath

/-!
# Equations on cylinders which are constant far out

On the cylinder over a datum of monopole Floer theory, take an equation whose perturbation has a
weight which is one far out.  Its continuation maps to the datum with more allowed pairs are
homotopic to the inclusion of the chains, up to a sign: on a path from the constant equation, small
perturbations with compact support in time make all monopoles of index at most one regular.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.areHomotopic`: the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {N : CountedDatum}
  {W : S.Continuation N N} {X : N.Enlargement}

namespace SpincBundle.Continuation

/-- The four-manifold where more pairs are allowed at both ends. -/
private def enlargeBoth (W : S.Continuation N N) (X : N.Enlargement) :
    S.Continuation X.datum X.datum :=
  W.change ⟨N.perturbation, N.isTame, X.allowed, X.gaugeField_mem⟩
    ⟨N.perturbation, N.isTame, X.allowed, X.gaugeField_mem⟩

/-- The classes of both ends as classes of the larger datum. -/
private def toClasses (x : ∀ k, (slices N X.datum k).CriticalClass) :
    ∀ k, (slices X.datum X.datum k).CriticalClass
  | .inl _ => X.toClass (x (.inl ()))
  | .inr _ => x (.inr ())

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem isConstantAfter {x : ∀ k, (slices N X.datum k).CriticalClass} {v : M → PairSpace}
    {k : Unit ⊕ Unit} {R : ℝ} (hv : (Ends.toEnd (W.enlarge X) k).IsConstantAfter v (x k) R) :
    (Ends.toEnd (W.enlargeBoth X) k).IsConstantAfter v (toClasses x k) R := by
  rcases k with k | k <;> exact hv

private theorem withLimits_subset (x : ∀ k, (slices N X.datum k).CriticalClass) :
    withLimits (Ends.toEnd (W.enlarge X)) x ⊆
      withLimits (Ends.toEnd (W.enlargeBoth X)) (toClasses x) :=
  fun _ ⟨v₀, w, R, h, h', h'', hv⟩ => ⟨v₀, w, R, h, h', h'', fun k => isConstantAfter (hv k)⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem isCylindrical_of_enlargeBoth {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : S.Family Λ} (hP : P.IsCylindrical (W.enlargeBoth X)) : P.IsCylindrical (W.enlarge X) where
  posDef := hP.posDef
  hasEnds := ⟨hP.hasEnds.isAdapted.imp fun R hR k => by
      rcases k with k | k
      · exact hR (.inl k)
      · exact hR (.inr k),
    fun hv => hP.hasEnds.isConstantFarOut fun k => isConstantAfter (hv k)⟩
  isPerturbation_or_disjoint := hP.isPerturbation_or_disjoint

end SpincBundle.Continuation

namespace SpincBundle.Cobordism.IsCylinder

open SpincBundle.Continuation

variable {j : Unit → OpenPartialHomeomorph (ℝ × N.Slice) M}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem enlargeBoth (h : W.IsCylinder j) : (W.enlargeBoth X).IsCylinder j where
  source_eq := h.source_eq
  isIdentification_plus := h.isIdentification_plus
  isIdentification_minus := h.isIdentification_minus
  disjoint := h.disjoint
  iUnion_target := h.iUnion_target
  exists_shift := h.exists_shift

private theorem IsOn.hasRegularSlices_enlarge {h : (W.enlargeBoth X).IsCylinder j} {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} (hP : h.IsOn P) :
    P.HasRegularSlices (W.enlarge X) fun _ _ => () where
  toIsCylindrical := isCylindrical_of_enlargeBoth hP.isCylindrical
  isRegular := isRegular_slices
  exists_lt_time t _ := h.exists_lt_time t
  isCondition := S.theory.isCondition_of_contDiff contDiff_const

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]

/-- **Regular paths**: small perturbations with compact support in time make all monopoles of index
at most `k` on a path regular. -/
private theorem exists_regular_path (h : (W.enlargeBoth X).IsCylinder j) (hE : finrank ℝ E = 4)
    (hf : HasFlatConnection N.isLocalFrameOn N.field) {a b : ℝ} (hab : a < b)
    {P₀ : S.Family (Unit × ℝ)} (hP₀ : h.IsOn P₀) (hA : P₀.KeepsAllowed (W.enlarge X))
    {F : ℤˣ → S.Family Unit} (hF : ∀ i, h.IsOn (F i))
    (hPF : ∀ (i : ℤˣ) (s : ℝ), 1 ≤ (i : ℤ) * s → ∀ᶠ t in 𝓝 s, P₀.AgreesAt ((), t) (F i) ())
    (hr : ∀ i x, ((F i).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits (Ends.toEnd (W.enlarge X)) x} 0) {k : ℤ} (hk : k ≤ 1) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ P : S.Family (Unit × ℝ), h.IsOn P ∧ P.KeepsAllowed (W.enlarge X) ∧
      (∀ (i : ℤˣ) (s : ℝ), 1 ≤ (i : ℤ) * s → ∀ᶠ t in 𝓝 s, P.AgreesAt ((), t) (F i) ()) ∧
      (∀ l, (h.neck ()).HasGrowth (fun v x => P.term l v x - P₀.term l v x) (Icc a b) ρ) ∧
      ∀ x, (P.problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ withLimits (Ends.toEnd (W.enlarge X)) x ∧ z.1.2 ∈ Icc (-1) 1} k := by
  obtain ⟨m, hm⟩ := h.exists_le_dimension X.isRegular hf
  obtain ⟨R, ζ, hRs, hR', hζ, hζs, hdet⟩ := h.exists_seq_detects (fun _ => X.isRegular) hab
  have hR (j : ℕ) : HasCompactSupport (R j).weight :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hRs j)
  choose A hA0 hAg using fun j => h.exists_hasGrowth (hζ j) (hζs j) (hRs j) (hR' j)
  have hm' {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
      {P : S.Family Λ} (hP : h.IsOn P) {x d} (z) (hz : z ∈ (P.problem fun _ _ => ()).solutions
        (Ends.ofDimension (W.enlarge X) (P.problem fun _ _ => ()) x d)) : m + finrank ℝ Λ ≤ d :=
    hm hP.isCylindrical z ⟨hz.1, withLimits_subset x hz.2.1, hz.2.2⟩
  induction n : (k - m).toNat generalizing k ρ with
  | zero =>
    refine ⟨P₀, hP₀, hA, hPF, fun l => ?_, fun x z hz L hL hL' hi => ?_⟩
    · exact (Neck.hasGrowth_of_eq_zero fun v p => sub_self _).mono hρ.le
    · have h1 := hm' hP₀ z ⟨hz.1, hz.2.1, L, hL, hL', rfl⟩
      have h2 : finrank ℝ (Unit × ℝ) = 1 := by simp [finrank_zero_of_subsingleton (M := Unit)]
      rw [h2] at h1
      omega
  | succ n ih =>
    obtain ⟨P, hP, hPA, hPF, hPg, hPk⟩ := ih (k := k - 1) (by omega) (half_pos hρ) (by omega)
    have hQ (n : ℕ) : h.IsOn (P.withTerms hP.metric_eq_one hR hζ n) :=
      (hP.comp (f := fun p : Unit × ℝ × (Fin n → ℝ) => (p.1, p.2.1)) (by fun_prop)).addTerms
        (J := Fin n) (fun j => hR j) (fun j => hR' j) (fun j => hζ j) (b := fun j p => p.2.2 j)
          fun j => by fun_prop
    have hPE : P.HasRegularEnds (W.enlarge X) fun _ _ => () :=
      { toHasRegularSlices := hP.hasRegularSlices_enlarge, keepsAllowed := hPA }
    obtain ⟨n, hn⟩ := hPE.exists_regular_path hE (Sum.rec (fun _ => hf) fun _ => hf)
      (o := fun k => (endSigns N X.datum k).signs) (n := fun k a b => integralRigid
        (orientations N X.datum k) a b) (Sum.rec (fun _ => N.isCount_normalSigns)
          fun _ => X.datum.isCount_normalSigns) hP.metric_eq_one hR hζ
      (fun n => (hQ n).hasRegularSlices_enlarge)
      (fun x l u hu hc hz L hL => hdet hP u (withLimits_subset x hu) hc hz hL)
      (fun i => (hF i).hasRegularSlices_enlarge) hPF hr hk (b := m + 1)
      (fun n x d z hz => by
        have h1 := hm' (hQ n) z hz
        rw [finrank_prod, finrank_prod, finrank_zero_of_subsingleton (M := Unit), finrank_self,
          finrank_fin_fun] at h1
        omega) hPk
    have hA1 := Finset.sum_nonneg fun (j : Fin n) (_ : j ∈ Finset.univ) => hA0 j
    obtain ⟨e, he, her, he0, hQe, hQk⟩ := hn (ρ / 2 / (1 + ∑ j : Fin n, A j)) (by positivity)
    refine ⟨_, (hQ n).comp _, hQe.keepsAllowed, fun i s hs => ?_, fun l => ?_, hQk⟩
    · have hs2 : 1 ≤ s ^ 2 := by
        rcases Int.units_eq_one_or i with rfl | rfl
        · have : 1 ≤ s := by simpa using hs
          nlinarith
        · have : 1 ≤ -s := by simpa using hs
          nlinarith
      filter_upwards [he0 s hs2, hPF i s hs] with t ht ht'
      refine ((P.withTerms hP.metric_eq_one hR hζ n).agreesAt_comp _ ((), t)).trans
        (Family.AgreesAt.trans ?_ ht')
      have h1 := Family.agreesAt_withTerms hP.metric_eq_one hR hζ n ((), t)
      rwa [← ht] at h1
    · refine (((hPg l).add (Neck.HasGrowth.sum (s := Finset.univ) fun (j : Fin n) _ =>
        (hAg j ()).const_smul (e l j))).congr fun v p => ?_).mono ?_
      · exact (congrArg (· - P₀.term l v _) (P.withTerms_term hP.metric_eq_one hR hζ n
          (l.1, l.2, e l) v _)).trans (add_sub_right_comm _ _ _)
      · have h1 : ∑ j : Fin n, |e l j| * A j ≤ ρ / 2 := by
          refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            ((norm_le_pi_norm (e l) j).trans (her l)) (hA0 j)).trans ?_
          rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        linarith

/-- **Equations on a cylinder which are constant far out** have the inclusion of the chains as their
map, up to a homotopy and the sign of the constant equation.  The equations on a path from the
constant equation keep the allowed pairs, and `C` contains the limits of the monopoles of dimension
minus one for all equations near the path. -/
theorem areHomotopic (h : W.IsCylinder j) {c : N.Slice → Fin 3 → ℝ}
    (hc : IsTame N.isLocalFrameOn N.field fun _ => (c, 0)) (hE : finrank ℝ E = 4)
    (hf : HasFlatConnection N.isLocalFrameOn N.field) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ1 : ∀ t, β t ∈ Icc 0 1) {R : ℝ} (hβR : ∀ t, R < |t| → β t = 1) {K : Set M}
    {B : Set (M → PairSpace)} (hB : S.IsFormRange K B)
    (hk : ∀ l ∈ Icc (0 : ℝ) 1, (W.enlarge X).Keeps univ (h.equation hc fun t => 1 - l + l * β t))
    (hk1 : ∀ η ∈ B, (W.enlarge X).Keeps univ ((h.equation hc β).add fun _ => (2 : ℝ) • η))
    {C : Set (N.CriticalClass × X.datum.CriticalClass)} {a b : ℝ} (hab : a < b)
    (hC : ∃ ρ > 0, ∀ {Q : S.Family Unit} {γ : ℝ → ℝ} {η : M → PairSpace},
      Q.IsCylindrical (W.enlarge X) → Q.metric () = 1 → ContDiff ℝ ∞ γ → (∀ t, γ t ∈ Icc 0 1) →
        (∀ t, R < |t| → γ t = 1) → η ∈ B →
          (h.neck ()).HasGrowth (fun v x => Q.term () v x -
            ((h.equation hc γ).add fun _ => (2 : ℝ) • η).term v x) (Icc a b) ρ →
            ∀ {v x y}, v ∈ withLimits (Ends.toEnd (W.enlarge X)) (limits x y) →
              (Q.problem fun _ _ => ()).IsSolution ((), v) →
                (Q.problem fun _ _ => ()).HasDimension ((), v) (-1) → (x, y) ∈ C) {g}
    (hg : (W.enlarge X).IsMapOf (h.equation hc β) B g) {χ : ℤˣ}
    (hχ : ∀ {P : S.Family Unit} (hP : P.IsCylindrical (W.enlarge X)), h.IsConstant P →
      (W.enlarge X).map hP = χ • X.map) : CountedDatum.AreHomotopic C X.map (χ • g) := by
  obtain ⟨Q, hQ, -, ⟨η, hη, h0⟩, rfl⟩ := hg
  obtain ⟨ρ, hρ, hC⟩ := hC
  have h₂ : (W.enlargeBoth X).IsCylinder j := h.enlargeBoth
  obtain ⟨P₀, hP₀, hs0, hs1, hs⟩ := h₂.exists_start hc hβ hβR (hB.isForm hη)
  have hB0 : (0 : M → PairSpace) ∈ B := by
    have h1 := hB.eventually_smul_mem
      (show S.IsForm 0 from ⟨MetricBundle.isSmooth_zero, .zero, fun _ => ⟨rfl, rfl⟩⟩) (by simp)
    simpa using h1.self_of_nhds
  have hB2 {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : ∃ η' ∈ B, (2 : ℝ) • η' = l • η := by
    refine ⟨(l / 2) • η, hB.convex.smul_mem_of_zero_mem hB0 hη
      ⟨by linarith [hl.1], by linarith [hl.2]⟩, ?_⟩
    rw [smul_smul]
    congr 1
    ring
  have hA : P₀.KeepsAllowed (W.enlarge X) := Keeps.keepsAllowed (C := univ) fun l => by
    rcases hs l.2 with ⟨t, ht, h1⟩ | ⟨t, ht, h1⟩
    · exact h1 ▸ hk t ht
    · obtain ⟨η', hη', h2⟩ := hB2 ht
      exact h1 ▸ h2 ▸ hk1 η' hη'
  -- the equations at the ends of the path
  let F (i : ℤˣ) : S.Family Unit :=
    P₀.comp (f := fun _ : Unit => ((), ((i : ℤ) : ℝ))) contDiff_const
  have hF (i : ℤˣ) : h₂.IsOn (F i) := hP₀.comp contDiff_const
  have hPF (i : ℤˣ) (s : ℝ) (hs : 1 ≤ (i : ℤ) * s) :
      ∀ᶠ t in 𝓝 s, P₀.AgreesAt ((), t) (F i) () := by
    have h1 {s t : ℝ} (h1 : P₀.equation ((), s) = P₀.equation ((), t)) :
        P₀.AgreesAt ((), s) P₀ ((), t) := ⟨congrArg Equation.metric h1, congrArg Equation.term h1⟩
    rcases Int.units_eq_one_or i with rfl | rfl
    · have h2 : 1 ≤ s := by simpa using hs
      filter_upwards [lt_mem_nhds (show 1 / 2 < s by linarith)] with t ht
      exact h1 ((hs1 t ht).trans (hs1 _ (by norm_num)).symm)
    · have h2 : 1 ≤ -s := by simpa using hs
      filter_upwards [gt_mem_nhds (show s < -1 / 2 by linarith)] with t ht
      exact h1 ((hs0 t ht).trans (hs0 _ (by norm_num)).symm)
  have hF0 : h₂.IsConstant (F (-1)) := by
    have h1 := hs0 ((-1 : ℤˣ) : ℤ) (by norm_num)
    refine ⟨congrArg Equation.metric h1, fun i v x hx => ?_⟩
    refine (congrFun₂ (congrArg Equation.term h1) v x).trans ((congrArg (_ + ·)
      (((h₂.neck ()).perturb hc).term_eq_smul (fun _ => 1 - 1) v x)).trans ?_)
    rw [sub_self, zero_smul, add_zero]
    rfl
  have hF1 : (F 1).AgreesAt () Q () := by
    have h1 := (hs1 ((1 : ℤˣ) : ℤ) (by norm_num)).trans h0.symm
    exact ⟨congrArg Equation.metric h1, congrArg Equation.term h1⟩
  have hr (i x) : ((F i).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits (Ends.toEnd (W.enlarge X)) x} 0 := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · have h1 : (F 1).problem (fun _ _ => ()) = Q.problem fun _ _ => () :=
        congrArg₂ (fun m t => (⟨fun _ => m, fun _ => t, fun _ _ => ()⟩ :
          Problem S.theory Unit Unit)) hF1.1 hF1.2
      rw [h1]
      exact fun z hz L hL hF hi => hQ.isRegularTo x z ⟨hz.1, hz.2, by simp⟩ L hL hF
        (hi.trans zero_le_two)
    · exact (h₂.isRegularTo (fun _ => X.isRegular) (hF (-1)).isCylindrical hF0 _).mono
        fun z hz => withLimits_subset x hz
  obtain ⟨P, hP, hPA, hPF, hPg, hPr⟩ :=
    h₂.exists_regular_path hE hf hab hP₀ hA hF hPF hr le_rfl hρ
  have hPF' (i : ℤˣ) (s : ℝ) (hs : 1 ≤ (i : ℤ) * s) :
      ∀ᶠ m in 𝓝 ((), s), P.AgreesAt m (F i) m.1 :=
    (continuous_snd.tendsto' ((), s) s rfl).eventually (hPF i s hs)
  have hPr' (x) : (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ withLimits (Ends.toEnd (W.enlarge X)) x} 1 := by
    rintro ⟨⟨⟨⟩, s⟩, v⟩ hz
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · exact hPr x _ ⟨hz.1, hz.2, hs⟩
    · obtain ⟨i, hi⟩ : ∃ i : ℤˣ, 1 ≤ (i : ℤ) * s := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hs | hs
        · exact ⟨-1, by norm_num; linarith⟩
        · exact ⟨1, by norm_num; linarith⟩
      exact Family.isRegularTo_singleton (k := 0) (hPF' i s hi) (hr i x) hz.2 _ ⟨hz.1, rfl⟩
  obtain ⟨H, hH, hH'⟩ := exists_map_sub_eq_of_isRegularTo hE
    { toHasRegularSlices := hP.hasRegularSlices_enlarge, keepsAllowed := hPA }
    (isCylindrical_of_enlargeBoth (hF (-1)).isCylindrical) hQ.hasRegularEnds.toIsCylindrical
    (by simpa using hPF' (-1) (-1) (by norm_num))
    ((by simpa using hPF' 1 1 (by norm_num) : ∀ᶠ m in 𝓝 ((), 1), P.AgreesAt m (F 1) ()).mono
      fun m hm => hm.trans hF1) hPr'
  rw [hχ _ ⟨hF0.metric_eq, hF0.term_eq⟩] at hH
  have h1 := CountedDatum.AreHomotopic.smul (E := C) ⟨H, hH, fun x y hxy => ?_⟩ χ
  · rwa [smul_smul, Int.units_mul_self, one_smul] at h1
  obtain ⟨m, v, hv, h1, h2⟩ := hH' x y hxy
  have h3 := Family.hasDimension_of_agreesAt
    (P.agreesAt_comp (f := fun _ : Unit => m) contDiff_const ()) h2
  rw [finrank_prod, finrank_zero_of_subsingleton (M := Unit), finrank_self] at h3
  have h4 {γ : ℝ → ℝ} {ζ : M → PairSpace} (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ t, γ t ∈ Icc 0 1)
      (hγR : ∀ t, R < |t| → γ t = 1) (hζ : ζ ∈ B)
      (h4 : P₀.equation m = (h.equation hc γ).add fun _ => (2 : ℝ) • ζ) : (x, y) ∈ C := by
    have h5 := hPg m
    rw [show P₀.term m = _ from congrArg Equation.term h4] at h5
    exact hC (isCylindrical_of_enlargeBoth
      (hP.comp (f := fun _ : Unit => m) contDiff_const).isCylindrical) (hP.metric_eq_one m) hγ hγ1
        hγR hζ h5 hv ⟨h1.isField, h1.equation_eq_zero, rfl⟩ h3
  rcases hs m.2 with ⟨l, hl, h5⟩ | ⟨l, hl, h5⟩
  · refine h4 (γ := fun t => 1 - l + l * β t) (contDiff_const.add (contDiff_const.mul hβ))
      (fun t => ?_) (fun t ht => ?_) hB0 (h5.trans ?_)
    · have h6 := hβ1 t
      exact ⟨by nlinarith [hl.1, hl.2, h6.1], by nlinarith [hl.1, hl.2, h6.2]⟩
    · rw [hβR t ht]
      ring
    · refine (Equation.mk.injEq ..).mpr ⟨rfl, funext fun v => ?_⟩
      rw [smul_zero, add_zero]
      rfl
  · obtain ⟨ζ, hζ, h6⟩ := hB2 hl
    exact h4 hβ hβ1 hβR hζ (h6 ▸ h5)

end SpincBundle.Cobordism.IsCylinder

end FurtherProofs.MonopoleKnot
