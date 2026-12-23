/-
Expansions to every order and polyhomogeneity.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Expansion
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Taylor
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Uniqueness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Polyhomogeneity and expansions to every order

A function is polyhomogeneous on the part `y ≥ 0` of an open set exactly when it is smooth for
`y > 0` and its components have expansions to every order: by uniqueness the expansions of
different orders have the same coefficients.

## Main results

* `KapustinWitten.isPolyhomogeneousOn_of_hasExpansionTo`: polyhomogeneity from expansions.
* `KapustinWitten.hasExpansionTo_of_isPolyhomogeneousOn`: expansions from polyhomogeneity.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

variable {W : Set Coord}

/-- A term is linear in its coefficient. -/
theorem complexTerm_add (γ : ℂ) (p : ℕ) (c c' : (Fin 3 → ℝ) → ℂ) (z : Coord) :
    complexTerm γ p (fun x => c x + c' x) z = complexTerm γ p c z + complexTerm γ p c' z := by
  simp only [complexTerm, mul_add]

/-- A finite sum of terms with one coefficient for each exponent. -/
theorem exists_sum_eq_of_mem {X : Set (Fin 3 → ℝ)} {T : Coord → ℂ} (hT : T ∈ termSubmodule X) :
    ∃ (s : Finset (ℂ × ℕ)) (c : ℂ × ℕ → (Fin 3 → ℝ) → ℂ), (∀ q, ContDiffOn ℝ ∞ (c q) X) ∧
      (∀ q ∉ s, c q = fun _ => 0) ∧ ∀ z, T z = ∑ q ∈ s, complexTerm q.1 q.2 (c q) z := by
  classical
  induction hT using Submodule.span_induction with
  | zero => exact ⟨∅, fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ => rfl, fun z => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, c, hc, hc0, hs⟩ := hx
    obtain ⟨s', c', hc', hc0', hs'⟩ := hy
    refine ⟨s ∪ s', fun q x => c q x + c' q x, fun q => (hc q).add (hc' q), fun q hq => ?_,
      fun z => ?_⟩
    · simp [hc0 q (fun h => hq (Finset.mem_union_left _ h)),
        hc0' q (fun h => hq (Finset.mem_union_right _ h))]
    simp only [Pi.add_apply, hs z, hs' z, complexTerm_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_subset Finset.subset_union_left fun q _ hq => by
        simp [complexTerm, hc0 q hq]
    · exact Finset.sum_subset Finset.subset_union_right fun q _ hq => by
        simp [complexTerm, hc0' q hq]
  | smul a x _ hx =>
    obtain ⟨s, c, hc, hc0, hs⟩ := hx
    refine ⟨s, fun q x => a * c q x, fun q => contDiffOn_const.mul (hc q),
      fun q hq => by simp [hc0 q hq], fun z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hs z, Finset.mul_sum, complexTerm]
    exact Finset.sum_congr rfl fun q _ => by ring
  | mem x hx =>
    obtain ⟨γ, p, c, hc, rfl⟩ := hx
    refine ⟨{(γ, p)}, fun q => if q = (γ, p) then c else fun _ => 0, fun q => ?_, fun q hq => ?_,
      fun z => by simp⟩
    · simp only []
      split_ifs
      exacts [hc, contDiffOn_const]
    · simp only []
      rw [if_neg (by simpa using hq)]

/-- **Canonical coefficients.**  A function with expansions to every order has one family of
coefficients, with finitely many exponents below each order. -/
theorem exists_coefficients (hW : IsOpen W) {f : Coord → ℂ}
    (hf : ∀ N, HasExpansionTo W N f) :
    ∃ (I : Set (ℂ × ℕ)) (c : ℂ × ℕ → (Fin 3 → ℝ) → ℂ),
      (∀ M : ℝ, {q ∈ I | q.1.re ≤ M}.Finite) ∧ (∀ q, ContDiffOn ℝ ∞ (c q) (boundaryPart W)) ∧
      (∀ q ∉ I, ∀ x ∈ boundaryPart W, c q x = 0) ∧
      ∀ (M : ℝ) (s : Finset (ℂ × ℕ)), (∀ q, q ∈ s ↔ q ∈ I ∧ q.1.re ≤ M) →
        IsConormalNear W M fun z => f z - ∑ q ∈ s, complexTerm q.1 q.2 (c q) z := by
  classical
  choose T hT hR using fun n : ℕ => hf n
  choose s d hd hd0 hds using fun n => exists_sum_eq_of_mem (hT n)
  have hcons : ∀ (n m : ℕ) (q : ℂ × ℕ), q.1.re < n → n ≤ m →
      ∀ x ∈ boundaryPart W, d n q x = d m q x := by
    intro n m q hqn hnm x hx
    obtain ⟨U, Y, hU, hY, hxU, hUW⟩ := exists_boundaryBox_subset hW hx
    by_cases hq : q ∈ s n ∪ s m
    swap
    · rw [Finset.notMem_union] at hq
      rw [hd0 n q hq.1, hd0 m q hq.2]
    set e := fun q x => d m q x - d n q x
    set t := (s n ∪ s m).filter fun q => q.1.re < (n : ℝ)
    obtain ⟨M, hMn, hM⟩ : ∃ M : ℝ, M < n ∧ ∀ q ∈ t, q.1.re < M := by
      have hne : (t.image fun q => q.1.re).Nonempty :=
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, hqn⟩)⟩
      have hlt : (t.image fun q => q.1.re).max' hne < n := by
        obtain ⟨q', hq', he⟩ := Finset.mem_image.1 (Finset.max'_mem _ hne)
        rw [← he]; exact (Finset.mem_filter.1 hq').2
      obtain ⟨M, h1, h2⟩ := exists_between hlt
      exact ⟨M, h2, fun q hq => (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq)).trans_lt h1⟩
    have hsub := subset_boundaryPart hY hUW
    have he : ∀ q, ContDiffOn ℝ ∞ (e q) U := fun q => ((hd m q).sub (hd n q)).mono hsub
    have hB := isOpen_boundaryBox hU Y
    have h1 : IsConormal M (boundaryBox U Y) fun z => T m z - T n z := by
      have h : IsConormalNear W (n : ℝ) fun z => (f z - T n z) +
          (-ContinuousLinearMap.id ℝ ℂ) (f z - T m z) :=
        (hR n).add (((hR m).mono (Nat.cast_le.2 hnm)).clm _)
      refine ((h U Y hU hY hUW).mono hMn.le).congr hB fun z _ => ?_
      simp only [neg_apply, ContinuousLinearMap.id_apply]
      ring
    have h2 : ∀ z, T m z - T n z = (∑ q ∈ t, complexTerm q.1 q.2 (e q) z) +
        ∑ q ∈ (s n ∪ s m).filter (fun q => ¬ q.1.re < (n : ℝ)),
          complexTerm q.1 q.2 (e q) z := fun z => by
      rw [Finset.sum_filter_add_sum_filter_not, hds m z, hds n z]
      have hn : ∑ q ∈ s n, complexTerm q.1 q.2 (d n q) z =
          ∑ q ∈ s n ∪ s m, complexTerm q.1 q.2 (d n q) z :=
        Finset.sum_subset Finset.subset_union_left fun q _ h => by simp [complexTerm, hd0 n q h]
      have hm : ∑ q ∈ s m, complexTerm q.1 q.2 (d m q) z =
          ∑ q ∈ s n ∪ s m, complexTerm q.1 q.2 (d m q) z :=
        Finset.sum_subset Finset.subset_union_right fun q _ h => by simp [complexTerm, hd0 m q h]
      rw [hn, hm, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by simp only [complexTerm, e]; ring
    have h3 : IsConormal M (boundaryBox U Y) fun z =>
        ∑ q ∈ t, complexTerm q.1 q.2 (e q) z := by
      refine (h1.add hB ((IsConormal.sum hB
        ((s n ∪ s m).filter fun q => ¬ q.1.re < (n : ℝ)) fun q hq =>
          isConormal_complexTerm hU q.1 q.2 (he q)
        (hMn.trans_le (not_lt.1 (Finset.mem_filter.1 hq).2))).clm hB
          (-ContinuousLinearMap.id ℝ ℂ))).congr hB fun z _ => ?_
      simp only [neg_apply, ContinuousLinearMap.id_apply, h2 z]
      ring
    have h4 := coeff_eq_zero_of_isConormal hU hY (fun q _ => he q) hM h3
      (Finset.mem_filter.2 ⟨hq, hqn⟩) hxU
    exact (sub_eq_zero.1 h4).symm
  set N : ℂ × ℕ → ℕ := fun q => ⌊q.1.re⌋₊ + 1
  have hN : ∀ q, q.1.re < N q := fun q => by
    simp only [N, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  set c : ℂ × ℕ → (Fin 3 → ℝ) → ℂ := fun q => d (N q) q
  set I : Set (ℂ × ℕ) := {q | ∃ x ∈ boundaryPart W, c q x ≠ 0}
  have hc0 : ∀ q ∉ I, ∀ x ∈ boundaryPart W, c q x = 0 := fun q hq x hx => by
    by_contra h; exact hq ⟨x, hx, h⟩
  have hcd : ∀ n : ℕ, ∀ q : ℂ × ℕ, q.1.re < n → ∀ x ∈ boundaryPart W, c q x = d n q x := by
    intro n q hq x hx
    rcases le_total (N q) n with h | h
    · exact hcons _ _ q (hN q) h x hx
    · exact (hcons _ _ q hq h x hx).symm
  have hIs : ∀ n : ℕ, ∀ q ∈ I, q.1.re < n → q ∈ s n := fun n q ⟨x, hx, hne⟩ hq => by
    by_contra h
    exact hne ((hcd n q hq x hx).trans (by rw [hd0 n q h]))
  refine ⟨I, c, fun M => ?_, fun q => hd _ q, hc0, fun M t ht => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt M
    exact (s n).finite_toSet.subset fun q hq => hIs n q hq.1 (hq.2.trans_lt hn)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hts : t ⊆ s n := fun q hq => hIs n q ((ht q).1 hq).1 (((ht q).1 hq).2.trans_lt hn)
  have hrest : IsConormalNear W M fun z =>
      ∑ q ∈ (s n).filter (fun q => ¬ q.1.re ≤ M), complexTerm q.1 q.2 (d n q) z :=
    IsConormalNear.sum _ fun q hq U Y hU hY hUW => isConormal_complexTerm hU q.1 q.2
      ((hd n q).mono (subset_boundaryPart hY hUW)) (not_le.1 (Finset.mem_filter.1 hq).2)
  refine (((hR n).mono hn.le).add hrest).congr fun z hz => ?_
  have hxz : Fin.init z ∈ boundaryPart W := hz.1.2
  have hlow : ∑ q ∈ t, complexTerm q.1 q.2 (c q) z =
      ∑ q ∈ (s n).filter (fun q => q.1.re ≤ M), complexTerm q.1 q.2 (d n q) z := by
    have h1 : ∀ q : ℂ × ℕ, q.1.re ≤ M →
        complexTerm q.1 q.2 (c q) z = complexTerm q.1 q.2 (d n q) z := fun q hq => by
      simp only [complexTerm, hcd n q (hq.trans_lt hn) _ hxz]
    rw [Finset.sum_congr rfl fun q hq => h1 q ((ht q).1 hq).2]
    refine Finset.sum_subset (fun q hq => Finset.mem_filter.2 ⟨hts hq, ((ht q).1 hq).2⟩)
      fun q hq hqt => ?_
    obtain ⟨-, hqM⟩ := Finset.mem_filter.1 hq
    rw [← h1 q hqM]
    simp [complexTerm, hc0 q (fun h => hqt ((ht q).2 ⟨h, hqM⟩)) _ hxz]
  simp only [hlow, hds n z]
  rw [← Finset.sum_filter_add_sum_filter_not (s n) (fun q : ℂ × ℕ => q.1.re ≤ M)]
  ring

/-- The real part of a term. -/
theorem re_complexTerm (q : ℂ × ℕ) (c : (Fin 3 → ℝ) → ℂ) {z : Coord} (hz : 0 < z 3) :
    (complexTerm q.1 q.2 c z).re =
      (z 3 ^ q.1.re * Real.log (z 3) ^ q.2) *
        (Real.cos (q.1.im * Real.log (z 3)) * (c (Fin.init z)).re -
          Real.sin (q.1.im * Real.log (z 3)) * (c (Fin.init z)).im) := by
  simp [complexTerm, Complex.exp_re, Complex.exp_im, Real.rpow_def_of_pos hz,
    ← Complex.ofReal_pow, mul_comm (Real.log (z 3)) q.1.re]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The boundary part of the half of an open set. -/
theorem boundaryPart_eq (W : Set Coord) :
    {x : Fin 3 → ℝ | (Fin.snoc x 0 : Coord) ∈ W ∩ closedUpperPart} = boundaryPart W := by
  ext x
  simp [boundaryPart, closedUpperPart, snoc_height]

/-- **Polyhomogeneity from expansions.** -/
theorem isPolyhomogeneousOn_of_hasExpansionTo (hW : IsOpen W) {f : Coord → E}
    (hfs : ContDiffOn ℝ ∞ f (W ∩ upperPart))
    (hf : ∀ (L : E →L[ℝ] ℝ) (N : ℝ), HasExpansionTo W N fun z => (L (f z) : ℂ)) :
    IsPolyhomogeneousOn (W ∩ closedUpperPart) f := by
  classical
  set b := Module.finBasis ℝ E
  set L : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  choose I c hfin hc hc0 hrem using fun i => exists_coefficients hW (hf (L i))
  set e : ℂ × ℕ → (Fin 3 → ℝ) → E × E := fun q x =>
    (∑ i, (c i q x).re • b i, ∑ i, (c i q x).im • b i)
  have hfinU : ∀ M : ℝ, {q ∈ ⋃ i, I i | q.1.re ≤ M}.Finite := fun M =>
    (finite_iUnion fun i => hfin i M).subset fun q hq => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq.1
      exact mem_iUnion.2 ⟨i, hi, hq.2⟩
  refine ⟨⟨W, hW, rfl⟩, hfs.mono fun z hz => ⟨hz.1.1, hz.2⟩, ⋃ i, I i, e, hfinU, fun q _ => ?_,
    fun M l z₀ hz₀ h0 => ?_⟩
  · rw [boundaryPart_eq]
    exact (ContDiffOn.sum fun i _ =>
      (Complex.reCLM.contDiff.comp_contDiffOn (hc i q)).smul contDiffOn_const).prodMk
      (ContDiffOn.sum fun i _ =>
        (Complex.imCLM.contDiff.comp_contDiffOn (hc i q)).smul contDiffOn_const)
  have hx₀ : Fin.init z₀ ∈ boundaryPart W := by
    show (Fin.snoc (Fin.init z₀) 0 : Coord) ∈ W
    rw [← h0, show (Fin.snoc (Fin.init z₀) (z₀ 3) : Coord) = z₀ from Fin.snoc_init_self z₀]
    exact hz₀.1
  obtain ⟨U, Y, hU, hY, hxU, hUW⟩ := exists_boundaryBox_subset hW hx₀
  have hB := isOpen_boundaryBox hU Y
  have hz₀B : z₀ ∈ boundaryBox U Y := ⟨hxU, by rwa [h0, abs_zero]⟩
  obtain ⟨K, hK, hK₀, hKB⟩ := exists_compact_between isCompact_singleton hB
    (singleton_subset_iff.2 hz₀B)
  set S := (hfinU M).toFinset
  set Si := fun i => (hfin i M).toFinset
  have hcon : IsConormal M (boundaryBox U Y) fun z => ∑ i,
      ((Complex.reCLM.smulRight (b i)) (((L i (f z) : ℝ) : ℂ) -
        ∑ q ∈ Si i, complexTerm q.1 q.2 (c i q) z)) :=
    IsConormal.sum hB _ fun i _ =>
      ((hrem i M (Si i) fun q => (hfin i M).mem_toFinset) U Y hU hY hUW).clm hB _
  have heq : EqOn (fun z => ∑ i, ((Complex.reCLM.smulRight (b i)) (((L i (f z) : ℝ) : ℂ) -
      ∑ q ∈ Si i, complexTerm q.1 q.2 (c i q) z)))
      (fun z => f z - ∑ᶠ q ∈ {q ∈ ⋃ i, I i | q.1.re ≤ M}, expansionTerm q (e q) z)
      (boundaryBox U Y ∩ upperPart) := fun z hz => by
    have hxz := subset_boundaryPart hY hUW hz.1.1
    simp only [finsum_mem_eq_finite_toFinset_sum _ (hfinU M)]
    have hterm : ∀ q, expansionTerm q (e q) z =
        ∑ i, (complexTerm q.1 q.2 (c i q) z).re • b i := fun q => by
      simp only [expansionTerm, e, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul,
        re_complexTerm q _ hz.2]
    rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_comm]
    conv_rhs => rw [← b.sum_repr (f z)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.sub_re,
      Complex.ofReal_re, sub_smul, ← Finset.sum_smul]
    congr 2
    rw [Complex.re_sum]
    refine Finset.sum_subset (fun q hq => ?_) fun q hq hqi => ?_
    · rw [(hfin i M).mem_toFinset] at hq
      exact (hfinU M).mem_toFinset.2 ⟨mem_iUnion.2 ⟨i, hq.1⟩, hq.2⟩
    · rw [(hfinU M).mem_toFinset] at hq
      simp [complexTerm, hc0 i q (fun h => hqi ((hfin i M).mem_toFinset.2 ⟨h, hq.2⟩)) _ hxz]
  obtain ⟨C, hC⟩ := ((hcon l.length).congr hB heq).2 l le_rfl K hK hKB
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hK₀ rfl))] with z hz hzK
  exact hC z ⟨hzK, hz.2⟩

omit [FiniteDimensional ℝ E] in
/-- **Expansions from polyhomogeneity.** -/
theorem hasExpansionTo_of_isPolyhomogeneousOn (hW : IsOpen W) {f : Coord → E}
    (hf : IsPolyhomogeneousOn (W ∩ closedUpperPart) f) (L : E →L[ℝ] ℝ) (N : ℝ) :
    HasExpansionTo W N fun z => (L (f z) : ℂ) := by
  obtain ⟨-, hfs, I, c, hfin, hc, hrem⟩ := hf
  rw [boundaryPart_eq] at hc
  set s := (hfin N).toFinset
  have hsI : ∀ q ∈ s, q ∈ I := fun q hq => ((hfin N).mem_toFinset.1 hq).1
  set T : Coord → ℂ := ∑ q ∈ s,
    ((1 / 2 : ℂ) • complexTerm q.1 q.2 (fun x => ((L (c q x).1 : ℝ) : ℂ) +
        ((L (c q x).2 : ℝ) : ℂ) * Complex.I) +
      (1 / 2 : ℂ) • complexTerm (starRingEnd ℂ q.1) q.2 (fun x => ((L (c q x).1 : ℝ) : ℂ) -
        ((L (c q x).2 : ℝ) : ℂ) * Complex.I))
  have hcs : ∀ q ∈ s, ContDiffOn ℝ ∞ (fun x => ((L (c q x).1 : ℝ) : ℂ)) (boundaryPart W) ∧
      ContDiffOn ℝ ∞ (fun x => ((L (c q x).2 : ℝ) : ℂ)) (boundaryPart W) := fun q hq =>
    ⟨(Complex.ofRealCLM.contDiff.comp L.contDiff).comp_contDiffOn (hc q (hsI q hq)).fst,
      (Complex.ofRealCLM.contDiff.comp L.contDiff).comp_contDiffOn (hc q (hsI q hq)).snd⟩
  have hT : T ∈ termSubmodule (boundaryPart W) := sum_mem fun q hq => add_mem
    (Submodule.smul_mem _ _ (complexTerm_mem _ _
      ((hcs q hq).1.add ((hcs q hq).2.mul contDiffOn_const))))
    (Submodule.smul_mem _ _ (complexTerm_mem _ _
      ((hcs q hq).1.sub ((hcs q hq).2.mul contDiffOn_const))))
  refine ⟨T, hT, fun U Y hU hY hUW n => ?_⟩
  have hB := isOpen_boundaryBox hU Y
  set g : Coord → E := fun w => f w - ∑ᶠ q ∈ {q ∈ I | q.1.re ≤ N}, expansionTerm q (c q) w
  have hgs : ∀ z ∈ boundaryBox U Y ∩ upperPart, ContDiffAt ℝ ∞ g z := fun z hz => by
    have hev : g =ᶠ[𝓝 z] fun w => f w - ∑ q ∈ s, expansionTerm q (c q) w :=
      Eventually.of_forall fun w => by
        simp only [g, finsum_mem_eq_finite_toFinset_sum _ (hfin N), s]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hzW : z ∈ W ∩ closedUpperPart ∩ {w : Coord | 0 < w 3} :=
      ⟨⟨hUW hz.1, upperPart_subset hz.2⟩, hz.2⟩
    refine (hfs.contDiffAt (mem_of_superset ((hB.inter isOpen_upperPart).mem_nhds hz)
      fun w hw => ⟨⟨hUW hw.1, upperPart_subset hw.2⟩, hw.2⟩)).sub
      (ContDiffAt.sum fun q hq => ?_)
    have hcq : ContDiffAt ℝ ∞ (fun w : Coord => c q (Fin.init w)) z :=
      (((hc q (hsI q hq)).contDiffAt ((isOpen_boundaryPart hW).mem_nhds
        (subset_boundaryPart hY hUW hz.1.1)))).comp z tangentialProj.contDiff.contDiffAt
    have hy : ContDiffAt ℝ ∞ (fun w : Coord => w 3) z :=
      (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt
    have hlog := hy.log (show z 3 ≠ 0 from hz.2.ne')
    exact (((Real.contDiffAt_rpow_const_of_ne (show z 3 ≠ 0 from hz.2.ne')).comp z hy).mul
      (hlog.pow q.2)).smul (((contDiffAt_const.mul hlog).cos.smul hcq.fst).sub
        ((contDiffAt_const.mul hlog).sin.smul hcq.snd))
  have hgcon : IsConormalUpTo n N (boundaryBox U Y) g := by
    refine ⟨hgs, fun l _ K hK hKB => ?_⟩
    refine hK.induction_on (p := fun A => ∃ C, ∀ z ∈ A ∩ upperPart,
        ‖conormalDeriv l g z‖ ≤ C * z 3 ^ N) ⟨0, by simp⟩
      (fun A B hAB ⟨C, hC⟩ => ⟨C, fun z hz => hC z ⟨hAB hz.1, hz.2⟩⟩)
      (fun A B ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun z hz => hz.1.elim
        (fun h => (hC z ⟨h, hz.2⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz.2.le _)))
        fun h => (hC' z ⟨h, hz.2⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz.2.le _))⟩)
      fun z hz => ?_
    rcases lt_trichotomy (z 3) 0 with hneg | hzero | hpos
    · refine ⟨{w | w 3 < 0}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_apply 3) continuous_const).mem_nhds hneg), 0, fun w hw => ?_⟩
      exact absurd (show (0 : ℝ) < w 3 from hw.2) (not_lt.2 (le_of_lt hw.1))
    · obtain ⟨C, hC⟩ := hrem N l z ⟨hUW (hKB hz), by simp [closedUpperPart, hzero]⟩ hzero
      obtain ⟨O, hO, hzO, hOsub⟩ := mem_nhdsWithin.1 hC
      refine ⟨O ∩ boundaryBox U Y, mem_nhdsWithin_of_mem_nhds
        ((hO.inter hB).mem_nhds ⟨hzO, hKB hz⟩), C, fun w hw => ?_⟩
      exact hOsub ⟨hw.1.1, ⟨⟨hUW hw.1.2, upperPart_subset hw.2⟩, hw.2⟩⟩
    · have hzO : z ∈ boundaryBox U Y ∩ upperPart := ⟨hKB hz, hpos⟩
      obtain ⟨A, hA, hzA, hAO⟩ := exists_compact_between isCompact_singleton
        (hB.inter isOpen_upperPart) (singleton_subset_iff.2 hzO)
      have hc2 : ContinuousOn (fun w => ‖conormalDeriv l g w‖ * w 3 ^ (-N)) A :=
        continuousOn_of_forall_continuousAt fun w hw =>
          (contDiffAt_conormalDeriv (hgs w (hAO hw)) l).continuousAt.norm.mul
            ((continuous_apply 3).continuousAt.rpow_const
              (Or.inl (show w 3 ≠ 0 from (hAO hw).2.ne')))
      obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn hc2
      refine ⟨A, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hzA rfl)), C,
        fun w hw => ?_⟩
      have h' := (le_abs_self _).trans (hC w hw.1)
      rwa [Real.rpow_neg hw.2.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hw.2 _)]
        at h'
  refine (hgcon.clm hB (Complex.ofRealCLM.comp L)).congr hB fun z hz => ?_
  simp only [g, finsum_mem_eq_finite_toFinset_sum _ (hfin N), map_sub, map_sum, T, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  set w := complexTerm q.1 q.2 (fun x => ((L (c q x).1 : ℝ) : ℂ) +
        ((L (c q x).2 : ℝ) : ℂ) * Complex.I) z with hw
  have hconj : complexTerm (starRingEnd ℂ q.1) q.2 (fun x => ((L (c q x).1 : ℝ) : ℂ) -
        ((L (c q x).2 : ℝ) : ℂ) * Complex.I) z = starRingEnd ℂ w := by
    simp [hw, complexTerm, ← Complex.exp_conj, sub_eq_add_neg]
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hconj, smul_eq_mul, smul_eq_mul, ← mul_add,
    Complex.add_conj, re_complexTerm q _ hz.2]
  simp [expansionTerm, map_smul]

end KapustinWitten
