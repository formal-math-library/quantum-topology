import Canon.Jacobi.LoopPart
import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Data.Nat.Choose.Sum
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral

/-!
# The Euler degree and alternating sums

A diagram on the circle with `a` trivalent vertices and `b` legs has Euler degree `a - b`.  The
span of the diagrams of Euler degree at least `p` is multiplicative, the inverse of the
symmetrization keeps it, and a connected open diagram of Euler degree `p` has `p / 2 + 1` loops.
So if the alternating sums of a family of series over the subsets of every set `U` have Euler
degree at least `#U`, the loop parts of degree `n + 1` of their logarithms have alternating sum
zero over a set of `2 n + 1` elements.

## Main results

* `SkeinStructure.LoopExpansion.eulerFiltration`: the span of the diagrams of Euler degree at
  least `p`.
* `SkeinStructure.LoopExpansion.sum_symmetrizationInverse_log_mem_eulerFiltration`: the Euler
  degree of the alternating sum of the logarithms.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Finset

/-- The span of the classes of the diagrams with at least `p` more trivalent vertices than
legs; at `p = 0` on open diagrams this is `Jacobi.legBounded`. -/
def eulerFiltration (k : Type*) [CommRing k] (κ : Unit → SiteKind) (p : ℕ) :
    Submodule k (TangleSpace k κ) :=
  Submodule.span k
    {x | ∃ D : TangleDiagram Unit, Fintype.card D.L + p ≤ Fintype.card D.V ∧ x = of k κ D}

variable {k : Type*} [CommRing k]

/-- A diagram with enough vertices lies in the filtration. -/
theorem of_mem_eulerFiltration {κ : Unit → SiteKind} {D : TangleDiagram Unit} {p : ℕ}
    (h : Fintype.card D.L + p ≤ Fintype.card D.V) : of k κ D ∈ eulerFiltration k κ p :=
  Submodule.subset_span ⟨D, h, rfl⟩

/-- The filtration decreases. -/
theorem eulerFiltration_anti {κ : Unit → SiteKind} {p q : ℕ} (h : p ≤ q) :
    eulerFiltration k κ q ≤ eulerFiltration k κ p :=
  Submodule.span_le.mpr fun _ ⟨_, hD, e⟩ =>
    e ▸ of_mem_eulerFiltration ((Nat.add_le_add_left h _).trans hD)

/-- The unit has Euler degree zero. -/
theorem one_mem_eulerFiltration [Invertible (2 : k)] :
    (1 : ClosedSpace k) ∈ eulerFiltration k (fun _ : Unit => SiteKind.circle) 0 :=
  Submodule.subset_span ⟨TangleDiagram.empty Unit, le_of_eq (by rfl), ClosedSpace.one_def k⟩

/-- The Euler degree is additive for the connected sum. -/
theorem mul_mem_eulerFiltration [Invertible (2 : k)] {p q : ℕ} {x y : ClosedSpace k}
    (hx : x ∈ eulerFiltration k (fun _ : Unit => SiteKind.circle) p)
    (hy : y ∈ eulerFiltration k (fun _ : Unit => SiteKind.circle) q) :
    x * y ∈ eulerFiltration k (fun _ : Unit => SiteKind.circle) (p + q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, rfl⟩ := hy
      rw [ClosedSpace.of_mul_of]
      refine of_mem_eulerFiltration ?_
      change Fintype.card (D.L ⊕ E.L) + (p + q) ≤ Fintype.card (D.V ⊕ E.V)
      simp only [Fintype.card_sum]
      omega
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- The loop component of degree `n + 1` kills open diagrams of Euler degree above `2 n`. -/
theorem loopComponent_eq_zero_of_mem {n p : ℕ} (hp : 2 * n < p) {x : OpenSpace k}
    (hx : x ∈ eulerFiltration k (fun _ : Unit => SiteKind.asterisk) p) :
    loopComponent k (n + 1) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [loopComponent_of, if_neg]
    rintro ⟨-, h⟩
    omega
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- The symmetrization map onto the circle. -/
private abbrev chi (K : Type*) [Field K] [CharZero K] :=
  symmetrizationAt K () (fun _ : Unit => SiteKind.asterisk) (fun _ : Unit => SiteKind.circle)
    (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)

variable {K : Type*} [Field K] [CharZero K]

/-- Every diagram on the circle is the symmetrization of open diagrams of at least its Euler
degree. -/
theorem mem_map_symmetrizationAt_eulerFiltration {p : ℕ} {y : ClosedSpace K}
    (hy : y ∈ eulerFiltration K (fun _ : Unit => SiteKind.circle) p) :
    ∃ x ∈ eulerFiltration K (fun _ : Unit => SiteKind.asterisk) p, chi K x = y := by
  suffices h : ∀ (m : ℕ) (D : TangleDiagram Unit), Fintype.card D.L = m →
      Fintype.card D.L + p ≤ Fintype.card D.V →
      of K (fun _ : Unit => SiteKind.circle) D ∈
        (eulerFiltration K (fun _ : Unit => SiteKind.asterisk) p).map (chi K) from
    Submodule.mem_map.mp ((Submodule.span_le.mpr fun _ ⟨D, hD, e⟩ => e ▸ h _ D rfl hD :
      eulerFiltration K (fun _ : Unit => SiteKind.circle) p ≤ _) hy)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hm hD
    have h1 := orderingSum_sub_of_mem (k := K) (κ' := fun _ : Unit => SiteKind.circle) (s := ())
      (fun n => ((n.factorial : K))⁻¹) (Or.inr rfl) D
      (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have hof : chi K (of K _ D) =
        orderingSum (fun _ : Unit => SiteKind.circle) () (fun n => ((n.factorial : K))⁻¹) D :=
      lift_of _ _ _ _ _ _ D
    rw [← hof] at h1
    have hproj := Submodule.mem_map_of_mem (f := degreeComponent K _ D.degree) h1
    rw [degreeComponent_of_mem K _ (Submodule.sub_mem _
      (symmetrizationAt_mem_degreePart_of_mem _ _ _ _ (of_mem_degreePart K _ D))
      (of_mem_degreePart K _ D)), Submodule.map_span] at hproj
    have hle : Submodule.span K (degreeComponent K (fun _ : Unit => SiteKind.circle) D.degree ''
          {x | ∃ E : TangleDiagram Unit, E.numLegs () < D.numLegs () ∧ x = of K _ E}) ≤
        (eulerFiltration K (fun _ : Unit => SiteKind.asterisk) p).map (chi K) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨E, hE, rfl⟩, rfl⟩
      rw [degreeComponent_of]
      split_ifs with hd
      · rw [TangleDiagram.numLegs_unit, TangleDiagram.numLegs_unit] at hE
        obtain ⟨r, hr⟩ := D.even_card_halfEdge
        obtain ⟨s, hs⟩ := E.even_card_halfEdge
        simp only [TangleDiagram.degree] at hd
        exact ih _ (hm ▸ hE) E rfl (by omega)
      · exact Submodule.zero_mem _
    have h3 := Submodule.sub_mem _ (Submodule.mem_map_of_mem (f := chi K)
      (of_mem_eulerFiltration (κ := fun _ : Unit => SiteKind.asterisk) hD)) (hle hproj)
    rwa [sub_sub_cancel] at h3

variable {ι : Type*} [DecidableEq ι]

/-- The functions of the subsets of `ι` with a Newton series whose term at `U` has Euler degree at
least `#U`. -/
def HasEulerDifferences [Invertible (2 : k)] (f : Finset ι → ClosedSpace k) : Prop :=
  ∃ c : Finset ι → ClosedSpace k,
    (∀ U, c U ∈ eulerFiltration k (fun _ : Unit => SiteKind.circle) U.card) ∧
      ∀ T, f T = ∑ U ∈ T.powerset, c U

/-- The alternating sum over the sets between two sets vanishes unless they are equal. -/
theorem sum_Icc_neg_one_pow_card {U T : Finset ι} (h : U ⊆ T) :
    ∑ J ∈ T.powerset with U ⊆ J, (-1 : ℤ) ^ J.card = if U = T then (-1) ^ U.card else 0 := by
  rw [show (T.powerset.filter (U ⊆ ·)) = (T \ U).powerset.image (U ∪ ·) from ?_,
    sum_image fun A hA B hB e => ?_]
  · calc ∑ A ∈ (T \ U).powerset, (-1 : ℤ) ^ (U ∪ A).card
        = (-1) ^ U.card * ∑ A ∈ (T \ U).powerset, (-1 : ℤ) ^ A.card := by
          rw [mul_sum]
          refine sum_congr rfl fun A hA => ?_
          rw [card_union_of_disjoint (disjoint_sdiff.mono_right (mem_powerset.mp hA)), pow_add]
      _ = _ := by
          rw [sum_powerset_neg_one_pow_card]
          by_cases e : U = T
          · simp [e]
          · rw [if_neg fun he => e (subset_antisymm h (sdiff_eq_empty_iff_subset.mp he)),
              if_neg e, mul_zero]
  · have hA' := mem_powerset.mp (mem_coe.mp hA)
    have hB' := mem_powerset.mp (mem_coe.mp hB)
    rw [← union_sdiff_cancel_left (disjoint_sdiff.mono_right hA'),
      ← union_sdiff_cancel_left (disjoint_sdiff.mono_right hB')]
    exact congrArg (· \ U) e
  · ext J
    simp only [mem_filter, mem_powerset, mem_image]
    exact ⟨fun hJ => ⟨J \ U, sdiff_subset_sdiff hJ.1 le_rfl, union_sdiff_of_subset hJ.2⟩,
      fun ⟨A, hA, e⟩ => e ▸ ⟨union_subset h (hA.trans sdiff_subset), subset_union_left⟩⟩

/-- Exchanging an alternating sum with a sum over subsets. -/
theorem sum_neg_one_pow_zsmul_sum_powerset {A : Type*} [AddCommGroup A] (T : Finset ι)
    (c : Finset ι → A) :
    ∑ J ∈ T.powerset, (-1 : ℤ) ^ J.card • ∑ U ∈ J.powerset, c U = (-1 : ℤ) ^ T.card • c T := by
  simp only [smul_sum]
  rw [sum_comm' (t' := T.powerset) (s' := fun U => T.powerset.filter (U ⊆ ·)) fun J U => by
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩]
  rw [sum_congr rfl fun U hU => by
    rw [← sum_smul, sum_Icc_neg_one_pow_card (mem_powerset.mp hU)]]
  simp

variable [Invertible (2 : k)] {f g : Finset ι → ClosedSpace k}

/-- A function all of whose alternating sums over subsets are deep enough has a Newton series. -/
theorem hasEulerDifferences_of_sum_mem
    (h : ∀ U : Finset ι, ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card • f J ∈
      eulerFiltration k (fun _ : Unit => SiteKind.circle) U.card) :
    HasEulerDifferences f := by
  refine ⟨fun U => (-1 : ℤ) ^ U.card • ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card • f J,
    fun U => zsmul_mem (h U) _, fun T => ?_⟩
  have := sum_neg_one_pow_zsmul_sum_powerset T fun J => (-1 : ℤ) ^ J.card • f J
  rw [this, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The constant function at an element of Euler degree zero. -/
theorem hasEulerDifferences_const {a : ClosedSpace k}
    (ha : a ∈ eulerFiltration k (fun _ : Unit => SiteKind.circle) 0) :
    HasEulerDifferences fun _ : Finset ι => a :=
  ⟨fun U => if U = ∅ then a else 0, fun U => by
    beta_reduce
    split_ifs with h
    · subst h; simpa using ha
    · exact Submodule.zero_mem _,
  fun T => by simp⟩

omit [DecidableEq ι] in
/-- Sums have Newton series. -/
theorem HasEulerDifferences.add (hf : HasEulerDifferences f) (hg : HasEulerDifferences g) :
    HasEulerDifferences (f + g) :=
  let ⟨c, hc, hf⟩ := hf
  let ⟨e, he, hg⟩ := hg
  ⟨c + e, fun U => add_mem (hc U) (he U), fun T => by
    simp only [Pi.add_apply, hf, hg, sum_add_distrib]⟩

omit [DecidableEq ι] in
/-- Multiples have Newton series. -/
theorem HasEulerDifferences.smul (hf : HasEulerDifferences f) (r : k) :
    HasEulerDifferences (r • f) :=
  let ⟨c, hc, hf⟩ := hf
  ⟨r • c, fun U => Submodule.smul_mem _ r (hc U), fun T => by
    simp only [Pi.smul_apply, hf, smul_sum]⟩

/-- Finite sums have Newton series. -/
theorem HasEulerDifferences.sum {α : Type*} (s : Finset α) {F : α → Finset ι → ClosedSpace k}
    (h : ∀ a ∈ s, HasEulerDifferences (F a)) :
    HasEulerDifferences fun T => ∑ a ∈ s, F a T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasEulerDifferences_const (ι := ι) (Submodule.zero_mem _)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Products have Newton series: the Euler degree is additive and `#(U ∪ V) ≤ #U + #V`. -/
theorem HasEulerDifferences.mul (hf : HasEulerDifferences f) (hg : HasEulerDifferences g) :
    HasEulerDifferences (f * g) := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨e, he, hg⟩ := hg
  refine ⟨fun W => ∑ x ∈ (W.powerset ×ˢ W.powerset) with x.1 ∪ x.2 = W, c x.1 * e x.2,
    fun W => Submodule.sum_mem _ fun x hx => ?_, fun T => ?_⟩
  · have h : x.1 ∪ x.2 = W := (mem_filter.mp hx).2
    exact eulerFiltration_anti (h ▸ card_union_le x.1 x.2)
      (mul_mem_eulerFiltration (hc x.1) (he x.2))
  · rw [Pi.mul_apply, hf, hg, sum_mul_sum, ← sum_product',
      ← sum_fiberwise_of_maps_to (g := fun x : Finset ι × Finset ι => x.1 ∪ x.2) (t := T.powerset)
        fun x hx => by
          simp only [mem_product, mem_powerset] at hx ⊢
          exact union_subset hx.1 hx.2]
    refine sum_congr rfl fun W hW => sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter, mem_product, mem_powerset]
    exact ⟨fun h => ⟨⟨h.2 ▸ subset_union_left, h.2 ▸ subset_union_right⟩, h.2⟩, fun h =>
      ⟨⟨h.1.1.trans (mem_powerset.mp hW), h.1.2.trans (mem_powerset.mp hW)⟩, h.2⟩⟩

/-- Series all of whose terms have a Newton series have such powers. -/
theorem hasEulerDifferences_component_pow
    {Y : Finset ι → GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hY : ∀ d, HasEulerDifferences fun T => GradedCompletion.component _ d (Y T)) (j d : ℕ) :
    HasEulerDifferences fun T => GradedCompletion.component _ d (Y T ^ j) := by
  induction j generalizing d with
  | zero =>
    simp only [pow_zero, GradedCompletion.component_one]
    split_ifs
    exacts [hasEulerDifferences_const one_mem_eulerFiltration,
      hasEulerDifferences_const (Submodule.zero_mem _)]
  | succ j ih =>
    simp only [pow_succ, GradedCompletion.component_mul]
    exact HasEulerDifferences.sum _ fun x _ => (ih x.1).mul (hY x.2)

/-- The terms of the logarithms have Newton series. -/
theorem hasEulerDifferences_component_log
    {Z : Finset ι → GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle))}
    (hZ : ∀ d, HasEulerDifferences fun T => GradedCompletion.component _ d (Z T)) (d : ℕ) :
    HasEulerDifferences fun T => GradedCompletion.component _ d (GradedCompletion.log (Z T)) := by
  have hY : ∀ e, HasEulerDifferences fun T =>
      GradedCompletion.component _ e (Z T - 1) := fun e => by
    have h1 : HasEulerDifferences fun _ : Finset ι =>
        GradedCompletion.component (degreePart ℂ (fun _ : Unit => SiteKind.circle)) e 1 := by
      refine hasEulerDifferences_const ?_
      rw [GradedCompletion.component_one]
      split_ifs
      exacts [one_mem_eulerFiltration, Submodule.zero_mem _]
    convert (hZ e).add (h1.smul (-1 : ℂ)) using 1
    funext T
    simp [sub_eq_add_neg]
  simp only [GradedCompletion.component_log]
  exact HasEulerDifferences.sum _ fun j _ =>
    (hasEulerDifferences_component_pow hY (j + 1) d).smul _

/-- **Alternating sums of logarithms.**  If, in each degree, the alternating sums of a family of
series of diagrams on the circle over the subsets of each `U` have Euler degree at least `#U`,
then the alternating sum of their logarithms among open diagrams has Euler degree at least the
number of elements. -/
theorem sum_symmetrizationInverse_log_mem_eulerFiltration [Fintype ι]
    (Z : Finset ι → GradedCompletion (degreePart ℂ (fun _ : Unit => SiteKind.circle)))
    (hZ : ∀ (U : Finset ι) (d : ℕ),
      ∑ J ∈ U.powerset, (-1 : ℤ) ^ J.card • GradedCompletion.component _ d (Z J) ∈
        eulerFiltration ℂ (fun _ : Unit => SiteKind.circle) U.card) (d : ℕ) :
    ∑ I : Finset ι, (-1 : ℤ) ^ I.card • GradedCompletion.component _ d
        (Kontsevich.symmetrizationInverse (GradedCompletion.log (Z I))) ∈
      eulerFiltration ℂ (fun _ : Unit => SiteKind.asterisk) (Fintype.card ι) := by
  obtain ⟨c, hc, hsum⟩ := hasEulerDifferences_component_log
    (fun e => hasEulerDifferences_of_sum_mem fun U => hZ U e) d
  set a : Finset ι → OpenSpace ℂ := fun I => GradedCompletion.component _ d
    (Kontsevich.symmetrizationInverse (GradedCompletion.log (Z I))) with ha
  set E : OpenSpace ℂ := ∑ I : Finset ι, (-1 : ℤ) ^ I.card • a I with hE
  have hχ : chi ℂ E = (-1 : ℤ) ^ (univ : Finset ι).card • c univ := by
    rw [← sum_neg_one_pow_zsmul_sum_powerset, powerset_univ, hE, map_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [map_zsmul, ← hsum I, ha]
    congr 1
    have h : completedSymmetrization ℂ (Kontsevich.symmetrizationInverse
        (GradedCompletion.log (Z I))) = GradedCompletion.log (Z I) :=
      completedSymmetrization_symmetrizationInverse _
    have h1 := congrArg (GradedCompletion.component _ d) h
    rw [completedSymmetrization, GradedCompletion.component_mapL] at h1
    exact h1
  obtain ⟨x, hx, hxE⟩ := mem_map_symmetrizationAt_eulerFiltration (zsmul_mem (hc univ) _)
  have : x = E := (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
    (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
    ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 (hxE.trans hχ.symm)
  rw [← card_univ]
  exact this ▸ hx

end SkeinStructure.LoopExpansion

end
