/-
The increments round rectangles of glued resultants of two edges on tori, and round the circle.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.PairIncrement
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SmallPush
import Canon.Lemmas.FloerAnalysis.CLS.Basic

/-!
# Edge boxes

Two edges of a map of the disc lie on tori of families of curves, and the function glued from the
resultants of the points on the one with pushed points on the other is on the rectangle of the two
edges, up to a factor without zeros, the product of the glued differences of the pairs of curves.
So its increment round the rectangle is a sum of pair increments of closed curves between the
angles at the ends of the edges.

## Main definitions

* `FloerAnalysis.IND.pushBox`: the sum of the pair increments.

## Main results

* `FloerAnalysis.IND.rectIncrement_eq_pushBox`: the increment of the glued resultant.
* `FloerAnalysis.IND.increment_circle`: a winding as an increment.
* `FloerAnalysis.IND.increment_diagonal_three`: the diagonal of three squares.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace Increment TransverseField
open scoped Manifold ContDiff Topology Real

/-- A winding is the increment over one turn, from `-π/2`. -/
theorem increment_circle {g : ℂ → ℂ} {n : ℤ} (hg : HasWinding g n)
    (hgc : ContinuousOn g (sphere 0 1)) :
    increment (fun t => g (Complex.exp (t * Complex.I))) (-(π / 2)) (3 * π / 2) =
      n * (2 * π * Complex.I) := by
  have hmem : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hc : Continuous fun t : ℝ => g (Complex.exp (t * Complex.I)) :=
    hgc.comp_continuous (by fun_prop) hmem
  have h0 : ∀ t : ℝ, g (Complex.exp (t * Complex.I)) ≠ 0 := fun t =>
    hg.ne_zero (Complex.norm_exp_ofReal_mul_I t)
  obtain ⟨θ₁, θ₂, c₁, c₂, h₁, h₂, e⟩ := hg
  set r : ℝ → ℝ := fun t => Real.log ‖g (Complex.exp (t * Complex.I))‖ with hr
  have hrc : Continuous r := hc.norm.log fun t => norm_ne_zero_iff.2 (h0 t)
  have piece : ∀ {θ : ℝ → ℝ} {p q : ℝ}, p ≤ q → ContinuousOn θ (Icc p q) →
      (∀ t ∈ Icc p q, Complex.exp (θ t * Complex.I) =
        g (Complex.exp (t * Complex.I)) / ‖g (Complex.exp (t * Complex.I))‖) →
      increment (fun t => g (Complex.exp (t * Complex.I))) p q =
        ((r q - r p : ℝ) : ℂ) + ((θ q - θ p : ℝ) : ℂ) * Complex.I := by
    intro θ p q hpq hθ hθe
    rw [increment_eq (L := fun t => (r t : ℂ) + (θ t : ℂ) * Complex.I)]
    · push_cast
      ring
    · rw [uIcc_of_le hpq]
      exact (Complex.continuous_ofReal.comp hrc).continuousOn.add
        ((Complex.continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const)
    · intro t ht
      rw [uIcc_of_le hpq] at ht
      rw [Complex.exp_add, hθe t ht, ← Complex.ofReal_exp, hr,
        Real.exp_log (norm_pos_iff.2 (h0 t)), mul_div_cancel₀]
      exact_mod_cast norm_ne_zero_iff.2 (h0 t)
  rw [← increment_add (p := -(π / 2)) (q := 3 * π / 2) (b := π / 2) hc.continuousOn
    (fun t _ => h0 t) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩,
    piece neg_pi_div_two_le_pi_div_two c₁ h₁, piece pi_div_two_le_three_pi_div_two c₂ h₂]
  have hper : r (3 * π / 2) = r (-(π / 2)) := by
    simp only [hr, ModelDisk.exp_three_pi_div_two_mul_I, ModelDisk.exp_neg_pi_div_two_mul_I]
  have e' := congrArg (Complex.ofReal) e
  push_cast at e' ⊢
  rw [hper]
  linear_combination Complex.I * e'

/-- **Along the diagonal of three squares** the increment is that along the outer two sides, less
those round the three rectangles between. -/
theorem increment_diagonal_three {T : ℝ × ℝ → ℂ} {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ ≤ t₃) (hT : ContinuousOn T (Icc t₀ t₃ ×ˢ Icc t₀ t₃))
    (hA : ∀ p ∈ Icc t₀ t₁ ×ˢ Icc t₀ t₁, T p ≠ 0) (hC : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc t₁ t₂, T p ≠ 0)
    (hB : ∀ p ∈ Icc t₂ t₃ ×ˢ Icc t₂ t₃, T p ≠ 0) (hlow : ∀ x ∈ Icc t₀ t₃, T (x, t₀) ≠ 0)
    (hhigh : ∀ t ∈ Icc t₀ t₃, T (t₃, t) ≠ 0) (hdiag : ∀ x ∈ Icc t₀ t₃, T (x, x) ≠ 0) :
    increment (fun x => T (x, x)) t₀ t₃ =
      increment (fun x => T (x, t₀)) t₀ t₃ + increment (fun t => T (t₃, t)) t₀ t₃ -
        (rectIncrement T t₁ t₂ t₀ t₁ + rectIncrement T t₂ t₃ t₀ t₁ +
          rectIncrement T t₂ t₃ t₁ t₂) := by
  have m₀ : t₀ ∈ Icc t₀ t₃ := ⟨le_rfl, by linarith⟩
  have m₁ : t₁ ∈ Icc t₀ t₃ := ⟨h₀₁, by linarith⟩
  have m₂ : t₂ ∈ Icc t₀ t₃ := ⟨by linarith, h₂₃⟩
  have m₃ : t₃ ∈ Icc t₀ t₃ := ⟨by linarith, le_rfl⟩
  have split : ∀ (f : ℝ → ℂ), ContinuousOn f (Icc t₀ t₃) → (∀ x ∈ Icc t₀ t₃, f x ≠ 0) →
      increment f t₀ t₃ = increment f t₀ t₁ + increment f t₁ t₂ + increment f t₂ t₃ :=
    fun f hf h0 => by rw [increment_add hf h0 m₀ m₁ m₂, increment_add hf h0 m₀ m₂ m₃]
  have square : ∀ {p q : ℝ}, p ≤ q → p ∈ Icc t₀ t₃ → q ∈ Icc t₀ t₃ →
      (∀ z ∈ Icc p q ×ˢ Icc p q, T z ≠ 0) → increment (fun x => T (x, x)) p q =
        increment (fun x => T (x, p)) p q + increment (fun t => T (q, t)) p q := by
    intro p q hpq hp hq h
    refine increment_diagonal ?_ ?_
    · rw [uIcc_of_le hpq]
      exact hT.mono (prod_mono (Icc_subset_Icc hp.1 hq.2) (Icc_subset_Icc hp.1 hq.2))
    · rwa [uIcc_of_le hpq]
  rw [split (fun x => T (x, x)) (hT.comp (by fun_prop) fun x hx => ⟨hx, hx⟩) hdiag,
    split (fun x => T (x, t₀)) (hT.comp (by fun_prop) fun x hx => ⟨hx, m₀⟩) hlow,
    split (fun t => T (t₃, t)) (hT.comp (by fun_prop) fun t ht => ⟨m₃, ht⟩) hhigh,
    square h₀₁ m₀ m₁ hA, square h₁₂ m₁ m₂ hC, square h₂₃ m₂ m₃ hB]
  simp only [rectIncrement]
  ring

/-- The increment of a finite product is the sum of the increments. -/
theorem rectIncrement_prod {ι : Type*} (I : Finset ι) {F : ι → ℝ × ℝ → ℂ} {a b c d : ℝ}
    (hF : ∀ i ∈ I, ContinuousOn (F i) (rectEdges a b c d))
    (h0 : ∀ i ∈ I, ∀ p ∈ rectEdges a b c d, F i p ≠ 0) :
    rectIncrement (fun p => ∏ i ∈ I, F i p) a b c d = ∑ i ∈ I, rectIncrement (F i) a b c d := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact rectIncrement_eq_zero continuousOn_const fun _ _ => one_ne_zero
  | insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [rectIncrement_mul (hF i (Finset.mem_insert_self i I)) (h0 i (Finset.mem_insert_self i I))
      (continuousOn_finsetProd _ fun j hj => hF j (Finset.mem_insert_of_mem hj))
      fun p hp => Finset.prod_ne_zero_iff.2 fun j hj => h0 j (Finset.mem_insert_of_mem hj) p hp,
      ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
        fun j hj => h0 j (Finset.mem_insert_of_mem hj)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {m m' : ℕ}

/-- The sum of the pair increments of the curves `e` with the images under `f` of the curves `e'`
between the angles `x₀`, `x₁` and `y₀`, `y₁`. -/
def pushBox (f : S → S) (e : Fin m → Circle → S) (e' : Fin m' → Circle → S) (x₀ x₁ : Fin m → ℝ)
    (y₀ y₁ : Fin m' → ℝ) : ℂ :=
  ∑ k, ∑ l, pairIncrement (e k ∘ Circle.exp) ((f ∘ e' l) ∘ Circle.exp) (x₀ k) (x₁ k) (y₀ l) (y₁ l)

omit [RiemannSurface S] [Nonempty S] in
/-- Glued differences of the pairs of two tuples multiply to a glued resultant. -/
theorem IsGlued.prod_pairs {E : Type*} [TopologicalSpace E] {K : Set E} {P : E → Fin m → S}
    {Q : E → Fin m' → S} {F : Fin m → Fin m' → E → ℂ}
    (hF : ∀ k l, IsGlued K (fun z => single (P z k)) (fun z => single (Q z l))
      (fun φ z => resultant φ.1 (single (P z k)) (single (Q z l))) (F k l)) :
    IsGlued K (fun z => mk (P z)) (fun z => mk (Q z))
      (fun φ z => resultant φ.1 (mk (P z)) (mk (Q z))) (fun z => ∏ k, ∏ l, F k l z) := by
  choose s hs hsg hFs using hF
  have hdom : ∀ φ z, z ∈ chartDomain (fun z => mk (P z)) (fun z => mk (Q z)) φ → ∀ k l,
      z ∈ chartDomain (fun z => single (P z k)) (fun z => single (Q z l)) φ := fun φ z h k l =>
    ⟨fun x hx => h.1 _ (mem_points_mk.2 ⟨k, (mem_points_single.1 hx).symm⟩),
      fun x hx => h.2 _ (mem_points_mk.2 ⟨l, (mem_points_single.1 hx).symm⟩)⟩
  refine ⟨fun φ z => ∏ k, ∏ l, s k l φ z, fun φ z hz h => ⟨?_, ?_⟩, fun φ ψ z hz h h' => ?_,
    fun φ z hz h => ?_⟩
  · exact tendsto_finsetProd _ fun k _ => tendsto_finsetProd _ fun l _ =>
      (hs k l φ z hz (hdom φ z h k l)).1
  · exact Finset.prod_ne_zero_iff.2 fun k _ => Finset.prod_ne_zero_iff.2 fun l _ =>
      (hs k l φ z hz (hdom φ z h k l)).2
  · simp only [fun k l => hsg k l φ ψ z hz (hdom φ z h k l) (hdom ψ z h' k l), pairSlope, single,
      pairProd_mk, Finset.prod_mul_distrib, Finset.univ_unique, Finset.prod_singleton]
  · simp only [fun k l => hFs k l φ z hz (hdom φ z h k l), resultant, single, pairProd_mk,
      Finset.prod_mul_distrib, Finset.univ_unique, Finset.prod_singleton]

/-- The increment of the product of the glued differences of paths in two tuples. -/
theorem rectIncrement_pairs {P : Fin m → ℝ → S} {Q : Fin m' → ℝ → S} (hP : ∀ k, Continuous (P k))
    (hQ : ∀ l, Continuous (Q l)) {p q r w : ℝ} (hpq : p ≤ q) (hrw : r ≤ w)
    (hedge : ∀ k l, EndsApart (P k) (Q l) p q r w)
    {f : ℝ × ℝ → SymmetricProductSpace S m} {g : ℝ × ℝ → SymmetricProductSpace S m'}
    (hf : EqOn f (fun z => mk fun k => P k z.1) (Icc p q ×ˢ Icc r w))
    (hg : EqOn g (fun z => mk fun l => Q l z.2) (Icc p q ×ˢ Icc r w))
    {T : ℝ × ℝ → ℂ} (hT : IsGlued (Icc p q ×ˢ Icc r w) f g
      (fun φ z => resultant φ.1 (f z) (g z)) T) :
    rectIncrement T p q r w = ∑ k, ∑ l, pairIncrement (P k) (Q l) p q r w := by
  set R := cornerBound p q r w
  have hK : Icc p q ×ˢ Icc r w ⊆ paramSquare R := by
    simpa [uIcc_of_le hpq, uIcc_of_le hrw] using
      rect_subset_paramSquare (a := p) (b := q) (c := r) (d := w) (R := R) le_rfl
  have hsub : rectEdges p q r w ⊆ Icc p q ×ˢ Icc r w := by
    simpa [uIcc_of_le hpq, uIcc_of_le hrw] using
      rectEdges_subset (a := p) (b := q) (c := r) (d := w)
  have hF := fun k l => pairFunction_spec (hP k) (hQ l) R
  have hne : ∀ k l, ∀ z ∈ rectEdges p q r w, pairFunction (P k) (Q l) R z ≠ 0 := fun k l z hz =>
    glued_pair_ne_zero (hF k l).2 (hK (hsub hz)) (hedge k l z hz)
  have hprod := (IsGlued.prod_pairs (P := fun z k => P k z.1) (Q := fun z l => Q l z.2)
    (F := fun k l => pairFunction (P k) (Q l) R) fun k l =>
      (hF k l).2.comp continuousOn_id hK).congr (f' := f) (g' := g)
    (loc' := fun φ z => resultant φ.1 (f z) (g z)) hf hg
    (fun φ z hz _ => by rw [hf hz, hg hz]) fun _ _ => rfl
  have hfc : ContinuousOn f (Icc p q ×ˢ Icc r w) :=
    (mk.continuous.comp (continuous_pi fun k => (hP k).comp continuous_fst)).continuousOn.congr hf
  have hgc : ContinuousOn g (Icc p q ×ˢ Icc r w) :=
    (mk.continuous.comp (continuous_pi fun l => (hQ l).comp continuous_snd)).continuousOn.congr hg
  rw [IsGlued.rectIncrement_eq hfc hgc hprod hT (by rw [uIcc_of_le hpq, uIcc_of_le hrw])
    (continuousOn_finsetProd _ fun k _ => continuousOn_finsetProd _ fun l _ => (hF k l).1.mono hK)
    (fun z hz => Finset.prod_ne_zero_iff.2 fun k _ => Finset.prod_ne_zero_iff.2 fun l _ =>
      hne k l z hz),
    rectIncrement_prod _ (fun k _ => continuousOn_finsetProd _ fun l _ =>
      (hF k l).1.mono (hsub.trans hK))
    fun k _ z hz => Finset.prod_ne_zero_iff.2 fun l _ => hne k l z hz]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [rectIncrement_prod _ (fun l _ => (hF k l).1.mono (hsub.trans hK)) fun l _ => hne k l]
  rfl

/-- **The increment of the glued resultant of two edges.** -/
theorem rectIncrement_eq_pushBox {Φ : ℝ → S → S} (hΦc : Continuous fun x : ℝ × S => Φ x.1 x.2)
    (hΦ0 : ∀ p, Φ 0 p = p) {s : ℝ} (hs0 : s ≠ 0) {W : Set S} {e : Fin m → Circle → S}
    {e' : Fin m' → Circle → S} (he : ∀ k, Continuous (e k)) (he' : ∀ l, Continuous (e' l))
    (hWe : PushApart Φ W (⋃ k, range (e k)) s) (hWe' : PushApart Φ W (⋃ l, range (e' l)) s)
    {p q r w : ℝ} (hpq : p ≤ q) (hrw : r ≤ w) {v : Fin m → ℝ → ℝ} {v' : Fin m' → ℝ → ℝ}
    (hv : ∀ k, ContinuousOn (v k) (Icc p q)) (hv' : ∀ l, ContinuousOn (v' l) (Icc r w))
    (hvW : ∀ k, e k (Circle.exp (v k p)) ∈ W ∧ e k (Circle.exp (v k q)) ∈ W)
    (hv'W : ∀ l, e' l (Circle.exp (v' l r)) ∈ W ∧ e' l (Circle.exp (v' l w)) ∈ W)
    {f : ℝ × ℝ → SymmetricProductSpace S m} {g : ℝ × ℝ → SymmetricProductSpace S m'}
    (hf : EqOn f (fun z => mk fun k => e k (Circle.exp (v k z.1))) (Icc p q ×ˢ Icc r w))
    (hg : EqOn g (fun z => mk fun l => Φ s (e' l (Circle.exp (v' l z.2)))) (Icc p q ×ˢ Icc r w))
    {T : ℝ × ℝ → ℂ} (hT : IsGlued (Icc p q ×ˢ Icc r w) f g
      (fun φ z => resultant φ.1 (f z) (g z)) T) :
    rectIncrement T p q r w =
      pushBox (Φ s) e e' (fun k => v k p) (fun k => v k q) (fun l => v' l r) fun l => v' l w := by
  have hΦs : Continuous (Φ s) := hΦc.comp (Continuous.prodMk_right s)
  have hγc : ∀ k, Continuous (e k ∘ Circle.exp) := fun k => (he k).comp Circle.exp.continuous
  have hδc : ∀ l, Continuous ((Φ s ∘ e' l) ∘ Circle.exp) := fun l =>
    (hΦs.comp (he' l)).comp Circle.exp.continuous
  set α : Fin m → ℝ → ℝ := fun k => IccExtend hpq fun x : Icc p q => v k x with hα
  set β : Fin m' → ℝ → ℝ := fun l => IccExtend hrw fun x : Icc r w => v' l x with hβ
  have hαc : ∀ k, Continuous (α k) := fun k => (hv k).domRestrict.Icc_extend'
  have hβc : ∀ l, Continuous (β l) := fun l => (hv' l).domRestrict.Icc_extend'
  have hαe : ∀ k, ∀ x ∈ Icc p q, α k x = v k x := fun k x hx => IccExtend_of_mem _ _ hx
  have hβe : ∀ l, ∀ x ∈ Icc r w, β l x = v' l x := fun l x hx => IccExtend_of_mem _ _ hx
  have hr := left_mem_Icc.2 hrw
  have hw := right_mem_Icc.2 hrw
  have hp := left_mem_Icc.2 hpq
  have hq := right_mem_Icc.2 hpq
  -- the ends are apart from everything
  have h₁ : ∀ k l x, (e k ∘ Circle.exp) x ≠ ((Φ s ∘ e' l) ∘ Circle.exp) (β l r) ∧
      (e k ∘ Circle.exp) x ≠ ((Φ s ∘ e' l) ∘ Circle.exp) (β l w) := fun k l x => by
    rw [hβe l r hr, hβe l w hw]
    exact ⟨hWe.symm.ne hΦ0 hs0 le_rfl (mem_iUnion.2 ⟨k, mem_range_self _⟩) (hv'W l).1,
      hWe.symm.ne hΦ0 hs0 le_rfl (mem_iUnion.2 ⟨k, mem_range_self _⟩) (hv'W l).2⟩
  have h₂ : ∀ k l t, (e k ∘ Circle.exp) (α k p) ≠ ((Φ s ∘ e' l) ∘ Circle.exp) t ∧
      (e k ∘ Circle.exp) (α k q) ≠ ((Φ s ∘ e' l) ∘ Circle.exp) t := fun k l t => by
    rw [hαe k p hp, hαe k q hq]
    exact ⟨hWe'.ne hΦ0 hs0 le_rfl (hvW k).1 (mem_iUnion.2 ⟨l, mem_range_self _⟩),
      hWe'.ne hΦ0 hs0 le_rfl (hvW k).2 (mem_iUnion.2 ⟨l, mem_range_self _⟩)⟩
  rw [rectIncrement_pairs (P := fun k => (e k ∘ Circle.exp) ∘ α k)
    (Q := fun l => ((Φ s ∘ e' l) ∘ Circle.exp) ∘ β l) (fun k => (hγc k).comp (hαc k))
    (fun l => (hδc l).comp (hβc l)) hpq hrw ?_ ?_ ?_ hT]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [pairIncrement_comp (hγc k) (hδc l) (hαc k) (hβc l) (h₁ k l) (h₂ k l), hβe l r hr,
      hβe l w hw, hαe k p hp, hαe k q hq]
  · rintro k l ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    exacts [(h₁ k l _).1, (h₁ k l _).2, (h₂ k l _).1, (h₂ k l _).2]
  · intro z hz
    rw [hf hz]
    simp only [Function.comp_apply, hαe _ _ hz.1]
  · intro z hz
    rw [hg hz]
    simp only [Function.comp_apply, hβe _ _ hz.2]

end IND

end FloerAnalysis

end
