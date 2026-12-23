/-
Images of functionals with Laurent series as values under operators on vertex series.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CollapseDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleClosedState
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFunctional

/-!
# Formal images

An image with the vertex variable set to one inherits what the operator gives on each order of its
argument: linearity, the symmetries, the degree, and, when the operator squares to zero on the
orders, the image zero.

## Main results

* `QuantisationTheory.BVBFV.mem_formalFunctionals_of_isFormalImage`
* `QuantisationTheory.BVBFV.isLetterSymmetric_of_isFormalImage`
* `QuantisationTheory.BVBFV.hasDegree_of_isFormalImage`
* `QuantisationTheory.BVBFV.isFormalImage_formalImage_zero`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{0}} {T : (List W.Point → StateRing) → List W.Point → StateRing}
  {F F' : List W.Point → LaurentSeries ℂ}

/-- A linear equation of the vertex series passes to the image. -/
theorem coeff_eq_of_isFormalImage (h : IsFormalImage T F F') (l m : List W.Point) (u : ℂ)
    (hlm : ∀ p K e, (PowerSeries.coeff K (T (orderPart F p) l)).coeff e =
      u * (PowerSeries.coeff K (T (orderPart F p) m)).coeff e) (e : ℤ) :
    (F' l).coeff e = u * (F' m).coeff e := by
  rw [(h l e).2, (h m e).2, mul_finsum' _ _ (h m e).1]
  exact finsum_congr fun x => hlm x.1 x.2 e

/-- **The image is formal** if the operator gives formal functionals on the orders. -/
theorem mem_formalFunctionals_of_isFormalImage (h : IsFormalImage T F F')
    (hT : ∀ p, T (orderPart F p) ∈ formalFunctionals W StateRing) :
    F' ∈ formalFunctionals W (LaurentSeries ℂ) := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;> ext e
  · rw [HahnSeries.coeff_add, (h _ e).2, (h _ e).2, (h _ e).2,
      ← finsum_add_distrib (h _ e).1 (h _ e).1]
    exact finsum_congr fun p => by
      rw [(hT p.1).1 pre post i v v', map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  · rw [coeff_real_smul]
    exact coeff_eq_of_isFormalImage h _ _ _ (fun p K e => by rw [(hT p).2.1 pre post i c v, coeff_smul_stateRing]) e
  · rw [koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul]
    refine coeff_eq_of_isFormalImage h _ _ _ (fun p K e => ?_) e
    rw [(hT p).2.2 pre post x y, koszulSign_mul_eq_smul, coeff_smul_stateRing]
    simp

/-- **The image has the degree of the orders of the operator.** -/
theorem hasDegree_of_isFormalImage (h : IsFormalImage T F F') {m : ℤ}
    (hT : ∀ p, HasDegree m (T (orderPart F p))) : HasDegree m F' := fun l hl => by
  ext e
  rw [(h l e).2, HahnSeries.coeff_zero]
  exact finsum_eq_zero_of_forall_eq_zero fun p => by simp [hT p.1 l hl]

/-- The orders of a homogeneous functional are homogeneous. -/
theorem hasDegree_orderPart {m : ℤ} (hF : HasDegree m F) (p : ℤ) :
    HasDegree m (orderPart F p) := fun l hl => by
  simp [orderPart, hF l hl, constantCoefficient, hbarMonomial]

/-- **If the operator squares to zero on the orders, the image has image zero.** -/
theorem isFormalImage_formalImage_zero (hT : HasCombinations T)
    (hTT : ∀ p, T (T (orderPart F p)) = 0) (h : IsFormalImage T F F')
    (hlow : ∀ m, ∃ e₀ : ℤ, ∀ p (K : ℕ) e,
      (PowerSeries.coeff K (T (orderPart F p) m)).coeff e ≠ 0 → e₀ ≤ e)
    (hfin : ∀ (l : List W.Point) (e : ℤ), {x : ℤ × ((ℤ × ℕ) × ℕ) | (PowerSeries.coeff x.2.1.2
      (T (orderPart (seriesPart (T (orderPart F x.1)) x.2.2) x.2.1.1) l)).coeff e ≠ 0}.Finite) :
    IsFormalImage T F' 0 := by
  classical
  have hfinK : ∀ p m e,
      {K : ℕ | (PowerSeries.coeff K (T (orderPart F p) m)).coeff e ≠ 0}.Finite := fun p m e =>
    (h m e).1.preimage (f := fun K : ℕ => (p, K)) fun a _ b _ hab => (Prod.mk.inj hab).2
  choose low hlow using hlow
  set f : ℤ → List W.Point → LaurentSeries ℂ := fun p m => HahnSeries.ofSuppBddBelow
    (fun e => ∑ᶠ K : ℕ, (PowerSeries.coeff K (T (orderPart F p) m)).coeff e) ⟨low m, fun e he => by
      obtain ⟨K, hK⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := Set.univ)
        (by simpa [finsum_mem_univ] using he)
      exact hlow m p K e hK.2⟩ with hf
  have hval : ∀ p, IsValueAtOne (T (orderPart F p)) (f p) := fun p m e => ⟨hfinK p m e, rfl⟩
  have hzero : ∀ p, IsFormalImage T (f p) 0 := fun p =>
    isFormalImage_zero_of_eq_zero hT (hval p) (hTT p) fun l e =>
      (hfin l e).preimage (f := fun x => (p, x)) fun a _ b _ hab => (Prod.mk.inj hab).2
  have hsum : ∀ m e, (Function.support fun p => (f p m).coeff e).Finite ∧
      (F' m).coeff e = ∑ᶠ p, (f p m).coeff e := fun m e => by
    refine ⟨((h m e).1.image Prod.fst).subset fun p hp => ?_, ?_⟩
    · obtain ⟨K, hK⟩ := exists_ne_zero_of_finsum_mem_ne_zero (s := Set.univ)
        (by simpa [finsum_mem_univ, hf] using! hp)
      exact ⟨(p, K), hK.2, rfl⟩
    · rw [(h m e).2, finsum_curry _ (h m e).1]
      rfl
  intro l e
  set b : ℤ × (ℤ × ℕ) → ℂ := fun x =>
    (PowerSeries.coeff x.2.2 (T (orderPart (f x.1) x.2.1) l)).coeff e with hb
  have hbfin : (Function.support b).Finite := by
    refine ((hfin l e).image fun x => (x.1, x.2.1)).subset fun x hx => ?_
    by_contra hc
    obtain ⟨q, hq⟩ := hT x.2.2 l
    refine hx ?_
    simp only [hb, hq _ _ le_rfl, coeff_coeff_listKernelValue_orderPart, (hval x.1 _ x.2.1).2]
    rw [List.map_congr_left (g := fun c : StateRing × List W.Point => ∑ᶠ j : ℕ,
        (PowerSeries.coeff x.2.2 c.1).coeff (e - x.2.1) *
          (PowerSeries.coeff j (T (orderPart F x.1) c.2)).coeff x.2.1) fun c _ =>
        mul_finsum' _ _ (hfinK x.1 c.2 x.2.1),
      (finsum_list_sum q _ fun c _ => (hfinK x.1 c.2 x.2.1).subset fun j hj hc =>
        hj (mul_eq_zero_of_right _ hc)).1]
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    by_contra hj
    refine hc ⟨(x.1, (x.2, j)), ?_, rfl⟩
    rw [Set.mem_ofPred_eq, hq _ _ le_rfl, coeff_coeff_listKernelValue_orderPart]
    exact hj
  have ha : ∀ ai : ℤ × ℕ,
      (PowerSeries.coeff ai.2 (T (orderPart F' ai.1) l)).coeff e = ∑ᶠ p, b (p, ai) := by
    rintro ⟨a, i⟩
    obtain ⟨q, hq⟩ := hT i l
    simp only [hb, hq _ i le_rfl, coeff_coeff_listKernelValue_orderPart, (hsum _ a).2]
    rw [← (finsum_list_sum q _ fun c _ => ?_).1]
    · exact congrArg List.sum (List.map_congr_left fun c _ => mul_finsum' _ _ (hsum c.2 a).1)
    · exact (hsum c.2 a).1.subset fun p hp hc => hp (mul_eq_zero_of_right _ hc)
  refine ⟨(hbfin.image Prod.snd).subset fun ai hai => ?_, ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p, b (p, ai) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hai (by rw [ha]; exact finsum_eq_zero_of_forall_eq_zero hc)
    exact ⟨_, hp, rfl⟩
  simp only [Pi.zero_apply, HahnSeries.coeff_zero, ha]
  set σ := Equiv.prodComm (ℤ × ℕ) ℤ
  have h1 : ∑ᶠ x, b x = 0 := by
    rw [finsum_curry _ hbfin]
    exact finsum_eq_zero_of_forall_eq_zero fun p => ((hzero p l e).2).symm.trans rfl
  refine Eq.symm ((finsum_curry (fun y => b (σ y)) (hbfin.preimage σ.injective.injOn)).symm.trans
    ((finsum_comp_equiv σ (f := b)).trans h1))

end General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}
  {T : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}
  {F F' : List (G.variables ι).Point → LaurentSeries ℂ}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of a functional symmetric in the letters are symmetric. -/
theorem isSymmetricFunctional_orderPart
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))
    (hFl : IsLetterSymmetric (aPart := G.aPart) (deg := G.deg) F) (p : ℤ) :
    IsSymmetricFunctional (orderPart F p) :=
  ⟨ResidualStates.orderPart_mem hF p, fun pre post inA u v a b q α => by
    simp only [orderPart]
    refine Eq.trans (congrArg (fun z : LaurentSeries ℂ => constantCoefficient (z.coeff p) p)
      (hFl pre post inA u v a b q α)) ?_
    rw [koszulSign, koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul,
      unit_mul_constantCoefficient]⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The image is symmetric in the letters** if the operator gives such functionals on the
orders. -/
theorem isLetterSymmetric_of_isFormalImage (h : IsFormalImage T F F')
    (hT : ∀ p, IsWordSymmetric G (T (orderPart F p))) :
    IsLetterSymmetric (aPart := G.aPart) (deg := G.deg) F' := by
  intro pre post inA u v a b q α
  ext e
  rw [koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul]
  refine coeff_eq_of_isFormalImage h _ _ _ (fun p K e => ?_) e
  refine (congrArg (fun z : StateRing => (PowerSeries.coeff K z).coeff e)
    (hT p pre post inA u v a b q α)).trans ?_
  rw [koszulSign_mul_eq_smul, coeff_smul_stateRing]
  simp

end QuantisationTheory.BVBFV
