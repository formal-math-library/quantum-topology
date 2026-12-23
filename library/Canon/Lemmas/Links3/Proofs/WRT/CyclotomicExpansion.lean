/-
The cyclotomic expansions of framed links and of diagrams.
-/
import Canon.Bridge.Proofs.BHMV.PairSum
import Canon.Bridge.Proofs.KnotPolynomial.FramedLinkFunction
import Canon.Bridge.Proofs.WRT.PoincareValue
import Canon.Diagram.NumberedDiagram
import Canon.Published3.ColouredJones.CyclotomicExpansion

/-!
# The cyclotomic expansion of the coloured Jones polynomials, on links and on diagrams

* `coloredJonesForm_eq_multilinearExtension`: the coloured Jones polynomial as a multilinear form
  is its extension to the representation ring.
* `twistScalar_eq_twistCoefficient`: the coefficients of the twist elements.
* `invert_linkFunction_eq_multiColoredJones`: the coloured Jones function of a link with framing
  `0` is the coloured Jones polynomial of each of its diagrams, up to the signs of the colours.
* `hasExpansion_iff_isCyclotomicExpansion`: a link with framing `0` and a diagram of it have the
  same cyclotomic expansions.
* `trefoilCoefficient_eq_trefoilCyclotomicCoefficient`: the expansion of the left-handed trefoil.
-/

noncomputable section

open Finset LaurentPolynomial
open scoped Manifold

namespace Published3.Links.CyclotomicExpansion

variable {m : ℕ}

/-- The coloured Jones polynomial as a multilinear form over `ℚ(A)` is its extension to the
representation ring, with `T` acting as `A⁻¹`. -/
theorem coloredJonesForm_eq_multilinearExtension
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) (y : Fin m → Polynomial (RatFunc ℚ)) :
    letI : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
      (eval₂ (Int.castRingHom (RatFunc ℚ)) WRT.bracketVariable⁻¹).toAlgebra
    WRT.coloredJonesForm K y =
      ColoredJones.multilinearExtension
        (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)) K y :=
  rfl

/-- The coefficients of the twist elements agree, at `v = A²`. -/
theorem twistScalar_eq_twistCoefficient (s : ℤˣ) (k : ℕ) :
    WRT.twistScalar s k = twistCoefficient (WRT.bracketVariable ^ 2) s k := by
  rw [WRT.twistScalar, twistCoefficient, Units.val_zpow_eq_zpow_val]

/-- The two forms of the balanced binomial coefficients agree. -/
theorem qBinom_eq_qBinomial {R : Type*} [CommRing R] (v : Rˣ) (n k : ℕ) :
    Canon.qBinom v n k = QuantumGroup.qBinomial v n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [Canon.qBinom_succ_succ', ih, ih, QuantumGroup.qBinomial]

/-- The functions of the colours in the expansions agree. -/
theorem cyclotomicBasis_eq_cyclotomicFactor {R : Type*} [CommRing R] (v : Rˣ) (k n : ℕ) :
    Canon.cyclotomicBasis v k n = cyclotomicFactor v k n := by
  rw [Canon.cyclotomicBasis, cyclotomicFactor, qBinom_eq_qBinomial]
  rfl

/-- Isotopic framed links have the same coloured Jones function. -/
theorem linkFunction_eq_of_isotopicB {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (h : K.IsotopicB K') : ColoredJones.linkFunction K = ColoredJones.linkFunction K' := by
  obtain ⟨n, w, K₀, c, h₁, h₂, h₃, h₄⟩ :=
    (ColoredJones.IsColoredJonesFunction.existsUnique K).choose_spec.1
  exact (ColoredJones.IsColoredJonesFunction.existsUnique K').choose_spec.2 _
    ⟨n, w, K₀, c, h₁, h₂, h₃.trans h, h₄⟩

/-- **The coloured Jones function of a link with framing `0`, read at `T = A⁻¹`, is the coloured
Jones polynomial of each of its diagrams, up to the signs of the colours.** -/
theorem invert_linkFunction_eq_multiColoredJones
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {D : Diagram.PD} {o : D.Orientation}
    {e : D.Component ≃ Fin m} (hD : D.IsNumberedDiagramOfSphere o K.toLink.toSphere e)
    (hK : ∀ i, (K.component i).IsSelfLinkingNumber 0) (n : Fin m → ℕ) :
    invert (ColoredJones.linkFunction K fun i => n i + 1) =
      (-1) ^ (∑ i, n i) * LinkPoly.multiColoredJones D o (n ∘ e) := by
  obtain ⟨L, E, comp, par, hKL, ⟨L', hLL', hE⟩, hm, he⟩ := hD
  obtain ⟨G, rfl, hKG⟩ := K.exists_isotopic_of_link_isotopic
    ((Knot.Link.isotopic_toSphere_iff.1 hKL).trans hLL')
  have hG : ∀ i : Fin m, G.toPeriodOneFramed.framingNumber i = 0 := fun i =>
    (hKG.framingNumber_toPeriodOneFramed_eq i).trans
      ((K.component i).isSelfLinkingNumber_iff_framingNumber.1 (hK i))
  rw [linkFunction_eq_of_isotopicB hKG, G.invert_linkFunction_eq_threadValue]
  have key := WRT.multiBracketAt_twisted_eq_threadValue (isUnit_T (R := ℤ) 1).unit hm hE e he
    (f := fun _ => 0) (g := G.toPeriodOneFramed.framing) (hg := G.toPeriodOneFramed.isFraming)
    (fun a => hG (e a)) (ι := Unit) (fun _ _ => 1) (fun i _ => n i)
  rw [LinkPoly.multiBracketAt_sum, Fintype.piFinset_univ, Fintype.sum_unique] at key
  simp only [univ_unique, sum_singleton, one_smul, one_mul, zero_sub] at key
  refine congrArg₂ (· * ·) ?_ (key.symm.trans ?_)
  · simp only [hG, zero_add, mul_one, Int.coe_negOnePow_natCast]
    rw [prod_pow_eq_pow_sum, map_pow, map_neg, map_one]
  · rw [LinkPoly.multiColoredJones, LinkPoly.multiBracket, Units.coe_prod]
    refine congrArg (· * _) (prod_congr rfl fun a _ => ?_)
    rw [WRT.twistFactor, Function.comp_apply, mul_add, ← sq, mul_comm _ 2]

/-- Passing from `v` to `A²` sends the functions of the colours to those at the unit `A²`. -/
theorem quantumSquare_cyclotomicBasis (k n : ℕ) :
    Canon.quantumSquare (Canon.cyclotomicBasis (isUnit_T (R := ℤ) 1).unit k n) =
      cyclotomicFactor (isUnit_T 2).unit k n := by
  rw [Canon.map_cyclotomicBasis, cyclotomicBasis_eq_cyclotomicFactor]
  congr 1
  ext1
  simp [Canon.quantumSquare]

/-- **The cyclotomic expansions of a link with framing `0` and of a diagram of it are the same**,
the coefficients being read at `v = A²` and the components numbered as in the diagram. -/
theorem hasExpansion_iff_isCyclotomicExpansion
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {D : Diagram.PD} {o : D.Orientation}
    {e : D.Component ≃ Fin m} (hD : D.IsNumberedDiagramOfSphere o K.toLink.toSphere e)
    (hK : ∀ i, (K.component i).IsSelfLinkingNumber 0) (c : (Fin m → ℕ) → ℤ[T;T⁻¹]) :
    WRT.HasExpansion K c ↔
      IsCyclotomicExpansion D o fun k => Canon.quantumSquare (c (k ∘ e.symm)) := by
  have hsum : ∀ (N : ℕ) (n : Fin m → ℕ), (∀ i, n i < N) →
      Canon.quantumSquare (∑ p ∈ Fintype.piFinset fun _ => range N,
        c p * ∏ i, Canon.cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) =
      ∑ k ∈ Fintype.piFinset fun a => range (n (e a) + 1),
        (∏ a, cyclotomicFactor (isUnit_T 2).unit (k a) (n (e a))) *
          Canon.quantumSquare (c (k ∘ e.symm)) := by
    intro N n hn
    have hprod : ∀ k : D.Component → ℕ, ∏ i, cyclotomicFactor (isUnit_T (R := ℤ) 2).unit
        ((k ∘ e.symm) i) (n i) = ∏ a, cyclotomicFactor (isUnit_T 2).unit (k a) (n (e a)) := fun k =>
      (Fintype.prod_equiv e _ _ fun a => by simp).symm
    simp only [map_sum, map_mul, map_prod, quantumSquare_cyclotomicBasis]
    rw [← WRT.sum_piFinset_comp_equiv e]
    simp only [hprod, mul_comm (Canon.quantumSquare _)]
    refine (sum_subset (Fintype.piFinset_subset _ _ fun a => range_mono (hn (e a)))
      fun k _ hk => ?_).symm
    obtain ⟨a, ha⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 hk)
    rw [prod_eq_zero (mem_univ a), zero_mul]
    rw [← cyclotomicBasis_eq_cyclotomicFactor]
    exact Canon.cyclotomicBasis_eq_zero_of_lt _ (by simpa using ha)
  have hval : ∀ (N : ℕ) (n : Fin m → ℕ), (∀ i, n i < N) →
      (WRT.classValue K n = WRT.quantumVariableEval (∑ p ∈ Fintype.piFinset fun _ => range N,
        c p * ∏ i, Canon.cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p i) (n i)) ↔
      (-1) ^ (∑ a, n (e a)) * LinkPoly.multiColoredJones D o (n ∘ e) =
        ∑ k ∈ Fintype.piFinset fun a => range (n (e a) + 1),
          (∏ a, cyclotomicFactor (isUnit_T 2).unit (k a) (n (e a))) *
            Canon.quantumSquare (c (k ∘ e.symm))) := fun N n hn => by
    rw [WRT.classValue, WRT.eval₂_bracketVariable_inv, WRT.quantumVariableEval, RingHom.comp_apply,
      hsum N n hn, Canon.QHolonomicity.intLaurentToRatFunc_injective.eq_iff,
      invert_linkFunction_eq_multiColoredJones hD hK, e.sum_comp]
  constructor
  · intro h n
    have := (hval _ (n ∘ e.symm) fun i => Nat.lt_succ_of_le
      (le_sup (f := n ∘ e.symm) (mem_univ i))).1 (h _ _ fun i => Nat.lt_succ_of_le
        (le_sup (f := n ∘ e.symm) (mem_univ i)))
    simpa [Function.comp_def] using this
  · exact fun h N n hn => (hval N n hn).2 (h (n ∘ e))

/-- The coefficients of the left-handed trefoil in a field, over the twist coefficients. -/
theorem trefoilCyclotomicCoefficient_eq {𝕜 : Type*} [Field 𝕜] {w : 𝕜ˣ} (h1 : balancedNum w 1 ≠ 0)
    (k : ℕ) :
    trefoilCyclotomicCoefficient w k =
      (HabiroRingB.poincareSphereTerm k).eval₂ (Int.castRingHom 𝕜) ((w : 𝕜) ^ 2) *
        ((w ^ (-(Canon.twistExponent k : ℤ)) : 𝕜ˣ) : 𝕜) := by
  have hD := HabiroRingB.balancedFallingProd_mul_pow_eq w k
  have hq : balancedNum w 1 * QuantumGroup.qInt w (2 * k + 1) = balancedNum w (2 * k + 1) := by
    simpa [balancedNum] using QuantumGroup.sub_inv_mul_qInt w (2 * k + 1)
  have hB : balancedFallingProd w (2 * k + 1 : ℕ) (k + 1) =
      balancedNum w (2 * k + 1) * balancedFallingProd w (2 * k) k := by
    rw [balancedFallingProd, prod_range_succ', Nat.cast_zero, sub_zero, mul_comm,
      balancedFallingProd]
    push_cast
    exact congrArg _ (prod_congr rfl fun j _ => by ring_nf)
  have he : 2 * Canon.twistExponent k = k * (k + 3) := Nat.mul_div_cancel' (by
    obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
    exacts [⟨j * (2 * j + 3), by ring⟩, ⟨(2 * j + 1) * (j + 2), by ring⟩])
  have hd : 2 * (k * (3 * k + 5) / 2) = k * (3 * k + 5) := Nat.mul_div_cancel' (by
    obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
    exacts [⟨j * (6 * j + 5), by ring⟩, ⟨(2 * j + 1) * (3 * j + 4), by ring⟩])
  have hde : 3 * Canon.twistExponent k = 2 * k + k * (3 * k + 5) / 2 := by nlinarith
  rw [hB, ← hq] at hD
  rw [← algebraMap_int_eq, ← Polynomial.aeval_def, EichlerIntegral.poincareSphereTerm_eq,
    trefoilCyclotomicCoefficient, map_mul, map_pow, Polynomial.aeval_X, ← he, zpow_neg,
    zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ w.ne_zero)]
  refine mul_left_cancel₀ (mul_ne_zero h1 (pow_ne_zero (k * (3 * k + 5) / 2) w.ne_zero)) ?_
  have hw : (w : 𝕜) ^ (2 * Canon.twistExponent k) * (w : 𝕜) ^ Canon.twistExponent k =
      ((w : 𝕜) ^ 2) ^ k * (w : 𝕜) ^ (k * (3 * k + 5) / 2) := by
    rw [← pow_add, ← pow_mul, ← pow_add, ← hde]
    ring_nf
  have hs : (-1 : 𝕜) ^ k * (-1) ^ k = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  generalize Polynomial.aeval ((w : 𝕜) ^ 2) (HabiroRingB.shiftedPochhammer k) = S at hD ⊢
  linear_combination (-1) ^ k * (w : 𝕜) ^ (2 * Canon.twistExponent k) *
    (w : 𝕜) ^ Canon.twistExponent k * hD + balancedNum w 1 * S * hw +
      balancedNum w 1 * S * (w : 𝕜) ^ (2 * Canon.twistExponent k) *
        (w : 𝕜) ^ Canon.twistExponent k * hs

/-- **The cyclotomic expansion of the left-handed trefoil.** -/
theorem trefoilCoefficient_eq_trefoilCyclotomicCoefficient (p : Fin 1 → ℕ) :
    EichlerIntegral.trefoilCoefficient p =
      trefoilCyclotomicCoefficient (isUnit_T 1).unit (p 0) := by
  have hA : Units.map (Canon.intLaurentToRatFunc : ℤ[T;T⁻¹] →* RatFunc ℚ) (isUnit_T 1).unit =
      WRT.bracketVariable :=
    Units.ext ((Canon.QHolonomicity.intLaurentToRatFunc_T 1).trans (congrArg _ (zpow_one _)))
  have hb : (Canon.QHolonomicity.bracketUnit : RatFunc ℚ) = WRT.bracketVariable := rfl
  have hX : Canon.intLaurentToRatFunc.comp (Canon.quantumSquare.comp
      (Polynomial.toLaurent : Polynomial ℤ →+* ℤ[T;T⁻¹])) =
      Polynomial.eval₂RingHom (Int.castRingHom (RatFunc ℚ))
        ((WRT.bracketVariable : RatFunc ℚ) ^ 2) :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by
      simpa [Canon.quantumSquare, ← hb] using
        Canon.QHolonomicity.intLaurentToRatFunc_T 2)
  apply Canon.QHolonomicity.intLaurentToRatFunc_injective
  have hmap : Canon.intLaurentToRatFunc (trefoilCyclotomicCoefficient (isUnit_T 1).unit (p 0)) =
      trefoilCyclotomicCoefficient WRT.bracketVariable (p 0) := by
    rw [trefoilCyclotomicCoefficient, trefoilCyclotomicCoefficient, ← hA]
    simp only [map_mul, map_pow, map_neg, map_one, QuantumGroup.map_qInt]
    exact congrArg _ (congrArg _ (Canon.map_qBraceProd _ _ _ _))
  rw [hmap, trefoilCyclotomicCoefficient_eq (QuantumSl2.balancedNum_ne_zero _
    (fun h => WRT.not_isOfFinOrder_bracketVariable_sq h.pow) one_ne_zero),
    EichlerIntegral.trefoilCoefficient, map_mul, Canon.QHolonomicity.intLaurentToRatFunc_T]
  exact congrArg (· * _) (DFunLike.congr_fun hX _)

end Published3.Links.CyclotomicExpansion
