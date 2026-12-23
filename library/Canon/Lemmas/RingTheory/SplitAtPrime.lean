import Canon.Lemmas.RingTheory.LeftInverseResidues
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# A complex exact at a prime splits there

Let `a : M₂ → M₁` and `b : M₁ → M₀` compose to zero, `M₁` finite.  If `a ∘ G + K ∘ b` is a scalar
`s ∉ p` modulo the prime `p`, then for some `c ∉ p` there are `G'` and `K'` with
`c = a ∘ G' + K' ∘ b`, exactly.  For a complex of free modules, such `G` and `K` exist as soon as
the complex is exact over the residue field of `p`: this is the splitting of a complex of finite
free modules near a point at which it is exact.

## Main results

* `LinearMap.exists_split_of_range_sub_le`: from congruence to equality.
* `Finsupp.exists_split_of_exact_at_prime`: from exactness at the prime to the splitting.
-/

open Polynomial

namespace LinearMap

variable {A M₂ M₁ M₀ : Type*} [CommRing A] [AddCommGroup M₂] [AddCommGroup M₁] [AddCommGroup M₀]
  [Module A M₂] [Module A M₁] [Module A M₀]

/-- A complex that splits modulo a prime, up to a scalar outside it, splits up to such a
scalar. -/
theorem exists_split_of_range_sub_le [Module.Finite A M₁] (p : Ideal A) [p.IsPrime]
    {a : M₂ →ₗ[A] M₁} {b : M₁ →ₗ[A] M₀} (hab : b ∘ₗ a = 0) (G : M₁ →ₗ[A] M₂) (K : M₀ →ₗ[A] M₁)
    {s : A} (hs : s ∉ p)
    (h : range (s • (1 : Module.End A M₁) - (a ∘ₗ G + K ∘ₗ b)) ≤ p • ⊤) :
    ∃ c ∉ p, ∃ (G' : M₁ →ₗ[A] M₂) (K' : M₀ →ₗ[A] M₁), ∀ x, c • x = a (G' x) + K' (b x) := by
  let D : Module.End A M₁ := a ∘ₗ G + K ∘ₗ b
  obtain ⟨q, hq, -, hcoeff, haeval⟩ :=
    exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A (s • 1 - D) p h
  let P := q.comp (C s - X)
  have hP : P.eval 0 ∉ p := by
    have e : P.eval 0 =
        (∑ j ∈ Finset.range q.natDegree, q.coeff j * s ^ j) + s ^ q.natDegree := by
      rw [eval_comp, eval_sub, eval_C, eval_X, sub_zero, eval_eq_sum_range, Finset.sum_range_succ,
        hq.coeff_natDegree, one_mul]
    rw [e]
    intro hmem
    refine hs (Ideal.IsPrime.mem_of_pow_mem ‹_› q.natDegree ((p.add_mem_iff_right ?_).1 hmem))
    exact sum_mem fun j hj => p.mul_mem_right _
      (Ideal.pow_le_self (by have := Finset.mem_range.1 hj; omega) (hcoeff j))
  have hPD : aeval D P = 0 := by
    rw [aeval_comp, map_sub, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, haeval]
  let Q : Module.End A M₁ := -aeval D P.divX
  have hDQ : ∀ x, P.eval 0 • x = D (Q x) := fun x => by
    have := LinearMap.congr_fun hPD x
    rw [← X_mul_divX_add P, map_add, map_mul, aeval_X, aeval_C, coeff_zero_eq_eval_zero,
      Algebra.algebraMap_eq_smul_one] at this
    change D ((aeval D P.divX) x) + P.eval 0 • x = 0 at this
    change _ = D (-(aeval D P.divX) x)
    rw [map_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact this
  have hcomm : ∀ f : A[X], b ∘ₗ aeval D f = aeval (b ∘ₗ K : Module.End A M₀) f ∘ₗ b := fun f => by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, comp_add, hf, hg, add_comp]
    | monomial n r =>
      induction n with
      | zero =>
        rw [monomial_zero_left, aeval_C, aeval_C]
        ext x
        simp [Algebra.algebraMap_eq_smul_one]
      | succ n ih =>
        rw [← monomial_mul_X, map_mul, map_mul, aeval_X, aeval_X]
        ext x
        change b (aeval D (monomial n r) (D x)) =
          aeval (b ∘ₗ K : Module.End A M₀) (monomial n r) (b (K (b x)))
        refine (LinearMap.congr_fun ih (D x)).trans
          (congrArg (fun y => aeval (b ∘ₗ K : Module.End A M₀) (monomial n r) y) ?_)
        change b (a (G x) + K (b x)) = _
        rw [map_add, show b (a (G x)) = 0 from LinearMap.congr_fun hab _, zero_add]
  refine ⟨P.eval 0, hP, G ∘ₗ Q, K ∘ₗ (-aeval (b ∘ₗ K : Module.End A M₀) P.divX), fun x => ?_⟩
  rw [hDQ x]
  change a (G (Q x)) + K (b (Q x)) = _
  refine congrArg (fun y => a (G (Q x)) + K y) ?_
  change b (-(aeval D P.divX) x) = -(aeval (b ∘ₗ K : Module.End A M₀) P.divX) (b x)
  rw [map_neg]
  exact congrArg Neg.neg (LinearMap.congr_fun (hcomm P.divX) x)

/-- A complex of vector spaces that is exact at `W` splits there. -/
theorem exists_split_of_exact {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (d : V →ₗ[K] V) (W W₂ : Submodule K V) (hker : ∀ x ∈ W, d x = 0 → x ∈ W₂.map d)
    (hmap : W₂.map d ≤ W) :
    ∃ g k : V →ₗ[K] V, (∀ x, g x ∈ W₂) ∧ (∀ x, k x ∈ W) ∧ ∀ x ∈ W, x = d (g x) + k (d x) := by
  obtain ⟨P, hP⟩ := (W₂.map d).exists_isCompl
  let pr := (W₂.map d).projectionOnto P hP
  obtain ⟨σ, hσ⟩ := (d.submoduleMap W₂).exists_rightInverse_of_surjective
    (range_eq_top.2 (d.submoduleMap_surjective W₂))
  let φ : W →ₗ[K] W := LinearMap.codRestrict W ((1 - (W₂.map d).subtype ∘ₗ pr) ∘ₗ W.subtype)
    fun x => sub_mem x.2 (hmap (pr x.1).2)
  let ψ : W →ₗ[K] V := d ∘ₗ W.subtype
  have hφ : ker ψ ≤ ker φ := fun x hx => Subtype.ext (sub_eq_zero.2
    (congrArg Subtype.val
      (Submodule.projectionOnto_apply_left hP ⟨x.1, hker x.1 x.2 hx⟩)).symm)
  obtain ⟨l, hl⟩ := ((ker ψ).liftQ ψ le_rfl).exists_leftInverse_of_injective
    ((ker ψ).ker_liftQ_eq_bot ψ le_rfl le_rfl)
  refine ⟨W₂.subtype ∘ₗ σ ∘ₗ pr, W.subtype ∘ₗ (ker ψ).liftQ φ hφ ∘ₗ l, fun x => (σ (pr x)).2,
    fun x => ((ker ψ).liftQ φ hφ (l x)).2, fun x hx => ?_⟩
  have h₁ : d (σ (pr x)).1 = (pr x).1 := congrArg Subtype.val (LinearMap.congr_fun hσ (pr x))
  have h₂ : l (d x) = Submodule.Quotient.mk (p := ker ψ) ⟨x, hx⟩ :=
    LinearMap.congr_fun hl (Submodule.Quotient.mk (p := ker ψ) ⟨x, hx⟩)
  change x = d (σ (pr x)).1 + ((ker ψ).liftQ φ hφ (l (d x))).1
  rw [h₁, h₂]
  exact (add_sub_cancel _ _).symm

end LinearMap

namespace Finsupp

variable {A ι : Type*} [CommRing A]

/-- Combinations over the residue field of a prime, up to a common scalar outside the prime, come
from combinations over the ring with no larger support. -/
theorem exists_lift_residueField (p : Ideal A) [p.IsPrime] {J : Type*} (t : Finset J)
    (v : J → ι →₀ p.ResidueField) :
    ∃ s ∉ p, ∀ j ∈ t, ∃ w : ι →₀ A, w.support ⊆ (v j).support ∧
      w.mapRange (algebraMap A p.ResidueField) (map_zero _) = s • v j := by
  classical
  have hone : ∀ z : p.ResidueField, ∃ s ∉ p, ∃ a : A, algebraMap A _ a = s • z := fun z => by
    obtain ⟨a, s, hs, e⟩ := IsFractionRing.div_surjective (A ⧸ p) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hs' : s ∉ p := fun h => nonZeroDivisors.ne_zero hs (Ideal.Quotient.eq_zero_iff_mem.2 h)
    refine ⟨s, hs', a, ?_⟩
    rw [← e, Algebra.smul_def,
      IsScalarTower.algebraMap_apply A (A ⧸ p) p.ResidueField a,
      IsScalarTower.algebraMap_apply A (A ⧸ p) p.ResidueField s, Ideal.Quotient.algebraMap_eq,
      mul_div_cancel₀]
    rw [← map_zero (algebraMap (A ⧸ p) p.ResidueField)]
    exact fun h => nonZeroDivisors.ne_zero hs (IsFractionRing.injective _ _ h)
  choose s hs a ha using hone
  let S : A := ∏ j ∈ t, ∏ i ∈ (v j).support, s (v j i)
  refine ⟨S, fun h => ?_, fun j hj => ?_⟩
  · obtain ⟨j, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    obtain ⟨i, -, h⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact hs _ h
  · have hdvd : ∀ i ∈ (v j).support, s (v j i) ∣ S := fun i hi =>
      (Finset.dvd_prod_of_mem _ hi).trans
        (Finset.dvd_prod_of_mem (fun j => ∏ i ∈ (v j).support, s (v j i)) hj)
    choose r hr using hdvd
    refine ⟨onFinset (v j).support
      (fun i => if h : i ∈ (v j).support then r i h * a (v j i) else 0)
      fun i hi => by_contra fun h => hi (dif_neg h), support_onFinset_subset, ext fun i => ?_⟩
    rw [mapRange_apply, onFinset_apply, smul_apply]
    split_ifs with hi
    · rw [map_mul, ha, hr i hi]
      simp only [Algebra.smul_def, map_mul]
      ring
    · rw [notMem_support_iff.1 hi, smul_zero, map_zero]

/-- **A complex of free modules that is exact at a prime splits there.**  Here `d` is the
differential on all generators and `T₂`, `T₁`, `T₀` are those of three consecutive degrees. -/
theorem exists_split_of_exact_at_prime (d : (ι →₀ A) →ₗ[A] (ι →₀ A)) (hd : ∀ x, d (d x) = 0)
    (p : Ideal A) [p.IsPrime] {T₂ T₁ T₀ : Set ι} (hT₁ : T₁.Finite) (hT₀ : T₀.Finite)
    (h₂ : ∀ x ∈ supported A A T₂, d x ∈ supported A A T₁)
    (h₁ : ∀ x ∈ supported A A T₁, d x ∈ supported A A T₀)
    (hexact : ∀ x ∈ supported A A T₁, (∀ i, d x i ∈ p) →
      ∃ c ∉ p, ∃ u ∈ supported A A T₂, ∀ i, (c • x - d u) i ∈ p) :
    ∃ c ∉ p, ∃ G K : (ι →₀ A) →ₗ[A] (ι →₀ A),
      (∀ x ∈ supported A A T₁, G x ∈ supported A A T₂) ∧
      (∀ x ∈ supported A A T₀, K x ∈ supported A A T₁) ∧
      ∀ x ∈ supported A A T₁, c • x = d (G x) + K (d x) := by
  classical
  let π : (ι →₀ A) →ₗ[A] (ι →₀ p.ResidueField) :=
    mapRange.linearMap (Algebra.linearMap A p.ResidueField)
  let dκ : (ι →₀ p.ResidueField) →ₗ[p.ResidueField] (ι →₀ p.ResidueField) :=
    linearCombination p.ResidueField fun i => π (d (single i 1))
  have hπs : ∀ (i : ι) (a : A), π (single i a) = a • single i (1 : p.ResidueField) := fun i a => by
    rw [smul_single, Algebra.smul_def, mul_one]
    exact mapRange_single (hf := map_zero _) ..
  have hdκ : ∀ x, dκ (π x) = π (d x) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single i a =>
      rw [hπs, LinearMap.map_smul_of_tower,
        show dκ (single i 1) = π (d (single i 1)) from
          (linearCombination_single _ _ _).trans (one_smul _ _),
        ← smul_single_one i a, map_smul, map_smul]
  have hπT : ∀ {T : Set ι} {x : ι →₀ A}, x ∈ supported A A T →
      π x ∈ supported p.ResidueField p.ResidueField T :=
    fun {T x} hx => (mem_supported _ _).2 fun i hi =>
      (mem_supported _ _).1 hx
        (support_mapRange (f := Algebra.linearMap A p.ResidueField) (hf := map_zero _)
          (Finset.mem_coe.1 hi))
  have hdT : ∀ {T T' : Set ι}, (∀ x ∈ supported A A T, d x ∈ supported A A T') →
      ∀ x ∈ supported p.ResidueField p.ResidueField T,
        dκ x ∈ supported p.ResidueField p.ResidueField T' := fun {T T'} h x hx => by
    change linearCombination p.ResidueField _ x ∈ _
    rw [linearCombination_apply]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (hπT (h _ (single_mem_supported A _ ((mem_supported _ _).1 hx hi))))
  -- exactness over the residue field
  have hker : ∀ x ∈ supported p.ResidueField p.ResidueField T₁, dκ x = 0 →
      x ∈ (supported p.ResidueField p.ResidueField T₂).map dκ := fun x hx h0 => by
    obtain ⟨s, hs, hlift⟩ := exists_lift_residueField p ({()} : Finset Unit) fun _ => x
    obtain ⟨w, hw, hwx⟩ := hlift () (Finset.mem_singleton_self ())
    have hπw : π w = algebraMap A p.ResidueField s • x :=
      hwx.trans (algebraMap_smul p.ResidueField s x).symm
    have hwT : w ∈ supported A A T₁ :=
      (mem_supported _ _).2 ((Finset.coe_subset.2 hw).trans ((mem_supported _ _).1 hx))
    obtain ⟨c, hc, u, hu, hcu⟩ := hexact w hwT fun i => Ideal.algebraMap_residueField_eq_zero.1 (by
      change π (d w) i = 0
      rw [← hdκ, hπw, map_smul, h0, smul_zero, zero_apply])
    have e : π (c • w) = π (d u) := sub_eq_zero.1 (by
      rw [← map_sub]
      exact ext fun i => Ideal.algebraMap_residueField_eq_zero.2 (hcu i))
    have hne : algebraMap A p.ResidueField (c * s) ≠ 0 := fun h =>
      (‹p.IsPrime›.mul_notMem hc hs) (Ideal.algebraMap_residueField_eq_zero.1 h)
    refine ⟨(algebraMap A p.ResidueField (c * s))⁻¹ • π u, Submodule.smul_mem _ _ (hπT hu), ?_⟩
    rw [map_smul, hdκ, ← e, map_smul, hπw, ← algebraMap_smul p.ResidueField c,
      smul_smul (algebraMap A p.ResidueField c),
      ← map_mul, inv_smul_smul₀ hne]
  -- the splitting over the residue field
  obtain ⟨g, k, hgT, hkT, hgk⟩ := LinearMap.exists_split_of_exact dκ _ _ hker
    (Submodule.map_le_iff_le_comap.2 (hdT h₂))
  -- lifting to the ring
  let := hT₁.fintype
  obtain ⟨sG, hsG, hGlift⟩ := exists_lift_residueField p (Finset.univ : Finset T₁)
    fun i => g (single i.1 1)
  obtain ⟨sK, hsK, hKlift⟩ :=
    exists_lift_residueField p hT₀.toFinset fun j => k (single j 1)
  choose wG hwG hwG' using fun i => hGlift i (Finset.mem_univ i)
  choose wK hwK hwK' using fun (j : ι) (hj : j ∈ T₀) => hKlift j (hT₀.mem_toFinset.2 hj)
  let G₀ : (ι →₀ A) →ₗ[A] (ι →₀ A) :=
    linearCombination A fun i => if h : i ∈ T₁ then sK • wG ⟨i, h⟩ else 0
  let K₀ : (ι →₀ A) →ₗ[A] (ι →₀ A) :=
    linearCombination A fun j => if h : j ∈ T₀ then sG • wK j h else 0
  have hspan : ∀ {T : Set ι} {Q : Submodule A (ι →₀ A)} (f : (ι →₀ A) →ₗ[A] (ι →₀ A)),
      (∀ i ∈ T, f (single i 1) ∈ Q) → ∀ x ∈ supported A A T, f x ∈ Q := fun {T Q} f h x hx => by
    rw [← x.sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← smul_single_one i (x i), map_smul]
    exact Submodule.smul_mem _ _ (h i ((mem_supported _ _).1 hx hi))
  have hG₀ : ∀ x ∈ supported A A T₁, G₀ x ∈ supported A A T₂ := hspan G₀ fun i hi => by
    rw [linearCombination_single, one_smul, dif_pos hi]
    exact Submodule.smul_mem _ _ ((mem_supported _ _).2
      ((Finset.coe_subset.2 (hwG _)).trans ((mem_supported _ _).1 (hgT _))))
  have hK₀ : ∀ x ∈ supported A A T₀, K₀ x ∈ supported A A T₁ := hspan K₀ fun i hi => by
    rw [linearCombination_single, one_smul, dif_pos hi]
    exact Submodule.smul_mem _ _ ((mem_supported _ _).2
      ((Finset.coe_subset.2 (hwK _ hi)).trans ((mem_supported _ _).1 (hkT _))))
  have hKπ : ∀ y ∈ supported A A T₀, π (K₀ y) = (sG * sK) • k (π y) := fun y hy => by
    have hy' : y ∈ Submodule.span A ((fun i => single i (1 : A)) '' T₀) :=
      (supported_eq_span_single A T₀).le hy
    induction hy' using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨j, hj, rfl⟩ := hy'
      rw [linearCombination_single, one_smul, dif_pos hj, map_smul,
        show π (wK j hj) = _ from hwK' j hj, hπs, one_smul, mul_smul]
    | zero => simp
    | add a b ha hb iha ihb =>
      simp only [map_add, smul_add,
        iha ((supported_eq_span_single A T₀).ge ha), ihb ((supported_eq_span_single A T₀).ge hb)]
    | smul r a ha iha =>
      rw [map_smul, map_smul, iha ((supported_eq_span_single A T₀).ge ha), map_smul,
        LinearMap.map_smul_of_tower, smul_comm]
  let V₁ := supported A A T₁
  let V₂ := supported A A T₂
  let V₀ := supported A A T₀
  have : Module.Finite A V₁ := Module.Finite.equiv (supportedEquivFinsupp T₁).symm
  have hab : (d.restrict h₁ : V₁ →ₗ[A] V₀) ∘ₗ (d.restrict h₂ : V₂ →ₗ[A] V₁) = 0 :=
    LinearMap.ext fun x => Subtype.ext (hd x.1)
  obtain ⟨c, hc, G', K', hsplit⟩ := LinearMap.exists_split_of_range_sub_le
    (M₂ := V₂) (M₁ := V₁) (M₀ := V₀) p hab
    (G₀.restrict hG₀) (K₀.restrict hK₀) (‹p.IsPrime›.mul_notMem hsG hsK) (by
      rintro _ ⟨x, rfl⟩
      let y : ι →₀ A := (sG * sK) • x.1 - (d (G₀ x.1) + K₀ (d x.1))
      suffices h : ∀ i, y i ∈ p by
        rw [Submodule.mem_smul_top_iff]
        change y ∈ p • V₁
        have hyT : y ∈ V₁ :=
          sub_mem (V₁.smul_mem _ x.2) (add_mem (h₂ _ (hG₀ _ x.2)) (hK₀ _ (h₁ _ x.2)))
        rw [← y.sum_single, Finsupp.sum]
        refine Submodule.sum_mem _ fun i hi => ?_
        rw [← smul_single_one]
        exact Submodule.smul_mem_smul (h i)
          (single_mem_supported A _ ((mem_supported _ _).1 hyT hi))
      intro i
      refine Ideal.algebraMap_residueField_eq_zero.1 (DFunLike.congr_fun (?_ : π y = 0) i)
      have hx' : x.1 ∈ Submodule.span A ((fun i => single i (1 : A)) '' T₁) :=
        (supported_eq_span_single A T₁).le x.2
      let Φ : (ι →₀ A) →ₗ[A] (ι →₀ p.ResidueField) :=
        π ∘ₗ ((sG * sK) • LinearMap.id - (d ∘ₗ G₀ + K₀ ∘ₗ d))
      suffices hx : x.1 ∈ LinearMap.ker Φ from hx
      refine Submodule.span_le.2 ?_ hx'
      rintro _ ⟨j, hj, rfl⟩
      change π ((sG * sK) • single j (1 : A) - (d (G₀ (single j 1)) + K₀ (d (single j 1)))) = 0
      rw [map_sub, map_smul, map_add, hKπ _ (h₁ _ (single_mem_supported A _ hj)), ← hdκ, ← hdκ,
        linearCombination_single, one_smul, dif_pos hj, map_smul,
        show π (wG ⟨j, hj⟩) = _ from hwG' ⟨j, hj⟩, hπs, one_smul, ← smul_assoc sK,
        LinearMap.map_smul_of_tower, smul_eq_mul, mul_comm sK, ← smul_add, sub_eq_zero]
      exact congrArg _ (hgk _ (single_mem_supported _ _ hj)))
  refine ⟨c, hc, V₂.subtype ∘ₗ G' ∘ₗ restrictDom A A T₁, V₁.subtype ∘ₗ K' ∘ₗ restrictDom A A T₀,
    fun x _ => (G' _).2, fun x _ => (K' _).2, fun x hx => ?_⟩
  have hres : ∀ {T : Set ι} {z : ι →₀ A} (hz : z ∈ supported A A T),
      restrictDom A A T z = ⟨z, hz⟩ := fun {T z} hz => Subtype.ext (by
    rw [restrictDom_apply, filter_eq_self_iff]
    exact fun i hi => (mem_supported _ _).1 hz (mem_support_iff.2 hi))
  change c • x = d (G' (restrictDom A A T₁ x)).1 + (K' (restrictDom A A T₀ (d x))).1
  rw [hres hx, hres (h₁ x hx)]
  exact congrArg Subtype.val (hsplit ⟨x, hx⟩)

end Finsupp
