/-
Products of configuration integrals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BlockIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.BlockFrame
import Canon.Lemmas.QuantisationTheory.BVBFV.LogFormAlgebra
import Canon.Lemmas.QuantisationTheory.BVBFV.TopFormIntegrable
import Mathlib.Algebra.Field.ZMod

/-!
# Products of configuration integrals

The integral of a term whose kernel has logarithmic corners converges with every choice of
fields.  A product of two terms whose fields are interleaved in a given way is, with the Koszul
sign of the parameters, one term, up to a constant which does not depend on the form degrees.

## Main definitions

* `QuantisationTheory.BVBFV.productTerm`: the term of the product.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationIntegrable_integrand`: integrability is automatic.
* `QuantisationTheory.BVBFV.exists_value_productTerm`: the value of the product.
* `QuantisationTheory.BVBFV.isLogSum_block_mul`: products of regular functionals.
* `QuantisationTheory.BVBFV.isLogSum_twist`: the parity of the parameters keeps regularity.
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- Integers of the same parity give the same sign. -/
theorem negOnePow_eq_of_cast {a b : ℤ} (h : (a : ZMod 2) = b) : a.negOnePow = b.negOnePow := by
  rw [Int.negOnePow_eq_iff, even_iff_two_dvd]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 2).1 (by simp [h])

/-- A constant function is a form with logarithmic corners. -/
theorem isLogForm_const (z : ℝ) :
    IsLogForm (N := N) fun _ : Fin m → N => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (Fin m → EuclideanSpace ℝ (Fin n)) (Fin 0) z := by
  refine ⟨fun c => (contDiffOn_const (c := ContinuousAlternatingMap.constOfIsEmpty ℝ
      (Fin m → EuclideanSpace ℝ (Fin n)) (Fin 0) z)).congr fun u _ =>
        ContinuousAlternatingMap.ext fun _ => rfl, fun D ε _ _ _ => ?_⟩
  refine ⟨1, fun _ => 0, fun _ _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) z,
    fun _ => contDiff_const, fun y _ w => ?_⟩
  rw [Fin.sum_univ_one, show logarithmicMonomial (ε ∘ y) 0 = 1 from
    Finset.prod_eq_one fun _ _ => pow_zero _, one_mul]
  rfl

/-- The products of a list of forms with logarithmic corners have them. -/
theorem isLogForm_wedgeForm
    (L : List (Σ d : ℕ, (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ))
    (hL : ∀ f ∈ L, IsLogForm f.2) (M : ℕ) :
    IsLogForm fun y => wedgeForm M (L.map fun f =>
      (⟨f.1, f.2 y⟩ : HomForm (Fin m → EuclideanSpace ℝ (Fin n)))) := by
  induction L generalizing M with
  | nil =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · convert isLogForm_const (n := n) (N := N) (m := m) 1 using 1
      ext y v
      rw [List.map_nil, wedgeForm_apply]
      rfl
    · convert isLogForm_zero (n := n) (N := N) (m := m) (q := M) using 1
      funext y
      ext v
      rw [List.map_nil, wedgeForm_apply, wedgeValue_of_degreeSum_ne (by simp [degreeSum]; omega)]
      rfl
  | cons f L ih =>
    let d := (L.map fun g => g.1).sum
    have hd : ∀ y, degreeSum (L.map fun g => (⟨g.1, g.2 y⟩ :
        HomForm (Fin m → EuclideanSpace ℝ (Fin n)))) = d := fun y =>
      degreeSum_map_mk L (fun g => g.1) fun g => g.2 y
    by_cases hM : f.1 + d = M
    · subst hM
      convert (hL f List.mem_cons_self).wedge (ih (fun g hg => hL g (List.mem_cons_of_mem _ hg)) d)
        using 1
      funext y
      ext v
      rw [List.map_cons, wedgeForm_apply]
      exact wedgeValue_cons_wedgeForm ⟨f.1, f.2 y⟩ _ (hd y) rfl v
    · convert isLogForm_zero (n := n) (N := N) (m := m) (q := M) using 1
      funext y
      ext v
      rw [List.map_cons, wedgeForm_apply, wedgeValue_of_degreeSum_ne (by
        simpa [degreeSum, hd] using hM)]
      rfl

variable [T2Space N] [CompactSpace N] {k k₁ k₂ : ℕ} {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **The integrand of a term with logarithmic corners is integrable for all fields.** -/
theorem isConfigurationIntegrable_integrand {t : CornerTerm n N k}
    (ht : IsLogForm t.kernel) (c : Fin k → FieldKind ι) (β : ∀ a, KindForms n N aPart (c a)) :
    IsConfigurationIntegrable (emptyOrientation n) oN (t.integrand c β) := by
  let L : List (Σ d : ℕ, (Fin t.points → N) →
      (Fin t.points → EuclideanSpace ℝ (Fin n)) [⋀^Fin d]→L[ℝ] ℝ) :=
    ⟨t.degree, t.kernel⟩ :: List.ofFn fun a => ⟨(c a).2.2, pointForm (t.place a) (β a).1⟩
  have hL : ∀ f ∈ L, IsLogForm f.2 := by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ht
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
      exact isLogForm_pointForm _ (β a).2.1
  have h := isConfigurationIntegrable_of_isLogForm oN
    (isLogForm_wedgeForm L hL (0 * (n + 1) + t.points * n))
  convert h using 1
  funext x y w
  simp only [wedgeForm_apply, L, List.map_cons, List.map_ofFn, Function.comp_def]
  rfl

/-- The integrand of a term is a form of top degree. -/
theorem isTopForm_integrand (t : CornerTerm n N k) (c : Fin k → FieldKind ι)
    (β : ∀ a, KindForms n N aPart (c a)) : IsTopForm (n := n) (t.integrand c β) :=
  Supplements.isTopForm_wedgeValue_snd _

/-- A term gives nothing unless the degrees add up to the dimension of the configurations. -/
theorem value_eq_zero_of_degree_ne (t : CornerTerm n N k) (c : Fin k → WordKind ι)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a)))
    (h : t.degree + ∑ a, q a ≠ t.points * n) : t.value oN c q β = 0 := by
  have h0 : t.integrand (fun a => (c a).inDegree (q a)) β = 0 := by
    funext x y w
    simp only [CornerTerm.integrand]
    rw [wedgeValue_of_degreeSum_ne]
    · simp
    · rw [degreeSum, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
      simpa using h
  rw [CornerTerm.value, h0]
  simp [configurationIntegral, configurationIntegrand]

/-- **The parity of the parameters times a regular functional is regular.** -/
theorem isLogSum_twist {c : Fin k → WordKind ι} {Φ : FieldFunction n N aPart c}
    (hΦ : IsLogSum oN c Φ) :
    IsLogSum oN c fun q β =>
      (((∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ))).negOnePow : ℤˣ) : ℤ) *
        Φ q β := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  let C : CornerTerm n N k → ℤ := fun t =>
    (∑ a, compositeDegree n (c a).1 (c a).2.1.length) - ((t.points * n : ℕ) - (t.degree : ℤ))
  refine ⟨ts.map fun t => { t with weight := (((C t).negOnePow : ℤˣ) : ℤ) * t.weight },
    fun u hu => ?_, fun q β => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    exact hts t ht
  · simp only [hv]
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply]
    by_cases h : t.degree + ∑ a, q a = t.points * n
    · have hC : C t = ∑ a, (compositeDegree n (c a).1 (c a).2.1.length - (q a : ℤ)) := by
        simp only [C, Finset.sum_sub_distrib, ← h]
        push_cast
        ring
      simp only [CornerTerm.value, mul_assoc, hC]
      rfl
    · rw [value_eq_zero_of_degree_ne t c q β h, mul_zero]
      exact (value_eq_zero_of_degree_ne
        { t with weight := (((C t).negOnePow : ℤˣ) : ℤ) * t.weight } c q β h).symm

/-- The number of exchanges, weighted by `u` and `v`, of the interleaving `σ`. -/
def crossExponent {R : Type*} [CommRing R] (σ : Fin k₁ ⊕ Fin k₂ ≃ Fin k) (u : Fin k₁ → R)
    (v : Fin k₂ → R) : R :=
  ∑ x, ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then u x * v y else 0

/-- **The term of a product of two terms**, with their fields interleaved by `σ`. -/
def productTerm (σ : Fin k₁ ⊕ Fin k₂ ≃ Fin k) (t₁ : CornerTerm n N k₁)
    (t₂ : CornerTerm n N k₂) (z : ℂ) : CornerTerm n N k where
  weight := z
  points := t₁.points + t₂.points
  place a := Sum.elim (Fin.castAdd _ ∘ t₁.place) (Fin.natAdd _ ∘ t₂.place) (σ.symm a)
  surjective_place v := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) v
    · obtain ⟨x, rfl⟩ := t₁.surjective_place i
      exact ⟨σ (Sum.inl x), by simp⟩
    · obtain ⟨x, rfl⟩ := t₂.surjective_place i
      exact ⟨σ (Sum.inr x), by simp⟩
  degree := t₁.degree + t₂.degree
  kernel y := Manifold.wedgeAt (pointsPullback (Fin.castAdd t₂.points) t₁.kernel y)
    (pointsPullback (Fin.natAdd t₁.points) t₂.kernel y)

omit [T2Space N] [CompactSpace N] in
/-- The kernel of a product has logarithmic corners. -/
theorem isLogForm_productTerm (σ : Fin k₁ ⊕ Fin k₂ ≃ Fin k) {t₁ : CornerTerm n N k₁}
    {t₂ : CornerTerm n N k₂} (z : ℂ) (h₁ : IsLogForm t₁.kernel) (h₂ : IsLogForm t₂.kernel) :
    IsLogForm (productTerm σ t₁ t₂ z).kernel :=
  (h₁.pointsPullback (Fin.castAdd_injective _ _)).wedge
    (h₂.pointsPullback (Fin.natAdd_injective _ _))

/-- **A product of two terms is one term**, with a weight independent of the form degrees. -/
theorem exists_value_productTerm (hn : 1 ≤ n) (σ : Fin k₁ ⊕ Fin k₂ ≃ Fin k)
    (hl : StrictMono fun x => σ (Sum.inl x)) (hr : StrictMono fun y => σ (Sum.inr y))
    (t₁ : CornerTerm n N k₁) (t₂ : CornerTerm n N k₂) (c : Fin k → WordKind ι) :
    ∃ z : ℂ, ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      ((((crossExponent σ
          (fun x => compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
            (q (σ (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length -
            (q (σ (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        (t₁.value oN (fun x => c (σ (Sum.inl x))) (fun x => q (σ (Sum.inl x)))
            (fun x => β (σ (Sum.inl x))) *
          t₂.value oN (fun y => c (σ (Sum.inr y))) (fun y => q (σ (Sum.inr y)))
            (fun y => β (σ (Sum.inr y)))) =
        (productTerm σ t₁ t₂ z).value oN c q β := by
  have hframe := wedgeValue_frame (n := n) (a := t₁.points) (b := t₂.points) (N := N)
  let d : Fin k → ℤ := fun a => compositeDegree n (c a).1 (c a).2.1.length
  let A₁ : ℤ := (t₁.points * n + t₁.degree : ℕ)
  let A₂ : ℤ := (t₂.points * n + t₂.degree : ℕ)
  let C : ℤ := crossExponent σ (fun x => d (σ (Sum.inl x))) (fun y => d (σ (Sum.inr y))) +
    ((∑ x, d (σ (Sum.inl x))) + A₁) * A₂ + t₂.degree * A₁
  refine ⟨t₁.weight * t₂.weight * ((C.negOnePow : ℤˣ) : ℤ), fun q β => ?_⟩
  generalize hz : t₁.weight * t₂.weight * ((C.negOnePow : ℤˣ) : ℤ) = z
  let q₁ : Fin k₁ → ℕ := fun x => q (σ (Sum.inl x))
  let q₂ : Fin k₂ → ℕ := fun y => q (σ (Sum.inr y))
  let X : ℤ := ∑ x, (q₁ x : ℤ) * ((t₂.degree : ℤ) +
    ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then (q₂ y : ℤ) else 0)
  let P : (Fin (t₁.points + t₂.points) → EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (Fin t₁.points → EuclideanSpace ℝ (Fin n)) × (Fin t₂.points → EuclideanSpace ℝ (Fin n)) :=
    (ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (Fin.castAdd t₂.points v)).prod
      (ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (Fin.natAdd t₁.points v))
  let LA : (Fin t₁.points → N) → List (HomForm (Fin t₁.points → EuclideanSpace ℝ (Fin n))) :=
    fun y => ⟨t₁.degree, t₁.kernel y⟩ :: List.ofFn fun x => ⟨q₁ x,
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q₁ x)]→L[ℝ] ℝ from
        (β (σ (Sum.inl x))).1 (y (t₁.place x))).compContinuousLinearMap
          (ContinuousLinearMap.proj (t₁.place x))⟩
  let LB : (Fin t₂.points → N) → List (HomForm (Fin t₂.points → EuclideanSpace ℝ (Fin n))) :=
    fun y => ⟨t₂.degree, t₂.kernel y⟩ :: List.ofFn fun x => ⟨q₂ x,
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q₂ x)]→L[ℝ] ℝ from
        (β (σ (Sum.inr x))).1 (y (t₂.place x))).compContinuousLinearMap
          (ContinuousLinearMap.proj (t₂.place x))⟩
  have hdA : ∀ y, degreeSum (LA y) = t₁.degree + ∑ x, q₁ x := fun y => by
    simp only [LA, degreeSum, List.ofFn_eq_map]
    rw [degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
  have hdB : ∀ y, degreeSum (LB y) = t₂.degree + ∑ x, q₂ x := fun y => by
    simp only [LB, degreeSum, List.ofFn_eq_map]
    rw [degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
  -- the integrand of the product term on a frame
  have hint : ∀ (cc x : Fin 0 → Empty) (e y : Fin (t₁.points + t₂.points) → N),
      (productTerm σ t₁ t₂ z).integrand (fun a => (c a).inDegree (q a)) β x y (configurationFrame (n := n) cc x e y) =
      ((signValue X.negOnePow * wedgeValue
        ((LA fun v => y (Fin.castAdd _ v)).map (fun a => (⟨a.1, a.2.compContinuousLinearMap
            (ContinuousLinearMap.fst ℝ _ _)⟩ : HomForm
              ((Fin t₁.points → EuclideanSpace ℝ (Fin n)) ×
                (Fin t₂.points → EuclideanSpace ℝ (Fin n))))) ++
          (LB fun v => y (Fin.natAdd _ v)).map fun a => (⟨a.1, a.2.compContinuousLinearMap
            (ContinuousLinearMap.snd ℝ _ _)⟩ : HomForm
              ((Fin t₁.points → EuclideanSpace ℝ (Fin n)) ×
                (Fin t₂.points → EuclideanSpace ℝ (Fin n)))))
        (Fin.append
          (fun i => ((configurationFrame (n := n) cc x (fun v => e (Fin.castAdd _ v))
            (fun v => y (Fin.castAdd _ v)) i).2, (0 : Fin t₂.points → EuclideanSpace ℝ (Fin n))))
          fun i => ((0 : Fin t₁.points → EuclideanSpace ℝ (Fin n)),
            (configurationFrame (n := n) cc x (fun v => e (Fin.natAdd _ v))
              (fun v => y (Fin.natAdd _ v)) i).2)) : ℝ) : ℂ) := by
    intro cc x e y
    refine congrArg Complex.ofReal ?_
    refine (wedgeValue_wedgeAt_cons
      (⟨t₁.degree, pointsPullback (Fin.castAdd t₂.points) t₁.kernel y⟩ :
        HomForm (Fin (t₁.points + t₂.points) → EuclideanSpace ℝ (Fin n)))
      ⟨t₂.degree, pointsPullback (Fin.natAdd t₁.points) t₂.kernel y⟩ _ _).trans ?_
    refine (wedgeValue_two_fronts σ hl hr _ _ (fun a => (⟨q a,
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a)]→L[ℝ] ℝ from
        (β a).1 (y ((productTerm σ t₁ t₂ z).place a))).compContinuousLinearMap
          (ContinuousLinearMap.proj ((productTerm σ t₁ t₂ z).place a))⟩ :
      HomForm (Fin (t₁.points + t₂.points) → EuclideanSpace ℝ (Fin n)))) _).trans ?_
    refine congrArg (signValue X.negOnePow * ·) ?_
    rw [← hframe]
    refine Eq.trans ?_ (wedgeValue_map_comp _ P _)
    refine congrArg (fun l => wedgeValue l _) ?_
    simp only [LA, LB, productTerm, List.map_append, List.map_cons, List.map_ofFn,
      Function.comp_def, q₁, q₂]
    refine congrArg₂ (· ++ ·)
      (congrArg₂ List.cons rfl (congrArg List.ofFn (funext fun x => ?_)))
      (congrArg₂ List.cons rfl (congrArg List.ofFn (funext fun x => ?_)))
    · rw [Equiv.symm_apply_apply]
      rfl
    · rw [Equiv.symm_apply_apply]
      rfl
  by_cases hbal : (t₁.degree + ∑ x, q₁ x = t₁.points * n) ∧
    (t₂.degree + ∑ y, q₂ y = t₂.points * n)
  swap
  · have hlhs : t₁.value oN (fun x => c (σ (Sum.inl x))) q₁ (fun x => β (σ (Sum.inl x))) *
        t₂.value oN (fun y => c (σ (Sum.inr y))) q₂ (fun y => β (σ (Sum.inr y))) = 0 := by
      rcases not_and_or.1 hbal with h | h
      · rw [value_eq_zero_of_degree_ne t₁ _ _ _ h, zero_mul]
      · rw [value_eq_zero_of_degree_ne t₂ _ _ _ h, mul_zero]
    rw [hlhs, mul_zero]
    refine Eq.symm ?_
    by_cases htot : (productTerm σ t₁ t₂ z).degree + ∑ a, q a = (productTerm σ t₁ t₂ z).points * n
    swap
    · exact value_eq_zero_of_degree_ne (productTerm σ t₁ t₂ z) c q β htot
    have hz : configurationIntegral (emptyOrientation n) oN
        ((productTerm σ t₁ t₂ z).integrand (fun a => (c a).inDegree (q a)) β) = 0 := by
      refine (configurationIntegral_block hn oN finSumFinEquiv 0 (isTopForm_integrand _ _ _)
        Supplements.isTopForm_zero Supplements.isTopForm_zero fun cc x e y => ?_).trans
          (zero_mul _)
      refine (hint cc x e y).trans ?_
      rw [wedgeValue_fst_snd_eq_zero, mul_zero, Complex.ofReal_zero, zero_mul]
      have hsum : ∑ a, q a = (∑ x, q₁ x) + ∑ y, q₂ y := by
        rw [← σ.sum_comp, Fintype.sum_sum_type]
      simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdA, hdB]
      have h' : t₁.degree + t₂.degree + ∑ a, q a = (t₁.points + t₂.points) * n := htot
      rw [hsum, add_mul] at h'
      omega
    rw [CornerTerm.value, hz, mul_zero]
  obtain ⟨h₁, h₂⟩ := hbal
  have hI : configurationIntegral (emptyOrientation n) oN
      ((productTerm σ t₁ t₂ z).integrand (fun a => (c a).inDegree (q a)) β) = ((signValue X.negOnePow : ℝ) : ℂ) *
      (configurationIntegral (emptyOrientation n) oN
          (t₁.integrand (fun x => (c (σ (Sum.inl x))).inDegree (q₁ x)) fun x => β (σ (Sum.inl x))) *
        configurationIntegral (emptyOrientation n) oN
          (t₂.integrand (fun y => (c (σ (Sum.inr y))).inDegree (q₂ y))
            fun y => β (σ (Sum.inr y)))) := by
    refine configurationIntegral_block hn oN finSumFinEquiv _ (isTopForm_integrand _ _ _)
      (isTopForm_integrand _ _ _) (isTopForm_integrand _ _ _) fun cc x e y => ?_
    refine (hint cc x e y).trans ?_
    rw [wedgeValue_fst_snd _ _ (by rw [hdA, h₁, zero_mul, zero_add])
      (by rw [hdB, h₂, zero_mul, zero_add])]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Complex.ofReal_mul]
    rfl
  -- the signs
  have hE : ∀ {j : ℕ} (u : CornerTerm n N j) (w : Fin j → WordKind ι) (r : Fin j → ℕ),
      u.degree + ∑ a, r a = u.points * n → ((u.parameterExponent w r : ℤ) : ZMod 2) =
        ∑ a, (((compositeDegree n (w a).1 (w a).2.1.length : ℤ) : ZMod 2) + r a) *
          ∑ b, if a ≤ b then (r b : ZMod 2) else 0 := by
    intro j u w r hu
    simp only [CornerTerm.parameterExponent, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [CharTwo.sub_eq_add]
    refine congrArg _ ?_
    have hu' : (u.degree : ZMod 2) + ∑ b, (r b : ZMod 2) = (u.points : ZMod 2) * n := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) hu
    rw [← hu']
    have h2 : ∀ z : ZMod 2, z + z = 0 := CharTwo.add_self_eq_zero
    calc _ = (u.degree : ZMod 2) + u.degree +
          ((∑ b, (r b : ZMod 2)) + ∑ b, if b < a then (r b : ZMod 2) else 0) := by ring
      _ = _ := by
        rw [h2, zero_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b < a
        · simp [hb, not_le.2 hb, h2]
        · simp [hb, not_lt.1 hb]
  have hpar : C.negOnePow * ((productTerm σ t₁ t₂ z).parameterExponent c q).negOnePow * X.negOnePow =
      (crossExponent σ (fun x => d (σ (Sum.inl x)) - (q₁ x : ℤ))
          fun y => d (σ (Sum.inr y)) - (q₂ y : ℤ)).negOnePow *
        (t₁.parameterExponent (fun x => c (σ (Sum.inl x))) q₁).negOnePow *
        (t₂.parameterExponent (fun y => c (σ (Sum.inr y))) q₂).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
    refine negOnePow_eq_of_cast ?_
    have h : (productTerm σ t₁ t₂ z).degree + ∑ a, q a = (productTerm σ t₁ t₂ z).points * n := by
      show t₁.degree + t₂.degree + ∑ a, q a = (t₁.points + t₂.points) * n
      rw [← σ.sum_comp, Fintype.sum_sum_type, add_mul, ← h₁, ← h₂]
      simp only [q₁, q₂]
      ring
    have e₁ : (A₁ : ZMod 2) = ∑ x, (q₁ x : ZMod 2) := by
      have : (t₁.degree : ZMod 2) + ∑ x, (q₁ x : ZMod 2) = (t₁.points : ZMod 2) * n := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) h₁
      simp only [A₁]
      push_cast
      rw [← this]
      linear_combination CharTwo.add_self_eq_zero (t₁.degree : ZMod 2)
    have e₂ : (A₂ : ZMod 2) = ∑ y, (q₂ y : ZMod 2) := by
      have : (t₂.degree : ZMod 2) + ∑ y, (q₂ y : ZMod 2) = (t₂.points : ZMod 2) * n := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) h₂
      simp only [A₂]
      push_cast
      rw [← this]
      linear_combination CharTwo.add_self_eq_zero (t₂.degree : ZMod 2)
    have hlr : ∀ x y, (σ (Sum.inl x) ≤ σ (Sum.inr y)) ↔ ¬ σ (Sum.inr y) < σ (Sum.inl x) :=
      fun x y => not_lt.symm
    have hrl : ∀ x y, (σ (Sum.inr y) ≤ σ (Sum.inl x)) ↔ σ (Sum.inr y) < σ (Sum.inl x) :=
      fun x y => ⟨fun h => h.lt_of_ne fun h' => by simpa using σ.injective h', le_of_lt⟩
    simp only [Int.cast_add, hE (productTerm σ t₁ t₂ z) c q h, hE t₁ _ q₁ h₁, hE t₂ _ q₂ h₂]
    rw [← σ.sum_comp]
    simp only [Fintype.sum_sum_type, ← σ.sum_comp (fun b => if _ ≤ b then (q b : ZMod 2) else 0),
      hl.le_iff_le, hr.le_iff_le, hlr, hrl]
    simp only [C, X, crossExponent]
    push_cast
    simp only [e₁, e₂, CharTwo.sub_eq_add, mul_add, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (γ := Fin k₂)]
    simp only [q₁, q₂, d]
    have key : ∀ (p : Prop) [Decidable p] (a b u v : ZMod 2),
        (if p then a * b else 0) + (a * v + u * v) + (a + u) * (if ¬p then v else 0) +
          (b + v) * (if p then u else 0) + u * (if p then v else 0) =
        (if p then (a + u) * (b + v) else 0) := by
      intro p _ a b u v
      by_cases hp : p <;> simp only [hp, if_true, if_false, not_true, not_false_iff] <;>
        revert a b u v <;> decide
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k₁))) rfl fun x _ =>
      Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k₂))) rfl fun y _ =>
        key (σ (Sum.inr y) < σ (Sum.inl x))
          (compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length : ZMod 2)
          (compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length : ZMod 2)
          (q (σ (Sum.inl x))) (q (σ (Sum.inr y)))
    simp only [mul_add, add_mul, mul_ite, mul_zero, Finset.sum_add_distrib, ite_add_zero] at hs ⊢
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin k₂)))
      (t := (Finset.univ : Finset (Fin k₁)))] at hs ⊢
    simp only [mul_comm (t₂.degree : ZMod 2)]
    linear_combination hs + CharTwo.add_self_eq_zero
      (∑ x, (q (σ (Sum.inl x)) : ZMod 2) * (t₂.degree : ZMod 2))
  simp only [CornerTerm.value, hI]
  rw [show (productTerm σ t₁ t₂ z).weight = z from rfl]
  set E := (productTerm σ t₁ t₂ z).parameterExponent c q
  subst hz
  have hpar' := congrArg (fun u : ℤˣ => (((u : ℤ)) : ℂ)) hpar
  simp only [Units.val_mul, Int.cast_mul] at hpar'
  simp only [signValue, Complex.ofReal_intCast]
  linear_combination
    (t₁.weight * t₂.weight * configurationIntegral (emptyOrientation n) oN
      (t₁.integrand (fun x => (c (σ (Sum.inl x))).inDegree (q₁ x)) fun x => β (σ (Sum.inl x))) *
      configurationIntegral (emptyOrientation n) oN
      (t₂.integrand (fun y => (c (σ (Sum.inr y))).inDegree (q₂ y)) fun y => β (σ (Sum.inr y)))) *
    -hpar'

/-- **Products of regular functionals of interleaved fields are regular.** -/
theorem isLogSum_block_mul (hn : 1 ≤ n) (σ : Fin k₁ ⊕ Fin k₂ ≃ Fin k)
    (hl : StrictMono fun x => σ (Sum.inl x)) (hr : StrictMono fun y => σ (Sum.inr y))
    (c : Fin k → WordKind ι) {Φ : FieldFunction n N aPart fun x => c (σ (Sum.inl x))}
    {Ψ : FieldFunction n N aPart fun y => c (σ (Sum.inr y))}
    (hΦ : IsLogSum oN _ Φ) (hΨ : IsLogSum oN _ Ψ) :
    IsLogSum oN c fun q β =>
      ((((crossExponent σ
          (fun x => compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
            (q (σ (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length -
            (q (σ (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        (Φ (fun x => q (σ (Sum.inl x))) (fun x => β (σ (Sum.inl x))) *
          Ψ (fun y => q (σ (Sum.inr y))) fun y => β (σ (Sum.inr y))) := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  obtain ⟨us, hus, hw⟩ := hΨ
  choose z hz using fun p : CornerTerm n N k₁ × CornerTerm n N k₂ =>
    exists_value_productTerm (oN := oN) (aPart := aPart) hn σ hl hr p.1 p.2 c
  refine ⟨(ts.product us).map fun p => productTerm σ p.1 p.2 (z p), fun t ht => ?_, fun q β => ?_⟩
  · obtain ⟨⟨t₁, t₂⟩, hp, rfl⟩ := List.mem_map.1 ht
    obtain ⟨hp₁, hp₂⟩ := List.mem_product.1 hp
    have h := isLogForm_productTerm σ (z (t₁, t₂)) (isLogForm_kernel (hts _ hp₁).1 (hts _ hp₁).2.1)
      (isLogForm_kernel (hus _ hp₂).1 (hus _ hp₂).2.1)
    exact ⟨h.1, h.2, fun q β => isConfigurationIntegrable_integrand h _ β⟩
  · simp only [hv, hw]
    rw [List.map_map, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
    simp only [← List.sum_map_mul_left, Function.comp_def, ← hz]
    clear hts hv
    induction ts with
    | nil => simp [List.product]
    | cons t ts ih =>
      simp only [List.product, List.flatMap_cons, List.map_append, List.map_map, List.sum_append,
        List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
      rw [ih]

end QuantisationTheory.BVBFV

end
