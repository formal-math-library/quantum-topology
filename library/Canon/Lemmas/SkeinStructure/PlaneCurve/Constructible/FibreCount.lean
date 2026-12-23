/-
Euler characteristics of finite families of roots.
-/
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ChiProduct
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexAlgebraic
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.RootOrder
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted

/-!
# The Euler characteristic of a family of common roots

Over a constructible set of real parameters on which a monic polynomial and finitely many others
have `k` common roots everywhere, the common roots have `k` times the Euler characteristic of the
set: on each piece on which also the roots and the sums of roots and conjugate roots keep their
number the family is a product, and differences of algebraic sets that are homeomorphic have one
Euler characteristic.

## Main definitions

* `SkeinStructure.Constructible.rootFamily`: the common roots over a set of parameters.

## Main results

* `SkeinStructure.Constructible.chi_rootFamily`.
-/

open Set Polynomial Topology AlgebraicTopology

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type}

/-- The polynomial in one variable at real parameters. -/
def atPoint (P : (MvPolynomial σ ℂ)[X]) (x : σ → ℝ) : ℂ[X] :=
  P.map (MvPolynomial.eval fun i => (x i : ℂ))

/-- The coefficients at real parameters depend continuously on them. -/
theorem continuous_coeff_atPoint (P : (MvPolynomial σ ℂ)[X]) (k : ℕ) :
    Continuous fun x : σ → ℝ => (atPoint P x).coeff k := by
  simp only [atPoint, coeff_map]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

/-- The common roots of `P` and the members of `F` over `X`, in real coordinates. -/
def rootFamily (P : (MvPolynomial σ ℂ)[X]) (F : Finset (MvPolynomial σ ℂ)[X])
    (X : Set (σ → ℝ)) : Set (σ ⊕ (Unit × Bool) → ℝ) :=
  {z | z ∘ Sum.inl ∈ X ∧ complexCoord (z ∘ Sum.inr) () ∈
    commonRoots (atPoint P (z ∘ Sum.inl)) (F.image fun q => atPoint q (z ∘ Sum.inl))}

variable {P : (MvPolynomial σ ℂ)[X]} {F : Finset (MvPolynomial σ ℂ)[X]}

/-- The equation of a root in the coordinates of parameters and root. -/
def rootEquation (q : (MvPolynomial σ ℂ)[X]) : MvPolynomial (σ ⊕ (Unit × Bool)) ℂ :=
  q.eval₂ (MvPolynomial.rename Sum.inl).toRingHom
    (MvPolynomial.X (Sum.inr ((), false)) +
      MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr ((), true)))

/-- The equation of a root vanishes exactly at the roots. -/
theorem eval_rootEquation (q : (MvPolynomial σ ℂ)[X]) (z : σ ⊕ (Unit × Bool) → ℝ) :
    MvPolynomial.eval (fun t => (z t : ℂ)) (rootEquation q) =
      (atPoint q (z ∘ Sum.inl)).eval (complexCoord (z ∘ Sum.inr) ()) := by
  rw [rootEquation, Polynomial.hom_eval₂, atPoint, Polynomial.eval_map]
  congr 1
  · refine RingHom.ext fun p => ?_
    simp [MvPolynomial.eval_rename, Function.comp_def]
  · simp [complexCoord, Complex.ext_iff]

/-- The common roots over an algebraic set form an algebraic set. -/
theorem isAlgebraic_rootFamily (P : (MvPolynomial σ ℂ)[X]) (F : Finset (MvPolynomial σ ℂ)[X])
    {A : Set (σ → ℝ)} (hA : IsAlgebraic A) : IsAlgebraic (rootFamily P F A) := by
  classical
  have h := (hA.preimage_coordMap (Sum.inl : σ → σ ⊕ (Unit × Bool))).inter
    (isAlgebraic_setOf_eval_eq_zero ((insert P F).image rootEquation))
  convert h using 1
  ext z
  simp [rootFamily, commonRoots, eval_rootEquation, IsRoot.def]

/-- The common roots over a constructible set form a constructible set. -/
theorem isConstructible_rootFamily (P : (MvPolynomial σ ℂ)[X])
    (F : Finset (MvPolynomial σ ℂ)[X]) {X : Set (σ → ℝ)} (hX : IsConstructible X) :
    IsConstructible (rootFamily P F X) := by
  have h := (hX.preimage_coordMap (Sum.inl : σ → σ ⊕ (Unit × Bool))).inter
    (isAlgebraic_rootFamily P F isAlgebraic_univ).isConstructible
  convert h using 1
  ext z
  simp [rootFamily]

/-- The first `k` natural numbers as points of the line. -/
def pointSet (k : ℕ) : Set (Unit → ℝ) :=
  ⋃ i ∈ Finset.range k, {fun _ => (i : ℝ)}

/-- The first `k` natural numbers form an algebraic set of Euler characteristic `k`. -/
theorem chi_pointSet (k : ℕ) : IsAlgebraic (pointSet k) ∧ chi (pointSet k) = k := by
  constructor
  · rw [pointSet]
    induction Finset.range k using Finset.induction_on with
    | empty => simpa using isAlgebraic_empty
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (isAlgebraic_singleton _).union ih
  · rw [pointSet, chi_iUnion_finset _ (fun i _ => (isAlgebraic_singleton _).isConstructible)]
    · simp [chi_singleton]
    · intro i _ j _ hij
      refine disjoint_left.2 fun x hx hx' => hij ?_
      rw [mem_singleton_iff] at hx hx'
      exact Nat.cast_injective (congrFun (hx.symm.trans hx') ())

/-- The first `k` natural numbers as a discrete space. -/
theorem exists_homeomorph_pointSet (k : ℕ) : Nonempty (Fin k ≃ₜ pointSet k) := by
  let f : Fin k → pointSet k := fun i =>
    ⟨fun _ => (i : ℝ), mem_iUnion₂.2 ⟨i, Finset.mem_range.2 i.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => Fin.ext (Nat.cast_injective (congrFun (congrArg Subtype.val h) ())),
      fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_iUnion₂.1 hx
    exact ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩
  have : Finite (pointSet k) := Finite.of_surjective f hf.2
  exact ⟨⟨Equiv.ofBijective f hf, continuous_of_discreteTopology, continuous_of_discreteTopology⟩⟩

variable [Fintype σ]

omit [Fintype σ] in
/-- The coordinates of a point of a subspace at given indices are continuous. -/
theorem continuous_val_comp {α β : Type} {S : Set (α → ℝ)} (s : β → α) :
    Continuous fun z : S => z.1 ∘ s :=
  (continuous_pi fun t => continuous_apply (s t)).comp continuous_subtype_val

omit [Fintype σ] in
/-- The common roots over `X` are the pairs of a parameter and a root. -/
theorem nonempty_homeomorph_rootFamily (P : (MvPolynomial σ ℂ)[X])
    (F : Finset (MvPolynomial σ ℂ)[X]) (X : Set (σ → ℝ)) :
    Nonempty (↥(rootFamily P F X) ≃ₜ {y : ↥X × ℂ |
      y.2 ∈ commonRoots (atPoint P y.1.1) (F.image fun q => atPoint q y.1.1)}) :=
  ⟨
    { toFun := fun z => ⟨(⟨z.1 ∘ Sum.inl, z.2.1⟩, complexCoord (z.1 ∘ Sum.inr) ()), z.2.2⟩
      invFun := fun y => ⟨Sum.elim y.1.1.1 (realCoord fun _ => y.1.2), by
        refine ⟨by simp, ?_⟩
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, complexCoord_realCoord]
        exact y.2⟩
      left_inv := fun z => Subtype.ext (funext fun t => by
        rcases t with t | t
        · rfl
        · exact congrFun (realCoord_complexCoord (z.1 ∘ Sum.inr)) t)
      right_inv := fun y => Subtype.ext (Prod.ext (Subtype.ext rfl) (by simp))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · exact Continuous.subtype_mk (continuous_val_comp Sum.inl) _
        · exact (continuous_apply ()).comp (continuous_complexCoord.comp
            (continuous_pi fun t => (continuous_apply (Sum.inr t)).comp continuous_subtype_val))
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun t => ?_) _
        rcases t with t | t
        · exact (continuous_apply t).comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val))
        · exact (continuous_apply t).comp (continuous_realCoord.comp
            (continuous_pi fun _ => continuous_snd.comp continuous_subtype_val)) }⟩

omit [Fintype σ] in
/-- A product of sets of coordinates is the product of the spaces. -/
theorem nonempty_homeomorph_coordProd {τ : Type} (S : Set (σ → ℝ)) (K : Set (τ → ℝ)) :
    Nonempty (↥(coordProd S K) ≃ₜ ↥S × K) :=
  ⟨
    { toFun := fun z => (⟨z.1 ∘ Sum.inl, z.2.1⟩, ⟨z.1 ∘ Sum.inr, z.2.2⟩)
      invFun := fun y => ⟨Sum.elim y.1.1 y.2.1, ⟨by simp, by simp⟩⟩
      left_inv := fun z => Subtype.ext (funext fun t => by rcases t with t | t <;> rfl)
      right_inv := fun y => rfl
      continuous_toFun := Continuous.prodMk (Continuous.subtype_mk (continuous_val_comp Sum.inl) _)
        (Continuous.subtype_mk (continuous_val_comp Sum.inr) _)
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun t => by
        rcases t with t | t
        · exact (continuous_apply t).comp (continuous_subtype_val.comp continuous_fst)
        · exact (continuous_apply t).comp (continuous_subtype_val.comp continuous_snd)) _ }⟩

/-- Over a difference of algebraic sets on which the counts are constant the common roots have
`k` times its Euler characteristic. -/
theorem chi_rootFamily_diff (hP : P.Monic) {M : (MvPolynomial σ ℂ)[X]} (hM : M.Monic)
    (hMr : ∀ x : σ → ℝ, {u | (atPoint M x).IsRoot u} = conjugateSums (atPoint P x))
    {A B : Set (σ → ℝ)} (hA : IsAlgebraic A) (hB : IsAlgebraic B) {p q k : ℕ}
    (hp : ∀ x ∈ A \ B, {z | (atPoint P x).IsRoot z}.ncard = p)
    (hq : ∀ x ∈ A \ B, (conjugateSums (atPoint P x)).ncard = q)
    (hk : ∀ x ∈ A \ B, (commonRoots (atPoint P x) (F.image fun q => atPoint q x)).ncard = k) :
    chi (rootFamily P F (A \ B)) = k * chi (A \ B) := by
  classical
  have hdiff : rootFamily P F (A \ B) = rootFamily P F A \ rootFamily P F B := by
    ext z
    simp only [rootFamily, mem_ofPred_eq, mem_sdiff]
    tauto
  obtain ⟨hK, hKk⟩ := chi_pointSet k
  have hprod : coordProd (A \ B) (pointSet k) =
      coordProd A (pointSet k) \ coordProd B (pointSet k) := by
    ext z
    simp only [coordProd, mem_ofPred_eq, mem_sdiff]
    tauto
  let E : Set (↥(A \ B) × ℂ) :=
    {y | y.2 ∈ commonRoots (atPoint P y.1.1) (F.image fun q => atPoint q y.1.1)}
  have hEc : IsClosed E := by
    have hEeq : E = ⋂ q ∈ insert P F, {y : ↥(A \ B) × ℂ | (atPoint q y.1.1).eval y.2 = 0} := by
      ext y
      simp [E, commonRoots, IsRoot.def]
    rw [hEeq]
    refine isClosed_biInter fun q _ => isClosed_eq ?_ continuous_const
    exact (RealAlgebraic.continuous_eval_prod (d := q.natDegree) (fun _ => natDegree_map_le)
      (continuous_coeff_atPoint q)).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hEk : ∀ x : ↥(A \ B), {z | (x, z) ∈ E}.ncard = k := fun x => by
    have hEx : {z | (x, z) ∈ E} = commonRoots (atPoint P x.1) (F.image fun q => atPoint q x.1) :=
      Set.ext fun z => Iff.rfl
    rw [hEx]
    exact hk _ x.2
  have hEroot : ∀ y ∈ E, (atPoint P y.1.1).IsRoot y.2 := fun y hy => hy.1
  obtain ⟨h⟩ := exists_homeomorph_prod_fin (X := ↥(A \ B)) (Q := fun s => atPoint P s)
    (M := fun s => atPoint M s) (fun s => hP.map _) (fun s => hP.natDegree_map _)
    (fun k => (continuous_coeff_atPoint P k).comp continuous_subtype_val) (fun s => hp _ s.2)
    (fun s => hM.map _) (fun s => hM.natDegree_map _)
    (fun k => (continuous_coeff_atPoint M k).comp continuous_subtype_val) (fun s => hMr s)
    (fun s => hq _ s.2) hEc hEroot hEk
  obtain ⟨e₁⟩ := nonempty_homeomorph_rootFamily P F (A \ B)
  obtain ⟨e₂⟩ := nonempty_homeomorph_coordProd (A \ B) (pointSet k)
  obtain ⟨c⟩ := exists_homeomorph_pointSet k
  have e := e₁.trans (h.trans (((Homeomorph.refl _).prodCongr c).trans e₂.symm))
  have h₁ := chi_diff_eq_onePoint (isAlgebraic_rootFamily P F hA) (isAlgebraic_rootFamily P F hB)
  have h₂ := chi_diff_eq_onePoint (hA.coordProd hK) (hB.coordProd hK)
  rw [← hdiff] at h₁
  rw [← hprod] at h₂
  rw [h₁, eulerCharacteristic_eq_of_homeomorph e.onePointCongr, ← h₂,
    chi_coordProd (hA.isConstructible.diff hB.isConstructible) hK.isConstructible, hKk, mul_comm]

/-- **Counting a finite family.** Over a constructible set on which `P` and the members of `F`
have `k` common roots everywhere these roots have `k` times its Euler characteristic. -/
theorem chi_rootFamily (hP : P.Monic) {X : Set (σ → ℝ)} (hX : IsConstructible X) {k : ℕ}
    (hk : ∀ x ∈ X, (commonRoots (atPoint P x) (F.image fun q => atPoint q x)).ncard = k) :
    chi (rootFamily P F X) = k * chi X := by
  classical
  obtain ⟨M, hM, hMr⟩ := exists_polynomial_conjugateSums hP
  obtain ⟨T₁, hT₁⟩ := exists_polynomials_card_roots hP
  obtain ⟨T₂, hT₂⟩ := exists_polynomials_card_roots hM
  set T := T₁ ∪ T₂
  set v : (σ → ℝ) → σ → ℂ := fun x j => (x j : ℂ)
  obtain ⟨J, hJ, hJd, rfl⟩ := hX.exists_locallyClosed_cover
  have hDc : ∀ D ∈ J, IsConstructible D := fun D hD => by
    obtain ⟨A, B, hA, hB, rfl⟩ := hJ D hD
    exact hA.isConstructible.diff hB.isConstructible
  have hsplit : rootFamily P F (⋃ D ∈ J, D) = ⋃ D ∈ J, rootFamily P F D := by
    ext z
    simp only [rootFamily, mem_ofPred_eq, mem_iUnion, exists_prop]
    tauto
  rw [hsplit, chi_iUnion_finset _ (fun D hD => isConstructible_rootFamily P F (hDc D hD))
      fun D hD D' hD' hne => disjoint_left.2 fun z hz hz' =>
        disjoint_left.1 (hJd hD hD' hne) hz.1 hz'.1,
    chi_iUnion_finset _ hDc hJd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hDk : ∀ x ∈ D, (commonRoots (atPoint P x) (F.image fun q => atPoint q x)).ncard = k :=
    fun x hx => hk x (mem_biUnion hD hx)
  obtain ⟨A, B, hA, hB, rfl⟩ := hJ D hD
  rw [chi_eq_sum_patternSet v T fun U hU =>
      (hDc _ hD).inter (isConstructible_patternSet hU),
    chi_eq_sum_patternSet (fun z (j : σ) => (z (Sum.inl j) : ℂ)) T fun U hU => ?_,
    Finset.mul_sum]
  swap
  · convert isConstructible_rootFamily P F ((hDc _ hD).inter (isConstructible_patternSet hU))
      using 1
    ext z
    simp only [rootFamily, mem_inter_iff, mem_ofPred_eq, patternSet, Function.comp_apply]
    tauto
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.mem_powerset] at hU
  have hset : rootFamily P F (A \ B) ∩ patternSet (fun z (j : σ) => (z (Sum.inl j) : ℂ)) T U =
      rootFamily P F ((A \ B) ∩ patternSet v T U) := by
    ext z
    simp only [rootFamily, mem_inter_iff, mem_ofPred_eq, patternSet, v, Function.comp_apply]
    tauto
  rw [hset]
  rcases ((A \ B) ∩ patternSet v T U).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he, show rootFamily P F ∅ = ∅ by ext z; simp [rootFamily], chi_empty, chi_empty,
      mul_zero]
  have hpiece : (A \ B) ∩ patternSet v T U =
      (A ∩ {x | ∀ t ∈ U, MvPolynomial.eval (v x) t = 0}) \
        (B ∪ {x | MvPolynomial.eval (v x) (∏ t ∈ T \ U, t) = 0}) := by
    rw [patternSet_eq_diff v hU]
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_union]
    tauto
  have hpat : ∀ x ∈ (A \ B) ∩ patternSet v T U,
      {z | (atPoint P x).IsRoot z}.ncard = {z | (atPoint P x₀).IsRoot z}.ncard ∧
        (conjugateSums (atPoint P x)).ncard = (conjugateSums (atPoint P x₀)).ncard := fun x hx => by
    have h := eval_eq_zero_iff_of_mem_patternSet hx.2 hx₀.2
    refine ⟨hT₁ _ _ fun t ht => h t (Finset.mem_union_left _ ht), ?_⟩
    rw [atPoint, atPoint, ← hMr, ← hMr]
    exact hT₂ _ _ fun t ht => h t (Finset.mem_union_right _ ht)
  have hkpiece : ∀ x ∈ (A \ B) ∩ patternSet v T U,
      (commonRoots (atPoint P x) (F.image fun q => atPoint q x)).ncard = k :=
    fun x hx => hDk x hx.1
  have hone : IsAlgebraic {x : σ → ℝ | MvPolynomial.eval (v x) (∏ t ∈ T \ U, t) = 0} := by
    simpa [v] using isAlgebraic_setOf_eval_eq_zero {∏ t ∈ T \ U, t}
  rw [hpiece] at hpat hkpiece ⊢
  exact chi_rootFamily_diff hP hM (fun x => hMr x) (hA.inter (isAlgebraic_setOf_eval_eq_zero U))
    (hB.union hone) (fun x hx => (hpat x hx).1) (fun x hx => (hpat x hx).2) hkpiece

end SkeinStructure.Constructible

end
