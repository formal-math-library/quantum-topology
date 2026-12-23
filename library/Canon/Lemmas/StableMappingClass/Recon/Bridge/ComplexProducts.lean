/-
Polynomials in rational classes of a group over the complex numbers.
-/
import Canon.Lemmas.StableMappingClass.Kappa.GradedCohomology
import Canon.Lemmas.StableMappingClass.Recon.Euler.ComplexPoint
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Bases of rational cohomology over the complex numbers

The complex class of a rational class respects products and the unit.  A finite family of rational
classes spanning the cohomology of a group in a degree has complex classes spanning the complex
cohomology: the coefficients of a complex class are its values on rational combinations of cycles
dual to a basis.  So if polynomials in rational classes give the rational cohomology of a degree
bijectively, those in their complex classes give the complex one.

## Main results

* `StableMappingClass.Recon.complexClass_trivialCup`, `StableMappingClass.Recon.complexClass_one`.
* `StableMappingClass.Recon.mem_span_complexClass`: spanning.
* `StableMappingClass.Recon.exists_monomial_eq_of`: maps respecting products on monomials.
* `StableMappingClass.Recon.bijective_evenEval_complexClass`: polynomials in the complex classes.
-/

open CategoryTheory DirectSum groupCohomology MvPolynomial
open StableMappingClass.Closing (TrivDeg bdry trivCx)

noncomputable section

namespace StableMappingClass.Recon

/-- **Maps respecting the unit and the products with even classes respect monomials**: two
evaluations of polynomials whose values at the variables of weight at most `K` correspond have
corresponding values at the monomials of weight at most `K`. -/
theorem exists_monomial_eq_of {σ : Type*} {wt : σ → ℕ} (hwt : ∀ i, Even (wt i)) {R R' : Type*}
    [CommSemiring R] [CommSemiring R'] {A B : ℕ → Type*} [∀ n, AddCommMonoid (A n)]
    [∀ n, AddCommMonoid (B n)] [DirectSum.GSemiring A] [DirectSum.GSemiring B]
    (φ : MvPolynomial σ R →+* ⨁ n, A n) (φ' : MvPolynomial σ R' →+* ⨁ n, B n)
    (L : ∀ n, A n → B n) (hone : L 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one)
    (hmul : ∀ p q, Even p → ∀ a b,
      L (p + q) (GradedMonoid.GMul.mul a b) = GradedMonoid.GMul.mul (L p a) (L q b))
    {K : ℕ} (hX : ∀ i, wt i ≤ K → ∃ a, φ (X i) = DirectSum.of A (wt i) a ∧
      φ' (X i) = DirectSum.of B (wt i) (L (wt i) a)) (ν : σ →₀ ℕ)
    (hν : Finsupp.weight wt ν ≤ K) :
    ∃ (d : ℕ) (y : A d), Finsupp.weight wt ν = d ∧ φ (monomial ν 1) = DirectSum.of A d y ∧
      φ' (monomial ν 1) = DirectSum.of B d (L d y) := by
  classical
  suffices h : ∀ (l : List σ), (l.map wt).sum ≤ K → ∃ y : A (l.map wt).sum,
      φ (l.map X).prod = DirectSum.of A _ y ∧ φ' (l.map X).prod = DirectSum.of B _ (L _ y) by
    let l : List σ := (Finsupp.toMultiset ν).toList
    have hw : (l.map wt).sum = Finsupp.weight wt ν := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
        Finsupp.sum_toMultiset, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]),
        Finsupp.weight_apply]
    have hp : (l.map (X : σ → MvPolynomial σ R)).prod = monomial ν 1 := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
        Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]),
        monomial_eq, map_one, one_mul]
    have hp' : (l.map (X : σ → MvPolynomial σ R')).prod = monomial ν 1 := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finsupp.toMultiset_map,
        Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]),
        monomial_eq, map_one, one_mul]
    obtain ⟨y, h₁, h₂⟩ := h l (hw ▸ hν)
    exact ⟨_, y, hw.symm, by rw [← hp]; exact h₁, by rw [← hp']; exact h₂⟩
  intro l
  induction l with
  | nil =>
    exact fun _ => ⟨GradedMonoid.GOne.one, map_one φ,
      (map_one φ').trans (congrArg (DirectSum.of B 0) hone.symm)⟩
  | cons i l ih =>
    intro h
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨y, hy, hy'⟩ := ih (by omega)
    obtain ⟨a, ha, ha'⟩ := hX i (by omega)
    refine ⟨GradedMonoid.GMul.mul a y, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, map_mul]
      exact (congrArg₂ (· * ·) ha hy).trans (DirectSum.of_mul_of _ _)
    · rw [List.map_cons, List.prod_cons, map_mul]
      exact ((congrArg₂ (· * ·) ha' hy').trans (DirectSum.of_mul_of _ _)).trans
        (congrArg (DirectSum.of B _) (hmul _ _ (hwt i) a y).symm)

section

variable {G : Type} [Group G]

/-- **Complex classes respect products.** -/
theorem complexClass_trivialCup {p q : ℕ} (a : groupCohomology (Rep.trivial ℚ G ℚ) p)
    (b : groupCohomology (Rep.trivial ℚ G ℚ) q) :
    complexClass (trivialCup p q a b) = trivialCup p q (complexClass a) (complexClass b) := by
  obtain ⟨z, rfl⟩ := exists_π_eq a
  obtain ⟨w, rfl⟩ := exists_π_eq b
  rw [EilenbergMacLane.trivialCup_π_cocycles, complexClass_π, complexClass_π, complexClass_π,
    EilenbergMacLane.trivialCup_π_cocycles]
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles _ (p + q))).1 inferInstance
  funext x
  rw [iCocycles_complexCocycle, iCocycles_cocycleMul, iCocycles_cocycleMul]
  simp only [TrivialCup.mulAt, Rat.cast_mul]
  rw [iCocycles_complexCocycle, iCocycles_complexCocycle]

/-- **The complex class of the unit is the unit.** -/
theorem complexClass_one : complexClass (G := G)
    (π _ 0 (cocyclesMk (A := Rep.trivial ℚ G ℚ) (fun _ => (1 : ℚ)) (TrivialCup.d_const ℚ G 1))) =
      π _ 0
        (cocyclesMk (A := Rep.trivial ℂ G ℂ) (fun _ => (1 : ℂ)) (TrivialCup.d_const ℂ G 1)) := by
  rw [complexClass_π]
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
  funext x
  rw [iCocycles_complexCocycle, iCocycles_mk, iCocycles_mk]
  exact Rat.cast_one

/-- A class with the value zero on all cycles is zero. -/
theorem π_eq_zero_of_forall_cycle {n : ℕ} (z : cocycles (Rep.trivial ℚ G ℚ) (n + 1))
    (h : ∀ v, bdry (trivCx G) n v = 0 → intEval (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) z) v = 0) :
    π (Rep.trivial ℚ G ℚ) (n + 1) z = 0 := by
  obtain ⟨b, hb⟩ := exists_eq_d_of_forall_cycle _ h
  exact (π_eq_of_sub_eq_d (w' := 0) b (by rw [map_zero, sub_zero, hb])).trans (map_zero _)

/-- **Complex classes of a spanning family span.** -/
theorem mem_span_complexClass {ι : Type} [Fintype ι] {n : ℕ}
    (z : ι → cocycles (Rep.trivial ℚ G ℚ) (n + 1))
    (hli : LinearIndependent ℚ fun i => π (Rep.trivial ℚ G ℚ) (n + 1) (z i))
    (hspan : Submodule.span ℚ (Set.range fun i => π (Rep.trivial ℚ G ℚ) (n + 1) (z i)) = ⊤)
    (a : groupCohomology (Rep.trivial ℂ G ℂ) (n + 1)) :
    a ∈ Submodule.span ℂ
      (Set.range fun i => complexClass (π (Rep.trivial ℚ G ℚ) (n + 1) (z i))) := by
  classical
  induction a using groupCohomology_induction_on with
  | h w =>
  let Z := {v : TrivDeg G (n + 1) // bdry (trivCx G) n v = 0}
  let ev : (ι → ℚ) →ₗ[ℚ] (Z →₀ ℚ) →ₗ[ℚ] ℚ :=
    (Finsupp.lsum ℚ).toLinearMap ∘ₗ LinearMap.pi fun v : Z =>
      (LinearMap.mul ℚ ℚ).flip.comp
        (Fintype.linearCombination ℚ fun i =>
          intEval (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) (z i)) v.1)
  have hint : ∀ (a : ι → ℚ) (v : TrivDeg G (n + 1)),
      intEval (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) (∑ i, a i • z i)) v =
        ∑ i, a i * intEval (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) (z i)) v := fun a v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
    | single t r =>
      simp only [intEval_single, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_left_comm]
  have hev : ∀ (a : ι → ℚ) (s : Z →₀ ℚ), ev a s = s.sum fun v t =>
      t * intEval (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) (∑ i, a i • z i)) v.1 := fun a s =>
    Finsupp.sum_congr fun v _ => by
      rw [hint]
      simp [Fintype.linearCombination_apply]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hinj : Function.Injective ev := (injective_iff_map_eq_zero _).2 fun a ha => funext <|
    Fintype.linearIndependent_iff.1 hli a <| by
      rw [← Finset.sum_congr rfl fun i _ =>
          map_smul (π (Rep.trivial ℚ G ℚ) (n + 1)).hom (a i) (z i),
        ← map_sum]
      refine π_eq_zero_of_forall_cycle _ fun v hv => ?_
      have h := LinearMap.congr_fun ha (Finsupp.single ⟨v, hv⟩ 1)
      rwa [hev, Finsupp.sum_single_index (zero_mul _), one_mul] at h
  choose q hq using fun i => LinearMap.flip_surjective_iff₁.2 hinj (LinearMap.proj i)
  let c : ι → ℂ := fun i => (q i).sum fun v t =>
    (t : ℂ) * Finsupp.linearCombination ℤ (iCocycles (Rep.trivial ℂ G ℂ) (n + 1) w) v.1
  obtain ⟨b, hb⟩ := exists_eq_d_of_forall_functional
    (iCocycles (Rep.trivial ℂ G ℂ) (n + 1) (w - ∑ i, c i • complexCocycle (z i))) fun r => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1
        (hspan ▸ Submodule.mem_top (x := π (Rep.trivial ℚ G ℚ) (n + 1) (functionalCocycle r w)))
      obtain ⟨b, hb⟩ := exists_eq_add_d (f := functionalCocycle r w) (f' := ∑ i, a i • z i)
        (ha.symm.trans (by simp only [map_sum, map_smul]))
      have hc : ∀ i, r (c i) = a i := fun i => by
        refine Eq.trans ?_ (LinearMap.congr_fun (hq i) a)
        rw [LinearMap.flip_apply, hev, map_finsuppSum]
        refine Finsupp.sum_congr fun v _ => ?_
        rw [← Rat.smul_def, map_smul, smul_eq_mul]
        refine congrArg _ ?_
        have hr : intEval (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) (functionalCocycle r w)) v.1 =
            r (Finsupp.linearCombination ℤ (iCocycles (Rep.trivial ℂ G ℂ) (n + 1) w) v.1) := by
          simp only [intEval, Finsupp.linearCombination_apply, map_finsuppSum]
          exact Finsupp.sum_congr fun x _ => by
            rw [map_zsmul, iCocycles_functionalCocycle]
        have hadd : ∀ (f₁ f₂ : (Fin (n + 1) → G) → ℚ) u,
            intEval (f₁ + f₂) u = intEval f₁ u + intEval f₂ u := fun f₁ f₂ u => by
          simp [intEval, Finsupp.linearCombination_apply, Finsupp.sum_add, smul_add]
        rw [← hr, hb, hadd, intEval_d, v.2, map_zero, add_zero]
      refine ⟨b, funext fun t => ?_⟩
      have e := congrFun hb t
      rw [iCocycles_functionalCocycle, Pi.add_apply] at e
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
      simp only [map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [e, ← Finset.sum_congr rfl fun i _ => ?_, add_sub_cancel_left]
      rw [iCocycles_complexCocycle, mul_comm (c i), ← Rat.smul_def, map_smul, smul_eq_mul, hc,
        mul_comm]
  have h0 : π (Rep.trivial ℂ G ℂ) (n + 1) (w - ∑ i, c i • complexCocycle (z i)) = 0 := by
    refine Eq.trans (π_eq_of_sub_eq_d (w' := 0) b ?_) (map_zero _)
    rw [map_zero, sub_zero, hb]
  rw [map_sub, sub_eq_zero, map_sum] at h0
  rw [h0]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, ← complexClass_π]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end

section

variable {G : Type} [Group G] {σ : Type} {w : σ → ℕ}
  (κ : (j : σ) → groupCohomology (Rep.trivial ℚ G ℚ) (2 * w j))

/-- The values at the monomials of the rational and of the complex classes. -/
theorem exists_evenEval_monomial_complexClass (ν : σ →₀ ℕ) :
    ∃ (d : ℕ) (y : Graded ℚ G d), Finsupp.weight (fun j => 2 * w j) ν = d ∧
      Graded.evenEval κ (monomial ν 1) = DirectSum.of (Graded ℚ G) d y ∧
      Graded.evenEval (fun j => complexClass (κ j)) (monomial ν 1) =
        DirectSum.of (Graded ℂ G) d (complexClass y) :=
  exists_monomial_eq_of (fun j => even_two_mul (w j)) (A := Graded ℚ G) (B := Graded ℂ G)
    (Graded.evenEval κ).toRingHom (Graded.evenEval fun j => complexClass (κ j)).toRingHom
    (fun _ => complexClass) complexClass_one (fun _ _ _ a b => complexClass_trivialCup a b)
    (fun j _ => ⟨_, Graded.evenEval_X κ j, Graded.evenEval_X _ j⟩) ν le_rfl

/-- **Polynomials in the complex classes** give the complex cohomology of a degree bijectively
when those in the rational classes give the rational one. -/
theorem bijective_evenEval_complexClass {d : ℕ} (hd : d ≠ 0)
    (hfin : Finite {ν : σ →₀ ℕ // Finsupp.weight (fun j => 2 * w j) ν = d})
    (h : Function.Bijective fun P : weightedHomogeneousSubmodule ℚ (fun j => 2 * w j) d =>
      component ℚ ℕ (Graded ℚ G) d (Graded.evenEval κ P.1)) :
    Function.Bijective fun P : weightedHomogeneousSubmodule ℂ (fun j => 2 * w j) d =>
      component ℂ ℕ (Graded ℂ G) d (Graded.evenEval (fun j => complexClass (κ j)) P.1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  let ι := {ν : σ →₀ ℕ // Finsupp.weight (fun j => 2 * w j) ν = n + 1}
  have : Fintype ι := Fintype.ofFinite ι
  have hval : ∀ ν : ι, ∃ z : cocycles (Rep.trivial ℚ G ℚ) (n + 1),
      component ℚ ℕ (Graded ℚ G) (n + 1) (Graded.evenEval κ (monomial ν.1 1)) =
          π (Rep.trivial ℚ G ℚ) (n + 1) z ∧
        component ℂ ℕ (Graded ℂ G) (n + 1)
            (Graded.evenEval (fun j => complexClass (κ j)) (monomial ν.1 1)) =
          complexClass (π (Rep.trivial ℚ G ℚ) (n + 1) z) := fun ν => by
    obtain ⟨e, y, he, h₁, h₂⟩ := exists_evenEval_monomial_complexClass κ ν.1
    obtain rfl : n + 1 = e := ν.2.symm.trans he
    obtain ⟨z, rfl⟩ := exists_π_eq y
    exact ⟨z, by rw [h₁]; exact component.lof_self ℚ _ _,
      by rw [h₂]; exact component.lof_self ℂ _ _⟩
  choose z hz using hval
  have hlin : ∀ {k : Type} [CommRing k] [Algebra ℚ k]
      (u : (j : σ) → groupCohomology (Rep.trivial k G k) (2 * w j))
      (x : ι → groupCohomology (Rep.trivial k G k) (n + 1)),
      (∀ ν : ι, component k ℕ (Graded k G) (n + 1) (Graded.evenEval u (monomial ν.1 1)) = x ν) →
      ∀ (a : ι → k),
        ∃ P : weightedHomogeneousSubmodule k (fun j => 2 * w j) (n + 1),
          P.1 = ∑ ν, monomial ν.1 (a ν) ∧
          component k ℕ (Graded k G) (n + 1) (Graded.evenEval u P.1) = ∑ ν, a ν • x ν := by
    intro k _ _ u x hx a
    refine ⟨⟨_, Submodule.sum_mem _ fun ν _ => isWeightedHomogeneous_monomial _ ν.1 (a ν) ν.2⟩,
      rfl, ?_⟩
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← hx, ← mul_one (a ν), ← smul_eq_mul, ← smul_monomial, map_smul, map_smul, smul_eq_mul,
      mul_one]
    rfl
  have hcoeff : ∀ {k : Type} [CommRing k] (a : ι → k) (ν : ι),
      coeff ν.1 (∑ μ, monomial μ.1 (a μ)) = a ν := by
    classical
    intro k _ a ν
    rw [coeff_sum, Finset.sum_eq_single ν (fun μ _ hne => by
      rw [coeff_monomial, if_neg fun h => hne (Subtype.ext h)]) (by simp), coeff_monomial,
      if_pos rfl]
  have hli : LinearIndependent ℚ fun ν => π (Rep.trivial ℚ G ℚ) (n + 1) (z ν) :=
    Fintype.linearIndependent_iff.2 fun a ha ν => by
      obtain ⟨P, hP, he⟩ := hlin κ _ (fun ν => (hz ν).1) a
      have h0 := h.1 (a₁ := P) (a₂ := 0) (he.trans (ha.trans (by simp; rfl)))
      rw [← hcoeff a ν, ← hP, h0]
      rfl
  have hsum : ∀ {k : Type} [CommRing k]
      (P : weightedHomogeneousSubmodule k (fun j => 2 * w j) (n + 1)),
      P.1 = ∑ ν : ι, monomial ν.1 (coeff ν.1 P.1) := by
    classical
    intro k _ P
    refine MvPolynomial.ext _ _ fun e => ?_
    by_cases he : Finsupp.weight (fun j => 2 * w j) e = n + 1
    · exact (hcoeff (fun ν : ι => coeff ν.1 P.1) ⟨e, he⟩).symm
    · rw [coeff_sum, Finset.sum_eq_zero fun μ _ => by
        rw [coeff_monomial, if_neg fun h => he (by rw [← h]; exact μ.2)]]
      by_contra hne
      exact he (P.2 hne)
  have hspan : Submodule.span ℚ (Set.range fun ν => π (Rep.trivial ℚ G ℚ) (n + 1) (z ν)) = ⊤ :=
    eq_top_iff.2 fun y _ => by
      obtain ⟨P, hPy⟩ := h.2 y
      obtain ⟨Q, hQ, he⟩ := hlin κ _ (fun ν => (hz ν).1) (fun ν => coeff ν.1 P.1)
      obtain rfl : P = Q := Subtype.ext ((hsum P).trans hQ.symm)
      rw [show y = ∑ ν, coeff ν.1 P.1 • π (Rep.trivial ℚ G ℚ) (n + 1) (z ν) from
        hPy.symm.trans he]
      exact Submodule.sum_mem _ fun ν _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)
  refine ⟨(injective_iff_map_eq_zero
    ((component ℂ ℕ (Graded ℂ G) (n + 1)).comp ((Graded.evenEval fun j =>
      complexClass (κ j)).toLinearMap.comp (Submodule.subtype _)))).2 fun P hP => ?_, fun a => ?_⟩
  · obtain ⟨Q, hQ, he⟩ := hlin _ _ (fun ν => (hz ν).2) (fun ν => coeff ν.1 P.1)
    obtain rfl : P = Q := Subtype.ext ((hsum P).trans hQ.symm)
    have hC := linearIndependent_complexClasses z (fun ν => complexCocycle (z ν))
      (fun ν x => iCocycles_complexCocycle (z ν) x) hli
    rw [Fintype.linearIndependent_iff] at hC
    refine Subtype.ext (hQ.trans (Finset.sum_eq_zero fun ν _ => ?_))
    rw [hC (fun ν => coeff ν.1 P.1) (by simp only [← complexClass_π]; exact he.symm.trans hP) ν,
      map_zero]
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (mem_span_complexClass z hli hspan a)
    obtain ⟨Q, -, he⟩ := hlin _ _ (fun ν => (hz ν).2) c
    exact ⟨Q, he.trans hc⟩

end

end StableMappingClass.Recon
