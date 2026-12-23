import Canon.Lemmas.ModularData.BurnsideStep
import Canon.Lemmas.TensorCat.CenterData
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# Burnside's theorem for pre-modular categories with integral dimensions

Let `C` be a pre-modular category over an algebraically closed field of characteristic zero.

* `TensorCat.IsRibbon.exists_ne_unit_natDim_eq_one_of_isFusionClosed`: let `P` be a set of
  classes of simple objects that contains the unit class and is closed under duals and under
  the fusion rule, such that the dimension of every simple object with class in `P` is a
  natural number, the sum of the squares of these numbers over `P` being `p ^ a * q ^ b` with
  `a + b > 0`; then `P` has a member other than the unit class of dimension one.

The proof is an induction on the number of members of `P`.  The objects with constituents in
`P` (`TensorCat.ofSimpleClasses`) form a pre-modular category whose classes of simple objects
are the members of `P` (`TensorCat.isPremodular_restrictTwist`,
`TensorCat.SimpleClass.exists_equiv_fullSubcategory`); its fusion rule and dimensions are part
of centre data (`TensorCat.IsRibbon.exists_isCenterData`), so Burnside's argument on the class
equation (`ModularData.IsCenterData.exists_eq_one_or_isFusionClosed`) gives a simple object of
dimension one other than the unit, or a set of classes closed under the fusion rule that is
neither the unit class alone nor everything.  In the second case the sum of the squares of the
dimensions over that set divides `p ^ a * q ^ b` (`ModularData.IsCenterData.sum_sq_dvd_sum_sq`)
and the set has fewer members.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

namespace TensorCat

section Burnside

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- A divisor of `p ^ a * q ^ b`, for primes `p` and `q`, is of the form `p ^ a' * q ^ b'`. -/
private theorem exists_eq_prime_pow_mul_of_dvd {p q a b d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : d ∣ p ^ a * q ^ b) : ∃ a' b', d = p ^ a' * q ^ b' := by
  obtain ⟨d₁, d₂, h1, h2, rfl⟩ := (Nat.dvd_mul).1 h
  obtain ⟨a', -, rfl⟩ := (Nat.dvd_prime_pow hp).1 h1
  obtain ⟨b', -, rfl⟩ := (Nat.dvd_prime_pow hq).1 h2
  exact ⟨a', b', rfl⟩

open Classical in
/-- In a braided fusion category with a ribbon structure, a set `P` of at most `m` classes of simple
objects that is closed under fusion, whose members have natural numbers `n x` as dimensions with `∑
n x ^ 2 = p ^ a * q ^ b` for primes `p` and `q`, and which has a member other than the unit, has a
member other than the unit with `n x = 1`. -/
private theorem exists_ne_unit_natDim_eq_one_aux {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (m : ℕ) :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C)
      (_ : IsRibbon θ) [Fintype (SimpleClass C)] (P : SimpleClass C → Prop)
      (_ : ModularData.IsFusionClosed
        (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
        (SimpleClass.dual k) (SimpleClass.unit k C) P)
      (_ : Fintype.card {a // P a} ≤ m)
      (n : SimpleClass C → ℕ) (_ : ∀ x, P x → ribbonScalarDim k θ x.out = (n x : k))
      (a b : ℕ) (_ : ∑ x with P x, n x ^ 2 = p ^ a * q ^ b)
      (_ : ∃ x : SimpleClass C, P x ∧ x ≠ SimpleClass.unit k C),
      ∃ x : SimpleClass C, P x ∧ x ≠ SimpleClass.unit k C ∧ n x = 1 := by
  induction m with
  | zero =>
    intro C _ _ _ _ _ _ _ θ hR _ P hP hcard n hn a b hD hI
    obtain ⟨x, hx, -⟩ := hI
    have := Fintype.card_pos_iff.2 ⟨(⟨x, hx⟩ : {a // P a})⟩
    omega
  | succ m ih =>
    intro C _ _ _ _ _ _ _ θ hR _ P hP hcard n hn a b hD hI
    have hK : IsThickMonoidal (ofSimpleClasses {a | P a}) :=
      isThickMonoidal_ofSimpleClasses k {a | P a} hP.one_mem hP.mul_mem
    have hdualK : ∀ X : C, ofSimpleClasses {a | P a} X → ofSimpleClasses {a | P a} Xᘁ := fun X hX =>
      IsThickMonoidal.prop_rightDual k (ofSimpleClasses {a | P a}) hX
    let _ := (ofSimpleClasses {a | P a}).rightRigidFullSubcategory hdualK
    have hpre := isPremodular_restrictTwist k θ (ofSimpleClasses {a | P a}) hdualK
      ⟨inferInstance, hR⟩
    have := hpre.1
    obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k (ofSimpleClasses {a | P a})
    let e' : SimpleClass (ofSimpleClasses {a | P a}).FullSubcategory ≃ {a : SimpleClass C // P a} :=
      e.trans (Equiv.subtypeEquivRight (ofSimpleClasses_out_iff k {a | P a}))
    let _ : Fintype (SimpleClass (ofSimpleClasses {a | P a}).FullSubcategory) :=
      Fintype.ofEquiv _ e'.symm
    have hcard' : Fintype.card (SimpleClass (ofSimpleClasses {a | P a}).FullSubcategory) ≤ m + 1 :=
      (Fintype.card_congr e').le.trans hcard
    have hn' : ∀ x' : SimpleClass (ofSimpleClasses {a | P a}).FullSubcategory,
        ribbonScalarDim k (restrictTwist (ofSimpleClasses {a | P a}) θ) x'.out
          = (n (e' x').1 : k) := by
      intro x'
      obtain ⟨φ⟩ := he x'
      have h1 : ribbonScalarDim k (restrictTwist (ofSimpleClasses {a | P a}) θ) x'.out
          = ribbonScalarDim k θ x'.out.obj := by
        unfold ribbonScalarDim
        rw [endScalar_fullSubcategory k (ofSimpleClasses {a | P a})]
        rfl
      rw [h1, ribbonScalarDim_eq_of_iso k θ φ]
      exact hn _ (e' x').2
    have hsum : ∑ x' : SimpleClass (ofSimpleClasses {a | P a}).FullSubcategory, n (e' x').1 ^ 2
        = p ^ a * q ^ b := by
      rw [Equiv.sum_comp e' (fun y : {a : SimpleClass C // P a} => n y.1 ^ 2), ← hD]
      exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) fun x => n x ^ 2).symm
    have hunit : (e' (SimpleClass.unit k (ofSimpleClasses {a | P a}).FullSubcategory)).1
        = SimpleClass.unit k C := by
      obtain ⟨φ⟩ := he (SimpleClass.unit k (ofSimpleClasses {a | P a}).FullSubcategory)
      obtain ⟨ψ⟩ :=
        SimpleClass.nonempty_unit_out_iso k (C := (ofSimpleClasses {a | P a}).FullSubcategory)
      obtain ⟨χ⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
      exact SimpleClass.eq_of_nonempty_out_iso
        ⟨φ.symm ≪≫ (ofSimpleClasses {a | P a}).ι.mapIso ψ ≪≫ χ.symm⟩
    have hI' : ∃ x' : SimpleClass (ofSimpleClasses {a | P a}).FullSubcategory,
        x' ≠ SimpleClass.unit k (ofSimpleClasses {a | P a}).FullSubcategory := by
      obtain ⟨x₀, hx₀, hx₀1⟩ := hI
      refine ⟨e'.symm ⟨x₀, hx₀⟩, fun h => hx₀1 ?_⟩
      rw [← hunit, ← h, Equiv.apply_symm_apply]
    have hback : ∀ x' : SimpleClass (ofSimpleClasses {a | P a}).FullSubcategory,
        x' ≠ SimpleClass.unit k (ofSimpleClasses {a | P a}).FullSubcategory → n (e' x').1 = 1 →
        ∃ x : SimpleClass C, P x ∧ x ≠ SimpleClass.unit k C ∧ n x = 1 := by
      intro x' hx' hx'1
      refine ⟨(e' x').1, (e' x').2, fun h => hx' ?_, hx'1⟩
      apply e'.injective
      exact Subtype.ext (h.trans hunit.symm)
    obtain ⟨J, _, _, M, dualJ, oneJ, S, dJ, Fm, g, hdata⟩ :=
      IsRibbon.exists_isCenterData k hpre.2
    have hfun : (fun x' : SimpleClass (ofSimpleClasses {a | P a}).FullSubcategory =>
        ribbonScalarDim k (restrictTwist (ofSimpleClasses {a | P a}) θ) x'.out)
          = fun x' => (n (e' x').1 : k) := funext hn'
    rw [hfun] at hdata
    rcases hdata.exists_eq_one_or_isFusionClosed hp hq hsum hI' with
      ⟨x', hx', hx'1⟩ | ⟨Q, hQ, hQ1, ⟨y₀, hy₀⟩⟩
    · exact hback x' hx' hx'1
    obtain ⟨a', b', hab⟩ := exists_eq_prime_pow_mul_of_dvd hp hq
      (hsum ▸ hdata.sum_sq_dvd_sum_sq hQ)
    have hcardQ : Fintype.card {x' // Q x'} ≤ m := by
      have h2 := Fintype.card_subtype_lt (p := Q) hy₀
      omega
    obtain ⟨x', -, hx', hx'1⟩ := ih (ofSimpleClasses {a | P a}).FullSubcategory
      (restrictTwist (ofSimpleClasses {a | P a}) θ) hpre.2 Q hQ hcardQ (fun x' => n (e' x').1)
      (fun x' _ => hn' x') a' b' hab hQ1
    exact hback x' hx' hx'1

/-- **Burnside's theorem for fusion subcategories of a pre-modular category.** Let `C` be a
pre-modular category over an algebraically closed field of characteristic zero and `P` a set
of classes of simple objects that contains the unit class and is closed under duals and under
the fusion rule. Assume that the dimension of every simple object with class in `P` is a
natural number `n x`, and that the sum of the `n x ^ 2` over `P` is `p ^ a * q ^ b` for primes
`p` and `q` with `a + b > 0`. Then `P` has a member other than the unit class of dimension
one. -/
theorem IsRibbon.exists_ne_unit_natDim_eq_one_of_isFusionClosed {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [IsFusion k C] [Fintype (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (hR : IsRibbon θ) {P : SimpleClass C → Prop} [DecidablePred P]
    (hP : ModularData.IsFusionClosed
      (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
      (SimpleClass.dual k) (SimpleClass.unit k C) P)
    (n : SimpleClass C → ℕ) (hn : ∀ x, P x → ribbonScalarDim k θ x.out = (n x : k))
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hab : 0 < a + b)
    (hD : ∑ x with P x, n x ^ 2 = p ^ a * q ^ b) :
    ∃ x : SimpleClass C, P x ∧ x ≠ SimpleClass.unit k C ∧ n x = 1 := by
  have hD' : ∑ x with P x, n x ^ 2 = p ^ a * q ^ b := hD
  refine exists_ne_unit_natDim_eq_one_aux k hp hq _ C θ hR P hP le_rfl n hn a b ?_ ?_
  · rw [← hD]
    exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl
  · by_contra hcon
    have hall : ∀ x, P x → x = SimpleClass.unit k C := fun x hx => by
      by_contra hne
      exact hcon ⟨x, hx, hne⟩
    have h1 : n (SimpleClass.unit k C) = 1 := by
      have hsimple := IsFusion.simple_unit k C
      obtain ⟨χ⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
      have h2 := hn _ hP.one_mem
      rw [ribbonScalarDim_eq_of_iso k θ χ, hR.1.ribbonScalarDim_unit k (id_nonzero _)] at h2
      exact_mod_cast h2.symm
    have hfilter : Finset.univ.filter P = {SimpleClass.unit k C} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hall x, fun h => h ▸ hP.one_mem⟩
    rw [hfilter, Finset.sum_singleton, h1, one_pow] at hD'
    have h3 := Nat.eq_one_of_mul_eq_one_right hD'.symm
    have h4 := Nat.eq_one_of_mul_eq_one_left hD'.symm
    have ha : a = 0 := by
      rcases Nat.pow_eq_one.1 h3 with h | h
      · exact absurd h hp.one_lt.ne'
      · exact h
    have hb : b = 0 := by
      rcases Nat.pow_eq_one.1 h4 with h | h
      · exact absurd h hq.one_lt.ne'
      · exact h
    omega

end Burnside

end TensorCat
