import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.ThomStep
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.ExtValues

/-!
# Values of the classes on a linear stack

The classes on a linear stack are those on the classifying space of the torus, since affine spaces
have no cohomology. So they have values at the cocharacters of the torus, which are those of a
polynomial. The classes on the common zeros of some coordinates have values, too: those of the
multiples of the product of the characters of these coordinates.

## Main results

* `WebsterWilliamson.QuotientStack.exists_hasValues_extMap`: the values of inverse images.
* `WebsterWilliamson.linearStack.subsingleton_ext_of_odd`: there are no classes of odd degree.
* `WebsterWilliamson.linearStack.exists_values`: the values of the classes on the common zeros of
  some coordinates.
-/

universe w

open CategoryTheory Abelian Limits MvPolynomial StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ρ : Map S T} (hρ : ρ.IsSmooth) {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {P₀ : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
  {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (e : (inverseImage hρ ℤ_[ℓ]).obj P₀ ≅ P)
  (hρ' : ∀ (b : ℤ) (n : ℕ), Function.Bijective
    ((inverseImage hρ ℤ_[ℓ]).mapExtAddHom P₀ (constantSheaf F ℓ ∅ b) n))

include hρ' in
/-- If the classes on the target have values, then their inverse images have the same values. -/
theorem exists_hasValues_extMap {κ : Type} {b : ℤ} {n : ℕ}
    {v : (κ → ℤ) → Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) P₀
      (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]] ℤ_[ℓ]} {f : MvPolynomial κ ℤ_[ℓ]}
    {V : Submodule ℤ_[ℓ] (MvPolynomial κ ℤ_[ℓ])} (h : HasValues v f V) :
    ∃ v' : (κ → ℤ) → Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) P
        (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]] ℤ_[ℓ],
      HasValues v' f V ∧ ∀ ψ x, v' ψ
        (extMap ℤ_[ℓ] (inverseImage hρ ℤ_[ℓ]) e (constantIso F hρ ℓ b) n x) = v ψ x := by
  let E := LinearEquiv.ofBijective _ (bijective_extMap hρ e hρ' b n)
  refine ⟨fun ψ ↦ v ψ ∘ₗ E.symm.toLinearMap, ⟨fun y hy ↦ E.symm.map_eq_zero_iff.1 (h.eq_zero _ hy),
    fun y ↦ h.exists_eval _, fun p hp ↦ ?_⟩, fun ψ x ↦ congrArg (v ψ) (E.symm_apply_apply x)⟩
  obtain ⟨y, hy⟩ := h.exists_eq p hp
  exact ⟨E y, fun ψ ↦ (congrArg (v ψ) (E.symm_apply_apply y)).trans (hy ψ)⟩

end QuotientStack

namespace linearStack

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ι κ : Type} [Fintype κ] {χ : ι → κ → ℤ}

/-- The zeros of no coordinates. -/
theorem locus_restrict_false (p : Chart (linearStack χ ∅ k) F) :
    ((chartMap (isAffineBundle_restrict χ k fun _ ↦ False).isSmooth).obj p).locus ∅ =
      p.locus (coordinate χ ∅ k '' (∅ : Finset ι)) := by
  rw [Finset.coe_empty, Set.image_empty]
  exact (locus_empty _).trans (locus_empty p).symm

variable [IsAlgClosed F] [Finite ι] [DecidableEq ι] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (C : ChernClasses k F ℓ)

include C

/-- If there are no classes of odd degree, then there are none on the common zeros of some
coordinates. -/
theorem subsingleton_ext_of_odd
    (h : ∀ (b : ℤ) {n : ℕ}, Odd n →
      Subsingleton (Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
        ((regularFunctor F ℓ (coordinate χ ∅ k)).obj ∅) (constantSheaf F ℓ ∅ b) n)) (b : ℤ) {n : ℕ}
    (hn : Odd n) (J : Finset ι) :
    Subsingleton (Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b) n) := by
  induction J using Finset.induction_on generalizing b n with
  | empty => exact h b hn
  | insert j J hj ih =>
    match n, hn with
    | 1, _ => exact subsingleton_of_forall_eq 0 fun z ↦ ext_eq_zero C hj (by lia) z
    | n + 2, hn =>
      have := ih b hn
      have h' := ih (b - 1) (n := n) (by rwa [Nat.odd_add, iff_true_right even_two] at hn)
      exact (injective_precomp C hj (sub_add_cancel b 1)
        fun y _ ↦ Subsingleton.elim y 0).subsingleton

variable (hχ : ∀ i, χ i ≠ 0) {b : ℤ}

include hχ

/-- If the classes have values, then those on the common zeros of some coordinates have values. -/
theorem hasValues_extRestriction
    {v : ∀ n : ℕ, (κ → ℤ) → Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F)
      (ModuleCat.{0} ℤ_[ℓ])) ((regularFunctor F ℓ (coordinate χ ∅ k)).obj ∅)
        (constantSheaf F ℓ ∅ (b + n)) (2 * n) →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
    (hv : ∀ n (e ψ : κ → ℤ) y (h : b + n + 1 = b + (n + 1 : ℕ)),
      v (n + 1) ψ (y.comp (C.chern (exponentCharacter χ k ∅ e) h) rfl) =
        (∑ s, e s * ψ s : ℤ) * v n ψ y)
    (h₀ : ∀ n, HasValues (v n) 1 (homogeneousSubmodule κ ℤ_[ℓ] n)) (J : Finset ι) (n : ℕ) :
    HasValues (fun ψ ↦ v n ψ ∘ₗ extRestriction ℤ_[ℓ] (regularFunctor F ℓ (coordinate χ ∅ k)) _ _
      J.empty_subset) (∏ j ∈ J, linearForm ℤ_[ℓ] (χ j))
        (evenPolynomials κ ℤ_[ℓ] ((2 * n : ℕ) - 2 * J.card)) := by
  induction J using Finset.induction_on generalizing n with
  | empty =>
    have h (ψ) : v n ψ ∘ₗ extRestriction ℤ_[ℓ] (regularFunctor F ℓ (coordinate χ ∅ k)) _ _
        (Finset.empty_subset ∅) = v n ψ :=
      LinearMap.ext fun x ↦ congrArg (v n ψ) ((congrArg (fun f ↦ (Ext.mk₀ f).comp x (zero_add _))
        ((regularFunctor F ℓ (coordinate χ ∅ k)).map_id ∅)).trans (Ext.mk₀_id_comp x))
    have h' : ((2 * n : ℕ) - 2 * (∅ : Finset ι).card : ℤ) = 2 * n := by simp
    rw [funext h, Finset.prod_empty, h', evenPolynomials_two_mul]
    exact h₀ n
  | insert j J hj ih =>
    cases n with
    | zero =>
      have : Subsingleton (Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F)
        (ModuleCat.{0} ℤ_[ℓ])) ((regularFunctor F ℓ (coordinate χ ∅ k)).obj (insert j J))
          (constantSheaf F ℓ ∅ (b + (0 : ℕ))) (2 * 0)) :=
        subsingleton_of_forall_eq 0 fun z ↦ ext_eq_zero C hj (by lia) z
      refine .of_subsingleton _ _ (evenPolynomials_eq_bot ?_)
      rw [Finset.card_insert_of_notMem hj]
      lia
    | succ n =>
      have hb : b + n + 1 = b + (n + 1 : ℕ) := by lia
      rw [Finset.prod_insert hj, mul_comm (linearForm _ _)]
      exact hasValues_insert (hχ j) (fun ψ y ↦ hv n (χ j) ψ y hb) hj (ih n) (ih (n + 1))
        (injective_precomp C hj hb) (exists_comp_eq_iff C hj hb)

/-- If the classes on the classifying space of the torus have values, then the classes on the common
zeros of some coordinates have values. -/
theorem exists_values
    {v₀ : ∀ n : ℕ, (κ → ℤ) →
      Ext (C := Sheaf (etaleTopology (linearStack (fun i : {_i : ι // False} ↦ χ i) ∅ k) F)
        (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf _ F ℓ) (constantSheaf F ℓ ∅ (b + n)) (2 * n)
          →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}
    (hv₀ : ∀ n (e ψ : κ → ℤ) y (h : b + n + 1 = b + (n + 1 : ℕ)),
      v₀ (n + 1) ψ (y.comp (C.chern (exponentCharacter _ k ∅ e) h) rfl) =
        (∑ s, e s * ψ s : ℤ) * v₀ n ψ y)
    (h₀ : ∀ n, HasValues (v₀ n) 1 (homogeneousSubmodule κ ℤ_[ℓ] n)) :
    ∃ v : ∀ n : ℕ, (κ → ℤ) → Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F)
        (ModuleCat.{0} ℤ_[ℓ])) ((regularFunctor F ℓ (coordinate χ ∅ k)).obj ∅)
          (constantSheaf F ℓ ∅ (b + n)) (2 * n) →ₗ[ℤ_[ℓ]] ℤ_[ℓ],
      (∀ n J, HasValues (fun ψ ↦ v n ψ ∘ₗ extRestriction ℤ_[ℓ]
        (regularFunctor F ℓ (coordinate χ ∅ k)) _ _ (Finset.empty_subset J))
          (∏ j ∈ J, linearForm ℤ_[ℓ] (χ j))
            (evenPolynomials κ ℤ_[ℓ] ((2 * n : ℕ) - 2 * J.card))) ∧
      ∀ n (e ψ : κ → ℤ) y (h : b + n + 1 = b + (n + 1 : ℕ)),
        v (n + 1) ψ (y.comp (C.chern (exponentCharacter χ k ∅ e) h) rfl) =
          (∑ s, e s * ψ s : ℤ) * v n ψ y := by
  let hρ := isAffineBundle_restrict χ k fun _ ↦ False
  let e₀ : (inverseImage hρ.isSmooth ℤ_[ℓ]).obj (regularSheaf _ F ℓ) ≅
      (regularFunctor F ℓ (coordinate χ ∅ k)).obj ∅ :=
    locallyConstantIso hρ.isSmooth (regularAut ℓ) locus_restrict_false
  have hρ' := bijective_mapExtAddHom_constantSheaf (F := F) (ℓ := ℓ) hρ (regularSheaf _ F ℓ) ∅
  choose v hv hv' using fun n ↦ exists_hasValues_extMap hρ.isSmooth e₀ hρ' (h₀ n)
  have key (n) (e ψ : κ → ℤ) (y) (h : b + n + 1 = b + (n + 1 : ℕ)) :
      v (n + 1) ψ (y.comp (C.chern (exponentCharacter χ k ∅ e) h) rfl) =
        (∑ s, e s * ψ s : ℤ) * v n ψ y := by
    obtain ⟨y, rfl⟩ := (bijective_extMap hρ.isSmooth e₀ hρ' _ _).2 y
    rw [hv', ← hv₀ n e ψ y h, ← hv']
    exact congrArg (v (n + 1) ψ)
      (extMap_comp_chern hρ.isSmooth e₀ C (fun _ _ _ _ ↦ rfl) h y).symm
  exact ⟨v, fun n J ↦ hasValues_extRestriction C hχ key hv J n, key⟩

end linearStack

end WebsterWilliamson
