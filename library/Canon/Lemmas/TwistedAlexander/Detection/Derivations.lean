/-
Derivations along a homomorphism that satisfies the conditions at a kernel, and Fox rows.
-/
import Canon.Lemmas.TwistedAlexander.Detection.Prosolvable
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Derivations and rows of Fox derivatives

A homomorphism into a semidirect product `V ⋊ S` over `β : B → S` is a derivation into the module
`V`.  When `f : A → B` satisfies the two conditions at the kernel of `β`, every derivation of `A`
extends uniquely to `B`.

The words in generators `x` of a group `G` go to the semidirect product of `ℤ[G]ⁿ` and `G`; the
left component of the image of a word is its row of Fox derivatives.  Evaluating rows on the
values of a derivation on the generators gives its value on the word.

* `MonoidHom.existsUnique_lift_of_sup_commutator`
* `TwistedAlexanderB.Detection.sum_foxRow_mul_sub_one`
* `TwistedAlexanderB.Detection.exists_derivation`, `single_mem_span_foxRow`: the two forms used by
  the product criterion.
-/

open MonoidAlgebra

universe u

namespace MonoidHom

variable {A B E S : Type*} [Group A] [Group B] [Group E] [Group S]

/-- Lifts through a surjection with abelian kernel extend uniquely along `f`, when `f` satisfies
the two conditions at the kernel of the map to the base. -/
theorem existsUnique_lift_of_sup_commutator (f : A →* B) (β : B →* S) (π : E →* S)
    (hπ : ⁅π.ker, π.ker⁆ = ⊥) (htop : f.range ⊔ ⁅β.ker, β.ker⁆ = ⊤)
    (hker : ⁅β.ker, β.ker⁆.comap f ≤ ⁅β.ker.comap f, β.ker.comap f⁆)
    (α : A →* E) (hα : π.comp α = β.comp f) :
    ∃! γ : B →* E, γ.comp f = α ∧ π.comp γ = β := by
  have hlift : ∀ γ : B →* E, π.comp γ = β → ⁅β.ker, β.ker⁆ ≤ γ.ker := fun γ hγ => by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, eq_bot_iff, ← hπ]
    refine Subgroup.commutator_mono ?_ ?_ <;>
      · rintro _ ⟨x, hx, rfl⟩
        exact (DFunLike.congr_fun hγ x).trans hx
  have hαker : ⁅β.ker.comap f, β.ker.comap f⁆ ≤ α.ker := by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, eq_bot_iff, ← hπ]
    refine Subgroup.commutator_mono ?_ ?_ <;>
      · rintro _ ⟨x, hx, rfl⟩
        exact (DFunLike.congr_fun hα x).trans hx
  obtain ⟨γ, hγ, hγker⟩ := exists_comp_eq_of_sup_commutator f htop hker α hαker
  have hπγ : π.comp γ = β :=
    eq_of_comp_eq_of_sup_commutator f htop (by rw [MonoidHom.comp_assoc, hγ, hα])
      (fun x hx => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
        MonoidHom.mem_ker.1 (hγker hx), map_one]) (Subgroup.commutator_le_self _)
  refine ⟨γ, ⟨hγ, hπγ⟩, fun γ' hγ' => ?_⟩
  exact eq_of_comp_eq_of_sup_commutator f htop (hγ'.1.trans hγ.symm) (hlift γ' hγ'.2)
    (hlift γ hπγ)

end MonoidHom

namespace TwistedAlexanderB.Detection

variable {G S : Type*} [Group G] [Group S] (V : Type*) [AddCommGroup V]
  [Module (MonoidAlgebra ℤ S) V]

/-- The action of a group on a module over its integral group ring, written multiplicatively. -/
noncomputable def moduleAut : S →* MulAut (Multiplicative V) where
  toFun s := AddEquiv.toMultiplicative
    { toFun := fun v => single s (1 : ℤ) • v
      invFun := fun v => single s⁻¹ (1 : ℤ) • v
      left_inv := fun v => by simp [← mul_smul, single_mul_single, ← MonoidAlgebra.one_def]
      right_inv := fun v => by simp [← mul_smul, single_mul_single, ← MonoidAlgebra.one_def]
      map_add' := smul_add _ }
  map_one' := MulEquiv.ext fun v => congrArg Multiplicative.ofAdd
    (show single (1 : S) (1 : ℤ) • v.toAdd = v.toAdd by rw [← MonoidAlgebra.one_def, one_smul])
  map_mul' s t := MulEquiv.ext fun v => congrArg Multiplicative.ofAdd
    (show single (s * t) (1 : ℤ) • v.toAdd = single s (1 : ℤ) • single t (1 : ℤ) • v.toAdd by
      rw [← mul_smul, single_mul_single, one_mul])

theorem toAdd_moduleAut (s : S) (v : Multiplicative V) :
    (moduleAut V s v).toAdd = single s (1 : ℤ) • v.toAdd := rfl

variable {n : Type*} [Fintype n] [DecidableEq n] (x : n → G)

/-- The words in the generators, with their rows of Fox derivatives. -/
noncomputable def foxPair :
    FreeGroup n →* Multiplicative (n → MonoidAlgebra ℤ G) ⋊[moduleAut (n → MonoidAlgebra ℤ G)] G :=
  FreeGroup.lift fun j => ⟨Multiplicative.ofAdd (Pi.single j 1), x j⟩

/-- The row of Fox derivatives of a word, in the group ring of `G`. -/
noncomputable def foxRow (w : FreeGroup n) : n → MonoidAlgebra ℤ G :=
  (foxPair x w).left.toAdd

omit [Fintype n] in
theorem foxPair_right (w : FreeGroup n) : (foxPair x w).right = FreeGroup.lift x w :=
  DFunLike.congr_fun (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp (foxPair x))
    (FreeGroup.lift x) fun j => by simp [foxPair]) w

/-- The rows of Fox derivatives evaluate a derivation on the words. -/
theorem left_lift_eq (β : G →* S) (v : n → V) (w : FreeGroup n) :
    ((FreeGroup.lift fun j =>
        (⟨Multiplicative.ofAdd (v j), β (x j)⟩ : Multiplicative V ⋊[moduleAut V] S)) w).left.toAdd =
      ∑ j, mapDomainRingHom ℤ β (foxRow x w j) • v j := by
  let M : Multiplicative (n → MonoidAlgebra ℤ G) ⋊[moduleAut (n → MonoidAlgebra ℤ G)] G →*
      Multiplicative V ⋊[moduleAut V] S :=
    MonoidHom.mk' (fun e =>
      ⟨Multiplicative.ofAdd (∑ j, mapDomainRingHom ℤ β (e.left.toAdd j) • v j),
        β e.right⟩) fun e e' => by
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) (map_mul β _ _)
      change ∑ j, mapDomainRingHom ℤ β ((e * e').left.toAdd j) • v j =
        ∑ j, mapDomainRingHom ℤ β (e.left.toAdd j) • v j + single (β e.right) (1 : ℤ) •
          ∑ j, mapDomainRingHom ℤ β (e'.left.toAdd j) • v j
      simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_moduleAut, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_smul, mul_smul, Finset.sum_add_distrib,
        Finset.smul_sum]
      simp
  have h : M.comp (foxPair x) = FreeGroup.lift fun j =>
      (⟨Multiplicative.ofAdd (v j), β (x j)⟩ : Multiplicative V ⋊[moduleAut V] S) :=
    FreeGroup.ext_hom _ _ fun j => by
      rw [MonoidHom.comp_apply, foxPair, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
  rw [← h]
  rfl

/-- The fundamental formula of the free differential calculus. -/
theorem sum_foxRow_mul_sub_one (w : FreeGroup n) :
    ∑ j, foxRow x w j * (single (x j) 1 - 1) = single (FreeGroup.lift x w) 1 - 1 := by
  let E := Multiplicative (MonoidAlgebra ℤ G) ⋊[moduleAut (MonoidAlgebra ℤ G)] G
  let δ : G →* E := MonoidHom.mk' (fun g => ⟨Multiplicative.ofAdd (single g (1 : ℤ) - 1), g⟩)
    fun g h => by
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
      change single (g * h) (1 : ℤ) - 1 = (single g 1 - 1) + single g (1 : ℤ) • (single h 1 - 1)
      rw [smul_eq_mul, mul_sub, single_mul_single, mul_one, mul_one, sub_add_sub_cancel']
  have h : δ.comp (FreeGroup.lift x) =
      FreeGroup.lift fun j => (⟨Multiplicative.ofAdd (single (x j) (1 : ℤ) - 1), x j⟩ : E) :=
    FreeGroup.ext_hom _ _ fun j => by simp [δ]
  have h' := left_lift_eq (MonoidAlgebra ℤ G) x (MonoidHom.id G)
    (fun j => single (x j) (1 : ℤ) - 1) w
  simp only [MonoidHom.id_apply, mapDomainRingHom_id, RingHom.id_apply, smul_eq_mul] at h'
  rw [← h', show (FreeGroup.lift fun j =>
    (⟨Multiplicative.ofAdd (single (x j) (1 : ℤ) - 1), x j⟩ : E)) w = δ (FreeGroup.lift x w) from
    DFunLike.congr_fun h.symm w]
  rfl

theorem ker_rightHom_commutator_eq_bot :
    ⁅(SemidirectProduct.rightHom (φ := moduleAut V) : _ →* S).ker,
      (SemidirectProduct.rightHom (φ := moduleAut V) : _ →* S).ker⁆ = ⊥ := by
  rw [← le_bot_iff, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  simp only [MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right] at ha hb
  ext <;> simp [ha, hb, add_comm]

section

variable {B : Type*} [Group B] {k : Type*} [DecidableEq k] (f : FreeGroup k →* B) (q : B →* G)
  (x' : n → B) (hgen : Subgroup.closure (Set.range x') = ⊤) {β : G →* S}
  (htop : f.range ⊔ ⁅(β.comp q).ker, (β.comp q).ker⁆ = ⊤)
  (hker : ⁅(β.comp q).ker, (β.comp q).ker⁆.comap f ≤
    ⁅(β.comp q).ker.comap f, (β.comp q).ker.comap f⁆)

include htop hker in
/-- **Existence of derivations.** A column over the group ring of `S` takes the rows of the free
generators to a unit vector and kills the rows of the relations. -/
theorem exists_derivation (i : k) :
    ∃ v : n → MonoidAlgebra ℤ S, ∀ w : FreeGroup n,
      (∀ l, FreeGroup.lift x' w = f (FreeGroup.of l) →
        ∑ j, mapDomainRingHom ℤ β (foxRow (q ∘ x') w j) * v j = if l = i then 1 else 0) ∧
      (FreeGroup.lift x' w = 1 →
        ∑ j, mapDomainRingHom ℤ β (foxRow (q ∘ x') w j) * v j = 0) := by
  classical
  let W := MonoidAlgebra ℤ S
  let E := Multiplicative W ⋊[moduleAut W] S
  obtain ⟨γ, ⟨hγ, hπ⟩, -⟩ := f.existsUnique_lift_of_sup_commutator (β.comp q)
    (SemidirectProduct.rightHom : E →* S) (ker_rightHom_commutator_eq_bot W) htop hker
    (FreeGroup.lift fun l =>
      (⟨Multiplicative.ofAdd (if l = i then 1 else 0), β (q (f (.of l)))⟩ : E))
    (FreeGroup.ext_hom _ _ fun l => by simp)
  have e : γ.comp (FreeGroup.lift x') = FreeGroup.lift fun j =>
      (⟨(γ (x' j)).left, β (q (x' j))⟩ : E) := FreeGroup.ext_hom _ _ fun j => by
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact SemidirectProduct.ext rfl (DFunLike.congr_fun hπ (x' j))
  refine ⟨fun j => (γ (x' j)).left.toAdd, fun w => ?_⟩
  have h : (γ (FreeGroup.lift x' w)).left.toAdd =
      ∑ j, mapDomainRingHom ℤ β (foxRow (q ∘ x') w j) * (γ (x' j)).left.toAdd := by
    rw [← MonoidHom.comp_apply γ, e]
    exact left_lift_eq W (q ∘ x') β (fun j => (γ (x' j)).left.toAdd) w
  refine ⟨fun l hl => ?_, fun h1 => ?_⟩
  · rw [← h, hl, ← MonoidHom.comp_apply γ, hγ, FreeGroup.lift_apply_of]
    rfl
  · rw [← h, h1, map_one]
    rfl

omit [DecidableEq k] in
include hgen htop in
/-- **Uniqueness of derivations.** The rows of the free generators and of the relations span every
unit vector over the group ring of `S`. -/
theorem single_mem_span_foxRow (j : n) :
    (Pi.single j 1 : n → MonoidAlgebra ℤ S) ∈ Submodule.span (MonoidAlgebra ℤ S)
      {ρ | ∃ w : FreeGroup n, ((∃ l, FreeGroup.lift x' w = f (FreeGroup.of l)) ∨
          FreeGroup.lift x' w = 1) ∧
        ρ = fun i => mapDomainRingHom ℤ β (foxRow (q ∘ x') w i)} := by
  classical
  set N := Submodule.span (MonoidAlgebra ℤ S)
      {ρ : n → MonoidAlgebra ℤ S | ∃ w : FreeGroup n,
        ((∃ l, FreeGroup.lift x' w = f (FreeGroup.of l)) ∨ FreeGroup.lift x' w = 1) ∧
        ρ = fun i => mapDomainRingHom ℤ β (foxRow (q ∘ x') w i)} with hN
  let V := (n → MonoidAlgebra ℤ S) ⧸ N
  let E := Multiplicative V ⋊[moduleAut V] S
  let Ψ : FreeGroup n →* E := FreeGroup.lift fun i =>
    ⟨Multiplicative.ofAdd (Submodule.Quotient.mk (Pi.single i 1)), β (q (x' i))⟩
  have hΨr : ∀ w, (Ψ w).right = β (q (FreeGroup.lift x' w)) := fun w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp Ψ)
      ((β.comp q).comp (FreeGroup.lift x')) fun i => by simp [Ψ]) w
  have hΨ : ∀ w, (∃ l, FreeGroup.lift x' w = f (FreeGroup.of l)) ∨ FreeGroup.lift x' w = 1 →
      (Ψ w).left.toAdd = 0 := fun w hw => by
    refine (left_lift_eq V (q ∘ x') β (fun i => Submodule.Quotient.mk (Pi.single i 1)) w).trans ?_
    change ∑ i, _ • N.mkQ (Pi.single i 1) = 0
    simp only [← map_smul, ← map_sum]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span ⟨w, hw, ?_⟩
    funext i
    simp [Pi.single_apply]
  have hsurj : Function.Surjective (FreeGroup.lift x') := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, hgen]
  have hle : (FreeGroup.lift x').ker ≤ Ψ.ker := fun w hw => by
    rw [MonoidHom.mem_ker] at hw ⊢
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective (hΨ w (.inr hw))) ?_
    rw [hΨr, hw, map_one, map_one, SemidirectProduct.one_right]
  let γ : B →* E := (FreeGroup.lift x').liftOfSurjective hsurj ⟨Ψ, hle⟩
  have hγ : ∀ w, γ (FreeGroup.lift x' w) = Ψ w := fun w =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨Ψ, hle⟩ w
  let γ₀ : B →* E := SemidirectProduct.inr.comp (β.comp q)
  have hγγ : γ = γ₀ := by
    have hπ : ∀ δ : B →* E, (SemidirectProduct.rightHom : E →* S).comp δ = β.comp q →
        ⁅(β.comp q).ker, (β.comp q).ker⁆ ≤ δ.ker := fun δ hδ => by
      rw [← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, eq_bot_iff,
        ← ker_rightHom_commutator_eq_bot V]
      refine Subgroup.commutator_mono ?_ ?_ <;>
        · rintro _ ⟨b, hb, rfl⟩
          exact (DFunLike.congr_fun hδ b).trans hb
    refine MonoidHom.eq_of_comp_eq_of_sup_commutator f htop
      (FreeGroup.ext_hom _ _ fun l => ?_) (hπ γ (MonoidHom.ext fun b => ?_))
      (hπ γ₀ (MonoidHom.ext fun b => by simp [γ₀]))
    · obtain ⟨w, hw⟩ := hsurj (f (FreeGroup.of l))
      rw [MonoidHom.comp_apply, ← hw, hγ]
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
      · rw [hΨ w (.inl ⟨l, hw⟩)]
        simp [γ₀]
      · simp [hΨr, hw, γ₀]
    · obtain ⟨w, rfl⟩ := hsurj b
      simp [hγ, hΨr]
  have h := hγ (FreeGroup.of j)
  rw [FreeGroup.lift_apply_of, hγγ] at h
  have h' := congrArg (fun e : E => e.left.toAdd) h
  simp only [Ψ, γ₀, FreeGroup.lift_apply_of, MonoidHom.comp_apply, SemidirectProduct.left_inr,
    toAdd_one, toAdd_ofAdd] at h'
  exact (Submodule.Quotient.mk_eq_zero _).1 h'.symm

end

end TwistedAlexanderB.Detection
