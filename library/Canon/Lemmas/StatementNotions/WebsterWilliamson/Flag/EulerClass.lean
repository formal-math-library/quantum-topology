import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ChernProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.LineSumClasses

/-!
# The Euler class of a sum of line bundles

The Euler class of a sum of line bundles is the product of their Chern classes.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.euler`: the Euler class of a family of characters.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.twistMap_euler`: inverse images.
* `WebsterWilliamson.QuotientStack.ChernClasses.chern_comp_euler`: the Euler class commutes with the
  Chern classes.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack.ChernClasses

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (C : ChernClasses.{w} k F ℓ)

/-- The product of the Chern classes of a sequence of characters. -/
def euler : ∀ {n : ℕ} (_ : Fin n → Character S) {b b' : ℤ} (_ : b + n = b'),
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b)
      (constantSheaf F ℓ ∅ b') (2 * n)
  | 0, _, b, _, h => Ext.mk₀ (eqToHom (congrArg (constantSheaf F ℓ ∅) ((add_zero b).symm.trans h)))
  | n + 1, χ, b, b', h => (euler (χ ∘ Fin.castSucc) (b' := b' - 1) (by push_cast at h; lia)).comp
      (C.chern (χ (Fin.last n)) (sub_add_cancel b' 1)) (by lia)

variable {n : ℕ} (χ : Fin n → Character S) {b b' : ℤ} (h : b + n = b')

theorem euler_mem_multiples : C.euler χ h ∈ C.multiples (constantSheaf F ℓ ∅ b) χ b' (2 * n) := by
  induction n generalizing b' with
  | zero => trivial
  | succ n ih => exact .inr ⟨_, _, sub_add_cancel b' 1, by lia, _, ih _ _, rfl⟩

/-- The inverse image of the Euler class. -/
theorem twistMap_euler {φ : Map S T} (hφ : φ.IsSmooth) (χ : Fin n → Character T) :
    twistMap hφ b b' (2 * n) (C.euler χ h) = C.euler (fun i ↦ (χ i).pullback φ) h := by
  induction n generalizing b' with
  | zero =>
    obtain rfl : b = b' := (add_zero b).symm.trans h
    exact extMap_mk₀ ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (u := 𝟙 _) (u' := 𝟙 _) (by simp)
  | succ n ih =>
    refine (twistMap_comp hφ _ _ _).trans ?_
    rw [ih, twistMap_chern_one]
    rfl

/-- The Euler class commutes with the Chern classes. -/
theorem chern_comp_euler [IsAlgClosed F] (ψ : Character S) {a a' : ℤ} (ha : b + 1 = a)
    (ha' : b' + 1 = a') (h' : a + n = a') {m : ℕ} (hm : 2 + 2 * n = m) :
    (C.chern ψ ha).comp (C.euler χ h') hm =
      (C.euler χ h).comp (C.chern ψ ha') (by lia) := by
  induction n generalizing b' a' m with
  | zero =>
    obtain rfl : b = b' := (add_zero b).symm.trans h
    obtain rfl : a = a' := (add_zero a).symm.trans h'
    subst hm
    exact (Ext.comp_mk₀_id _).trans (Ext.mk₀_id_comp _).symm
  | succ n ih =>
    obtain rfl : b' = a' - 1 := by lia
    have h₁ : b + n = a' - 1 - 1 := by push_cast at h; lia
    have h₂ : a + n = a' - 1 := by push_cast at h'; lia
    have h₃ := C.chern_comp_chern ψ (χ (Fin.last n)) (sub_add_cancel (a' - 1) 1) ha' rfl
    refine (Ext.comp_assoc (C.chern ψ ha) (C.euler _ h₂) (C.chern (χ (Fin.last n)) _) rfl _
      (by lia)).symm.trans ?_
    rw [ih _ h₁ (sub_add_cancel _ 1) h₂, Ext.comp_assoc (C.euler _ h₁) _ _ _ rfl (by lia), h₃]
    exact (Ext.comp_assoc (C.euler _ h₁) _ _ _ rfl (by lia)).symm

end WebsterWilliamson.QuotientStack.ChernClasses
