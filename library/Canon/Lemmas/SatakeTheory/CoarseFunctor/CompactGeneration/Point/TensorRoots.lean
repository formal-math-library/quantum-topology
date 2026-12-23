import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TensorConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.WeightsExact

/-!
# Roots of an element of a Lie–Rinehart ring on a tensor product

If an element of a Lie–Rinehart ring acts on the fibres of two flat connections at a point with
integral generalised eigenvalues, it acts on the fibre of their tensor product with sums of them.

## Main results

* `SatakeTheory.CoarseFunctor.Point.exists_applyRoots_tensor`
-/

universe u v w w'

open scoped TensorProduct Pointwise

open ClassicalLanglands

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Point

/-- The operators with roots subtracted are additive. -/
theorem applyRoots_add {M : Type*} [AddCommGroup M] (T : M →+ M) (l : List ℤ) (v w : M) :
    applyRoots T l (v + w) = applyRoots T l v + applyRoots T l w := by
  induction l generalizing v w with
  | nil => rfl
  | cons a l ih =>
    simp only [applyRoots, ← ih]
    congr 1
    rw [map_add, smul_add]
    abel

/-- An operator on the variable of an additive map, with roots subtracted. -/
theorem applyRoots_precomp {X Z : Type*} [AddCommGroup X] [AddCommGroup Z] {D : X →+ X}
    {P : (X → Z) →+ (X → Z)} (hP : ∀ g x, P g x = g (D x)) (l : List ℤ) (g : X →+ Z) (x : X) :
    applyRoots P l g x = g (applyRoots D l x) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    let g' := g.comp (D - a • AddMonoidHom.id X)
    have h : P g - a • ⇑g = g' := funext fun y => by simp [g', hP]
    rw [applyRoots, h, ih]
    exact congrArg g (map_applyRoots (T := D) (T' := D) (f := D - a • AddMonoidHom.id X)
      (fun y => by simp) l x)

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {E : Type w} [AddCommGroup E] [Module A E] [LieRingModule L E]
  [IsFlatConnection A L E] {N : Type w'} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N]

/-- **Roots on a tensor product** are sums of roots on the factors. -/
theorem exists_applyRoots_tensor {m : Ideal A} {ξ : L} {l₀ l₁ : List ℤ} {S : Set ℤ}
    (hS : ∀ a ∈ l₀, ∀ b ∈ l₁, a + b ∈ S)
    (h₀ : ∀ e : E, applyRoots (lieHom E ξ) l₀ e ∈ (m • ⊤ : Submodule A E))
    (h₁ : ∀ n : N, applyRoots (lieHom N ξ) l₁ n ∈ (m • ⊤ : Submodule A N)) :
    ∃ l : List ℤ, (∀ a ∈ l, a ∈ S) ∧ ∀ t : E ⊗[A] N,
      applyRoots (lieHom (E ⊗[A] N) ξ) l t ∈ (m • ⊤ : Submodule A (E ⊗[A] N)) := by
  let G := E → N → E ⊗[A] N
  let T : G →+ G :=
    { toFun := fun g e n => g ⁅ξ, e⁆ n
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let U : G →+ G :=
    { toFun := fun g e n => g e ⁅ξ, n⁆
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let W : AddSubgroup G :=
    { carrier := {g | ∀ e n, g e n ∈ (m • ⊤ : Submodule A (E ⊗[A] N))}
      zero_mem' := fun _ _ => zero_mem _
      add_mem' := fun h h' e n => add_mem (h e n) (h' e n)
      neg_mem' := fun h e n => neg_mem (h e n) }
  let τ : E →+ N → E ⊗[A] N :=
    { toFun := fun e n => e ⊗ₜ n
      map_zero' := funext fun n => TensorProduct.zero_tmul E n
      map_add' := fun e e' => funext fun n => TensorProduct.add_tmul e e' n }
  have hT : HasRoots W {a | a ∈ l₀} T τ := hasRoots_of_applyRoots_mem (l := l₀) (fun _ => id)
    fun e n => by
      rw [applyRoots_precomp (P := T) (D := lieHom E ξ) (fun _ _ => rfl) l₀ τ e]
      exact Submodule.smul_top_le_comap_smul_top m ((TensorProduct.mk A E N).flip n) (h₀ e)
  have hU : HasRoots W {a | a ∈ l₁} U τ := hasRoots_of_applyRoots_mem (l := l₁) (fun _ => id)
    fun e n => by
      let P : (N → E ⊗[A] N) →+ (N → E ⊗[A] N) :=
        { toFun := fun g n => g ⁅ξ, n⁆
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have h := map_applyRoots (T := U) (T' := P)
        (f := Pi.evalAddMonoidHom (fun _ : E => N → E ⊗[A] N) e) (fun _ => rfl) l₁ τ
      have h' := applyRoots_precomp (P := P) (D := lieHom N ξ) (fun _ _ => rfl) l₁
        (TensorProduct.mk A E N e).toAddMonoidHom n
      have h'' : applyRoots U l₁ τ e n = e ⊗ₜ applyRoots (lieHom N ξ) l₁ n :=
        (congrFun h n).trans h'
      rw [h'']
      exact Submodule.smul_top_le_comap_smul_top m (TensorProduct.mk A E N e) (h₁ n)
  obtain ⟨l, hl, h⟩ := (HasRoots.add_of_commute (W := W) (T := T) (U := U) (fun g hg e n => hg _ _)
    (fun g hg e n => hg _ _) (fun _ => rfl) hT hU).exists_applyRoots_mem
  refine ⟨l, fun a ha => ?_, fun t => ?_⟩
  · obtain ⟨b, hb, c, hc, rfl⟩ := hl a ha
    exact hS b hb c hc
  · induction t using TensorProduct.induction_on with
    | zero =>
      have := applyRoots_add (lieHom (E ⊗[A] N) ξ) l 0 0
      simp only [add_zero, left_eq_add] at this
      rw [this]
      exact zero_mem _
    | tmul e n =>
      let X := E ⊗[A] N
      let R : (X →+ X) →+ (X →+ X) :=
        { toFun := fun φ => φ.comp (lieHom X ξ)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      let P : (X → X) →+ (X → X) :=
        { toFun := fun g t => g ⁅ξ, t⁆
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      let F : (X →+ X) →+ G :=
        { toFun := fun φ e n => φ (e ⊗ₜ n)
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have h₂ := map_applyRoots (T := R) (T' := T + U) (f := F)
        (fun φ => funext fun e => funext fun n => map_add φ (⁅ξ, e⁆ ⊗ₜ n) (e ⊗ₜ ⁅ξ, n⁆)) l
        (AddMonoidHom.id X)
      have h₃ := map_applyRoots (T := R) (T' := P) (f := AddMonoidHom.coeFn X X) (fun _ => rfl) l
        (AddMonoidHom.id X)
      have h₄ := applyRoots_precomp (P := P) (D := lieHom X ξ) (fun _ _ => rfl) l
        (AddMonoidHom.id X) (e ⊗ₜ n)
      have h₅ : applyRoots (lieHom X ξ) l (e ⊗ₜ n) = applyRoots (T + U) l τ e n :=
        h₄.symm.trans ((congrFun h₃ _).symm.trans (congrFun (congrFun h₂ e) n))
      exact h₅ ▸ h e n
    | add x y hx hy => rw [applyRoots_add]; exact add_mem hx hy

end SatakeTheory.CoarseFunctor.Point
