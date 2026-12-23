/-
Change of parameters and change of frames for the vector bundles that generate.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodBundle
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The good bundles of two charts over their coproduct

The good bundles commute with change of parameters, with the actions of compatible derivations, and
depend on the frame and on the form of the root line only up to horizontal isomorphism.

* `SatakeTheory.CoarseFunctor.exists_tensorPower_baseChangeEquiv`: tensor powers and change of
  parameters.
* `SatakeTheory.CoarseFunctor.logLie`: logarithmic derivatives.
* `SatakeTheory.CoarseFunctor.GoodBundle.exists_baseChangeEquiv`: change of parameters.
* `SatakeTheory.CoarseFunctor.GoodBundle.exists_linearEquiv`: change of frames.
-/

noncomputable section

universe u v

open TensorProduct
open ClassicalLanglands (IsFlatConnection)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor IsSelfPairing)

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor

section TensorPower

variable {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A'] {L L' : Type v} [LieRing L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRing L'] [Module A' L']
  [LieRingModule L' A'] [LieRinehartRing A' L'] {E E' : Type u} [AddCommGroup E] [Module A E]
  [LieRingModule L E] [IsFlatConnection A L E] [AddCommGroup E'] [Module A' E']
  [LieRingModule L' E'] [IsFlatConnection A' L' E']

/-- Tensor powers commute with change of parameters, with the actions of compatible elements. -/
theorem exists_tensorPower_baseChangeEquiv {S : L → L' → Prop}
    (hS : ∀ x x', S x x' → ∀ a : A, ⁅x', algebraMap A A' a⁆ = algebraMap A A' ⁅x, a⁆)
    (e : A' ⊗[A] E ≃ₗ[A'] E')
    (he : ∀ x x', S x x' → ∀ r t, ⁅x', e (r ⊗ₜ t)⁆ = e (⁅x', r⁆ ⊗ₜ t + r ⊗ₜ ⁅x, t⁆)) (j : ℕ) :
    ∃ e' : A' ⊗[A] TensorPower A L E j ≃ₗ[A'] TensorPower A' L' E' j,
      ∀ x x', S x x' → ∀ r t, ⁅x', e' (r ⊗ₜ t)⁆ = e' (⁅x', r⁆ ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
  induction j with
  | zero =>
    have h₀ (x : L) (x' : L') (h : S x x') (r : A') (t : A) :
        ⁅x', AlgebraTensorModule.rid A A' A' (r ⊗ₜ t)⁆ =
          AlgebraTensorModule.rid A A' A' (⁅x', r⁆ ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
      simp only [map_add, AlgebraTensorModule.rid_tmul, Algebra.smul_def,
        LieRinehartRing.leibniz_mul_right, hS x x' h]
      simp [mul_comm]
    exact ⟨AlgebraTensorModule.rid A A' A', h₀⟩
  | succ j ih =>
    obtain ⟨f, hf⟩ := ih
    let F : A' ⊗[A] (E ⊗[A] TensorPower A L E j) ≃ₗ[A'] E' ⊗[A'] TensorPower A' L' E' j :=
      AlgebraTensorModule.distribBaseChange A A' E (TensorPower A L E j) ≪≫ₗ
        TensorProduct.congr e f
    have hF (r : A') (s : E) (t : TensorPower A L E j) :
        F (r ⊗ₜ (s ⊗ₜ t)) = e (r ⊗ₜ s) ⊗ₜ f (1 ⊗ₜ t) := by
      simp [F, AlgebraTensorModule.distribBaseChange_tmul]
    have h₀ (x : L) (x' : L') (h : S x x') (r : A') (t : E ⊗[A] TensorPower A L E j) :
        ⁅x', F (r ⊗ₜ t)⁆ = F (⁅x', r⁆ ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
      have h1 : ⁅x', (1 : A')⁆ = 0 := by
        simpa using LieRinehartRing.leibniz_mul_right x' (1 : A') 1
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht =>
        simp only [tmul_add, map_add, lie_add, hs, ht]
        exact add_add_add_comm _ _ _ _
      | tmul s t =>
        rw [hF, Point.lie_tmul, he x x' h, hf x x' h, h1, Point.lie_tmul]
        simp only [map_add, tmul_add, add_tmul, hF, zero_tmul, zero_add]
        exact add_assoc _ _ _
    exact ⟨F, h₀⟩

/-- Twists commute with change of parameters, with the actions of compatible elements on which the
forms agree. -/
theorem exists_twist_baseChangeEquiv {S : L → L' → Prop} (e : A' ⊗[A] E ≃ₗ[A'] E')
    (he : ∀ x x', S x x' → ∀ r t, ⁅x', e (r ⊗ₜ t)⁆ = e (⁅x', r⁆ ⊗ₜ t + r ⊗ₜ ⁅x, t⁆))
    (φ : closedForms A L) (φ' : closedForms A' L') :
    ∃ e' : A' ⊗[A] Twist φ E ≃ₗ[A'] Twist φ' E', ∀ x x', S x x' →
      algebraMap A A' (φ.1 x) = φ'.1 x' →
        ∀ r t, ⁅x', e' (r ⊗ₜ t)⁆ = e' (⁅x', r⁆ ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
  let F : A' ⊗[A] Twist φ E ≃ₗ[A'] Twist φ' E' :=
    (toTwist φ E).symm.baseChange A A' _ _ ≪≫ₗ e ≪≫ₗ toTwist φ' E'
  have hF (r : A') (t : E) : F (r ⊗ₜ toTwist φ E t) = toTwist φ' E' (e (r ⊗ₜ t)) := rfl
  refine ⟨F, fun x x' h hφ r t ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (toTwist φ E).surjective t
  have h₁ : e (r ⊗ₜ (φ.1 x • t)) = φ'.1 x' • e (r ⊗ₜ t) := by
    rw [← hφ, ← map_smul, smul_tmul', algebraMap_smul, smul_tmul]
  simp only [hF, lie_toTwist, he x x' h, map_add, tmul_add, h₁, add_assoc]

/-- The logarithmic derivatives of units. -/
def logLie (x : L) : Aˣ →* Multiplicative A :=
  MonoidHom.mk' (fun u ↦ .ofAdd ((u⁻¹ : Aˣ) * ⁅x, (u : A)⁆)) fun u v ↦ by
    rw [← ofAdd_add, mul_inv, Units.val_mul, Units.val_mul, LieRinehartRing.leibniz_mul_right,
      smul_eq_mul]
    refine congrArg Multiplicative.ofAdd ?_
    linear_combination ((v⁻¹ : Aˣ) * ⁅x, (v : A)⁆) * u.inv_mul +
      ((u⁻¹ : Aˣ) * ⁅x, (u : A)⁆) * v.inv_mul

/-- The characteristic property of the logarithmic derivative. -/
theorem toAdd_logLie_eq_iff {x : L} {u : Aˣ} {a : A} :
    (logLie x u).toAdd = a ↔ ⁅x, (u : A)⁆ = a * u := by
  rw [mul_comm a]
  exact Units.inv_mul_eq_iff_eq_mul u

/-- Forms that differ by a logarithmic derivative give isomorphic twists. -/
theorem exists_twist_equiv (φ ψ : closedForms A L) (u : Aˣ)
    (hu : ∀ x, (logLie x u).toAdd = φ.1 x - ψ.1 x) :
    ∃ e : Twist φ E ≃ₗ[A] Twist ψ E, ∀ (x : L) t, e ⁅x, t⁆ = ⁅x, e t⁆ := by
  let e : Twist φ E ≃ₗ[A] Twist ψ E :=
    (toTwist φ E).symm ≪≫ₗ LinearEquiv.smulOfUnit u ≪≫ₗ toTwist ψ E
  have he (t : E) : e (toTwist φ E t) = toTwist ψ E ((u : A) • t) := rfl
  refine ⟨e, fun x t ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (toTwist φ E).surjective t
  rw [lie_toTwist, he, he, lie_toTwist, IsFlatConnection.lie_smul, toAdd_logLie_eq_iff.1 (hu x),
    smul_add, smul_smul, smul_smul]
  refine congrArg (toTwist ψ E) ?_
  module

end TensorPower

namespace GoodBundle

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {a a' : ℕ} {m m' : ℤ}
  {v : Fin a → T.P₀.rows c × T.P₁.rows c} {v' : Fin a' → T.P₀.rows c × T.P₁.rows c}

/-- **Good bundles commute with change of parameters**, with the actions of compatible
derivations. -/
theorem exists_baseChangeEquiv (hc : FDComod.IsComatrix (k := k) c) [Algebra R R']
    [IsScalarTower k R R'] (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T')
    (hv : T.IsFrame c m v) (hv' : T'.IsFrame c m (h.mapPair ∘ v)) (χ : closedForms R (Atiyah T))
    (χ' : closedForms R' (Atiyah T')) (I : Ideal C.A₀) (i : ℤ) (l j : ℕ) :
    ∃ e : R' ⊗[R] GoodBundle hv χ I i l j ≃ₗ[R'] GoodBundle hv' χ' I i l j,
      ∀ (x : Atiyah T) (x' : Atiyah T'),
        FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h x' →
        algebraMap R R' (χ.1 x) = χ'.1 x' →
        ∀ r t, ⁅x', e (r ⊗ₜ t)⁆ = e (x'.base r ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
  obtain ⟨e₀, he₀⟩ := EvalModule.exists_baseChangeEquiv h.hom₀ hc I
  let S (x : Atiyah T) (x' : Atiyah T') : Prop :=
    FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h x'
  have hS (x : Atiyah T) (x' : Atiyah T') (hx : S x x') (r : R) :
      ⁅x', algebraMap R R' r⁆ = algebraMap R R' ⁅x, r⁆ :=
    congrArg (fun y : FamilyDerivation h ↦ y.base r) hx.symm
  have he (x : Atiyah T) (x' : Atiyah T') (hx : S x x') (r : R') (t : EvalModule T.P₀ c I) :
      ⁅x', e₀ (r ⊗ₜ t)⁆ = e₀ (⁅x', r⁆ ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
    have h₁ : ⁅x', EvalModule.map h.hom₀ t⁆ = EvalModule.map h.hom₀ ⁅x, t⁆ :=
      (FamilyDerivation.ofTarget_eval₀ x' t).symm.trans
        ((congrArg (fun y : FamilyDerivation h ↦ y.eval₀ t) hx.symm).trans
          (FamilyDerivation.ofSource_eval₀ x t))
    rw [he₀, IsFlatConnection.lie_smul, h₁, map_add, he₀, he₀]
  have key := exists_tensorPower_baseChangeEquiv (A := R) (A' := R') (L := Atiyah T)
    (L' := Atiyah T') (S := S) hS e₀ he j
  obtain ⟨f, hf⟩ := key
  have key := exists_twist_baseChangeEquiv (A := R) (A' := R') (L := Atiyah T) (L' := Atiyah T')
    (S := S) f hf (goodForm hv χ i l) (goodForm hv' χ' i l)
  obtain ⟨F, hF⟩ := key
  refine ⟨F, fun x x' hx hχ ↦ hF x x' hx ?_⟩
  refine (map_sub (algebraMap R R') (i • χ.1 x) ((2 * l) • (frameTrace hv).1 x)).trans ?_
  have h₁ : algebraMap R R' ((frameTrace hv).1 x) = (frameTrace hv').1 x' :=
    map_frameTrace hv hv' hx
  rw [map_zsmul, map_nsmul, hχ, h₁]
  rfl

/-- **Frames of two twists of one family**, and forms that differ by the logarithmic derivative of a
unit, give isomorphic good bundles. -/
theorem exists_linearEquiv [Infinite k] (hc : FDComod.IsComatrix (k := k) c)
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) (hT : Function.Surjective (T.cech c m))
    (hv : T.IsFrame c m v) (hT' : Function.Surjective (T.cech c m')) (hv' : T.IsFrame c m' v')
    {χ χ' : closedForms R (Atiyah T)} {u : R} (hu : IsUnit u)
    (hχ : ∀ x : Atiyah T, x.base u = (χ'.1 x - χ.1 x) * u) (I : Ideal C.A₀) (i : ℤ) (l j : ℕ) :
    ∃ e : GoodBundle hv χ I i l j ≃ₗ[R] GoodBundle hv' χ' I i l j, ∀ (x : Atiyah T) t,
      e ⁅x, t⁆ = ⁅x, e t⁆ := by
  obtain ⟨g, hg, h⟩ := exists_isUnit_frameTrace_sub hc hσ hT hv hT' hv'
  refine exists_twist_equiv _ _ (hu.unit ^ (-i) * hg.unit ^ l) fun x ↦ ?_
  rw [map_mul, map_zpow, map_pow, toAdd_mul, toAdd_zpow, toAdd_pow,
    toAdd_logLie_eq_iff.2 (hχ x : ⁅x, (hu.unit : R)⁆ = _),
    toAdd_logLie_eq_iff.2 (h x : ⁅x, (hg.unit : R)⁆ = _)]
  show _ = i • χ.1 x - (2 * l) • (frameTrace hv).1 x -
    (i • χ'.1 x - (2 * l) • (frameTrace hv').1 x)
  simp only [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end GoodBundle

end SatakeTheory.CoarseFunctor
