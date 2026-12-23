import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.FormsModel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.PullbackForms
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Spencer complexes corepresent forms on constant Lie algebras

Let a Lie–Rinehart ring `L` over `S` arise by extension of scalars from a Lie–Rinehart ring `G` over
`k`, for example a constant Lie algebra.  Forms on `L` are forms on `G`, so the complex that
corepresents the forms on `L` with values in `E ⊗ K` corepresents those on `G`.

## Main definitions

* `SatakeTheory.CoarseFunctor.Spencer.constantAction`: the action of the constant Lie algebra.
* `SatakeTheory.CoarseFunctor.Spencer.constantModel`: the complex corepresents the forms on it.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm
open SatakeTheory.CoarseFunctor.Fibres
open SatakeTheory.CoarseFunctor.Point (FieldAction)
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule
  SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Spencer

section Forms

variable {k S G L N N' : Type*} [CommRing k] [CommRing S] [Algebra k S] [LieRing G] [Module k G]
  [Module.Finite k G] [Module.Free k G] [LieRing L] [Module S L] [Module k L] [IsScalarTower k S L]
  [AddCommGroup N] [Module S N] [Module k N] [IsScalarTower k S N] [AddCommGroup N'] [Module k N']

/-- **Forms on an extension of scalars** are forms over the smaller ring. -/
theorem bijective_pullbackForm {γ : G →ₗ[k] L} (hγ : IsBaseChange S γ) (j : N ≃ₗ[k] N') (p : ℕ) :
    Function.Bijective (pullbackForm γ j.toLinearMap p : (L [⋀^Fin p]→ₗ[S] N) →+ _) := by
  let b := (Module.Free.chooseBasis k G).reindex (Fintype.equivFin _)
  have hb := hγ.basis_apply b
  refine ⟨fun η η' h => eq_of_pullForm_eq γ b (hγ.basis b) hb fun v =>
    j.injective (DFunLike.congr_fun h v), fun θ =>
      ⟨extendForm j.symm.toLinearMap b (hγ.basis b) θ, AlternatingMap.ext fun v => ?_⟩⟩
  simp [extendForm_apply γ j.symm.toLinearMap b (hγ.basis b) hb θ v]

end Forms

section Model

variable {k S G L D E : Type u} [CommRing k] [CommRing S] [Algebra k S] [LieRing G] [Module k G]
  [LieRingModule G S] [LieRing L] [Module S L] [LieRingModule L S] [LieRinehartRing S L] [Ring D]

/-- The action of a constant Lie ring through its extension of scalars. -/
def constantAction [Module k L] [IsScalarTower k S L] (σ : FieldAction S L D) {γ : G →ₗ[k] L}
    (hlie : ∀ x y, γ ⁅x, y⁆ = ⁅γ x, γ y⁆) (hS : ∀ x (s : S), ⁅γ x, s⁆ = ⁅x, s⁆) :
    ConstantAction k S G D where
  coeff := σ.coeff
  field := σ.field.comp γ.toAddMonoidHom
  field_smul a x := (congrArg σ.field ((γ.map_smul a x).trans
    (algebraMap_smul S a (γ x)).symm)).trans (σ.field_smul _ _)
  field_lie x y := (congrArg σ.field (hlie x y)).trans (σ.field_lie _ _)
  field_mul_coeff x s := by
    rw [← hS]
    exact σ.field_mul_coeff (γ x) s

variable {σ : FieldAction S L D} {ρ : ConstantAction k S G D} (hcoeff : ρ.coeff = σ.coeff)
  [AddCommGroup E] [Module S E]

/-- The flat connection and the representation on a module over the operators. -/
def connectionEquiv (K : ModuleCat.{u} D) : σ.Connection K ≃ₗ[S] ρ.Representation K :=
  { σ.toConnection.symm.trans ρ.toRepresentation with
    map_smul' := fun s κ => congrArg (fun f : S →+* D => ρ.toRepresentation
      (f s • σ.toConnection.symm κ)) hcoeff.symm }

variable [Module k E] [IsScalarTower k S E]

/-- The values of the forms. -/
def valueEquiv (K : ModuleCat.{u} D) : E ⊗[S] σ.Connection K ≃ₗ[k] E ⊗[S] ρ.Representation K :=
  (TensorProduct.congr (.refl S E) (connectionEquiv hcoeff K)).restrictScalars k

/-- It is natural. -/
theorem valueEquiv_lTensor {K K' : ModuleCat.{u} D} (g : K ⟶ K') (t : E ⊗[S] σ.Connection K) :
    valueEquiv (k := k) (ρ := ρ) hcoeff K' ((σ.map g.hom).lTensor E t) =
      (ρ.map g.hom).lTensor E (valueEquiv (k := k) hcoeff K t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul e κ => rfl
  | add s t hs ht => simp only [map_add, hs, ht]

variable [Module k L] {γ : G →ₗ[k] L} (hfield : ∀ x, ρ.field x = σ.field (γ x))
  [LieRingModule L E] [IsFlatConnection S L E] [LieRingModule G E] [IsEquivariantModule S G E]
  (hE : ∀ x (e : E), ⁅γ x, e⁆ = ⁅x, e⁆)

include hfield hE in
/-- It is equivariant. -/
theorem valueEquiv_lie (K : ModuleCat.{u} D) (x : G) (t : E ⊗[S] σ.Connection K) :
    valueEquiv (ρ := ρ) hcoeff K ⁅γ x, t⁆ = ⁅x, valueEquiv (ρ := ρ) hcoeff K t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [lie_zero, map_zero]
  | tmul e κ =>
    have h : connectionEquiv hcoeff K ⁅γ x, κ⁆ = ⁅x, connectionEquiv hcoeff K κ⁆ :=
      congrArg (fun d : D => ρ.toRepresentation (d • σ.toConnection.symm κ)) (hfield x).symm
    rw [Point.lie_tmul, map_add]
    change ⁅γ x, e⁆ ⊗ₜ[S] connectionEquiv hcoeff K κ + e ⊗ₜ connectionEquiv hcoeff K ⁅γ x, κ⁆ =
      ⁅x, e ⊗ₜ[S] connectionEquiv hcoeff K κ⁆
    rw [hE, h, Fibres.lie_tmul]
  | add s t hs ht => simp only [lie_add, map_add, hs, ht]

variable [LieRingModule G k] [LieRinehartRing k G] [IsFlatConnection k G S] [IsFlatConnection k G E]
  [Module.Finite k G] [Module.Free k G] [IsScalarTower k S L] [Module.Finite S L]
  [Module.Projective S L] [Module.Finite S E] [Module.Projective S E]
  (hγ : IsBaseChange S γ) (hlie : ∀ x y, γ ⁅x, y⁆ = ⁅γ x, γ y⁆)

/-- **The Spencer complex** as a complex that corepresents forms on a constant Lie algebra. -/
def constantModel : FormsModel ρ E where
  complex := spencerComplex σ E
  forms p K := (spencerForms σ E p K).trans (AddEquiv.ofBijective
    (pullbackForm γ (valueEquiv hcoeff K).toLinearMap p)
    (bijective_pullbackForm hγ (valueEquiv hcoeff K) p))
  forms_comp p _ K' f g := AlternatingMap.ext fun v =>
    (congrArg (fun θ => valueEquiv (k := k) hcoeff K' (θ fun i => γ (v i)))
      (spencerForms_comp σ p f g)).trans (valueEquiv_lTensor hcoeff g _)
  forms_d p K f := (congrArg (pullbackForm γ (valueEquiv hcoeff K).toLinearMap (p + 1))
    (spencerForms_d σ p f)).trans
      (diff_pullbackForm hlie (valueEquiv_lie hcoeff hfield hE K) p _).symm

end Model

end SatakeTheory.CoarseFunctor.Spencer

end
