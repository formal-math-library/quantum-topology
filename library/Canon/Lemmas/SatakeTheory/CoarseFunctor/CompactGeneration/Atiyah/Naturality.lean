/-
Derivations of families of torsors composed with maps of families.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Basic

/-!
# Composition of derivations and maps of families

A derivation along a map of families can be followed by a map of families and preceded by one.
So the Atiyah algebras of the source and of the target both map to the derivations along a map.

* `SatakeTheory.CoarseFunctor.FamilyDerivation.postcomp`,
  `SatakeTheory.CoarseFunctor.FamilyDerivation.precomp`: the compositions.
* `SatakeTheory.CoarseFunctor.FamilyDerivation.ofSource`,
  `SatakeTheory.CoarseFunctor.FamilyDerivation.ofTarget`: the maps from the Atiyah algebras.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

namespace IsTorsorDerivation

variable {B B' B'' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [CommRing B''] [Algebra k B''] {ψ : B →ₐ[k] B'} {ψ' : B' →ₐ[k] B''} {χ : B →ₐ[k] B''}
  {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {P'' : AffineTorsor k H B''}
  {g : AffineTorsor.Hom ψ P P'} {g' : AffineTorsor.Hom ψ' P' P''} {e : AffineTorsor.Hom χ P P''}

/-- An equivariant derivation followed by a map of torsors. -/
theorem postcomp (he : ∀ a, e.toAlgHom a = g'.toAlgHom (g.toAlgHom a)) {d : B →ₗ[k] B'}
    {δ : P →ₗ[k] P'} (h : IsTorsorDerivation g d δ) :
    IsTorsorDerivation e (ψ'.toLinearMap ∘ₗ d) (g'.toAlgHom.toLinearMap ∘ₗ δ) where
  leibniz a b := by simp [h.leibniz, he]
  isEquivariant := g'.isEquivariant.comp h.isEquivariant
  apply_algebraMap b := by simp [h.apply_algebraMap, g'.map_algebraMap]

/-- An equivariant derivation preceded by a map of torsors. -/
theorem precomp (he : ∀ a, e.toAlgHom a = g'.toAlgHom (g.toAlgHom a)) {d : B' →ₗ[k] B''}
    {δ : P' →ₗ[k] P''} (h : IsTorsorDerivation g' d δ) :
    IsTorsorDerivation e (d ∘ₗ ψ.toLinearMap) (δ ∘ₗ g.toAlgHom.toLinearMap) where
  leibniz a b := by simp [h.leibniz, he]
  isEquivariant := h.isEquivariant.comp g.isEquivariant
  apply_algebraMap b := by simp [h.apply_algebraMap, g.map_algebraMap]

end IsTorsorDerivation

namespace FamilyDerivation

variable {C : TwoChartCurve k} {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing R''] [Algebra k R''] {f : R →ₐ[k] R'} {f' : R' →ₐ[k] R''}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''}
  {h : TwoChartTorsor.Hom f T T'} {h' : TwoChartTorsor.Hom f' T' T''}

/-- A derivation along a map of families followed by a map of families. -/
def postcomp (h' : TwoChartTorsor.Hom f' T' T'') (x : FamilyDerivation h) :
    FamilyDerivation (h'.comp h) where
  base := f'.toLinearMap ∘ₗ x.base
  map₀ := h'.map₀.toLinearMap ∘ₗ x.map₀
  map₁ := h'.map₁.toLinearMap ∘ₗ x.map₁
  map := h'.map.toLinearMap ∘ₗ x.map
  leibniz a b := by simp [x.leibniz]
  isDerivation₀ := by
    rw [LinearMap.rTensor_comp]
    exact x.isDerivation₀.postcomp (g' := h'.hom₀) fun _ ↦ rfl
  isDerivation₁ := by
    rw [LinearMap.rTensor_comp]
    exact x.isDerivation₁.postcomp (g' := h'.hom₁) fun _ ↦ rfl
  isDerivation := by
    rw [LinearMap.rTensor_comp]
    exact x.isDerivation.postcomp (g' := h'.homOverlap) fun _ ↦ rfl
  map_ι₀ a := (congrArg h'.map (x.map_ι₀ a)).trans (DFunLike.congr_fun h'.comm₀ _)
  map_ι₁ a := (congrArg h'.map (x.map_ι₁ a)).trans (DFunLike.congr_fun h'.comm₁ _)

/-- A derivation along a map of families preceded by a map of families. -/
def precomp (x : FamilyDerivation h') (h : TwoChartTorsor.Hom f T T') :
    FamilyDerivation (h'.comp h) where
  base := x.base ∘ₗ f.toLinearMap
  map₀ := x.map₀ ∘ₗ h.map₀.toLinearMap
  map₁ := x.map₁ ∘ₗ h.map₁.toLinearMap
  map := x.map ∘ₗ h.map.toLinearMap
  leibniz a b := by simp [x.leibniz]
  isDerivation₀ := by
    rw [LinearMap.rTensor_comp]
    exact x.isDerivation₀.precomp (g := h.hom₀) fun _ ↦ rfl
  isDerivation₁ := by
    rw [LinearMap.rTensor_comp]
    exact x.isDerivation₁.precomp (g := h.hom₁) fun _ ↦ rfl
  isDerivation := by
    rw [LinearMap.rTensor_comp]
    exact x.isDerivation.precomp (g := h.homOverlap) fun _ ↦ rfl
  map_ι₀ a := (congrArg x.map (DFunLike.congr_fun h.comm₀ a)).trans (x.map_ι₀ _)
  map_ι₁ a := (congrArg x.map (DFunLike.congr_fun h.comm₁ a)).trans (x.map_ι₁ _)

/-- A map of families on the parameters. -/
theorem _root_.HopfAlgebra.AffineTorsor.Hom.apply_paramHom {A : Type u} [CommRing A] [Algebra k A]
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P') (r : R) :
    g.toAlgHom (paramHom P r) = paramHom P' (f r) :=
  (g.map_algebraMap _).trans (congrArg (algebraMap _ P') (by simp))

/-- A derivation of the source of a map of families followed by the map. -/
def ofSource (h : TwoChartTorsor.Hom f T T') : Atiyah T →ₛₗ[f.toRingHom] FamilyDerivation h where
  toFun x := x.postcomp h
  map_add' _ _ := FamilyDerivation.ext (LinearMap.ext fun _ ↦ map_add f _ _)
    (LinearMap.ext fun _ ↦ map_add h.map₀ _ _) (LinearMap.ext fun _ ↦ map_add h.map₁ _ _)
    (LinearMap.ext fun _ ↦ map_add h.map _ _)
  map_smul' r _ := FamilyDerivation.ext (LinearMap.ext fun _ ↦ map_mul f _ _)
    (LinearMap.ext fun _ ↦ (map_mul h.map₀ _ _).trans
      (congrArg (· * _) (h.hom₀.apply_paramHom r)))
    (LinearMap.ext fun _ ↦ (map_mul h.map₁ _ _).trans
      (congrArg (· * _) (h.hom₁.apply_paramHom r)))
    (LinearMap.ext fun _ ↦ (map_mul h.map _ _).trans
      (congrArg (· * _) (h.homOverlap.apply_paramHom r)))

/-- A derivation of the target of a map of families preceded by the map. -/
def ofTarget (h : TwoChartTorsor.Hom f T T') : Atiyah T' →ₗ[R'] FamilyDerivation h where
  toFun x := x.precomp h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (h) in
/-- Brackets of related elements are related. -/
theorem ofSource_lie {x y : Atiyah T} {x' y' : Atiyah T'} (hx : ofSource h x = ofTarget h x')
    (hy : ofSource h y = ofTarget h y') : ofSource h ⁅x, y⁆ = ofTarget h ⁅x', y'⁆ := by
  have hb : ∀ {x : Atiyah T} {x' : Atiyah T'}, ofSource h x = ofTarget h x' → ∀ r,
      f (x.base r) = x'.base (f r) := fun e r ↦ LinearMap.congr_fun (congrArg base e) r
  have h₀ : ∀ {x : Atiyah T} {x' : Atiyah T'}, ofSource h x = ofTarget h x' → ∀ r,
      h.map₀ (x.map₀ r) = x'.map₀ (h.map₀ r) := fun e r ↦ LinearMap.congr_fun (congrArg map₀ e) r
  have h₁ : ∀ {x : Atiyah T} {x' : Atiyah T'}, ofSource h x = ofTarget h x' → ∀ r,
      h.map₁ (x.map₁ r) = x'.map₁ (h.map₁ r) := fun e r ↦ LinearMap.congr_fun (congrArg map₁ e) r
  have h₂ : ∀ {x : Atiyah T} {x' : Atiyah T'}, ofSource h x = ofTarget h x' → ∀ r,
      h.map (x.map r) = x'.map (h.map r) := fun e r ↦ LinearMap.congr_fun (congrArg map e) r
  refine FamilyDerivation.ext (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)
    (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)
  · show f (x.base (y.base a) - y.base (x.base a)) =
      x'.base (y'.base (f a)) - y'.base (x'.base (f a))
    rw [map_sub, hb hx, hb hy, hb hy, hb hx]
  · show h.map₀ (x.map₀ (y.map₀ a) - y.map₀ (x.map₀ a)) =
      x'.map₀ (y'.map₀ (h.map₀ a)) - y'.map₀ (x'.map₀ (h.map₀ a))
    rw [map_sub, h₀ hx, h₀ hy, h₀ hy, h₀ hx]
  · show h.map₁ (x.map₁ (y.map₁ a) - y.map₁ (x.map₁ a)) =
      x'.map₁ (y'.map₁ (h.map₁ a)) - y'.map₁ (x'.map₁ (h.map₁ a))
    rw [map_sub, h₁ hx, h₁ hy, h₁ hy, h₁ hx]
  · show h.map (x.map (y.map a) - y.map (x.map a)) =
      x'.map (y'.map (h.map a)) - y'.map (x'.map (h.map a))
    rw [map_sub, h₂ hx, h₂ hy, h₂ hy, h₂ hx]

end FamilyDerivation

end SatakeTheory.CoarseFunctor
