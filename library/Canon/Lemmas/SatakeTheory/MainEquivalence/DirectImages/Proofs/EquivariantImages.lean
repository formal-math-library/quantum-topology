import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.FreeDiagrams
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineFamily

/-!
# Equivariant direct images

A diagram of points over the algebras `B`, `B ⊗ H` and `B ⊗ H ⊗ H` that describes an action of the
group with functions `H` makes the direct image of the affine scheme of `B` an equivariant object.

## Main definitions

* `SatakeTheory.MainEquivalence.equivariantImage`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet TensorProduct DerivedGeometry InfinityCat
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack
open ClassicalLanglands.BunG.TwoChartTorsor (orbitAction valueAtOne)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {α : J ⥤ CommAlgCat.{u} k} {S Y : Prestack k}
  {Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj} {R : CommAlgCat.{u} k}
  {Ψ : Over.mk (nerveMap (StructuredArrow.proj R α ⋙ α) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (prod S Y).obj}
  (D : ∀ z : (prod S Y).points _⦋0⦌, DirectImage (pointSlice.toBase (prod S Y) z))
  (hΨ : Ψ.left ≫ Hom.points (prod.snd S Y) = nerveMap (StructuredArrow.proj R α) ≫ Φ.left)

/-- The maps of direct images are semilinear. -/
theorem isSemilinear_diagramImages {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] {N N' : StructuredArrow R α} (m : N ⟶ N') {i : A ≃ₐ[k] α.obj N.right}
    {i' : A' ≃ₐ[k] α.obj N'.right} {φ : A →ₐ[k] A'}
    (h : ∀ a, (α.map m.right).hom (i a) = i' (φ a)) :
    IsSemilinear ((diagramImages Ψ D).map m) φ ((diagramScalar D hΨ N).comp i.toAlgHom)
      ((diagramScalar D hΨ N').comp i'.toAlgHom) := fun a =>
  (diagramScalar_comp_map D hΨ m (i a)).trans
    (congrArg (fun b => (diagramImages Ψ D).map m ≫ (diagramScalar D hΨ N' b).asHom) (h a))

/-- Changes of parameters to the functions on the group give free extensions. -/
theorem isFreeExtension_comp (hZ : IsPerfectArtinStack (prod S Y)) {H A : Type u} [CommRing H]
    [HopfAlgebra k H] [CommRing A] [Algebra k A] {N N' : StructuredArrow R α} (m : N ⟶ N')
    (i : A ≃ₐ[k] α.obj N.right) (i' : A ⊗[k] H ≃ₐ[k] α.obj N'.right)
    (h : ∀ a, (α.map m.right).hom (i a) = i' (a ⊗ₜ 1)) :
    IsFreeExtension ((diagramImages Ψ D).map m) (((diagramScalar D hΨ N').comp i'.toAlgHom).comp
      (Algebra.TensorProduct.includeRight : H →ₐ[k] A ⊗[k] H)) := by
  have := isFreeExtension_diagramImages D hΨ hZ m
    ((Algebra.TensorProduct.congr i.symm AlgEquiv.refl).trans i') fun b => by
      simp [← h]
  convert this using 2
  exact AlgHom.ext fun x => by simp

variable (hZ : IsPerfectArtinStack (prod S Y)) {H B : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] {ρ : B →ₐ[k] B ⊗[k] H} {N N₂ N₃ : StructuredArrow R α}
  {i : B ≃ₐ[k] α.obj N.right} {i₂ : B ⊗[k] H ≃ₐ[k] α.obj N₂.right}
  {i₃ : (B ⊗[k] H) ⊗[k] H ≃ₐ[k] α.obj N₃.right} (c e : N ⟶ N₂) (c₂ a d : N₂ ⟶ N₃) (r : N₂ ⟶ N)
  (hc : ∀ b, (α.map c.right).hom (i b) = i₂ (b ⊗ₜ 1))
  (he : ∀ b, (α.map e.right).hom (i b) = i₂ (ρ b))
  (hc₂ : ∀ b, (α.map c₂.right).hom (i₂ b) = i₃ (b ⊗ₜ 1))
  (ha : ∀ b, (α.map a.right).hom (i₂ b) = i₃ (Algebra.TensorProduct.map ρ (AlgHom.id k H) b))
  (hd : ∀ b, (α.map d.right).hom (i₂ b) = i₃ (orbitAction (k := k) H B b))
  (hr : ∀ b, (α.map r.right).hom (i₂ b) = i (valueAtOne (k := k) H B b))
  (hca : c ≫ a = e ≫ c₂) (hcd : c ≫ d = c ≫ c₂) (hea : e ≫ a = e ≫ d) (hcr : c ≫ r = 𝟙 N)
  (her : e ≫ r = 𝟙 N)

/-- **Equivariant direct images**: a diagram of points which describes an action of the group makes
the direct image equivariant. -/
def equivariantImage : EquivariantObject ρ (StableHomotopy (isStableCategory_qcoh (prod S Y))) where
  obj := (diagramImages Ψ D).obj N
  functions := (diagramImages Ψ D).obj N₂
  functions₂ := (diagramImages Ψ D).obj N₃
  scalar := (diagramScalar D hΨ N).comp i.toAlgHom
  scalar₁ := (diagramScalar D hΨ N₂).comp i₂.toAlgHom
  scalar₂ := (diagramScalar D hΨ N₃).comp i₃.toAlgHom
  const := (diagramImages Ψ D).map c
  act := (diagramImages Ψ D).map e
  const₁ := (diagramImages Ψ D).map c₂
  act₁ := (diagramImages Ψ D).map a
  mul := (diagramImages Ψ D).map d
  one := (diagramImages Ψ D).map r
  const_semilinear := isSemilinear_diagramImages D hΨ c hc
  act_semilinear := isSemilinear_diagramImages D hΨ e he
  const₁_semilinear := isSemilinear_diagramImages D hΨ c₂ hc₂
  act₁_semilinear := isSemilinear_diagramImages D hΨ a ha
  mul_semilinear := isSemilinear_diagramImages D hΨ d hd
  one_semilinear := isSemilinear_diagramImages D hΨ r hr
  const_act₁ := by rw [← Functor.map_comp, ← Functor.map_comp, hca]
  const_mul := by rw [← Functor.map_comp, ← Functor.map_comp, hcd]
  act_act₁ := by rw [← Functor.map_comp, ← Functor.map_comp, hea]
  const_one := by rw [← Functor.map_comp, hcr, CategoryTheory.Functor.map_id]
  act_one := by rw [← Functor.map_comp, her, CategoryTheory.Functor.map_id]
  isFreeExtension := isFreeExtension_comp D hΨ hZ c i i₂ hc
  isFreeExtension₁ := isFreeExtension_comp D hΨ hZ c₂ i₂ i₃ hc₂

/-- The affine scheme under a point of the diagram, as a family. -/
def diagramFamily (N : StructuredArrow R α)
    {T : StableHomotopy (isStableCategory_qcoh (pointSlice (prod S Y) (objectPoint Ψ N))) ⥤ _}
    (adj : hoPull (diagramSlice Ψ N) ⊣ T) : AffineFamily Y (α.obj N.right) where
  base := pointSlice (prod S Y) (objectPoint Ψ N)
  point := pointSlice.identityPoint _ _
  isStronglyInitial_point := isStronglyInitial_identityPoint _
  proj_point := proj_of_app_eq (diagramSlice_identityPoint hΨ N)
  map := diagramSlice Ψ N
  push := T
  adj := adj
  functions := (diagramFunctions hΨ N).symm

end SatakeTheory.MainEquivalence
