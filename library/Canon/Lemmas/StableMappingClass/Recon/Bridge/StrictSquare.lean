/-
Classifying maps of a bundle that lie exactly over that of the base.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Classifying

/-!
# Classifying maps over that of the base

An equivariant map of free quotients along a split surjection of groups commutes exactly with the
classifying maps, for a suitable choice of the classifying map of its source: correct the labels
by the invariant difference, lifted by the splitting.  So the bundle of a simplicial group acting
on a space has a classifying map lying over any classifying map of its base.

## Main results

* `StableMappingClass.Classifying.FreeQuotient.exists_isClassifying_over`.
* `StableMappingClass.Recon.PointAction.exists_classifyingMap_over`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat (vertexOf vertexOf_app)

noncomputable section

namespace StableMappingClass

namespace Classifying.FreeQuotient

universe u

variable {E Q E' Q' : SSet.{u}} {G H : Type u} [Group G] [Group H]

/-- **A classifying map exactly over another**, along a split surjection. -/
theorem exists_isClassifying_over (P : FreeQuotient E Q G) (P' : FreeQuotient E' Q' H)
    (φ : G →* H) (ψ : H →* G) (hψ : φ.comp ψ = MonoidHom.id H) (u : E ⟶ E') (v : Q ⟶ Q')
    (huv : P.proj ≫ v = u ≫ P'.proj)
    (hu : ∀ a x, u.app _ ((P.act a).app (op ⦋0⦌) x) = (P'.act (φ a)).app _ (u.app _ x))
    {f' : Q' ⟶ barSSet H} (hf' : P'.IsClassifying f') :
    ∃ f, P.IsClassifying f ∧ f ≫ barMap φ = v ≫ f' := by
  obtain ⟨c, hc⟩ := P.exists_isLabel
  obtain ⟨c', hc', hfc'⟩ := hf'
  let l : E _⦋0⦌ → G := fun x => c x * ψ ((φ (c x))⁻¹ * c' (u.app _ x))
  have hl : P.IsLabel (MonoidHom.id G) l := fun a x => by
    have h : (φ (c ((P.act a).app _ x)))⁻¹ * c' (u.app _ ((P.act a).app _ x)) =
        (φ (c x))⁻¹ * c' (u.app _ x) := by
      rw [hu, hc', hc, MonoidHom.id_apply, MonoidHom.id_apply, map_mul]
      group
    show c ((P.act a).app _ x) * _ = a * (c x * _)
    rw [h, hc, MonoidHom.id_apply, mul_assoc]
  have hlu : ∀ x, φ (l x) = c' (u.app _ x) := fun x => by
    show φ (c x * ψ _) = _
    rw [map_mul, ← MonoidHom.comp_apply φ ψ, hψ, MonoidHom.id_apply, mul_inv_cancel_left]
  obtain ⟨f, hf⟩ := P.exists_descend hl
  refine ⟨f, ⟨l, hl, hf⟩, ?_⟩
  ext d m
  obtain ⟨x, rfl⟩ := P.surjective d m
  refine Subtype.ext (funext fun i => funext fun j => ?_)
  show φ ((f.app d (P.proj.app d x)).1 i j) = (f'.app d (v.app d (P.proj.app d x))).1 i j
  rw [show v.app d (P.proj.app d x) = P'.proj.app d (u.app d x) from
      congrArg (fun χ => χ.app d x) huv,
    show (f.app d (P.proj.app d x)).1 i j = (l (vertexOf x i))⁻¹ * l (vertexOf x j) from
      congrArg (fun χ => (χ.app d x).1 i j) hf,
    show (f'.app d (P'.proj.app d (u.app d x))).1 i j =
      (c' (vertexOf (u.app d x) i))⁻¹ * c' (vertexOf (u.app d x) j) from
      congrArg (fun χ => (χ.app d (u.app d x)).1 i j) hfc',
    map_mul, map_inv, hlu, hlu, vertexOf_app, vertexOf_app]

end Classifying.FreeQuotient

namespace Recon.PointAction

open Classifying

variable {E Q : SSet.{0}} {G : Type} [Group G] {A : SimplicialAction E Q G}
  {Y : Type} [TopologicalSpace Y] {y₀ : Y} (P : PointAction A y₀) [PathConnectedSpace Y]

/-- **The bundle has a classifying map exactly over any classifying map of the base.** -/
theorem exists_classifyingMap_over {fQ : Q ⟶ barSSet G} (hfQ : A.freeQuotient.IsClassifying fQ) :
    ∃ f : P.total ⟶ barSSet P.bundleGroup, P.lifted.freeQuotient.IsClassifying f ∧
      f ≫ barMap (SemidirectProduct.rightHom : P.bundleGroup →* G) = P.proj ≫ fQ := by
  obtain ⟨u', h, h'⟩ := P.lifted.exists_equivariant_orbitsMap A SemidirectProduct.rightHom
    (fun _ u => u.right) (fun _ _ => rfl) (fst _ _) P.proj rfl (fun _ _ _ => rfl)
  exact P.lifted.freeQuotient.exists_isClassifying_over A.freeQuotient SemidirectProduct.rightHom
    SemidirectProduct.inr SemidirectProduct.rightHom_comp_inr u' P.proj h h' hfQ

end Recon.PointAction

end StableMappingClass
