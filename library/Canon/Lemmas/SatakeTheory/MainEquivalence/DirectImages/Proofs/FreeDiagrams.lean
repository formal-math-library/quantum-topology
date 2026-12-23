import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.EquivariantObject
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.DiagramImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.FreeExtensions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.AffineDirectImages

/-!
# Free extensions in the diagram of direct images

Let a map in a diagram of points over ordinary algebras be the change of parameters to the functions
on a group.  Then the direct image of the target consists of the functions on the group with values
in the direct image of the source.

## Main results

* `SatakeTheory.MainEquivalence.isAffineMorphism_of_isStronglyInitial`: maps from affine schemes to
  stacks are affine.
* `SatakeTheory.MainEquivalence.isFreeExtension_diagramImages`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet TensorProduct DerivedGeometry InfinityCat
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

/-- **Maps from affine schemes to stacks with affine diagonal** are affine. -/
theorem isAffineMorphism_of_isStronglyInitial {k : Type u} [Field k] [CharZero k] {U Z : Prestack k}
    (hZ : HasAffineDiagonal Z.proj) (f : U ⟶ Z) {o : U.points _⦋0⦌} (ho : IsStronglyInitial o) :
    IsAffineMorphism (Hom.points f) :=
  (LanglandsSpectral.isAffineMorphism_pathReplacement_iff f).1
    (Prestack.isAffineMorphism_pathReplacement_proj f (isEquivalence_toAnimated k) hZ ⟨o, ho⟩)

/-- Points of perfect stacks have direct images, which preserve coproducts. -/
theorem exists_adjunction_pointSlice {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
    (hZ : IsPerfectArtinStack Z) (z : Z.points _⦋0⦌) :
    ∃ T, Nonempty (hoPull (pointSlice.toBase Z z) ⊣ T) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) T := by
  obtain ⟨T, adj, -⟩ := exists_adjunction_of_isAffineMorphism
    (isAffineMorphism_of_isStronglyInitial hZ.1.2.1 _ (isStronglyInitial_identityPoint z))
  exact ⟨T, ⟨adj⟩, fun J =>
    preservesCoproducts_of_isPerfectArtinStack (isPerfectArtinStack_pointSlice Z z) hZ adj J⟩

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {α : J ⥤ CommAlgCat.{u} k} {S Y : Prestack k}
  {Φ : Over.mk (nerveMap α ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj} {R : CommAlgCat.{u} k}
  {Ψ : Over.mk (nerveMap (StructuredArrow.proj R α ⋙ α) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (prod S Y).obj}
  (D : ∀ z : (prod S Y).points _⦋0⦌, DirectImage (pointSlice.toBase (prod S Y) z))
  (hΨ : Ψ.left ≫ Hom.points (prod.snd S Y) = nerveMap (StructuredArrow.proj R α) ≫ Φ.left)

/-- Functions on the group with values in an algebra are combinations of a basis. -/
private theorem existsUnique_eq_sum {k H A A₂ B B₂ κ : Type*} [Field k] [CommRing H] [Algebra k H]
    [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂] [CommRing B] [Algebra k B] [CommRing B₂]
    [Algebra k B₂] (φ : A ≃ₐ[k] B) (φ₂ : A₂ ≃ₐ[k] B₂) (i : B ⊗[k] H ≃ₐ[k] B₂) {g : A → A₂}
    (hg : ∀ s, φ₂ (g s) = i (φ s ⊗ₜ 1)) (b : Module.Basis κ k H) (a : A₂) :
    ∃! r : κ →₀ A, a = r.sum fun j s => g s * φ₂.symm (i (1 ⊗ₜ b j)) := by
  classical
  let F := (Finsupp.mapRange.equiv φ.toEquiv (map_zero φ)).trans
    ((TensorProduct.equivFinsuppOfBasisRight b).symm.toEquiv.trans
      (i.toEquiv.trans φ₂.symm.toEquiv))
  have hF (r : κ →₀ A) : F r = r.sum fun j s => g s * φ₂.symm (i (1 ⊗ₜ b j)) := by
    have h₁ : F r = φ₂.symm (i ((Finsupp.mapRange φ (map_zero φ) r).sum fun j s => s ⊗ₜ b j)) :=
      congrArg (fun z => φ₂.symm (i z)) (TensorProduct.equivFinsuppOfBasisRight_symm_apply b _)
    rw [h₁, Finsupp.sum_mapRange_index (h := fun j s => s ⊗ₜ b j) fun _ => zero_tmul _ _,
      map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun j _ => φ₂.injective ?_
    rw [φ₂.apply_symm_apply, map_mul, hg, φ₂.apply_symm_apply, ← map_mul]
    simp
  simpa only [hF, eq_comm] using F.bijective.existsUnique a

/-- **Changes of parameters to the functions on a group** give free extensions. -/
theorem isFreeExtension_diagramImages (hZ : IsPerfectArtinStack (prod S Y)) {H : Type u}
    [CommRing H] [HopfAlgebra k H] {N N₂ : StructuredArrow R α} (m : N ⟶ N₂)
    (i : α.obj N.right ⊗[k] H ≃ₐ[k] α.obj N₂.right)
    (hi : ∀ b, i (b ⊗ₜ 1) = (α.map m.right).hom b) :
    IsFreeExtension ((diagramImages Ψ D).map m)
      ((diagramScalar D hΨ N₂).comp (i.toAlgHom.comp Algebra.TensorProduct.includeRight)) := by
  intro κ b
  obtain ⟨τ, w, ε, hε, h⟩ := exists_diagramImages_map_eq D hΨ m
  obtain ⟨T, ⟨adj⟩, hT⟩ := exists_adjunction_pointSlice hZ (objectPoint Ψ N)
  rw [h]
  refine (D (objectPoint Ψ N)).exists_isColimit (isStronglyInitial_identityPoint _)
    (proj_of_app_eq (diagramSlice_identityPoint hΨ N)) (isStronglyInitial_identityPoint _)
      (proj_of_app_eq (diagramSlice_identityPoint hΨ N₂)) (D (objectPoint Ψ N₂)) adj τ w
        (b := fun j => (diagramFunctions hΨ N₂).symm (i (1 ⊗ₜ b j)))
          (existsUnique_eq_sum (diagramFunctions hΨ N) (diagramFunctions hΨ N₂) i (fun s => ?_) b)
  rw [hi, ← AlgEquiv.eq_symm_apply, ← pullFunction_diagramFunctions_symm hΨ hε,
    AlgEquiv.symm_apply_apply]

end SatakeTheory.MainEquivalence
