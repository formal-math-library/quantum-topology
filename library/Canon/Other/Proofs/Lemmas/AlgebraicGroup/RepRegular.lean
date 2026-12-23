import Canon.Other.Proofs.AlgebraicGroup.Representation
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.Powers
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Group

/-!
# Functions on an affine group under translations

For two maps `α, β : H ⟶ G` into an affine group, a point `h` of `H` moves a function `f` on `G` to
`x ↦ f ((α h)⁻¹ x (β h))`. This is an algebraic representation of `H` on the coordinate ring of `G`
by automorphisms of the algebra. With the two projections of a power of `G` it is the regular
representation of `G × G`.
-/

open CategoryTheory TensorProduct WithConv

noncomputable section

namespace Canon.AlgebraicRep

universe u

variable (k : Type u) [CommRing k] (O : Type u) [CommRing O] [HopfAlgebra k O]

section Translate

variable (R : CommAlgCat.{u} k)

/-- The coordinate ring of the group extended to an algebra. -/
abbrev extendedRing : CommAlgCat.{u} k := CommAlgCat.of k (R ⊗[k] O)

/-- The inclusion of an algebra into the extended coordinate ring. -/
abbrev toExtendedRing : R ⟶ extendedRing k O R :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

/-- The tautological point over the extended coordinate ring. -/
def universalPoint : (affineGroupPoints k O).obj (extendedRing k O R) :=
  toConv (Algebra.TensorProduct.includeRight : O →ₐ[k] R ⊗[k] O)

variable {k O R}

/-- The endomorphism of `R ⊗ O` that sends the tautological point `x` to `a⁻¹ x b`. -/
def translate (a b : (affineGroupPoints k O).obj R) : R ⊗[k] O →ₐ[R] R ⊗[k] O :=
  Algebra.TensorProduct.lift (Algebra.ofId R _)
    (((affineGroupPoints k O).map (toExtendedRing k O R) a)⁻¹ * universalPoint k O R *
      (affineGroupPoints k O).map (toExtendedRing k O R) b).ofConv fun _ _ ↦ Commute.all _ _

theorem map_translate_universalPoint (a b : (affineGroupPoints k O).obj R) :
    (affineGroupPoints k O).map (CommAlgCat.ofHom ((translate a b).restrictScalars k) :
        extendedRing k O R ⟶ extendedRing k O R) (universalPoint k O R) =
      ((affineGroupPoints k O).map (toExtendedRing k O R) a)⁻¹ * universalPoint k O R *
        (affineGroupPoints k O).map (toExtendedRing k O R) b :=
  WithConv.ofConv_injective (A := O →ₐ[k] R ⊗[k] O) <| AlgHom.ext fun c ↦ by
    show translate a b (1 ⊗ₜ c) = _
    simp [translate, ← Algebra.TensorProduct.one_def]

/-- An endomorphism of `R ⊗ O` over `R` is determined by the image of the tautological point. -/
theorem endo_ext {S : CommAlgCat.{u} k} {φ ψ : extendedRing k O R ⟶ S}
    (hl : toExtendedRing k O R ≫ φ = toExtendedRing k O R ≫ ψ)
    (hr : (affineGroupPoints k O).map φ (universalPoint k O R) =
      (affineGroupPoints k O).map ψ (universalPoint k O R)) : φ = ψ :=
  CommAlgCat.hom_ext <| Algebra.TensorProduct.ext
    (congrArg CommAlgCat.Hom.hom hl)
    (congrArg WithConv.ofConv hr)

theorem toExtendedRing_translate (a b : (affineGroupPoints k O).obj R) :
    toExtendedRing k O R ≫ CommAlgCat.ofHom ((translate a b).restrictScalars k) =
      toExtendedRing k O R :=
  CommAlgCat.hom_ext <| AlgHom.ext fun r ↦ (translate a b).commutes r

theorem translate_one :
    translate (1 : (affineGroupPoints k O).obj R) 1 = AlgHom.id R (R ⊗[k] O) := by
  refine AlgHom.restrictScalars_injective k (congrArg CommAlgCat.Hom.hom
    (endo_ext (φ := CommAlgCat.ofHom ((translate 1 1).restrictScalars k))
      (ψ := 𝟙 (extendedRing k O R)) ?_ ?_))
  · rw [toExtendedRing_translate]; rfl
  · rw [map_translate_universalPoint, map_one, inv_one, one_mul, mul_one]; rfl

theorem translate_mul (a b a' b' : (affineGroupPoints k O).obj R) :
    translate (a * a') (b * b') = (translate a b).comp (translate a' b') := by
  refine AlgHom.restrictScalars_injective k (congrArg CommAlgCat.Hom.hom
    (endo_ext (φ := CommAlgCat.ofHom ((translate (a * a') (b * b')).restrictScalars k))
      (ψ := CommAlgCat.ofHom ((translate a' b').restrictScalars k) ≫
        CommAlgCat.ofHom ((translate a b).restrictScalars k)) ?_ ?_))
  · rw [reassoc_of% (toExtendedRing_translate a' b'), toExtendedRing_translate,
      toExtendedRing_translate]
  · have h : ∀ c : (affineGroupPoints k O).obj R, (affineGroupPoints k O).map
        (CommAlgCat.ofHom ((translate a b).restrictScalars k))
        ((affineGroupPoints k O).map (toExtendedRing k O R) c) =
        (affineGroupPoints k O).map (toExtendedRing k O R) c := fun c ↦ by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, toExtendedRing_translate]
    simp only [map_translate_universalPoint, Functor.map_comp, ConcreteCategory.comp_apply,
      map_mul, map_inv, h]
    group

theorem translate_natural {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (a b : (affineGroupPoints k O).obj R) (x : R ⊗[k] O) :
    Algebra.TensorProduct.map f.hom (AlgHom.id k O) (translate a b x) =
      translate ((affineGroupPoints k O).map f a) ((affineGroupPoints k O).map f b)
        (Algebra.TensorProduct.map f.hom (AlgHom.id k O) x) := by
  let φ : extendedRing k O R ⟶ extendedRing k O S :=
    CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom (AlgHom.id k O))
  have hl : toExtendedRing k O R ≫ φ = f ≫ toExtendedRing k O S :=
    CommAlgCat.hom_ext <| AlgHom.ext fun r ↦ by simp [φ]
  have hu : (affineGroupPoints k O).map φ (universalPoint k O R) = universalPoint k O S :=
    WithConv.ofConv_injective (A := O →ₐ[k] S ⊗[k] O) <| AlgHom.ext fun c ↦ by
      show φ.hom (1 ⊗ₜ c) = 1 ⊗ₜ c
      simp [φ]
  have h : CommAlgCat.ofHom ((translate a b).restrictScalars k) ≫ φ =
      φ ≫ CommAlgCat.ofHom ((translate ((affineGroupPoints k O).map f a)
        ((affineGroupPoints k O).map f b)).restrictScalars k) := by
    refine endo_ext ?_ ?_
    · rw [reassoc_of% (toExtendedRing_translate a b), reassoc_of% hl, toExtendedRing_translate, hl]
    · have h : ∀ c : (affineGroupPoints k O).obj R,
          (affineGroupPoints k O).map φ ((affineGroupPoints k O).map (toExtendedRing k O R) c) =
            (affineGroupPoints k O).map (toExtendedRing k O S)
              ((affineGroupPoints k O).map f c) := fun c ↦ by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hl, Functor.map_comp,
          ConcreteCategory.comp_apply]
      rw [Functor.map_comp, ConcreteCategory.comp_apply, map_translate_universalPoint,
        Functor.map_comp, ConcreteCategory.comp_apply, hu, map_translate_universalPoint,
        map_mul, map_mul, map_inv, hu, h, h]
  exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) x

end Translate

variable {k} {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α β : H ⟶ affineGroupPoints k O)

/-- The algebra automorphisms by which `H` translates functions on the group. -/
def regularEquiv (R : CommAlgCat.{u} k) : H.obj R →* (R ⊗[k] O ≃ₐ[R] R ⊗[k] O) where
  toFun h := AlgEquiv.ofAlgHom (translate (α.app R h) (β.app R h))
    (translate (α.app R h⁻¹) (β.app R h⁻¹))
    (by rw [← translate_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, translate_one])
    (by rw [← translate_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, translate_one])
  map_one' := AlgEquiv.ext fun x ↦ by
    show translate (α.app R 1) (β.app R 1) x = x
    rw [map_one, map_one, translate_one]
    rfl
  map_mul' g h := AlgEquiv.ext fun x ↦ by
    show translate (α.app R (g * h)) (β.app R (g * h)) x = _
    rw [map_mul, map_mul, translate_mul]
    rfl

/-- Functions on the group, moved by `h` to `x ↦ f ((α h)⁻¹ x (β h))`. -/
def regular : AlgebraicRep H where
  module := ModuleCat.of k O
  action R :=
    { toFun := fun h ↦ (regularEquiv O α β R h).toLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h ↦ by rw [map_mul]; rfl }
  natural {R S} f g x := by
    have h := translate_natural f (α.app R g) (β.app R g) x
    have hα : α.app S (H.map f g) = (affineGroupPoints k O).map f (α.app R g) :=
      ConcreteCategory.congr_hom (α.naturality f) g
    have hβ : β.app S (H.map f g) = (affineGroupPoints k O).map f (β.app R g) :=
      ConcreteCategory.congr_hom (β.naturality f) g
    rw [← hα, ← hβ] at h
    exact h

/-- The regular representation of the two-sided translations by two factors of a power. -/
abbrev regularPi {ι : Type u} (i j : ι) :
    AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) ι) :=
  regular O (powerEval _ ι i) (powerEval _ ι j)

end Canon.AlgebraicRep

end
