import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepColimits
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepFinite
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepTensor
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Subobject.WellPowered
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Flat.Basic

/-!
# The representations of an affine group form a locally presentable category

Over a field, if a group functor has a universal point, the finite-dimensional representations are
finitely presentable and strongly generate the category of representations. This category is
therefore locally presentable, and a colimit preserving functor out of it has a right adjoint.
-/

open CategoryTheory Limits TensorProduct Opposite

noncomputable section

namespace Canon

universe u

/-! ### Finitely many elements of a filtered colimit of modules -/

section Filtered

variable {k : Type u} [CommRing k] {J : Type u} [SmallCategory J] [IsFiltered J]
  {K : J ⥤ ModuleCat.{u} k} {c : Cocone K} (hc : IsColimit c)

include hc in
/-- Finitely many elements of a filtered colimit of modules come from one term. -/
theorem exists_rep_finset (s : Finset c.pt) :
    ∃ j, ∀ x ∈ s, ∃ y, (c.ι.app j).hom y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨IsFiltered.nonempty.some, by simp⟩
  | insert a t _ ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨i, y, hy⟩ := Concrete.isColimit_exists_rep K hc a
    refine ⟨IsFiltered.max i j, fun x hx ↦ ?_⟩
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨(K.map (IsFiltered.leftToMax i j)).hom y, by
          rw [← hy, ← c.w (IsFiltered.leftToMax i j)]; rfl⟩
    · obtain ⟨z, hz⟩ := hj x hx
      exact ⟨(K.map (IsFiltered.rightToMax i j)).hom z,
        by rw [← hz, ← c.w (IsFiltered.rightToMax i j)]; rfl⟩

include hc in
/-- Finitely many equations in a filtered colimit of modules hold in one term. -/
theorem exists_eq_finset {X : Type u} {i : J} (a b : X → K.obj i) (s : Finset X)
    (h : ∀ x ∈ s, (c.ι.app i).hom (a x) = (c.ι.app i).hom (b x)) :
    ∃ (j : J) (f : i ⟶ j), ∀ x ∈ s, (K.map f).hom (a x) = (K.map f).hom (b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, by simp⟩
  | insert y t _ ih =>
    obtain ⟨j, f, hf⟩ := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    have hy := h y (Finset.mem_insert_self y t)
    rw [← c.w f] at hy
    obtain ⟨l, g, hg⟩ := (IsColimit.eq_iff' hc ((K.map f).hom (a y)) ((K.map f).hom (b y))).1 hy
    refine ⟨l, f ≫ g, fun x hx ↦ ?_⟩
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hg
    · exact congrArg _ (hf x hx)

end Filtered

namespace AlgebraicRep

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {U : CommAlgCat.{u} k}
  {w : G.obj U} (hw : IsUniversalPoint U w)

include hw in
/-- A finite-dimensional representation is finitely presentable. -/
theorem isFinitelyPresentable_of_finite (W : AlgebraicRep G) [Module.Finite k W.module] :
    IsFinitelyPresentable.{u} W := by
  classical
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  refine ⟨fun J _ _ ↦ ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
  haveI : IsFilteredOrEmpty J := inferInstance
  refine Types.FilteredColimit.isColimitOf' (F := F ⋙ coyoneda.obj (op W)) _ ?_ ?_
  · intro (f : W ⟶ c.pt)
    have hm := isColimitOfPreserves (forgetAction G) hc
    have he := isColimitOfPreserves
      (MonoidalCategory.tensorLeft (ModuleCat.of k U)) hm
    let b := Module.Free.chooseBasis k W.module
    obtain ⟨i, hi⟩ := exists_rep_finset hm (Finset.univ.image (f.hom ∘ b))
    choose y hy using fun l ↦ hi (f.hom (b l)) (Finset.mem_image_of_mem _ (Finset.mem_univ l))
    let φ : W.module →ₗ[k] (F.obj i).module := b.constr k y
    have hφ : (c.ι.app i).hom ∘ₗ φ = f.hom := b.ext fun l ↦ by
      show (c.ι.app i).hom (b.constr k y (b l)) = f.hom (b l)
      erw [Module.Basis.constr_basis]
      exact hy l
    have heq : ∀ v, (c.ι.app i).hom.lTensor U (φ.lTensor U (coaction w W v)) =
        (c.ι.app i).hom.lTensor U (coaction w (F.obj i) (φ v)) := fun v ↦ by
      rw [← LinearMap.lTensor_comp_apply, hφ, coaction_hom, coaction_hom, ← hφ]
      rfl
    obtain ⟨j, g, hg⟩ := exists_eq_finset he (i := i)
      (fun l ↦ φ.lTensor U (coaction w W (b l))) (fun l ↦ coaction w (F.obj i) (φ (b l)))
      Finset.univ fun l _ ↦ heq (b l)
    refine ⟨j, homOfUniversal hw ((F.map g).hom ∘ₗ φ) ?_, hom_ext ?_⟩
    · refine LinearMap.congr_fun (f := ((F.map g).hom ∘ₗ φ).lTensor U ∘ₗ coaction w W)
        (g := coaction w (F.obj j) ∘ₗ (F.map g).hom ∘ₗ φ) (b.ext fun l ↦ ?_)
      show ((F.map g).hom ∘ₗ φ).lTensor U (coaction w W (b l)) = _
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
      exact (hg l (Finset.mem_univ l)).trans (coaction_hom (F.map g) _)
    · show f.hom = (c.ι.app j).hom ∘ₗ (F.map g).hom ∘ₗ φ
      rw [← LinearMap.comp_assoc, ← comp_hom, c.w g, hφ]
  · intro i (f : W ⟶ F.obj i) (g : W ⟶ F.obj i) (h : f ≫ c.ι.app i = g ≫ c.ι.app i)
    let b := Module.Free.chooseBasis k W.module
    obtain ⟨j, a, ha⟩ := exists_eq_finset (isColimitOfPreserves (forgetAction G) hc) (i := i)
      (fun l ↦ f.hom (b l)) (fun l ↦ g.hom (b l)) Finset.univ fun l _ ↦
        LinearMap.congr_fun (congrArg Hom.hom h) (b l)
    exact ⟨j, a, show f ≫ F.map a = g ≫ F.map a from
      hom_ext (b.ext fun l ↦ ha l (Finset.mem_univ l))⟩

/-- A linear isomorphism compatible with the coactions of a universal point is one of
representations. -/
def isoOfUniversal {V W : AlgebraicRep G} (e : V.module ≃ₗ[k] W.module)
    (h : ∀ v, e.toLinearMap.lTensor U (coaction w V v) = coaction w W (e v)) : V ≅ W where
  hom := homOfUniversal hw e.toLinearMap h
  inv := homOfUniversal hw e.symm.toLinearMap fun v ↦ (e.lTensor U).injective (by
    show e.toLinearMap.lTensor U _ = e.toLinearMap.lTensor U _
    rw [h, ← LinearMap.lTensor_comp_apply, LinearEquiv.comp_symm, LinearMap.lTensor_id,
      LinearMap.id_apply, LinearEquiv.coe_coe, e.apply_symm_apply])
  hom_inv_id := hom_ext (LinearMap.ext fun v ↦ e.symm_apply_apply v)
  inv_hom_id := hom_ext (LinearMap.ext fun v ↦ e.apply_symm_apply v)

variable (w) in
/-- The coactions on the coordinate spaces which occur in representations: a small set of labels
for the finite-dimensional representations. -/
def FiniteLabel : Type u :=
  Σ n : ℕ, {c : (Fin n → k) →ₗ[k] U ⊗[k] (Fin n → k) //
    ∃ (V : AlgebraicRep G) (e : V.module ≃ₗ[k] (Fin n → k)),
      e.toLinearMap.lTensor U ∘ₗ coaction w V ∘ₗ e.symm.toLinearMap = c}

/-- A representation with a given label. -/
def FiniteLabel.rep (a : FiniteLabel w) : AlgebraicRep G :=
  a.2.2.choose

variable (w) in
/-- A small set of finite-dimensional representations which meets every isomorphism class. -/
def finiteReps : ObjectProperty (AlgebraicRep G) :=
  ObjectProperty.ofObj (FiniteLabel.rep (w := w))

instance : ObjectProperty.Small.{u} (finiteReps w) :=
  inferInstanceAs (ObjectProperty.Small.{u} (ObjectProperty.ofObj _))

/-- Two representations with the same coaction in coordinates are isomorphic. -/
def isoOfCoordinates {V W : AlgebraicRep G} {X : Type u} [AddCommGroup X] [Module k X]
    (e : V.module ≃ₗ[k] X) (e' : W.module ≃ₗ[k] X)
    (h : e.toLinearMap.lTensor U ∘ₗ coaction w V ∘ₗ e.symm.toLinearMap =
      e'.toLinearMap.lTensor U ∘ₗ coaction w W ∘ₗ e'.symm.toLinearMap) : V ≅ W :=
  isoOfUniversal hw (e.trans e'.symm) fun v ↦ by
    refine (e'.lTensor U).injective ?_
    show e'.toLinearMap.lTensor U _ = e'.toLinearMap.lTensor U _
    rw [← LinearMap.lTensor_comp_apply, show e'.toLinearMap ∘ₗ (e.trans e'.symm).toLinearMap =
      e.toLinearMap from LinearMap.ext fun x ↦ e'.apply_symm_apply (e x)]
    simpa using LinearMap.congr_fun h (e v)

include hw in
/-- Every finite-dimensional representation is isomorphic to one of the small set. -/
theorem exists_iso_finiteReps (W : AlgebraicRep G) [Module.Finite k W.module] :
    ∃ P, finiteReps w P ∧ Nonempty (P ≅ W) := by
  let e := (Module.finBasis k W.module).equivFun
  let a : FiniteLabel w :=
    ⟨_, e.toLinearMap.lTensor U ∘ₗ coaction w W ∘ₗ e.symm.toLinearMap, W, e, rfl⟩
  refine ⟨a.rep, ⟨a⟩, ?_⟩
  obtain ⟨e', he'⟩ := a.2.2.choose_spec
  exact ⟨isoOfCoordinates hw e' e he'⟩

/-- The kernel of a map of representations is stable. -/
theorem isStable_ker {V W : AlgebraicRep G} (f : V ⟶ W) : IsStable V (LinearMap.ker f.hom) := by
  intro R g v hv
  have h : f.hom.lTensor R (V.action R g (1 ⊗ₜ v)) = 0 := by
    rw [f.comm, LinearMap.lTensor_tmul, hv, tmul_zero, map_zero]
  exact (Module.Flat.lTensor_exact R
    (f := (LinearMap.ker f.hom).subtype) (g := f.hom) (LinearMap.exact_subtype_ker_map _) _).1 h

include hw in
/-- Each vector is in the image of a representation from the small set. -/
theorem exists_finiteReps_map (V : AlgebraicRep G) (v : V.module) :
    ∃ (P : AlgebraicRep G) (_ : finiteReps w P) (f : P ⟶ V), ∃ x, f.hom x = v := by
  obtain ⟨W, hW, hfin, hv⟩ := exists_isStable_finite hw V {v}
  have : Module.Finite k (subRep hW).module := hfin
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_iso_finiteReps hw (subRep hW)
  refine ⟨P, hP, e.hom ≫ subRepι hW, e.inv.hom (⟨v, hv (by simp)⟩ : W), ?_⟩
  show W.subtype ((e.inv ≫ e.hom).hom (⟨v, hv (by simp)⟩ : W)) = v
  rw [e.inv_hom_id]
  rfl

include hw in
/-- The small set of finite-dimensional representations is a strong generator. -/
theorem isStrongGenerator_finiteReps : (finiteReps w).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h ↦ hom_ext (LinearMap.ext fun v ↦ ?_), fun X Y i hi hs ↦ ?_⟩
  · obtain ⟨P, hP, φ, x, rfl⟩ := exists_finiteReps_map hw X v
    exact LinearMap.congr_fun (congrArg Hom.hom (h P hP φ)) x
  · have hsurj : Function.Surjective i.hom := fun y ↦ by
      obtain ⟨P, hP, φ, x, rfl⟩ := exists_finiteReps_map hw Y y
      obtain ⟨ψ, hψ⟩ := hs P hP φ
      exact ⟨ψ.hom x, LinearMap.congr_fun (congrArg Hom.hom hψ) x⟩
    have hinj : Function.Injective i.hom := by
      have h0 : subRepι (isStable_ker i) = 0 := (cancel_mono i).1 (by
        rw [Limits.zero_comp]
        exact hom_ext (LinearMap.ext fun v ↦ v.2))
      exact LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun v hv ↦
        LinearMap.congr_fun (congrArg Hom.hom h0) ⟨v, hv⟩)
    have : IsIso ((forgetAction G).map i) :=
      (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
    exact isIso_of_reflects_iso i (forgetAction G)

include hw in
/-- The category of representations is locally presentable. -/
theorem isLocallyPresentable_of_universal : IsLocallyPresentable.{u} (AlgebraicRep G) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨Cardinal.aleph0, this, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
    ⟨_, inferInstance, isStrongGenerator_finiteReps hw, ?_⟩⟩
  rintro _ ⟨a⟩
  have : Module.Finite k a.rep.module := Module.Finite.equiv a.2.2.choose_spec.choose.symm
  exact isFinitelyPresentable_of_finite hw a.rep

/-- The category of representations of a finite power of an affine group over a field is locally
presentable. -/
theorem isLocallyPresentable_groupFunctorPi (k : Type u) [Field k] (O : Type u) [CommRing O]
    [HopfAlgebra k O] (ι : Type u) [Finite ι] :
    IsLocallyPresentable.{u} (AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) ι)) := by
  classical
  have := Fintype.ofFinite ι
  exact isLocallyPresentable_of_universal (isUniversalPoint_singleAlgHom k O ι)

/-- A quotient object is determined by its kernel, so representations are well-copowered. -/
instance : WellPowered.{u} (AlgebraicRep G)ᵒᵖ where
  subobject_small X := by
    refine small_of_injective (f := fun Q : Subobject X ↦ LinearMap.ker Q.arrow.unop.hom)
      fun Q Q' h ↦ ?_
    have : Epi Q.arrow.unop := inferInstance
    have : Epi Q'.arrow.unop := inferInstance
    have hQ : Function.Surjective Q.arrow.unop.hom :=
      (ModuleCat.epi_iff_surjective ((forgetAction G).map Q.arrow.unop)).1 inferInstance
    have hQ' : Function.Surjective Q'.arrow.unop.hom :=
      (ModuleCat.epi_iff_surjective ((forgetAction G).map Q'.arrow.unop)).1 inferInstance
    let e := (Q'.arrow.unop.hom.quotKerEquivOfSurjective hQ').symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ h.symm ≪≫ₗ Q.arrow.unop.hom.quotKerEquivOfSurjective hQ
    have he : e.toLinearMap ∘ₗ Q'.arrow.unop.hom = Q.arrow.unop.hom :=
      LinearMap.ext fun v ↦ by simp [e]
    have hcomm : ∀ (R : CommAlgCat.{u} k) (g : G.obj R)
        (y : R ⊗[k] (Q' : (AlgebraicRep G)ᵒᵖ).unop.module),
        e.toLinearMap.lTensor R ((Q' : (AlgebraicRep G)ᵒᵖ).unop.action R g y) =
          (Q : (AlgebraicRep G)ᵒᵖ).unop.action R g (e.toLinearMap.lTensor R y) := by
      intro R g y
      obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective R hQ' y
      rw [← Q'.arrow.unop.comm, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, he,
        Q.arrow.unop.comm]
    exact Subobject.eq_of_comm (isoMk e hcomm).op (Quiver.Hom.unop_inj (hom_ext he))

include hw in
/-- A colimit preserving functor out of the representations has a right adjoint. -/
theorem isLeftAdjoint_of_preservesColimits {D : Type*} [Category.{u} D] (F : AlgebraicRep G ⥤ D)
    [PreservesColimitsOfSize.{u, u} F] : F.IsLeftAdjoint :=
  isLeftAdjoint_of_preservesColimits_of_isSeparating
    (isStrongGenerator_finiteReps hw).1 F

end AlgebraicRep

end Canon

end
