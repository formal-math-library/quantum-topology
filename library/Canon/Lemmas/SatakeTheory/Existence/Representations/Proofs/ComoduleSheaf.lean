import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassifyingPairs
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.PowerSheaf

/-!
# Sheaves of representations of a power, from comodules over its functions

If the affine group `Spec K` has the points of `Gᵐ`, a representation of `Gᵐ` is a comodule `M`
over `K`.  A sheaf on the power of a classifying stack that has the modules of `M` at the trivial
torsors of `Spec K` is then the sheaf of the representation.

## Main results

* `SatakeTheory.hasActionClasses_of_comodule`
* `SatakeTheory.isRepresentationSheaf_of_comodule`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors LanglandsStatement
  LanglandsTheory SatakeTheory.RepValue
open SSet.Truncated (mapHomotopyCategory)
open scoped TensorProduct

namespace SatakeTheory

variable {k : Type u} [Field k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K] {m : ℕ}

/-- The trivial torsors of `Gᵐ` as those of an affine group with the same points. -/
def torsorOfPower (e : affineGroupFunctor k K ≅ powerGroup k H m) :
    PowerTorsor k H m ⥤ PowerTorsor k K 1 where
  obj a := ⟨a.base, PUnit.unit⟩
  map {_ b} f := ⟨f.base, fun _ => (e.inv.app b.base).hom f.elem, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl
    (funext fun _ => map_one (e.inv.app a.base).hom)
  map_comp {_ _ c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl (funext fun _ =>
    (map_mul (e.inv.app c.base).hom g.elem _).trans
      (congrArg ((e.inv.app c.base).hom g.elem * ·)
        (ConcreteCategory.congr_hom (e.inv.naturality g.base) f.elem)))

/-- A scalar extension along a linear map. -/
theorem scalarExtension_lTensor {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] {N : Type u} [AddCommGroup N] [Module A N] {W W' : Type u} [AddCommGroup W]
    [Module k W] [AddCommGroup W'] [Module k W'] (c : R →ₐ[k] A) (φ : W' →+ N)
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v) (f : W →ₗ[k] W')
    (hf : ∀ (a : k) v, φ.comp f.toAddMonoidHom (a • v) =
      algebraMap k A a • φ.comp f.toAddMonoidHom v) (t : R ⊗[k] W) :
    scalarExtension c φ hφ (f.lTensor R t) =
      scalarExtension c (φ.comp f.toAddMonoidHom) hf t := by
  induction t with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v => rfl

variable [CharZero k]

/-- Classes of a comodule over the functions of `Gᵐ` are those of the representation that it
gives. -/
theorem hasActionClasses_of_comodule (e : affineGroupFunctor k K ≅ powerGroup k H m)
    {V : PowerRepresentation k H m} {M : FDComod.{u, u} k K} (φ : V.carrier ≃ₗ[k] M.carrier)
    (hφ : ∀ (R : CommAlgCat.{u} k) (g : (affineGroupFunctor k K).obj R) (v : V.carrier),
        φ.toLinearMap.lTensor R (V.action R (e.hom.app R g) (1 ⊗ₜ v)) =
          (PowerRepresentation.ofComodule M).action R (fun _ => g) (1 ⊗ₜ φ v))
    {T : PowerTorsor k K 1 ⥤
      ((truncation 2).obj (singleModules k : SSet.{u + 1})).HomotopyCategory}
    (h : HasActionClasses (PowerRepresentation.ofComodule M) T) :
    HasActionClasses V (torsorOfPower e ⋙ T) := by
  obtain ⟨θ, cls, hcls, hfree, hnat⟩ := h
  have hlin : ∀ o (a : k) v, (cls ((torsorOfPower e).obj o)).comp φ.toLinearMap.toAddMonoidHom
      (a • v) = algebraMap k ((singleHomologyIn k 0).obj (T.obj ((torsorOfPower e).obj o))).ring a •
        (cls ((torsorOfPower e).obj o)).comp φ.toLinearMap.toAddMonoidHom v := fun o a v =>
    (congrArg (cls ((torsorOfPower e).obj o)) (φ.map_smul a v)).trans (hcls _ a (φ v))
  refine ⟨fun o => θ ((torsorOfPower e).obj o),
    fun o => (cls ((torsorOfPower e).obj o)).comp φ.toLinearMap.toAddMonoidHom, hlin, fun o => ?_,
    fun {o o'} f => ⟨(hnat ((torsorOfPower e).map f)).1, fun v => ?_⟩⟩
  · have key : ∀ d, Module.finrank k M.carrier = d → ∃ b : Module.Basis (Fin d) k M.carrier,
        HasFreeClasses (T.obj ((torsorOfPower e).obj o)).as.as
          fun i => cls ((torsorOfPower e).obj o) (b i) := by
      rintro _ rfl
      exact hfree ((torsorOfPower e).obj o)
    obtain ⟨b, hb⟩ := key _ φ.finrank_eq.symm
    refine ⟨b.map φ.symm, ?_⟩
    refine (congrArg (HasFreeClasses (T.obj ((torsorOfPower e).obj o)).as.as) (funext fun i =>
      congrArg (cls ((torsorOfPower e).obj o)) (φ.apply_symm_apply (b i)))).mpr hb
  · refine ((hnat ((torsorOfPower e).map f)).2 (φ v)).trans ?_
    have hg : e.hom.app o'.base ((e.inv.app o'.base).hom f.elem) = f.elem :=
      ConcreteCategory.congr_hom (e.inv_hom_id_app o'.base) f.elem
    have h := hφ o'.base ((e.inv.app o'.base).hom f.elem) v
    rw [hg] at h
    refine (congrArg (scalarExtension (θ ((torsorOfPower e).obj o')).hom
      (cls ((torsorOfPower e).obj o')) (hcls ((torsorOfPower e).obj o'))) h.symm).trans ?_
    exact scalarExtension_lTensor _ _ (hcls ((torsorOfPower e).obj o')) φ.toLinearMap (hlin o') _

/-- **The sheaf of a representation of a power**: a sheaf on the power of a stack with the modules
of a comodule over the functions of `Gᵐ` at the trivial torsors is that of the representation. -/
theorem isRepresentationSheaf_of_comodule {W : Prestack k}
    {η : classifyingPoints k H ⟶ W.obj} (e : affineGroupFunctor k K ≅ powerGroup k H m)
    {s : nerve (TrivialTorsors k K) ⟶ (dgPoints (prestackPower W m) : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k K))
      (ClassicalPrestack.animatedPointsMap (ClassicalPrestack.classifyingHom e.hom) ≫
        powerClassifyingMap η m).left s)
    {V : PowerRepresentation k H m} {M : FDComod.{u, u} k K} (φ : V.carrier ≃ₗ[k] M.carrier)
    (hφ : ∀ (R : CommAlgCat.{u} k) (g : (affineGroupFunctor k K).obj R) (v : V.carrier),
        φ.toLinearMap.lTensor R (V.action R (e.hom.app R g) (1 ⊗ₜ v)) =
          (PowerRepresentation.ofComodule M).action R (fun _ => g) (1 ⊗ₜ φ v))
    {x : (QCoh (prestackPower W m) : SSet.{u + 1}) _⦋0⦌}
    (hx : AreNaturallyEquivalentOver (moduleFamilyProj k) (s ≫ sectionMap (prestackPower W m) x)
      (torsorModules (ComoduleTuple.single (degreeZero M)))) :
    IsRepresentationSheaf (powerClassifyingMap η m) V x := by
  have := quasicategory_singleModules (k := k)
  have := animatedAlgebras.quasicategory k
  have := (prestackPower W m).property.innerFibration
  have : Quasicategory (prestackPower W m).points :=
    quasicategory_of_innerFibration (prestackPower W m).proj
  obtain ⟨β⟩ := hs.areNaturallyEquivalent.nonempty_iso_hoFunctor
  have hx' : AreNaturallyEquivalent (s ≫ sheafSingle x) (singleTorsorModules M) :=
    areNaturallyEquivalent_singleModules (by
      rwa [Category.assoc, sheafSingle, Subcomplex.lift_ι, singleTorsorModules, Subcomplex.lift_ι])
  obtain ⟨γ⟩ := hx'.nonempty_iso_hoFunctor
  let P : PowerTorsor k H m ⥤ TrivialTorsors k K := torsorOfPower e ⋙ oneTorsor k K
  have hP : nerveMap P ≫ (ClassicalPrestack.animatedPointsMap
      (ClassicalPrestack.classifyingHom e.hom) ≫ powerClassifyingMap η m).left =
        (powerClassifyingMap η m).left := by
    have h : P ⋙ (ClassicalPrestack.classifyingHom e.hom).toFunctor = 𝟭 (PowerTorsor k H m) :=
      Functor.hext (fun _ => rfl) fun _ b f => heq_of_eq (ActedFunctor.QuotientPoint.Hom.ext rfl
        (ConcreteCategory.congr_hom (e.inv_hom_id_app b.base) f.elem))
    exact congrArg (nerveMap · ≫ (powerClassifyingMap η m).left) h
  refine isRepresentationSheaf_of_lifts (S := P ⋙ nerveToHo ⋙
    mapHomotopyCategory ((truncation 2).map s)) ?_ (isEquivalence_toAnimated k) ?_
  · exact Functor.isoWhiskerLeft P (Functor.isoWhiskerLeft nerveToHo
      (eqToIso (mapHomotopyCategory_comp _ _).symm ≪≫ β.symm)) ≪≫
        eqToIso ((comp_nerveToHo_map P _).trans
          (congrArg (fun t => nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t)) hP))
  · have h := hasActionClasses_of_comodule e φ hφ (hasActionClasses_singleTorsorModules M)
    exact h.of_iso (Functor.isoWhiskerLeft P (Functor.isoWhiskerLeft nerveToHo
      (γ.symm ≪≫ eqToIso (mapHomotopyCategory_comp _ _))))

end SatakeTheory
