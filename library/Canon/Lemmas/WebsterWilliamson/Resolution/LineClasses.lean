import Canon.Lemmas.EtaleDuality.Engine.GeometricPoint
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ShiftedExtensions
import Canon.Lemmas.WebsterWilliamson.Resolution.Charts
import Canon.Lemmas.WebsterWilliamson.Resolution.PullClasses

/-!
# Classes on affine lines over the schemes over a quotient stack

Let `V` be a sheaf of vector spaces over the field with `ℓ` elements on a quotient stack, which is
compatible with inverse images. The classes of `V` on the affine line over a scheme over the stack
come from the scheme, if `ℓ` is invertible.

## Main results

* `WebsterWilliamson.Resolution.exists_pullClass_eq`: classes on a scheme that come from another
  one.
* `WebsterWilliamson.Resolution.isAcyclicBelow_functions_zmod`
-/

universe w w₁ w₂

open CategoryTheory Limits Opposite AlgebraicGeometry Abelian DerivedCategory WeightDuality
open EtaleDuality Polynomial

noncomputable section

namespace WebsterWilliamson.Resolution

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasExt.{w} A]
  [HasExt.{w₁} B] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson in
/-- An exact functor is surjective on extensions, if it is fully faithful on complexes. -/
theorem surjective_mapExactFunctor [F.mapDerivedPlus.Full] [F.mapDerivedPlus.Faithful] {P Q : A}
    {n : ℕ} : Function.Surjective fun x : Ext P Q n ↦ x.mapExactFunctor F := fun y ↦ by
  let e := singlePlusIso F
  let i := (shiftFunctor _ (n : ℤ)).mapIso (e.app Q)
  obtain ⟨w, hw⟩ := (bijective_map_shiftedHom F.mapDerivedPlus).2
    (e.hom.app P ≫ extPlus y ≫ i.inv)
  obtain ⟨x, rfl⟩ := bijective_extPlus.2 w
  refine ⟨x, bijective_extPlus.1 ((cancel_epi (e.hom.app P)).1 ?_)⟩
  refine (extPlus_mapExactFunctor F x).symm.trans ((congrArg (· ≫ i.hom) hw).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (e.hom.app P ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (extPlus y ≫ ·) i.inv_hom_id).trans (Category.comp_id _))))

end

section Yoneda

variable {C : Type*} [Category* C] {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A]
  {T : (Cᵒᵖ ⥤ Type _) ⥤ A} {V : A} {n : ℕ} {c d p q : C} {f : p ⟶ q} {g : c ⟶ d} {a : d ⟶ q}
  {b : c ⟶ p}

/-- The inverse image under a morphism is surjective on classes, if that under an isomorphic one
is. -/
theorem exists_pullClass_yoneda_eq (ha : IsIso a) (hb : IsIso b) (w : g ≫ a = b ≫ f)
    (h : ∀ x : Ext (T.obj (yoneda.obj c)) V n, ∃ y, pullClass T (yoneda.map g) y = x)
    (x : Ext (T.obj (yoneda.obj p)) V n) : ∃ y, pullClass T (yoneda.map f) y = x := by
  obtain ⟨y, hy⟩ := h (pullClass T (yoneda.map b) x)
  refine ⟨pullClass T (yoneda.map (inv a)) y, ?_⟩
  have e : f ≫ inv a = inv b ≫ g := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, w]
  rw [pullClass_pullClass, ← yoneda.map_comp, e, yoneda.map_comp, ← pullClass_pullClass, hy,
    pullClass_pullClass, ← yoneda.map_comp, IsIso.inv_hom_id, yoneda.map_id, pullClass_id]

end Yoneda

section Pull

open QuotientStack LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {R : Type} [CommRing R]

/-- If an affine étale scheme over `p` is isomorphic to `p`, then it is so over the stack. -/
theorem isIso_ofSmall_hom [Algebra.IsSeparable k F] {p : LisseEtale S F}
    (c : p.spectrum.AffineEtale) [h : IsIso c.hom] : IsIso ((ofSmall p).obj c).hom :=
  isIso_of_bijective (isIso_SpecMap_iff.1 ((QuotientStack.specMap_algebraMap c).symm ▸ h))

variable [Fintype k] [IsAlgClosure k F] {p q : LisseEtale S F} {f : p ⟶ q}
  [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
  [HasExt.{w₁} (EtaleSheaf R q.spectrum)] [HasExt.{w₂} (EtaleSheaf R p.spectrum)] {n : ℕ}

/-- Let a sheaf be compatible with inverse images. The inverse image under a morphism is surjective
on its classes, if the inverse image on the small étale sites is. -/
theorem exists_pullClass_eq {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hV : IsCartesian S F R V) (h : ∀ M N : EtaleSheaf R q.spectrum, Function.Surjective
      fun x : Ext M N n ↦ x.mapExactFunctor (EtaleSheaf.pull R (schemeMap f)))
    (x : Ext (lisseFree R p) V n) : ∃ y : Ext (lisseFree R q) V n,
      pullClass (freeSheaf (lisseEtaleTopology S F) R) (yoneda.map f) y = x := by
  let d : q.spectrum.AffineEtale := .mk (𝟙 _)
  have : IsIso d.hom := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ((smallBaseChange f).obj d).hom := by
    let := f.algHom.toRingHom.toAlgebra
    exact MorphismProperty.of_isPullback (P := .isomorphisms _) (isPullback_tensorRing p.ring d) ‹_›
  exact exists_pullClass_yoneda_eq (isIso_ofSmall_hom d) (isIso_ofSmall_hom _) (smallProj_comp f d)
    (exists_smallProj_comp_eq hV (h _ _)) x

end Pull

section Line

attribute [local instance] EtaleDuality.hasDerivedCategory

/-- The inverse image is surjective on extensions, if every complex is the direct image of its
inverse image. -/
theorem surjective_mapExactFunctor_pull {κ : Type} [CommRing κ] {X Y : Scheme.{0}} {f : Y ⟶ X}
    [HasExt.{w} (EtaleSheaf κ X)] [HasExt.{w₁} (EtaleSheaf κ Y)]
    (h : ∀ K, IsIso ((EtaleComplex.pullPushAdj κ f).unit.app K)) {M N : EtaleSheaf κ X} {n : ℕ} :
    Function.Surjective fun x : Ext M N n ↦ x.mapExactFunctor (EtaleSheaf.pull κ f) := by
  let adj := EtaleComplex.pullPushAdj κ f
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  have : (EtaleSheaf.pull κ f).mapDerivedPlus.Full := adj.fullyFaithfulLOfIsIsoUnit.full
  have : (EtaleSheaf.pull κ f).mapDerivedPlus.Faithful := adj.fullyFaithfulLOfIsIsoUnit.faithful
  exact surjective_mapExactFunctor _

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ]

/-- Every complex on a noetherian affine scheme is the direct image of its inverse image on the
affine line. -/
theorem isIso_unit_polynomial {k : Type} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
    {A B : CommRingCat.{0}} [IsNoetherianRing A] (s : Spec A ⟶ Spec (.of k)) {φ : A ⟶ B}
    (e : A[X] ≃+* B) (he : ∀ a, e (C a) = φ a) (K : EtaleComplex κ (Spec A)) :
    IsIso ((EtaleComplex.pullPushAdj κ (Spec.map φ)).unit.app K) := by
  obtain ⟨i, _, hi⟩ := exists_affineSpace_iso A
  let j : Spec B ⟶ Spec (.of A[X]) := Spec.map e.toCommRingCatIso.hom
  refine isIso_unit_app_of_isIso κ (i := j ≫ inv i) ?_ (EtaleComplex.isIso_unit_line hℓ s) K
  rw [Category.assoc, (IsIso.inv_comp_eq i).2 hi.symm, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext he))

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] [NeZero (ℓ : k)] {S : QuotientStack k} {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F]
  [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ZMod ℓ)))]

/-- The classes of a sheaf of vector spaces that is compatible with inverse images on the affine
line over a scheme over the stack come from the scheme. -/
theorem isAcyclicBelow_functions_zmod
    {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ZMod ℓ))} (hV : IsCartesian S F _ V) :
    IsAcyclicBelow (freeSheaf (lisseEtaleTopology S F) (ZMod ℓ)) V
      (fun Z ↦ ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) ⊤
        (LisseEtale.functions S F ⋙ forget _) := by
  rintro Z ⟨q, ⟨e⟩⟩ m - x
  let T := freeSheaf (lisseEtaleTopology S F) (ZMod ℓ)
  have : Algebra.Smooth q.ring q.ring[X] := ⟨inferInstance, inferInstance⟩
  let p : LisseEtale S F := q.ofSmooth q.ring[X]
  let f : p ⟶ q := q.ofSmoothMap q.ring[X]
  obtain ⟨i, hi⟩ := exists_yoneda_iso_prod e (B := q.ring[X]) (G := forget _) (X : q.ring[X])
    fun {D} φ a ↦ ⟨eval₂RingHom φ a, ⟨RingHom.ext fun _ ↦ eval₂_C _ _, eval₂_X _ _⟩,
      fun ψ ⟨h, h'⟩ ↦ Polynomial.ringHom_ext (fun b ↦ congr($h b).trans (eval₂_C _ _).symm)
        (h'.trans (eval₂_X _ _).symm)⟩
  obtain ⟨y, hy⟩ : ∃ y, pullClass T (yoneda.map f) y = pullClass T i.hom x := by
    have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
    have : IsNoetherianRing q.ring := by
      let : Algebra F q.ring := q.structureMap.toRingHom.toAlgebra
      have : Algebra.FiniteType F q.ring := q.finiteType
      exact Algebra.FiniteType.isNoetherianRing F q.ring
    have hℓ : (ℓ : F) ≠ 0 := by
      rw [← map_natCast (algebraMap k F)]
      exact (_root_.map_ne_zero _).2 (NeZero.ne _)
    have := HasExt.standard (EtaleSheaf (ZMod ℓ) q.spectrum)
    have := HasExt.standard (EtaleSheaf (ZMod ℓ) p.spectrum)
    have hf : ∀ K, IsIso ((EtaleComplex.pullPushAdj (ZMod ℓ) (schemeMap f)).unit.app K) :=
      isIso_unit_polynomial hℓ (A := .of q.ring) (B := .of p.ring)
        (Spec.map (CommRingCat.ofHom q.structureMap.toRingHom)) (RingEquiv.refl q.ring[X])
          fun _ ↦ rfl
    exact exists_pullClass_eq hV (fun M N ↦ surjective_mapExactFunctor_pull hf)
      (pullClass T i.hom x)
  refine ⟨pullClass T e.inv y, ?_⟩
  have h : FunctorToTypes.prod.fst ≫ e.inv = i.inv ≫ yoneda.map f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hi]
  rw [pullClass_pullClass, h, ← pullClass_pullClass, hy, pullClass_pullClass, i.inv_hom_id,
    pullClass_id]

end Line

end WebsterWilliamson.Resolution
