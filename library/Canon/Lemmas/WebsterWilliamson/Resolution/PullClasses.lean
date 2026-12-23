import Canon.Lemmas.WebsterWilliamson.Resolution.ClassTransfer
import Canon.Lemmas.WebsterWilliamson.Resolution.SmallClasses

/-!
# Inverse images of classes of sheaves on a quotient stack

Let `f : p ⟶ q` be a morphism of affine schemes over a quotient stack and `V` a sheaf on the stack
that is compatible with inverse images. If the inverse image under `f` is surjective on the classes
on the small étale sites, then it is so on the classes of `V`.

## Main results

* `WebsterWilliamson.Resolution.exists_pullClass_smallProj_eq`
-/

universe w w₁ w₂

open CategoryTheory Limits Opposite AlgebraicGeometry Abelian WeightDuality EtaleDuality

noncomputable section

namespace WebsterWilliamson.Resolution

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {p q : LisseEtale S F} (f : p ⟶ q)
  (d : q.spectrum.AffineEtale)

/-- The fibre product of an affine étale scheme over `q` with `p`, as a scheme over the stack. -/
abbrev smallPullback : LisseEtale S F :=
  (smallToLisse p).obj ((smallBaseChange f).obj d)

/-- The morphisms from the free sheaf of an étale scheme are the sections. -/
theorem bijective_sectionHom {X : Scheme.{0}} {U : X.Etale} (G : EtaleSheaf R X) :
    Function.Bijective (sectionHom : G.obj.obj (op U) → (EtaleDuality.freeSheaf R U ⟶ G)) :=
  ⟨fun s t h ↦ (sectionHom_app_freeSection s).symm.trans
      (congr(($h).hom.app (op U) (freeSection U)).trans (sectionHom_app_freeSection t)),
    fun g ↦ ⟨g.hom.app (op U) (freeSection U), freeSheaf_hom_ext (sectionHom_app_freeSection _)⟩⟩

variable {V V' : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- The free sheaf of an affine étale scheme. -/
abbrev smallFree (R : Type) [CommRing R] (d : q.spectrum.AffineEtale) : EtaleSheaf R q.spectrum :=
  EtaleDuality.freeSheaf R ((Scheme.AffineEtale.Spec _).obj d)

/-- A section over the fibre product of `d` and `p`, as a section of the direct image. -/
def pushSection (s : V.obj.obj (op (smallPullback f d))) :
    ((EtaleSheaf.push R (schemeMap f)).obj ((lisseToSmall p R).obj V)).obj.obj
      (op ((Scheme.AffineEtale.Spec _).obj d)) :=
  letI := f.algHom.toRingHom.toAlgebra
  ((lisseToSmall p R).obj V).obj.map ((affineBaseChangeIso q.ring p.ring).inv.app d).op
    ((affineSection (smallSheaf p V) _).hom s)

theorem bijective_pushSection :
    Function.Bijective (pushSection f d : V.obj.obj (op (smallPullback f d)) → _) := by
  let := f.algHom.toRingHom.toAlgebra
  exact (ConcreteCategory.bijective_of_isIso (((lisseToSmall p R).obj V).obj.map
    ((affineBaseChangeIso q.ring p.ring).inv.app d).op)).comp
      (ConcreteCategory.bijective_of_isIso (affineSection (smallSheaf p V) _).hom)

/-- The maps of sections are natural. -/
theorem push_map_pushSection (g : V ⟶ V') (s : V.obj.obj (op (smallPullback f d))) :
    ((EtaleSheaf.push R (schemeMap f)).map ((lisseToSmall p R).map g)).hom.app _
      (pushSection f d s) = pushSection f d (g.hom.app _ s) := by
  let := f.algHom.toRingHom.toAlgebra
  let E := Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)
  let φ := (siteRestriction (Scheme.AffineEtale.topology p.spectrum) _ (smallToLisse p) R).map g
  refine (NatTrans.naturality_apply ((lisseToSmall p R).map g).hom _ _).trans
    (congrArg (((lisseToSmall p R).obj V').obj.map _) ?_)
  exact congr(($(E.unitIso.hom.naturality φ)).hom.app _ s).symm

/-- The image of a section under the map to the direct image is the inverse image. -/
theorem smallPushHom_affineSection (s : V.obj.obj (op ((smallToLisse q).obj d))) :
    (smallPushHom f V).hom.app _ ((affineSection (smallSheaf q V) d).hom s) =
      pushSection f d (V.obj.map ((smallProj f).app d).op s) := by
  let := f.algHom.toRingHom.toAlgebra
  let L := (lisseToSmall p R).obj V
  let i := (affineBaseChangeIso q.ring p.ring).app d
  have h := map_affinePushHom (A := q.ring) (C := p.ring) (G := smallSheaf q V)
    (H := smallSheaf p V) (Functor.whiskerRight (NatTrans.op (smallProj f)) V.obj) d s
  refine Eq.trans ?_ (congrArg (L.obj.map i.inv.op) h)
  have h' : L.obj.map i.hom.op ≫ L.obj.map i.inv.op = 𝟙 _ := by
    rw [← L.obj.map_comp, ← op_comp, i.inv_hom_id, op_id, L.obj.map_id]
  exact congr($h' _).symm

/-- A section over the fibre product of `d` and `p`, as a map from the inverse image of the free
sheaf of `d`. -/
def pullSection (s : V.obj.obj (op (smallPullback f d))) :
    (EtaleSheaf.pull R (schemeMap f)).obj (smallFree R d) ⟶ (lisseToSmall p R).obj V :=
  ((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv _ _).symm (sectionHom (pushSection f d s))

theorem bijective_pullSection :
    Function.Bijective (pullSection f d : V.obj.obj (op (smallPullback f d)) → _) :=
  ((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv _ _).symm.bijective.comp
    ((bijective_sectionHom _).comp (bijective_pushSection f d))

theorem pullSection_comp_map (g : V ⟶ V') (s : V.obj.obj (op (smallPullback f d))) :
    pullSection f d s ≫ (lisseToSmall p R).map g = pullSection f d (g.hom.app _ s) := by
  refine ((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv_naturality_right_symm _ _).symm.trans
    (congrArg _ (freeSheaf_hom_ext ?_))
  refine (congrArg (((EtaleSheaf.push R (schemeMap f)).map ((lisseToSmall p R).map g)).hom.app _)
    (sectionHom_app_freeSection _)).trans ?_
  exact (push_map_pushSection f d g s).trans (sectionHom_app_freeSection _).symm

/-- The inverse image of a section, as a map. -/
theorem map_sectionHom_comp_lissePull (s : V.obj.obj (op ((smallToLisse q).obj d))) :
    (EtaleSheaf.pull R (schemeMap f)).map (sectionHom ((affineSection (smallSheaf q V) d).hom s)) ≫
      (lissePull f R).app V = pullSection f d (V.obj.map ((smallProj f).app d).op s) := by
  refine ((EtaleSheaf.pullPushAdj R (schemeMap f)).homEquiv_naturality_left_symm _ _).symm.trans
    (congrArg _ (freeSheaf_hom_ext ?_))
  refine (congrArg ((smallPushHom f V).hom.app _) (sectionHom_app_freeSection _)).trans ?_
  exact (smallPushHom_affineSection f d s).trans (sectionHom_app_freeSection _).symm

variable [IsAlgClosure k F] [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
  [HasExt.{w₁} (EtaleSheaf R q.spectrum)] [HasExt.{w₂} (EtaleSheaf R p.spectrum)] {n : ℕ}

variable {f d} in
/-- Let a sheaf be compatible with inverse images. The inverse image under the projection of a fibre
product with `d` is surjective on its classes, if the inverse image on the small étale sites is. -/
theorem exists_smallProj_comp_eq (hV : IsCartesian S F R V)
    (h : Function.Surjective fun x : Ext (smallFree R d) ((lisseToSmall q R).obj V) n ↦
      x.mapExactFunctor (EtaleSheaf.pull R (schemeMap f)))
    (x : Ext (lisseFree R (smallPullback f d)) V n) :
    ∃ y : Ext (lisseFree R ((smallToLisse q).obj d)) V n, (Ext.mk₀ ((CategoryTheory.freeSheaf
      (lisseEtaleTopology S F) R).map (yoneda.map ((smallProj f).app d)))).comp y
        (zero_add n) = x := by
  have : IsIso ((lissePull f R).app V) := isIso_smallPushHom hV
  let u := pullSection f d (yonedaSection (lisseEtaleTopology S F) R (smallPullback f d))
  refine exists_mk₀_comp_eq (lissePull f R) (u := smallUnit R d) (u' := u) ?_
    (bijective_smallUnit_comp d V n).2 (bijective_precomp_mapExtAddHom (lisseToSmall p R)
      (u := u) (fun M ↦ ?_) (fun I _ _ x ↦ ?_) V n).1 h x
  · exact (pullSection_comp_map f d _ _).trans
      ((congrArg (pullSection f d) (map_yonedaSection _)).trans
        (map_sectionHom_comp_lissePull f d _).symm)
  · have h := (bijective_pullSection f d (V := M)).comp
      (bijective_app_yonedaSection (R := R) (smallPullback f d) M)
    exact (congrArg Function.Bijective (funext fun g ↦ pullSection_comp_map f d g _)).mpr h
  · have := (lisseToSmall p R).injective_obj I
    exact x.eq_zero_of_injective

end WebsterWilliamson.Resolution
