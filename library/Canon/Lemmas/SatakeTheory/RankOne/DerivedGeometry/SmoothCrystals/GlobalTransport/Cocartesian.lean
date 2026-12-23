import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.GlobalTransport.TuplePoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.PullbackCocartesian

/-!
# The crystal keeps coCartesian maps

A map of points whose underlying map of tuples of K-flat complexes is strongly coCartesian gives
a strongly coCartesian map of inverse images: transport keeps universal multilinear maps.

## Main results

* `isStronglyCocartesian_transportHom`: transports of coCartesian maps are coCartesian.
* `isStronglyCocartesian_crystalTuples_map`: the statement.
-/

universe u

noncomputable section

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Opposite InfinityCat
open AlgebraicGeometry.Scheme (ComplexMultilinearMap KFlatTuple)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.KFlatTuple

open _root_.AlgebraicGeometry.Scheme.KFlatTuple

variable {S : Scheme.{u}} {P Q : ObjectProperty (Over S)}

/-- A map of tuples which is strongly coCartesian among tuples on more schemes is one. -/
theorem isStronglyCocartesian_of_ofLE_map (h : P ≤ Q) {A B : KFlatTuple P} (φ : A ⟶ B)
    (hφ : (proj.{u} (P := Q)).IsStronglyCocartesian ((proj.{u} (P := Q)).map ((ofLE h).map φ))
      ((ofLE h).map φ)) :
    (proj.{u} (P := P)).IsStronglyCocartesian ((proj.{u} (P := P)).map φ) φ where
  universal_property' {C} g ψ hψ := by
    let p := proj.{u} (P := P)
    let q := proj.{u} (P := Q)
    let ι := (ObjectProperty.ιOfLE h).op.prod (𝟭 FinPtd.{u + 1})
    let g' : q.obj ((ofLE h).obj B) ⟶ q.obj ((ofLE h).obj C) := ι.map g
    have : q.IsHomLift (q.map ((ofLE h).map φ) ≫ g') ((ofLE h).map ψ) := by
      have e : q.map ((ofLE h).map φ) ≫ g' = q.map ((ofLE h).map ψ) :=
        (ι.map_comp (p.map φ) g).symm.trans
          (congrArg ι.map (IsHomLift.eq_of_isHomLift p (p.map φ ≫ g) ψ))
      rw [e]
      exact IsHomLift.map q _
    obtain ⟨χ, ⟨hl, hχ⟩, huniq⟩ :=
      hφ.universal_property' (b' := (ofLE h).obj C) (g') ((ofLE h).map ψ)
    refine ⟨⟨χ.base, χ.index, χ.map⟩, ⟨?_, ?_⟩, ?_⟩
    · have e := IsHomLift.eq_of_isHomLift q (g') χ
      have e' : g = p.map (⟨χ.base, χ.index, χ.map⟩ : B ⟶ C) :=
        Prod.ext (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
          (congrArg (fun t : _ × _ => t.1.unop.hom) e :))) (congrArg Prod.snd e :)
      rw [e']
      exact IsHomLift.map p _
    · exact congrArg (fun t : (ofLE h).obj A ⟶ (ofLE h).obj C =>
        (⟨t.base, t.index, t.map⟩ : A ⟶ C)) hχ
    · rintro χ' ⟨hl', hχ'⟩
      have e : q.map ((ofLE h).map χ') = g' :=
        (congrArg ι.map (IsHomLift.eq_of_isHomLift p g χ')).symm
      have : q.IsHomLift (g') ((ofLE h).map χ') := by
        rw [← e]
        exact IsHomLift.map q _
      have := huniq ((ofLE h).map χ') ⟨this, congrArg (ofLE h).map hχ'⟩
      exact congrArg (fun t : (ofLE h).obj B ⟶ (ofLE h).obj C =>
        (⟨t.base, t.index, t.map⟩ : B ⟶ C)) this

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.KFlatTuple

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

variable {k : Type u} [CommRing k] {P Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- Transports of strongly coCartesian maps are strongly coCartesian. -/
theorem isStronglyCocartesian_transportHom {D : DModuleTuple P}
    {C : KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))}
    (Ψ : underlyingTuple D ⟶ C) (g : C.base.obj ⟶ D.base.obj)
    (hg : InfinitesimallyClose g.left Ψ.base.left)
    (hΨ : (KFlatTuple.proj.{u}).IsStronglyCocartesian ((KFlatTuple.proj.{u}).map Ψ) Ψ) :
    (KFlatTuple.proj.{u}).IsStronglyCocartesian
      ((KFlatTuple.proj.{u}).map (transportHom Ψ g hg)) (transportHom Ψ g hg) := by
  let p := KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))
  let α : Fin D.arity → Option (Fin C.arity) := Ψ.index
  choose T u hT hu using fun j => Scheme.ComplexMultilinearMap.exists_isUniversal Ψ.base.left
    (fun a : {a : Fin D.arity // α a = some j} =>
      ((underlyingKFlat D.base.obj).obj (D.complex a.1)).obj)
    fun a => ((underlyingKFlat D.base.obj).obj (D.complex a.1)).property
  let B : KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))) :=
    ⟨C.base, C.arity, fun j => ⟨T j, hT j⟩⟩
  let ψ : underlyingTuple D ⟶ B := ⟨Ψ.base, α, u⟩
  have hψ : p.IsStronglyCocartesian (p.map Ψ) ψ :=
    KFlatTuple.isStronglyCocartesian_of_isUniversal ψ hu
  let χ := Functor.IsCocartesian.codomainUniqueUpToIso p (p.map Ψ) ψ Ψ
  have hfac : ψ ≫ χ.hom = Ψ := Functor.IsCocartesian.fac p (p.map Ψ) ψ Ψ
  have hb : χ.hom.base ≫ g = g := by
    have hl : p.IsHomLift (𝟙 (p.obj C)) χ.hom :=
      Functor.IsCocartesian.map_isHomLift p (p.map Ψ) ψ Ψ
    have e : 𝟙 (p.obj C) = p.map χ.hom := @IsHomLift.eq_of_isHomLift _ _ _ _ p B C _ _ hl
    have e' : 𝟙 C.base.obj = χ.hom.base := congrArg (fun t : _ × _ => t.1.unop.hom) e
    exact (congrArg (· ≫ g) e'.symm).trans (Category.id_comp g)
  have hgψ : InfinitesimallyClose g.left ψ.base.left := hg
  have eT : transportHom ψ g hgψ ≫ χ.hom = transportHom Ψ g hg :=
    (transportHom_comp ψ hgψ χ.hom).trans (transportHom_congr hfac hb _)
  have := KFlatTuple.isStronglyCocartesian_of_isUniversal (transportHom ψ g hgψ) fun j =>
    isUniversal_transportComplex
      (K := fun i : {i : Fin D.arity // α i = some j} => (D.complex i.1).obj) hgψ (hu j)
  rw [← eT, Functor.map_comp]
  infer_instance

namespace CrystalPoint

variable [Algebra ℚ k] {z w : CrystalPoint P Q}

/-- The crystal sends a map of points with a strongly coCartesian map of underlying tuples to a
strongly coCartesian map. -/
theorem isStronglyCocartesian_crystalTuples_map (F : z ⟶ w)
    (hF : (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((KFlatTuple.proj.{u} (P := P)).map (DModuleTuple.forget.map F.tuple))
      (DModuleTuple.forget.map F.tuple)) :
    (KFlatTuple.proj.{u} (P := Q)).IsStronglyCocartesian
      ((KFlatTuple.proj.{u} (P := Q)).map ((crystalTuples P Q).map F))
      ((crystalTuples P Q).map F) := by
  let p := KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))
  have hF' : p.IsStronglyCocartesian (p.map (underlyingHom F.tuple)) (underlyingHom F.tuple) :=
    Scheme.KFlatTuple.isStronglyCocartesian_ofLE_map le_top (DModuleTuple.forget.map F.tuple) hF
  have hw : p.IsStronglyCocartesian (p.map (toPoint w)) (toPoint w) :=
    KFlatTuple.isStronglyCocartesian_of_isUniversal _ (isUniversal_toPoint w)
  have hz : p.IsStronglyCocartesian (p.map (toPoint z)) (toPoint z) :=
    KFlatTuple.isStronglyCocartesian_of_isUniversal _ (isUniversal_toPoint z)
  have hT : p.IsStronglyCocartesian (p.map (transportedUnit F)) (transportedUnit F) := by
    refine isStronglyCocartesian_transportHom _ _ F.close ?_
    rw [Functor.map_comp]
    infer_instance
  refine Scheme.KFlatTuple.isStronglyCocartesian_of_ofLE_map le_top _ ?_
  have : p.IsStronglyCocartesian (p.map (toPoint z) ≫ p.map (crystalMap F))
      (toPoint z ≫ crystalMap F) := by
    rw [← Functor.map_comp, toPoint_crystalMap]
    exact hT
  exact Functor.IsStronglyCocartesian.of_comp p (f := p.map (toPoint z))
    (g := p.map (crystalMap F)) (φ := toPoint z) (ψ := crystalMap F)

end CrystalPoint

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals
