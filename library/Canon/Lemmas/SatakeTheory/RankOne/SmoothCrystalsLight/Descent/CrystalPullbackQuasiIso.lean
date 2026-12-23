import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Fibre
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.GlobalTransport.TuplePoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization

/-!
# Crystals of quasi-isomorphisms at a fixed point

The crystal of a map of tuples of D-modules at a fixed point of their scheme is the inverse image
of the underlying map, and inverse image keeps quasi-isomorphisms of K-flat complexes.  The steps
are stated for tuples of any length, so that the kernel never unfolds a functor of tuples; they
replace the corresponding results of `Lemmas/DerivedGeometry/SmoothCrystals/Descent`.

## Main results

* `SatakeTheory.SmoothCrystalsLight.quasiIso_underlyingKFlat_map`;
* `SatakeTheory.SmoothCrystalsLight.verticalQuasiIso_crystalTuples_map`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Opposite AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry InfinityCat
  DerivedGeometry
open DerivedGeometry.SmoothCrystals SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.CrystalPoint
open AlgebraicGeometry.Scheme (KFlatTuple)

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- A quasi-isomorphism of K-flat complexes of quasi-coherent D-modules is one of the underlying
complexes. -/
theorem quasiIso_underlyingKFlat_map {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} {K L : (isKFlatDModuleComplex X).FullSubcategory}
    (φ : K ⟶ L) (hφ : (qcQuasiIso X).inverseImage (fromKFlat X) φ) :
    QuasiIso ((underlyingKFlat X).map φ).hom := by
  let W := HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
    (ComplexShape.up ℤ)
  have h : W φ.hom := (W.arrow_mk_iso_iff (Arrow.isoMk ((fromKFlatIso X).app K)
    ((fromKFlatIso X).app L) ((fromKFlatIso X).hom.naturality φ).symm)).1 hφ
  have : QuasiIso φ.hom := h
  have : (forgetAction X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forgetAction X)).2 h

/-- A morphism lies over its image. -/
theorem isHomLift_of_map_eq {C D : Type*} [Category C] [Category D] (p : C ⥤ D) {a b : C}
    (f : a ⟶ b) {R : D} (g : R ⟶ R) (ha : p.obj a = R) (hb : p.obj b = R)
    (h : eqToHom ha.symm ≫ p.map f ≫ eqToHom hb = g) : p.IsHomLift g f :=
  IsHomLift.of_fac p g f ha hb h.symm

variable {k : Type u} [CommRing k] {P Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- A map over the identity of a scheme that is vertical among tuples on all schemes is vertical
among tuples on the schemes with the property. -/
theorem verticalQuasiIso_of_top {S : Q.FullSubcategory} {n : ℕ}
    (A B : Fin n → (Scheme.isKFlatQuasicoherent S.obj.left).FullSubcategory)
    (Φ : (⟨⟨S.obj, trivial⟩, n, A⟩ :
        KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))) ⟶
      ⟨⟨S.obj, trivial⟩, n, B⟩)
    (hb : Φ.base = 𝟙 S.obj) (hi : Φ.index = some) (h : KFlatTuple.verticalQuasiIso ⊤ Φ) :
    KFlatTuple.verticalQuasiIso Q
      (⟨Φ.base, Φ.index, Φ.map⟩ : (⟨S, n, A⟩ : KFlatTuple Q) ⟶ ⟨S, n, B⟩) := by
  obtain ⟨ψ, rfl⟩ := KFlatTuple.exists_ofHoms_eq Φ hb hi
  exact KFlatTuple.verticalQuasiIso.of_quasiIso _ _ _ _ ψ
    ((KFlatTuple.verticalQuasiIso_ofHoms_iff
      (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))) (X := ⟨S.obj, trivial⟩)
      (K := A) (L := B) ψ).1 h)

/-- A map that is vertical among tuples on the schemes with a property is vertical among tuples on
all schemes. -/
theorem verticalQuasiIso_top_of {C C' : KFlatTuple P} (H : C ⟶ C')
    (h : KFlatTuple.verticalQuasiIso P H) :
    KFlatTuple.verticalQuasiIso ⊤ (⟨H.base, H.index, H.map⟩ :
      (⟨⟨C.base.obj, trivial⟩, C.arity, C.complex⟩ :
          KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))) ⟶
        ⟨⟨C'.base.obj, trivial⟩, C'.arity, C'.complex⟩) := by
  obtain ⟨X, n, K, L, ψ, hψ⟩ := h
  exact KFlatTuple.verticalQuasiIso.of_quasiIso
    (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))) ⟨X.obj, trivial⟩ n K L ψ hψ

/-- A map of tuples of D-modules with vertical map of tuples has a vertical underlying map. -/
theorem verticalQuasiIso_underlyingHom {D D' : DModuleTuple P} (G : D ⟶ D')
    (h : KFlatTuple.verticalQuasiIso P G.1) :
    KFlatTuple.verticalQuasiIso ⊤ (underlyingHom (D := D) (D' := D') G) :=
  verticalQuasiIso_top_of (C := D.toKFlatTuple) (C' := D'.toKFlatTuple) G.1 h

/-- A quasi-isomorphism is a vertical map of tuples of length one, for any functor to complexes of
quasi-coherent sheaves.  With the functor a variable, the kernel cannot unfold it. -/
theorem verticalQuasiIso_ofHoms_single
    (F : ∀ Y : P.FullSubcategory, (isKFlatDModuleComplex Y.obj).FullSubcategory ⥤
      (Scheme.isKFlatQuasicoherent Y.obj.left).FullSubcategory)
    {X : P.FullSubcategory} {K L : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (ψ : (F X).obj K ⟶ (F X).obj L) (h : QuasiIso ψ.hom) :
    @KFlatTuple.verticalQuasiIso _ P
      (⟨(DModuleTuple.singleObj X K).base, (DModuleTuple.singleObj X K).arity, fun i =>
          (F (DModuleTuple.singleObj X K).base).obj ((DModuleTuple.singleObj X K).complex i)⟩ :
        KFlatTuple P)
      (⟨(DModuleTuple.singleObj X L).base, (DModuleTuple.singleObj X L).arity, fun i =>
          (F (DModuleTuple.singleObj X L).base).obj ((DModuleTuple.singleObj X L).complex i)⟩ :
        KFlatTuple P)
      (KFlatTuple.ofHoms (X := (DModuleTuple.singleObj X K).base)
        (K := fun i =>
          (F (DModuleTuple.singleObj X K).base).obj ((DModuleTuple.singleObj X K).complex i))
        (L := fun i =>
          (F (DModuleTuple.singleObj X L).base).obj ((DModuleTuple.singleObj X L).complex i))
        fun _ => ψ) :=
  KFlatTuple.verticalQuasiIso.of_quasiIso (P := P) _ _ _ _ (fun _ => ψ) fun _ => h

/-- A quasi-isomorphism is a vertical map of tuples of length one. -/
theorem verticalQuasiIso_singleMap {X : P.FullSubcategory}
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L)
    (hφ : QuasiIso ((underlyingKFlat X.obj).map φ).hom) :
    KFlatTuple.verticalQuasiIso P (DModuleTuple.singleMap X φ).1 :=
  verticalQuasiIso_ofHoms_single (fun Y => underlyingKFlat Y.obj) ((underlyingKFlat X.obj).map φ)
    hφ

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- Over a point that the map of tuples respects, the crystal is the map of tuples followed by the
units. -/
theorem toPoint_comp_crystalMap {z w : CrystalPoint P Q} (F : z ⟶ w)
    (e : F.source ≫ z.point = w.point ≫ F.tuple.1.base) :
    toPoint z ≫ crystalMap F = underlyingHom F.tuple ≫ toPoint w :=
  (toPoint_crystalMap F).trans (transportHom_self _ e F.close)

/-- Transport along units that are cocartesian over one map keeps the vertical class. -/
theorem verticalQuasiIso_crystalMap {z w : CrystalPoint P Q} (F : z ⟶ w)
    {i j : (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))).FullSubcategoryᵒᵖ × FinPtd.{u + 1}}
    (f : i ⟶ j)
    (hz : Functor.IsStronglyCocartesian
      (KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))) f
      (toPoint z))
    (hw : Functor.IsStronglyCocartesian
      (KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))) f
      (toPoint w))
    (hF : Functor.IsHomLift
      (KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))) (𝟙 j)
      (crystalMap F))
    (e : F.source ≫ z.point = w.point ≫ F.tuple.1.base)
    (hW : KFlatTuple.verticalQuasiIso ⊤ (underlyingHom F.tuple)) :
    KFlatTuple.verticalQuasiIso ⊤ (crystalMap F) :=
  Scheme.KFlatTuple.isStableVertical_verticalQuasiIso.transport f (toPoint z) (toPoint w)
    (underlyingHom F.tuple) (crystalMap F) hz hw hF (toPoint_comp_crystalMap F e) hW

variable [Algebra ℚ k]

/-- At a fixed point the crystal of a vertical map of tuples is vertical. -/
theorem verticalQuasiIso_crystalTuples_map_of_vertical {X : P.FullSubcategory} {n : ℕ}
    {A B : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory} {S : Q.FullSubcategory}
    {p : S.obj ⟶ X.obj}
    (F : (⟨⟨X, n, A⟩, S, p⟩ : CrystalPoint P Q) ⟶ ⟨⟨X, n, B⟩, S, p⟩)
    (hb : F.tuple.1.base = 𝟙 X.obj) (hi : F.tuple.1.index = some) (hs : F.source = 𝟙 S.obj)
    (hW : KFlatTuple.verticalQuasiIso ⊤ (underlyingHom
      (D := (⟨⟨X, n, A⟩, S, p⟩ : CrystalPoint P Q).tuple)
      (D' := (⟨⟨X, n, B⟩, S, p⟩ : CrystalPoint P Q).tuple) F.tuple)) :
    KFlatTuple.verticalQuasiIso Q ((crystalTuples P Q).map F) := by
  have hb' : (crystalMap F).base = 𝟙 S.obj := (crystalMap_base F).trans hs
  have hi' : (crystalMap F).index = some := (crystalMap_index F).trans hi
  refine verticalQuasiIso_of_top (Q := Q) (S := S)
    (crystalTop (⟨⟨X, n, A⟩, S, p⟩ : CrystalPoint P Q)).complex
    (crystalTop (⟨⟨X, n, B⟩, S, p⟩ : CrystalPoint P Q)).complex (crystalMap F) hb' hi'
    (verticalQuasiIso_crystalMap F
      ((KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))).map
        (toPoint (⟨⟨X, n, A⟩, S, p⟩ : CrystalPoint P Q)))
      (KFlatTuple.isStronglyCocartesian_of_isUniversal _
        (isUniversal_toPoint (⟨⟨X, n, A⟩, S, p⟩ : CrystalPoint P Q)))
      (show Functor.IsStronglyCocartesian
          (KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))))
          ((KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))).map
            (toPoint (⟨⟨X, n, B⟩, S, p⟩ : CrystalPoint P Q)))
          (toPoint (⟨⟨X, n, B⟩, S, p⟩ : CrystalPoint P Q))
        from KFlatTuple.isStronglyCocartesian_of_isUniversal _
          (isUniversal_toPoint (⟨⟨X, n, B⟩, S, p⟩ : CrystalPoint P Q)))
      (isHomLift_of_map_eq _ _ _ rfl rfl ((Category.id_comp _).trans ((Category.comp_id _).trans
        (Prod.ext (congrArg (fun b => Quiver.Hom.op (ObjectProperty.homMk b)) hb') hi'))))
      ?_ hW)
  change F.source ≫ p = p ≫ F.tuple.1.base
  rw [hs, hb]
  exact (Category.id_comp p).trans (Category.comp_id p).symm

/-- The same, with the two tuples written in any form. -/
theorem verticalQuasiIso_crystalTuples_map_of_eq {X : P.FullSubcategory} {n : ℕ}
    {A B : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory} {S : Q.FullSubcategory}
    {D D' : DModuleTuple P} {p : S.obj ⟶ D.base.obj} {q : S.obj ⟶ D'.base.obj}
    (F : (⟨D, S, p⟩ : CrystalPoint P Q) ⟶ ⟨D', S, q⟩) (hD : D = ⟨X, n, A⟩) (hD' : D' = ⟨X, n, B⟩)
    (hpq : HEq p q) (hb : HEq F.tuple.1.base (𝟙 X.obj))
    (hi : HEq F.tuple.1.index (some : Fin n → Option (Fin n))) (hs : F.source = 𝟙 S.obj)
    (hW : KFlatTuple.verticalQuasiIso ⊤ (underlyingHom
      (D := (⟨D, S, p⟩ : CrystalPoint P Q).tuple) (D' := (⟨D', S, q⟩ : CrystalPoint P Q).tuple)
      F.tuple)) :
    KFlatTuple.verticalQuasiIso Q ((crystalTuples P Q).map F) := by
  subst hD hD'
  cases hpq
  exact verticalQuasiIso_crystalTuples_map_of_vertical F (eq_of_heq hb) (eq_of_heq hi) hs hW

/-- At a fixed point the crystals of quasi-isomorphisms are tuples of quasi-isomorphisms. -/
theorem verticalQuasiIso_crystalTuples_map {X : P.FullSubcategory} {S : Q.FullSubcategory}
    {p : S.obj ⟶ X.obj} {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L)
    (hφ : QuasiIso ((underlyingKFlat X.obj).map φ).hom)
    (F : (⟨(DModuleTuple.single X).obj K, S, p⟩ : CrystalPoint P Q) ⟶
      ⟨(DModuleTuple.single X).obj L, S, p⟩)
    (ht : F.tuple = (DModuleTuple.single X).map φ) (hs : F.source = 𝟙 S.obj) :
    KFlatTuple.verticalQuasiIso Q ((crystalTuples P Q).map F) :=
  verticalQuasiIso_crystalTuples_map_of_eq (A := fun _ : Fin 1 => K) (B := fun _ : Fin 1 => L) F
    rfl rfl HEq.rfl (heq_of_eq (congrArg (fun G => G.1.base) ht))
    (heq_of_eq (congrArg (fun G => G.1.index) ht)) hs
    (verticalQuasiIso_underlyingHom F.tuple
      (Eq.mpr (congrArg (fun G => KFlatTuple.verticalQuasiIso P G.1) ht)
        (verticalQuasiIso_singleMap φ hφ)))

end SatakeTheory.RankOne.SmoothCrystalsLight

end
