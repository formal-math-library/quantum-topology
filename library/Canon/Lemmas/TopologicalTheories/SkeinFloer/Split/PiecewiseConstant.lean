/-
Complexes which on each open piece are the constant sheaf of rank one in one degree.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.PieceSheaves
import Canon.Lemmas.TopologicalTheories.SkeinFloer.DerivedDescent
import Mathlib.Algebra.Homology.CochainComplexPlus

/-!
# Piecewise constant complexes

Given disjoint open pieces `S i` covering `X` and degrees `d i`, a complex is piecewise constant
when for each `j` a global section of its `j`-th cohomology sheaf generates it freely on the pieces
of degree `j` and the other stalks vanish.  Such a complex exists, any two are isomorphic in the
derived category by an isomorphism carrying generators to generators, and on each piece it is the
constant sheaf of rank one in the degree of the piece.

## Main results

* `FarTopology.SkeinFloer.exists_pieceModel`: existence.
* `FarTopology.SkeinFloer.exists_iso_of_pieceGenerators`: uniqueness.
* `FarTopology.SkeinFloer.nonempty_derivedInverseImage_iso_single_of_pieceGenerators`: the complex
  on one piece.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite TopCat TopCat.Sheaf.Microlocal MicrolocalSheaf

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type u} [Ring R] {X : TopCat.{u}} {ι : Type*} {S : ι → Opens X} {d : ι → ℤ}

variable (S d) in
/-- The union of the pieces of a degree. -/
def degreePiece (j : ℤ) : Opens X := ⨆ i : {i // d i = j}, S i.1

/-- A point of a piece lies in the union of the pieces of its degree. -/
theorem mem_degreePiece {i : ι} {j : ℤ} (h : d i = j) {x : X} (hx : x ∈ S i) :
    x ∈ degreePiece S d j :=
  Opens.mem_iSup.2 ⟨⟨i, h⟩, hx⟩

variable (hd : Pairwise fun a b => Disjoint (S a) (S b)) (hc : ⨆ a, S a = ⊤)

include hd in
/-- A point of a piece lies in the union of the pieces of no other degree. -/
theorem notMem_degreePiece {i : ι} {j : ℤ} (h : j ≠ d i) {x : X} (hx : x ∈ S i) :
    x ∉ degreePiece S d j := fun hxj => by
  obtain ⟨⟨a, ha⟩, hxa⟩ := Opens.mem_iSup.1 hxj
  rcases eq_or_ne a i with rfl | hai
  · exact h ha.symm
  · exact (hd hai).le_bot (⟨hxa, hx⟩ : x ∈ S a ⊓ S i)

include hd in
/-- The unions for different degrees are disjoint. -/
theorem pairwise_disjoint_degreePiece :
    Pairwise fun a b => Disjoint (degreePiece S d a) (degreePiece S d b) := fun a b hab => by
  refine disjoint_iff_inf_le.2 fun x hx => ?_
  obtain ⟨⟨i, hi⟩, hxi⟩ := Opens.mem_iSup.1 hx.1
  exact (notMem_degreePiece hd (fun h => hab (h.trans hi).symm) hxi hx.2).elim

include hc in
/-- The unions for all degrees cover. -/
theorem iSup_degreePiece : ⨆ j, degreePiece S d j = ⊤ := top_le_iff.1 fun x _ => by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc ▸ (Opens.mem_top x) : x ∈ ⨆ a, S a)
  exact Opens.mem_iSup.2 ⟨d i, mem_degreePiece rfl hi⟩

include hd in
/-- A generated cohomology sheaf vanishes on the pieces of other degrees. -/
theorem isZero_stalk_of_pieceGenerators {C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}
    {s : ∀ j, (C.homology j).presheaf.obj (op ⊤)}
    (hs : ∀ j, IsPieceGenerator (degreePiece S d j) (C.homology j) (s j)) (i : ι) (j : ℤ)
    (hj : j ≠ d i) (x : X) (hx : x ∈ S i) : IsZero ((C.homology j).presheaf.stalk x) :=
  (hs j).1 x (notMem_degreePiece hd hj hx)

include hd hc

/-- **A piecewise constant complex exists.** -/
theorem exists_pieceModel (hbdd : ∃ a : ℤ, ∀ i, a ≤ d i) :
    ∃ (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} R) X))
      (s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤)),
      ∀ j, IsPieceGenerator (degreePiece S d j) (K.obj.homology j) (s j) := by
  choose Y t ht using fun j => exists_isPieceGenerator (R := R)
    (pairwise_disjoint_degreePiece (d := d) hd) (iSup_degreePiece hc) j
  let C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ :=
    { X := Y
      d := fun _ _ => 0 }
  obtain ⟨a, ha⟩ := hbdd
  have hGE : C.IsStrictlyGE a := (CochainComplex.isStrictlyGE_iff _ _).2 fun j hj => by
    change IsZero (Y j)
    rw [IsZero.iff_id_eq_zero]
    refine ObjectProperty.hom_ext _ ?_
    ext U m
    refine TopCat.Presheaf.section_ext (Y j) _ _ _ fun x hx => ?_
    have := ModuleCat.subsingleton_of_isZero ((ht j).1 x fun hxj => by
      obtain ⟨⟨i, hi⟩, -⟩ := Opens.mem_iSup.1 hxj
      have := ha i
      omega)
    exact Subsingleton.elim _ _
  let e : ∀ j, Y j ≅ C.homology j := fun j =>
    have := C.isIso_iCycles j _ rfl rfl
    have := C.isIso_homologyπ _ j rfl rfl
    (asIso (C.iCycles j)).symm ≪≫ asIso (C.homologyπ j)
  refine ⟨⟨C, a, hGE⟩, fun j => (e j).hom.hom.app (op ⊤) (t j), fun j => ?_⟩
  refine ⟨fun x hx => ((ht j).1 x hx).of_iso ((moduleStalk R x).mapIso (e j)).symm,
    fun x hx => ?_⟩
  have he : (fun r : R => r • (C.homology j).presheaf.germ ⊤ x (Opens.mem_top x)
      ((e j).hom.hom.app (op ⊤) (t j))) = fun r : R => (moduleStalk R x).map (e j).hom
        (r • (Y j).presheaf.germ ⊤ x (Opens.mem_top x) (t j)) :=
    funext fun r => ((map_smul ((moduleStalk R x).map (e j).hom).hom r _).trans
      (congrArg (r • ·) (moduleStalk_map_germ (e j).hom ⊤ (Opens.mem_top x) (t j)))).symm
  exact (congrArg Function.Bijective he).mpr (((ConcreteCategory.isIso_iff_bijective
    ((moduleStalk R x).map (e j).hom)).1 inferInstance).comp ((ht j).2 x hx))

/-- **Piecewise constant complexes are isomorphic**, generators to generators. -/
theorem exists_iso_of_pieceGenerators [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [Finite ι] {C C' : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}
    {s : ∀ j, (C.homology j).presheaf.obj (op ⊤)} {s' : ∀ j, (C'.homology j).presheaf.obj (op ⊤)}
    (hs : ∀ j, IsPieceGenerator (degreePiece S d j) (C.homology j) (s j))
    (hs' : ∀ j, IsPieceGenerator (degreePiece S d j) (C'.homology j) (s' j)) :
    ∃ f : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj C',
      ∀ j, ∃ φ : C.homology j ≅ C'.homology j,
      φ.hom.hom.app (op ⊤) (s j) = s' j ∧
        (DerivedCategory.homologyFunctor _ j).map f.hom ≫
            (DerivedCategory.homologyFunctorFactors _ j).hom.app C' =
          (DerivedCategory.homologyFunctorFactors _ j).hom.app C ≫ φ.hom := by
  choose φ hφ using fun j => exists_iso_of_isPieceGenerator (pairwise_disjoint_degreePiece hd)
    (iSup_degreePiece hc) j (hs j) (hs' j)
  obtain ⟨f, hf⟩ := exists_iso_of_pieces hd hc (d := d)
    (isZero_stalk_of_pieceGenerators hd hs) (isZero_stalk_of_pieceGenerators hd hs') φ
  exact ⟨f, fun j => ⟨φ j, hφ j, hf j⟩⟩

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

omit hc in
/-- **On a piece a piecewise constant complex is the constant sheaf in one degree.** -/
theorem nonempty_derivedInverseImage_iso_single_of_pieceGenerators {Z : TopCat.{u}} (g : Z ⟶ X)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} R) Z)] {i : ι} (hg : ∀ z, g z ∈ S i)
    {C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}
    {s : ∀ j, (C.homology j).presheaf.obj (op ⊤)}
    (hs : ∀ j, IsPieceGenerator (degreePiece S d j) (C.homology j) (s j)) :
    Nonempty ((derivedInverseImage R g).obj (DerivedCategory.Q.obj C) ≅
      (DerivedCategory.singleFunctor _ (d i)).obj (rankOneSheaf R Z)) := by
  let P := (derivedInverseImage R g).obj (DerivedCategory.Q.obj C)
  let e : ∀ j, (DerivedCategory.homologyFunctor _ j).obj P ≅ pulledSheaf g (C.homology j) :=
    fun j => homologyInverseImageIso g (DerivedCategory.Q.obj C) j ≪≫
      (TopCat.Sheaf.pullback (ModuleCat.{u} R) g).mapIso
        ((DerivedCategory.homologyFunctorFactors _ j).app C)
  have hstalk : ∀ j z, IsIso (pullbackStalkHom g (C.homology j) z) := fun j z =>
    isIso_pullbackStalkHom g _ z
  have hz : ∀ j, j ≠ d i → IsZero ((DerivedCategory.homologyFunctor _ j).obj P) := fun j hj => by
    refine IsZero.of_iso ?_ (e j)
    rw [IsZero.iff_id_eq_zero]
    refine ObjectProperty.hom_ext _ ?_
    ext U m
    refine TopCat.Presheaf.section_ext (pulledSheaf g (C.homology j)) _ _ _ fun z _ => ?_
    have := hstalk j z
    have : Subsingleton ((pulledSheaf g (C.homology j)).presheaf.stalk z) :=
      ModuleCat.subsingleton_of_isZero (IsZero.of_iso
      (isZero_stalk_of_pieceGenerators hd hs i j hj (g z) (hg z))
      (asIso (pullbackStalkHom g (C.homology j) z)).symm)
    exact Subsingleton.elim _ _
  have : P.IsGE (d i) := (DerivedCategory.isGE_iff P (d i)).2 fun j hj => hz j hj.ne
  have : P.IsLE (d i) := (DerivedCategory.isLE_iff P (d i)).2 fun j hj => hz j hj.ne'
  obtain ⟨F, ⟨eP⟩⟩ := P.exists_iso_singleFunctor_obj_of_isGE_of_isLE (d i)
  let eF : F ≅ pulledSheaf g (C.homology (d i)) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ (d i)).app F).symm ≪≫
      (DerivedCategory.homologyFunctor _ (d i)).mapIso eP.symm ≪≫ e (d i)
  obtain ⟨eC⟩ := nonempty_iso_constantSheaf_of_germ_family (pulledSheaf g (C.homology (d i)))
    (fun z => pullbackStalkHom g (C.homology (d i)) z
      ((C.homology (d i)).presheaf.germ ⊤ (g z) (Opens.mem_top _) (s (d i))))
    (fun z => ⟨(Opens.map g).obj ⊤, trivial, pullSectionOn g _ ⊤ (s (d i)), fun y _ =>
      germ_pullSectionOn g _ ⊤ (s (d i)) y trivial⟩)
    fun z => by
      have hb := (ConcreteCategory.isIso_iff_bijective
        (pullbackStalkHom g (C.homology (d i)) z)).1 (hstalk (d i) z)
      refine (congrArg Function.Bijective ?_).mp
        (hb.comp ((hs (d i)).2 (g z) (mem_degreePiece rfl (hg z))))
      exact funext fun r => map_smul (pullbackStalkHom g (C.homology (d i)) z).hom r _
  exact ⟨eP ≪≫ (DerivedCategory.singleFunctor _ (d i)).mapIso (eF ≪≫ eC.symm)⟩

end FarTopology.SkeinFloer

end
