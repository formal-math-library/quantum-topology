import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ComplexVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.OriginClasses

/-!
# Values of the vectors of representations at the trivial torsor

On the slice of a classifying stack under the trivial torsor the sheaf of a representation has the
vectors of the representation as sections. Their values at the trivial torsor over the field are the
classes of the vectors, up to one scalar for all representations.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.valueColours_map_vector`: the sections as maps of values.
* `SatakeTheory.CoarseFunctor.exists_vectorValue`: their homology.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  DerivedGeometry DerivedGeometry.ComoduleTuple DerivedGeometry.PerfectStacks
  DerivedGeometry.TrivialTorsors InfinityCat.SymmetricMonoidalInfinityCategory
  LanglandsSpectral.RankOne
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Symmetric monoidal functors on colours of the underlying infinity-category. -/
theorem colourFunctor_map_underlying {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
    {A B : ((truncation 2).obj (underlying C.proj : SSet.{u})).HomotopyCategory} (φ : A ⟶ B) :
    (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf)).map ((underlyingToColours C).map φ) =
        (underlyingToColours D).map ((HoCat.functor (underlyingFunctor hf)).map φ) :=
  (Category.comp_id _).symm.trans
    (((underlyingToColoursIso hf).hom.naturality φ).trans (Category.id_comp _))

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The trivial representation of dimension one. -/
abbrev trivialRep : FDComod.{u, u} k H :=
  (𝟙_ (FDComod.{u, u} k k)).restrict (Bialgebra.unitBialgHom k H : k →ₗc[k] H)

/-- A vector of a representation, as a linear map of complexes. -/
def vectorMap {V : FDComod.{u, u} k H} (v : V.carrier) :
    (single (degreeZero (trivialRep k H))).toModuleTuple ⟶ (single (degreeZero V)).toModuleTuple :=
  ((restrictColours (Bialgebra.unitBialgHom k H)).map
    (repColourMap (fromGround (V := forgetRep V) v))).1.1 ≫ fromTrivial (single (degreeZero V))

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {Z P : Prestack k} {G : (sections k H : SSet.{u + 1}) ⟶ (Prestack.qcohMonoidal hm Z).total}
  (hl : IsSymMonFunctor (proj k H) (Prestack.qcohMonoidal hm Z).proj (toSections k H ≫ G))

/-- The sheaf of a representation. -/
def sheafVertex (V : FDComod.{u, u} k H) : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(toSections k H ≫ G).app _ (nerveEquiv.symm (single (degreeZero V))),
    (mem_fibre_iff (Prestack.qcohMonoidal hm Z) _).2 ((complexColours hl).obj (repColour V)).2⟩

variable (p : P ⟶ Z) {E : (Prestack.qcohMonoidal hm P).total ⟶ (groundModules k).total}
  (hE : IsSymmetricMonoidalFunctor (Prestack.qcohMonoidal hm P) (groundModules k) E)
  (ν : (sliceOperators hl p).functor ⋙ (ofSymMon hE).functor ≅
    originOperators k H ⋙ complexModules k)

/-- Complexes of vector spaces as sheaves on the slice. -/
abbrev groundSheaves : ComplexColours k k ⥤ ColoursQCoh hm P :=
  restrictColours (Bialgebra.unitBialgHom k H) ⋙ complexColours hl ⋙
    Prestack.pullbackColourMap hm p

/-- **Vectors as maps of values** at the trivial torsor over the field. -/
theorem valueColours_map_vector {V : FDComod.{u, u} k H} (v : V.carrier)
    {w : (groundSheaves hl p).obj (repColour (forgetRep V)) ⟶
      (complexColours hl ⋙ Prestack.pullbackColourMap hm p).obj (repColour V)}
    (hw : ((valueColours hE).map w).1 ≫ ν.hom.app (repColour V).1 =
      ν.hom.app ((trivialTuples k H).obj (repColour V).1) ≫
        (complexModules k).map (trivialValue (repColour V).1).hom) {Q : ColoursQCoh hm P}
    (y : Q ⟶ (groundSheaves hl p).obj (repColour (𝟙_ (FDComod.{u, u} k k)))) :
    ((valueColours hE).map (y ≫ (degreeZeroPoint k k ⋙ groundSheaves hl p).map
        (fromGround (V := forgetRep V) v) ≫ w)).1 ≫ ν.hom.app (single (degreeZero V)) =
      (((valueColours hE).map y).1 ≫ ν.hom.app (single (degreeZero (trivialRep k H)))) ≫
        (complexModules k).map (linearValue (vectorMap v)) := by
  let g := ((restrictColours (Bialgebra.unitBialgHom k H)).map
    (repColourMap (fromGround (V := forgetRep V) v))).1
  have hg := ν.hom.naturality g
  have h : (originOperators k H).map g ≫ (trivialValue (repColour V).1).hom =
      linearValue (vectorMap v) := (linearValue_comp g.1 (fromTrivial (repColour V).1)).symm
  have h' := ((complexModules k).map_comp ((originOperators k H).map g)
    (trivialValue (repColour V).1).hom).symm.trans (congrArg (complexModules k).map h)
  rw [Functor.map_comp, Functor.map_comp]
  refine (Category.assoc ((valueColours hE).map y).1 _ _).trans (Eq.trans ?_
    (Category.assoc ((valueColours hE).map y).1 _ _).symm)
  refine congrArg (((valueColours hE).map y).1 ≫ ·) ?_
  refine (Category.assoc _ ((valueColours hE).map w).1 _).trans ((congrArg (_ ≫ ·) hw).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h')

/-- The homology in degree zero of the value of a sheaf on the slice. -/
abbrev sliceHomology : StableHomotopy (Prestack.isStableCategory_qcoh P) ⥤ RingModule k :=
  HoCat.functor (underlyingFunctor hE) ⋙ moduleHomology (algebraVertex (resolvedGround k))

/-- **The values of the vectors** at the trivial torsor over the field are the classes of the
vectors, up to one scalar. -/
theorem exists_vectorValue
    (hν : ∀ X, ∃ h, (homotopyIndex (groundModules k).proj).map (ν.hom.app X) = eqToHom h)
    {w : ∀ V : FDComod.{u, u} k H, (groundSheaves hl p).obj (repColour (forgetRep V)) ⟶
      (complexColours hl ⋙ Prestack.pullbackColourMap hm p).obj (repColour V)}
    (hw : ∀ V, ((valueColours hE).map (w V)).1 ≫ ν.hom.app (repColour V).1 =
      ν.hom.app ((trivialTuples k H).obj (repColour V).1) ≫
        (complexModules k).map (trivialValue (repColour V).1).hom)
    (y : (toColours hm P).obj (unitObject P) ⟶
      (groundSheaves hl p).obj (repColour (𝟙_ (FDComod.{u, u} k k)))) [IsIso y]
    {o : ((sliceHomology hE).obj (unitObject P)).module}
    (ho : Function.Bijective fun r : ((sliceHomology hE).obj (unitObject P)).ring => r • o) :
    ∃ r : k, r ≠ 0 ∧ ∀ V : FDComod.{u, u} k H,
      ∃ n : (HoCat.functor (underlyingFunctor hE)).obj
          ((hoPull p).obj (hoObj (sheafVertex hl V))) ⟶ HomotopyCategory.mk (valueVertex V),
        ((underlyingToColours (groundModules k)).map n).1 = ν.hom.app (single (degreeZero V)) ∧
          ∀ (v : V.carrier) (s : unitObject P ⟶ (hoPull p).obj (hoObj (sheafVertex hl V))),
            (toColours hm P).map s = y ≫ (degreeZeroPoint k k ⋙ groundSheaves hl p).map
              (fromGround (V := forgetRep V) v) ≫ w V →
            ((moduleHomology _).map n).map (((sliceHomology hE).map s).map o) =
              valueElement V (r • v) := by
  let U := underlyingToColours (groundModules k)
  have : U.IsEquivalence := isEquivalence_underlyingToColours (groundModules k)
  let W := moduleHomology (algebraVertex (resolvedGround k))
  let c (V : FDComod.{u, u} k H) : U.obj ((HoCat.functor (underlyingFunctor hE)).obj
      ((hoPull p).obj (hoObj (sheafVertex hl V)))) ⟶ U.obj (HomotopyCategory.mk (valueVertex V)) :=
    ⟨ν.hom.app (single (degreeZero V)),
      isHomLift_id_of_map (hν _) (U.obj (HomotopyCategory.mk (valueVertex V))).2⟩
  have (V : FDComod.{u, u} k H) : IsIso (c V) :=
    @isIso_colourHom _ _ _ _ _ _ (inferInstanceAs (IsIso (ν.hom.app (single (degreeZero V)))))
  let y' : U.obj ((HoCat.functor (underlyingFunctor hE)).obj (unitObject P)) ⟶
      U.obj ((HoCat.functor (underlyingFunctor hE)).obj
        ((hoPull p).obj (hoObj (sheafVertex hl (trivialRep k H))))) := (valueColours hE).map y
  have : IsIso y' := inferInstanceAs (IsIso ((valueColours hE).map y))
  let a : (HoCat.functor (underlyingFunctor hE)).obj (unitObject P) ⟶
      HomotopyCategory.mk (valueVertex (trivialRep k H)) := U.preimage (y' ≫ c (trivialRep k H))
  have ha : U.map a = y' ≫ c (trivialRep k H) := U.map_preimage _
  have : IsIso (U.map a) := ha ▸ inferInstance
  have : IsIso a := isIso_of_reflects_iso a U
  obtain ⟨r, hr⟩ := (bijective_valueElement (trivialRep k H)).2 ((W.map a).map o)
  refine ⟨r, fun h => ?_, fun V => ⟨U.preimage (c V), congrArg Subtype.val (U.map_preimage (c V)),
    fun v s hs => ?_⟩⟩
  · have ho₀ : (W.map a).map o = 0 := hr.symm.trans ((congrArg _ h).trans (map_zero _))
    have h₁ (x : (W.obj ((HoCat.functor (underlyingFunctor hE)).obj (unitObject P))).module) :
        (inv (W.map a)).map ((W.map a).map x) = x :=
      congrArg (fun f => RingModule.Hom.map f x) (IsIso.hom_inv_id (W.map a))
    have h₂ (x : (W.obj (HomotopyCategory.mk (valueVertex (trivialRep k H)))).module) :
        (W.map a).map ((inv (W.map a)).map x) = x :=
      congrArg (fun f => RingModule.Hom.map f x) (IsIso.inv_hom_id (W.map a))
    have ho₁ : o = 0 := (h₁ o).symm.trans ((congrArg _ ho₀).trans (map_zero _))
    obtain ⟨r', hr'⟩ := ho.2 ((inv (W.map a)).map (valueElement (trivialRep k H) (1 : k)))
    have h₃ : valueElement (trivialRep k H) (1 : k) = 0 := by
      rw [← h₂ (valueElement (trivialRep k H) (1 : k)), ← hr', ho₁]
      exact (congrArg _ (smul_zero r')).trans (map_zero _)
    exact (one_ne_zero : (1 : k) ≠ 0)
      ((bijective_valueElement (trivialRep k H)).1 (h₃.trans (map_zero _).symm))
  · obtain ⟨l, hl', hl₀⟩ := exists_linearClass (vectorMap v) rfl (μ := fun c : k => c • v)
      fun c => by
      let g := ((restrictColours (Bialgebra.unitBialgHom k H)).map
        (repColourMap (fromGround (V := forgetRep V) v))).1.1
      exact congrArg (fun F : (single (degreeZero (trivialRep k H))).toModuleTuple ⟶
        (single (degreeZero V)).toModuleTuple => (F.maps (0 : Fin 1)).toFun
          (zeroElems (V := fun _ : Fin 1 => trivialRep k H) fun _ => c)) (Category.comp_id g)
    have h : (HoCat.functor (underlyingFunctor hE)).map s ≫ U.preimage (c V) = a ≫ l := by
      refine U.map_injective (Subtype.ext ?_)
      have h₁ := colourFunctor_map_underlying hE s
      have h₂ := valueColours_map_vector hl p hE ν v (hw V) y
      have h₃ : (U.map (U.preimage (c V))).1 = ν.hom.app (single (degreeZero V)) :=
        congrArg Subtype.val (U.map_preimage (c V))
      have h₄ := congrArg (fun f => ((valueColours hE).map f).1) hs
      rw [U.map_comp, U.map_comp, ha]
      refine (congrArg₂ (· ≫ ·) ((congrArg Subtype.val h₁).symm.trans h₄) h₃).trans (h₂.trans ?_)
      exact congrArg (_ ≫ ·) hl'.symm
    refine (congrArg (fun f => RingModule.Hom.map f o) ((W.map_comp _ _).symm.trans
      ((congrArg W.map h).trans (W.map_comp a l)))).trans ?_
    exact (congrArg (W.map l).map hr.symm).trans (hl₀ r)

end SatakeTheory.CoarseFunctor

end
