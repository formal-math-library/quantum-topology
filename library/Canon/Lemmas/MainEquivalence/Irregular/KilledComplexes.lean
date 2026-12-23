import Canon.Lemmas.MainEquivalence.Crystals.NoetherianHomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.CoveredTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.KeptTruncations

/-!
# Complexes whose homology an exact functor kills

Let an exact functor between derived categories of modules preserve coproducts. It is bounded above
if its value at the free module of rank one is, as every complex is built from shifts of this module
by extensions and coproducts. So it kills a complex, bounded or not, if it kills its homology.

## Main results

* `DerivedCategory.isLE_obj_of_isLE`: bounds for the values.
* `DerivedCategory.isZero_obj_of_homology`: complexes with killed homology.
-/

universe u

open CategoryTheory Limits Pretriangulated SatakeTheory.CoarseFunctor Triangulated

noncomputable section

namespace DerivedCategory

/-- The truncation of a complex to one degree is its homology there. -/
theorem nonempty_truncGELE_iso {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (T : DerivedCategory A) (m : ℤ) :
    Nonempty ((TStructure.t.truncGELE m m).obj T ≅
      (singleFunctor A m).obj ((homologyFunctor A m).obj T)) := by
  let H := homologyFunctor A m
  let T' := (TStructure.t.truncLE m).obj T
  have h₁ := TStructure.t.triangleLTGE_distinguished (m + 1) T
  have h₂ := TStructure.t.triangleLTGE_distinguished m T'
  have i₁ : IsIso (H.map ((TStructure.t.truncLTι (m + 1)).app T)) := by
    let G := (TStructure.t.truncGE (m + 1)).obj T
    have : G.IsGE (m + 1) := TStructure.t.isGE_truncGE_obj _ _ _ le_rfl
    have : Epi (H.map ((TStructure.t.truncLTι (m + 1)).app T)) :=
      (HomologySequence.epi_homologyMap_mor₁_iff _ h₁ m).2
        ((isZero_of_isGE G (m + 1) m (by lia)).eq_of_tgt _ _)
    have : Mono (H.map ((TStructure.t.truncLTι (m + 1)).app T)) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _ h₁ (m - 1) m).2
        ((isZero_of_isGE G (m + 1) (m - 1) (by lia)).eq_of_src _ _)
    exact isIso_of_mono_of_epi _
  have i₂ : IsIso (H.map ((TStructure.t.truncGEπ m).app T')) := by
    let G := (TStructure.t.truncLT m).obj T'
    have : G.IsLE (m - 1) := TStructure.t.isLE_truncLT_obj _ _ _
    have : Epi (H.map ((TStructure.t.truncGEπ m).app T')) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ h₂ m (m + 1)).2
        ((isZero_of_isLE G (m - 1) (m + 1) (by lia)).eq_of_tgt _ _)
    have : Mono (H.map ((TStructure.t.truncGEπ m).app T')) :=
      (HomologySequence.mono_homologyMap_mor₂_iff _ h₂ m).2
        ((isZero_of_isLE G (m - 1) m (by lia)).eq_of_src _ _)
    exact isIso_of_mono_of_epi _
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((TStructure.t.truncGELE m m).obj T) m
  exact ⟨e ≪≫ (singleFunctor A m).mapIso ((singleFunctorCompHomologyFunctorIso A m).symm.app Y ≪≫
    H.mapIso e.symm ≪≫ (asIso (H.map ((TStructure.t.truncGEπ m).app T'))).symm ≪≫
      @asIso _ _ _ _ _ i₁)⟩

variable {D : Type u} [Ring D] [HasDerivedCategory.{u} (ModuleCat.{u} D)]

/-- Every class in the homology of a complex of modules comes from a shift of the free module of
rank one. -/
theorem exists_free_map_eq (Z : DerivedCategory (ModuleCat.{u} D)) (m : ℤ)
    (x : (homologyFunctor (ModuleCat.{u} D) m).obj Z) :
    ∃ (g : ((singleFunctor (ModuleCat.{u} D) 0).obj (ModuleCat.of D D))⟦-m⟧ ⟶ Z) (y : _),
      ((homologyFunctor (ModuleCat.{u} D) m).map g).hom y = x := by
  let L := (singleFunctor (ModuleCat.{u} D) 0).obj (ModuleCat.of D D)
  let H := homologyFunctor (ModuleCat.{u} D) 0
  let s : shiftFunctor _ m ⋙ H ≅ homologyFunctor (ModuleCat.{u} D) m :=
    H.shiftIso m 0 m (add_zero _)
  obtain ⟨g, hg, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of D D) (Y := Z⟦m⟧)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton D _ ((s.inv.app Z).hom x)))
  obtain ⟨g', hg'⟩ := (shiftFunctor _ m).map_surjective ((shiftNegShift L m).hom ≫ g)
  let v := (singleHomologyIso (ModuleCat.of D D)).inv ≫ H.map (shiftNegShift L m).inv
  have hv : (v ≫ s.hom.app _) ≫ (homologyFunctor _ m).map g' =
      ModuleCat.ofHom (LinearMap.toSpanSingleton D _ ((s.inv.app Z).hom x)) ≫ s.hom.app Z := by
    have h₀ : v ≫ H.map (g'⟦m⟧' ) = (singleHomologyIso _).inv ≫ H.map g := by
      rw [hg', Category.assoc, ← H.map_comp, Iso.inv_hom_id_assoc]
    rw [← hg, ← h₀, Category.assoc, Category.assoc, ← s.hom.naturality]
    rfl
  refine ⟨g', (v ≫ s.hom.app _).hom (1 : D),
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hv) (1 : D)).trans ?_⟩
  refine (congrArg (s.hom.app Z).hom (one_smul D ((s.inv.app Z).hom x))).trans ?_
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (s.inv_hom_id_app Z)) x

variable {E : Type u} [Ring E] [HasDerivedCategory.{u} (ModuleCat.{u} E)]
  (F : DerivedCategory (ModuleCat.{u} D) ⥤ DerivedCategory (ModuleCat.{u} E)) [F.CommShift ℤ]
  [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]

/-- An exact functor that preserves coproducts is bounded above if its value at the free module
of rank one is. -/
theorem isLE_obj_of_isLE {N : ℤ}
    (hN : (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D D))).IsLE N)
    {X : DerivedCategory (ModuleCat.{u} D)} {n : ℤ} (hX : X.IsLE n) : (F.obj X).IsLE (n + N) := by
  let L := (singleFunctor (ModuleCat.{u} D) 0).obj (ModuleCat.of D D)
  let U := forget₂ (ModuleCat.{u} D) AddCommGrpCat.{u}
  let H (m : {m : ℤ // m ≤ n}) := homologyFunctor (ModuleCat.{u} D) m.1 ⋙ U
  have h₁ (m) : (H m).IsHomological :=
    ⟨fun T hT => ((homologyFunctor (ModuleCat.{u} D) m.1).map_distinguished_exact T hT).map U⟩
  have h₂ (m) : (H m).Additive := inferInstanceAs (homologyFunctor _ m.1 ⋙ U).Additive
  have h₃ (m) : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (H m) :=
    inferInstanceAs (PreservesColimitsOfShape _ (homologyFunctor _ m.1 ⋙ U))
  let P : ObjectProperty (DerivedCategory (ModuleCat.{u} D)) := fun X =>
    X.IsLE n ∧ (F.obj X).IsLE (n + N)
  have h₄ : P.IsClosedUnderIsomorphisms := ⟨fun e h =>
    ⟨(have := h.1; TStructure.t.isLE_of_iso e n),
      (have := h.2; TStructure.t.isLE_of_iso (F.mapIso e) _)⟩⟩
  have h₅ : P.IsTriangulatedClosed₂ := .mk' fun T hT h h' =>
    ⟨TStructure.t.isLE₂ T hT n h.1 h'.1,
      TStructure.t.isLE₂ _ (F.map_distinguished T hT) _ h.2 h'.2⟩
  have hP {J : Type u} (Y : J → DerivedCategory (ModuleCat.{u} D)) (hY : ∀ j, P (Y j)) : P (∐ Y) :=
    ⟨isLE_coproduct _ _ fun j => (hY j).1,
      have := isLE_coproduct _ _ fun j => (hY j).2
      TStructure.t.isLE_of_iso (PreservesCoproduct.iso F Y).symm _⟩
  have h₆ : P.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) := ⟨fun X ⟨p⟩ =>
    P.prop_of_iso (HasColimit.isoOfNatIso Discrete.natIsoFunctor.symm ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso p.isColimit)
      (hP (fun j => p.diag.obj ⟨j⟩) fun j => p.prop_diag_obj ⟨j⟩)⟩
  have hPs (X : DerivedCategory (ModuleCat.{u} D)) {p q : ℤ} (h : X.IsLE p) (h' : (F.obj X).IsLE q)
      (m : ℤ) (hp : p - m ≤ n) (hq : q - m ≤ n + N) : P (X⟦m⟧) := by
    have := TStructure.t.isLE_shift X p m (p - m)
    have : ((F.obj X)⟦m⟧).IsLE (q - m) := TStructure.t.isLE_shift (F.obj X) q m (q - m)
    have : (F.obj (X⟦m⟧)).IsLE (q - m) :=
      TStructure.t.isLE_of_iso (X := (F.obj X)⟦m⟧) ((F.commShiftIso m).app X).symm (q - m)
    exact ⟨TStructure.t.isLE_of_le _ (p - m) n hp, TStructure.t.isLE_of_le _ (q - m) _ hq⟩
  obtain ⟨A, Z, a, b, c, hT, hA, hZ⟩ := exists_triangle_of_covers H (P := P)
    (fun X hX => hPs X hX.1 hX.2 1 (by lia) (by lia)) (fun Z => by
    let Y (p : Σ m : {m : ℤ // m ≤ n}, L⟦-m.1⟧ ⟶ Z) := L⟦-p.1.1⟧
    refine ⟨∐ Y, Sigma.desc fun p => p.2, hP Y fun p => hPs L (p := 0) inferInstance hN _
      (by have := p.1.2; lia) (by have := p.1.2; lia), fun m x => ?_⟩
    obtain ⟨g, y, rfl⟩ := exists_free_map_eq Z m.1 x
    refine ⟨(H m).map (Sigma.ι Y ⟨m, g⟩) y, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Sigma.ι_desc]
    rfl) X
  have : (A⟦(1 : ℤ)⟧).IsLE n := (hPs A hA.1 hA.2 1 (by lia) (by lia)).1
  have hZn : Z.IsLE n := TStructure.t.isLE₂ _ (rot_of_distTriang _ hT) n hX this
  have hZ₀ : IsZero Z := isZero_of_homology fun m => by
    by_cases hm : m ≤ n
    · have := AddCommGrpCat.subsingleton_of_isZero (hZ ⟨m, hm⟩)
      exact ModuleCat.isZero_iff_subsingleton.2 this
    · exact isZero_of_isLE _ n m (by lia)
  have : IsIso a := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ₀
  exact (P.prop_of_iso (asIso a) hA).2

/-- **Killed homology**: an exact functor that preserves coproducts and is bounded above
on modules kills a complex if it kills its cohomology. -/
theorem isZero_obj_of_homology {N : ℤ}
    (hN : ∀ (P : ModuleCat.{u} D) (n : ℤ), N < n →
      IsZero ((homologyFunctor _ n).obj (F.obj ((singleFunctor _ 0).obj P))))
    {T : DerivedCategory (ModuleCat.{u} D)}
    (h : ∀ n : ℤ, IsZero (F.obj ((singleFunctor _ 0).obj ((homologyFunctor _ n).obj T)))) :
    IsZero (F.obj T) := by
  let t : TStructure (DerivedCategory (ModuleCat.{u} D)) := TStructure.t
  have ht : (t.ge 0).IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ)) := ⟨fun X ⟨p⟩ =>
    (t.ge 0).prop_of_iso (HasColimit.isoOfNatIso Discrete.natIsoFunctor.symm ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso p.isColimit)
      (isGE_coproduct (fun j => p.diag.obj ⟨j⟩) 0 fun j => ⟨p.prop_diag_obj ⟨j⟩⟩).ge⟩
  have hs (m : ℤ) : IsZero (F.obj ((t.truncGELE m m).obj T)) := by
    obtain ⟨e⟩ := nonempty_truncGELE_iso T m
    let Y := (homologyFunctor _ m).obj T
    have h₁ : IsZero ((F.obj ((singleFunctor _ m).obj Y))⟦m⟧) :=
      (h m).of_iso ((F.commShiftIso m).symm.app _ ≪≫
        F.mapIso (((singleFunctors (ModuleCat.{u} D)).shiftIso m 0 m (add_zero m)).app Y))
    exact ((shiftFunctor _ (-m)).map_isZero h₁).of_iso
      (F.mapIso e ≪≫ (shiftShiftNeg (F.obj ((singleFunctor _ m).obj Y)) m).symm)
  have hg (n : ℤ) : IsZero (F.obj ((t.truncGE n).obj T)) := isZero_of_homology fun i => by
    let U := forget₂ (ModuleCat.{u} E) AddCommGrpCat.{u}
    let H := F ⋙ homologyFunctor (ModuleCat.{u} E) i ⋙ U
    have : H.IsHomological := ⟨fun S hS =>
      ((homologyFunctor _ i).map_distinguished_exact _ (F.map_distinguished S hS)).map U⟩
    have := isZero_map_truncGE.{u} t (fun X hX => isZero_of_forall_isGE X fun n => ⟨hX n⟩) H
      (M := T) (n := n) fun m _ => (homologyFunctor _ i ⋙ U).map_isZero (hs m)
    exact ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.subsingleton_of_isZero this)
  refine isZero_of_homology fun i => ?_
  have hT := F.map_distinguished _ (t.triangleLTGE_distinguished (i - N) T)
  have : IsIso (F.map ((t.truncLTι (i - N)).app T)) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hg _)
  have h₀ : (F.obj ((singleFunctor _ 0).obj (ModuleCat.of D D))).IsLE N :=
    (isLE_iff _ _).2 fun i hi => hN _ i hi
  have h₁ := isLE_obj_of_isLE F h₀ (t.isLE_truncLT_obj T (i - N) (i - N - 1))
  exact (isZero_of_isLE _ (i - N - 1 + N) i (by lia)).of_iso
    ((homologyFunctor _ i).mapIso (asIso (F.map ((t.truncLTι (i - N)).app T))).symm)

end DerivedCategory

end
