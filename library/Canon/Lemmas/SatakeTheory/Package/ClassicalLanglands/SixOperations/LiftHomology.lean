import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamStalk
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorPairFunctor

/-!
# The cohomology of a lifted local functor

Let `Θ` be a local functor of modules over sheaves of rings on a space and `L` its lift to modules
with a second action. If `J` is a K-injective resolution of a module `M` with two actions, then
`Hᵈ(L J)` is, for the first action, the value at `M` of the derived functor `RᵈΘ`, and its second
action is the one which `RᵈΘ` gives by functoriality, as soon as that functor is local too.

## Main results

* `CategoryTheory.ShortComplex.mapHomologyIso_comp`
* `CochainComplex.nonempty_homotopy_of_precomp`
* `ClassicalLanglands.IsTensorPair.exists_isHom_iso_homology`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace SatakePackage.CategoryTheory.ShortComplex

open _root_.CategoryTheory.ShortComplex

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [HasZeroMorphisms C]
  [HasZeroMorphisms D] [HasZeroMorphisms E] (S : ShortComplex C) [S.HasHomology]
  (F : C ⥤ D) (G : D ⥤ E) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesLeftHomologyOf S] [G.PreservesLeftHomologyOf (S.map F)]
  [(F ⋙ G).PreservesLeftHomologyOf S] [(S.map F).HasHomology] [((S.map F).map G).HasHomology]
  [(S.map (F ⋙ G)).HasHomology]

/-- The comparison of homology with a composite functor is the composite of the comparisons. -/
theorem mapHomologyIso_comp :
    (S.mapHomologyIso (F ⋙ G)).hom =
      ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom := by
  rw [(S.homologyData.left.map F).mapHomologyIso_eq G]
  have e := congrArg (((S.homologyData.left.map F).map G).homologyIso.hom ≫ ·)
    (((G.map_comp (S.homologyData.left.map F).homologyIso.inv
      (S.homologyData.left.map F).homologyIso.hom).symm.trans
        (congrArg G.map (Iso.inv_hom_id _))).trans (G.map_id _))
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans e).trans (Category.comp_id _)).symm
  change (S.homologyData.left.map (F ⋙ G)).homologyIso.hom = _
  let a := S.homologyData.left.map (F ⋙ G)
  let b : (S.map (F ⋙ G)).LeftHomologyData := (S.homologyData.left.map F).map G
  change a.homologyIso.hom = b.homologyIso.hom
  refine (cancel_epi (S.map (F ⋙ G)).homologyπ).1 ?_
  refine a.homologyπ_comp_homologyIso_hom.trans (Eq.trans ?_ b.homologyπ_comp_homologyIso_hom.symm)
  refine congrArg (· ≫ b.π) ((cancel_mono b.i).1 ?_)
  exact a.cyclesIso_hom_comp_i.trans b.cyclesIso_hom_comp_i.symm

/-- The image of a map in homology is the map in homology of the image. -/
theorem map_homologyMap {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {S₁ S₂ : ShortComplex A} (g : S₁ ⟶ S₂) (T : A ⥤ B) [T.PreservesZeroMorphisms]
    [T.PreservesLeftHomologyOf S₁] [T.PreservesLeftHomologyOf S₂] :
    T.map (homologyMap g) = (S₁.mapHomologyIso T).inv ≫
      homologyMap (T.mapShortComplex.map g) ≫ (S₂.mapHomologyIso T).hom :=
  (Iso.inv_hom_id_assoc _ _).symm.trans
    (congrArg ((S₁.mapHomologyIso T).inv ≫ ·) (mapHomologyIso_hom_naturality g T).symm)

end SatakePackage.CategoryTheory.ShortComplex

namespace SatakePackage

/-- A composite of functors which preserve homology preserves homology. -/
theorem CategoryTheory.Functor.preservesHomology_comp {A B C : Type*} [Category* A] [Category* B]
    [Category* C] [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C] (F : A ⥤ B)
    [F.PreservesZeroMorphisms] [F.PreservesHomology] (T : B ⥤ C) [T.PreservesZeroMorphisms]
    [T.PreservesHomology] : (F ⋙ T).PreservesHomology where
  preservesKernels _ _ f :=
    have := Functor.PreservesHomology.preservesKernel F f
    have := Functor.PreservesHomology.preservesKernel T (F.map f)
    have : PreservesLimit (parallelPair f 0 ⋙ F) T :=
      preservesLimit_of_iso_diagram (K₁ := parallelPair (F.map f) 0) T
        (parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp))
    comp_preservesLimit F T
  preservesCokernels _ _ f :=
    have := Functor.PreservesHomology.preservesCokernel F f
    have := Functor.PreservesHomology.preservesCokernel T (F.map f)
    have : PreservesColimit (parallelPair f 0 ⋙ F) T :=
      preservesColimit_of_iso_diagram (K₁ := parallelPair (F.map f) 0) T
        (parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp))
    comp_preservesColimit F T

end SatakePackage

namespace SatakePackage.CochainComplex

open SatakePackage

variable {C : Type*} [Category* C] [Abelian C] {K L J : CochainComplex C ℤ}

/-- Maps into a K-injective complex which agree up to homotopy after a quasi-isomorphism are
homotopic. -/
theorem nonempty_homotopy_of_precomp [J.IsKInjective] (f : K ⟶ L) [QuasiIso f] {a b : L ⟶ J}
    (e : Homotopy (f ≫ a) (f ≫ b)) : Nonempty (Homotopy a b) := by
  let _ := HasDerivedCategory.standard C
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  have h₁ := (DerivedCategory.Q_map_eq_zero_iff_of_isKInjective (f ≫ a - f ≫ b)).2 (by
    rw [Functor.map_sub, HomotopyCategory.eq_of_homotopy _ _ e, sub_self])
  have h₂ : DerivedCategory.Q.map (a - b) = 0 := by
    rw [← cancel_epi (DerivedCategory.Q.map f), comp_zero, ← Functor.map_comp, Preadditive.comp_sub]
    exact h₁
  rw [← sub_eq_zero, ← Functor.map_sub]
  exact (DerivedCategory.Q_map_eq_zero_iff_of_isKInjective _).1 h₂

/-- Maps into a K-injective complex extend along a quasi-isomorphism up to homotopy. -/
theorem exists_homotopy_comp_eq [J.IsKInjective] (f : K ⟶ L) [QuasiIso f] (g : K ⟶ J) :
    ∃ h : L ⟶ J, Nonempty (Homotopy (f ≫ h) g) := by
  let _ := HasDerivedCategory.standard C
  obtain ⟨h, hh⟩ := DerivedCategory.Q_map_surjective_of_isKInjective L J
    (inv (DerivedCategory.Q.map f) ≫ DerivedCategory.Q.map g)
  refine ⟨h, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  rw [← sub_eq_zero, ← Functor.map_sub]
  refine (DerivedCategory.Q_map_eq_zero_iff_of_isKInjective _).1 ?_
  rw [Functor.map_sub, Functor.map_comp]
  simp [show DerivedCategory.Q.map h = _ from hh]

/-- Maps into `J` extend along quasi-isomorphisms, and they do so uniquely up to homotopy. -/
structure ExtendsMaps {C : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]
    (J : CochainComplex C ℤ) : Prop where
  exists_homotopy {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] (g : K ⟶ J) :
    ∃ h : L ⟶ J, Nonempty (Homotopy (f ≫ h) g)
  nonempty_homotopy {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] {a b : L ⟶ J}
    (e : Homotopy (f ≫ a) (f ≫ b)) : Nonempty (Homotopy a b)

/-- Maps into a K-injective complex extend. -/
theorem extendsMaps (J : CochainComplex C ℤ) [J.IsKInjective] : ExtendsMaps J :=
  ⟨fun f _ g => exists_homotopy_comp_eq f g, fun f _ _ _ e => nonempty_homotopy_of_precomp f e⟩

/-- An additive functor takes a quasi-isomorphism of complexes into which maps extend to an
isomorphism in homology. -/
theorem ExtendsMaps.isIso_homologyMap_map {C D : Type*} [Category* C] [Preadditive C]
    [CategoryWithHomology C] [Category* D] [Preadditive D] [CategoryWithHomology D]
    {K L : CochainComplex C ℤ}
    (hK : ExtendsMaps K) (hL : ExtendsMaps L) (F : C ⥤ D) [F.Additive]
    (c : K ⟶ L) [QuasiIso c] (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map c) i) := by
  obtain ⟨c', ⟨e₁⟩⟩ := hK.exists_homotopy c (𝟙 K)
  obtain ⟨e₂⟩ := hL.nonempty_homotopy c (a := c' ≫ c) (b := 𝟙 L)
    (((Homotopy.ofEq (Category.assoc c c' c).symm).trans ((e₁.compRight c).trans
      (Homotopy.ofEq (Category.id_comp c)))).trans (Homotopy.ofEq (Category.comp_id c).symm))
  refine ⟨HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map c') i, ?_, ?_⟩
  · rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
      (F.mapHomotopy e₁).homologyMap_eq i, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
      (F.mapHomotopy e₂).homologyMap_eq i, CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id]

/-- An additive functor takes a quasi-isomorphism of K-injective complexes to an isomorphism in
homology. -/
theorem isIso_homologyMap_map {D : Type*} [Category* D] [Abelian D] [K.IsKInjective]
    [L.IsKInjective] (F : C ⥤ D) [F.Additive] (c : K ⟶ L) [QuasiIso c] (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map c) i) :=
  (extendsMaps K).isIso_homologyMap_map (extendsMaps L) F c i

end SatakePackage.CochainComplex

namespace SatakePackage.HomologicalComplex

open _root_.HomologicalComplex

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [HasZeroMorphisms A]
  [HasZeroMorphisms B] [HasZeroMorphisms C] [CategoryWithHomology A] [CategoryWithHomology B]
  (F : A ⥤ B) [F.PreservesZeroMorphisms] [F.PreservesHomology] (T : B ⥤ C)
  [T.PreservesZeroMorphisms] [T.PreservesHomology]
  {ι : Type*} {c : ComplexShape ι} (i : ι)

/-- The image of a map in homology is the map in homology of the image. -/
private theorem map_homologyMap_eq {S S' : ShortComplex B} (g : S ⟶ S') :
    T.map (ShortComplex.homologyMap g) = (S.mapHomologyIso T).inv ≫
      ShortComplex.homologyMap (T.mapShortComplex.map g) ≫ (S'.mapHomologyIso T).hom :=
  (Iso.inv_hom_id_assoc _ _).symm.trans (congrArg ((S.mapHomologyIso T).inv ≫ ·)
    (ShortComplex.mapHomologyIso_hom_naturality g T).symm)

/-- An exact functor takes the map in homology to an isomorphism if it does so on the terms. -/
private theorem isIso_map_homologyMap {K K' : HomologicalComplex B c} (g : K ⟶ K')
    (h : ∀ n, IsIso (T.map (g.f n))) : IsIso (T.map (homologyMap g i)) := by
  let g' := (shortComplexFunctor _ _ i).map g
  have : IsIso (T.mapShortComplex.map g').τ₁ := h _
  have : IsIso (T.mapShortComplex.map g').τ₂ := h _
  have : IsIso (T.mapShortComplex.map g').τ₃ := h _
  have : IsIso (T.mapShortComplex.map g') := ShortComplex.isIso_of_isIso _
  have : IsIso (ShortComplex.homologyMap (T.mapShortComplex.map g')) := inferInstance
  refine (congrArg IsIso (map_homologyMap_eq T g')).mpr ?_
  exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' this (Iso.isIso_hom _))

/-- A natural endomorphism that agrees with a map on the terms agrees with it in homology. -/
private theorem app_homology_comp [(F ⋙ T).PreservesHomology] (σ : F ⋙ T ⟶ F ⋙ T)
    (K : HomologicalComplex A c) {K' : HomologicalComplex B c}
    (m : (F.mapHomologicalComplex c).obj K ⟶ K') (g : K' ⟶ K')
    (h : ∀ n, σ.app (K.X n) ≫ T.map (m.f n) = T.map (m.f n) ≫ T.map (g.f n)) :
    σ.app (K.homology i) ≫ T.map (((K.sc i).mapHomologyIso F).inv ≫ homologyMap m i) =
      T.map (((K.sc i).mapHomologyIso F).inv ≫ homologyMap m i) ≫ T.map (homologyMap g i) := by
  let S := K.sc i
  let S' := K'.sc i
  let m' : S.map F ⟶ S' := (shortComplexFunctor _ _ i).map m
  let g' : S' ⟶ S' := (shortComplexFunctor _ _ i).map g
  have hS : S.mapNatTrans σ ≫ T.mapShortComplex.map m' =
      T.mapShortComplex.map m' ≫ T.mapShortComplex.map g' := by
    ext1 <;> exact h _
  have hcomp : (S.mapHomologyIso (F ⋙ T)).inv =
      T.map (S.mapHomologyIso F).inv ≫ ((S.map F).mapHomologyIso T).inv := by
    refine (cancel_mono (S.mapHomologyIso (F ⋙ T)).hom).1 ((Iso.inv_hom_id _).trans ?_)
    refine Eq.trans ?_ (congrArg ((T.map (S.mapHomologyIso F).inv ≫
      ((S.map F).mapHomologyIso
          T).inv) ≫ ·) (CategoryTheory.ShortComplex.mapHomologyIso_comp S F T).symm)
    exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).trans
      ((T.map_comp _ _).symm.trans ((congrArg T.map (Iso.inv_hom_id _)).trans (T.map_id _)))).symm
  have hσ : σ.app S.homology ≫ (S.mapHomologyIso (F ⋙ T)).inv =
      (S.mapHomologyIso (F ⋙ T)).inv ≫ ShortComplex.homologyMap (S.mapNatTrans σ) :=
    (Iso.comp_inv_eq _).2 ((NatTrans.app_homology σ S).trans (Category.assoc _ _ _).symm)
  have aux : ∀ {A₀ A₁ A₂ A₃ A₄ : C} (r : A₀ ⟶ A₀) (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂)
      (p : A₂ ⟶ A₃) (r' : A₂ ⟶ A₂) (q : A₃ ⟶ A₃) (e : A₃ ≅ A₄),
      r ≫ a ≫ b = (a ≫ b) ≫ r' → r' ≫ p = p ≫ q →
        r ≫ a ≫ b ≫ p ≫ e.hom = (a ≫ b ≫ p ≫ e.hom) ≫ e.inv ≫ q ≫ e.hom :=
    fun r a b p r' q e hr hq => by
      simp only [Category.assoc, Iso.hom_inv_id_assoc] at hr ⊢
      rw [reassoc_of% hr, reassoc_of% hq]
  refine (congrArg (σ.app _ ≫ ·) ((T.map_comp _ _).trans
    (congrArg (_ ≫ ·) (map_homologyMap_eq T m')))).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
      ((T.map_comp _ _).trans (congrArg (_ ≫ ·) (map_homologyMap_eq T m')))
      (map_homologyMap_eq T g')).symm)
  exact aux _ _ _ _ _ _ (S'.mapHomologyIso T)
    ((congrArg (σ.app _ ≫ ·) hcomp.symm).trans (hσ.trans (congrArg (· ≫ _) hcomp)))
    ((ShortComplex.homologyMap_comp _ _).symm.trans ((congrArg (fun φ =>
      ShortComplex.homologyMap φ) hS).trans (ShortComplex.homologyMap_comp
        (T.mapShortComplex.map m') (T.mapShortComplex.map g'))))

end SatakePackage.HomologicalComplex

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

open SheafOfModules

section Resolution

variable {S S' E E' : Type*} [Category* S] [Category* S'] [Category* E] [Category* E']
  [pS : Preadditive S] [pS' : Preadditive S'] [pE : Preadditive E] [pE' : Preadditive E']
  [HasZeroObject S] [HasZeroObject E] [CategoryWithHomology S] [CategoryWithHomology S']
  [CategoryWithHomology E']
  {ρ : E ⥤ S} [ρ.Additive]
  {ρ' : E' ⥤ S'} [ρ'.Additive]
  {L : E ⥤ E'} [L.Additive]
  {Θ : S ⥤ S'} [Θ.Additive]
  {I : S ⥤ CochainComplex S ℤ}

/-- Comparisons with resolutions commute with maps, in the cohomology of an additive functor. -/
private theorem homologyMap_comparison (Θ : S ⥤ S') [Θ.Additive] (d : ℤ)
    (η : HomologicalComplex.single S (ComplexShape.up ℤ) 0 ⟶ I)
    [∀ N, QuasiIso (η.app N)] {N N' : S}
    {K K' : CochainComplex S ℤ} (hK' : CochainComplex.ExtendsMaps K')
    {a : (HomologicalComplex.single S (ComplexShape.up ℤ) 0).obj N ⟶ K}
    {a' : (HomologicalComplex.single S (ComplexShape.up ℤ) 0).obj N' ⟶ K'}
    {c : I.obj N ⟶ K} {c' : I.obj N' ⟶ K'} (hc : Homotopy (η.app N ≫ c) a)
    (hc' : Homotopy (η.app N' ≫ c') a') (g : N ⟶ N') (k : K ⟶ K')
    (h : (HomologicalComplex.single S (ComplexShape.up ℤ) 0).map g ≫ a' =
      a ≫ k) :
    HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map (I.map g)) d ≫
        HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map c') d =
      HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map c) d ≫
        HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map k) d := by
  obtain ⟨e⟩ := hK'.nonempty_homotopy (η.app N) (a := I.map g ≫ c')
    (b := c ≫ k) (((Homotopy.ofEq (show η.app N ≫ I.map g ≫ c' = _ from
      (η.naturality_assoc g c').symm)).trans ((hc'.compLeft ((HomologicalComplex.single
        S (ComplexShape.up ℤ) 0).map g)).trans (Homotopy.ofEq h))).trans
          ((hc.compRight k).symm.trans (Homotopy.ofEq (Category.assoc _ _ _))))
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← Functor.map_comp, ← Functor.map_comp]
  exact (Θ.mapHomotopy e).homologyMap_eq d

/-- **The cohomology of the lift of a resolution**: its identification with the derived functor,
and the maps which detect natural endomorphisms on it. -/
private theorem exists_iso_homology_resolution (ι : L ⋙ ρ' ≅ ρ ⋙ Θ) (hρ' : ρ'.PreservesHomology)
    (K : CochainComplex E ℤ) (d : ℤ)
    (η : HomologicalComplex.single S (ComplexShape.up ℤ) 0 ⟶ I)
    [∀ N, QuasiIso (η.app N)] (hI : ∀ N, CochainComplex.ExtendsMaps (I.obj N)) (M : E)
    (j : (HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj M ⟶ K)
    {i : IsRightCancelAdd ℤ}
    (hj : QuasiIso ((ρ.mapHomologicalComplex (@ComplexShape.up ℤ _ i _)).map j))
    (hK : CochainComplex.ExtendsMaps ((ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :
    ∃ e : ρ'.obj (((L.mapHomologicalComplex _).obj K).homology d) ≅
        (I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d).obj (ρ.obj M),
      ∀ (Ex : S ⥤ S) [Ex.Additive] (u : 𝟭 _ ⟶ Ex)
        (ε : ρ ⋙ Ex ⟶ ρ ⋙ Ex) (_ : CochainComplex.ExtendsMaps
          ((Ex.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))),
        ∃ (Z : S')
          (t : (I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d).obj
            (Ex.obj (ρ.obj M)) ⟶ Z) (g : Z ⟶ Z),
          (I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d).map
              (ε.app M) ≫ t = t ≫ g ∧
            ∀ (T : S' ⥤ AddCommGrpCat.{u}) [T.Additive]
              (_ : T.PreservesHomology),
              ((∀ N, IsIso (T.map (Θ.map (u.app (ρ.obj N))))) → IsIso (T.map
                ((I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d).map
                  (u.app (ρ.obj M)) ≫ t))) ∧
              ∀ σ : ρ' ⋙ T ⟶ ρ' ⋙ T, (∀ N, σ.app (L.obj N) ≫
                  T.map (ι.hom.app N ≫ Θ.map (u.app (ρ.obj N))) =
                    T.map (ι.hom.app N ≫ Θ.map (u.app (ρ.obj N))) ≫ T.map (Θ.map (ε.app N))) →
                σ.app (((L.mapHomologicalComplex _).obj K).homology d) ≫ T.map (e.hom ≫
                  (I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d).map
                    (u.app (ρ.obj M)) ≫ t) =
                T.map (e.hom ≫
                  (I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d).map
                    (u.app (ρ.obj M)) ≫ t) ≫ T.map g := by
  let single := HomologicalComplex.single S (ComplexShape.up ℤ) 0
  let ρK := (ρ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let jρ : single.obj (ρ.obj M) ⟶ ρK :=
    (HomologicalComplex.singleMapHomologicalComplex ρ (ComplexShape.up ℤ) 0).inv.app M ≫
      (ρ.mapHomologicalComplex _).map j
  have : QuasiIso ((ρ.mapHomologicalComplex (ComplexShape.up ℤ)).map j) := hj
  have : QuasiIso jρ := quasiIso_comp _ _
  obtain ⟨c, ⟨hcj⟩⟩ := hK.exists_homotopy (η.app (ρ.obj M)) jρ
  have : QuasiIso (η.app (ρ.obj M) ≫ c) := by
    refine ⟨fun i => ?_⟩
    rw [quasiIsoAt_iff_isIso_homologyMap, hcj.homologyMap_eq i]
    exact (quasiIsoAt_iff_isIso_homologyMap jρ i).1 (QuasiIso.quasiIsoAt (f := jρ) i)
  have : QuasiIso c := quasiIso_of_comp_left (η.app (ρ.obj M)) c
  have hc : IsIso (HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map c) d) :=
    (hI _).isIso_homologyMap_map hK Θ c d
  let γ := asIso (HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map c) d)
  let LK := (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let ιK := ((NatIso.mapHomologicalComplex ι (ComplexShape.up ℤ)).app K)
  refine ⟨((LK.sc d).mapHomologyIso ρ').symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ d).mapIso ιK ≪≫ γ.symm, fun Ex _ u ε hEx => ?_⟩
  let ρKV := (Ex.mapHomologicalComplex (ComplexShape.up ℤ)).obj ρK
  let uK : ρK ⟶ ρKV :=
    { f := fun n => u.app (ρ.obj (K.X n))
      comm' := fun n m _ => (u.naturality (ρ.map (K.d n m))).symm }
  let εK : ρKV ⟶ ρKV :=
    { f := fun n => ε.app (K.X n)
      comm' := fun n m _ => (ε.naturality (K.d n m)).symm }
  let jV : single.obj (Ex.obj (ρ.obj M)) ⟶ ρKV :=
    (HomologicalComplex.singleMapHomologicalComplex Ex (ComplexShape.up ℤ) 0).inv.app (ρ.obj M) ≫
      (Ex.mapHomologicalComplex _).map jρ
  obtain ⟨cV, ⟨hcV⟩⟩ := hEx.exists_homotopy (η.app (Ex.obj (ρ.obj M))) jV
  let j₀ : M ⟶ K.X 0 := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫ j.f 0
  have hjρ : jρ.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ρ.obj M)).hom ≫ ρ.map j₀ := by
    simp [jρ, j₀]
    exact Category.assoc _ _ _
  have hjV : jV.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (Ex.obj (ρ.obj M))).hom ≫ Ex.map (ρ.map j₀) := by
    refine (congrArg (· ≫ Ex.map (jρ.f 0))
      (HomologicalComplex.singleMapHomologicalComplex_inv_app_self (c := ComplexShape.up ℤ) Ex 0
        (ρ.obj M))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (((congrArg (_ ≫ ·) (congrArg Ex.map
      hjρ)).trans (Ex.map_comp _ _).symm).trans (congrArg Ex.map (Iso.inv_hom_id_assoc _ _))))
  have hmap : ∀ {A : S} (g : A ⟶ Ex.obj (ρ.obj M)),
      (single.map g ≫ jV).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ g ≫ Ex.map (ρ.map j₀) :=
    fun g => (congrArg₂ (· ≫ ·) (HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 g)
      hjV).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (Iso.inv_hom_id_assoc _ _)))))
  have hu : single.map (u.app (ρ.obj M)) ≫ jV = jρ ≫ uK := HomologicalComplex.from_single_hom_ext <|
    ((hmap _).trans (congrArg (_ ≫ ·) (u.naturality (ρ.map j₀)).symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ uK.f 0) hjρ.symm))
  have he : single.map (ε.app M) ≫ jV = jV ≫ εK := HomologicalComplex.from_single_hom_ext <|
    ((hmap _).trans (congrArg (_ ≫ ·) (ε.naturality j₀).symm)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ εK.f 0) hjV.symm))
  have sq₁ := homologyMap_comparison Θ d η hEx hcj hcV (u.app (ρ.obj M)) uK hu
  have sq₂ := homologyMap_comparison Θ d η hEx hcV hcV (ε.app M) εK he
  refine ⟨_, HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map cV) d,
    HomologicalComplex.homologyMap ((Θ.mapHomologicalComplex _).map εK) d, sq₂, fun T _ _ =>
      ⟨fun hT => ?_, fun σ hσ => ?_⟩⟩
  · refine (congrArg (fun φ => IsIso (T.map φ)) sq₁).mpr ?_
    exact (congrArg IsIso (T.map_comp _ _)).mpr (IsIso.comp_isIso' (Functor.map_isIso _ _)
      (HomologicalComplex.isIso_map_homologyMap T d ((Θ.mapHomologicalComplex _).map uK)
        fun n => hT _))
  · have aux : ∀ {A₀ A₁ A₂ A₃ A₄ A₅ : S'} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂)
        (c : A₃ ≅ A₂) (f : A₃ ⟶ A₄) (t : A₄ ⟶ A₅) (v : A₂ ⟶ A₅), f ≫ t = c.hom ≫ v →
          (a ≫ b ≫ c.inv) ≫ f ≫ t = a ≫ b ≫ v := fun a b c f t v h => by
      rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    have : (ρ' ⋙ T).PreservesHomology := CategoryTheory.Functor.preservesHomology_comp ρ' T
    have key := HomologicalComplex.app_homology_comp ρ' T d σ LK
      (ιK.hom ≫ (Θ.mapHomologicalComplex _).map uK) ((Θ.mapHomologicalComplex _).map εK)
        fun n => hσ _
    have hm := (aux ((LK.sc d).mapHomologyIso ρ').inv (HomologicalComplex.homologyMap ιK.hom d) γ
      _ _ _ sq₁).trans (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp ιK.hom
          ((Θ.mapHomologicalComplex _).map uK) d).symm)
    exact (congrArg (fun φ => σ.app _ ≫ T.map φ) hm).trans
      (key.trans (congrArg (fun φ => T.map φ ≫ T.map _) hm).symm)

end Resolution

variable {X : TopCat.{u}} {S S' P : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Restriction of scalars is exact. -/
theorem preservesHomology_restrictScalars (ψ : S ⟶ S') :
    (restrictScalars.{u} ψ).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun c hc => by
    have := SheafHomComplex.preservesHomology_toSheaf S
    have := SheafHomComplex.preservesHomology_toSheaf S'
    rw [← ShortComplex.exact_map_iff_of_faithful _ (SheafOfModules.toSheaf.{u} S)]
    exact hc.map (SheafOfModules.toSheaf.{u} S')

/-- The extension from an open keeps K-injective complexes. -/
private theorem isKInjective_extendFromOpen (V : Opens X)
    (K : CochainComplex (SheafOfModules.{u} S) ℤ) [K.IsKInjective] : CochainComplex.IsKInjective
      (((extendFromOpen V S).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  have key : ∀ (G : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S) [G.Additive],
      LanglandsStatement.openDirectImage V = G → CochainComplex.IsKInjective
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := fun G _ e => by
    subst e
    exact (LanglandsStatement.openDirectImageAdj (R := S) V).isKInjective_map K
  exact key _ (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)

/-- The endomorphisms of the extensions commute with the extension of a commuting map. -/
theorem CommutingAction.IsHom.extendEnd_comp {N M : SheafOfModules.{u} S}
    {a : CommutingAction P N} {b : CommutingAction P M} {g : N ⟶ M} (hg : a.IsHom b g)
    {V : Opens X} (p : P.obj.obj (op V)) :
    a.extendEnd p ≫ (extendFromOpen V S).map g = (extendFromOpen V S).map g ≫ b.extendEnd p :=
  extendFromOpen_hom_ext fun W (y : N.val.obj (op (V ⊓ W))) => hg (V ⊓ W) _ y

namespace IsTensorPair

variable {K : Type u} [CommRing K] {cS : ∀ U : Opens X, K →+* S.obj.obj (op U)}
  {cS' : ∀ U : Opens X, K →+* S'.obj.obj (op U)} {cP : ∀ U : Opens X, K →+* P.obj.obj (op U)}
  {Q Q' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {φ₀ : S.obj ⟶ Q} {π₀ : P.obj ⟶ Q}
  {φ₀' : S'.obj ⟶ Q'} {π₀' : P.obj ⟶ Q'}
  {E E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {toE : Q ⟶ E.obj} {toE' : Q' ⟶ E'.obj}
  {φ : S ⟶ E} {π : P ⟶ E} {φ' : S' ⟶ E'} {π' : P ⟶ E'}
  (h : IsTensorPair cS cP φ₀ π₀) (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  (h' : IsTensorPair cS' cP φ₀' π₀') (hφ' : φ'.hom = φ₀' ≫ toE') (hπ' : π'.hom = π₀' ≫ toE')
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE']
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE']
  {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} [Θ.Additive] (hΘ : IsLocalAlong (𝟙 X) Θ)
  (hc : ∀ N : SheafOfModules.{u} E, ((h.moduleAction hφ hπ N).map hΘ).HasConstants cS' cP)
  (J : CochainComplex (SheafOfModules.{u} E) ℤ) (d : ℤ) {V : Opens X} (p : P.obj.obj (op V))

/-- The germ of a section of the second ring, acting on the stalks for the first. -/
def secondSMulStalk {x : X} (hx : x ∈ V) :
    restrictScalars φ' ⋙ stalkAb S' x ⟶ restrictScalars φ' ⋙ stalkAb S' x :=
  SixOperations.SheafRightQuotient.stalkSMulNat E' (fun _ : Fin 1 => π'.hom.app (op V) p) hx 0

theorem secondSMulStalk_germ {x : X} (hx : x ∈ V) (N : SheafOfModules.{u} E') {W : Opens X}
    (hW : W ≤ V) (hxW : x ∈ W) (s : N.val.obj (op W)) :
    (secondSMulStalk (φ' := φ') (π' := π') p hx).app N
        (stalkGerm ((restrictScalars φ').obj N) W x hxW s) =
      stalkGerm N W x hxW (π'.hom.app (op W) (P.obj.map (homOfLE hW).op p) • s) := by
  refine (SixOperations.SheafRightQuotient.stalkSMul_germ E'
    (fun _ : Fin 1 => π'.hom.app (op V) p) hx N 0 hW hxW s).trans ?_
  exact congrArg (fun r : E'.obj.obj (op W) => stalkGerm N W x hxW (r • s))
    (ConcreteCategory.congr_hom (π'.hom.naturality (homOfLE hW).op) p).symm

/-- On the terms of the lift the second action is that by the endomorphisms of the extension. -/
theorem secondSMulStalk_comp_unit {x : X} (hx : x ∈ V) (N : SheafOfModules.{u} E) :
    (secondSMulStalk (φ' := φ') (π' := π') p hx).app
          ((h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc).obj N) ≫
        (stalkAb S' x).map ((h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).hom ≫
          Θ.map ((extendFromOpenUnit V S).app ((restrictScalars φ).obj N))) =
      (stalkAb S' x).map ((h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).hom ≫
          Θ.map ((extendFromOpenUnit V S).app ((restrictScalars φ).obj N))) ≫
        (stalkAb S' x).map (Θ.map ((h.moduleAction hφ hπ N).extendEnd p)) := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun t => ?_)
  obtain ⟨W, hxW, s, rfl⟩ := exists_stalkGerm_eq t
  let W' := W ⊓ V
  have hx' : x ∈ W' := ⟨hxW, hx⟩
  obtain ⟨s', rfl⟩ : ∃ s', s' = s := ⟨s, rfl⟩
  let N' := (restrictScalars φ').obj ((h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc).obj N)
  let s₁ : N'.val.obj (op W') := resHom N' (inf_le_left : W' ≤ W) s'
  have hs : stalkGerm N' W' x hx' s₁ = stalkGerm N' W x hxW s' :=
    TopCat.Presheaf.germ_res_apply N'.val.presheaf (homOfLE inf_le_left) x hx' s'
  refine ((congrArg _ hs.symm).trans ?_).trans (congrArg _ hs)
  refine (congrArg _ (secondSMulStalk_germ (φ' := φ') (π' := π') p hx
    ((h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc).obj N) inf_le_right hx' s₁)).trans ?_
  refine (stalkAb_map_stalkGerm _ W' x hx' _).trans ?_
  refine Eq.trans ?_ (congrArg _ (stalkAb_map_stalkGerm _ W' x hx' s₁)).symm
  refine Eq.trans (congrArg _ ?_) (stalkAb_map_stalkGerm _ W' x hx' _).symm
  refine (congrArg ((Θ.map ((extendFromOpenUnit V S).app ((restrictScalars φ).obj N))).val.app
    (op W')).hom ?_).trans ((h.moduleAction hφ hπ N).unitEquiv_mapEnd hΘ (U := W') (V := V)
      inf_le_right p ((h.liftObjIso hφ hπ h' hφ' hπ' hΘ hc N).hom.val.app (op W') s₁))
  refine (h'.liftModule_smul_right _ (hc N) hπ' W' _ s₁).trans ?_
  exact (h.moduleAction hφ hπ N).mapEnd_map hΘ (U := W') (V := V) inf_le_right inf_le_right
    (le_refl W') p _

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE']
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE'] in
/-- **A map into a value of a local functor commutes with the second action**, if on stalks it does
so up to maps out of the values on extensions from opens. -/
private theorem isHom_map_of_stalks {F : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} [F.Additive]
    (hF : IsLocalAlong (𝟙 X) F) {N : SheafOfModules.{u} E'} {M : SheafOfModules.{u} S}
    (b : CommutingAction P M) (e : (restrictScalars φ').obj N ⟶ F.obj M)
    (key : ∀ (V : Opens X) (p : P.obj.obj (op V)), ∃ (Z : SheafOfModules.{u} S')
      (t : F.obj ((extendFromOpen V S).obj M) ⟶ Z) (g : Z ⟶ Z),
      F.map (b.extendEnd p) ≫ t = t ≫ g ∧ ∀ x (hx : x ∈ V),
        IsIso ((stalkAb S' x).map (F.map ((extendFromOpenUnit V S).app M) ≫ t)) ∧
        (secondSMulStalk (φ' := φ') (π' := π') p hx).app N ≫
            (stalkAb S' x).map (e ≫ F.map ((extendFromOpenUnit V S).app M) ≫ t) =
          (stalkAb S' x).map (e ≫ F.map ((extendFromOpenUnit V S).app M) ≫ t) ≫
            (stalkAb S' x).map g) :
    (h'.moduleAction hφ' hπ' N).IsHom (b.map hF) e := fun V p y => by
  obtain ⟨Z, t, g, hg, hx⟩ := key V p
  let m := F.map ((extendFromOpenUnit V S).app M) ≫ t
  have hm : ∀ a b : (F.obj M).val.obj (op V), m.val.app (op V) a = m.val.app (op V) b → a = b :=
    fun a b hab => TopCat.Presheaf.section_ext ⟨_, SheafOfModules.isSheaf _⟩ V a b fun x hxV =>
      ((ConcreteCategory.isIso_iff_bijective ((stalkAb S' x).map m)).1 (hx x hxV).1).1
        ((stalkAb_map_stalkGerm _ V x hxV a).trans ((congrArg _ hab).trans
          (stalkAb_map_stalkGerm _ V x hxV b).symm))
  have hs : ∀ y : N.val.obj (op V), (e ≫ m).val.app (op V) (π'.hom.app (op V) p • y) =
      g.val.app (op V) ((e ≫ m).val.app (op V) y) := fun y => by
    refine TopCat.Presheaf.section_ext ⟨_, SheafOfModules.isSheaf _⟩ V _ _ fun x hxV => ?_
    refine (stalkAb_map_stalkGerm (e ≫ m) V x hxV _).symm.trans ?_
    refine Eq.trans ?_ (stalkAb_map_stalkGerm g V x hxV _)
    refine Eq.trans ?_ (congrArg _ (stalkAb_map_stalkGerm (e ≫ m) V x hxV y))
    refine Eq.trans (congrArg _ ?_) (ConcreteCategory.congr_hom (hx x hxV).2
      (stalkGerm ((restrictScalars φ').obj N) V x hxV y))
    refine Eq.trans ?_ (secondSMulStalk_germ (φ' := φ') (π' := π') p hxV N le_rfl hxV y).symm
    rw [Subsingleton.elim (homOfLE (le_refl V)) (𝟙 V)]
    simp
    rfl
  refine hm _ _ ((hs y).trans ?_)
  have ht : ∀ z, t.val.app (op V) ((F.map (b.extendEnd p)).val.app (op V) z) =
      g.val.app (op V) (t.val.app (op V) z) := fun z =>
    congrArg (fun φ => φ.val.app (op V) z) hg
  refine ((congrArg (t.val.app (op V))
    (b.unitEquiv_mapEnd hF (U := V) (V := V) (le_refl V) p _)).trans (ht _)).symm

section Derived

variable {I : SheafOfModules.{u} S ⥤ CochainComplex (SheafOfModules.{u} S) ℤ}
  (η : HomologicalComplex.single (SheafOfModules.{u} S) (ComplexShape.up ℤ) 0 ⟶ I)
  [∀ N, QuasiIso (η.app N)] (hI : ∀ N, (I.obj N).IsKInjective)
  [(I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d).Additive]
  (hF : IsLocalAlong (𝟙 X)
    (I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d))
  (M : SheafOfModules.{u} E)
  (j : (HomologicalComplex.single (SheafOfModules.{u} E) (ComplexShape.up ℤ) 0).obj M ⟶ J)
  [QuasiIso j]
  [hJ : CochainComplex.IsKInjective
    (((restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)]

include η hI j hJ in
/-- **The cohomology of the lift of a resolution is the derived functor, with the second action
given by functoriality.** -/
theorem exists_isHom_iso_homology :
    ∃ e : (restrictScalars φ').obj
        ((((h.liftFunctor hφ hπ h' hφ' hπ' hΘ hc).mapHomologicalComplex _).obj J).homology d) ≅
      (I ⋙ Θ.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ d).obj
        ((restrictScalars φ).obj M),
      (h'.moduleAction hφ' hπ' _).IsHom ((h.moduleAction hφ hπ M).map hF) e.hom := by
  obtain ⟨e, he⟩ := exists_iso_homology_resolution (h.liftFunctorIso hφ hπ h' hφ' hπ' hΘ hc)
    (preservesHomology_restrictScalars φ') J d η
    (fun N => have := hI N; CochainComplex.extendsMaps _) M j
    (SheafHomComplex.quasiIso_restrictScalars J j) (CochainComplex.extendsMaps _)
  refine ⟨e, h'.isHom_map_of_stalks hφ' hπ' hF (h.moduleAction hφ hπ M) e.hom fun V p => ?_⟩
  obtain ⟨Z, t, g, hg, hT⟩ := he (extendFromOpen V S) (extendFromOpenUnit V S)
    { app := fun N => (h.moduleAction hφ hπ N).extendEnd p
      naturality := fun A B f => ((h.isHom_restrictScalars_map hφ hπ f).extendEnd_comp p).symm }
    (have := isKInjective_extendFromOpen V
      (((restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
    CochainComplex.extendsMaps _)
  refine ⟨Z, t, g, hg, fun x hx => ⟨(hT (stalkAb S' x) inferInstance).1 fun N => ?_,
    (hT (stalkAb S' x) inferInstance).2 (secondSMulStalk (φ' := φ') (π' := π') p hx) fun N =>
      h.secondSMulStalk_comp_unit hφ hπ h' hφ' hπ' hΘ hc p hx N⟩⟩
  exact (ConcreteCategory.isIso_iff_bijective _).2 (bijective_stalkAb_map_of_app _
    (fun W hW => hΘ ((extendFromOpenUnit V S).app _) V
      (fun W' hW' => bijective_extendFromOpenUnit_app hW') W hW) hx)

end Derived

end IsTensorPair

end SatakePackage.ClassicalLanglands

end
