import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CodimensionPairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingClauses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductImageInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.WindowLinkInstance

/-!
# A natural universal pairing gives the members of the convolution

At levels `a ≤ b` with modules of the windows `(a, b)` and `(0, a)` the classes of a module `T`
of level `b` have maps to the convolution, natural in the classes and invertible for universal
ones. So when the product of the Satake category has a natural universal pairing its members are
the convolutions of the members, by natural isomorphisms that belong to the pairing.

## Main definitions

* `LanglandsSatake.IsUniversalFromZero`

## Main results

* `LanglandsSatake.hasClassComparison_convolution`
* `LanglandsSatake.exists_maps_of_isUniversalFromZero`
* `LanglandsSatake.exists_convolutionIsos`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry MonoidalCategory
  DerivedCategory ClassicalLanglands.ProperComparison

open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section General

/-- Two functors followed by a functor of two variables. -/
private def prodUncurry {C' M N W : Type*} [Category C'] [Category M] [Category N] [Category W]
    (G : C' ⥤ M) (G' : C' ⥤ N) (E : M ⥤ N ⥤ W) : C' ⥤ W :=
  Functor.prod' G G' ⋙ Functor.uncurry.obj E

private theorem prodUncurry_eq {C' M N W : Type*} [Category C'] [Category M] [Category N]
    [Category W] (G : C' ⥤ M) (G' : C' ⥤ N) (E : M ⥤ N ⥤ W) :
    Functor.prod' G G' ⋙ Functor.uncurry.obj E = prodUncurry G G' E := by
  rw [prodUncurry]

variable {D A A₁ A₂ B₁ B₂ B E' : Type*} [Category D] [Category A] [Abelian A] [HasExt.{w} A]
  [Category A₁] [Category A₂] [Category B₁] [Category B₂] [Category B] [Category E']
  {P : ObjectProperty A₁} {P' : ObjectProperty A₂} {L₁ : A₁ ⥤ B₁} {L₂ : A₂ ⥤ B₂}
  {X : B₁ ⥤ B₂ ⥤ A} {Q : A₁ ⥤ A₂ ⥤ E'} {G : D ⥤ E'} {L : D ⥤ B} {F' : B ⥤ A} {H : E' ⥤ D}
  {R : P.FullSubcategory × P'.FullSubcategory ⥤ D}

/-- The comparison with a functor of two variables, for any name `N` of the target of the
classes. -/
private theorem hasClassComparison_of_target {N : P.FullSubcategory × P'.FullSubcategory ⥤ A}
    (hN : N = Functor.prod' ((CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι) ⋙
      L₁) ((CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙ L₂) ⋙
        Functor.uncurry.obj X)
    (K : ∀ (Z : D) (E : A), Set (∀ n, Abelian.Ext (F'.obj (L.obj Z)) E n))
    (s : Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
        (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙
      Functor.uncurry.obj Q ≅ R ⋙ G)
    (η : G ⋙ H ≅ 𝟭 D) (S : ObjectProperty D)
    (hS : ∀ x, S
      ((Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
        (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙
      Functor.uncurry.obj Q ⋙ H).obj x))
    (φ : ∀ x n, Abelian.Ext (F'.obj (L.obj
        ((Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
          (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙
        Functor.uncurry.obj Q ⋙ H).obj x))) (N.obj x) n)
    (hφ : ∀ x Z, S Z → Set.BijOn
      (fun f : Z ⟶ _ => gradedPre (F'.map (L.map f)) (φ x)) Set.univ (K Z (N.obj x)))
    (hnat : ∀ {x y} (g : x ⟶ y),
      gradedPre (F'.map (L.map
          ((Functor.prod' (CategoryTheory.Prod.fst P.FullSubcategory P'.FullSubcategory ⋙ P.ι)
            (CategoryTheory.Prod.snd P.FullSubcategory P'.FullSubcategory ⋙ P'.ι) ⋙
          Functor.uncurry.obj Q ⋙ H).map g))) (φ y) = gradedPost (φ x) (N.map g)) :
    HasClassComparison P P' Q G
      (fun M M' Z => K Z ((X.obj (L₁.obj M)).obj (L₂.obj M'))) S := by
  subst hN
  exact hasClassComparison_of_universal _ s η S hS φ hφ hnat

end General

attribute [local instance] smooth_graph_prod_graph smooth_graph_prod_lattice
  MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H X) {a b : ℕ}

variable {ρ P}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The exterior products of the lifts as a functor of two variables after two functors. -/
private theorem liftLiftTimes_eq (ρ : MatrixRealisation k H) {C : Type*} [Category C]
    (FA : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (FB : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))) :
    liftLiftTimes ρ FA FB = Functor.prod' (FA ⋙ graphLift ρ a b) (FB ⋙ graphLift ρ 0 a) ⋙
      Functor.uncurry.obj (LanglandsSatake.externalProduct (graphAmbient ρ a b)
          (graphAmbient ρ 0 a)) := by
  unfold liftLiftTimes
  simp only [prodUncurry_eq]

include hG in
/-- **Classes have maps to the convolution**, natural and invertible for universal classes. -/
theorem hasClassComparison_convolution (hab : a ≤ b) :
    letI := fun n => HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    HasClassComparison (windowModules ρ P a b) (windowModules ρ P 0 a) (convolution ρ a b)
      (singleFunctor _ 0) (L := graphLift ρ 0 b) (F' := modulePullback (graphComp ρ 0 a b))
      (L₁ := graphLift ρ a b) (L₂ := graphLift ρ 0 a)
      (X := LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a))
      (fun M M' T => SetLike.coe (codimensionClasses (graphComp ρ 0 a b)
        (jetsDimension k H (2 * a)) ((graphLift ρ 0 b).obj T) (liftProduct ρ 0 a b M M')))
      (ρ.IsSatakeModule P b) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨R, ⟨s⟩⟩ := exists_convolution_iso_single_windows hG hab
    (CategoryTheory.Prod.fst (windowModules ρ P a b).FullSubcategory
      (windowModules ρ P 0 a).FullSubcategory)
    (CategoryTheory.Prod.snd (windowModules ρ P a b).FullSubcategory
      (windowModules ρ P 0 a).FullSubcategory)
  obtain ⟨φ, hbij, hnat⟩ := exists_natural_universal_windows hG hab
    (CategoryTheory.Prod.fst (windowModules ρ P a b).FullSubcategory
      (windowModules ρ P 0 a).FullSubcategory)
    (CategoryTheory.Prod.snd (windowModules ρ P a b).FullSubcategory
      (windowModules ρ P 0 a).FullSubcategory)
  exact hasClassComparison_of_target (F' := modulePullback (graphComp ρ 0 a b))
    (liftLiftTimes_eq ρ _ _)
    (fun T E => SetLike.coe (codimensionClasses (graphComp ρ 0 a b)
      (jetsDimension k H (2 * a)) ((graphLift ρ 0 b).obj T) E))
    s (singleFunctorCompHomologyFunctorIso _ 0) (ρ.IsSatakeModule P b)
    (isSatakeModule_homology_convolution hG hab _ _) φ hbij hnat

section Members

variable [MonoidalCategory (ρ.SatakeCategory P)]
  (ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n)

/-- At the levels `0 ≤ a ≤ b` the members of `A`, `B` and `A ⊗ B` lie in the windows and the
classes of `A ⊗ B` are universal. -/
structure IsUniversalFromZero (A B : ρ.SatakeCategory P) (a b : ℕ) : Prop where
  le : a ≤ b
  level_left : satakeLevel ρ P A ≤ b - a
  level_right : satakeLevel ρ P B ≤ a - 0
  level_tensor : satakeLevel ρ P (A ⊗ B) ≤ b - 0
  bijOn : ∀ Y, ρ.IsSatakeModule P b Y → Set.BijOn
      (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj b => gradedPre
        ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map f)) (ψ A B 0 a b))
      Set.univ (codimensionClasses (graphComp ρ 0 a b) (jetsDimension k H (2 * a))
        ((graphLift ρ 0 b).obj Y) (liftPair ρ P A B 0 a b) : Set _)

include hG in
/-- **The maps to the convolutions at two levels.** -/
theorem exists_maps_of_isUniversalFromZero (a b : ℕ) :
    letI := fun n => HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    ∃ e : ∀ A B : ρ.SatakeCategory P,
        (singleFunctor _ 0).obj (StableSystem.obj (A ⊗ B).obj b) ⟶
          ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a),
      (∀ A B, IsUniversalFromZero ψ A B a b → IsIso (e A B)) ∧
      ∀ A A' B B', IsUniversalFromZero ψ A B a b → IsUniversalFromZero ψ A' B' a b →
        ∀ (u : StableSystem.obj A.obj b ⟶ StableSystem.obj A'.obj b)
          (v : StableSystem.obj B.obj a ⟶ StableSystem.obj B'.obj a)
          (h : StableSystem.obj (A ⊗ B).obj b ⟶ StableSystem.obj (A' ⊗ B').obj b),
          gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map h))
              (ψ A' B' 0 a b) =
            gradedPost (ψ A B 0 a b)
              (((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).map
                  ((graphLift ρ a b).map u)).app _ ≫
                ((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
                    _).map
                  ((graphLift ρ 0 a).map v)) →
          (singleFunctor _ 0).map h ≫ e A' B' =
            e A B ≫ ((convolution ρ a b).map u).app _ ≫ ((convolution ρ a b).obj _).map v := by
  classical
  let := fun n => HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
  by_cases hab : a ≤ b
  swap
  · exact ⟨fun _ _ => 0, fun _ _ h => absurd h.le hab, fun _ _ _ _ h => absurd h.le hab⟩
  obtain ⟨c, hiso, hc⟩ := hasClassComparison_convolution (ρ := ρ) (P := P) hG hab
  have key : ∀ A B, IsUniversalFromZero ψ A B a b →
      windowModules ρ P a b (StableSystem.obj A.obj b) ∧
        windowModules ρ P 0 a (StableSystem.obj B.obj a) ∧
          ρ.IsSatakeModule P b (StableSystem.obj (A ⊗ B).obj b) ∧
            ψ A B 0 a b ∈ (codimensionClasses (graphComp ρ 0 a b) (jetsDimension k H (2 * a))
              ((graphLift ρ 0 b).obj (StableSystem.obj (A ⊗ B).obj b))
              (liftPair ρ P A B 0 a b) : Set _) := fun A B h =>
    have hT := (windowModules_member (Nat.zero_le b) h.level_tensor).1
    ⟨windowModules_member hab h.level_left, windowModules_member (Nat.zero_le a) h.level_right, hT,
      mem_of_bijOn_gradedPre (h.bijOn _ hT)⟩
  let e : ∀ A B : ρ.SatakeCategory P,
      (singleFunctor _ 0).obj (StableSystem.obj (A ⊗ B).obj b) ⟶
        ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a) :=
    fun A B => if h : IsUniversalFromZero ψ A B a b then
      c _ _ (key A B h).1 (key A B h).2.1 _ (key A B h).2.2.1 _ (key A B h).2.2.2 else 0
  have he : ∀ A B (h : IsUniversalFromZero ψ A B a b),
      e A B = c _ _ (key A B h).1 (key A B h).2.1 _ (key A B h).2.2.1 _ (key A B h).2.2.2 :=
    fun A B h => dif_pos h
  refine ⟨e, fun A B h => ?_, fun A A' B B' h h' u v g hg => ?_⟩
  · rw [he A B h]
    exact hiso _ _ _ _ _ (key A B h).2.2.1 _ _ h.bijOn
  · exact (congrArg (_ ≫ ·) (he A' B' h')).trans
      ((hc (key A B h).1 (key A' B' h').1 (key A B h).2.1 (key A' B' h').2.1 u v
        (key A B h).2.2.1 (key A' B' h').2.2.1 g _ (key A B h).2.2.2 _ (key A' B' h').2.2.2
          hg).trans
        (congrArg (· ≫ _) (he A B h).symm))

omit [ConnectedSpace (PrimeSpectrum H)] in
variable {ψ} in
/-- The maps to the convolution at two levels reflect the classes of the product of two maps. -/
private theorem eq_of_map_comp_eq
    [∀ n, HasDerivedCategory
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))]
    {A A' B B' : ρ.SatakeCategory P} (h : IsUniversalFromZero ψ A B a b)
    (h' : IsUniversalFromZero ψ A' B' a b)
    {u : StableSystem.obj A.obj b ⟶ StableSystem.obj A'.obj b}
    {v : StableSystem.obj B.obj a ⟶ StableSystem.obj B'.obj a}
    {w : StableSystem.obj (A ⊗ B).obj b ⟶ StableSystem.obj (A' ⊗ B').obj b}
    {Z : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))}
    {e : (singleFunctor _ 0).obj (StableSystem.obj (A' ⊗ B').obj b) ⟶ Z} [IsIso e]
    {z : (singleFunctor _ 0).obj (StableSystem.obj (A ⊗ B).obj b) ⟶ Z}
    (he : ∀ w, gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map w))
        (ψ A' B' 0 a b) = gradedPost (ψ A B 0 a b)
          (((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).map
              ((graphLift ρ a b).map u)).app _ ≫
            ((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj _).map
              ((graphLift ρ 0 a).map v)) → (singleFunctor _ 0).map w ≫ e = z)
    (hw : (singleFunctor _ 0).map w ≫ e = z) :
    gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map w))
        (ψ A' B' 0 a b) =
      gradedPost (ψ A B 0 a b)
        (((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).map
            ((graphLift ρ a b).map u)).app _ ≫
          ((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj _).map
            ((graphLift ρ 0 a).map v)) := by
  have hT := (windowModules_member (Nat.zero_le b) h.level_tensor).1
  obtain ⟨w', -, hw'⟩ := (h'.bijOn _ hT).surjOn
    (gradedPost_mem_codimensionClasses
      (((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).map
          ((graphLift ρ a b).map u)).app _ ≫
        ((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj _).map
          ((graphLift ρ 0 a).map v)) (mem_of_bijOn_gradedPre (h.bijOn _ hT)))
  obtain rfl := (singleFunctor _ 0).map_injective ((cancel_mono e).1 ((he w' hw').trans hw.symm))
  exact hw'

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- At levels far apart a universal pairing is universal from zero. -/
private theorem exists_isUniversalFromZero (huniv : IsUniversalPairing ρ P ψ)
    (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b → IsUniversalFromZero ψ A B a b :=
  (huniv.exists_bijOn A B).elim fun n₁ h₁ =>
    ⟨n₁ + satakeLevel ρ P A + satakeLevel ρ P B + satakeLevel ρ P (A ⊗ B), fun a b ha hb =>
      ⟨by omega, by omega, by omega, by omega, fun Y hY =>
        h₁ 0 a b (by omega) (by omega) Y hY (vanishesOffLevel_self ρ P hY)⟩⟩

include hG in
/-- **The classes of a natural universal pairing are those of natural isomorphisms with the
convolutions.** -/
theorem exists_convolutionIsos (hnat : IsNaturalPairing ρ P ψ) (huniv : IsUniversalPairing ρ P ψ) :
    letI := fun n => HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    ∃ e : ∀ (A B : ρ.SatakeCategory P) (a b : ℕ),
        (singleFunctor _ 0).obj (StableSystem.obj (A ⊗ B).obj b) ⟶
          ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a),
      (∀ A B, ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ → IsIso (e A B a b)) ∧
      (∀ (A A' B B' : ρ.SatakeCategory P) (f : A ⟶ A') (g : B ⟶ B')
        (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
        (gs : StableSystem.compatibleFamilies k B.obj B'.obj)
        (hs : StableSystem.compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj),
        StableSystem.Hom.mk fs = f.hom → StableSystem.Hom.mk gs = g.hom →
        StableSystem.Hom.mk hs = (f ⊗ₘ g).hom → ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ →
          (singleFunctor _ 0).map (hs.1 b) ≫ e A' B' a b =
            e A B a b ≫ ((convolution ρ a b).map (fs.1 b)).app _ ≫
              ((convolution ρ a b).obj _).map (gs.1 a)) ∧
      ∀ A A' B B' : ρ.SatakeCategory P, ∃ n₀, ∀ a b, a ≥ n₀ → b ≥ a + n₀ → ∀ u v h,
        (singleFunctor _ 0).map h ≫ e A' B' a b =
            e A B a b ≫ ((convolution ρ a b).map u).app _ ≫ ((convolution ρ a b).obj _).map v →
          gradedPre ((modulePullback (graphComp ρ 0 a b)).map ((graphLift ρ 0 b).map h))
              (ψ A' B' 0 a b) =
            gradedPost (ψ A B 0 a b)
              (((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).map
                  ((graphLift ρ a b).map u)).app _ ≫
                ((LanglandsSatake.externalProduct (graphAmbient ρ a b) (graphAmbient ρ 0 a)).obj
                    _).map
                  ((graphLift ρ 0 a).map v)) := by
  let := fun n => HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
  choose N hN using exists_isUniversalFromZero ψ huniv
  choose e hiso he using exists_maps_of_isUniversalFromZero hG ψ
  refine ⟨fun A B a b => e a b A B,
    fun A B => ⟨N A B, fun a b ha hb => hiso a b A B (hN A B a b ha hb)⟩,
    fun A A' B B' f g fs gs hs hf hg hh => (hnat.exists_eq hf hg hh).elim fun n hn =>
      ⟨N A B + N A' B' + n, fun a b ha hb => he a b A A' B B' (hN A B a b (by omega) (by omega))
        (hN A' B' a b (by omega) (by omega)) (fs.1 b) (gs.1 a) (hs.1 b)
          (hn 0 a b (by omega) (by omega))⟩,
    fun A A' B B' => ⟨N A B + N A' B', fun a b ha hb u v w hw => ?_⟩⟩
  have h := hN A B a b (by omega) (by omega)
  have h' := hN A' B' a b (by omega) (by omega)
  have := hiso a b A' B' h'
  exact eq_of_map_comp_eq h h' (fun w' => he a b A A' B B' h h' u v w') hw

end Members

end SatakePackage.LanglandsSatake

end
