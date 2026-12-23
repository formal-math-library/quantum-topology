import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.ComponentSections
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassifyingComponent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.Proofs.StackSheaves
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.Proofs.UnitValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.WeightShape

/-!
# The line bundle of the tautological sheaf on `pt/𝔾ₘ`

The classifying stack of `𝔾ₘ` maps to the stack of single modules, as an equivalence on the
component of the trivial torsor, whose image consists of the modules free of rank one.  So a
sheaf trivial on affine prestacks is pulled back from `pt/𝔾ₘ`, and the sheaf on `pt/𝔾ₘ` giving
these pullbacks is a line bundle, with inverse pulled back along a map of `pt/𝔾ₘ` to itself.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.7.

## Main results

* `LanglandsSpectral.LineBundleMaps.exists_componentSheaf`
* `LanglandsSpectral.LineBundleMaps.exists_classifyingSheaf`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat InfinityCat.LeftLocalization DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- An edge out of a point of the component ends in it. -/
theorem mem_componentSet_of_edge {B : SSet.{u}} {X : Over B} [Quasicategory X.left]
    {v x y : X.left _⦋0⦌} (hx : x ∈ componentSet X v) (e : SSet.Edge x y) :
    y ∈ componentSet X v := by
  obtain ⟨a⟩ := hx
  obtain ⟨c, -⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk a.toTruncated ≫
    Truncated.HomotopyCategory.homMk e.toTruncated)
  exact ⟨c⟩

variable {Z : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

/-- **The stack of single modules under `pt/𝔾ₘ`.**  There is a derived stack with a tautological
sheaf and a map from `pt/𝔾ₘ` to it that is an equivalence on the component of the trivial torsor,
a map landing in the image component exactly when it pulls the sheaf back to trivial sheaves on
affine prestacks. -/
theorem exists_componentSheaf (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) :
    ∃ (S : Prestack k) (T : (QCoh S : SSet.{u + 1}) _⦋0⦌) (Ψ : Z ⟶ S),
      IsDerivedStack S.obj ∧
      (∀ {Y : Prestack k} (c : SheafClasses Y),
        ∃ ψ : Y ⟶ S, pullbackClass ψ (sheafClass T) = c) ∧
      (∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S),
        pullbackClass ψ (sheafClass T) = pullbackClass ψ' (sheafClass T) ↔
          AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ')) ∧
      IsEquivalenceOver (componentOver Z.obj (torsorVertex _ η)).hom
        (componentOver S.obj (Ψ.hom.left.app _ (torsorVertex _ η))).hom
        (componentMap Ψ.hom (torsorVertex _ η)).left ∧
      ∀ {Y : Prestack k} (ψ : Y ⟶ S),
        (∀ y, (Hom.points ψ).app _ y ∈
          componentSet S.obj (Ψ.hom.left.app _ (torsorVertex _ η))) ↔
        ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y),
          pullbackClass f (pullbackClass ψ (sheafClass T)) = 1 := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨S₀, ηS, Φ, hS, hΦ, hΦp, hloops, e₀, he₀⟩ := exists_singleModuleStack_loops k
  let S : Prestack k := ⟨S₀, hS.1⟩
  have := hS.1.innerFibration
  have : Quasicategory S₀.left := quasicategory_of_innerFibration S₀.hom
  obtain ⟨T, hT, hTe, τ, hτ, g, e, he⟩ := exists_tautologicalSheaf (S := S) hΦ hΦp
  obtain ⟨z, hz⟩ := (hη.2.2 S₀ hS.1 hS).exists_comp_areNaturallyEquivalentOver hS.1 ηS
  let Ψ : Z ⟶ S := ObjectProperty.homMk z
  let v := torsorVertex (AddMonoidAlgebra k ℤ) η
  let v' : S.points _⦋0⦌ := z.left.app _ v
  have hvZ : IsStronglyInitial (Z.obj.hom.app _ v) := by
    refine (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))
  have hv' : IsStronglyInitial (S₀.hom.app _ v') :=
    (congrArg IsStronglyInitial
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w z) (op ⦋0⦌)) v)).mpr hvZ
  -- the value of the unit map is in the component, and lies over an initial vertex
  obtain ⟨e₁, he₁⟩ := hz.areNaturallyEquivalent.exists_edge
    (trivialTorsor k (AddMonoidAlgebra k ℤ))
  have hτv : ∀ y, (Hom.points τ).app _ y ∈ componentSet S₀ v' := by
    have h₁ : (Hom.points τ).app _ g ∈ componentSet S₀ v' :=
      mem_componentSet_of_edge (mem_componentSet_of_edge ⟨e₁⟩ e₀) e
    obtain ⟨I₁⟩ := (InfinityCat.IsInvertibleEdge.map he₁ S₀.hom).nonempty_invStruct
    obtain ⟨I₀⟩ := (InfinityCat.IsInvertibleEdge.map he₀ S₀.hom).nonempty_invStruct
    obtain ⟨I⟩ := (InfinityCat.IsInvertibleEdge.map he S₀.hom).nonempty_invStruct
    have hg : IsStronglyInitial g := by
      refine (congrArg IsStronglyInitial ?_).mp 
        (((hv'.of_invStruct I₁).of_invStruct I₀).of_invStruct I)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj τ) (op ⦋0⦌)) g
    intro y
    obtain ⟨c⟩ := hg.nonempty_edge y
    exact mem_componentSet_of_edge h₁ (c.map (Hom.points τ))
  refine ⟨S, T, Ψ, hS, hT, hTe,
    isEquivalenceOver_componentMap_of_hasUniversalLoops η hη hS.1 hloops z hz,
    fun {Y} ψ => ⟨fun h A f => ?_, fun h y => ?_⟩⟩
  · rw [pullbackClass_pullbackClass]
    refine (((hTe (f ≫ ψ) (toPoint (Spec A) ≫ τ))).2 ?_).trans ?_
    · exact areNaturallyEquivalentOver_of_mem_componentSet (T := (Spec A).obj) hS.1 hv'
        (HomInitial.isStronglyInitial_identity A) (f ≫ ψ).hom (toPoint (Spec A) ≫ τ).hom
        (h _) (hτv _)
    · rw [← pullbackClass_pullbackClass, hτ, map_one]
  · let A := Y.proj.app _ y
    obtain ⟨f, hf, hfy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
      (Spec A).proj (HomInitial.isStronglyInitial_identity A) y (Spec.proj_identityPoint A).symm
    let φ : Spec A ⟶ Y := ObjectProperty.homMk (Over.homMk f hf)
    have hφ := h A φ
    rw [pullbackClass_pullbackClass] at hφ
    have hu : pullbackClass (toPoint (Spec A) ≫ τ) (sheafClass T) = 1 := by
      rw [← pullbackClass_pullbackClass, hτ, map_one]
    obtain ⟨a, -⟩ := (CatTransfer.areNaturallyEquivalentOver_symm
      (leftFibrations.isCoCartesianFibration hS.1)
      ((hTe _ _).1 (hφ.trans hu.symm))).areNaturallyEquivalent.exists_edge (Spec.identityPoint A)
    exact mem_componentSet_of_edge (hτv _)
      (a.ofEq rfl (congrArg ((Hom.points ψ).app _) hfy))

/-- **A line bundle on `pt/𝔾ₘ` classifying the sheaves trivial on affine prestacks** by maps into
the component of the trivial torsor, and pulling back to every line bundle on `pt/𝔾ₘ`. -/
theorem exists_classifyingSheaf (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) :
    ∃ L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsLineBundle Z L₁ ∧
      (∀ {Y : Prestack k} (c : SheafClasses Y),
        (∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y), pullbackClass f c = 1) →
          ∃ g : Y ⟶ Z, (∀ y, (Hom.points g).app _ y ∈ componentSet Z.obj (torsorVertex _ η)) ∧
            pullbackClass g (sheafClass L₁) = c) ∧
      (∀ {Y : Prestack k} (g g' : Y ⟶ Z),
        (∀ y, (Hom.points g).app _ y ∈ componentSet Z.obj (torsorVertex _ η)) →
        (∀ y, (Hom.points g').app _ y ∈ componentSet Z.obj (torsorVertex _ η)) →
        pullbackClass g (sheafClass L₁) = pullbackClass g' (sheafClass L₁) →
          AreNaturallyEquivalentOver Z.proj (Hom.points g) (Hom.points g')) ∧
      ∀ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsLineBundle Z M →
        ∃ h : Z ⟶ Z, pullbackClass h (sheafClass L₁) = sheafClass M := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨S, T, Ψ, hS, hT, hTe, hΨ, hcomp⟩ := exists_componentSheaf hη
  have : InnerFibration S.proj := S.property.innerFibration
  obtain ⟨L₁, hL₁⟩ := exists_sheafClass_eq (pullbackClass Ψ (sheafClass T))
  let v := torsorVertex (AddMonoidAlgebra k ℤ) η
  let Z₀ : Prestack k := ⟨componentOver Z.obj v, leftFibrations_componentOver _ v Z.property⟩
  let ι : Z₀ ⟶ Z := ObjectProperty.homMk (componentIncl Z.obj v)
  -- lifting
  have hlift : ∀ {Y : Prestack k} (c : SheafClasses Y),
      (∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y), pullbackClass f c = 1) →
        ∃ g : Y ⟶ Z₀, pullbackClass (g ≫ ι) (sheafClass L₁) = c := by
    intro Y c hc
    obtain ⟨ψ, rfl⟩ := hT c
    obtain ⟨g, hg⟩ := exists_componentMap_comp Z.property S.property Ψ.hom hΨ ψ.hom
      ((hcomp ψ).2 hc)
    refine ⟨ObjectProperty.homMk g, ?_⟩
    rw [hL₁, pullbackClass_pullbackClass]
    exact (hTe _ _).2 hg
  refine ⟨L₁, ?_, fun {Y} c hc => ?_, fun {Y} g g' hg hg' he => ?_, fun M hM => ?_⟩
  rotate_left
  · obtain ⟨g, hg⟩ := hlift c hc
    exact ⟨g ≫ ι, fun y => (InfinityCat.vertex_mem_fullSubcomplex_iff _).1
      ((Hom.points g).app _ y).2, hg⟩
  · let l : ∀ a : Y ⟶ Z, (∀ y, (Hom.points a).app _ y ∈ componentSet Z.obj v) →
        (Y.obj ⟶ componentOver Z.obj v) := fun a ha =>
      Over.homMk (Subcomplex.lift (Hom.points a) (InfinityCat.range_le_fullSubcomplex _ ha))
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Z.obj.hom) (Subcomplex.lift_ι _ _)).trans (Over.w a.hom)))
    have hl : ∀ a ha, l a ha ≫ componentIncl Z.obj v = a.hom := fun a ha =>
      Over.OverMorphism.ext (Subcomplex.lift_ι (Hom.points a)
        (InfinityCat.range_le_fullSubcomplex _ ha))
    rw [hL₁, pullbackClass_pullbackClass, pullbackClass_pullbackClass] at he
    have hs : ∀ a ha, (l a ha ≫ componentIncl Z.obj v ≫ Ψ.hom).left = Hom.points (a ≫ Ψ) :=
      fun a ha => congrArg CommaMorphism.left
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ψ.hom) (hl a ha)))
    have h := areNaturallyEquivalentOver_of_componentMap Z.property S.property Ψ.hom hΨ
      (g := l g hg) (g' := l g' hg') (by rw [hs g hg, hs g' hg']; exact (hTe _ _).1 he)
    rw [hl g hg, hl g' hg'] at h
    exact h
  · obtain ⟨ψ, hψ⟩ := hT (sheafClass M)
    obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ)
      (isEquivalence_toAnimated k) η
    have := S.property.innerFibration
    have : Quasicategory S.obj.left := quasicategory_of_innerFibration S.obj.hom
    have := Z.property.innerFibration
    have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
    obtain ⟨i⟩ := nonempty_iso_of_isTrivialTorsorPoint (isEquivalence_toAnimated k) hπ
    obtain ⟨e, -⟩ := TwoCells.exists_homMk_eq (E := Z.points) i.hom
    -- the classifying map carries the trivial torsors into the component
    have hv : ψ.hom.left.app (op ⦋0⦌) v ∈
        componentSet S.obj (Ψ.hom.left.app (op ⦋0⦌) (torsorVertex _ η)) := by
      refine mem_componentSet_of_edge ((hcomp (π ≫ ψ)).2 (fun A f => ?_)
        (((dgPoints (Prestack.point k)).ι ≫ fst _ _).app _ (groundPoint k))) (e.map ψ.hom.left)
      rw [← pullbackClass_pullbackClass π ψ, hψ, RK1.pullbackClass_point_eq_one hM π, map_one]
    obtain ⟨g, hg⟩ := exists_componentMap_comp Z.property S.property Ψ.hom hΨ (η ≫ ψ.hom)
      fun R => by
        obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective R
        obtain ⟨a⟩ := torsor_mem_componentSet η R
        exact mem_componentSet_of_edge hv (a.map ψ.hom.left)
    obtain ⟨h₀, hh⟩ := (hη.2.2 Z.obj Z.property hη.2.1).exists_comp_areNaturallyEquivalentOver
      Z.property (g ≫ componentIncl Z.obj v)
    refine ⟨ObjectProperty.homMk h₀, ?_⟩
    rw [hL₁, pullbackClass_pullbackClass, ← hψ]
    refine (hTe _ _).2 ((hη.2.2 S.obj S.property hS).areNaturallyEquivalentOver S.property ?_)
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) Ψ.hom.left
      (Over.w Ψ.hom) hh
    refine CatTransfer.areNaturallyEquivalentOver_trans
      (leftFibrations.isCoCartesianFibration S.property) ?_ hg
    simp only [Over.comp_left, Category.assoc] at h₁ ⊢
    exact h₁
  -- on the component the bundle is trivial on affines
  let x₀ := (underlyingPullback ι).app (op ⦋0⦌) L₁
  have hx₀ : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Z₀),
      pullbackClass f (sheafClass x₀) = 1 := by
    intro A f
    rw [← pullbackClass_sheafClass, hL₁, pullbackClass_pullbackClass ι]
    refine (hcomp (ι ≫ Ψ)).1 (fun y => ?_) A f
    obtain ⟨a⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2
    exact ⟨a.map Ψ.hom.left⟩
  obtain ⟨x', -, hxx'⟩ := (isLineBundle_iff_sheafClass.1
    (isLineBundle_of_forall_pullbackClass_spec_eq_one hx₀)).2
  have hx' : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Z₀),
      pullbackClass f (sheafClass x') = 1 := fun A f => by
    have h := congrArg (pullbackClass f) hxx'
    rwa [map_mul, hx₀ A f, one_mul, map_one] at h
  obtain ⟨g₀, hg₀⟩ := hlift _ hx'
  have hrange : Subcomplex.range η.left ≤
      InfinityCat.fullSubcomplex Z.obj.left (componentSet Z.obj v) :=
    InfinityCat.range_le_fullSubcomplex _ fun R => by
      obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective R
      exact torsor_mem_componentSet η R
  let η₀ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z₀.obj :=
    Over.homMk (Subcomplex.lift η.left hrange)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Z.obj.hom) (Subcomplex.lift_ι _ hrange)).trans (Over.w η)))
  have hη₀ : η₀ ≫ componentIncl Z.obj v = η := Over.OverMorphism.ext (Subcomplex.lift_ι _ hrange)
  -- extend the inverse along the classifying map
  obtain ⟨j₀, hj⟩ := (hη.2.2 Z.obj Z.property hη.2.1).exists_comp_areNaturallyEquivalentOver
    Z.property (η₀ ≫ (g₀ ≫ ι).hom)
  let j : Z ⟶ Z := ObjectProperty.homMk j₀
  obtain ⟨m, hm⟩ := exists_sheafClass_eq (sheafClass L₁ * pullbackClass j (sheafClass L₁))
  obtain ⟨ψm, hψm⟩ := hT (sheafClass m)
  obtain ⟨ψ₁, hψ₁⟩ := hT (1 : SheafClasses Z)
  -- compare on a fibrant replacement of the classifying prestack
  obtain ⟨P₀, i, p, _, hi, hp, hip⟩ :=
    exists_leftAnodyne_comp_leftFibration (classifyingPoints k (AddMonoidAlgebra k ℤ)).hom
  let P : Prestack k := ⟨Over.mk p, hp⟩
  have := hi Z₀.obj.hom Z₀.property
  have sq : CommSq η₀.left i Z₀.obj.hom p := ⟨by rw [Over.w η₀, hip]⟩
  let θ : P ⟶ Z₀ := ObjectProperty.homMk (Over.homMk sq.lift sq.fac_right)
  let i' : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ P.obj := Over.homMk i hip
  have hiθ : i' ≫ θ.hom = η₀ := Over.OverMorphism.ext sq.fac_left
  have hθ : pullbackClass θ (pullbackClass (ι ≫ j) (sheafClass L₁)) =
      pullbackClass θ (sheafClass x') := by
    rw [← hg₀, hL₁, pullbackClass_pullbackClass (ι ≫ j), pullbackClass_pullbackClass θ,
      pullbackClass_pullbackClass (g₀ ≫ ι), pullbackClass_pullbackClass θ]
    refine (hTe _ _).2 ((isLocalAlong_of_leftAnodyne i' hi S.property
      ).areNaturallyEquivalentOver S.property ?_)
    have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := S.proj) Ψ.hom.left
      (Over.w Ψ.hom) hj
    have e₁ : i' ≫ (θ ≫ (ι ≫ j) ≫ Ψ).hom = (η ≫ j₀) ≫ Ψ.hom := by
      show i' ≫ θ.hom ≫ (componentIncl Z.obj v ≫ j₀) ≫ Ψ.hom = _
      rw [← hη₀, ← hiθ]
      simp only [Category.assoc]
    have e₂ : i' ≫ (θ ≫ (g₀ ≫ ι) ≫ Ψ).hom = (η₀ ≫ (g₀ ≫ ι).hom) ≫ Ψ.hom := by
      show i' ≫ θ.hom ≫ (g₀ ≫ ι).hom ≫ Ψ.hom = _
      rw [← hiθ]
      simp only [Category.assoc]
    rw [e₁, e₂]
    exact h
  have hP : pullbackClass θ (pullbackClass ι (sheafClass m)) = 1 := by
    rw [hm, map_mul, map_mul, pullbackClass_pullbackClass ι j, hθ, pullbackClass_sheafClass ι,
      ← map_mul, hxx', map_one]
  have hm1 : sheafClass m = 1 := by
    rw [← hψm, ← hψ₁]
    refine (hTe _ _).2 ((hη.2.2 S.obj S.property hS).areNaturallyEquivalentOver S.property ?_)
    have h := (hTe (θ ≫ ι ≫ ψm) (θ ≫ ι ≫ ψ₁)).1 (by
      rw [← pullbackClass_pullbackClass θ (ι ≫ ψm), ← pullbackClass_pullbackClass ι ψm, hψm, hP,
        ← pullbackClass_pullbackClass θ (ι ≫ ψ₁), ← pullbackClass_pullbackClass ι ψ₁, hψ₁,
        map_one, map_one])
    have h' : AreNaturallyEquivalentOver S.proj (i' ≫ (θ ≫ ι ≫ ψm).hom).left
        (i' ≫ (θ ≫ ι ≫ ψ₁).hom).left := CatTransfer.areNaturallyEquivalentOver_comp_left i h
    have e₁ : ∀ ψ : Z ⟶ S, i' ≫ (θ ≫ ι ≫ ψ).hom = η ≫ ψ.hom := fun ψ => by
      show i' ≫ θ.hom ≫ componentIncl Z.obj v ≫ ψ.hom = _
      rw [← hη₀, ← hiθ]
      simp only [Category.assoc]
    rw [e₁, e₁] at h'
    exact h'
  rw [hm] at hm1
  -- connectivity at the trivial torsor
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k (AddMonoidAlgebra k ℤ)
    (isEquivalence_toAnimated k) η
  have hπL : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Prestack.point k),
      pullbackClass f (sheafClass ((underlyingPullback π).app (op ⦋0⦌) L₁)) = 1 := by
    intro A f
    rw [← pullbackClass_sheafClass, hL₁, pullbackClass_pullbackClass π Ψ]
    refine (hcomp (π ≫ Ψ)).1 (fun y => ?_) A f
    have := S.property.innerFibration
    have : Quasicategory S.obj.left := quasicategory_of_innerFibration S.obj.hom
    obtain ⟨a⟩ := hπ
    obtain ⟨c⟩ := (InfinityCat.IsEquivalence.isStronglyInitial_app (isEquivalence_toAnimated k)
      (isStronglyInitial_groundSemifree k)).nonempty_edge y
    exact mem_componentSet_of_edge ⟨a.map Ψ.hom.left⟩ ((c.map (Hom.points π)).map Ψ.hom.left)
  have hc : IsConnectiveSheaf Z L₁ := by
    refine (mem_connectiveSheaves_iff_groundPoint (isEquivalence_toAnimated k) hη hπ L₁).2
      fun a n hn => ?_
    have h := isConnectiveSheaf_of_forall_spec hπL (groundPoint k)
    have e : (Prestack.evaluation (Prestack.point k) (groundPoint k) ≫
      (DerivedGeometry.Mod _).ι).app _
          ((underlyingPullback π).app (op ⦋0⦌) L₁).1 =
        (Prestack.evaluation Z ((dgPointsMap π).app _ (groundPoint k)) ≫
          (DerivedGeometry.Mod _).ι).app _
          L₁.1 := by
      have h₀ : ((underlyingPullback π).app (op ⦋0⦌) L₁).1 =
          (Prestack.pullback π).app (op ⦋0⦌) L₁.1 := rfl
      rw [h₀, ← NatTrans.comp_app_apply, pullback_evaluation_ι]
    revert a
    rw [e] at h
    exact fun a => h a n hn
  refine isLineBundle_iff_sheafClass.2
    ⟨hc, (underlyingPullback j).app (op ⦋0⦌) L₁, fun x a i hi => ?_,
      (congrArg (sheafClass L₁ * ·) (pullbackClass_sheafClass j L₁).symm).trans hm1⟩
  have h₀ : ((underlyingPullback j).app (op ⦋0⦌) L₁).1 =
      (Prestack.pullback j).app (op ⦋0⦌) L₁.1 := rfl
  have h : (Prestack.evaluation Z x ≫ (DerivedGeometry.Mod _).ι).app _
        ((underlyingPullback j).app _ L₁).1 =
      (Prestack.evaluation Z ((dgPointsMap j).app _ x) ≫ (DerivedGeometry.Mod _).ι).app _ L₁.1 := by
    rw [h₀, ← NatTrans.comp_app_apply, pullback_evaluation_ι j x]
  revert a
  rw [h]
  exact fun a => hc _ a i hi

end SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

end
