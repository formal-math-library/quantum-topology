import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.AlgClosedSections
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralOrbit
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineCounits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Local systems with one image along a central extension

Let `K` be a central subgroup of an affine group `G` over an algebraically closed field, with
quotient `Q`.  The local systems of `G` whose image in `Q` is that of a local system `p` are the
translates of `p` by local systems of `K`.  So the inverse image along `LS_G ⟶ LS_Q` of the sheaf at
the image of `p` is the direct image of the structure sheaf of the local systems of `K`.

## Main results

* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_translate`: translates of a torsor over the
  field.
* `SatakeTheory.MainEquivalence.exists_orbitMap`: the translates and the direct image.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.Tori
  TensorProduct HopfAlgebra SatakeTheory.CoarseFunctor _root_.MainEquivalence
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.MainEquivalence

/-- Couniversal arrows correspond along equivalences of categories. -/
theorem exists_couniversal_iff {C D C' D' : Type*} [Category* C] [Category* D] [Category* C']
    [Category* D'] {F : C ⥤ D} {F' : C' ⥤ D'} {UC : C ⥤ C'} {UD : D ⥤ D'} [UC.IsEquivalence]
    [UD.IsEquivalence] (e : F ⋙ UD ≅ UC ⋙ F') {V : C} {V' : C'} (i : UC.obj V ≅ V') {B : D}
    {B' : D'} (j : UD.obj B ≅ B') :
    (∃ θ : F.obj V ⟶ B, ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ θ) ↔
      ∃ θ : F'.obj V' ⟶ B', ∀ Z, Function.Bijective fun φ : Z ⟶ V' => F'.map φ ≫ θ := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨F'.map i.inv ≫ (e.inv.app V ≫ UD.map θ) ≫ j.hom, fun Z ↦ ?_⟩,
    fun ⟨θ, hθ⟩ ↦ ?_⟩
  · refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp
      ((bijective_map_comp_iso ((bijective_map_comp_equivalence_iff e θ).2 hθ) j.hom Z).comp
        i.symm.homToEquiv.bijective)
    simp
  · obtain ⟨ω, hω⟩ := UD.map_surjective (e.hom.app V ≫ F'.map i.hom ≫ θ ≫ j.inv)
    refine ⟨ω, (bijective_map_comp_equivalence_iff e ω).1 fun Z ↦
      (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp
        ((bijective_map_comp_iso hθ j.inv Z).comp i.homToEquiv.bijective)⟩
    simp [hω]

variable {k : Type u} [Field k] [CharZero k]

section Translate

variable [IsAlgClosed k] {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C]
  [HopfAlgebra k C] {i : B →ₐc[k] C} {BB BC : Prestack k} {ηB : classifyingPoints k B ⟶ BB.obj}
  {ηC : classifyingPoints k C ⟶ BC.obj}

/-- **The translates of a torsor of `G` over an algebraically closed field** by the torsors of a
central subgroup `K` are the torsors induced from `K`. -/
theorem areNaturallyEquivalentOver_translate
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g)
    (hB : IsClassifyingStack k B ηB) (hC : IsClassifyingStack k C ηC) {a : prod BC BB ⟶ BB}
    (ha : IsInducedClassifyingMap (mulCentral hc) (productClassifyingMap ηC ηB) ηB a)
    {ι : BC ⟶ BB} (hι : IsInducedClassifyingMap i ηC ηB ι) (t : point k ⟶ BB) :
    AreNaturallyEquivalentOver BB.proj (prod.lift (𝟙 BC) (toPoint BC ≫ t) ≫ a).hom.left
      ι.hom.left := by
  have := animatedAlgebras.quasicategory k
  have hq := leftFibrations.isCoCartesianFibration BB.property
  have := (point k).property.innerFibration
  have := BC.property.innerFibration
  obtain ⟨η₀, hη₀⟩ := exists_isClassifyingStack_point (k := k) (H := k) fun _ ↦ ⟨fun _ _ ↦
    Units.ext (WithConv.ext (Subsingleton.elim _ _))⟩
  obtain ⟨b, hb⟩ := exists_inducedMap hη₀ hB (Bialgebra.counitBialgHom k B)
  have h₀ : IsInducedClassifyingMap (Bialgebra.unitBialgHom k C) ηC η₀ (toPoint BC) := by
    have e : ηC ≫ (toPoint BC).hom = classifyingPointsMap (Bialgebra.unitBialgHom k C) ≫ η₀ :=
      Over.mkIdTerminal.hom_ext _ _
    exact (congrArg (fun m ↦ AreNaturallyEquivalentOver (point k).proj (ηC ≫ (toPoint BC).hom).left
      m.left) e).mp (InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
  -- the translates of the trivial torsor
  let ρ : C ⊗[k] B →ₐc[k] C :=
    (Bialgebra.TensorProduct.rid k k C : C ⊗[k] k →ₐc[k] C).comp
      (Bialgebra.TensorProduct.map (.id k C) (Bialgebra.counitBialgHom k B))
  have h₁ : IsInducedClassifyingMap ρ ηC (productClassifyingMap ηC ηB)
      (prod.lift (𝟙 BC) (toPoint BC ≫ b)) := by
    have e₁ : ρ.comp (FDComod.includeLeftBialgHom k C B) = BialgHom.id k C :=
      BialgHom.ext fun c ↦ by
        change (Coalgebra.counit (R := k) (1 : B)) • c = c
        simp
    have e₂ : ρ.comp (FDComod.includeRightBialgHom k C B) =
        (Bialgebra.unitBialgHom k C).comp (Bialgebra.counitBialgHom k B) :=
      BialgHom.ext fun b ↦ by
        exact (Algebra.algebraMap_eq_smul_one _).symm
    exact isInducedClassifyingMap_lift (e₁ ▸ isInducedClassifyingMap_id ηC)
      (e₂ ▸ isInducedClassifyingMap_comp h₀ hb)
  have h₂ : ρ.comp (mulCentral hc) = i := by
    have h (y : B ⊗[k] B) : ρ ((i : B →ₗ[k] C).rTensor B y) =
        i (TensorProduct.rid k B ((Coalgebra.counit (R := k) (A := B)).lTensor B y)) := by
      induction y with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => exact (map_smul i (Coalgebra.counit (R := k) y) x).symm
    refine BialgHom.ext fun b ↦ ?_
    change ρ (mulCentral hc b) = i b
    rw [mulCentral_apply, h, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  have h₃ := areNaturallyEquivalentOver_of_induced hC hB
    (h₂ ▸ isInducedClassifyingMap_comp h₁ ha) hι
  have h₄ := areNaturallyEquivalentOver_classifying_sections (isEquivalence_toAnimated k) hB
    t.hom b.hom
  refine InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq
    (InfinityCat.areNaturallyEquivalentOver_comp_overHom BB.property a.hom
      (InfinityCat.areNaturallyEquivalentOver_pairs BC.property BB.property ?_ ?_)) h₃
  · exact (congrArg₂ (AreNaturallyEquivalentOver BC.proj) (pullback.lift_fst _ _ _)
      (pullback.lift_fst _ _ _)).mpr (InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
  · exact (congrArg₂ (AreNaturallyEquivalentOver BB.proj) (pullback.lift_snd _ _ _)
      (pullback.lift_snd _ _ _)).mpr
        (InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left (toPoint BC).hom.left h₄)

end Translate

omit [CharZero k] in
/-- A prestack equivalent to the fibre of `r : Y ⟶ V` at `b` has a point above each point of `Y`
over `b`. -/
theorem exists_lift_fibre {L Y V : Prestack k} {r : Y ⟶ V} {b : point k ⟶ V}
    {E : L ⟶ fibreProduct r b} (hE : InfinityCat.IsEquivalence E.hom.left) {y : point k ⟶ Y}
    (hy : AreNaturallyEquivalentOver V.proj (y ≫ r).hom.left b.hom.left) :
    ∃ s : point k ⟶ L, AreNaturallyEquivalentOver Y.proj (s ≫ E ≫ fibreProduct.fst r b).hom.left
      y.hom.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨z, hz⟩ : ∃ z : point k ⟶ fibreProduct r b, z ≫ fibreProduct.fst r b = y := by
    obtain ⟨-, G, h₀, h₁, hG, -⟩ := hy
    exact ⟨_, ObjectProperty.hom_ext _ (InfinityCat.pathFibreProduct.ofPath_fst y.hom (𝟙 _) G
      (hG.trans (congrArg (_ ≫ ·) (Over.w (y ≫ r).hom))) h₀ (h₁.trans (Category.id_comp _).symm))⟩
  obtain ⟨-, g, hg, -, h₂⟩ := hE.isEquivalenceOver
    (leftFibrations.isCoCartesianFibration L.property)
    (leftFibrations.isCoCartesianFibration (fibreProduct r b).property) (Over.w E.hom)
  refine ⟨z ≫ ObjectProperty.homMk (Over.homMk g hg), ?_⟩
  have h₃ := InfinityCat.areNaturallyEquivalentOver_comp_overHom Y.property
    (fibreProduct.fst r b).hom
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left z.hom.left h₂)
  refine (congrArg₂ (AreNaturallyEquivalentOver Y.proj) ?_ ?_).mp h₃
  · simp only [Category.assoc]
    rfl
  · rw [Category.comp_id]
    exact congrArg (fun m ↦ m.hom.left) hz

/-- **The orbit of a local system `p`** of `G` under those of a central subgroup `K`: the local
systems with the image of `p` in the quotient `Q`.  The inverse image along `LS_G ⟶ LS_Q` of the
direct image from the image of `p` is the direct image from the orbit. -/
theorem exists_orbitMap [IsAlgClosed k] {A B C : Type u} [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [CommRing C]
    [HopfAlgebra k C] [Algebra.FiniteType k C] {φ : A →ₐc[k] B} {i : B →ₐc[k] C}
    {BA BB BC : Prestack k} {ηA : classifyingPoints k A ⟶ BA.obj}
    {ηB : classifyingPoints k B ⟶ BB.obj} {ηC : classifyingPoints k C ⟶ BC.obj}
    (X : Over (Spec (CommRingCat.of k))) (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φ : A →ₐ[k] B).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g)
    (hA : IsClassifyingStack k A ηA) (hB : IsClassifyingStack k B ηB)
    (hC : IsClassifyingStack k C ηC) {q : BB ⟶ BA} (hq : IsInducedClassifyingMap φ ηB ηA q)
    {ι : BC ⟶ BB} (hι : IsInducedClassifyingMap i ηC ηB ι) (x : point k ⟶ schemeDeRham X)
    (hLA : HasAffineDiagonal (localSystems X BA).proj) (p : point k ⟶ localSystems X BB)
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X BA))}
    {w : (inverseImage (p ≫ localSystemsMap X q)).obj N ⟶ hoObj (structureSheaf (point k))}
    (hw : ∀ V, Function.Bijective fun a : V ⟶ N =>
      (inverseImage (p ≫ localSystemsMap X q)).map a ≫ w) :
    ∃ o : localSystems X BC ⟶ localSystems X BB,
      AreNaturallyEquivalentOver (localSystems X BA).proj (o ≫ localSystemsMap X q).hom.left
        (toPoint _ ≫ p ≫ localSystemsMap X q).hom.left ∧
      AreNaturallyEquivalentOver BB.proj (o ≫ evaluationAt x BB).hom.left
        (evaluationAt x BC ≫ ι).hom.left ∧
      (∀ y : point k ⟶ localSystems X BB, AreNaturallyEquivalentOver (localSystems X BA).proj
        (y ≫ localSystemsMap X q).hom.left (p ≫ localSystemsMap X q).hom.left →
          ∃ s : point k ⟶ localSystems X BC, AreNaturallyEquivalentOver (localSystems X BB).proj
            (s ≫ o).hom.left y.hom.left) ∧
      ∃ v : (inverseImage o).obj ((inverseImage (localSystemsMap X q)).obj N) ⟶
          hoObj (structureSheaf (localSystems X BC)),
        ∀ V, Function.Bijective fun a : V ⟶ (inverseImage (localSystemsMap X q)).obj N =>
          (inverseImage o).map a ≫ v := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  let b := p ≫ localSystemsMap X q
  obtain ⟨a, ha⟩ := exists_inducedMap (isClassifyingStack_productClassifyingMap hC hB) hB
    (mulCentral hc)
  obtain ⟨s, t, hs₁, hs₂, ht, ht'⟩ := exists_isEquivalence_translates X hφ h hc hA hB hC hq ha
    (toPoint _) p
  obtain ⟨M, hM, hM'⟩ := exists_trivialFibration_graph (localSystemsMap X q)
    (toPoint (localSystems X BB)) b
  -- the orbit is the fibre
  let E := t ≫ M
  have hE : InfinityCat.IsEquivalence E.hom.left := by
    have := quasicategory_of_leftFibrations (fibreProduct (localSystemsMap X q) b).property
    have := quasicategory_of_leftFibrations (fibreProduct (prod.lift (localSystemsMap X q)
      (toPoint (localSystems X BB))) (prod.lift (toPoint (point k) ≫ b) (𝟙 _))).property
    exact ht.comp (InfinityCat.isEquivalence_of_trivialFibration M.hom.left fun _ ↦
      hM' _ (MorphismProperty.monomorphisms.infer_property _))
  have hEo : E ≫ fibreProduct.fst _ _ = s ≫ localSystemsMap X a := by
    rw [Category.assoc, hM, ht']
  refine ⟨s ≫ localSystemsMap X a, ?_, ?_, fun y hy ↦ hEo ▸ exists_lift_fibre hE hy, ?_⟩
  · have h₁ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left E.hom.left
      (fibreProduct.areNaturallyEquivalentOver (localSystemsMap X q) b)
    refine (congrArg₂ (AreNaturallyEquivalentOver (localSystems X BA).proj) ?_ ?_).mp h₁
    · exact congrArg (fun m ↦ (m ≫ localSystemsMap X q).hom.left) hEo
    · exact congrArg (fun m ↦ (m ≫ b).hom.left)
        (ObjectProperty.hom_ext _ (Over.mkIdTerminal.hom_ext _ _) :
          E ≫ fibreProduct.snd (localSystemsMap X q) b = toPoint _)
  · have h₁ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left
      (evaluationAt x BC).hom.left
        (areNaturallyEquivalentOver_translate hc hB hC ha hι (p ≫ evaluationAt x BB))
    have h₂ : s ≫ evaluationAt x (prod BC BB) = evaluationAt x BC ≫
        prod.lift (𝟙 BC) (toPoint BC ≫ p ≫ evaluationAt x BB) := by
      refine Prestack.prod.hom_ext ?_ ?_
      · rw [Category.assoc, ← localSystemsMap_comp_evaluationAt, reassoc_of% hs₁, Category.assoc,
          Prestack.prod.lift_fst, Category.comp_id]
      · rw [Category.assoc, ← localSystemsMap_comp_evaluationAt, reassoc_of% hs₂, Category.assoc,
          Prestack.prod.lift_snd]
        have e : evaluationAt x BC ≫ toPoint BC = toPoint _ :=
          ObjectProperty.hom_ext _ (Over.mkIdTerminal.hom_ext _ _)
        rw [reassoc_of% e]
    refine (congrArg₂ (AreNaturallyEquivalentOver BB.proj) ?_ rfl).mp h₁
    refine congrArg (fun m ↦ m.hom.left) (?_ : evaluationAt x BC ≫ prod.lift (𝟙 BC)
      (toPoint BC ≫ p ≫ evaluationAt x BB) ≫ a = (s ≫ localSystemsMap X a) ≫ evaluationAt x BB)
    rw [Category.assoc, localSystemsMap_comp_evaluationAt, reassoc_of% h₂]
  · let hm := isCoCartesianFamily_moduleFamilyProj k
    have hb : IsAffineMorphism (Hom.points b) := (isAffineMorphism_pathReplacement_iff b).1
      (isAffineMorphism_pathReplacement_proj_point hLA b)
    obtain ⟨i₀⟩ := nonempty_toColours_unitObject_iso hm (point k)
    obtain ⟨i₁⟩ := nonempty_toColours_unitObject_iso hm (localSystems X BC)
    obtain ⟨α, hα⟩ := (exists_couniversal_iff (toColoursPull hm b) (Iso.refl _) i₀).1 ⟨w, hw⟩
    obtain ⟨β, hβ⟩ := exists_couniversal_fibreProduct hb hα (localSystemsMap X q) (𝟙_ _)
    obtain ⟨β', hβ'⟩ := exists_couniversal_comp
      (fun B ↦ isWeakEquivalence_fibre_of_isEquivalence E hE B) hEo hβ
    exact (exists_couniversal_iff (toColoursPull hm _)
      ((toColoursPull hm (localSystemsMap X q)).app N ≪≫ (ρ_ _).symm)
      (i₁ ≪≫ Functor.Monoidal.εIso _)).2 ⟨β', hβ'⟩

end SatakeTheory.MainEquivalence
