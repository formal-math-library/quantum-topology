/-
The coend of a finite tensor category as the image of an object of its Deligne square.
-/
import Canon.Lemmas.TensorCat.Dual.DeligneSlices
import Canon.Lemmas.TensorCat.Dual.Generation
import Canon.Lemmas.TensorCat.Finite.AdjointFunctor
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.TensorCat.DualCoend
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The coend on the Deligne square

Let `C` be a finite tensor category with left duals, `T : C × C → P` a Deligne tensor product and
`M : P ⥤ C` a right exact extension of the tensor product, with comparison `ψ`.  Then `M` has a
right adjoint; let `A` be its value at the unit object, with counit `ε : M A ⟶ 𝟙`, so that
`q ↦ M q ≫ ε` is a bijection from `Hom (Z, A)` onto `Hom (M Z, 𝟙)`.  The evaluations give
morphisms `j X : T (X, ᘁX) ⟶ A`, and `M A` with their images is the coend of `X ⊗ ᘁX`
(`TensorCat.exists_coend_on_deligneSquare`): a morphism out of a pair into `A` is `T (x, g) ≫ j x`
for a morphism `g`, and every object is a cokernel of a morphism of pairs.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v

namespace TensorCat

section Transpose

variable {C : Type*} [Category C] [MonoidalCategory C] [LeftRigidCategory C]

/-- Every pairing `φ : X ⊗ Y ⟶ 𝟙` is the evaluation of `X` after exactly one morphism
`Y ⟶ ᘁX`. -/
theorem existsUnique_whiskerLeft_evaluation {X Y : C} (φ : X ⊗ Y ⟶ 𝟙_ C) :
    ∃! g : Y ⟶ (ᘁX : C), X ◁ g ≫ ε_ (ᘁX : C) X = φ := by
  let e : (Y ⟶ (ᘁX : C)) ≃ (X ⊗ Y ⟶ 𝟙_ C) :=
    ((Iso.refl Y).homCongr (ρ_ (ᘁX : C)).symm).trans
      (tensorLeftHomEquiv Y (ᘁX : C) X (𝟙_ C)).symm
  have he : ∀ g, e g = X ◁ g ≫ ε_ (ᘁX : C) X := fun g => by
    simp [e, tensorLeftHomEquiv, Iso.homCongr]
    monoidal
  refine ⟨e.symm φ, ?_, fun g hg => e.injective ?_⟩
  · show X ◁ e.symm φ ≫ ε_ (ᘁX : C) X = φ
    rw [← he, e.apply_symm_apply]
  · rw [e.apply_symm_apply, he, hg]

end Transpose

variable {k : Type w} [Field k]
variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- The right adjoint of the extension `M` of the tensor product, at the unit object, gives the
coend of `X ⊗ ᘁX`: there are an object `A` of the Deligne square, morphisms
`j X : T (X, ᘁX) ⟶ A` and `ε : M A ⟶ 𝟙` with `q ↦ M q ≫ ε` bijective, `j X` corresponding to
the evaluation, every morphism from a pair to `A` of the form `T (x, g) ≫ j x`, and `M A` with
the images of the `j X` is the coend. -/
theorem exists_coend_on_deligneSquare {T : C ⥤ C ⥤ P} (hT : IsDeligneTensorProduct k T)
    {M : P ⥤ C} (hM : IsRightExactLinear k M)
    (ψ : T ⋙ (Functor.whiskeringRight C P C).obj M ≅ curriedTensor C) :
    ∃ (A : P) (ev : M.obj A ⟶ 𝟙_ C) (j : ∀ X : C, (T.obj X).obj (ᘁX : C) ⟶ A),
      (∀ Z : P, Function.Bijective fun q : Z ⟶ A => M.map q ≫ ev) ∧
      (∀ X : C, (ψ.inv.app X).app (ᘁX : C) ≫ M.map (j X) ≫ ev = ε_ (ᘁX : C) X) ∧
      (∀ ⦃X Y : C⦄ (q : (T.obj X).obj Y ⟶ A),
        ∃! g : Y ⟶ (ᘁX : C), (T.obj X).map g ≫ j X = q) ∧
      IsDualCoend (𝟭 C) (M.obj A) fun X => (ψ.inv.app X).app (ᘁX : C) ≫ M.map (j X) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨a, ha⟩ := hT.abelian
  subst ha
  have hPfin : IsFiniteAbelian k P := hT.isFiniteAbelian
  have : M.IsLeftAdjoint := hM.isLeftAdjoint (IsLocallyFinite.finite_hom (k := k))
  obtain ⟨hMadd, hMlin, hMcol⟩ := hM
  let adj := Adjunction.ofIsLeftAdjoint M
  let A := M.rightAdjoint.obj (𝟙_ C)
  let ev : M.obj A ⟶ 𝟙_ C := adj.counit.app (𝟙_ C)
  have hbij : ∀ Z : P, Function.Bijective fun q : Z ⟶ A => M.map q ≫ ev := fun Z => by
    have h : (fun q : Z ⟶ A => M.map q ≫ ev) = (adj.homEquiv Z (𝟙_ C)).symm := by
      funext q
      exact (adj.homEquiv_counit Z (𝟙_ C) q).symm
    rw [h]
    exact Equiv.bijective _
  choose j hj using fun X : C =>
    (hbij ((T.obj X).obj (ᘁX : C))).2 ((ψ.hom.app X).app (ᘁX : C) ≫ ε_ (ᘁX : C) X)
  have hj' : ∀ X : C, M.map (j X) ≫ ev = (ψ.hom.app X).app (ᘁX : C) ≫ ε_ (ᘁX : C) X := hj
  have nat₂ : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'), M.map ((T.obj X).map g) ≫
      (ψ.hom.app X).app Y' = (ψ.hom.app X).app Y ≫ X ◁ g := fun X _ _ g =>
    (ψ.hom.app X).naturality g
  have nat₁ : ∀ {X X' : C} (f : X ⟶ X') (Y : C), M.map ((T.map f).app Y) ≫
      (ψ.hom.app X').app Y = (ψ.hom.app X).app Y ≫ f ▷ Y := fun f Y =>
    congrArg (fun t => t.app Y) (ψ.hom.naturality f)
  have hval : ∀ (X Y : C) (g : Y ⟶ (ᘁX : C)), M.map ((T.obj X).map g ≫ j X) ≫ ev =
      (ψ.hom.app X).app Y ≫ X ◁ g ≫ ε_ (ᘁX : C) X := fun X Y g => by
    rw [M.map_comp, Category.assoc, hj', ← Category.assoc, nat₂, Category.assoc]
  -- morphisms from a pair to `A`
  have huniq : ∀ ⦃X Y : C⦄ (q : (T.obj X).obj Y ⟶ A),
      ∃! g : Y ⟶ (ᘁX : C), (T.obj X).map g ≫ j X = q := by
    intro X Y q
    obtain ⟨g, hg, hg'⟩ :=
      existsUnique_whiskerLeft_evaluation ((ψ.inv.app X).app Y ≫ M.map q ≫ ev)
    refine ⟨g, (hbij _).1 ?_, fun g' hg'' => hg' g' ?_⟩
    · show M.map _ ≫ ev = M.map q ≫ ev
      rw [hval, hg, ← Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id_app]
      exact Category.id_comp _
    · show X ◁ g' ≫ _ = _
      rw [← hg'', hval, ← Category.assoc ((ψ.inv.app X).app Y), ← NatTrans.comp_app,
        Iso.inv_hom_id_app]
      exact (Category.id_comp _).symm
  -- dinaturality of the family `j`
  have hdin : ∀ {X Y : C} (f : X ⟶ Y),
      (T.map f).app (ᘁY : C) ≫ j Y = (T.obj X).map (ᘁf) ≫ j X := fun {X Y} f => by
    apply (hbij _).1
    show M.map _ ≫ ev = M.map _ ≫ ev
    rw [hval, M.map_comp, Category.assoc, hj', ← Category.assoc, nat₁, Category.assoc,
      leftAdjointMate_comp_evaluation]
  have natinv₁ : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      f ▷ Y ≫ (ψ.inv.app X').app Y = (ψ.inv.app X).app Y ≫ M.map ((T.map f).app Y) := fun f Y =>
    congrArg (fun t => t.app Y) (ψ.inv.naturality f)
  have natinv₂ : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      X ◁ g ≫ (ψ.inv.app X).app Y' = (ψ.inv.app X).app Y ≫ M.map ((T.obj X).map g) :=
    fun X _ _ g => (ψ.inv.app X).naturality g
  refine ⟨A, ev, j, hbij, fun X => ?_, huniq, ⟨fun X Y f => ?_, fun Z g hg => ?_⟩⟩
  · rw [hj', ← Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id_app]
    exact Category.id_comp _
  · change f ▷ (ᘁY : C) ≫ _ ≫ _ = X ◁ (ᘁf) ≫ _ ≫ _
    rw [← Category.assoc, natinv₁, Category.assoc, ← M.map_comp, hdin, M.map_comp,
      ← Category.assoc, ← natinv₂, Category.assoc]
  -- the morphism that a dinatural family induces on the image of a pair over `A`
  choose t ht htu using fun (X Y : C) (q : (T.obj X).obj Y ⟶ A) => huniq q
  let out : ∀ (X Y : C), ((T.obj X).obj Y ⟶ A) → (M.obj ((T.obj X).obj Y) ⟶ Z) :=
    fun X Y q => (ψ.hom.app X).app Y ≫ X ◁ t X Y q ≫ g X
  have hTadd : ∀ X : C, (T.obj X).Additive := fun X => (hT.isRightExactBilinear.1 X).1
  have out_add : ∀ {X Y : C} (q q' : (T.obj X).obj Y ⟶ A),
      out X Y (q + q') = out X Y q + out X Y q' := fun {X Y} q q' => by
    have h : t X Y (q + q') = t X Y q + t X Y q' := (htu X Y _ _ (by
      show (T.obj X).map _ ≫ j X = _
      rw [(T.obj X).map_add, Preadditive.add_comp, ht, ht])).symm
    simp only [out, h, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add]
  have out_zero : ∀ X Y : C, out X Y 0 = 0 := fun X Y => by
    have h : t X Y 0 = 0 := (htu X Y _ _ (by
      show (T.obj X).map _ ≫ j X = _
      rw [(T.obj X).map_zero, zero_comp])).symm
    simp only [out, h, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  have out_nat : ∀ {X₁ Y₁ X Y : C} (u : (T.obj X₁).obj Y₁ ⟶ (T.obj X).obj Y)
      (q : (T.obj X).obj Y ⟶ A), out X₁ Y₁ (u ≫ q) = M.map u ≫ out X Y q := by
    intro X₁ Y₁ X Y u q
    induction u using hT.hom_induction with
    | zero => rw [zero_comp, out_zero, M.map_zero, zero_comp]
    | add u u' h h' =>
      rw [Preadditive.add_comp, out_add, h, h', M.map_add, Preadditive.add_comp]
    | pure a b =>
      have h : t X₁ Y₁ (((T.map a).app Y₁ ≫ (T.obj X).map b) ≫ q) =
          b ≫ t X Y q ≫ ᘁa := (htu X₁ Y₁ _ _ (by
        show (T.obj X₁).map _ ≫ j X₁ = _
        calc (T.obj X₁).map (b ≫ t X Y q ≫ ᘁa) ≫ j X₁
            = (T.obj X₁).map (b ≫ t X Y q) ≫ (T.obj X₁).map (ᘁa) ≫ j X₁ := by
              rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp]
          _ = (T.obj X₁).map (b ≫ t X Y q) ≫ (T.map a).app (ᘁX : C) ≫ j X := by rw [← hdin a]
          _ = (T.map a).app Y₁ ≫ (T.obj X).map (b ≫ t X Y q) ≫ j X :=
              NatTrans.naturality_assoc _ _ _
          _ = ((T.map a).app Y₁ ≫ (T.obj X).map b) ≫ q := by
              rw [Functor.map_comp, Category.assoc, ht X Y q, Category.assoc])).symm
      change (ψ.hom.app X₁).app Y₁ ≫ X₁ ◁ t X₁ Y₁ (((T.map a).app Y₁ ≫ (T.obj X).map b) ≫ q) ≫
        g X₁ = M.map ((T.map a).app Y₁ ≫ (T.obj X).map b) ≫ (ψ.hom.app X).app Y ≫
          X ◁ t X Y q ≫ g X
      rw [h, M.map_comp, Category.assoc, reassoc_of% (nat₂ X b), reassoc_of% (nat₁ a Y₁)]
      congr 1
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
      refine congrArg (fun t => _ ≫ _ ≫ t) ?_
      exact (hg a).symm
  obtain ⟨x₁, y₁, x₀, y₀, u, π, w, ⟨hπ⟩⟩ := hT.exists_cokernel A
  have hMπ := CokernelCofork.mapIsColimit _ hπ M
  have hz : M.map u ≫ out x₀ y₀ π = 0 := by rw [← out_nat, w, out_zero]
  let h : M.obj A ⟶ Z := hMπ.desc (CokernelCofork.ofπ (out x₀ y₀ π) hz)
  have hh : M.map π ≫ h = out x₀ y₀ π :=
    hMπ.fac (CokernelCofork.ofπ (out x₀ y₀ π) hz) WalkingParallelPair.one
  have : Epi π := epi_of_isColimit_cofork hπ
  have out_self : ∀ X : C, out X (ᘁX : C) (j X) = (ψ.hom.app X).app (ᘁX : C) ≫ g X := fun X => by
    have h : t X (ᘁX : C) (j X) = 𝟙 _ :=
      (htu X _ _ _ (by show (T.obj X).map _ ≫ j X = j X; rw [(T.obj X).map_id]; exact Category.id_comp _)).symm
    simp only [out, h, MonoidalCategory.whiskerLeft_id]
    exact congrArg (fun t => _ ≫ t) (Category.id_comp _)
  have hfac : ∀ {X Y : C} (q : (T.obj X).obj Y ⟶ A), M.map q ≫ h = out X Y q := by
    intro X Y q
    -- pull back along `π` and cover the pullback by a pair
    obtain ⟨X', Y', c, hc⟩ := hT.exists_epi (pullback π q)
    rw [← cancel_epi (M.map (c ≫ pullback.snd π q)), ← Category.assoc, ← M.map_comp,
      ← out_nat, Category.assoc, ← pullback.condition, ← Category.assoc]
    rw [M.map_comp, Category.assoc, hh, ← out_nat]
  refine ⟨h, fun X => ?_, fun h' hh' => ?_⟩
  · change ((ψ.inv.app X).app (ᘁX : C) ≫ M.map (j X)) ≫ h = g X
    rw [Category.assoc, hfac, out_self, ← Category.assoc, ← NatTrans.comp_app,
      Iso.inv_hom_id_app]
    exact Category.id_comp _
  · rw [← cancel_epi (M.map π), hh]
    have hx : ((ψ.inv.app x₀).app (ᘁx₀ : C) ≫ M.map (j x₀)) ≫ h' = g x₀ := hh' x₀
    calc M.map π ≫ h'
        = M.map ((T.obj x₀).map (t x₀ y₀ π)) ≫ M.map (j x₀) ≫ h' := by
          rw [← Category.assoc, ← M.map_comp, ht]
      _ = (M.map ((T.obj x₀).map (t x₀ y₀ π)) ≫ (ψ.hom.app x₀).app (ᘁx₀ : C)) ≫ g x₀ := by
          rw [← hx, Category.assoc, Category.assoc, ← Category.assoc ((ψ.hom.app x₀).app _),
            ← NatTrans.comp_app, Iso.hom_inv_id_app]
          exact congrArg (fun t => _ ≫ t) (Category.id_comp _).symm
      _ = out x₀ y₀ π := by rw [nat₂, Category.assoc]

end TensorCat
