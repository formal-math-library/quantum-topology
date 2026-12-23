import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantGerms
import Mathlib.CategoryTheory.Sites.Point.Monoidal

/-!
# Pairings of stalks

A pairing of two presheaves of modules induces a pairing of their stalks. The Frobenius operator on
the stalks of a Weil sheaf is an inverse image of sections on the charts.

## Main definitions and results

* `WebsterWilliamson.fiberPairing Φ π`: the pairing of the stalks.
* `WebsterWilliamson.exists_systemStalk_str_eq`: the Frobenius operator in terms of sections.
-/

open CategoryTheory Limits Opposite MonoidalCategory TensorProduct

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Type} [CommRing R]

instance (X : ModuleCat.{0} R) : PreservesFilteredColimitsOfSize.{0, 0} (tensorRight X) where
  preserves_filtered_colimits _ _ _ :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

variable [LocallySmall.{0} C] (Φ : GrothendieckTopology.Point.{0} J)
  {A B D : Cᵒᵖ ⥤ ModuleCat.{0} R} (π : A ⊗ B ⟶ D)

/-- The pairing of the stalks that a pairing of presheaves induces. -/
def fiberPairing : (Φ.presheafFiber.obj A : ModuleCat.{0} R) →ₗ[R]
    (Φ.presheafFiber.obj B : ModuleCat.{0} R) →ₗ[R] (Φ.presheafFiber.obj D : ModuleCat.{0} R) :=
  TensorProduct.curry (Functor.LaxMonoidal.μ Φ.presheafFiber A B ≫ Φ.presheafFiber.map π).hom

/-- The pairing of two germs is the germ of the pairing of two sections. -/
theorem fiberPairing_toPresheafFiber {X : C} (x : Φ.fiber.obj X) (a : A.obj (op X))
    (b : B.obj (op X)) :
    fiberPairing Φ π (Φ.toPresheafFiber X x A a) (Φ.toPresheafFiber X x B b) =
      Φ.toPresheafFiber X x D (π.app (op X) (a ⊗ₜ[R] b)) :=
  (congrArg (Φ.presheafFiber.map π)
    (congr($(Φ.tensorHom_comp_toPresheafFiber_μ X x A B) (a ⊗ₜ[R] b)))).trans
      (congr($(Φ.toPresheafFiber_naturality π X x) (a ⊗ₜ[R] b)))

/-- Two germs come from sections over the same object. -/
theorem exists_toPresheafFiber_eq (y : (Φ.presheafFiber.obj A : ModuleCat.{0} R))
    (z : (Φ.presheafFiber.obj B : ModuleCat.{0} R)) :
    ∃ (X : C) (x : Φ.fiber.obj X) (a : A.obj (op X)) (b : B.obj (op X)),
      Φ.toPresheafFiber X x A a = y ∧ Φ.toPresheafFiber X x B b = z := by
  obtain ⟨X, x, a, rfl⟩ := Φ.toPresheafFiber_jointly_surjective y
  obtain ⟨X', x', b, rfl⟩ := Φ.toPresheafFiber_jointly_surjective z
  obtain ⟨Z, f, g, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (Φ.fiber.elementsMk X x) (Φ.fiber.elementsMk X' x')
  exact ⟨Z.1, Z.2, A.map f.1.op a, B.map g.1.op b,
    congr($(Φ.toPresheafFiber_w f.1 Z.2 A) a).trans
      (congrArg (fun x ↦ Φ.toPresheafFiber X x A a) f.2),
    congr($(Φ.toPresheafFiber_w g.1 Z.2 B) b).trans
      (congrArg (fun x ↦ Φ.toPresheafFiber X' x B b) g.2)⟩

end

/-- The germs at the image of a point under a cocontinuous functor. -/
theorem exists_toPresheafFiberMap_eq {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {R : Type} [CommRing R] (Φ : GrothendieckTopology.Point.{0} J)
    (G : C ⥤ D) (K : GrothendieckTopology D) [G.IsCocontinuous J K] [LocallySmall.{0} D] {Y : D}
    (y : (Φ.map G K).fiber.obj Y) : ∃ (X : C) (x : Φ.fiber.obj X) (g : G.obj X ⟶ Y),
      ∀ (P : Dᵒᵖ ⥤ ModuleCat.{0} R) (s : P.obj (op Y)),
        (Φ.map G K).toPresheafFiber Y y P s = Φ.toPresheafFiberMap G K P X x (P.map g.op s) := by
  obtain ⟨⟨X, x⟩, g, rfl⟩ :=
    GrothendieckTopology.Point.ofIsCofiltered.fiberMk_jointly_surjective y
  refine ⟨X, x, g, fun P s ↦ ?_⟩
  refine (congrArg (fun y ↦ (Φ.map G K).toPresheafFiber Y y P s) ?_).trans
    congr($((Φ.map G K).toPresheafFiber_w g
      (GrothendieckTopology.Point.ofIsCofiltered.fiberMk (𝟙 _)) P) s).symm
  exact ((GrothendieckTopology.Point.ofIsCofiltered.fiber_map_fiberMk _ _ _).trans
    (congrArg _ (Category.id_comp g))).symm

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The Frobenius isomorphism of the stalks takes the germs of a section over a chart to those of
its inverse image under a map of charts. -/
theorem exists_stalkFrobenius_eq (Φ : (lisseEtaleTopology S F).Point) {Y : LisseEtale S F}
    (y : (frobeniusPoint Φ).fiber.obj Y) : ∃ (X : LisseEtale S F) (x : Φ.fiber.obj X)
      (g : ∀ i, X.toChart i ⟶ Y.toChart i), (∀ i, (g i).power = 1) ∧
        ∀ (M : Charts.WeilSheaf S F R) (i : ℕ) (s : M.obj.obj (op (Y.toChart i))),
          (stalkFrobenius ((toSystem S F R).obj M) Φ).app (op i)
          ((frobeniusPoint Φ).toPresheafFiber Y y (levelSheaf M i).obj s) =
        Φ.toPresheafFiber X x (levelSheaf M i).obj (M.obj.map (g i).op s) := by
  obtain ⟨X, x, g, h⟩ := exists_toPresheafFiberMap_eq (R := R) Φ _ _ y
  refine ⟨X, x, fun i ↦ X.chartConj i ≫ chartMap g le_rfl, fun i ↦ add_zero 1, fun M i s ↦ ?_⟩
  have h₁ := h (levelSheaf M i).obj s
  have h₂ := congr($(toPresheafFiberMap_comp_sheafFiberMapIso Φ _ (levelSheaf M i) ⟨X, x⟩)
    ((levelSheaf M i).obj.map g.op s))
  have h₃ := congr($(Φ.toPresheafFiber_naturality ((levelFrobenius M).app (op i)).hom X x)
    ((levelSheaf M i).obj.map g.op s))
  have h₄ : M.obj.map (X.chartConj i ≫ chartMap g (le_refl i)).op =
      M.obj.map (chartMap g (le_refl i)).op ≫ M.obj.map (X.chartConj i).op := M.obj.map_comp _ _
  refine (congrArg ((stalkFrobenius ((toSystem S F R).obj M) Φ).app (op i)) h₁).trans
    ((congrArg (Φ.presheafFiber.map ((levelFrobenius M).app (op i)).hom) h₂).trans (h₃.trans ?_))
  exact congrArg (Φ.toPresheafFiber X x (levelSheaf M i).obj) congr($h₄ s).symm

/-- The powers of the Frobenius isomorphism take the germs of a section over a chart to those of its
inverse image under a map of charts. -/
theorem exists_stalkFrobeniusPow_eq {Y : LisseEtale S F} : ∀ (n : ℕ)
    (Φ : (lisseEtaleTopology S F).Point) (y : (frobeniusPoint^[n] Φ).fiber.obj Y),
    ∃ (X : LisseEtale S F) (x : Φ.fiber.obj X) (g : ∀ i, X.toChart i ⟶ Y.toChart i),
      (∀ i, (g i).power = n) ∧
        ∀ (M : Charts.WeilSheaf S F R) (i : ℕ) (s : M.obj.obj (op (Y.toChart i))),
          (stalkFrobeniusPow ((toSystem S F R).obj M) n Φ).app (op i)
            ((frobeniusPoint^[n] Φ).toPresheafFiber Y y (levelSheaf M i).obj s) =
          Φ.toPresheafFiber X x (levelSheaf M i).obj (M.obj.map (g i).op s)
  | 0, Φ, y => ⟨Y, y, fun i ↦ 𝟙 _, fun _ ↦ rfl, fun M i s ↦
      congrArg (Φ.toPresheafFiber Y y (levelSheaf M i).obj) congr($(M.obj.map_id _) s).symm⟩
  | n + 1, Φ, y => by
    obtain ⟨X', x', g', hg', h'⟩ := exists_stalkFrobeniusPow_eq n (frobeniusPoint Φ) y
    obtain ⟨X, x, g, hg, h⟩ := exists_stalkFrobenius_eq (R := R) Φ x'
    refine ⟨X, x, fun i ↦ g i ≫ g' i, fun i ↦ by
      rw [Chart.power_comp, hg, hg', add_comm, Nat.cast_succ], fun M i s ↦ ?_⟩
    have h₁ : M.obj.map (g i ≫ g' i).op = M.obj.map (g' i).op ≫ M.obj.map (g i).op :=
      M.obj.map_comp _ _
    refine (congrArg ((stalkFrobenius ((toSystem S F R).obj M) Φ).app (op i)) (h' M i s)).trans
      ((h M i (M.obj.map (g' i).op s)).trans ?_)
    exact congrArg (Φ.toPresheafFiber X x (levelSheaf M i).obj) congr($h₁ s).symm

/-- The Frobenius operator on the stalks takes the germs of a section over a chart to those of its
inverse image under a map of charts. -/
theorem exists_systemStalk_str_eq {P : (lisseEtaleTopology S F).Point} {n : ℕ}
    (f : frobeniusPoint^[n] P ≅ P) {Y : LisseEtale S F} (y : P.fiber.obj Y) :
    ∃ (X : LisseEtale S F) (x : P.fiber.obj X) (g : ∀ i, X.toChart i ⟶ Y.toChart i),
      (∀ i, (g i).power = n) ∧
      ∀ (M : Charts.WeilSheaf S F R) (i : ℕ) (s : M.obj.obj (op (Y.toChart i))),
        ((systemStalk f).obj ((toSystem S F R).obj M)).str.app (op i)
          (P.toPresheafFiber Y y (levelSheaf M i).obj s) =
        P.toPresheafFiber X x (levelSheaf M i).obj (M.obj.map (g i).op s) := by
  obtain ⟨X, x, g, hg, h⟩ := exists_stalkFrobeniusPow_eq (R := R) n P (f.hom.hom.app Y y)
  refine ⟨X, x, g, hg, fun M i s ↦ Eq.trans ?_ (h M i s)⟩
  have h₀ : P.toPresheafFiber Y y (levelSheaf M i).obj ≫ f.hom.presheafFiber.app _ =
      (frobeniusPoint^[n] P).toPresheafFiber Y (f.hom.hom.app Y y) (levelSheaf M i).obj :=
    colimit.ι_desc _ (op (P.fiber.elementsMk Y y))
  exact congrArg ((stalkFrobeniusPow ((toSystem S F R).obj M) n P).app (op i)) congr($h₀ s)

end WebsterWilliamson
