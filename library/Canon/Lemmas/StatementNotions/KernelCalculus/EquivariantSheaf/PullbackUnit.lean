/-
The derived pullback of the structure sheaf.
-/
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Pairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarExact
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.UnitSheaf

/-!
# The derived pullback of the structure sheaf

The sum of the weights of the structure sheaf is free on every open, so its derived pullback along
an equivariant morphism has cohomology only in degree zero, where it is the structure sheaf of the
source: a function of the target tensored with one of the source goes to the product.

## Main results

* `KernelCalculus.AlgebraicGeometry.GradedRingDiagram.derivedPullbackUnitIso`
-/

open CategoryTheory CategoryTheory.Linear.RightModule TensorProduct

noncomputable section

namespace KernelCalculus

/-- A functor on derived categories given on objects by complexes, at an object whose complex
resolves an object. -/
def DerivedCategory.objSingleFunctorIso {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [Limits.HasZeroObject D] [HasDerivedCategory C] [HasDerivedCategory D]
    (G : DerivedCategory C ⥤ DerivedCategory D) {B : C ⥤ CochainComplex D ℤ}
    (e : DerivedCategory.singleFunctor C 0 ⋙ G ≅ B ⋙ DerivedCategory.Q) {T T' : C ⥤ D}
    (τ : B ⟶ T ⋙ HomologicalComplex.single D (ComplexShape.up ℤ) 0) (hT : T = T') {M : C}
    (hτ : QuasiIso (τ.app M)) {N : D} (i : T'.obj M ≅ N) :
    G.obj ((DerivedCategory.singleFunctor C 0).obj M) ≅ (DerivedCategory.singleFunctor D 0).obj N :=
  have : IsIso (DerivedCategory.Q.map (τ.app M)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso D _).2 hτ
  e.app M ≪≫ asIso (DerivedCategory.Q.map (τ.app M)) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ D 0).app _).symm ≪≫
    (DerivedCategory.singleFunctor D 0).mapIso
      (eqToIso (congrArg (fun F : C ⥤ D => F.obj M) hT) ≪≫ i)

end KernelCalculus

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} (φ : Map X Y)

open scoped Classical in
/-- The pullback to `U` of the function of a section, zero unless `φ.base U` lies in its open. -/
def pullValue (A : Y.Site) (U : P) : (unitSheaf Y).obj.obj A →ₗ[ℂ] X.ring U :=
  if h : A.pos ≤ φ.base U then
    (φ.app U).toLinearMap ∘ₗ (Y.res h).toLinearMap ∘ₗ unitValue A
  else 0

theorem pullValue_of_le {A : Y.Site} {U : P} (h : A.pos ≤ φ.base U)
    (x : (unitSheaf Y).obj.obj A) : pullValue φ A U x = φ.app U (Y.res h (unitValue A x)) := by
  rw [pullValue, dif_pos h]
  rfl

theorem mul_pullValue_mem {A : Y.Site} {B : X.Site} {y : X.ring B.pos}
    (hy : y ∈ φ.homTo A B) (x : (unitSheaf Y).obj.obj A) :
    y * pullValue φ A B.pos x ∈ X.piece B.pos B.wt := by
  by_cases h : A.pos ≤ φ.base B.pos
  · rw [pullValue_of_le φ h, show B.wt = (B.wt - A.wt) + A.wt by ring]
    exact mul_mem_piece hy.1 (φ.app_mem_piece (res_mem_piece h (unitValue_mem A x)))
  · rw [hy.2 h, zero_mul]
    exact zero_mem _

/-- A function of the target times one of the source. -/
def unitPairApp (A : Y.Site) (B : X.Site) :
    (unitSheaf Y).obj.obj A →ₗ[ℂ]
      (φ.bimodule.obj (Opposite.op A)).obj.obj B →ₗ[ℂ] (unitSheaf X).obj.obj B :=
  LinearMap.mk₂ ℂ (fun x (y : φ.homTo A B) =>
      unitSection B ⟨y.1 * pullValue φ A B.pos x, mul_pullValue_mem φ y.2 x⟩)
    (fun x x' y => (congrArg (unitSection B) (Subtype.ext (by
      show y.1 * _ = _
      rw [map_add, mul_add]
      rfl))).trans (map_add _ _ _))
    (fun c x y => (congrArg (unitSection B) (Subtype.ext (by
      show y.1 * _ = _
      rw [map_smul, mul_smul_comm]
      rfl))).trans (map_smul _ c _))
    (fun x y y' => (congrArg (unitSection B) (Subtype.ext (add_mul y.1 y'.1 _))).trans
      (map_add (unitSection B) ⟨y.1 * _, mul_pullValue_mem φ y.2 x⟩
        ⟨y'.1 * _, mul_pullValue_mem φ y'.2 x⟩))
    fun c x y => (congrArg (unitSection B) (Subtype.ext (smul_mul_assoc c y.1 _))).trans
      (map_smul (unitSection B) c ⟨y.1 * _, mul_pullValue_mem φ y.2 x⟩)

/-- **The pairing of the structure sheaf with the bimodule of a morphism.** -/
def unitPairing : Pairing φ.bimodule (unitSheaf Y) (unitSheaf X) where
  app := unitPairApp φ
  naturality A {B B'} g x y := by
    refine unitValue_injective B' ?_
    change φ.homTo A B at y
    show Map.resMul g y.1 * pullValue φ A B'.pos x = _
    by_cases h : B.pos ≤ B'.pos
    · rw [unitValue_map g h]
      show _ = X.res h (y.1 * pullValue φ A B.pos x) * g.1
      rw [Map.resMul_apply g h, map_mul]
      by_cases hA : A.pos ≤ φ.base B.pos
      · rw [pullValue_of_le φ hA, pullValue_of_le φ (hA.trans (φ.base_monotone h)), φ.natural,
          Y.res_trans]
        ring
      · rw [y.2.2 hA]
        simp
    · obtain rfl : g = 0 := Subtype.ext (g.2.2 h)
      rw [Map.resMul, dif_neg h, LinearMap.zero_apply, zero_mul]
      exact (map_zero (unitValue (X := X) B')).symm.trans (congrArg (unitValue B')
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
          ((unitSheaf X).obj.map_zero B B')) _).symm)
  balanced {A' A} f B x y := by
    refine unitValue_injective B ?_
    change φ.homTo A B at y
    show y.1 * pullValue φ A B.pos ((unitSheaf Y).obj.map f x) =
      φ.pullFun f B.pos * y.1 * pullValue φ A' B.pos x
    by_cases hA : A.pos ≤ φ.base B.pos
    · by_cases h : A'.pos ≤ A.pos
      · rw [pullValue_of_le φ hA, unitValue_map f h, pullValue_of_le φ (h.trans hA),
          φ.pullFun_of_le f hA, map_mul, Y.res_trans, map_mul]
        ring
      · obtain rfl : f = 0 := Subtype.ext (f.2.2 h)
        rw [show (unitSheaf Y).obj.map (0 : A' ⟶ A) x = 0 from
            LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((unitSheaf Y).obj.map_zero A' A)) x,
          map_zero, φ.pullFun_of_le _ hA]
        show y.1 * 0 = φ.app _ (Y.res hA 0) * y.1 * _
        simp
    · rw [y.2 |>.2 hA]
      simp

/-- A function at an open of the source, from the unit on the open of the target. -/
def unitLift (B : X.Site) : (unitSheaf X).obj.obj B →ₗ[ℂ]
    ((bimoduleSum φ.bimodule).obj (unitSheaf Y)).obj.obj B :=
  incl (fun A => φ.bimodule.obj (Opposite.op A)) (unitSheaf Y) ⟨φ.base B.pos, 0⟩ B ∘ₗ
    TensorProduct.mk ℂ _ _ (unitOne (φ.base B.pos)) ∘ₗ
      LinearMap.codRestrict (φ.homTo ⟨φ.base B.pos, 0⟩ B) (unitValue B) fun x =>
        ⟨by
          show unitValue B x ∈ X.piece B.pos (B.wt - 0)
          rw [sub_zero]
          exact unitValue_mem B x, fun h => absurd le_rfl h⟩

theorem unitPairing_desc_unitLift (B : X.Site) (z : (unitSheaf X).obj.obj B) :
    (unitPairing φ).desc.hom.app B (unitLift φ B z) = z := by
  refine ((unitPairing φ).desc_app_incl _ _ _ _).trans (unitValue_injective B ?_)
  show unitValue B z * pullValue φ _ B.pos (unitOne (φ.base B.pos)) = unitValue B z
  rw [pullValue_of_le φ (A := (⟨φ.base B.pos, 0⟩ : Y.Site)) le_rfl, unitValue_unitOne, map_one,
    map_one, mul_one]

theorem tensorProj_incl_eq_unitLift (A : Y.Site) (B : X.Site) (x : (unitSheaf Y).obj.obj A)
    (y : φ.homTo A B) :
    ((tensorProj φ.bimodule).app (unitSheaf Y)).hom.app B
        (incl (fun A => φ.bimodule.obj (Opposite.op A)) _ A B (x ⊗ₜ y)) =
      ((tensorProj φ.bimodule).app (unitSheaf Y)).hom.app B
        (unitLift φ B (unitPairApp φ A B x y)) := by
  by_cases h : A.pos ≤ φ.base B.pos
  swap
  · obtain rfl : y = 0 := Subtype.ext (y.2.2 h)
    rw [show unitPairApp φ A B x (0 : φ.homTo A B) = 0 from map_zero (unitPairApp φ A B x),
      map_zero, map_zero]
    exact ((((tensorProj φ.bimodule).app (unitSheaf Y)).hom.app B).hom ∘ₗ
      incl (fun A => φ.bimodule.obj (Opposite.op A)) (unitSheaf Y) A B ∘ₗ
        TensorProduct.mk ℂ _ (φ.homTo A B) x).map_zero
  let A₁ : Y.Site := ⟨φ.base B.pos, A.wt⟩
  let A₀ : Y.Site := ⟨φ.base B.pos, 0⟩
  let t : A ⟶ A₁ := toOpen (φ.base B.pos) h
  let r : Y.ring (φ.base B.pos) := Y.res h (unitValue A x)
  let g : A₀ ⟶ A₁ := Site.homMk le_rfl
    (show r ∈ Y.piece (φ.base B.pos) (A.wt - 0) by
      rw [sub_zero]; exact res_mem_piece h (unitValue_mem A x))
  let y₁ : φ.homTo A₁ B := ⟨y.1, y.2.1, fun hn => absurd le_rfl hn⟩
  have hK : (φ.bimodule.map t.op).hom.app B y₁ = y := Subtype.ext <| by
    show φ.pullFun t B.pos * y.1 = y.1
    rw [φ.pullFun_of_le t le_rfl, Y.res_self, show t.1 = 1 from toOpen_coe _ h, map_one, one_mul]
  have hx : (unitSheaf Y).obj.map t x = (unitSheaf Y).obj.map g (unitOne (φ.base B.pos)) := by
    refine unitValue_injective A₁ ?_
    rw [unitValue_map t h, unitValue_map g le_rfl, show t.1 = 1 from toOpen_coe _ h, mul_one,
      unitValue_unitOne, map_one, one_mul]
    rfl
  have h₁ := tensorProj_incl_map φ.bimodule (unitSheaf Y) t B x y₁
  have h₂ := tensorProj_incl_map φ.bimodule (unitSheaf Y) g B (unitOne (φ.base B.pos)) y₁
  rw [hK, hx, h₂] at h₁
  refine h₁.symm.trans (congrArg (fun w : φ.homTo A₀ B =>
    ((tensorProj φ.bimodule).app (unitSheaf Y)).hom.app B
      (incl (fun A => φ.bimodule.obj (Opposite.op A)) (unitSheaf Y) A₀ B
        (unitOne (φ.base B.pos) ⊗ₜ[ℂ] w))) (Subtype.ext ?_))
  show φ.pullFun g B.pos * y.1 = y.1 * pullValue φ A B.pos x
  rw [φ.pullFun_of_le g le_rfl, Y.res_self, pullValue_of_le φ h, mul_comm]
  rfl

instance isIso_descTensor_unitPairing : IsIso (unitPairing φ).descTensor :=
  (unitPairing φ).isIso_descTensor (unitLift φ) (unitPairing_desc_unitLift φ)
    (tensorProj_incl_eq_unitLift φ)

/-- The bar complex of the structure sheaf is exact away from degree zero. -/
theorem exactAt_bar_unitSheaf {n : ℤ} (hn : n ≠ 0) :
    ((bar φ.bimodule).obj (unitSheaf Y)).ExactAt n :=
  exactAt_bar_of_flat φ (fun U =>
    have := free_tot_unitSheaf (X := Y) (φ.base U)
    inferInstanceAs (Module.Flat (Y.ring (φ.base U)) (Tot (unitSheaf Y) (φ.base U)))) hn

/-- **The derived pullback of the structure sheaf is the structure sheaf.** -/
def derivedPullbackUnitIso :
    (derivedPullback φ).obj ((DerivedCategory.singleFunctor Y.Modules 0).obj (unitSheaf Y)) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (unitSheaf X) :=
  DerivedCategory.objSingleFunctorIso (derivedPullback φ) (derivedSingleIso φ.bimodule)
    (barToTensor φ.bimodule) rfl
    (quasiIso_barToTensor_of_exactAt φ.bimodule fun _ hn => exactAt_bar_unitSheaf φ hn)
    (asIso (unitPairing φ).descTensor)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
