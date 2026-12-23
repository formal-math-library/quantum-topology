import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.PairRing

/-!
# Differential operators from inverse images of top forms to functions

For a morphism `f : X ⟶ Y` of smooth schemes the differential operators `f⁻¹ω_Y → O_X` are a
sheaf of left `D_X`-modules, by composition after, with a commuting action of `f⁻¹D_Y`, by
composition before with transposes. So they are a module over the tensor product of the two rings.

## Main definitions

* `ClassicalLanglands.formToFunctionSetting`: the setting of these operators.
* `ClassicalLanglands.mixedTarget`: their sheaf of left `D_X`-modules.
* `ClassicalLanglands.mixedTargetAction`: the action of `f⁻¹D_Y`.
* `ClassicalLanglands.mixedTargetPair`: the module over the tensor product.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

namespace OperatorSetting

open _root_.ClassicalLanglands.OperatorSetting

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k] (S : OperatorSetting f k)
  {U : Opens X} {V V' : Opens Y} (h : U ≤ (Opens.map f).obj V)
  {P P' P'' : ∀ W : {W : Opens Y // W ≤ V}, Module.End k (S.M W.1)}
  {Q : ∀ W : {W : Opens Y // W ≤ V'}, Module.End k (S.M W.1)}
  {hres : ∀ {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') (m : S.M V),
      S.resM h' (S.resM h m) = S.resM (h'.trans h) m}
  {hres' : ∀ {U : Opens X} (n : S.N U), S.resN le_rfl n = n} {hP hb hP' hb' hP'' hb'' hQ hbQ}

/-- Operators commute with restriction if they do as linear maps. -/
theorem natural_of_comp (e : ∀ (W W' : {W : Opens Y // W ≤ V}) (h : W'.1 ≤ W.1),
      S.resM h ∘ₗ P W = P W' ∘ₗ S.resM h) (W W' : {W : Opens Y // W ≤ V}) (h : W'.1 ≤ W.1)
    (m : S.M W.1) : S.resM h (P W m) = P W' (S.resM h m) :=
  LinearMap.congr_fun (e W W' h) m

/-- Composing with a product of operators. -/
theorem precompose_comp (e : ∀ W m, P'' W m = P' W (P W m)) (φ : S.operators U) :
    S.precompose h P'' hP'' hb'' hres hres' φ =
      S.precompose h P hP hb hres hres' (S.precompose h P' hP' hb' hres hres' φ) := by
  refine operators_ext fun p m => ?_
  refine (congrArg (φ.1 (shrink h p))
    (e ⟨p.1.1 ⊓ V, inf_le_right⟩ (S.resM inf_le_left m))).trans ?_
  refine (apply_shrink φ h (shrink h p) _ hres').symm.trans ?_
  exact congrArg (φ.1 (shrink h (shrink h p)))
    (hP' ⟨p.1.1 ⊓ V, inf_le_right⟩ ⟨p.1.1 ⊓ V ⊓ V, inf_le_right⟩ inf_le_left _)

/-- Composing with an operator and with its restriction. -/
theorem precompose_restrict (hV : V' ≤ V) (h' : U ≤ (Opens.map f).obj V')
    (e : ∀ W m, Q W m = P ⟨W.1, W.2.trans hV⟩ m) (φ : S.operators U) :
    S.precompose h' Q hQ hbQ hres hres' φ = S.precompose h P hP hb hres hres' φ := by
  refine operators_ext fun p m => ?_
  refine Eq.trans ?_ ((hres' _).symm.trans (φ.2.1 (shrink h p) (shrink h' p)
    (inf_le_inf_left _ hV) le_rfl (P ⟨p.1.1 ⊓ V, inf_le_right⟩ (S.resM inf_le_left m)))).symm
  refine congrArg (φ.1 (shrink h' p))
    ((e ⟨p.1.1 ⊓ V', inf_le_right⟩ (S.resM inf_le_left m)).trans ?_)
  exact (congrArg (P ⟨p.1.1 ⊓ V', inf_le_right.trans hV⟩)
    (hres inf_le_left (inf_le_inf_left _ hV) m).symm).trans
      (hP ⟨p.1.1 ⊓ V, inf_le_right⟩ ⟨p.1.1 ⊓ V', inf_le_right.trans hV⟩
        (inf_le_inf_left _ hV) (S.resM inf_le_left m)).symm

/-- Composing with a constant. -/
theorem precompose_smul_apply (c : k) (e : ∀ W m, P W m = c • m) (φ : S.operators U)
    (p : OperatorIndex f U) (m : S.M p.1.1) :
    (S.precompose h P hP hb hres hres' φ).1 p m = c • φ.1 p m :=
  (congrArg (φ.1 (shrink h p)) (e ⟨p.1.1 ⊓ V, inf_le_right⟩ (S.resM inf_le_left m))).trans
    (((φ.1 (shrink h p)).map_smul c _).trans (congrArg (c • ·) (apply_shrink φ h p m hres')))

/-- Composing with the operators given by the sections of a presheaf of rings. -/
def precomposeAction (hS : S.presheaf.IsSheaf) (R : TopCat.Presheaf RingCat.{u} Y)
    (τ : ∀ V : Opens Y, R.obj (op V) → ∀ W : {W : Opens Y // W ≤ V}, Module.End k (S.M W.1))
    (hτ : ∀ V r (W W' : {W : Opens Y // W ≤ V}) (h : W'.1 ≤ W.1),
      S.resM h ∘ₗ τ V r W = τ V r W' ∘ₗ S.resM h)
    (hb : ∀ V r, ∀ y ∈ V, ∃ W : Opens Y, y ∈ W ∧ ∃ n, ∀ V' : {W : Opens Y // W ≤ V}, V'.1 ≤ W →
      IsOrderLE (S.qM V'.1) (S.qM V'.1) n (τ V r V'))
    (hres : ∀ {V V' V'' : Opens Y} (h : V' ≤ V) (h' : V'' ≤ V') (m : S.M V),
      S.resM h' (S.resM h m) = S.resM (h'.trans h) m)
    (hres' : ∀ {U : Opens X} (n : S.N U), S.resN le_rfl n = n)
    (h₁ : ∀ V W, τ V 1 W = 1) (h₀ : ∀ V W, τ V 0 W = 0)
    (hmul : ∀ V r r' W, τ V (r * r') W = τ V r' W * τ V r W)
    (hadd : ∀ V r r' W, τ V (r + r') W = τ V r W + τ V r' W)
    (hmap : ∀ V V' (i : V' ⟶ V) r W, τ V' (R.map i.op r) W = τ V r ⟨W.1, W.2.trans i.le⟩) :
    RelativeAction f R where
  carrier := S.presheaf
  isSheaf := hS
  act {U V} h :=
    { toFun := fun r => S.precompose h (τ V r) (S.natural_of_comp (hτ V r)) (hb V r) hres hres'
      map_one' := DFunLike.ext _ _ fun φ => operators_ext fun p m => (congrArg (φ.1 (shrink h p))
        (LinearMap.congr_fun (h₁ V ⟨p.1.1 ⊓ V, inf_le_right⟩) (S.resM inf_le_left m))).trans
          (apply_shrink φ h p m hres')
      map_mul' := fun r r' => DFunLike.ext _ _ fun φ =>
        S.precompose_comp h (hP := S.natural_of_comp (hτ V r)) (hb := hb V r)
          (fun W m => LinearMap.congr_fun (hmul V r r' W) m) φ
      map_zero' := DFunLike.ext _ _ fun φ => operators_ext fun p m => (congrArg (φ.1 (shrink h p))
        (LinearMap.congr_fun (h₀ V ⟨p.1.1 ⊓ V, inf_le_right⟩) (S.resM inf_le_left m))).trans
          (φ.1 (shrink h p)).map_zero
      map_add' := fun r r' => DFunLike.ext _ _ fun φ => operators_ext fun p m =>
        (congrArg (φ.1 (shrink h p)) (LinearMap.congr_fun
          (hadd V r r' ⟨p.1.1 ⊓ V, inf_le_right⟩) (S.resM inf_le_left m))).trans
            ((φ.1 (shrink h p)).map_add _ _) }
  act_res i h r φ := rfl
  act_map {U V V'} i h r φ := S.precompose_restrict _ (hP := S.natural_of_comp (hτ V r))
      (hb := hb V r)
    (hQ := S.natural_of_comp (hτ V' _)) (hbQ := hb V' _) (hres := hres) (hres' := hres') i.le h
    (fun W m => LinearMap.congr_fun (hmap V V' i r W) m) φ

/-- A constant acts as a constant. -/
theorem precomposeAction_act_apply {hS : S.presheaf.IsSheaf} {R : TopCat.Presheaf RingCat.{u} Y}
    {τ : ∀ V : Opens Y, R.obj (op V) → ∀ W : {W : Opens Y // W ≤ V}, Module.End k (S.M W.1)}
    {hτ hb h₁ h₀ hmul hadd hmap} (r : R.obj (op V)) (c : k) (e : ∀ W, τ V r W = c • 1)
    (φ : S.operators U) (p : OperatorIndex f U) (m : S.M p.1.1) :
    (((S.precomposeAction hS R τ hτ hb hres hres' h₁ h₀ hmul hadd hmap).act h r φ :
      S.operators U)).1 p m = c • φ.1 p m :=
  S.precompose_smul_apply h (hP := S.natural_of_comp (hτ V r)) (hb := hb V r) (hres := hres)
    (hres' := hres') c (fun W m => LinearMap.congr_fun (e W) m) φ p m

end OperatorSetting

attribute [local instance] sectionsAlgebra

section Setting

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- Top forms to functions along a morphism. -/
def formToFunctionSetting : OperatorSetting f.left.base k where
  A V := Γ(Y.left, V)
  M V := TopForm Y V
  N U := Γ(X.left, U)
  qM V := formMulHom Y V
  qN h := (mulHom X _).comp (pullbackSections f h)
  resA h := restrictSections Y h
  resM h := restrictFormLinear Y h
  resN h := (restrictSections X h).toLinearMap
  resM_smul h a m := TopForm.restrict_smul h a m
  qN_res h hV a := congrArg (mulHom X _) (pullbackSections_restrict f h hV a)
  resN_smul h hU a n := (map_mul (restrictSections X hU) _ n).trans
    (congrArg (· * _) (restrict_pullbackSections f h hU a))
  resA_id a := restrictSections_self Y _ a
  resA_res h h' a := restrictSections_restrictSections Y h h' a
  resM_id _ := rfl
  resM_res _ _ _ := rfl
  resN_id n := restrictSections_self X _ n
  resN_res h h' n := restrictSections_restrictSections X h h' n

/-- An operator of `X` composed with an operator `f⁻¹ω → O`. -/
def mixedPostcompose {U : X.left.Opens} (Q : differentialOperatorsOn X U) :
    (formToFunctionSetting f).operators U →+ (formToFunctionSetting f).operators U :=
  (formToFunctionSetting f).postcompose (fun V => Q.1 V) (fun V V' h s => Q.2.1 V V' h s)
    fun x hx => by
      obtain ⟨W, hW, n, hn⟩ := exists_order_operator Q x hx
      exact ⟨W, hW, n, fun p hp => IsOrderLE.change (pullbackSections f p.2.2) (fun _ => rfl)
        (fun _ => rfl) (hn ⟨p.1.2, p.2.1⟩ hp)⟩

/-- The left action of the operators of `X`. -/
def mixedLeftAction (U : X.left.Opens) :
    differentialOperatorsOn X U →+* AddMonoid.End ((formToFunctionSetting f).operators U) where
  toFun Q := mixedPostcompose f Q
  map_one' := DFunLike.ext _ _ fun _ => OperatorSetting.operators_ext fun _ _ => rfl
  map_mul' _ _ := DFunLike.ext _ _ fun _ => OperatorSetting.operators_ext fun _ _ => rfl
  map_zero' := DFunLike.ext _ _ fun _ => OperatorSetting.operators_ext fun _ _ => rfl
  map_add' _ _ := DFunLike.ext _ _ fun _ => OperatorSetting.operators_ext fun _ _ => rfl

/-- The operators `f⁻¹ω → O` are modules over the operators of `X`. -/
@[implicit_reducible]
def mixedModule (U : (Opens X.left.toTopCat)ᵒᵖ) :
    Module ((differentialOperatorSheaf X).obj.obj U) ((formToFunctionSetting f).presheaf.obj U) :=
  Module.compHom ((formToFunctionSetting f).operators U.unop) (mixedLeftAction f U.unop)

theorem isSheaf_formToFunction : (formToFunctionSetting f).presheaf.IsSheaf :=
  (formToFunctionSetting f).isSheaf
    (fun {U _} T hT hcov x hx => by
      let sf : ∀ i, Γ(X.left, T i) := x
      exact X.left.sheaf.existsUnique_gluing' T U (fun i => homOfLE (hT i)) hcov sf hx)
    (fun h h' n => restrictSections_restrictSections X h h' n) (fun _ => rfl)

/-- The operators `f⁻¹ω → O`, a sheaf of left modules over the operators of `X`. -/
def mixedTarget : SheafOfModules.{u} (differentialOperatorSheaf X) where
  val := @PresheafOfModules.ofPresheaf _ _ (differentialOperatorSheaf X).obj
    (formToFunctionSetting f).presheaf (mixedModule f)
    fun _ _ _ _ _ => OperatorSetting.operators_ext fun _ _ => rfl
  isSheaf := isSheaf_formToFunction f

end Setting

section Action

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] (f : X ⟶ Y)

/-- The transposed operator on the forms over a smaller open. -/
def transposeFamily {V : Y.left.Opens} (P : differentialOperatorsOn Y V)
    (W : {W : Y.left.Opens // W ≤ V}) : Module.End k (TopForm Y W.1) :=
  (transpose Y V P).unop.1 W

theorem transposeFamily_algebraMap {V : Y.left.Opens} (c : k) (W : {W : Y.left.Opens // W ≤ V}) :
    transposeFamily (algebraMap k (differentialOperatorsOn Y V) c) W = c • 1 := by
  rw [transposeFamily, AlgHom.commutes]
  rfl

/-- Transposed operators commute with restriction. -/
theorem restrictFormLinear_comp_transposeFamily {V : Y.left.Opens} (P : differentialOperatorsOn Y V)
    (W W' : {W : Y.left.Opens // W ≤ V}) (h : W'.1 ≤ W.1) :
    restrictFormLinear Y h ∘ₗ transposeFamily P W = transposeFamily P W' ∘ₗ restrictFormLinear Y
        h :=
  LinearMap.ext fun η => (transpose Y V P).unop.2 W W' h η

/-- An operator `f⁻¹ω → O` composed with the transpose of an operator of `Y`. -/
def mixedPrecompose {U : X.left.Opens} {V₀ : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V₀)
    (P : differentialOperatorsOn Y V₀) :
    (formToFunctionSetting f).operators U →+ (formToFunctionSetting f).operators U :=
  (formToFunctionSetting f).precompose h (transposeFamily P)
    ((formToFunctionSetting f).natural_of_comp (restrictFormLinear_comp_transposeFamily P))
    (exists_order_transpose P) (fun _ _ _ => rfl) (fun n => restrictSections_self X _ n)

/-- The action of the operators of `Y` on the operators `f⁻¹ω → O`, through the transpose. -/
def mixedRelativeAction : RelativeAction f.left.base (differentialOperatorSheaf Y).obj :=
  (formToFunctionSetting f).precomposeAction (isSheaf_formToFunction f)
    (differentialOperatorSheaf Y).obj (fun V => transposeFamily (V := V))
    (fun V P => restrictFormLinear_comp_transposeFamily (V := V) P)
    (fun V P => exists_order_transpose (U := V) P)
    (fun _ _ _ => rfl) (fun n => restrictSections_self X _ n) (fun _ => transpose_apply_one)
    (fun _ => transpose_apply_zero) (fun _ P P' W => transpose_apply_mul W P P')
    (fun _ P P' W => transpose_apply_add W P P')
    fun _ _ i P W => transpose_restrict_apply i.le P W

/-- A constant acts as a constant. -/
theorem mixedRelativeAction_constant {U : X.left.Opens} {V : Y.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (c : k) (φ : (formToFunctionSetting f).operators U) (p : OperatorIndex f.left.base U)
    (η : TopForm Y p.1.1) :
    ((mixedRelativeAction f).act h (algebraMap k (differentialOperatorsOn Y V) c) φ :
      (formToFunctionSetting f).operators U).1 p η = c • φ.1 p η :=
  (formToFunctionSetting f).precomposeAction_act_apply h (hres := fun _ _ _ => rfl)
    (hres' := fun n => restrictSections_self X _ n) (R := (differentialOperatorSheaf Y).obj)
    (τ := fun V => transposeFamily (V := V)) _ c (transposeFamily_algebraMap c) φ p η

theorem mixedPrecompose_map {U : X.left.Opens} {V V' : Y.left.Opens} (hV : V' ≤ V)
    (h : U ≤ f.left ⁻¹ᵁ V') (P : differentialOperatorsOn Y V)
    (φ : (formToFunctionSetting f).operators U) :
    mixedPrecompose f h (restrictOperators Y hV P) φ =
      mixedPrecompose f (h.trans ((Opens.map f.left.base).map (homOfLE hV)).le) P φ :=
  (mixedRelativeAction f).act_map (homOfLE hV) h P φ

theorem mixedRelativeAction_smul_comm {U : X.left.Opens}
    (s : germSubring f.left.base (differentialOperatorSheaf Y).obj U)
    (Q : differentialOperatorsOn X U) (φ : (formToFunctionSetting f).operators U) :
    (mixedRelativeAction f).smul s (mixedPostcompose f Q φ) =
      mixedPostcompose f Q ((mixedRelativeAction f).smul s φ) := by
  refine (mixedRelativeAction f).ext_nhds fun x hx => ?_
  obtain ⟨W, V₀, r, hxW, hr⟩ := s.2 x hx
  refine ⟨W, homOfLE hr.1, hxW, ?_⟩
  have hres : ∀ ψ : (formToFunctionSetting f).operators U,
      (mixedRelativeAction f).carrier.map (homOfLE hr.1).op (mixedPostcompose f Q ψ) =
        mixedPostcompose f (restrictOperators X hr.1 Q)
          ((mixedRelativeAction f).carrier.map (homOfLE hr.1).op ψ) :=
    fun ψ => OperatorSetting.operators_ext fun _ _ => rfl
  refine ((mixedRelativeAction f).res_smul s _ r _ hr.2.1 hr).trans ?_
  refine (congrArg ((mixedRelativeAction f).act hr.2.1 r) (hres φ)).trans ?_
  refine Eq.trans ?_ (hres ((mixedRelativeAction f).smul s φ)).symm
  refine Eq.trans ?_ (congrArg (mixedPostcompose f (restrictOperators X hr.1 Q))
    ((mixedRelativeAction f).res_smul s φ r _ hr.2.1 hr)).symm
  exact OperatorSetting.operators_ext fun _ _ => rfl

/-- The action of `f⁻¹D_Y` on the operators `f⁻¹ω → O`, commuting with that of `D_X`. -/
def mixedTargetAction :
    CommutingAction (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
      (mixedTarget f) where
  act U :=
    { toFun := fun s =>
        { toFun := fun φ => (mixedRelativeAction f).smul s φ
          map_add' := fun φ ψ => map_add ((mixedRelativeAction f).germAct U s) φ ψ
          map_smul' := fun Q φ => mixedRelativeAction_smul_comm f s Q φ }
      map_one' := LinearMap.ext fun φ =>
        DFunLike.congr_fun (map_one ((mixedRelativeAction f).germAct U)) φ
      map_mul' := fun s t => LinearMap.ext fun φ =>
        DFunLike.congr_fun (map_mul ((mixedRelativeAction f).germAct U) s t) φ
      map_zero' := LinearMap.ext fun φ =>
        DFunLike.congr_fun (map_zero ((mixedRelativeAction f).germAct U)) φ
      map_add' := fun s t => LinearMap.ext fun φ =>
        DFunLike.congr_fun (map_add ((mixedRelativeAction f).germAct U) s t) φ }
  map_act i s φ :=
    (mixedRelativeAction f).toPresheafOfModules.map_smul (homOfLE i).op s φ

/-- A constant of `Y` acts as the same constant of `X`. -/
theorem mixedTargetAction_hasConstants :
    (mixedTargetAction f).HasConstants (operatorConstants X).toRingHom
      ((operatorConstants Y).pullback f.left.base).toRingHom := fun U c φ => by
  refine ((mixedRelativeAction f).smul_toGerms (V := ⊤) (fun _ _ => trivial)
    (algebraMap k (differentialOperatorsOn Y ⊤) c) φ).trans ?_
  exact OperatorSetting.operators_ext fun p η => mixedRelativeAction_constant f _ c φ p η

/-- The operators `f⁻¹ω → O` as a module over the tensor product of `D_X` and `f⁻¹D_Y`. -/
def mixedTargetPair : SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback f.left.base)) :=
  (isTensorPair_pairPresheaf (operatorConstants X)
    ((operatorConstants Y).pullback f.left.base)).liftModule (mixedTargetAction f)
      (mixedTargetAction_hasConstants f) (toPairSheaf _ _)

end Action

end SatakePackage.ClassicalLanglands

end
