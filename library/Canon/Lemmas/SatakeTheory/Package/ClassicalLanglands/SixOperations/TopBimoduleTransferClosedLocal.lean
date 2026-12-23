import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TopBimoduleTransferClosedChart

/-!
# The transfer bimodule of an immersion near the points of an adapted chart

On a chart adapted to an immersion `f : X ⟶ Y` every section of `D_{X→Y}` is the pullback of
functions followed by an operator of `Y`, and the operators which it kills are the right ideal of
the equations of `X`. Smaller basic charts give both near every point.

## Main results

* `ClassicalLanglands.SixOperations.ImmersionChart.isRightGeneratedBy_pullbackOperator`
* `ClassicalLanglands.SixOperations.ImmersionChart.moduleGerm_pullbackOperator_eq_zero_iff`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands.SixOperations.ImmersionChart

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

open ClassicalLanglands.SixOperations.SheafRightQuotient RelativeBimodule

open ClassicalLanglands.DerivedTensor (moduleGerm)

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  [IsImmersion f.left] {r d : ℕ} (c : ImmersionChart f r d)

/-- The chart on a basic open. -/
def basicOpen (g : Γ(Y.left, c.target)) : ImmersionChart f r d where
  target := Y.left.basicOpen g
  isAffineOpen_target := c.isAffineOpen_target.basicOpen g
  target_le := (Y.left.basicOpen_le g).trans c.target_le
  coord :=
    letI := restrictionAlgebra Y (Y.left.basicOpen_le g)
    haveI := isScalarTower_restriction Y (Y.left.basicOpen_le g)
    haveI : IsLocalization (Submonoid.powers g) Γ(Y.left, Y.left.basicOpen g) :=
      c.isAffineOpen_target.isLocalization_basicOpen g
    c.coord.localization (Submonoid.powers g) Γ(Y.left, Y.left.basicOpen g)
  ker_eq := by
    let := restrictionAlgebra Y (Y.left.basicOpen_le g)
    have := isScalarTower_restriction Y (Y.left.basicOpen_le g)
    have : IsLocalization (Submonoid.powers g) Γ(Y.left, Y.left.basicOpen g) :=
      c.isAffineOpen_target.isLocalization_basicOpen g
    rw [ker_preimageSections_basicOpen f c.isAffineOpen_target c.target_le g, c.ker_eq]
    exact (CoordinateSystem.subspaceIdeal_localization (Submonoid.powers g) c.coord).symm

/-- The pulled back equations of a smaller chart are the restricted ones. -/
theorem pulledEquations_basicOpen (g : Γ(Y.left, c.target)) (l : Fin d) :
    (c.basicOpen g).pulledEquations l =
      resRing (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
        (f.left.preimage_mono (Y.left.basicOpen_le g)) (c.pulledEquations l) := by
  refine Subtype.ext (funext fun z => ?_)
  refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y).obj
    (homOfLE (Y.left.basicOpen_le g)) _ z.2 (c.equations l))
  exact congrArg (germHom (differentialOperatorSheaf Y).obj _ z.2)
    (restrictOperators_mulOn (Y.left.basicOpen_le g) (c.coord.coord (.inr l))).symm

/-- Near each point there is a smaller chart inside given opens. -/
theorem exists_chart_le {W : X.left.Opens} {V : Y.left.Opens} {x : X.left} (hxc : x ∈ c.source)
    (hxW : x ∈ W) (hxV : f.left x ∈ V) :
    ∃ (c' : ImmersionChart f r d) (h : c'.source ≤ c.source), x ∈ c'.source ∧ c'.target ≤ V ∧
      c'.source ≤ W ∧ ∀ l, c'.pulledEquations l =
        resRing (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj) h
          (c.pulledEquations l) :=
  have ⟨g, hxg, hgV, hgW⟩ := c.exists_basicOpen_preimage_le hxc hxW hxV
  ⟨c.basicOpen g, f.left.preimage_mono (Y.left.basicOpen_le g), hxg, hgV, hgW,
    c.pulledEquations_basicOpen g⟩

/-- A section that is near a point a combination of restricted sections, with coefficients on the
right, has its germ in the sum of their right ideals. -/
theorem stalkGerm_unit_mem_iSup {T : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) {U W S : Opens T}
    (a : Fin d → R.obj.obj (op U)) {x : T} (hxU : x ∈ U) {hxW : x ∈ W} (hS : S ≤ W) (hxS : x ∈ S)
    {q : R.obj.obj (op W)} {b t : Fin d → R.obj.obj (op S)} (hq : resRing R hS q = ∑ l, b l * t l)
    {hSU : S ≤ U} (hb : ∀ l, b l = resRing R hSU (a l)) :
    SheafOfModules.stalkGerm (SheafOfModules.unit R) W x hxW q ∈
      ⨆ l : {l : Fin d // l.1 < d}, (stalkSMul R a hxU (SheafOfModules.unit R) l).range := by
  rw [show SheafOfModules.stalkGerm (SheafOfModules.unit R) W x hxW q =
      ∑ l, SheafOfModules.stalkGerm (SheafOfModules.unit R) S x hxS (b l * t l) from
    (TopCat.Presheaf.germ_res_apply (SheafOfModules.unit R).val.presheaf (homOfLE hS) x hxS
      q).symm.trans ((congrArg (SheafOfModules.stalkGerm (SheafOfModules.unit R) S x hxS) hq).trans
        (map_sum (SheafOfModules.stalkGerm (SheafOfModules.unit R) S x hxS) _ Finset.univ))]
  exact AddSubgroup.sum_mem _ fun l _ => AddSubgroup.mem_iSup_of_mem ⟨l, l.2⟩
    ⟨SheafOfModules.stalkGerm (SheafOfModules.unit R) S x hxS (t l),
      (stalkSMul_germ R a hxU (SheafOfModules.unit R) l hSU hxS _).trans
        (congrArg _ (congrArg (· * t l) (hb l).symm))⟩

/-- The image of a sum of products under an additive and multiplicative map. -/
theorem _root_.SatakePackage.apply_eq_sum_mul {A B ι : Type*} [Fintype ι] {_ : AddCommMonoid A}
    {_ : Mul A}
    {p : A} {a s : ι → A} (h : p = ∑ l, a l * s l) {_ : Ring B} (φ : A → B)
    (hadd : ∀ x y, φ (x + y) = φ x + φ y) (hmul : ∀ x y, φ (x * y) = φ x * φ y) :
    φ p = ∑ l, φ (a l) * φ (s l) :=
  have h0 : φ 0 = 0 := by simpa using hadd 0 0
  (congrArg φ h).trans <| (map_sum (AddMonoidHom.mk ⟨φ, h0⟩ hadd) _ _).trans <|
    Finset.sum_congr rfl fun _ _ => hmul _ _

variable [CharZero k]

/-- **Every section of `D_{X→Y}` on the chart is the pullback followed by an operator of `Y`.** -/
theorem exists_rightMul_pullbackOperator_eq (φ : (functionSetting f).operators c.source) :
    ∃ P : differentialOperatorsOn Y c.target, (rightBimodule f).rightMul
      (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl P)
        (pullbackOperator f c.source) = φ := by
  let := pullAlgebra f (le_refl c.source)
  have := pullAlgebra_isScalarTower f (le_refl c.source)
  obtain ⟨n, hn⟩ := exists_isOrderLE_value f c.isAffineOpen_source.isCompact le_rfl φ
  obtain ⟨p, hp⟩ := c.coord.exists_comp_operator_eq Γ(X.left, c.source) c.surjective_preimage
    (n := n) (P := φ.1 ⟨(c.target, c.source), le_rfl, le_rfl⟩)
    (isOrderLE_lmul_iff.1 (IsOrderLE.change id (fun _ => rfl) (fun _ => rfl) hn))
  obtain ⟨P, hP⟩ := exists_evalOperators_eq_operator Y c.isAffineOpen_target c.coord p
  rw [evalOperators_apply] at hP
  refine ⟨P, functionSetting_ext_affine f c.isAffineOpen_target le_rfl (LinearMap.ext fun a => ?_)⟩
  refine (rightMul_toGerms_apply le_rfl P (pullbackOperator f c.source) a).trans ?_
  exact (congrArg (preimageSections f c.target) (LinearMap.congr_fun hP a)).trans
    (LinearMap.congr_fun hp a)

/-- **The operators killed by the pullback lie in the right ideal of the equations.** -/
theorem exists_eq_sum_of_rightMul_pullbackOperator_eq_zero
    (P : differentialOperatorsOn Y c.target)
    (hP : (rightBimodule f).rightMul
      (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl P)
        (pullbackOperator f c.source) = 0) :
    ∃ s : Fin d → differentialOperatorsOn Y c.target,
      P = ∑ l, mulOn Y c.target (c.coord.coord (.inr l)) * s l := by
  classical
  let := pullAlgebra f (le_refl c.source)
  have := pullAlgebra_isScalarTower f (le_refl c.source)
  have hc : IsCompact (c.target : Set Y.left) := c.isAffineOpen_target.isCompact
  obtain ⟨q, hq⟩ := c.coord.mem_differentialOperators_iff.1 (evalOperators Y hc P).2
  have hzero : (IsScalarTower.toAlgHom k Γ(Y.left, c.target) Γ(X.left, c.source)).toLinearMap ∘ₗ
      c.coord.operator q = 0 := by
    rw [hq]
    exact LinearMap.ext fun a =>
      (rightMul_toGerms_apply le_rfl P (pullbackOperator f c.source) a).symm.trans
      (congrArg (fun φ : (functionSetting f).operators c.source =>
        φ.1 ⟨(c.target, c.source), le_rfl, le_rfl⟩ a) hP)
  have hcoeff : ∀ m, q.coeff m ∈ c.coord.subspaceIdeal := fun m =>
    c.ker_eq ▸ (c.coord.comp_operator_eq_zero_iff Γ(X.left, c.source) q).1 hzero m
  choose a ha using fun m => (Submodule.mem_span_range_iff_exists_fun _).1 (hcoeff m)
  choose s hs using fun l => exists_evalOperators_eq_operator Y c.isAffineOpen_target c.coord
    (∑ m ∈ q.support, MvPolynomial.monomial m (a m l))
  have hq' : q = ∑ l, c.coord.coord (.inr l) •
      ∑ m ∈ q.support, MvPolynomial.monomial m (a m l) := by
    conv_lhs => rw [q.as_sum]
    simp only [Finset.smul_sum, MvPolynomial.smul_monomial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_sum, ← ha m]
    simp [mul_comm]
  refine ⟨s, evalOperators_injective Y c.isAffineOpen_target <| Subtype.ext ?_⟩
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, ← hq, hq', map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_mul, MulMemClass.coe_mul, hs l]
  refine LinearMap.ext fun b => ?_
  rw [evalOperators_apply]
  exact congrArg (· * _) (restrictSections_self Y c.target _).symm

/-- **The pullback of functions generates from the right near every point of the chart.** -/
theorem isRightGeneratedBy_pullbackOperator :
    (rightBimodule f).IsRightGeneratedBy (pullbackOperator f c.source) := fun W hW t x hx => by
  obtain ⟨g, hxg, -, hgW⟩ := c.exists_basicOpen_preimage_le (V := ⊤) (hW hx) hx trivial
  obtain ⟨P, hP⟩ := (c.basicOpen g).exists_rightMul_pullbackOperator_eq
    ((rightBimodule f).res (homOfLE hgW) t)
  refine ⟨f.left ⁻¹ᵁ Y.left.basicOpen g, hgW, hxg,
    toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl P, ?_⟩
  rw [res_pullbackOperator]
  exact hP

omit [CharZero k] [IsImmersion f.left] in
/-- An equation kills the pullback of functions. -/
theorem rightMul_mulOn_pullbackOperator_eq_zero {V : Y.left.Opens} (hV : IsAffineOpen V)
    {a : Γ(Y.left, V)} (ha : preimageSections f V a = 0) :
    (rightBimodule f).rightMul
      (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) le_rfl (mulOn Y V a))
        (pullbackOperator f (f.left ⁻¹ᵁ V)) = 0 := by
  refine functionSetting_eq_zero_of_affine f hV le_rfl _
    (LinearMap.ext fun (b : Γ(Y.left, V)) => ?_)
  refine (rightMul_toGerms_apply le_rfl (mulOn Y V a) (pullbackOperator f _) b).trans ?_
  refine (congrArg (fun z => preimageSections f V (z * b)) (restrictSections_self Y V a)).trans ?_
  exact (map_mul (preimageSections f V) a b).trans
    ((congrArg (· * preimageSections f V b) ha).trans (zero_mul _))

omit [CharZero k] in
/-- The pulled back equations kill the pullback of functions. -/
theorem rightMul_pulledEquations (l : Fin d) :
    (rightBimodule f).rightMul (c.pulledEquations l) (pullbackOperator f c.source) = 0 :=
  rightMul_mulOn_pullbackOperator_eq_zero c.isAffineOpen_target
    (RingHom.mem_ker.1 (c.ker_eq ▸ Ideal.subset_span ⟨l, rfl⟩))

/-- **The germs of the annihilator of the pullback are the right ideal of the equations.** -/
theorem moduleGerm_pullbackOperator_eq_zero_iff {W : X.left.Opens} (hW : W ≤ c.source)
    (q : (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj (op W))
    {x : X.left} (hx : x ∈ W) :
    moduleGerm (rightBimodule f).carrier W x hx ((rightBimodule f).rightMul q
        ((rightBimodule f).res (homOfLE hW) (pullbackOperator f c.source))) = 0 ↔
      SheafOfModules.stalkGerm
          (SheafOfModules.unit (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
          W x hx q ∈
        ⨆ l : {l : Fin d // l.1 < d},
          (stalkSMul (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
            c.pulledEquations (hW hx) (SheafOfModules.unit
              (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)) l).range := by
  refine ⟨fun h0 => ?_, moduleGerm_rightMul_eq_zero_of_mem c.rightMul_pulledEquations hW hx q⟩
  obtain ⟨O, hxO, i, j, he⟩ := TopCat.Presheaf.germ_eq (rightBimodule f).carrier.presheaf x hx hx
    _ 0 (h0.trans (map_zero (moduleGerm (rightBimodule f).carrier W x hx)).symm)
  obtain ⟨W₁, V, P, hxW₁, hW₁, hV, hq⟩ := q.2 x hx
  obtain ⟨c', hc, hxc, hcV, hcO, hl⟩ :=
    c.exists_chart_le (W := O ⊓ W₁) (hW hx) ⟨hxO, hxW₁⟩ (hV hxW₁)
  have hcW : c'.source ≤ W := (hcO.trans inf_le_right).trans hW₁
  have hq' : resRing (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj) hcW q =
      toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) (le_refl c'.source)
        (restrictOperators Y hcV P) :=
    Subtype.ext (funext fun z => (hq z.1 (hcO z.2).2).trans
      (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y).obj (homOfLE hcV)
        (f.left.base z.1) z.2 P).symm)
  have h1 : (rightBimodule f).rightMul
      (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) (le_refl c'.source)
        (restrictOperators Y hcV P)) (pullbackOperator f c'.source) = 0 := by
    rw [← hq']
    have e := congrArg ((rightBimodule f).res (homOfLE (hcO.trans inf_le_left)))
      (he.trans (map_zero _))
    refine Eq.trans ?_ (e.trans (map_zero _))
    change _ = (rightBimodule f).res (homOfLE (hcO.trans inf_le_left : c'.source ≤ O))
      ((rightBimodule f).res i _)
    rw [← (rightBimodule f).res_comp, show homOfLE (hcO.trans inf_le_left : c'.source ≤ O) ≫ i =
      homOfLE hcW from Subsingleton.elim _ _, (rightBimodule f).res_rightMul hcW]
    exact congrArg ((rightBimodule f).rightMul (resRing _ hcW q))
      ((congrArg ((rightBimodule f).res (homOfLE hcW)) (res_pullbackOperator hW)).trans
        (res_pullbackOperator hcW)).symm
  obtain ⟨s, hs⟩ := c'.exists_eq_sum_of_rightMul_pullbackOperator_eq_zero _ h1
  have hsum := hq'.trans (apply_eq_sum_mul hs
    (toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y).obj) (le_refl c'.source))
    (fun _ _ => RingHom.map_add _ _ _) fun _ _ => RingHom.map_mul _ _ _)
  exact stalkGerm_unit_mem_iSup _ c.pulledEquations (hW hx) hcW hxc hsum hl

end SatakePackage.ClassicalLanglands.SixOperations.ImmersionChart

end
