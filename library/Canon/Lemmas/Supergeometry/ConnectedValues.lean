/-
Field theories of dimension 0|1 and their values on connected families.
-/
import Canon.Lemmas.Supergeometry.ConnectedBordisms
import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Lemmas.Supergeometry.TensorFrames
import Canon.Lemmas.Supergeometry.TheoryScalars
import Canon.Lemmas.Supergeometry.TwistFunctionals
import Mathlib.CategoryTheory.Iso

/-!
# Field theories from their values on connected families

A field theory of dimension `0|1` is determined by its values on the connected families
`S × ℝ^{0|1} → X`.  These are functions on `S`, natural in `S`, that an isometry of the odd line
multiplies by a power of its sign, and every such assignment comes from a field theory: on a family
a section of the twist acts, in a frame, by its coefficient times the ordered product of the values
on the components.

## Main definitions

* `Supermanifold.EuclideanFieldTheory.ofConnected`: the theory with given values on these families.

## Main results

* `Supermanifold.EuclideanFieldTheory.onPath_comp`, `onPath_reparam`, `parity_onPath`: the laws.
* `Supermanifold.EuclideanFieldTheory.scalar_eq_of_onPath`: these values determine the theory.
-/

open TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry ThetaPair)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S S' T T' : Supermanifold.{u}} {n : ℤ}

namespace EuclideanFieldTheory

open EuclideanBordism

theorem onPath_comp_reparam (Φ : EuclideanFieldTheory n I X) (P : OddPath I X S)
    (f : Supermanifold.Hom T S) (g : OddIsometry (T.functions ⊤)) :
    Φ.onPath ((P.comp f).reparam g) = g.sign ^ n.natAbs * f.onGlobal (Φ.onPath P) := by
  let x := OddFamily.frameSection (single P).isProperMap n (singleFrame P) rfl
  have h := Φ.pullTo_scalar (B := single P) (P := fun _ => (P.comp f).reparam g) (lineFrame P f g)
    (fun _ => rfl) le_rfl x
  have hx : (OddFamily.twistEquiv n _ (single P).isProperMap ⊤ x).coeff (lineFrame P f g) =
      g.sign ^ n.natAbs := by
    refine (OddFamily.TwistSection.coeff_change _ (singleFrame P) (lineFrame P f g) f 1
      (fun _ => OddFamily.lineIsometry f g) rfl fun _ => rfl).trans ?_
    refine (congrArg (fun a => _ * f.onGlobal a) (OddFamily.coeff_frameSection _ n _ rfl)).trans ?_
    rw [OddFamily.multiplier_one, OddFamily.sign_lineIsometry]
    exact (congrArg (_ * ·) (map_one f.onGlobal.toAlgHom)).trans (mul_one _)
  have h' : f.onGlobal (Φ.onPath P) = g.sign ^ n.natAbs * Φ.onPath ((P.comp f).reparam g) :=
    (congrArg f.onGlobal (Φ.scalar_single P)).symm.trans
      (h.trans (congrArg₂ (· * ·) hx List.prod_singleton))
  rw [h', ← mul_assoc, ← (Commute.refl g.sign).mul_pow, g.sign_mul_sign, one_pow, one_mul]

/-- The values are natural in the parameters. -/
theorem onPath_comp (Φ : EuclideanFieldTheory n I X) (P : OddPath I X S)
    (f : Supermanifold.Hom T S) : Φ.onPath (P.comp f) = f.onGlobal (Φ.onPath P) := by
  have h := Φ.onPath_comp_reparam P f 1
  rwa [OddPath.reparam_one, OddIsometry.sign_one, one_pow, one_mul] at h

/-- An isometry of the odd line multiplies the values by a power of its sign. -/
theorem onPath_reparam (Φ : EuclideanFieldTheory n I X) (P : OddPath I X S)
    (g : OddIsometry (S.functions ⊤)) : Φ.onPath (P.reparam g) = g.sign ^ n.natAbs * Φ.onPath P :=
  (Φ.onPath_comp_reparam P (.id S) g).trans (congrArg (_ * ·) (S.restrict_refl _ _))

end EuclideanFieldTheory

section OfConnected

variable {v : ∀ {S : Supermanifold.{u}}, OddPath I X S → S.functions ⊤}

omit v in
theorem neg_one_zpow_smul {A : SuperCommAlgebra.{u}} (n : ℤ) (a : A) :
    ((-1 : ℝ) ^ n) • a = (-1) ^ n.natAbs * a := by
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_one_zpow, (Int.natAbs_even.2 hn).neg_one_pow, one_mul, one_smul]
  · rw [hn.neg_one_zpow, (Int.natAbs_odd.2 hn).neg_one_pow, neg_one_mul, neg_one_smul]

/-- The parity involution of the parameters is a reflection of the odd line, so the values on
connected families have the parity of the degree. -/
theorem parity_of_reparam
    (hc : ∀ {S T : Supermanifold.{u}} (P : OddPath I X S) (f : Supermanifold.Hom T S),
      v (P.comp f) = f.onGlobal (v P))
    (hr : ∀ {S : Supermanifold.{u}} (P : OddPath I X S) (g : OddIsometry (S.functions ⊤)),
      v (P.reparam g) = g.sign ^ n.natAbs * v P) (P : OddPath I X S) :
    (S.functions ⊤).parity (v P) = ((-1 : ℝ) ^ n) • v P := by
  have h := hc P (parityHom S)
  rw [P.comp_parityHom, hr] at h
  exact ((S.restrict_refl _ _).symm.trans h.symm).trans (neg_one_zpow_smul n _).symm

/-- The section of the twist on a bordism that in a frame is the ordered product over the components
of given values on connected families. -/
def EuclideanBordism.componentProduct (n : ℤ)
    (v : ∀ {S : Supermanifold.{u}}, OddPath I X S → S.functions ⊤)
    (hc : ∀ {S T : Supermanifold.{u}} (P : OddPath I X S) (f : Supermanifold.Hom T S),
      v (P.comp f) = f.onGlobal (v P))
    (hr : ∀ {S : Supermanifold.{u}} (P : OddPath I X S) (g : OddIsometry (S.functions ⊤)),
      v (P.reparam g) = g.sign ^ n.natAbs * v P) (B : EuclideanBordism I X S) :
    B.TwistSection n where
  coeff φ _ := (List.ofFn fun i => v (B.path φ i)).prod
  coeff_change {T T' k} φ φ' f σ e _ h _ _ := by
    choose g hg using fun i => OddFamily.exists_eq_lineIsometry (e i)
    obtain rfl : e = fun i => OddFamily.lineIsometry f (g i) := funext hg
    have hx (i : Fin k) : v (B.path φ' i) =
        (g i).sign ^ n.natAbs * f.onGlobal (v (B.path φ (σ i))) := by
      have hp : B.path φ' i = ((B.path φ (σ i)).comp f).reparam (g i) :=
        congrArg (fun k => (B.toTarget.comp k).toOddPath) (h i)
      rw [hp, hr, hc]
    refine (SuperCommAlgebra.prod_ofFn_twist σ g
      (y := fun i => f.onGlobal (v (B.path φ i))) (fun i => ?_) hx).trans ?_
    · rw [← hc, parity_of_reparam hc hr]
    · rw [OddFamily.multiplier_lineIsometry]
      refine congrArg (_ * ·) ((congrArg List.prod ?_).trans
        (map_list_prod f.onGlobal.toAlgHom _).symm)
      rw [List.map_ofFn]
      rfl

variable (hc : ∀ {S T : Supermanifold.{u}} (P : OddPath I X S) (f : Supermanifold.Hom T S),
    v (P.comp f) = f.onGlobal (v P))
  (hr : ∀ {S : Supermanifold.{u}} (P : OddPath I X S) (g : OddIsometry (S.functions ⊤)),
    v (P.reparam g) = g.sign ^ n.natAbs * v P)

theorem EuclideanBordism.parity_componentProduct (B : EuclideanBordism I X S) :
    (B.componentProduct n v hc hr).parity = B.componentProduct n v hc hr :=
  OddFamily.TwistSection.ext fun {T k} φ _ => by
    have h : (T.functions ⊤).parity (List.ofFn fun i => v (B.path φ i)).prod =
        (-1) ^ (n.natAbs * k) * (List.ofFn fun i => v (B.path φ i)).prod := by
      rw [map_list_prod, List.map_ofFn]
      refine (congrArg (fun l : Fin k → T.functions ⊤ => (List.ofFn l).prod) (funext fun i =>
        (parity_of_reparam hc hr _).trans (neg_one_zpow_smul n _))).trans ?_
      rw [SuperCommAlgebra.prod_ofFn_mul_of_commute _ _ fun _ z =>
        (Commute.neg_one_left z).pow_left _, List.ofFn_const, List.prod_replicate, pow_mul]
    refine (congrArg (_ * ·) h).trans ?_
    rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    rfl

/-- The section is natural in the bordism. -/
theorem EuclideanBordism.coeff_componentProduct {f : Supermanifold.Hom S' S}
    {B' : EuclideanBordism I X S'} {B : EuclideanBordism I X S} (h : EuclideanBordism.Hom f B' B)
    {k : ℕ} {φ' : B'.Frame T k} {φ : B.Frame T k} (hφ : φ'.IsImage h.toIsometry (fun i => i) φ) :
    (B'.componentProduct n v hc hr).coeff φ' = (B.componentProduct n v hc hr).coeff φ :=
  congrArg List.prod (congrArg List.ofFn (funext fun i => congrArg v <|
    (congrArg (fun F : SheafMap I X _ => (F.comp (φ'.map i).map).toOddPath)
      h.toTarget_comp).symm.trans
        (congrArg (fun k => (B.toTarget.comp k).toOddPath) (hφ.2 i)).symm))

/-- On a disjoint union it is the product of the sections on the parts. -/
theorem EuclideanBordism.coeff_componentProduct_union {B₁ B₂ B : EuclideanBordism I X S}
    (w : EuclideanBordism.Union B₁ B₂ B) {k₁ k₂ : ℕ} {φ₁ : B₁.Frame T k₁} {φ₂ : B₂.Frame T k₂}
    {φ : B.Frame T (k₁ + k₂)} (h₁ : φ₁.IsImage w.left (Fin.castAdd k₂) φ)
    (h₂ : φ₂.IsImage w.right (Fin.natAdd k₁) φ) : (B.componentProduct n v hc hr).coeff φ =
      (B₁.componentProduct n v hc hr).coeff φ₁ * (B₂.componentProduct n v hc hr).coeff φ₂ := by
  refine (congrArg List.prod List.ofFn_add).trans (List.prod_append.trans (congrArg₂ (· * ·)
    (congrArg List.prod (congrArg List.ofFn (funext fun i => congrArg v ?_)))
    (congrArg List.prod (congrArg List.ofFn (funext fun i => congrArg v ?_)))))
  · exact (congrArg (fun k => (B.toTarget.comp k).toOddPath) (h₁.2 i)).trans
      (congrArg (fun F : SheafMap I X _ => (F.comp (φ₁.map i).map).toOddPath) w.isUnion.2.1)
  · exact (congrArg (fun k => (B.toTarget.comp k).toOddPath) (h₂.2 i)).trans
      (congrArg (fun F : SheafMap I X _ => (F.comp (φ₂.map i).map).toOddPath) w.isUnion.2.2)

/-- The field theory of degree `n` with given values on connected families, which are natural and
which an isometry of the odd line multiplies by the `n`-th power of its sign.  To the empty
manifolds it gives the functions on the parameters. -/
def EuclideanFieldTheory.ofConnected (n : ℤ)
    (v : ∀ {S : Supermanifold.{u}}, OddPath I X S → S.functions ⊤)
    (hc : ∀ {S T : Supermanifold.{u}} (P : OddPath I X S) (f : Supermanifold.Hom T S),
      v (P.comp f) = f.onGlobal (v P))
    (hr : ∀ {S : Supermanifold.{u}} (P : OddPath I X S) (g : OddIsometry (S.functions ⊤)),
      v (P.reparam g) = g.sign ^ n.natAbs * v P) : EuclideanFieldTheory n I X where
  space := functionsSheaf
  map := pullbackMap
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  map_flip _ _ := rfl
  act {S} B := (mulBilinear S).precomp
    (OddFamily.pairingOperator B.isProperMap (B.parity_componentProduct hc hr)) (.id _)
  map_act {S' _ f B' B} h U x e := by
    refine (map_mul (f.pullback U).toAlgHom _ _).trans (congrArg
      (fun a : S'.functions (Opens.comap f.toContinuousMap U) => a * f.pullback U e) ?_)
    exact (OddFamily.pairingOperator_twistMap B.isProperMap B'.isProperMap h.existsUnique
      (B.parity_componentProduct hc hr) (B'.parity_componentProduct hc hr)
      (fun φ => B'.coeff_componentProduct hc hr h ⟨rfl, fun _ => rfl⟩) x).symm
  union_act {S B₁ B₂ B} w U x y e := by
    exact (congrArg (fun a : S.functions U => a * (show S.functions U from e))
      (OddFamily.pairingOperator_twistMul B.isProperMap B₁.isProperMap B₂.isProperMap w.isUnion.1
        (B₁.parity_componentProduct hc hr) (B₂.parity_componentProduct hc hr)
        (B.parity_componentProduct hc hr)
        (fun _ _ _ => EuclideanBordism.coeff_componentProduct_union hc hr w) x y)).trans
          (mul_assoc (G := S.functions U) _ _ _)
  one_act {S} B hB U e := by
    refine (congrArg (fun a : S.functions U => a * (show S.functions U from e))
      (((OddFamily.pairingOperator B.isProperMap _).natural le_top _).trans ((congrArg _
        (OddFamily.pairingOperator_twistOne B.isProperMap hB _ fun _ => List.prod_nil)).trans
          (restrict_one U)))).trans (one_mul (M := S.functions U) _)
  unit S := (1 : S.functions ⊤)
  isFreeOn_unit := isFreeOn_functionsSheaf
  map_unit f := pullbackMap_one f ⊤

theorem EuclideanFieldTheory.ofConnected_onPath (P : OddPath I X S) :
    (ofConnected n v @hc @hr).onPath P = v P := by
  let x := OddFamily.frameSection (EuclideanBordism.single P).isProperMap n
    (EuclideanBordism.singleFrame P) rfl
  let B := EuclideanBordism.single P
  have hV := B.parity_componentProduct (n := n) hc hr
  have h : (OddFamily.pairingOperator B.isProperMap hV).app ⊤ x = v P := by
    refine (S.restrict_refl _ _).symm.trans ((OddFamily.pullTo_pairingOperator _ hV x
      (EuclideanBordism.singleFrame P) le_rfl).trans ?_)
    exact (congrArg₂ (· * ·) (OddFamily.coeff_frameSection _ n _ rfl) List.prod_singleton).trans
      (one_mul _)
  have hu (a : S.functions ⊤) : (isFreeOn_functionsSheaf S).coordinate.app ⊤ a = a :=
    (mul_one (M := S.functions ⊤) _).symm.trans ((congrArg (fun b : S.functions ⊤ =>
      (show S.functions ⊤ from _) * b) (restrict_one ⊤).symm).trans
        ((isFreeOn_functionsSheaf S).coordinate_smul (U := ⊤) a))
  exact (hu _).trans ((congrArg (fun a : S.functions ⊤ => a * 1) h).trans (mul_one _))

end OfConnected

/-- On connected families the twist `T^n` multiplies by its multiplier. -/
theorem EuclideanBordism.twist_single {S T : Supermanifold.{u}}
    {f : Supermanifold.Hom T S} {P : OddPath I X S} {Q : OddPath I X T}
    (h : EuclideanBordism.Hom f (.single Q) (.single P)) (n : ℤ) :
    (EuclideanBordism.twist h n : T.functions ⊤) =
      OddFamily.multiplier n 1 fun _ : Fin 1 => h.toIsometry := by
  let φ := EuclideanBordism.singleFrame P
  let φ' := EuclideanBordism.singleFrame Q
  refine (OddFamily.twistEquiv_twistMap _ (EuclideanBordism.single P).isProperMap n h.toIsometry
    h.existsUnique ⊤ (EuclideanBordism.generator n P) φ'
      (OddFamily.Isometry.IsFibrewise.frame h.existsUnique φ') ⟨rfl, fun _ => rfl⟩ le_rfl
        le_rfl).trans ?_
  refine (OddFamily.TwistSection.coeff_change _ φ _ f 1 (fun _ => h.toIsometry) rfl
    fun _ => rfl).trans ?_
  refine (congrArg (fun a => _ * f.onGlobal a) (OddFamily.coeff_frameSection _ n φ rfl)).trans ?_
  exact (congrArg (_ * ·) (map_one f.onGlobal.toAlgHom)).trans (mul_one _)

namespace EuclideanFieldTheory

/-- The values on connected families have the parity of the degree. -/
theorem parity_onPath (Φ : EuclideanFieldTheory n I X) (P : OddPath I X S) :
    (S.functions ⊤).parity (Φ.onPath P) = ((-1 : ℝ) ^ n) • Φ.onPath P :=
  parity_of_reparam Φ.onPath_comp Φ.onPath_reparam P

section Value

variable (Φ : EuclideanFieldTheory n I X) {B : EuclideanBordism I X S} {k : ℕ}

/-- The value of a theory on a bordism, a section of the line of the twist: in a frame it is the
ordered product of the values on the components. -/
def valueSection (B : EuclideanBordism I X S) : B.TwistSection n :=
  B.componentProduct n Φ.onPath Φ.onPath_comp Φ.onPath_reparam

/-- The coefficient in a frame is the product of the values on the components. -/
theorem coeff_eq_prod {P : Fin k → OddPath I X T} (φ : B.Frame T k)
    (h : ∀ i, B.toTarget.comp (φ.map i).map = .ofOddPath (P i)) :
    (Φ.valueSection B).coeff φ = (List.ofFn fun i => Φ.onPath (P i)).prod :=
  congrArg List.prod (congrArg List.ofFn
    (funext fun i => congrArg Φ.onPath (congrArg SheafMap.toOddPath (h i))))

end Value

/-- Field theories with the same values on connected families have the same scalars. -/
theorem scalar_eq_of_onPath {Φ Ψ : EuclideanFieldTheory n I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Φ.onPath P = Ψ.onPath P)
    (B : EuclideanBordism I X S) {U : Opens S.space}
    (x : ((EuclideanBordism.twist.power n).obj B).sections U) : Φ.scalar B U x = Ψ.scalar B U x :=
  OddFamily.eq_of_pullTo_eq B.isProperMap fun φ hφ => by
    rw [Φ.pullTo_scalar (P := B.path φ) φ (fun _ => rfl) hφ,
      Ψ.pullTo_scalar (P := B.path φ) φ (fun _ => rfl) hφ]
    exact congrArg (_ * ·) (congrArg List.prod (congrArg List.ofFn (funext fun i => h _)))

/-- A morphism of field theories preserves the scalars. -/
theorem scalar_eq_of_hom {Φ Ψ : EuclideanFieldTheory n I X} (θ : Φ ⟶ Ψ)
    (B : EuclideanBordism I X S) {U : Opens S.space}
    (x : ((EuclideanBordism.twist.power n).obj B).sections U) :
    Φ.scalar B U x = Ψ.scalar B U x := by
  have hu : (θ.app S).app U (Φ.unitOn U) = Ψ.unitOn U :=
    ((θ.app S).natural _ _).trans (congrArg _ (θ.app_unit S))
  refine Ψ.smul_unitOn_injective U ?_
  have h := θ.app_act B U x (Φ.unitOn U)
  rwa [← scalar_smul_unitOn, (θ.app S).map_smul, hu, ← scalar_smul_unitOn] at h

/-- A morphism of field theories preserves the values on connected families. -/
theorem onPath_eq_of_hom {Φ Ψ : EuclideanFieldTheory n I X} (θ : Φ ⟶ Ψ) (P : OddPath I X S) :
    Φ.onPath P = Ψ.onPath P :=
  (Φ.scalar_single P).symm.trans ((scalar_eq_of_hom θ _ _).trans (Ψ.scalar_single P))

/-- Two morphisms of field theories are equal. -/
instance (Φ Ψ : EuclideanFieldTheory n I X) : Subsingleton (Φ ⟶ Ψ) :=
  ⟨fun θ θ' => Hom.ext (funext fun S => (Φ.isFreeOn_unit S).operator_ext
    ((θ.app_unit S).trans (θ'.app_unit S).symm))⟩

/-- The morphism between field theories with the same values, which takes units to units. -/
def homOfOnPath {Φ Ψ : EuclideanFieldTheory n I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Φ.onPath P = Ψ.onPath P) : Φ ⟶ Ψ := by
  let L (S : Supermanifold.{u}) := (Φ.isFreeOn_unit S).lift (Φ.parity_unit S) (Ψ.parity_unit S)
  have hL (S : Supermanifold.{u}) : (L S).app ⊤ (Φ.unit S) = Ψ.unit S :=
    (Φ.isFreeOn_unit S).lift_self _ _
  refine ⟨L, hL, fun {S' S} f U x => ?_, fun {S} B U x e => ?_⟩
  · rw [← (Φ.isFreeOn_unit S).coordinate_smul x, (Φ.map f).app_smul, (L S').map_smul,
      (L S).map_smul, (Ψ.map f).app_smul, (Φ.map f).natural, (L S').natural, (L S).natural,
      (Ψ.map f).natural, hL]
    refine congrArg (_ • ·) (congrArg _ ?_)
    exact (congrArg ((L S').app ⊤) (Φ.map_unit f)).trans ((hL S').trans (Ψ.map_unit f).symm)
  · have hu : (L S).app U (Φ.unitOn U) = Ψ.unitOn U :=
      ((L S).natural _ _).trans (congrArg _ (hL S))
    obtain ⟨a, rfl⟩ : ∃ a : S.functions U, a • Φ.unitOn U = e :=
      ((Φ.isFreeOn_unit S).bijective U).2 e
    rw [act_smul_unitOn, (L S).map_smul, (L S).map_smul, hu, act_smul_unitOn,
      scalar_eq_of_onPath h]

/-- Field theories with the same values are isomorphic. -/
def isoOfOnPath {Φ Ψ : EuclideanFieldTheory n I X}
    (h : ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Φ.onPath P = Ψ.onPath P) : Φ ≅ Ψ :=
  ⟨homOfOnPath h, homOfOnPath fun P => (h P).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The sums of the values of two theories of one degree are the values of a theory. -/
theorem exists_onPath_eq_add (Φ Ψ : EuclideanFieldTheory n I X) : ∃ Θ : EuclideanFieldTheory n I X,
    ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P = Φ.onPath P + Ψ.onPath P :=
  ⟨ofConnected n (fun P => Φ.onPath P + Ψ.onPath P)
    (fun P f => by rw [Φ.onPath_comp, Ψ.onPath_comp]; exact (map_add f.onGlobal.toAlgHom _ _).symm)
    fun P g => by rw [Φ.onPath_reparam, Ψ.onPath_reparam, mul_add], ofConnected_onPath _ _⟩

/-- The products of the values of theories of degrees `m` and `n` are the values of a theory of
degree `m + n`. -/
theorem exists_onPath_eq_mul {m : ℤ} (Φ : EuclideanFieldTheory m I X)
    (Ψ : EuclideanFieldTheory n I X) : ∃ Θ : EuclideanFieldTheory (m + n) I X,
      ∀ {S : Supermanifold.{u}} (P : OddPath I X S), Θ.onPath P = Φ.onPath P * Ψ.onPath P := by
  refine ⟨ofConnected (m + n) (fun P => Φ.onPath P * Ψ.onPath P) (fun P f => ?_) fun {S} P g => ?_,
    ofConnected_onPath _ _⟩
  · rw [Φ.onPath_comp, Ψ.onPath_comp]
    exact (map_mul f.onGlobal.toAlgHom _ _).symm
  · have h : Φ.onPath P * g.sign ^ n.natAbs = g.sign ^ n.natAbs * Φ.onPath P :=
      (Commute.pow_right ((S.functions ⊤).even_comm _ _ g.parity_sign).symm _).eq
    rw [Φ.onPath_reparam, Ψ.onPath_reparam, g.sign_pow_natAbs_add, mul_assoc,
      ← mul_assoc (Φ.onPath P), h]
    simp only [mul_assoc]

end EuclideanFieldTheory

end Supermanifold
