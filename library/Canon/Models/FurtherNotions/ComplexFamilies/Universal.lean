/-
Complexifications of families of topological vector spaces over a supermanifold.
-/
import Canon.Lemmas.FurtherNotions.ComplexFamily
import Canon.Lemmas.Supergeometry.Summand
import Canon.Lemmas.Supergeometry.TensorFrames
import Canon.Models.FurtherNotions.ComplexFamilies

/-!
# Complexifications of families

The complexification of a family over a real supermanifold is a family over the complexification of
the supermanifold. Its sections are pairs of sections, the real and the imaginary part.

## Main definitions

* `FurtherNotions.ComplexFamilies.complexified V`: the complexification of the family `V`, with its real
  sections `FurtherNotions.ComplexFamilies.real`.
* `FurtherNotions.ComplexFamilies.complexMorphism f`: the complexification of a morphism.

## Main results

* `FurtherNotions.ComplexFamilies.bijective_bilinearOnReal`,
  `FurtherNotions.ComplexFamilies.bijective_mapOnReal`: bilinear maps, and maps over a morphism, from
  complexifications are determined by the real sections, on which they are arbitrary.
* `FurtherNotions.ComplexFamilies.exists_isTensor_iff`,
  `FurtherNotions.ComplexFamilies.exists_isPullback_iff`: the complexification of a bilinear map is a
  tensor product exactly if the map is one, and likewise for pullbacks.
-/

open TopologicalSpace TensorProduct Supermanifold ModuleSheaf

noncomputable section

universe u

namespace FurtherNotions.ComplexFamilies

open Published5.ComplexTensor

variable {S T : Supermanifold.{u}} {V V' W : Supermanifold.ModuleSheaf S} {U : Opens S.space}
  {Z : FurtherTheory.ModuleSheaf (complexification S)}

/-- A complex function acts by its real and its imaginary part. -/
theorem smul_eq (a : (complexification S).functions U) (x : Z.sections U) :
    a • x = ofReal U (re a) • x + Complex.I • ofReal U (im a) • x := by
  have h : a = ofReal U (re a) + Complex.I • ofReal U (im a) :=
    (eq_re_add_im a).trans (congrArg (ofReal U (re a) + ·)
      ((congrArg (· ⊗ₜ[ℝ] im a) (mul_one Complex.I).symm).trans
        (TensorProduct.smul_tmul' Complex.I (1 : ℂ) (im a)).symm))
  conv_lhs => rw [h]
  rw [add_smul, smul_assoc]

theorem parity_ofReal (a : S.functions U) :
    ((complexification S).functions U).parity (ofReal U a) = ofReal U ((S.functions U).parity a) :=
  rfl

theorem imaginaryUnit_imaginaryUnit (x : (V.power (Fin 2)).sections U) :
    (FurtherNotions.imaginaryUnit V).app U ((FurtherNotions.imaginaryUnit V).app U x) = -x :=
  funext fun i => by fin_cases i <;> rfl

variable (V) in
/-- The complexification of a family. -/
def complexified : FurtherTheory.ModuleSheaf (complexification S) :=
  complexFamily (FurtherNotions.imaginaryUnit V) fun _ => imaginaryUnit_imaginaryUnit

theorem complexified_smul (a : (complexification S).functions U)
    (x : (complexified V).sections U) : a • x = re a • (show (V.power (Fin 2)).sections U from x) +
      (FurtherNotions.imaginaryUnit V).app U (im a • (show (V.power (Fin 2)).sections U from x)) :=
  action_apply _ (fun _ => imaginaryUnit_imaginaryUnit) U a x

theorem ofReal_smul_complexified (a : S.functions U) (x : (complexified V).sections U) :
    ofReal U a • x = a • (show (V.power (Fin 2)).sections U from x) := by
  refine (complexified_smul _ _).trans ?_
  rw [show re (ofReal U a) = a from (re_tmul 1 a).trans (one_smul ℝ a),
    show im (ofReal U a) = 0 from (im_tmul 1 a).trans (zero_smul ℝ a), zero_smul, map_zero,
    add_zero]

variable (V U) in
/-- The sections with imaginary part zero. -/
def real : V.sections U →+ (complexified V).sections U :=
  ((realSection V).app U).toAddMonoidHom

theorem real_smul (a : S.functions U) (x : V.sections U) :
    real V U (a • x) = ofReal U a • real V U x :=
  ((realSection V).map_smul U a x).trans (ofReal_smul_complexified a _).symm

theorem real_coe_smul (c : ℝ) (x : V.sections U) : real V U (c • x) = (c : ℂ) • real V U x := by
  refine (map_smul ((realSection V).app U) c x).trans (Eq.symm ?_)
  refine (scalars_apply _ (fun _ => imaginaryUnit_imaginaryUnit) U c _).trans ?_
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
  rfl

theorem real_add_I_smul (x : (complexified V).sections U) :
    real V U (x 0) + Complex.I • real V U (x 1) = x :=
  (congrArg ((realSection V).app U (x 0) + ·) (app_I _)).trans (realSection_add_imaginaryUnit x)

section Extension

variable {Y : FurtherTheory.ModuleSheaf (complexification T)} {U' : Opens T.space}

/-- The sum `F + i G` of maps to the sections. -/
def addI {A : Type*} [AddCommGroup A] (F G : A →+ Y.sections U') : A →+ Y.sections U' :=
  F + (DistribSMul.toAddMonoidHom (Y.sections U') Complex.I).comp G

theorem addI_natural {A B : Type*} [AddCommGroup A] [AddCommGroup B] {U₁ : Opens T.space}
    {F G : A →+ Y.sections U'} {F' G' : B →+ Y.sections U₁}
    (K : Y.sections U' →ₗ[ℂ] Y.sections U₁) {x : A} {x' : B} (h : F' x' = K (F x))
    (h' : G' x' = K (G x)) : addI F' G' x' = K (addI F G x) := by
  change F' x' + Complex.I • G' x' = K (F x + Complex.I • G x)
  rw [h, h', map_add, map_smul]

/-- The complex linear extension of an additive map. -/
def extension (F : V.sections U →+ Y.sections U') :
    (complexified V).sections U →+ Y.sections U' :=
  addI (F.comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => V.sections U) 0))
    (F.comp (Pi.evalAddMonoidHom (fun _ : Fin 2 => V.sections U) 1))

theorem continuous_extension {F : V.sections U →+ Y.sections U'} (hF : Continuous F) :
    Continuous (extension F) :=
  (hF.comp (continuous_apply 0)).add ((hF.comp (continuous_apply 1)).const_smul Complex.I)

theorem extension_real (F : V.sections U →+ Y.sections U') (x : V.sections U) :
    extension F (real V U x) = F x := by
  change F x + Complex.I • F 0 = F x
  rw [map_zero, smul_zero, add_zero]

/-- A complex linear map is the extension of its values at the real sections. -/
theorem extension_comp_real {F : (complexified V).sections U →+ Y.sections U'}
    (h : ∀ x, F (Complex.I • x) = Complex.I • F x) : extension (F.comp (real V U)) = F :=
  AddMonoidHom.ext fun x => by
    conv_rhs => rw [← real_add_I_smul x, map_add, h]
    rfl

theorem extension_natural {U₁ : Opens S.space} {U₁' : Opens T.space}
    {F : V.sections U →+ Y.sections U'} {F₁ : V.sections U₁ →+ Y.sections U₁'}
    {P : V.sections U → V.sections U₁} {G : Y.sections U' →ₗ[ℂ] Y.sections U₁'}
    (h : ∀ x, F₁ (P x) = G (F x)) (x : (complexified V).sections U) :
    extension F₁ (show (complexified V).sections U₁ from fun i => P (x i)) = G (extension F x) :=
  addI_natural G (h (x 0)) (h (x 1))

theorem extension_smul {F F' : V.sections U →+ Y.sections U'}
    {a : (complexification S).functions U} {b : (complexification T).functions U'}
    (h₀ : ∀ x, F (re a • x) = ofReal U' (re b) • F' x)
    (h₁ : ∀ x, F (im a • x) = ofReal U' (im b) • F' x) (x : (complexified V).sections U) :
    extension F (a • x) = b • extension F' x := by
  refine (congrArg (extension F) (complexified_smul a x)).trans ?_
  change F (re a • x 0 + -(im a • x 1)) + Complex.I • F (re a • x 1 + im a • x 0) =
    b • (F' (x 0) + Complex.I • F' (x 1))
  rw [map_add, map_add, map_neg, h₀, h₀, h₁, h₁, smul_eq b]
  simp only [smul_add, smul_comm (_ : (complexification T).functions U') Complex.I,
    smul_smul Complex.I Complex.I, Complex.I_mul_I, neg_smul, one_smul]
  abel

theorem extension_coe_smul {F : V.sections U →+ Y.sections U'}
    (h : ∀ (c : ℝ) x, F (c • x) = (c : ℂ) • F x) (c : ℂ) (x : (complexified V).sections U) :
    extension F (c • x) = c • extension F x := by
  refine (congrArg (extension F)
    (scalars_apply _ (fun _ => imaginaryUnit_imaginaryUnit) U c x)).trans ?_
  change F (c.re • x 0 + c.im • -x 1) + Complex.I • F (c.re • x 1 + c.im • x 0) =
    c • (F (x 0) + Complex.I • F (x 1))
  rw [map_add, map_add, h, h, h, h, map_neg, smul_neg]
  conv_rhs => rw [← Complex.re_add_im c, add_smul, mul_smul, smul_add Complex.I, smul_smul,
    Complex.I_mul_I]
  module

end Extension

section Hom

/-- The values of a map of families at the real sections. -/
def onReal (L : FurtherTheory.ModuleSheaf.Hom (.id (complexification S)) (complexified W) Z) :
    Operator W (realFamily Z) where
  app U :=
    let F : W.sections U →+ (realFamily Z).sections U := (L.app U).comp (real W U)
    have hF : Continuous F := (L.continuous U).comp ((realSection W).continuous U)
    (F.toRealLinearMap hF).toLinearMap
  continuous U := (L.continuous U).comp ((realSection W).continuous U)
  natural h x := (congrArg (L.app _) ((realSection W).natural h x)).trans (L.natural h _)
  map_smul U a x := (congrArg (L.app U) (real_smul a x)).trans (L.app_smul U _ _)
  map_parity U x := (congrArg (L.app U) ((realSection W).map_parity U x)).trans (L.app_parity U _)

/-- The complex linear extension of an operator. -/
def extendHom (L : Operator W (realFamily Z)) :
    FurtherTheory.ModuleSheaf.Hom (.id (complexification S)) (complexified W) Z where
  app U := extension (L.app U).toAddMonoidHom
  continuous U := continuous_extension (L.continuous U)
  natural h := extension_natural (G := Z.restrict h) (L.natural h)
  app_smul U a := extension_smul (L.map_smul U (re a)) (L.map_smul U (im a))
  app_parity U := extension_natural (G := Z.parity U) (L.map_parity U)

theorem onReal_extendHom (L : Operator W (realFamily Z)) : onReal (extendHom L) = L :=
  Operator.ext (funext fun U => LinearMap.ext (extension_real (L.app U).toAddMonoidHom))

/-- Maps of families out of the complexification are determined by the real sections, on which they
are arbitrary. -/
theorem bijective_onReal : Function.Bijective
    (onReal : FurtherTheory.ModuleSheaf.Hom (.id (complexification S)) (complexified W) Z →
      Operator W _) := by
  refine ⟨fun L L' h => FurtherTheory.ModuleSheaf.Hom.ext (funext fun U => ?_),
    fun L => ⟨_, onReal_extendHom L⟩⟩
  have hI (L : FurtherTheory.ModuleSheaf.Hom (.id (complexification S)) (complexified W) Z)
      (x : (complexified W).sections U) : L.app U (Complex.I • x) = Complex.I • L.app U x := by
    let A := (complexification S).functions U
    exact (congrArg (L.app U) (algebraMap_smul A Complex.I x).symm).trans
      ((L.app_smul U _ x).trans (algebraMap_smul A Complex.I _))
  rw [← extension_comp_real (hI L), ← extension_comp_real (hI L')]
  exact congrArg (fun L : Operator W (realFamily Z) => extension (L.app U).toAddMonoidHom) h

/-- The real part of an operator to a complexification. -/
def realPart (L : Operator W (realFamily (complexified V))) : Operator W V where
  app U :=
    let F : W.sections U →+ V.sections U :=
      (Pi.evalAddMonoidHom (fun _ : Fin 2 => V.sections U) 0).comp (L.app U).toAddMonoidHom
    have hF : Continuous F := (continuous_apply 0).comp (L.continuous U)
    (F.toRealLinearMap hF).toLinearMap
  continuous U := (continuous_apply 0).comp (L.continuous U)
  natural h x := congrFun (L.natural h x) 0
  map_smul U a x := congrFun ((L.map_smul U a x).trans (ofReal_smul_complexified a _)) 0
  map_parity U x := congrFun (L.map_parity U x) 0

/-- The complexification of an operator. -/
def complexHom (K : Operator W V) :
    FurtherTheory.ModuleSheaf.Hom (.id (complexification S)) (complexified W) (complexified V) :=
  extendHom ((onReal (.id (complexified V))).comp K)

theorem onReal_complexHom (K : Operator W V) (x : W.sections U) :
    (onReal (complexHom K)).app U x = real V U (K.app U x) :=
  congrArg (fun L : Operator W _ => L.app U x) (onReal_extendHom _)

theorem realPart_complexHom (K : Operator W V) : realPart (onReal (complexHom K)) = K :=
  Operator.ext (funext fun _ => LinearMap.ext fun x => congrFun (onReal_complexHom K x) 0)

end Hom

section Bilinear

theorem app_smul_right_odd (b : Bilinear V V' W) {a : S.functions U}
    (h : (S.functions U).parity a = -a) (x : V.sections U) (y : V'.sections U) :
    b.app U x (a • y) = a • b.app U (V.parity U x) y := by
  rw [b.app_smul_right, evenPart, h, add_neg_cancel, smul_zero, zero_smul, zero_add, oddComponent,
    h, sub_neg_eq_add, ← two_smul ℝ a, inv_smul_smul₀ two_ne_zero]

/-- The values of a bilinear map at the real sections. -/
def bilinearOnReal (b : (complexified V).Bilinear (complexified V') Z) :
    Bilinear V V' (realFamily Z) where
  app U := LinearMap.mk₂ ℝ (fun x y => b.app U (real V U x) (real V' U y))
    (fun x x' y => by rw [map_add, map_add]; rfl)
    (fun c x y => by rw [real_coe_smul, map_smul]; rfl)
    (fun x y y' => by rw [map_add, map_add]; rfl)
    (fun c x y => by rw [real_coe_smul, map_smul]; rfl)
  continuous U := (b.continuous U).comp
    (((realSection V).continuous U).prodMap ((realSection V').continuous U))
  natural h x y := (congrArg₂ (b.app _ · ·) ((realSection V).natural h x)
    ((realSection V').natural h y)).trans (b.natural h _ _)
  app_smul_left U a x y := (congrArg (b.app U · _) (real_smul a x)).trans (b.app_smul_left U _ _ _)
  app_smul_right U a x y := by
    refine (congrArg (b.app U _) ((real_smul a y).trans (congrArg
      (fun a => ofReal U a • real V' U y) (evenPart_add_oddComponent a).symm))).trans ?_
    have h₀ := (parity_ofReal _).trans (congrArg (ofReal U) (parity_evenPart a))
    have h₁ := (parity_ofReal _).trans
      ((congrArg (ofReal U) (parity_oddComponent a)).trans (map_neg _ _))
    rw [map_add, add_smul, map_add, b.app_smul_right_even U _ _ _ h₀,
      b.app_smul_right_odd U _ _ _ h₁]
    exact congrArg (_ + _ • b.app U · _) ((realSection V).map_parity U x).symm
  app_parity U x y := (b.app_parity U _ _).trans (congrArg₂ (b.app U · ·)
    ((realSection V).map_parity U x).symm ((realSection V').map_parity U y).symm)

variable (b : Bilinear V V' (realFamily Z))

/-- The extension of a bilinear map in its second argument. -/
def leftMap (y : (complexified V').sections U) : V.sections U →+ Z.sections U :=
  addI ((b.app U).flip (y 0)).toAddMonoidHom ((b.app U).flip (y 1)).toAddMonoidHom

/-- The extension of a bilinear map in its first argument. -/
def rightMap (x : (complexified V).sections U) : V'.sections U →+ Z.sections U :=
  addI (b.app U (x 0)).toAddMonoidHom (b.app U (x 1)).toAddMonoidHom

theorem extension_leftMap (x : (complexified V).sections U) (y : (complexified V').sections U) :
    extension (leftMap b y) x = extension (rightMap b x) y := by
  let B (i j : Fin 2) : Z.sections U := b.app U (x i) (y j)
  change B 0 0 + Complex.I • B 0 1 + Complex.I • (B 1 0 + Complex.I • B 1 1) =
    B 0 0 + Complex.I • B 1 0 + Complex.I • (B 0 1 + Complex.I • B 1 1)
  module

theorem leftMap_smul (a : S.functions U) (x : V.sections U) (y : (complexified V').sections U) :
    leftMap b y (a • x) = ofReal U a • leftMap b y x :=
  addI_natural (DistribSMul.toLinearMap ℂ (Z.sections U) (ofReal U a))
    (b.app_smul_left U a x (y 0)) (b.app_smul_left U a x (y 1))

theorem rightMap_smul_even {a : S.functions U} (h : (S.functions U).parity a = a)
    (x : (complexified V).sections U) (y : V'.sections U) :
    rightMap b x (a • y) = ofReal U a • rightMap b x y :=
  addI_natural (DistribSMul.toLinearMap ℂ (Z.sections U) (ofReal U a))
    (b.app_smul_right_even h (x 0) y) (b.app_smul_right_even h (x 1) y)

theorem rightMap_smul_odd {a : S.functions U} (h : (S.functions U).parity a = -a)
    (x : (complexified V).sections U) (y : V'.sections U) :
    rightMap b x (a • y) = ofReal U a • rightMap b ((complexified V).parity U x) y :=
  addI_natural (DistribSMul.toLinearMap ℂ (Z.sections U) (ofReal U a))
    (app_smul_right_odd b h (x 0) y) (app_smul_right_odd b h (x 1) y)

/-- The complex linear extension of a bilinear map. -/
def extendBilinear : (complexified V).Bilinear (complexified V') Z where
  app U := LinearMap.mk₂ ℂ (fun x y => extension (leftMap b y) x)
    (fun x x' y => map_add _ x x')
    (fun c x y => extension_coe_smul (fun c v =>
      addI_natural (DistribSMul.toLinearMap ℂ (Z.sections U) (c : ℂ))
        (map_smul ((b.app U).flip (y 0)) c v) (map_smul ((b.app U).flip (y 1)) c v)) c x)
    (fun x y y' => by simp only [extension_leftMap, map_add])
    (fun c x y => by
      rw [extension_leftMap, extension_leftMap]
      exact extension_coe_smul (fun c v =>
        addI_natural (DistribSMul.toLinearMap ℂ (Z.sections U) (c : ℂ))
          (map_smul (b.app U (x 0)) c v) (map_smul (b.app U (x 1)) c v)) c y)
  continuous U := by
    have h (i j : Fin 2) : Continuous (Y := Z.sections U) fun p : (complexified V).sections U ×
        (complexified V').sections U => b.app U (p.1 i) (p.2 j) :=
      (b.continuous U).comp (f := fun p : (Fin 2 → V.sections U) × (Fin 2 → V'.sections U) =>
        (p.1 i, p.2 j)) (((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply j).comp continuous_snd))
    exact ((h 0 0).add ((h 0 1).const_smul Complex.I)).add
      (((h 1 0).add ((h 1 1).const_smul Complex.I)).const_smul Complex.I)
  natural h x y := extension_natural (G := Z.restrict h) (fun v =>
    addI_natural (Z.restrict h) (b.natural h v (y 0)) (b.natural h v (y 1))) x
  app_smul_left U a x y :=
    extension_smul (fun v => leftMap_smul b _ v y) (fun v => leftMap_smul b _ v y) x
  app_smul_right_even U a x y h := by
    have h₀ := (re_map (S.functions U).parity.toAlgHom a).symm.trans (congrArg re h)
    have h₁ := (im_map (S.functions U).parity.toAlgHom a).symm.trans (congrArg im h)
    refine (extension_leftMap b _ _).trans
      (Eq.trans ?_ (congrArg (a • ·) (extension_leftMap b x y).symm))
    exact extension_smul (rightMap_smul_even b h₀ x) (rightMap_smul_even b h₁ x) y
  app_smul_right_odd U a x y h := by
    have h₀ := (re_map (S.functions U).parity.toAlgHom a).symm.trans
      ((congrArg re h).trans (map_neg re a))
    have h₁ := (im_map (S.functions U).parity.toAlgHom a).symm.trans
      ((congrArg im h).trans (map_neg im a))
    refine (extension_leftMap b _ _).trans
      (Eq.trans ?_ (congrArg (a • ·) (extension_leftMap b _ y).symm))
    exact extension_smul (rightMap_smul_odd b h₀ x) (rightMap_smul_odd b h₁ x) y
  app_parity U x y := (extension_natural (G := Z.parity U) (fun v =>
    addI_natural (Z.parity U) (b.app_parity U v (y 0)).symm (b.app_parity U v (y 1)).symm) x).symm

theorem bilinearOnReal_extendBilinear : bilinearOnReal (extendBilinear b) = b :=
  Bilinear.ext (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y =>
    (extension_real (leftMap b (real V' U y)) x).trans
      (extension_real (b.app U x).toAddMonoidHom y))

theorem app_eq_extension (b : (complexified V).Bilinear (complexified V') Z)
    (x : (complexified V).sections U) (y : (complexified V').sections U) :
    b.app U x y = extension (leftMap (bilinearOnReal b) y) x := by
  have h : leftMap (bilinearOnReal b) y = ((b.app U).flip y).toAddMonoidHom.comp (real V U) :=
    AddMonoidHom.ext fun v => by
      change b.app U (real V U v) (real V' U (y 0)) +
        Complex.I • b.app U (real V U v) (real V' U (y 1)) = b.app U (real V U v) y
      conv_rhs => rw [← real_add_I_smul y, map_add, map_smul]
  rw [h, extension_comp_real (map_smul ((b.app U).flip y) Complex.I)]
  rfl

/-- Bilinear maps from complexifications are determined by the real sections, on which they are
arbitrary. -/
theorem bijective_bilinearOnReal : Function.Bijective
    (bilinearOnReal : (complexified V).Bilinear (complexified V') Z → Bilinear V V' _) := by
  refine ⟨fun b b' h => FurtherTheory.ModuleSheaf.Bilinear.ext (funext fun U =>
    LinearMap.ext fun x => LinearMap.ext fun y => ?_),
      fun b => ⟨_, bilinearOnReal_extendBilinear b⟩⟩
  rw [app_eq_extension, h, ← app_eq_extension]

/-- **The complexification of a bilinear map is a tensor product exactly if the map is one.** -/
theorem exists_isTensor_iff (m : Bilinear V V' W) :
    ∃ m' : (complexified V).Bilinear (complexified V') (complexified W),
      (∀ U x y, m'.app U (real V U x) (real V' U y) = real W U (m.app U x y)) ∧
        (m'.IsTensor ↔ m.IsTensor) := by
  have hc {W : Supermanifold.ModuleSheaf S} (m : Bilinear V V' W) :
      ∃ m' : (complexified V).Bilinear (complexified V') (complexified W),
        ∀ U x y, m'.app U (real V U x) (real V' U y) = real W U (m.app U x y) := by
    obtain ⟨m', hm⟩ := bijective_bilinearOnReal.2 (m.postcomp (onReal (.id (complexified W))))
    exact ⟨m', fun U x y => congrArg (fun b : Bilinear V V' _ => b.app U x y) hm⟩
  obtain ⟨m', hm⟩ := hc m
  have key {Z : FurtherTheory.ModuleSheaf (complexification S)}
      {b : (complexified V).Bilinear (complexified V') Z}
      (L : FurtherTheory.ModuleSheaf.Hom (.id (complexification S)) (complexified W) Z) :
      (∀ U x y, (onReal L).app U (m.app U x y) = (bilinearOnReal b).app U x y) ↔
        ∀ U x y, L.app U (m'.app U x y) = b.app U x y := by
    refine ⟨fun hL U x y => ?_, fun hL U x y =>
      (congrArg (L.app U) (hm U x y)).symm.trans (hL U _ _)⟩
    have h' : bilinearOnReal (m'.postcomp L) = bilinearOnReal b :=
      Bilinear.ext (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y =>
        (congrArg (L.app U) (hm U x y)).trans (hL U x y))
    exact congrArg (fun b : (complexified V).Bilinear (complexified V') Z => b.app U x y)
      (bijective_bilinearOnReal.1 h')
  refine ⟨m', hm, fun h W' b => ?_, fun h Z b => (existsUnique_congr key).1
    (bijective_onReal.existsUnique_iff.1 (h (realFamily Z) (bilinearOnReal b)))⟩
  obtain ⟨b', hb⟩ := hc b
  obtain ⟨L, hL, hu⟩ := h _ b'
  refine ⟨realPart (onReal L), fun U x y =>
    congrFun (((key L).2 hL U x y).trans (hb U x y)) 0, fun K hK => ?_⟩
  rw [← hu (complexHom K) ((key _).1 fun U x y => ?_), realPart_complexHom]
  exact (onReal_complexHom K _).trans ((congrArg (real W' U) (hK U x y)).trans (hb U x y).symm)

end Bilinear

section Map

variable {f : Supermanifold.Hom T S} {Y : FurtherTheory.ModuleSheaf (complexification T)}

variable (f) in
/-- The complexification of a morphism of supermanifolds. -/
def complexMorphism : FurtherTheory.CSManifold.Hom (complexification T) (complexification S) where
  toContinuousMap := f.toContinuousMap
  pullback U := hom (f.pullback U)
  pullback_restrict {U U'} h a := by
    let g := T.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h)
    refine Published5.ComplexTensor.ext ?_ ?_
    · refine (re_map (f.pullback U).toAlgHom _).trans ((congrArg (f.pullback U)
        (re_map (S.restrict h).toAlgHom a)).trans ((f.pullback_restrict h (re a)).trans ?_))
      exact ((re_map g.toAlgHom _).trans (congrArg g (re_map (f.pullback U').toAlgHom a))).symm
    · refine (im_map (f.pullback U).toAlgHom _).trans ((congrArg (f.pullback U)
        (im_map (S.restrict h).toAlgHom a)).trans ((f.pullback_restrict h (im a)).trans ?_))
      exact ((im_map g.toAlgHom _).trans (congrArg g (im_map (f.pullback U').toAlgHom a))).symm

/-- The values of a map over a morphism at the real sections. -/
def mapOnReal (φ : FurtherTheory.ModuleSheaf.BaseChange (complexMorphism f) (complexified V) Y) :
    Cohomomorphism f V (realFamily Y) where
  app U := (φ.app U).comp (real V U)
  continuous U := (φ.continuous U).comp ((realSection V).continuous U)
  natural h x := (congrArg (φ.app _) ((realSection V).natural h x)).trans (φ.natural h _)
  app_smul U a x := (congrArg (φ.app U) (real_smul a x)).trans (φ.app_smul U _ _)
  app_parity U x :=
    (congrArg (φ.app U) ((realSection V).map_parity U x)).trans (φ.app_parity U _)

/-- The complex linear extension of a map over a morphism. -/
def extendMap (φ : Cohomomorphism f V (realFamily Y)) :
    FurtherTheory.ModuleSheaf.BaseChange (complexMorphism f) (complexified V) Y where
  app U := extension (φ.app U)
  continuous U := continuous_extension (φ.continuous U)
  natural h := extension_natural (G := Y.restrict _) (φ.natural h)
  app_smul U a := extension_smul
    (fun x => (φ.app_smul U (re a) x).trans (congrArg (ofReal _ · • (show Y.sections _ from
      φ.app U x)) (re_map (f.pullback U).toAlgHom a).symm))
    (fun x => (φ.app_smul U (im a) x).trans (congrArg (ofReal _ · • (show Y.sections _ from
      φ.app U x)) (im_map (f.pullback U).toAlgHom a).symm))
  app_parity U := extension_natural (G := Y.parity _) (φ.app_parity U)

/-- Maps over a morphism from complexifications are determined by the real sections, on which they
are arbitrary. -/
theorem bijective_mapOnReal : Function.Bijective (mapOnReal : FurtherTheory.ModuleSheaf.BaseChange
    (complexMorphism f) (complexified V) Y → Cohomomorphism f V (realFamily Y)) := by
  refine ⟨fun φ φ' h => FurtherTheory.ModuleSheaf.BaseChange.ext (funext fun U => ?_),
    fun φ => ⟨extendMap φ, Cohomomorphism.ext (funext fun U => AddMonoidHom.ext fun x =>
      extension_real (φ.app U) x)⟩⟩
  have hI (φ : FurtherTheory.ModuleSheaf.BaseChange (complexMorphism f) (complexified V) Y)
      (x : (complexified V).sections U) : φ.app U (Complex.I • x) = Complex.I • φ.app U x := by
    rw [← algebraMap_smul ((complexification S).functions U) Complex.I x, φ.app_smul]
    exact (congrArg (· • φ.app U x) (((complexMorphism f).pullback U).toAlgHom.commutes _)).trans
      (algebraMap_smul ((complexification T).functions _) Complex.I (φ.app U x))
  rw [← extension_comp_real (hI φ), ← extension_comp_real (hI φ')]
  exact congrArg (fun φ : Cohomomorphism f V (realFamily Y) => extension (φ.app U)) h

/-- **The complexification of a map over a morphism is a pullback exactly if the map is one.** -/
theorem exists_isPullback_iff {W : Supermanifold.ModuleSheaf T} (φ : Cohomomorphism f V W) :
    ∃ φ' : FurtherTheory.ModuleSheaf.BaseChange (complexMorphism f) (complexified V)
        (complexified W),
      (∀ U x, φ'.app U (real V U x) = real W _ (φ.app U x)) ∧ (φ'.IsPullback ↔ φ.IsPullback) := by
  have hc {W : Supermanifold.ModuleSheaf T} (φ : Cohomomorphism f V W) :
      ∃ φ' : FurtherTheory.ModuleSheaf.BaseChange (complexMorphism f) (complexified V)
        (complexified W), ∀ U x, φ'.app U (real V U x) = real W _ (φ.app U x) := by
    obtain ⟨φ', hφ⟩ := bijective_mapOnReal.2 (
      { app := fun U => (real W _).comp (φ.app U)
        continuous := fun U => ((realSection W).continuous _).comp (φ.continuous U)
        natural := fun h x =>
          (congrArg (real W _) (φ.natural h x)).trans ((realSection W).natural _ _)
        app_smul := fun U a x => (congrArg (real W _) (φ.app_smul U a x)).trans (real_smul _ _)
        app_parity := fun U x =>
          (congrArg (real W _) (φ.app_parity U x)).trans ((realSection W).map_parity _ _) } :
            Cohomomorphism f V (realFamily (complexified W)))
    exact ⟨φ', fun U x => congrArg (fun φ : Cohomomorphism f V _ => φ.app U x) hφ⟩
  obtain ⟨φ', hφ⟩ := hc φ
  have key {Y : FurtherTheory.ModuleSheaf (complexification T)}
      {ψ : FurtherTheory.ModuleSheaf.BaseChange (complexMorphism f) (complexified V) Y}
      (L : FurtherTheory.ModuleSheaf.Hom (.id (complexification T)) (complexified W) Y) :
      (∀ U x, (onReal L).app _ (φ.app U x) = (mapOnReal ψ).app U x) ↔
        ∀ U x, L.app _ (φ'.app U x) = ψ.app U x := by
    refine ⟨fun hL U x => ?_, fun hL U x => (congrArg (L.app _) (hφ U x)).symm.trans (hL U _)⟩
    have h' : mapOnReal (φ'.postcomp L) = mapOnReal ψ := Cohomomorphism.ext (funext fun U =>
      AddMonoidHom.ext fun x => (congrArg (L.app _) (hφ U x)).trans (hL U x))
    exact congrArg (fun φ : FurtherTheory.ModuleSheaf.BaseChange (complexMorphism f) _ Y =>
      φ.app U x) (bijective_mapOnReal.1 h')
  refine ⟨φ', hφ, fun h W' ψ => ?_, fun h Y ψ => (existsUnique_congr key).1
    (bijective_onReal.existsUnique_iff.1 (h (realFamily Y) (mapOnReal ψ)))⟩
  obtain ⟨ψ', hψ⟩ := hc ψ
  obtain ⟨L, hL, hu⟩ := h _ ψ'
  refine ⟨realPart (onReal L), fun U x =>
    congrFun (((key L).2 hL U x).trans (hψ U x)) 0, fun K hK => ?_⟩
  rw [← hu (complexHom K) ((key _).1 fun U x => ?_), realPart_complexHom]
  exact (onReal_complexHom K _).trans ((congrArg (real W' _) (hK U x)).trans (hψ U x).symm)

end Map

end FurtherNotions.ComplexFamilies

end
