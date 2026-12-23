import Canon.Other.Proofs.Lemmas.Category.Linear.Opposite
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.StateHom
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Units

/-!
# Maps between codes of one arc with circles

Between codes of one arc with circles, with one mark on each circle, a map that carries dots to
dots and makes, with a map back, multiplications by polynomials in the marks whose diagonal is
below `tⁿ` raises the exponent of absorbed maps by an amount known from its degree alone. The same
holds in the opposite category, the traces of the circles being the units there. So over a window
with no death, or with no birth, two such composites of one degree differ by a factor.

## Main definitions

* `TotalClasses.IsHomogeneousClass`;
* `TotalClasses.DotsGoToDots`, `TotalClasses.DotsComeFromDots`;
* `TotalClasses.unitStage`, `TotalClasses.counitStage`.

## Main results

* `TotalClasses.raisesExponent_of_bottom`, `TotalClasses.raisesExponent_of_top`,
  `TotalClasses.exists_raisesExponent`;
* `TotalClasses.raisesExponent_op_of_bottom`, `TotalClasses.raisesExponent_op_of_top`,
  `TotalClasses.exists_raisesExponent_op`.
-/

noncomputable section

open CategoryTheory MvPolynomial Opposite

namespace Canon.LinkHomology.KhovanovRozansky

namespace Marking

variable {b n : ℕ} {D D' : VirtualTangleDiagram b} {μ : Marking D} {μ' : Marking D'} {p : ZMod 2}
  {q : ℤ} {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
  [IsEmpty (Fin D.numCrossings)] [IsEmpty (Fin D'.numCrossings)]

/-- Without crossings the cube has no edges. -/
lemma stateEdgeSum_eq_zero (μ : Marking D) : μ.stateEdgeSum n = 0 :=
  LinearMap.ext fun v => funext fun s => by
    rw [stateEdgeSum_apply, Fintype.sum_empty]
    rfl

/-- Without crossings a morphism of factorizations is one of complexes. -/
lemma IsTotalMorphism.isStateMorphism (hg : μ.IsTotalMorphism μ' n p q g) :
    μ.IsStateMorphism μ' n p q g :=
  ⟨hg.1, hg.2, 0, IsStateMap.zero, by
    rw [stateEdgeSum_eq_zero, stateEdgeSum_eq_zero]
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, map_zero, smul_zero, sub_self, add_zero]⟩

/-- Without crossings a null map of complexes is one of factorizations. -/
lemma IsStateNull.isTotalNull (hg : μ.IsStateNull μ' n p q g) : μ.IsTotalNull μ' n p q g := by
  obtain ⟨h, K, -, -, hK, rfl⟩ := hg
  exact ⟨K, hK, by simp [stateEdgeSum_eq_zero]⟩

end Marking

namespace TotalClasses

attribute [local instance] ModuleActions.linearOpposite

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

open Marking

variable {b n : ℕ} {X Y Z : TotalClasses b n} {p p' : ZMod 2} {q q' : ℤ}

/-- The class of a homogeneous morphism of parity `p` and quantum degree `q`. -/
def IsHomogeneousClass (p : ZMod 2) (q : ℤ) (f : X ⟶ Y) : Prop :=
  ∃ g, ∃ hg : X.marking.IsTotalMorphism Y.marking n p q g, f = ofMap g hg.mem

lemma IsHomogeneousClass.comp {f : X ⟶ Y} {f' : Y ⟶ Z} (hf : IsHomogeneousClass p q f)
    (hf' : IsHomogeneousClass p' q' f') : IsHomogeneousClass (p + p') (q + q') (f ≫ f') := by
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨g', hg', rfl⟩ := hf'
  exact ⟨g' ∘ₗ g, hg'.comp hg, ofMap_comp _ _⟩

/-- The class of a null map is zero. -/
lemma ofMap_eq_zero {g : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain}
    (hg : X.marking.IsTotalMorphism Y.marking n p q g)
    (hn : X.marking.IsTotalNull Y.marking n p q g) : ofMap g hg.mem = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (show g ∈ X.marking.totalNulls Y.marking n from
    Submodule.subset_span ⟨p, q, hg, hn⟩)

section Codes

variable [IsEmpty (Fin X.code.numCrossings)] [IsEmpty (Fin Y.code.numCrossings)]
  [IsEmpty X.marking.MarklessCircle] [IsEmpty Y.marking.MarklessCircle] {χ : ℤ}

/-- Where all morphisms of a parity and degree in the homotopy category vanish, classes do. -/
lemma eq_zero_of_subsingleton {f : X ⟶ Y} (hf : IsHomogeneousClass p q f)
    (hin : Y.code.isInward = X.code.isInward)
    [Subsingleton (X.marking.tangleComplex n rfl ⟶ ((MatrixFactorization.shiftFunctor n _ p
      (-q)).mapHomotopyCategory (ComplexShape.up ℤ)).obj (Y.marking.tangleComplex n hin))] :
    f = 0 := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ofMap_eq_zero hg (isStateNull_of_subsingleton rfl hin hg.isStateMorphism).isTotalNull

/-- Classes of the parity of a generator and of smaller degree vanish. -/
theorem eq_zero_of_hasGenerator (hG : HasGenerator n X.code Y.code χ) {f : X ⟶ Y}
    (hf : IsHomogeneousClass p q f) (hp : p = (χ : ZMod 2)) (hq : q < (1 - (n : ℤ)) * χ) :
    f = 0 := by
  obtain ⟨hin, hgen⟩ := hG
  have h0 : X.code.numCrossings = 0 := (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
  have h0' : Y.code.numCrossings = 0 := (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
  have := (hgen X.marking Y.marking).2 (-q) (by linarith)
  obtain rfl : p = (χ : ZMod 2) + X.code.numCrossings + Y.code.numCrossings := by
    simp [h0, h0', hp]
  exact eq_zero_of_subsingleton hf hin

/-- Classes of the parity and degree of a generator are the multiples of one that is not zero. -/
theorem exists_eq_smul_of_hasGenerator (hG : HasGenerator n X.code Y.code χ) {f f₀ : X ⟶ Y}
    (hf₀ : IsHomogeneousClass p q f₀) (h₀ : f₀ ≠ 0) (hf : IsHomogeneousClass p q f)
    (hp : p = (χ : ZMod 2)) (hq : q = (1 - (n : ℤ)) * χ) : ∃ c : ℚ, f = c • f₀ := by
  obtain ⟨hin, hgen⟩ := hG
  have h0 : X.code.numCrossings = 0 := (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
  have h0' : Y.code.numCrossings = 0 := (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
  obtain ⟨⟨e⟩, -⟩ := hgen X.marking Y.marking
  have key : ∀ (P : ZMod 2) (s : ℤ), P = p → s = -q → ((X.marking.tangleComplex n rfl ⟶
      ((MatrixFactorization.shiftFunctor n _ P s).mapHomotopyCategory (ComplexShape.up ℤ)).obj
        (Y.marking.tangleComplex n hin)) ≃+ ℚ) → ∃ g, X.marking.IsStateMorphism Y.marking n p q g ∧
      ¬ X.marking.IsStateNull Y.marking n p q g ∧ ∀ g', X.marking.IsStateMorphism
          Y.marking n p q g' →
        ∃ r : ℚ, X.marking.IsStateNull Y.marking n p q (g' + r • g) := fun P s hP hs e => by
    subst hP hs
    exact exists_stateGenerator rfl hin e
  obtain ⟨g, hg, -, hline⟩ := key _ _ (by simp [h0, h0', hp]) (by rw [hq]; ring) e
  have hgm : X.marking.IsTotalMorphism Y.marking n p q g := ⟨hg.1, hg.2.1⟩
  have hcls : ∀ f : X ⟶ Y, IsHomogeneousClass p q f → ∃ r : ℚ, f = r • ofMap g hgm.mem := by
    rintro _ ⟨g', hg', rfl⟩
    obtain ⟨r, hr⟩ := hline g' hg'.isStateMorphism
    refine ⟨-r, ?_⟩
    have hm : X.marking.IsTotalMorphism Y.marking n p q (g' + r • g) :=
      ⟨hg'.1.add (hg.1.smul r), by
        rw [LinearMap.comp_add, LinearMap.add_comp, hg'.2, comp_smul_rat, hg.2.1, smul_add,
          LinearMap.smul_comp, smul_comm]⟩
    have hz := ofMap_eq_zero hm hr.isTotalNull
    rw [eq_neg_of_add_eq_zero_left (a := ofMap g' hg'.mem) (b := r • ofMap g hgm.mem)
      (by rw [smul_ofMap, ofMap_add]; exact hz), neg_smul]
  obtain ⟨r₀, rfl⟩ := hcls f₀ hf₀
  obtain ⟨r, rfl⟩ := hcls f hf
  have hr : r₀ ≠ 0 := fun h => h₀ (by rw [h, zero_smul])
  exact ⟨r / r₀, by rw [smul_smul, div_mul_cancel₀ r hr]⟩

end Codes

/-- Each dot of the source is carried to one of the target. -/
def DotsGoToDots (f : X ⟶ Y) : Prop :=
  ∀ m, ∃ m', dot X (X.marking.pointVariable m) ≫ f = f ≫ dot Y (Y.marking.pointVariable m')

/-- Each dot of the target is carried from one of the source. -/
def DotsComeFromDots (f : X ⟶ Y) : Prop :=
  ∀ m', ∃ m, dot X (X.marking.pointVariable m) ≫ f = f ≫ dot Y (Y.marking.pointVariable m')

/-- Along a map into which `y` slides to the marks a polynomial becomes its diagonal at `y`. -/
theorem comp_dot {A : TotalClasses b n} {y : End A} {G : A ⟶ X}
    (hG : ∀ m, G ≫ dot X (X.marking.pointVariable m) = y ≫ G) (P : X.marking.Ring) :
    G ≫ dot X P = Polynomial.aeval y (X.marking.diagonal P) ≫ G := by
  induction P using X.marking.induction_pointVariable with
  | hC a =>
    rw [dot_C_C, diagonal_C, boundaryDiagonal_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Linear.smul_comp, Linear.comp_smul]
    simp [End.one_def]
  | hadd p q hp hq =>
    rw [map_add, map_add, map_add, Preadditive.comp_add, hp, hq, Preadditive.add_comp]
  | hmul p m hp =>
    rw [map_mul, map_mul, map_mul, diagonal_pointVariable, Polynomial.aeval_X, End.mul_def,
      ← Category.assoc, hG, Category.assoc, hp, ← Category.assoc]
    exact congrArg (· ≫ G) (End.mul_def _ _).symm

lemma op_pow {A : TotalClasses b n} (y : End A) :
    ∀ e : ℕ, (y ^ e : End A).op = ((show End (op A) from y.op) ^ e)
  | 0 => rfl
  | e + 1 => by rw [pow_succ', pow_succ, End.mul_def, End.mul_def, op_comp, op_pow y e]

section Arc

variable {T₀ T T' : VirtualTangleDiagram b} [IsEmpty (Fin T₀.numCrossings)]
  [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
  (h₀ : AddsCircles T₀ T) (h₀' : AddsCircles T₀ T')

/-- The stage of a code of circles and an arc with the unit of its circles. -/
abbrev unitStage : AbsorbingStage (ofCode n T₀) :=
  stage (unit h₀)

/-- Its stage in the opposite category, with the trace of its circles. -/
abbrev counitStage (hn : 1 ≤ n) : AbsorbingStage (op (ofCode n T₀)) :=
  ⟨op (ofCode n T), (fun f : End (ofCode n T) => f.op) '' dots (ofCode n T), (counit h₀ hn).op⟩

lemma isHomogeneousClass_unit : IsHomogeneousClass (T.numFreeCircles : ZMod 2)
    ((1 - n) * T.numFreeCircles) (unit h₀ : ofCode n T₀ ⟶ _) :=
  ⟨_, h₀.isTotalMorphism_circlesUnit, rfl⟩

lemma isHomogeneousClass_counit (hn : 1 ≤ n) : IsHomogeneousClass (T.numFreeCircles : ZMod 2)
    ((1 - n) * T.numFreeCircles) (counit h₀ hn) :=
  ⟨_, h₀.isTotalMorphism_circlesCounit hn, rfl⟩

lemma unit_ne_zero (hn : 1 ≤ n) : (unit h₀ : ofCode n T₀ ⟶ _) ≠ 0 := fun h =>
  unit_comp_dot_ne_zero h₀ 1 (e := 0) hn (by simp) (by rw [h, Limits.zero_comp])

lemma counit_ne_zero (hn : 1 ≤ n) : counit h₀ hn ≠ 0 := fun h =>
  dot_comp_counit_ne_zero h₀ hn 1 (e := 0) hn (by simp) (by rw [h, Limits.comp_zero])

lemma exists_eq_smul_unit (hn : 1 ≤ n) {G : ofCode n T₀ ⟶ ofCode n T} {p : ZMod 2} {q : ℤ}
    (hG : IsHomogeneousClass p q G) (hp : p = (T.numFreeCircles : ZMod 2))
    (hq : q = (1 - (n : ℤ)) * T.numFreeCircles) :
    ∃ c : ℚ, G = c • unit h₀ := by
  subst hp hq
  have : IsEmpty (minimal T₀).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have : IsEmpty (minimal T).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  exact exists_eq_smul_of_hasGenerator
    (hasGenerator_of_partner_eq hn h₀.isInward_eq.symm h₀.boundaryPartner_eq.symm)
    (isHomogeneousClass_unit h₀) (unit_ne_zero h₀ hn) hG
    (by simp [h₀.numFreeCircles_eq]) (by simp [h₀.numFreeCircles_eq])

lemma exists_eq_smul_counit (hn : 1 ≤ n) {G : ofCode n T ⟶ ofCode n T₀} {p : ZMod 2} {q : ℤ}
    (hG : IsHomogeneousClass p q G) (hp : p = (T.numFreeCircles : ZMod 2))
    (hq : q = (1 - (n : ℤ)) * T.numFreeCircles) :
    ∃ c : ℚ, G = c • counit h₀ hn := by
  subst hp hq
  have : IsEmpty (minimal T₀).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have : IsEmpty (minimal T).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  exact exists_eq_smul_of_hasGenerator
    (hasGenerator_of_partner_eq hn h₀.isInward_eq h₀.boundaryPartner_eq)
    (isHomogeneousClass_counit h₀ hn) (counit_ne_zero h₀ hn) hG
    (by simp [h₀.numFreeCircles_eq]) (by simp [h₀.numFreeCircles_eq])

variable {y : End (ofCode n T₀)} {h : ofCode n T ⟶ ofCode n T'} {g : ofCode n T' ⟶ ofCode n T}
  {p : ZMod 2} {q : ℤ} {e : ℕ} {a : ℚ}

/-- A map that takes bottom degree to bottom degree, such as a birth or a merge, and makes with a
map back a multiplication below `tⁿ` raises by zero. -/
theorem raisesExponent_of_bottom (hn : 1 ≤ n) (hh : IsHomogeneousClass p q h)
    (hp : (T.numFreeCircles : ZMod 2) + p = T'.numFreeCircles)
    (hq : (1 - (n : ℤ)) * T.numFreeCircles + q = (1 - n) * T'.numFreeCircles)
    (hdot : DotsGoToDots h) {P : (minimal T).Ring} (he : e < n)
    (hP : ((minimal T).diagonal P).coeff e ≠ 0) (hg : h ≫ g = dot (ofCode n T) P) :
    AbsorbingStage.RaisesExponent y (S := unitStage h₀) (S' := unitStage h₀') h 0 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_unit h₀' hn ((isHomogeneousClass_unit h₀).comp hh) hp hq
  refine AbsorbingStage.raisesExponent_zero ?_ (fun h0 => ?_) hc
  · rintro _ ⟨m, rfl⟩
    obtain ⟨m', hm'⟩ := hdot m
    exact ⟨_, ⟨m', rfl⟩, hm'⟩
  · refine unit_comp_dot_ne_zero h₀ P he hP ?_
    rw [← hg, ← Category.assoc, hc, h0, zero_smul, Limits.zero_comp]

/-- A map with a map back of bottom degree that makes with it a multiplication of diagonal
`a tᵉ`, such as a split, raises by `e`. -/
theorem raisesExponent_of_top (hn : 1 ≤ n) (hg : IsHomogeneousClass p q g)
    (hp : (T'.numFreeCircles : ZMod 2) + p = T.numFreeCircles)
    (hq : (1 - (n : ℤ)) * T'.numFreeCircles + q = (1 - n) * T.numFreeCircles)
    (hdot : DotsGoToDots h) {P : (minimal T').Ring} (he : e < n) (ha : a ≠ 0)
    (hP : (minimal T').diagonal P = Polynomial.C a * Polynomial.X ^ e)
    (hgh : g ≫ h = dot (ofCode n T') P) :
    AbsorbingStage.RaisesExponent y (S := unitStage h₀) (S' := unitStage h₀') h e := by
  obtain ⟨c, hc⟩ := exists_eq_smul_unit h₀ hn ((isHomogeneousClass_unit h₀').comp hg) hp hq
  have hc0 : c ≠ 0 := fun h0 => unit_comp_dot_ne_zero h₀' P he
    (by rw [hP, Polynomial.coeff_C_mul_X_pow, if_pos rfl]; exact ha)
    (by rw [← hgh, ← Category.assoc, hc, h0, zero_smul, Limits.zero_comp])
  refine AbsorbingStage.raisesExponent_of_reverse ?_ g hc0 ha hc fun F hF => ?_
  · rintro _ ⟨m, rfl⟩
    obtain ⟨m', hm'⟩ := hdot m
    exact ⟨_, ⟨m', rfl⟩, hm'⟩
  · rw [← Category.assoc, hgh, dot_comp hF, hP, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, ← Algebra.smul_def, Linear.comp_smul]

/-- In the opposite category a map that takes bottom degree to bottom degree, such as a death or a
split, and makes with a map back a multiplication below `tⁿ` raises by zero. -/
theorem raisesExponent_op_of_bottom (hn : 1 ≤ n) (hh : IsHomogeneousClass p q h)
    (hp : p + (T'.numFreeCircles : ZMod 2) = T.numFreeCircles)
    (hq : q + (1 - (n : ℤ)) * T'.numFreeCircles = (1 - n) * T.numFreeCircles)
    (hdot : DotsComeFromDots h) {P : (minimal T').Ring} (he : e < n)
    (hP : ((minimal T').diagonal P).coeff e ≠ 0) (hg : g ≫ h = dot (ofCode n T') P) :
    AbsorbingStage.RaisesExponent y.op (S := counitStage h₀' hn) (S' := counitStage h₀ hn)
      h.op 0 := by
  obtain ⟨c, hc⟩ := exists_eq_smul_counit h₀ hn (hh.comp (isHomogeneousClass_counit h₀' hn)) hp hq
  refine AbsorbingStage.raisesExponent_zero ?_ (fun h0 => ?_) (congrArg Quiver.Hom.op hc)
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    obtain ⟨m', hm'⟩ := hdot m
    exact ⟨_, ⟨_, ⟨m', rfl⟩, rfl⟩, (congrArg Quiver.Hom.op hm').symm⟩
  · refine dot_comp_counit_ne_zero h₀' hn P he hP ?_
    rw [← hg, Category.assoc, hc, h0, zero_smul, Limits.comp_zero]

/-- In the opposite category a map with a map back of bottom degree that makes with it a
multiplication of diagonal `a tᵉ`, such as a merge, raises by `e`. -/
theorem raisesExponent_op_of_top (hn : 1 ≤ n) (hg : IsHomogeneousClass p q g)
    (hp : p + (T.numFreeCircles : ZMod 2) = T'.numFreeCircles)
    (hq : q + (1 - (n : ℤ)) * T.numFreeCircles = (1 - n) * T'.numFreeCircles)
    (hdot : DotsComeFromDots h) {P : (minimal T).Ring} (he : e < n) (ha : a ≠ 0)
    (hP : (minimal T).diagonal P = Polynomial.C a * Polynomial.X ^ e)
    (hhg : h ≫ g = dot (ofCode n T) P) :
    AbsorbingStage.RaisesExponent y.op (S := counitStage h₀' hn) (S' := counitStage h₀ hn)
      h.op e := by
  obtain ⟨c, hc⟩ := exists_eq_smul_counit h₀' hn (hg.comp (isHomogeneousClass_counit h₀ hn)) hp hq
  have hc0 : c ≠ 0 := fun h0 => dot_comp_counit_ne_zero h₀ hn P he
    (by rw [hP, Polynomial.coeff_C_mul_X_pow, if_pos rfl]; exact ha)
    (by rw [← hhg, Category.assoc, hc, h0, zero_smul, Limits.comp_zero])
  refine AbsorbingStage.raisesExponent_of_reverse ?_ g.op hc0 ha (congrArg Quiver.Hom.op hc)
    fun F hF => ?_
  · rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    obtain ⟨m', hm'⟩ := hdot m
    exact ⟨_, ⟨_, ⟨m', rfl⟩, rfl⟩, (congrArg Quiver.Hom.op hm').symm⟩
  · have hs : ∀ m, F.unop ≫ dot (ofCode n T) ((minimal T).pointVariable m) = y ≫ F.unop :=
      fun m => congrArg Quiver.Hom.unop (hF _ ⟨_, ⟨m, rfl⟩, rfl⟩)
    apply Quiver.Hom.unop_inj
    show (F.unop ≫ h) ≫ g = _
    rw [Category.assoc, hhg, comp_dot hs, hP, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, ← Algebra.smul_def, Linear.smul_comp, ← op_pow]
    rfl

/-- Maps of the parity opposite to that of the circles and of degree at most `n - 1` above the
smallest are null. -/
lemma eq_zero_of_one_arc (hn : 1 ≤ n) (hin : T'.isInward = T.isInward)
    (hpartner : boundaryPartner T' = boundaryPartner T) (hone : numArcs T.isInward = 1)
    (hh : IsHomogeneousClass p q h)
    (hp : p = (T.numFreeCircles : ZMod 2) + T'.numFreeCircles + 1)
    (hq : q ≤ (1 - (n : ℤ)) * (T.numFreeCircles + T'.numFreeCircles) + (n - 1)) : h = 0 := by
  have : IsEmpty (minimal T).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have : IsEmpty (minimal T').MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have := subsingleton_hom_of_one_arc hn hin hpartner hone (minimal T) (minimal T') hp (s := -q)
    (by linarith)
  exact eq_zero_of_subsingleton hh hin

include h₀ in
/-- A class from the bare arc that is not zero is not of a parity and degree that vanish. -/
lemma not_forced_unit (hn : 1 ≤ n) (hone : numArcs T₀.isInward = 1) {p : ZMod 2} {q : ℤ}
    {G : ofCode n T₀ ⟶ ofCode n T} (hG : IsHomogeneousClass p q G) (h0 : G ≠ 0) :
    ¬ (p = (T.numFreeCircles : ZMod 2) ∧ q < (1 - (n : ℤ)) * T.numFreeCircles) ∧
      ¬ (p = (T.numFreeCircles : ZMod 2) + 1 ∧
        q ≤ (1 - (n : ℤ)) * T.numFreeCircles + (n - 1)) := by
  have : IsEmpty (minimal T₀).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have : IsEmpty (minimal T).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  refine ⟨fun ⟨hp, hq⟩ => h0 (eq_zero_of_hasGenerator
    (hasGenerator_of_partner_eq hn h₀.isInward_eq.symm h₀.boundaryPartner_eq.symm) hG
      (by simp [hp, h₀.numFreeCircles_eq]) (by simpa [h₀.numFreeCircles_eq] using hq)),
    fun ⟨hp, hq⟩ => h0 (eq_zero_of_one_arc hn h₀.isInward_eq.symm h₀.boundaryPartner_eq.symm hone
      hG (by simp [hp, h₀.numFreeCircles_eq]) (by simpa [h₀.numFreeCircles_eq] using hq))⟩

include h₀ in
/-- A class to the bare arc that is not zero is not of a parity and degree that vanish. -/
lemma not_forced_counit (hn : 1 ≤ n) (hone : numArcs T₀.isInward = 1) {p p' : ZMod 2} {q q' : ℤ}
    {G : ofCode n T ⟶ ofCode n T₀} (hG : IsHomogeneousClass p q G) (ep : p = p') (eq : q = q')
    (h0 : G ≠ 0) :
    ¬ (p' = (T.numFreeCircles : ZMod 2) ∧ q' < (1 - (n : ℤ)) * T.numFreeCircles) ∧
      ¬ (p' = (T.numFreeCircles : ZMod 2) + 1 ∧
        q' ≤ (1 - (n : ℤ)) * T.numFreeCircles + (n - 1)) := by
  subst ep eq
  have : IsEmpty (minimal T₀).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  have : IsEmpty (minimal T).MarklessCircle := ⟨fun f => Nat.one_ne_zero f.2⟩
  refine ⟨fun ⟨hp, hq⟩ => h0 (eq_zero_of_hasGenerator
    (hasGenerator_of_partner_eq hn h₀.isInward_eq h₀.boundaryPartner_eq) hG
      (by simp [hp, h₀.numFreeCircles_eq]) (by simpa [h₀.numFreeCircles_eq] using hq)),
    fun ⟨hp, hq⟩ => h0 (eq_zero_of_one_arc hn h₀.isInward_eq h₀.boundaryPartner_eq
      (h₀.isInward_eq ▸ hone) hG (by simp [hp, h₀.numFreeCircles_eq])
      (by simpa [h₀.numFreeCircles_eq] using hq))⟩

end Arc

/-- Two maps back and forth of parity `j ≤ 1` and degree `(n - 1) j` between `k` and `k'` circles,
neither of which is forced to vanish from or to the bottom: one of them takes bottom to bottom. -/
lemma bottom_or_bottom (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ 1) (k k' : ℕ)
    (h : ¬ ((k : ZMod 2) + j = k' ∧ (1 - (n : ℤ)) * k + (n - 1) * j < (1 - n) * k') ∧
      ¬ ((k : ZMod 2) + j = k' + 1 ∧ (1 - (n : ℤ)) * k + (n - 1) * j ≤ (1 - n) * k' + (n - 1)))
    (h' : ¬ ((k' : ZMod 2) + j = k ∧ (1 - (n : ℤ)) * k' + (n - 1) * j < (1 - n) * k) ∧
      ¬ ((k' : ZMod 2) + j = k + 1 ∧ (1 - (n : ℤ)) * k' + (n - 1) * j ≤ (1 - n) * k + (n - 1))) :
    (k : ZMod 2) + j = k' ∧ (1 - (n : ℤ)) * k + (n - 1) * j = (1 - n) * k' ∨
      (k' : ZMod 2) + j = k ∧ (1 - (n : ℤ)) * k' + (n - 1) * j = (1 - n) * k := by
  have hN : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hj' : (j : ℤ) ≤ 1 := by exact_mod_cast hj
  have hswap : ∀ x y z w : ZMod 2, x + y = z + w → z + y = x + w := by decide
  rcases (show ∀ x y : ZMod 2, x = y ∨ x = y + 1 by decide) ((k : ZMod 2) + j) k' with hev | hod
  · have hev' : (k' : ZMod 2) + j = k := by simpa using hswap _ _ _ 0 (by simpa using hev)
    have a₁ := not_lt.1 fun hlt => h.1 ⟨hev, hlt⟩
    have a₂ := not_lt.1 fun hlt => h'.1 ⟨hev', hlt⟩
    rcases hN.eq_or_lt with h0 | hpos
    · exact .inl ⟨hev, by rw [show (1 : ℤ) - n = 0 by omega, ← h0]; ring⟩
    have b₁ : (0 : ℤ) ≤ j + k' - k := by nlinarith
    have b₂ : (0 : ℤ) ≤ j + k - k' := by nlinarith
    have hne : k' = k → j = 0 := by
      rintro rfl
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with hj0 | rfl
      · exact hj0
      · simp at hev
    rcases (show (k : ℤ) = j + k' ∨ (k' : ℤ) = j + k by omega) with e | e
    · exact .inl ⟨hev, by rw [e]; ring⟩
    · exact .inr ⟨hev', by rw [e]; ring⟩
  · exfalso
    rcases le_total k' k with hle | hle
    · refine h.2 ⟨hod, ?_⟩
      nlinarith [(Int.ofNat_le.2 hle : (k' : ℤ) ≤ k)]
    · refine h'.2 ⟨hswap _ _ _ _ hod, ?_⟩
      nlinarith [(Int.ofNat_le.2 hle : (k : ℤ) ≤ k')]

section Steps

variable {T₀ T T' : VirtualTangleDiagram b} [IsEmpty (Fin T₀.numCrossings)]
  [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
  (h₀ : AddsCircles T₀ T) (h₀' : AddsCircles T₀ T') {y : End (ofCode n T₀)}
  {h : ofCode n T ⟶ ofCode n T'} {g : ofCode n T' ⟶ ofCode n T} {j : ℕ} {a a' : ℚ}
  {P : (minimal T).Ring} {P' : (minimal T').Ring} (hn : 1 ≤ n)
  (hone : numArcs T₀.isInward = 1) (hj : j ≤ 1)
  (hh : IsHomogeneousClass (j : ZMod 2) (((n : ℤ) - 1) * j) h)
  (hg : IsHomogeneousClass (j : ZMod 2) (((n : ℤ) - 1) * j) g) (ha : a ≠ 0) (ha' : a' ≠ 0)
  (hP : (minimal T).diagonal P = Polynomial.C a * Polynomial.X ^ ((n - 1) * j))
  (hP' : (minimal T').diagonal P' = Polynomial.C a' * Polynomial.X ^ ((n - 1) * j))
  (hhg : h ≫ g = dot (ofCode n T) P) (hgh : g ≫ h = dot (ofCode n T') P')

include h₀ h₀' hn hone hj hh hg ha ha' hP hP' hhg hgh in
/-- **An isotopy or a saddle raises by an amount known from its degree**, where the dots of its
source go to dots. -/
theorem exists_raisesExponent (hdot : DotsGoToDots h) :
    ∃ i : ℕ, AbsorbingStage.RaisesExponent y (S := unitStage h₀) (S' := unitStage h₀') h i ∧
      2 * (i : ℤ) = ((n : ℤ) - 1) * j + (1 - n) * (T.numFreeCircles - T'.numFreeCircles) := by
  have he : (n - 1) * j < n := (Nat.mul_le_mul_left _ hj).trans_lt (by omega)
  have hc : ((minimal T).diagonal P).coeff ((n - 1) * j) ≠ 0 := by
    rw [hP, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    exact ha
  have hc' : ((minimal T').diagonal P').coeff ((n - 1) * j) ≠ 0 := by
    rw [hP', Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    exact ha'
  have hG : unit h₀ ≫ h ≠ 0 := fun h0 => unit_comp_dot_ne_zero h₀ P he hc
    (by rw [← hhg, ← Category.assoc, h0, Limits.zero_comp])
  have hH : unit h₀' ≫ g ≠ 0 := fun h0 => unit_comp_dot_ne_zero h₀' P' he hc'
    (by rw [← hgh, ← Category.assoc, h0, Limits.zero_comp])
  rcases bottom_or_bottom hn hj _ _
    (not_forced_unit h₀' hn hone ((isHomogeneousClass_unit h₀).comp hh) hG)
    (not_forced_unit h₀ hn hone ((isHomogeneousClass_unit h₀').comp hg) hH) with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine ⟨0, raisesExponent_of_bottom h₀ h₀' hn hh hp hq hdot he hc hhg, ?_⟩
    push_cast
    linarith
  · refine ⟨(n - 1) * j, raisesExponent_of_top h₀ h₀' hn hg hp hq hdot he ha' hP' hgh, ?_⟩
    push_cast [Nat.cast_sub hn]
    linarith

include h₀ h₀' hn hone hj hh hg ha ha' hP hP' hhg hgh in
/-- The same in the opposite category, where the dots of the target come from dots. -/
theorem exists_raisesExponent_op (hdot : DotsComeFromDots h) :
    ∃ i : ℕ, AbsorbingStage.RaisesExponent y.op (S := counitStage h₀' hn) (S' := counitStage h₀ hn)
        h.op i ∧
      2 * (i : ℤ) = ((n : ℤ) - 1) * j + (1 - n) * (T'.numFreeCircles - T.numFreeCircles) := by
  have he : (n - 1) * j < n := (Nat.mul_le_mul_left _ hj).trans_lt (by omega)
  have hc : ((minimal T).diagonal P).coeff ((n - 1) * j) ≠ 0 := by
    rw [hP, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    exact ha
  have hc' : ((minimal T').diagonal P').coeff ((n - 1) * j) ≠ 0 := by
    rw [hP', Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    exact ha'
  have hG : g ≫ counit h₀ hn ≠ 0 := fun h0 => dot_comp_counit_ne_zero h₀ hn P he hc
    (by rw [← hhg, Category.assoc, h0, Limits.comp_zero])
  have hH : h ≫ counit h₀' hn ≠ 0 := fun h0 => dot_comp_counit_ne_zero h₀' hn P' he hc'
    (by rw [← hgh, Category.assoc, h0, Limits.comp_zero])
  rcases bottom_or_bottom hn hj _ _
    (not_forced_counit h₀' hn hone (hg.comp (isHomogeneousClass_counit h₀ hn)) (add_comm _ _)
      (add_comm _ _) hG)
    (not_forced_counit h₀ hn hone (hh.comp (isHomogeneousClass_counit h₀' hn)) (add_comm _ _)
      (add_comm _ _) hH) with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine ⟨(n - 1) * j, raisesExponent_op_of_top h₀ h₀' hn hg ((add_comm _ _).trans hp)
      ((add_comm _ _).trans hq) hdot he ha hP hhg, ?_⟩
    push_cast [Nat.cast_sub hn]
    linarith
  · refine ⟨0, raisesExponent_op_of_bottom h₀ h₀' hn hh ((add_comm _ _).trans hp)
      ((add_comm _ _).trans hq) hdot he hc' hgh, ?_⟩
    push_cast
    linarith

end Steps

end TotalClasses

end Canon.LinkHomology.KhovanovRozansky

end
