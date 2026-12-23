import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Absorbing
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.TotalClasses
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The polynomials in the marks act on the classes of maps, and a test for non-null classes

A polynomial in the marks of a code acts on the chains by multiplication and so on the classes of
maps. Making all marks one variable `t` reads from a linear map of chains, at a chain whose
differential has coefficients in boundary points that then lie in `(tⁿ)`, the coefficients of
degree below `n` at a set of rows. Where the differentials of the target lie in `(tⁿ)` too these
vanish on null maps, so they show that a class is not zero.

## Main definitions

* `Marking.diagonal`: all marks become one variable;
* `TotalClasses.dot`: the action of the polynomials in the marks.

## Main results

* `TotalClasses.dot_comp`: along a map that slides the marks a polynomial becomes its diagonal;
* `TotalClasses.ofMap_ne_zero_of_coeff`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {b n : ℕ}

namespace Marking

variable {D D' : VirtualTangleDiagram b} (μ : Marking D) (μ' : Marking D')

/-- All boundary points become one variable. -/
def boundaryDiagonal : MvPolynomial (Fin b) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun _ => Polynomial.X

/-- All marks and boundary points become one variable. -/
def diagonal : μ.Ring →+* Polynomial ℚ :=
  eval₂Hom boundaryDiagonal fun _ => Polynomial.X

@[simp] lemma diagonal_C (p : MvPolynomial (Fin b) ℚ) :
    μ.diagonal (C p) = boundaryDiagonal p := by
  simp [diagonal]

@[simp] lemma diagonal_X (m : μ.InternalMark) : μ.diagonal (X m) = Polynomial.X := by
  simp [diagonal]

@[simp] lemma boundaryDiagonal_C (a : ℚ) : boundaryDiagonal (b := b) (C a) = Polynomial.C a := by
  simp [boundaryDiagonal]

@[simp] lemma boundaryDiagonal_X (j : Fin b) : boundaryDiagonal (X j) = Polynomial.X := by
  simp [boundaryDiagonal]

/-- The variable of a mark or boundary point. -/
def pointVariable : μ.InternalMark ⊕ Fin b → μ.Ring :=
  Sum.elim X fun j => C (X j)

lemma diagonal_pointVariable (m : μ.InternalMark ⊕ Fin b) :
    μ.diagonal (μ.pointVariable m) = Polynomial.X := by
  rcases m with m | j <;> simp [pointVariable]

lemma induction_pointVariable {M : μ.Ring → Prop} (hC : ∀ a : ℚ, M (C (C a)))
    (hadd : ∀ p q, M p → M q → M (p + q))
    (hmul : ∀ p m, M p → M (p * μ.pointVariable m)) (P : μ.Ring) : M P := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    induction p using MvPolynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
    | mul_X p j hp => rw [map_mul]; exact hmul _ (.inr j) hp
  | add p q hp hq => exact hadd _ _ hp hq
  | mul_X p m hp => exact hmul _ (.inl m) hp

/-- Multiplication by a polynomial in the marks. -/
def scaleBy (P : μ.Ring) : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ.StateChain :=
  DistribSMul.toLinearMap (MvPolynomial (Fin b) ℚ) μ.StateChain P

@[simp] lemma scaleBy_apply (P : μ.Ring) (v : μ.StateChain) : μ.scaleBy P v = P • v :=
  rfl

lemma isStateHomogeneous_iff {v : μ.StateChain} {p : ZMod 2} {i j : ℤ} :
    μ.IsStateHomogeneous n v p i j ↔ ∀ s S, (v s S ≠ 0 → (S.card : ZMod 2) = p ∧ height D s = i) ∧
      HasTotalDegree (v s S)
        (j - ((∑ r ∈ S, μ.rowDegree n s r) - s.card + quantumShift D n s)) := by
  refine ⟨fun h s S => ⟨fun hne => ?_, fun a e he => ?_⟩, fun h s S a e he => ?_⟩
  · obtain ⟨a, ha⟩ := exists_coeff_ne_zero hne
    obtain ⟨e, he⟩ := exists_coeff_ne_zero ha
    exact ⟨(h s S a e he).1, (h s S a e he).2.1⟩
  · have := (h s S a e he).2.2
    rw [stateDegree] at this
    omega
  · have hne : v s S ≠ 0 := fun h0 => he (by simp [h0])
    have := (h s S).2 a e he
    refine ⟨((h s S).1 hne).1, ((h s S).1 hne).2, ?_⟩
    rw [stateDegree]
    omega

/-- Multiplication by a polynomial of degree `d` is a morphism of that degree. -/
lemma isTotalMorphism_scaleBy {P : μ.Ring} {d : ℤ} (hP : HasTotalDegree P d) :
    μ.IsTotalMorphism μ n 0 d (μ.scaleBy P) := by
  refine ⟨fun p₀ i j v hv => (isStateHomogeneous_iff μ).2 fun s S => ⟨fun hne => ?_, ?_⟩, ?_⟩
  · rw [add_zero, add_zero]
    exact ((μ.isStateHomogeneous_iff.1 hv s S).1 fun h => hne (by simp [h]))
  · exact (hP.mul (μ.isStateHomogeneous_iff.1 hv s S).2).congr (by ring)
  · refine LinearMap.ext fun v => funext fun s => ?_
    simp [stateTotal_apply]

lemma hasTotalDegree_pointVariable (m : μ.InternalMark ⊕ Fin b) :
    HasTotalDegree (μ.pointVariable m) 2 := by
  rcases m with m | j
  exacts [hasTotalDegree_X _, hasTotalDegree_C_X _]

lemma scaleBy_mem (P : μ.Ring) : μ.scaleBy P ∈ μ.totalMorphisms μ n := by
  induction P using μ.induction_pointVariable with
  | hC a =>
    have : μ.scaleBy (C (C a)) = a • LinearMap.id := LinearMap.ext fun v =>
      (algebraMap_smul μ.Ring a v : algebraMap ℚ μ.Ring a • v = a • v)
    rw [this]
    exact Submodule.smul_mem _ a id_mem_totalMorphisms
  | hadd p q hp hq =>
    have : μ.scaleBy (p + q) = μ.scaleBy p + μ.scaleBy q :=
      LinearMap.ext fun v => add_smul p q v
    rw [this]
    exact add_mem hp hq
  | hmul p m hp =>
    have : μ.scaleBy (p * μ.pointVariable m) = μ.scaleBy p ∘ₗ μ.scaleBy (μ.pointVariable m) :=
      LinearMap.ext fun v => mul_smul p _ v
    rw [this]
    exact comp_mem_totalMorphisms hp (μ.isTotalMorphism_scaleBy
        (μ.hasTotalDegree_pointVariable m)).mem

variable {μ μ'}

/-- Where the differential of `v` has boundary coefficients that become divisible by `tⁿ`, and so
do the two columns of the target, null maps have no coefficient below `tⁿ` at the image of `v`. -/
lemma coeff_diagonal_eq_zero {g : μ.StateChain →ₗ[MvPolynomial (Fin b) ℚ] μ'.StateChain}
    (hg : g ∈ μ.totalNulls μ' n) {v : μ.StateChain}
    (hv : ∃ (ι : Type) (s : Finset ι) (c : ι → MvPolynomial (Fin b) ℚ) (w : ι → μ.StateChain),
      (∀ i ∈ s, Polynomial.X ^ n ∣ boundaryDiagonal (c i)) ∧
        μ.stateTotal n v = ∑ i ∈ s, c i • w i)
    (hrow : ∀ t r, Polynomial.X ^ n ∣ μ'.diagonal (μ'.first n t r) ∧
      Polynomial.X ^ n ∣ μ'.diagonal (μ'.second t r))
    (t : Finset (Fin D'.numCrossings)) (S : Finset (Fin μ'.numRows)) :
    Polynomial.X ^ n ∣ μ'.diagonal (g v t S) := by
  obtain ⟨ι, s, c, w, hc, hd⟩ := hv
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨p, q, -, K, -, rfl⟩ := h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, Pi.add_apply,
      map_add]
    suffices hK : Polynomial.X ^ n ∣ μ'.diagonal (K (μ.stateTotal n v) t S) by
      refine dvd_add ?_ (by
        rcases neg_one_pow_eq_or ℤ p.val with e | e <;>
          simp only [e, one_smul, neg_smul, Pi.neg_apply, map_neg, dvd_neg, hK])
      rw [stateTotal_apply, koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply,
        map_sum]
      refine Finset.dvd_sum fun r _ => ?_
      simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
      split_ifs
      exacts [(hrow t r).1, (hrow t r).2]
    rw [hd, map_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.dvd_sum fun i hi => ?_
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_C_mul, map_mul, diagonal_C]
    exact dvd_mul_of_dvd_left (hc i hi) _
  | zero => simp
  | add x y _ _ hx hy => simpa using dvd_add hx hy
  | smul r x _ hx =>
    have : μ'.diagonal ((r • x) v t S) = Polynomial.C r * μ'.diagonal (x v t S) := by
      rw [LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, map_mul]
      exact congrArg (· * _) ((μ'.diagonal_C _).trans (boundaryDiagonal_C r))
    rw [this]
    exact dvd_mul_of_dvd_right hx _

end Marking

namespace TotalClasses

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

open Marking

variable {X Y : TotalClasses b n}

lemma ofMap_congr {g g' : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain}
    (hg : g ∈ X.marking.totalMorphisms Y.marking n) (hg' : g' ∈
        X.marking.totalMorphisms Y.marking n)
    (h : g = g') : ofMap g hg = ofMap g' hg' := by
  subst h
  rfl

lemma id_eq_ofMap (X : TotalClasses b n) : 𝟙 X = ofMap LinearMap.id id_mem_totalMorphisms :=
  rfl

lemma ofMap_add {g g' : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain}
    (hg : g ∈ X.marking.totalMorphisms Y.marking n)
    (hg' : g' ∈ X.marking.totalMorphisms Y.marking n) :
    ofMap g hg + ofMap g' hg' = ofMap (g + g') (add_mem hg hg') :=
  rfl

lemma ofMap_zero : ofMap (0 : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain)
    (zero_mem _) = (0 : X ⟶ Y) :=
  rfl

lemma smul_ofMap (a : ℚ)
    {g : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain}
    (hg : g ∈ X.marking.totalMorphisms Y.marking n) :
    a • ofMap g hg = ofMap (a • g) (Submodule.smul_mem _ a hg) :=
  rfl

/-- A class with a coefficient below `tⁿ` at a chain of the kind tested is not zero. -/
theorem ofMap_ne_zero_of_coeff
    {g : X.marking.StateChain →ₗ[MvPolynomial (Fin b) ℚ] Y.marking.StateChain}
    (hg : g ∈ X.marking.totalMorphisms Y.marking n) {v : X.marking.StateChain}
    (hv : ∃ (ι : Type) (s : Finset ι) (c : ι → MvPolynomial (Fin b) ℚ)
      (w : ι → X.marking.StateChain), (∀ i ∈ s, Polynomial.X ^ n ∣ boundaryDiagonal (c i)) ∧
        X.marking.stateTotal n v = ∑ i ∈ s, c i • w i)
    (hrow : ∀ t r, Polynomial.X ^ n ∣ Y.marking.diagonal (Y.marking.first n t r) ∧
      Polynomial.X ^ n ∣ Y.marking.diagonal (Y.marking.second t r))
    {t : Finset (Fin Y.code.numCrossings)} {S : Finset (Fin Y.marking.numRows)} {e : ℕ}
    (he : e < n) (h : (Y.marking.diagonal (g v t S)).coeff e ≠ 0) : ofMap g hg ≠ 0 := fun h0 =>
  h (Polynomial.X_pow_dvd_iff.1 (coeff_diagonal_eq_zero
    (show (⟨g, hg⟩ : ↥(X.marking.totalMorphisms Y.marking n)) ∈
      (X.marking.totalNulls Y.marking n).comap (X.marking.totalMorphisms Y.marking n).subtype from
      (Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk _ = 0 from h0))
    hv hrow t S) e he)

/-- The polynomials in the marks act by multiplication. -/
def dot (X : TotalClasses b n) : X.marking.Ring →+* End X where
  toFun P := ofMap (X.marking.scaleBy P) (X.marking.scaleBy_mem P)
  map_one' := (ofMap_congr _ id_mem_totalMorphisms (LinearMap.ext fun v =>
    one_smul X.marking.Ring v)).trans (id_eq_ofMap X).symm
  map_mul' P Q := by
    rw [End.mul_def, ofMap_comp]
    exact ofMap_congr _ _ (LinearMap.ext fun v => mul_smul P Q v)
  map_zero' := (ofMap_congr _ (zero_mem _) (LinearMap.ext fun v =>
    zero_smul X.marking.Ring v)).trans ofMap_zero
  map_add' P Q := by
    rw [ofMap_add]
    exact ofMap_congr _ _ (LinearMap.ext fun v => add_smul P Q v)

lemma dot_C_C (X : TotalClasses b n) (a : ℚ) : dot X (C (C a)) = a • (1 : End X) := by
  show ofMap _ _ = a • 𝟙 X
  rw [id_eq_ofMap, smul_ofMap]
  exact ofMap_congr _ _ (LinearMap.ext fun v =>
    (algebraMap_smul X.marking.Ring a v : algebraMap ℚ X.marking.Ring a • v = a • v))

/-- The dots of a code: its marks and boundary points. -/
def dots (X : TotalClasses b n) : Set (End X) :=
  Set.range fun m => dot X (X.marking.pointVariable m)

/-- The stage of a code with a unit. -/
abbrev stage {A : TotalClasses b n} (u : A ⟶ X) : AbsorbingStage A :=
  ⟨X, dots X, u⟩

/-- Along a map that slides the marks to `y` a polynomial becomes its diagonal at `y`. -/
theorem dot_comp {A : TotalClasses b n} {y : End A} {u : A ⟶ X} {F : X ⟶ A}
    (hF : (stage u).Slides y F) (P : X.marking.Ring) :
    dot X P ≫ F = F ≫ Polynomial.aeval y (X.marking.diagonal P) := by
  induction P using X.marking.induction_pointVariable with
  | hC a =>
    rw [dot_C_C, diagonal_C, boundaryDiagonal_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Linear.smul_comp, Linear.comp_smul]
    simp [End.one_def]
  | hadd p q hp hq =>
    rw [map_add, map_add, map_add, Preadditive.add_comp, hp, hq, Preadditive.comp_add]
  | hmul p m hp =>
    rw [map_mul, map_mul, map_mul, diagonal_pointVariable, Polynomial.aeval_X, End.mul_def,
      Category.assoc, hp, ← Category.assoc, hF _ ⟨m, rfl⟩, Category.assoc]
    rfl

end TotalClasses

end Canon.LinkHomology.KhovanovRozansky

end
