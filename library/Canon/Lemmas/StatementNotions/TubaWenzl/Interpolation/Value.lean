/-
Closed tangle diagrams of interpolation data have values in the algebra of functions.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Padded
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Basic

/-!
# The values of closed diagrams

The algebra of Birman, Wenzl and Murakami with the functions of the point as coefficients acts on
the words at every point of interpolation data. Closing a strand keeps the families of arrays that
its elements draw, and a tangle diagram takes such a family below a row of cups to another one. A
closed diagram is therefore drawn by an element on no strands, which is a function of the point.

* `StatementNotions.Interpolation.eval`: the action at a point.
* `StatementNotions.Interpolation.exists_close`: closing the last strand.
* `StatementNotions.Interpolation.exists_eq_smul_one`: the values of closed diagrams.
-/

namespace StatementNotions

open KazhdanWenzl TubaWenzl WordArray CategoryTheory
open BWMAlgebra (gLast eLast)

namespace Interpolation

attribute [local instance] fintype decidableEq

variable (D : Interpolation)

/-- The function `r`. -/
noncomputable def rFun : D.functionsˣ where
  val := ⟨_, D.r_mem⟩
  inv := ⟨_, D.r_inv_mem⟩
  val_inv := Subtype.ext (funext fun j => mul_inv_cancel₀ (D.par j).r.ne_zero)
  inv_val := Subtype.ext (funext fun j => inv_mul_cancel₀ (D.par j).r.ne_zero)

/-- The loop value as a function. -/
noncomputable def dFun : D.functions := ⟨_, D.d_mem⟩

/-- The function `q - q⁻¹`. -/
noncomputable def etaFun : D.functions := ⟨_, D.eta_mem⟩

/-- The algebra of Birman, Wenzl and Murakami with functions as coefficients. -/
abbrev BWM (n : ℕ) : Type := BWMAlgebra D.functions D.rFun D.dFun (-D.etaFun) n

/-- The value of a function at a point with braiding data. -/
noncomputable def evalPoint (i : D.I) : D.functions →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) (some i)).comp D.functions.val.toRingHom

/-- The action on the words of length `n` at a point with braiding data. -/
noncomputable def eval (i : D.I) (n : ℕ) : D.BWM n →+* End ((D.datum i).obj n) :=
  letI : Algebra D.functions (End ((D.datum i).obj n)) := Algebra.compHom _ (D.evalPoint i)
  AlgHom.toRingHom (R := D.functions) (BWMAlgebra.lift (lam := D.rFun) (δ := D.dFun)
    (z := -D.etaFun) (G := fun j : Fin (n - 1) => (D.datum i).gStrand j)
    (E := fun j : Fin (n - 1) => (D.datum i).eStrand j)
    (have h := (D.datum i).relations n
     ⟨h.e_mul_e, h.braid, h.g_comm, h.g_e_comm, h.e_comm, h.e_e_e, h.g_g_e, h.e_g_g, h.skein,
      fun j => (h.g_mul_e j).trans
        (congrArg (· • (D.datum i).eStrand j) (Units.val_inv_eq_inv_val _)),
      fun j => (h.e_mul_g j).trans
        (congrArg (· • (D.datum i).eStrand j) (Units.val_inv_eq_inv_val _)),
      h.e_g_e⟩))

/-- Functions act by their values. -/
theorem eval_smul (i : D.I) (n : ℕ) (f : D.functions) (x : D.BWM n) :
    D.eval i n (f • x) = f.1 (some i) • D.eval i n x := by
  let := Algebra.compHom (End ((D.datum i).obj n)) (D.evalPoint i)
  exact map_smul (BWMAlgebra.lift (lam := D.rFun) (δ := D.dFun) (z := -D.etaFun) _) f x

/-- The action of a function. -/
theorem eval_algebraMap (i : D.I) (n : ℕ) (f : D.functions) :
    D.eval i n (algebraMap _ _ f) = f.1 (some i) • 1 := by
  rw [Algebra.algebraMap_eq_smul_one, eval_smul, map_one]

/-- The action of a crossing. -/
theorem eval_g (i : D.I) (n : ℕ) (j : Fin (n - 1)) :
    D.eval i n (BWMAlgebra.g D.rFun D.dFun (-D.etaFun) j : D.BWM n) = (D.datum i).gStrand j := by
  let := Algebra.compHom (End ((D.datum i).obj n)) (D.evalPoint i)
  exact BWMAlgebra.lift_g (lam := D.rFun) (δ := D.dFun) (z := -D.etaFun) _ j

/-- The action of the inverse of a crossing. -/
theorem eval_g_inv (i : D.I) (n : ℕ) (j : Fin (n - 1)) :
    D.eval i n ((BWMAlgebra.g D.rFun D.dFun (-D.etaFun) j)⁻¹ : (D.BWM n)ˣ) =
      (((D.datum i).gStrand j)⁻¹ : (End ((D.datum i).obj n))ˣ) := by
  let := Algebra.compHom (End ((D.datum i).obj n)) (D.evalPoint i)
  exact BWMAlgebra.lift_g_inv (lam := D.rFun) (δ := D.dFun) (z := -D.etaFun) _ j

/-- The action of a cup over a cap. -/
theorem eval_e (i : D.I) (n : ℕ) (j : Fin (n - 1)) :
    D.eval i n (BWMAlgebra.e D.rFun D.dFun (-D.etaFun) j) = (D.datum i).eStrand j := by
  let := Algebra.compHom (End ((D.datum i).obj n)) (D.evalPoint i)
  exact BWMAlgebra.lift_e (lam := D.rFun) (δ := D.dFun) (z := -D.etaFun) _ j

/-- The array of a product. -/
theorem eval_mul_val (i : D.I) (n : ℕ) (x y : D.BWM n) :
    (D.eval i n (x * y)).1 = comp n (D.eval i n y).1 (D.eval i n x).1 := by
  rw [map_mul, BraidDatum.end_mul_val]

/-- An array of the action has the degrees `n` and `n`. -/
theorem eval_mem_space (i : D.I) (n : ℕ) (x : D.BWM n) :
    (D.eval i n x).1 ∈ space ℂ (D.ι i) n n :=
  WordSystem.val_mem_space _

/-- The inclusion of the algebras adds a strand on the right. -/
theorem eval_incl_val (i : D.I) (n : ℕ) (x : D.BWM n) :
    (D.eval i (n + 1) (BWMAlgebra.ι x)).1 = padR n n (D.eval i n x).1 1 := by
  have key : ∀ (j : ℕ) (f : Arr ℂ (D.ι i)), j + 2 ≤ n →
      BraidDatum.placeVal j 2 (n + 1) f = padR n n (BraidDatum.placeVal j 2 n f) 1 := by
    intro j f hj
    obtain ⟨s, rfl⟩ : ∃ s, n = j + (2 + s) := ⟨n - j - 2, by omega⟩
    rw [BraidDatum.placeVal, BraidDatum.placeVal, padR_padL, show j + (2 + s) - j - 2 = s by omega,
      padR_padR, show j + (2 + s) + 1 - j - 2 = s + 1 by omega]
  induction x using BWMAlgebra.induction with
  | halg f =>
    rw [AlgHom.commutes, eval_algebraMap, eval_algebraMap, BraidDatum.end_smul_val,
      BraidDatum.end_smul_val, BraidDatum.end_one_val, BraidDatum.end_one_val, padR_smul, padR_one]
  | hg j =>
    rw [BWMAlgebra.incl_g, eval_g, eval_g, BraidDatum.gStrand_val, BraidDatum.gStrand_val,
      Fin.val_castLE, key _ _ (by omega)]
  | hginv j =>
    rw [BWMAlgebra.incl_g_inv, eval_g_inv, eval_g_inv, BraidDatum.gStrand_inv_val,
      BraidDatum.gStrand_inv_val, Fin.val_castLE, key _ _ (by omega)]
  | he j =>
    rw [BWMAlgebra.incl_e, eval_e, eval_e, BraidDatum.eStrand_val, BraidDatum.eStrand_val,
      Fin.val_castLE, key _ _ (by omega)]
  | hadd x y hx hy =>
    rw [map_add, map_add, map_add]
    exact (congrArg₂ (· + ·) hx hy).trans (padR_add _ _ _ _ _).symm
  | hmul x y hx hy => rw [map_mul, eval_mul_val, eval_mul_val, hx, hy, comp_padR]

/-- **Closing the last strand.** The closures of the arrays of an element are the arrays of an
element on one strand less. -/
theorem exists_close (n : ℕ) (x : D.BWM (n + 1)) :
    ∃ y : D.BWM n, ∀ i, (D.datum i).close n n (D.eval i (n + 1) x).1 = (D.eval i n y).1 := by
  have hs := fun i m (y : D.BWM m) => D.eval_mem_space i m y
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one _ _ _ le_rfl x
    refine ⟨algebraMap _ _ (D.dFun * f), fun i => ?_⟩
    rw [eval_algebraMap, eval_algebraMap, BraidDatum.end_smul_val, BraidDatum.end_smul_val,
      BraidDatum.end_one_val, BraidDatum.end_one_val, map_smul, ← padR_one,
      (D.datum i).close_padR (WordArray.one_mem 0), smul_smul, mul_comm]
    rfl
  | succ n =>
    induction x using BWMAlgebra.induction_last with
    | hone u v =>
      refine ⟨D.dFun • (u * v), fun i => ?_⟩
      rw [eval_mul_val, eval_incl_val, eval_incl_val, comp_padR,
        (D.datum i).close_padR (comp_mem (hs i _ v) (hs i _ u)), eval_smul,
        BraidDatum.end_smul_val, eval_mul_val]
      rfl
    | hg u v =>
      refine ⟨(D.rFun : D.functions) • (u * v), fun i => ?_⟩
      have hg : (D.eval i (n + 2) (gLast D.rFun D.dFun (-D.etaFun) n)).1 =
          padL n (D.datum i).X := by
        rw [gLast, eval_g, BraidDatum.gStrand_val, Fin.val_last, BraidDatum.placeVal,
          show n + 2 - n - 2 = 0 by omega, padR_zero (D.datum i).X_mem]
      rw [eval_mul_val, eval_mul_val, eval_incl_val, eval_incl_val, hg,
        (D.datum i).close_comp_left (hs i _ v), (D.datum i).close_comp_right (hs i _ u),
        (D.datum i).close_X, smul_comp, one_comp (hs i _ u), comp_smul, eval_smul,
        BraidDatum.end_smul_val, eval_mul_val]
      rfl
    | he u v =>
      refine ⟨u * v, fun i => ?_⟩
      have he : (D.eval i (n + 2) (eLast D.rFun D.dFun (-D.etaFun) n)).1 =
          padL n (D.datum i).cupCap := by
        rw [eLast, eval_e, BraidDatum.eStrand_val, Fin.val_last, BraidDatum.placeVal,
          show n + 2 - n - 2 = 0 by omega, padR_zero (D.datum i).cupCap_mem]
      rw [eval_mul_val, eval_mul_val, eval_incl_val, eval_incl_val, he,
        (D.datum i).close_comp_left (hs i _ v), (D.datum i).close_comp_right (hs i _ u),
        (D.datum i).close_cupCap, one_comp (hs i _ u), eval_mul_val]
    | hadd x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      refine ⟨x' + y', fun i => ?_⟩
      rw [map_add, map_add]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx' i) (hy' i))
    | hsmul f x hx =>
      obtain ⟨x', hx'⟩ := hx
      refine ⟨f • x', fun i => ?_⟩
      rw [eval_smul, eval_smul, BraidDatum.end_smul_val, BraidDatum.end_smul_val, map_smul, hx' i]

/-- A row of cups and a further cup on the right. -/
theorem cups_comp_padL (i : D.I) (k : ℕ) :
    comp (2 * k) ((D.datum i).cups k) (padL (2 * k) (D.datum i).C) = (D.datum i).cups (k + 1) := by
  have hc := (D.datum i).system.hom_le _ _ ((D.datum i).cups_mem_hom k)
  have h := padR_comp_padL hc (D.datum i).C_mem
  rwa [padR_zero hc] at h

/-- The two closures of a morphism followed by a cup: the cup followed by the morphism. -/
theorem close_close (i : D.I) (m : ℕ) {f : Arr ℂ (D.ι i)} (hf : f ∈ space ℂ (D.ι i) (m + 2) m) :
    (D.datum i).close m m ((D.datum i).close (m + 1) (m + 1) (comp m f (padL m (D.datum i).C))) =
      comp (m + 2) (padL m (D.datum i).C) f := by
  set B := D.datum i
  have h1 : B.close (m + 1) (m + 1) (comp m f (padL m B.C)) =
      comp (m + 3) (padL (m + 1) B.C) (padR (m + 2) m f 1) := by
    have h := comp_padR (m + 2) m (m + 2) f (padL m B.C) 1
    have h' : comp (m + 3) (padR m (m + 2) (padL m B.C) 1) (padL (m + 1) B.D) =
        one ℂ (D.ι i) (m + 1) := by
      have h2 : padR m (m + 2) (padL m B.C) 1 = padL m (padR 0 2 B.C 1) := padR_padL m 0 2 _ 1
      rw [h2, ← padL_padL, comp_padL m 3, B.snake₂, padL_one]
    rw [BraidDatum.close_apply, ← h, comp_assoc, h', comp_one (padR_mem hf 1)]
  have h2 : padR (m + 1) (m + 1) (comp (m + 3) (padL (m + 1) B.C) (padR (m + 2) m f 1)) 1 =
      comp (m + 4) (padR (m + 1) (m + 3) (padL (m + 1) B.C) 1) (padR (m + 2) m f 2) := by
    rw [← comp_padR, ← padR_padR (m + 2) m f 1 1]
  have h3 : comp (m + 2) (padR (m + 2) m f 2) (padL m B.D) = comp (m + 2) (padL (m + 2) B.D) f := by
    rw [padR_comp_padL hf B.D_mem, ← padL_comp_padR hf B.D_mem, padR_zero hf]
  have h4 : comp (m + 4) (padR (m + 1) (m + 3) (padL (m + 1) B.C) 1) (padL (m + 2) B.D) =
      one ℂ (D.ι i) (m + 2) := by
    have h : padR (m + 1) (m + 3) (padL (m + 1) B.C) 1 = padL (m + 1) (padR 0 2 B.C 1) :=
      padR_padL (m + 1) 0 2 _ 1
    rw [h, ← padL_padL (m + 1) 1, comp_padL (m + 1) 3, B.snake₂, padL_one]
  rw [h1, BraidDatum.close_apply, h2, comp_assoc, h3, ← comp_assoc (m + 4), h4, one_comp hf]

/-- The families of arrays on no inputs that are drawn by an element below a row of cups. -/
def IsCupped (m : ℕ) (F : D.Arrays) : Prop :=
  ∃ k, m = 2 * k ∧ ∃ x : D.BWM m, ∀ i, F i = comp m ((D.datum i).cups k) (D.eval i m x).1

variable {D}

namespace IsCupped

variable {m : ℕ} {F : D.Arrays} (h : D.IsCupped m F)
include h

/-- These arrays have no inputs. -/
theorem mem_space (i : D.I) : F i ∈ space ℂ (D.ι i) 0 m := by
  obtain ⟨k, rfl, x, hx⟩ := h
  rw [hx]
  exact comp_mem ((D.datum i).system.hom_le _ _ ((D.datum i).cups_mem_hom k))
    (D.eval_mem_space i _ x)

/-- A further element above. -/
theorem mul (y : D.BWM m) : D.IsCupped m fun i => comp m (F i) (D.eval i m y).1 := by
  obtain ⟨k, rfl, x, hx⟩ := h
  refine ⟨k, rfl, y * x, fun i => ?_⟩
  beta_reduce
  rw [hx, comp_assoc, eval_mul_val]

/-- A cup on the right. -/
theorem cup : D.IsCupped (m + 2) fun i => comp m (F i) (padL m (D.datum i).C) := by
  obtain ⟨k, rfl, x, hx⟩ := h
  refine ⟨k + 1, rfl, BWMAlgebra.ι (BWMAlgebra.ι x), fun i => ?_⟩
  have e1 : comp (2 * k) (D.eval i _ x).1 (padL (2 * k) (D.datum i).C) =
      comp (2 * k + 2) (padL (2 * k) (D.datum i).C)
        (D.eval i (2 * k + 2) (BWMAlgebra.ι (BWMAlgebra.ι x))).1 := by
    have h1 := padR_comp_padL (D.eval_mem_space i _ x) (D.datum i).C_mem
    rw [padR_zero (D.eval_mem_space i _ x)] at h1
    rw [eval_incl_val, eval_incl_val, padR_padR,
      padL_comp_padR (D.eval_mem_space i _ x) (D.datum i).C_mem]
    exact h1
  beta_reduce
  rw [hx, comp_assoc, e1, ← comp_assoc, cups_comp_padL]

end IsCupped

/-- A cap on the right. -/
theorem IsCupped.cap {m : ℕ} {F : D.Arrays} (h : D.IsCupped (m + 2) F) :
    D.IsCupped m fun i => comp (m + 2) (F i) (padL m (D.datum i).D) := by
  obtain ⟨k, hk, x, hx⟩ := h
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  obtain rfl : m = 2 * k := by omega
  obtain ⟨y, hy⟩ := D.exists_close (2 * k + 1)
    (BWMAlgebra.e D.rFun D.dFun (-D.etaFun) (⟨2 * k, by omega⟩ : Fin (2 * k + 2 - 1)) * x)
  obtain ⟨z, hz⟩ := D.exists_close (2 * k) y
  refine ⟨k, rfl, z, fun i => ?_⟩
  have hf : comp (2 * k + 2) (D.eval i _ x).1 (padL (2 * k) (D.datum i).D) ∈
      space ℂ (D.ι i) (2 * k + 2) (2 * k) :=
    comp_mem (D.eval_mem_space i _ x) (padL_mem _ (D.datum i).D_mem)
  have e : (D.eval i _ z).1 = comp (2 * k + 2) (padL (2 * k) (D.datum i).C)
      (comp (2 * k + 2) (D.eval i _ x).1 (padL (2 * k) (D.datum i).D)) := by
    rw [← hz, ← hy, ← D.close_close i _ hf, eval_mul_val, eval_e, BraidDatum.eStrand_val,
      BraidDatum.placeVal, show 2 * k + 2 - 2 * k - 2 = 0 by omega,
      padR_zero (D.datum i).cupCap_mem, BraidDatum.cupCap, comp_assoc, ← comp_padL (2 * k) 0]
    rfl
  beta_reduce
  rw [hx, e, ← cups_comp_padL, comp_assoc, comp_assoc]

/-- An element of the algebra with the array of a cup over a cap, of a crossing or of its inverse
on the strands `a + 1` and `a + 2`. -/
theorem IsCupped.comp_padL_padR {m a n : ℕ} {F : D.Arrays} (h : D.IsCupped m F)
    (hm : m = a + (n + 2)) {f : ∀ i, Arr ℂ (D.ι i)} {x : D.BWM m}
    (hx : ∀ i, (D.eval i m x).1 = BraidDatum.placeVal a 2 m (f i)) :
    D.IsCupped m fun i => comp m (F i) (padL a (padR 2 2 (f i) n)) := by
  have h' := h.mul x
  simpa only [hx, BraidDatum.placeVal, show m - a - 2 = n by omega] using h'

/-- A cup is moved one strand to the right by a cup over a cap. -/
theorem padL_padR_cup (i : D.I) (a n : ℕ) :
    comp (a + (n + 1 + 2)) (padL (a + 1) (padR 0 2 (D.datum i).C n))
      (padL a (padR 2 2 (D.datum i).cupCap (n + 1))) = padL a (padR 0 2 (D.datum i).C (n + 1)) := by
  set B := D.datum i
  have h : comp 3 (padL 1 B.C) (padR 2 2 B.cupCap 1) = padR 0 2 B.C 1 := by
    rw [BraidDatum.cupCap_left, ← comp_assoc, B.snake₁, one_comp (padR_mem B.C_mem 1)]
  have h' := congrArg (fun f => padR 1 3 f n) h
  have h1 : padR 1 3 (padL 1 B.C) n = padL 1 (padR 0 2 B.C n) := padR_padL 1 0 2 _ n
  beta_reduce at h'
  rw [← comp_padR 1 3 3, padR_padR 2 2 _ 1 n, padR_padR 0 2 _ 1 n, h1, Nat.add_comm 1 n,
    Nat.add_comm 3 n] at h'
  rw [← padL_padL, comp_padL, h']

/-- A cup between other strands. -/
theorem IsCupped.comp_cup : ∀ (n a : ℕ) {m : ℕ} {F : D.Arrays}, m = a + n → D.IsCupped m F →
    D.IsCupped (m + 2) fun i => comp m (F i) (padL a (padR 0 2 (D.datum i).C n))
  | 0, a, m, F, hm, h => by
    obtain rfl : m = a := hm
    simpa only [padR_zero (D.datum _).C_mem] using h.cup
  | n + 1, a, m, F, hm, h => by
    subst hm
    have h' := (IsCupped.comp_cup n (a + 1) (by omega) h).comp_padL_padR (a := a)
      (n := n + 1) (by omega) (f := fun i => (D.datum i).cupCap) (x := BWMAlgebra.e D.rFun D.dFun
        (-D.etaFun) (⟨a, by omega⟩ : Fin (a + (n + 1) + 2 - 1))) fun i => by
          rw [eval_e, BraidDatum.eStrand_val]
    simp only [comp_assoc] at h'
    simpa only [Nat.add_assoc a, padL_padR_cup] using h'

/-- A cap is moved one strand to the right by a cup over a cap. -/
theorem padL_padR_cap (i : D.I) (a n : ℕ) :
    comp (a + (n + 1 + 2)) (padL a (padR 2 2 (D.datum i).cupCap (n + 1)))
      (padL (a + 1) (padR 2 0 (D.datum i).D n)) = padL a (padR 2 0 (D.datum i).D (n + 1)) := by
  set B := D.datum i
  have h : comp 3 (padR 2 2 B.cupCap 1) (padL 1 B.D) = padR 2 0 B.D 1 := by
    rw [BraidDatum.cupCap_left, comp_assoc, B.snake₂, comp_one (padR_mem B.D_mem 1)]
  have h' := congrArg (fun f => padR 3 1 f n) h
  have h1 : padR 3 1 (padL 1 B.D) n = padL 1 (padR 2 0 B.D n) := padR_padL 1 2 0 _ n
  beta_reduce at h'
  rw [← comp_padR 3 3 1, padR_padR 2 2 _ 1 n, padR_padR 2 0 _ 1 n, h1, Nat.add_comm 1 n,
    Nat.add_comm 3 n] at h'
  rw [← padL_padL, comp_padL, h']

/-- A cap between other strands. -/
theorem IsCupped.comp_cap : ∀ (n a : ℕ) {m : ℕ} {F : D.Arrays}, m = a + n →
    D.IsCupped (m + 2) F →
    D.IsCupped m fun i => comp (m + 2) (F i) (padL a (padR 2 0 (D.datum i).D n))
  | 0, a, m, F, hm, h => by
    obtain rfl : m = a := hm
    simpa only [padR_zero (D.datum _).D_mem] using h.cap
  | n + 1, a, m, F, hm, h => by
    subst hm
    have h' := (h.comp_padL_padR (a := a) (n := n + 1) (by omega)
      (f := fun i => (D.datum i).cupCap) (x := BWMAlgebra.e D.rFun D.dFun (-D.etaFun)
        (⟨a, by omega⟩ : Fin (a + (n + 1) + 2 - 1))) fun i => by
          rw [eval_e, BraidDatum.eStrand_val]).comp_cap n (a + 1) (by omega)
    simp only [comp_assoc] at h'
    simpa only [Nat.add_assoc a, padL_padR_cap] using h'

/-- A family drawn by a tangle diagram has the degrees of the diagram. -/
theorem Gen.mem_space {m n : ℕ} {G : D.Arrays} (hG : D.Gen m n G) (i : D.I) :
    G i ∈ space ℂ (D.ι i) m n := by
  induction hG with
  | one n => exact WordArray.one_mem n
  | comp _ _ hF hG => exact comp_mem hF hG
  | @strand m n F _ hF =>
    rw [Nat.add_comm m, Nat.add_comm n]
    exact padL_mem 1 hF
  | crossing n =>
    rw [Nat.add_comm n]
    exact padR_mem (D.datum i).X_mem n
  | crossingInv n =>
    rw [Nat.add_comm n]
    exact padR_mem (D.datum i).Xinv_mem n
  | cup n =>
    have h := padR_mem (D.datum i).C_mem n
    rwa [Nat.zero_add, Nat.add_comm 2] at h
  | cap n =>
    have h := padR_mem (D.datum i).D_mem n
    rwa [Nat.zero_add, Nat.add_comm 2] at h

/-- **Tangle diagrams above cups.** A tangle diagram takes the families that are drawn by elements
above a row of cups to such families. -/
theorem Gen.isCupped {m n : ℕ} {G : D.Arrays} (hG : D.Gen m n G) : ∀ {a p q : ℕ} {F : D.Arrays},
    p = a + m → q = a + n → D.IsCupped p F →
      D.IsCupped q fun i => WordArray.comp p (F i) (padL a (G i)) := by
  induction hG with
  | one n =>
    rintro a p q F rfl rfl h
    simpa only [padL_one, comp_one (h.mem_space _)] using h
  | @comp m n p F G _ _ hF hG =>
    rintro a s t H rfl rfl h
    simpa only [comp_assoc, comp_padL] using hG rfl rfl (hF rfl rfl h)
  | @strand m n F _ hF =>
    rintro a p q H hp hq h
    simpa only [padL_padL] using hF (a := a + 1) (hp.trans (by omega)) (hq.trans (by omega)) h
  | crossing n =>
    rintro a p q F hp hq h
    obtain rfl : p = q := hp.trans hq.symm
    exact h.comp_padL_padR hp (x := BWMAlgebra.g D.rFun D.dFun (-D.etaFun)
      (⟨a, by omega⟩ : Fin (p - 1))) fun i => by rw [eval_g, BraidDatum.gStrand_val]
  | crossingInv n =>
    rintro a p q F hp hq h
    obtain rfl : p = q := hp.trans hq.symm
    exact h.comp_padL_padR hp (x := ((BWMAlgebra.g D.rFun D.dFun (-D.etaFun)
      (⟨a, by omega⟩ : Fin (p - 1)))⁻¹ : (D.BWM p)ˣ)) fun i => by
        rw [eval_g_inv, BraidDatum.gStrand_inv_val]
  | cup n =>
    rintro a p q F hp rfl h
    subst hp
    exact h.comp_cup n a rfl
  | cap n =>
    rintro a p q F rfl rfl h
    exact IsCupped.comp_cap n a rfl h

/-- A closed diagram is a function of the point. -/
theorem Gen.exists_eq_smul_one {G : D.Arrays} (hG : D.Gen 0 0 G) :
    ∃ f ∈ D.functions, ∀ i, G i = f (some i) • WordArray.one ℂ (D.ι i) 0 := by
  have h0 : D.IsCupped 0 fun i => WordArray.one ℂ (D.ι i) 0 :=
    ⟨0, rfl, 1, fun i => by
      rw [map_one, BraidDatum.end_one_val]
      exact (one_comp (WordArray.one_mem 0)).symm⟩
  obtain ⟨k, hk, x, hx⟩ := hG.isCupped (a := 0) (p := 0) (q := 0) rfl rfl h0
  obtain rfl : k = 0 := by omega
  obtain ⟨f, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one _ _ _ zero_le_one x
  refine ⟨f.1, f.2, fun i => ?_⟩
  have h := hx i
  beta_reduce at h
  rw [padL_zero, one_comp (hG.mem_space i), eval_algebraMap, BraidDatum.end_smul_val,
    BraidDatum.end_one_val, comp_smul] at h
  exact h.trans (congrArg _ (one_comp (WordArray.one_mem 0)))

variable (D)

/-- **Closed diagrams have values in the functions.** A combination of closed tangle diagrams with
functions of the point as coefficients is a function of the point. -/
theorem exists_eq_smul_one {F : D.Arrays} (hF : F ∈ D.hom 0 0) :
    ∃ f ∈ D.functions, ∀ i, F i = f (some i) • WordArray.one ℂ (D.ι i) 0 := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f, hf, G, hG, rfl⟩ := hF
    obtain ⟨g, hg, hG'⟩ := hG.exists_eq_smul_one
    exact ⟨f * g, mul_mem hf hg, fun i => by
      beta_reduce
      rw [hG', smul_smul, Pi.mul_apply]⟩
  | zero => exact ⟨0, zero_mem _, fun i => by rw [Pi.zero_apply, Pi.zero_apply, zero_smul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨f, hf, hF'⟩ := hF
    obtain ⟨g, hg, hG'⟩ := hG
    exact ⟨f + g, add_mem hf hg, fun i => by
      rw [Pi.add_apply, hF', hG', Pi.add_apply, add_smul]⟩
  | smul c F _ hF =>
    obtain ⟨f, hf, hF'⟩ := hF
    exact ⟨c • f, Subalgebra.smul_mem _ hf c, fun i => by
      rw [Pi.smul_apply, hF', Pi.smul_apply, smul_eq_mul, mul_smul]⟩

end Interpolation

end StatementNotions
