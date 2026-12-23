/-
Operators on functions of the coordinates at the levels, from sequences of exchanges.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.LevelPerm
import Canon.Lemmas.QuantumGroup.Positivity.Word.Base
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Flag operators

An operator on functions of the coordinates at the levels is a flag operator when it is a
combination of the exchanges of levels inside the vertices and preserves polynomials.  Divided
differences at neighbouring levels and multiplications by polynomials are flag operators, so the
weighted sums over a sequence of exchanges of a polynomial in the classes of the nodes times a
function of the coordinates are flag operators applied to the function.  Every flag operator has
a kernel, a polynomial in two sets of coordinates.

## Main definitions and results

* `QuantumGroup.PositivityRoute.Stage.pushList`, `QuantumGroup.PositivityRoute.stepList`
* `QuantumGroup.PositivityRoute.IsFlagOperator`
* `QuantumGroup.PositivityRoute.Stage.exists_isFlagOperator_total`
* `QuantumGroup.PositivityRoute.IsFlagOperator.exists_kernel`
-/

open Finset HodgeRiemann MvPolynomial

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [DecidableEq I] {ν : I → ℕ} {N : ℕ}

/-- An exchange of a level with the next one. -/
structure Exchange (ν : I → ℕ) where
  /-- The vertex. -/
  vertex : I
  /-- The lower level. -/
  lower : Fin (ν vertex)
  /-- The upper level. -/
  upper : Fin (ν vertex)
  succ_eq : (upper : ℕ) = lower + 1

/-- The coordinates at the levels of each vertex differ. -/
def IsDistinct (z : Var ν → Fin N) : Prop := ∀ i, Function.Injective fun r => z ⟨i, r⟩

omit [Fintype I] [DecidableEq I] in
theorem IsDistinct.comp {z : Var ν → Fin N} (hz : IsDistinct z)
    (σ : ∀ i, Equiv.Perm (Fin (ν i))) : IsDistinct (z ∘ levelPerm ν σ) :=
  fun i _ _ h => (σ i).injective (hz i h)

omit [Fintype I] in
theorem exchange_eq_comp (z : Var ν → Fin N) (i : I) (a b : Fin (ν i)) :
    exchange z i a b = z ∘ levelPerm ν (Pi.mulSingle i (Equiv.swap a b)) := by
  funext ⟨j, s⟩
  simp only [exchange, Function.comp_apply, Equiv.sigmaCongrRight_apply]
  congr 1
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.mulSingle_eq_same]
    exact Function.Injective.swap_apply (sigma_mk_injective (β := fun i => Fin (ν i))) a b s
  · rw [Pi.mulSingle_eq_of_ne hj, Equiv.swap_apply_of_ne_of_ne]
    · rfl
    all_goals exact fun h => hj (congrArg Sigma.fst h)

namespace Stage

/-- The stage after a list of exchanges, the first one first. -/
@[reducible] def pushList : Stage ν N → List (Exchange ν) → Stage ν N
  | S, [] => S
  | S, e :: l => pushList (S.push e.vertex e.lower e.upper) l

omit [Fintype I] in
theorem pushList_append (S : Stage ν N) (l l' : List (Exchange ν)) :
    S.pushList (l ++ l') = (S.pushList l).pushList l' := by
  induction l generalizing S with
  | nil => rfl
  | cons e l ih => exact ih _

theorem IsGood.pushList {S : Stage ν N} (hS : S.IsGood) (l : List (Exchange ν)) :
    (S.pushList l).IsGood := by
  induction l generalizing S with
  | nil => exact hS
  | cons e l ih => exact ih (hS.push e.succ_eq)

end Stage

variable {K : Type*} [Field K] (u : I × Fin N → K)

/-- The divided difference at an exchange. -/
def stepAt (e : Exchange ν) (G : (Var ν → Fin N) → K) (z : Var ν → Fin N) : K :=
  (G z - G (exchange z e.vertex e.lower e.upper)) /
    (u (e.vertex, z ⟨e.vertex, e.upper⟩) - u (e.vertex, z ⟨e.vertex, e.lower⟩))

/-- The composite of the divided differences of a list of exchanges, the first one outermost. -/
def stepList : List (Exchange ν) → ((Var ν → Fin N) → K) → (Var ν → Fin N) → K
  | [], G => G
  | e :: l, G => stepAt u e (stepList l G)

omit [Fintype I] in
theorem stepList_append (l l' : List (Exchange ν)) (G : (Var ν → Fin N) → K) :
    stepList u (l ++ l') G = stepList u l (stepList u l' G) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [stepList, ih]

open Classical in
/-- The weighted sum after exchanges of a function of the first and the current coordinates. -/
theorem Stage.IsGood.total_pushList {S : Stage ν N} (hS : S.IsGood) (l : List (Exchange ν))
    (F : (Var ν → Fin N) → (Var ν → Fin N) → K) :
    (S.pushList l).total u (fun p => F ((S.pushList l).start p) ((S.pushList l).pos p)) =
      S.total u fun p => stepList u l (F (S.start p)) (S.pos p) := by
  induction l generalizing S with
  | nil => rfl
  | cons e l ih =>
    refine (ih (hS.push e.succ_eq)).trans ?_
    rw [hS.total_push e.succ_eq]
    refine sum_congr rfl fun p hp => ?_
    have hp' := (mem_filter.1 hp).2
    simp [stepList, stepAt, hS.pos_ne e.succ_eq hp']

variable [Algebra ℝ K]

/-- The value of a polynomial in the variables at coordinates of the levels. -/
noncomputable def evalVar (z : Var ν → Fin N) : Pol ν →ₐ[ℝ] K :=
  MvPolynomial.aeval fun v => u (v.1, z v)

omit [DecidableEq I] [Fintype I] in
theorem evalVar_rename (z : Var ν → Fin N) (f : Var ν → Var ν) (q : Pol ν) :
    evalVar u z (rename f q) = MvPolynomial.aeval (fun v => u ((f v).1, z (f v))) q := by
  rw [evalVar, aeval_rename]
  rfl

/-- A combination of exchanges of levels that preserves polynomials. -/
structure IsFlagOperator (P : ((Var ν → Fin N) → K) → (Var ν → Fin N) → K) : Prop where
  exists_coeff : ∃ c : (∀ i, Equiv.Perm (Fin (ν i))) → (Var ν → Fin N) → K,
    ∀ G z, IsDistinct z → P G z = ∑ σ, c σ z * G (z ∘ levelPerm ν σ)
  exists_polynomial : ∀ q : Pol ν, ∃ q' : Pol ν, ∀ z, IsDistinct z →
    P (fun y => evalVar u y q) z = evalVar u z q'

variable {u}

namespace IsFlagOperator

variable {P Q : ((Var ν → Fin N) → K) → (Var ν → Fin N) → K}

theorem id : IsFlagOperator (ν := ν) u fun G => G where
  exists_coeff := ⟨fun σ _ => if σ = 1 then 1 else 0, fun G z _ => by
    rw [Fintype.sum_eq_single 1 fun σ hσ => by simp [hσ]]
    simp [levelPerm]⟩
  exists_polynomial q := ⟨q, fun _ _ => rfl⟩

theorem congr (hP : IsFlagOperator u P) (h : ∀ G z, IsDistinct z → Q G z = P G z) :
    IsFlagOperator u Q where
  exists_coeff := hP.exists_coeff.imp fun _ hc G z hz => (h G z hz).trans (hc G z hz)
  exists_polynomial q := (hP.exists_polynomial q).imp fun _ hq z hz => (h _ z hz).trans (hq z hz)

theorem congr_fun (hP : IsFlagOperator u P) {G G' : (Var ν → Fin N) → K}
    (h : ∀ y, IsDistinct y → G y = G' y) {z : Var ν → Fin N} (hz : IsDistinct z) :
    P G z = P G' z := by
  obtain ⟨c, hc⟩ := hP.exists_coeff
  rw [hc G z hz, hc G' z hz]
  exact sum_congr rfl fun σ _ => by rw [h _ (hz.comp σ)]

theorem comp (hP : IsFlagOperator u P) (hQ : IsFlagOperator u Q) :
    IsFlagOperator u fun G => P (Q G) where
  exists_coeff := by
    obtain ⟨c, hc⟩ := hP.exists_coeff
    obtain ⟨d, hd⟩ := hQ.exists_coeff
    refine ⟨fun ρ z => ∑ σ, c σ z * d (σ⁻¹ * ρ) (z ∘ levelPerm ν σ), fun G z hz => ?_⟩
    rw [hc _ z hz]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [hd _ _ (hz.comp σ), mul_sum]
    refine sum_equiv (Equiv.mulLeft σ) (by simp) fun τ _ => ?_
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_assoc]
    congr 2
  exists_polynomial q := by
    obtain ⟨q', hq⟩ := hQ.exists_polynomial q
    obtain ⟨q'', hq'⟩ := hP.exists_polynomial q'
    exact ⟨q'', fun z hz => (hP.congr_fun hq hz).trans (hq' z hz)⟩

theorem add (hP : IsFlagOperator u P) (hQ : IsFlagOperator u Q) :
    IsFlagOperator u fun G z => P G z + Q G z where
  exists_coeff := by
    obtain ⟨c, hc⟩ := hP.exists_coeff
    obtain ⟨d, hd⟩ := hQ.exists_coeff
    exact ⟨fun σ z => c σ z + d σ z, fun G z hz => by
      simp [hc G z hz, hd G z hz, add_mul, sum_add_distrib]⟩
  exists_polynomial q := by
    obtain ⟨a, ha⟩ := hP.exists_polynomial q
    obtain ⟨b, hb⟩ := hQ.exists_polynomial q
    exact ⟨a + b, fun z hz => by rw [map_add, ha z hz, hb z hz]⟩

theorem mul_polynomial (p : Pol ν) : IsFlagOperator u fun G y => evalVar u y p * G y where
  exists_coeff := ⟨fun σ z => if σ = 1 then evalVar u z p else 0, fun G z _ => by
    rw [Fintype.sum_eq_single 1 fun σ hσ => by simp [hσ]]
    simp [levelPerm]⟩
  exists_polynomial q := ⟨p * q, fun z _ => by rw [map_mul]⟩

theorem smul (a : ℝ) (hP : IsFlagOperator u P) :
    IsFlagOperator u fun G z => algebraMap ℝ K a * P G z where
  exists_coeff := by
    obtain ⟨c, hc⟩ := hP.exists_coeff
    exact ⟨fun σ z => algebraMap ℝ K a * c σ z, fun G z hz => by
      simp [hc G z hz, mul_sum, mul_assoc]⟩
  exists_polynomial q := by
    obtain ⟨q', hq⟩ := hP.exists_polynomial q
    exact ⟨MvPolynomial.C a * q', fun z hz => by
      rw [map_mul, hq z hz, evalVar, aeval_C]⟩

end IsFlagOperator

omit [Fintype I] in
/-- A polynomial less its image under an exchange of two variables is a multiple of their
difference. -/
theorem exists_sub_rename_swap_eq (v w : Var ν) (q : Pol ν) :
    ∃ r : Pol ν, q - rename (Equiv.swap v w) q = (MvPolynomial.X w - MvPolynomial.X v) * r := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨r, hr⟩ := hf
    obtain ⟨s, hs⟩ := hg
    exact ⟨r + s, by rw [map_add, mul_add, ← hr, ← hs]; ring⟩
  | mul_X f c hf =>
    obtain ⟨r, hr⟩ := hf
    obtain ⟨e, he⟩ : ∃ e : Pol ν, (MvPolynomial.X c : Pol ν) - MvPolynomial.X (Equiv.swap v w c) =
        (MvPolynomial.X w - MvPolynomial.X v) * e := by
      rcases eq_or_ne c v with rfl | hv
      · exact ⟨-1, by rw [Equiv.swap_apply_left]; ring⟩
      rcases eq_or_ne c w with rfl | hw
      · exact ⟨1, by rw [Equiv.swap_apply_right]; ring⟩
      · exact ⟨0, by rw [Equiv.swap_apply_of_ne_of_ne hv hw]; ring⟩
    refine ⟨r * MvPolynomial.X c + rename (Equiv.swap v w) f * e, ?_⟩
    rw [map_mul, rename_X]
    linear_combination (MvPolynomial.X c) * hr + rename (Equiv.swap v w) f * he

/-- Divided differences at exchanges are flag operators. -/
theorem isFlagOperator_stepAt (hu : Function.Injective u) (e : Exchange ν) :
    IsFlagOperator u (stepAt u e) where
  exists_coeff := by
    obtain ⟨i, a, b, hab⟩ := e
    let d : (Var ν → Fin N) → K := fun z => (u (i, z ⟨i, b⟩) - u (i, z ⟨i, a⟩))⁻¹
    refine ⟨fun σ z => (if σ = 1 then d z else 0) -
      (if σ = Pi.mulSingle i (Equiv.swap a b) then d z else 0), fun G z _ => ?_⟩
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
      stepAt, exchange_eq_comp, d]
    rw [div_eq_inv_mul, mul_sub]
    congr 2
  exists_polynomial q := by
    obtain ⟨i, a, b, hab⟩ := e
    obtain ⟨r, hr⟩ := exists_sub_rename_swap_eq (⟨i, a⟩ : Var ν) ⟨i, b⟩ q
    refine ⟨r, fun z hz => ?_⟩
    have hne : u (i, z ⟨i, b⟩) - u (i, z ⟨i, a⟩) ≠ 0 := sub_ne_zero.2 fun h => by
      have := congrArg Fin.val (hz i (Prod.ext_iff.1 (hu h)).2)
      omega
    have hfst : ∀ v, (Equiv.swap (⟨i, a⟩ : Var ν) ⟨i, b⟩ v).1 = v.1 := fun v => by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
    have hren : evalVar u (exchange z i a b) q =
        evalVar u z (rename (Equiv.swap (⟨i, a⟩ : Var ν) ⟨i, b⟩) q) := by
      rw [evalVar_rename, evalVar]
      congr 2
      funext v
      rw [hfst]
      rfl
    simp only [stepAt]
    rw [hren, ← map_sub, hr, map_mul, map_sub, div_eq_iff hne]
    simp only [evalVar, aeval_X]
    ring

theorem isFlagOperator_stepList (hu : Function.Injective u) (l : List (Exchange ν)) :
    IsFlagOperator u (stepList u l) := by
  induction l with
  | nil => exact IsFlagOperator.id
  | cons e l ih => exact (isFlagOperator_stepAt hu e).comp ih

namespace Stage

variable (u) in
/-- The value of the class of a node at a choice. -/
def nodeValue (S : Stage ν N) (p : Fin S.numNodes → I × Fin N) (r : Fin S.numNodes) : K :=
  ∑ x ∈ S.config.blockSet (S.config.nodeBlock r) \ S.config.kernel p r, u x

open Classical in
/-- The step of `exists_isFlagOperator_total`. -/
theorem exists_isFlagOperator_push (hu : Function.Injective u) {S : Stage ν N} (hS : S.IsGood)
    (e : Exchange ν)
    (ih : ∀ g : MvPolynomial (Fin S.numNodes) ℝ,
      ∃ P, IsFlagOperator u P ∧ ∀ F : (Var ν → Fin N) → (Var ν → Fin N) → K,
        S.total u (fun p => MvPolynomial.aeval (S.nodeValue u p) g * F (S.start p) (S.pos p)) =
          (Stage.base ν N).total u fun p =>
            P (F ((Stage.base ν N).start p)) ((Stage.base ν N).pos p))
    (g : MvPolynomial (Fin (S.push e.vertex e.lower e.upper).numNodes) ℝ) :
    ∃ P, IsFlagOperator u P ∧ ∀ F : (Var ν → Fin N) → (Var ν → Fin N) → K,
      (S.push e.vertex e.lower e.upper).total u (fun p =>
          MvPolynomial.aeval ((S.push e.vertex e.lower e.upper).nodeValue u p) g *
            F ((S.push e.vertex e.lower e.upper).start p)
              ((S.push e.vertex e.lower e.upper).pos p)) =
        (Stage.base ν N).total u fun p =>
          P (F ((Stage.base ν N).start p)) ((Stage.base ν N).pos p) := by
  induction g using MvPolynomial.induction_on' with
  | add f h hf hh =>
    obtain ⟨P, hP, hPd⟩ := hf
    obtain ⟨Q, hQ, hQd⟩ := hh
    refine ⟨_, hP.add hQ, fun F => ?_⟩
    simp only [map_add, add_mul, Stage.total, add_div, sum_add_distrib]
    exact congrArg₂ (· + ·) (hPd F) (hQd F)
  | monomial d a =>
    obtain ⟨i, la, lb, hab⟩ := e
    let m := d (Fin.last _)
    let Ω : Pol ν := ∑ s ∈ Ici lb, MvPolynomial.X (⟨i, s⟩ : Var ν)
    let g' : MvPolynomial (Fin S.numNodes) ℝ :=
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun r => d r.castSucc) a
    obtain ⟨P, hP, hPd⟩ := ih g'
    let Q : ((Var ν → Fin N) → K) → (Var ν → Fin N) → K := fun G =>
      stepAt u ⟨i, la, lb, hab⟩ fun y => evalVar u y (Ω ^ m) * G y
    refine ⟨fun G => P (Q G), hP.comp ((isFlagOperator_stepAt hu _).comp
      (IsFlagOperator.mul_polynomial _)), fun F => ?_⟩
    refine Eq.trans ?_ (hPd fun x => Q (F x))
    rw [hS.total_push hab]
    refine sum_congr rfl fun p hp => ?_
    have hp' := (mem_filter.1 hp).2
    obtain ⟨h1, h2⟩ := hS.pos_push_snoc hab hp'
    have hval : ∀ x z, (S.push i la lb).config.IsPick (Fin.snoc p x) →
        (S.push i la lb).pos (Fin.snoc p x) = z →
        MvPolynomial.aeval ((S.push i la lb).nodeValue u (Fin.snoc p x))
            (MvPolynomial.monomial d a) =
          MvPolynomial.aeval (S.nodeValue u p) g' *
            evalVar u z (Ω ^ m) := by
      intro x z hq hz
      simp only [g', aeval_monomial, map_pow]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc, mul_assoc]
      congr 2
      · refine prod_congr rfl fun r _ => ?_
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, nodeValue, kernel_push,
          Fin.init_snoc, blockSet_push]
        congr 1
        simp
      · congr 1
        have hk := hS.kernel_last hab hq
        rw [nodeValue, nodeBlock_push_last, blockSet_push]
        refine (sum_congr (congrArg (S.config.blockSet i \ ·)
          (hk.trans (congrArg (fun y => levelSet y i (lb : ℕ)) hz))) fun _ _ => rfl).trans ?_
        have hinj : Function.Injective fun s => z ⟨i, s⟩ :=
          hz ▸ (hS.push hab).pos_injective _ hq i
        simp only [Ω, evalVar, map_sum, aeval_X]
        rw [← sum_image (g := fun s => (i, z ⟨i, s⟩))
          fun s _ t _ h => hinj (Prod.ext_iff.1 h).2]
        refine sum_congr ?_ fun _ _ => rfl
        ext ⟨j, y⟩
        simp only [mem_image, mem_Ici, mem_sdiff, Configuration.mem_blockSet, mem_levelSet,
          Prod.mk.injEq, not_and, not_forall, not_not]
        constructor
        · rintro ⟨rfl, h⟩
          obtain ⟨s, hs, hy⟩ := h rfl
          exact ⟨s, hs, rfl, hy⟩
        · rintro ⟨s, hs, rfl, rfl⟩
          exact ⟨rfl, fun _ => ⟨s, hs, rfl⟩⟩
    have hqa : (S.push i la lb).config.IsPick (Fin.snoc p (i, S.pos p ⟨i, la⟩)) :=
      (hS.isPick_push_iff hab _).2 (by simp [hp'])
    have hqb : (S.push i la lb).config.IsPick (Fin.snoc p (i, S.pos p ⟨i, lb⟩)) :=
      (hS.isPick_push_iff hab _).2 (by simp [hp'])
    beta_reduce
    show (_ * F _ _ - _ * F _ _) / _ / _ = _
    rw [h1, h2, hval _ _ hqa h2, hval _ _ hqb h1]
    simp only [Q, stepAt]
    rw [Fin.init_snoc, Fin.init_snoc]
    ring

open Classical in
/-- The weighted sum over exchanges of a polynomial in the classes of the nodes times a function
of the coordinates is a flag operator applied to the function. -/
theorem exists_isFlagOperator_total (hu : Function.Injective u) (l : List (Exchange ν))
    (g : MvPolynomial (Fin ((Stage.base ν N).pushList l).numNodes) ℝ) :
    ∃ P, IsFlagOperator u P ∧ ∀ F : (Var ν → Fin N) → (Var ν → Fin N) → K,
      ((Stage.base ν N).pushList l).total u (fun p =>
          MvPolynomial.aeval (((Stage.base ν N).pushList l).nodeValue u p) g *
            F (((Stage.base ν N).pushList l).start p) (((Stage.base ν N).pushList l).pos p)) =
        (Stage.base ν N).total u fun p =>
          P (F ((Stage.base ν N).start p)) ((Stage.base ν N).pos p) := by
  induction l using List.reverseRecOn with
  | nil =>
    -- the classes of the first chains are sums of coordinates
    let Ω : Fin (Stage.base ν N).numNodes → Pol ν := fun n =>
      ∑ s ∈ Ici ((nodeIndex ν).symm n).2,
        MvPolynomial.X (⟨((nodeIndex ν).symm n).1, s⟩ : Var ν)
    refine ⟨fun G y => evalVar u y (MvPolynomial.aeval Ω g) * G y,
      IsFlagOperator.mul_polynomial _, fun F => ?_⟩
    refine sum_congr rfl fun p hp => ?_
    have hp' := (mem_filter.1 hp).2
    obtain ⟨hfst, hinj⟩ := (isPick_base_iff p).1 hp'
    congr 2
    have hΩ : (evalVar u ((Stage.base ν N).pos p)).comp (MvPolynomial.aeval Ω) =
        MvPolynomial.aeval ((Stage.base ν N).nodeValue u p) := by
      refine MvPolynomial.algHom_ext fun n => ?_
      obtain ⟨⟨i, r⟩, rfl⟩ := (nodeIndex ν).surjective n
      have hΩr : Ω (nodeIndex ν ⟨i, r⟩) = ∑ s ∈ Ici r, MvPolynomial.X (⟨i, s⟩ : Var ν) :=
        congrArg (fun v : Var ν => ∑ s ∈ Ici v.2, (MvPolynomial.X (⟨v.1, s⟩ : Var ν) : Pol ν))
          ((nodeIndex ν).symm_apply_apply ⟨i, r⟩)
      rw [AlgHom.comp_apply, aeval_X, aeval_X, hΩr, map_sum, nodeValue, nodeBlock_base]
      have hk := upSet_baseChain p hfst i r.castSucc
      rw [baseChain_castSucc] at hk
      change (Stage.base ν N).config.kernel p _ = _ at hk
      rw [hk]
      simp only [evalVar, aeval_X]
      rw [← sum_image (g := fun s => (i, (p (nodeIndex ν ⟨i, s⟩)).2))
        fun s _ t _ h => hinj i (Prod.ext_iff.1 h).2]
      refine sum_congr ?_ fun _ _ => rfl
      ext ⟨j, x⟩
      simp only [mem_image, mem_Ici, mem_sdiff, Configuration.mem_blockSet, mem_levelSet,
        Prod.mk.injEq, Fin.val_castSucc, not_and, not_forall, not_not]
      constructor
      · rintro ⟨s, hs, rfl, rfl⟩
        exact ⟨rfl, fun _ => ⟨s, hs, rfl⟩⟩
      · rintro ⟨rfl, h⟩
        obtain ⟨s, hs, hx⟩ := h rfl
        exact ⟨s, hs, rfl, hx⟩
    exact congrArg (fun t => t * _) (AlgHom.congr_fun hΩ g).symm
  | append_singleton l e ih =>
    revert g
    rw [pushList_append]
    exact exists_isFlagOperator_push hu (isGood_base.pushList l) e ih

end Stage

/-- The product over the vertices of the signs of the permutations of their levels. -/
def levelSign (σ : ∀ i, Equiv.Perm (Fin (ν i))) : ℤˣ := ∏ i, Equiv.Perm.sign (σ i)

variable (u) in
/-- The value of a polynomial in two sets of variables at two families of coordinates. -/
noncomputable def evalPair (z w : Var ν → Fin N) : MvPolynomial (Var ν ⊕ Var ν) ℝ →ₐ[ℝ] K :=
  MvPolynomial.aeval (Sum.elim (fun v => u (v.1, z v)) fun v => u (v.1, w v))

omit [DecidableEq I] [Algebra ℝ K] in
theorem levelDelta_comp (z : Var ν → Fin N) (σ : ∀ i, Equiv.Perm (Fin (ν i))) :
    Stage.levelDelta u (z ∘ levelPerm ν σ) = ((levelSign σ : ℤ) : K) * Stage.levelDelta u z := by
  simp only [Stage.levelDelta, levelSign, Fintype.prod_sigma, Units.coe_prod, Int.cast_prod,
    ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (σ i).prod_Ioi_comp_eq_sign_mul_prod
    (f := fun r s => u (i, z ⟨i, r⟩) - u (i, z ⟨i, s⟩)) fun r s => (neg_sub _ _).symm

/-- Every flag operator has a polynomial kernel. -/
theorem IsFlagOperator.exists_kernel (hu : Function.Injective u)
    {P : ((Var ν → Fin N) → K) → (Var ν → Fin N) → K} (hP : IsFlagOperator u P) :
    ∃ π : MvPolynomial (Var ν ⊕ Var ν) ℝ, ∀ G z, IsDistinct z →
      P G z = (∑ σ : ∀ i, Equiv.Perm (Fin (ν i)), ((levelSign σ : ℤ) : K) *
        evalPair u z (z ∘ levelPerm ν σ) π * G (z ∘ levelPerm ν σ)) / Stage.levelDelta u z := by
  classical
  obtain ⟨c, hc⟩ := hP.exists_coeff
  let E : MvPolynomial (Var ν ⊕ Var ν) ℝ :=
    ∏ v : Var ν, ∏ s ∈ Ioi v.2,
      (MvPolynomial.X (Sum.inl v) - MvPolynomial.X (Sum.inr ⟨v.1, s⟩))
  let E' := MvPolynomial.sumAlgEquiv ℝ (Var ν) (Var ν) E
  choose q hq using fun d : Var ν →₀ ℕ => hP.exists_polynomial (MvPolynomial.monomial d 1)
  let π : MvPolynomial (Var ν ⊕ Var ν) ℝ :=
    ∑ d ∈ E'.support, rename Sum.inl (q d) * rename Sum.inr (E'.coeff d)
  refine ⟨π, fun G z hz => ?_⟩
  have hE : ∀ y w : Var ν → Fin N, evalPair u y w E =
      ∑ d ∈ E'.support, evalVar u y (MvPolynomial.monomial d 1) * evalVar u w (E'.coeff d) := by
    intro y w
    have hcomp : ∀ f : MvPolynomial (Var ν) (MvPolynomial (Var ν) ℝ),
        evalPair u y w ((MvPolynomial.sumAlgEquiv ℝ (Var ν) (Var ν)).symm f) =
          MvPolynomial.eval₂ (evalVar u w).toRingHom (fun v => u (v.1, y v)) f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C p =>
        rw [eval₂_C]
        induction p using MvPolynomial.induction_on with
        | C a => simp [evalPair, evalVar]
        | add f g hf hg => simp only [map_add, hf, hg]
        | mul_X f v hf => simp only [map_mul, hf]; simp [evalPair, evalVar]
      | add f g hf hg => simp only [map_add, eval₂_add, hf, hg]
      | mul_X f v hf => simp only [map_mul, eval₂_mul, hf]; simp [evalPair]
    conv_lhs => rw [← (MvPolynomial.sumAlgEquiv ℝ (Var ν) (Var ν)).symm_apply_apply E]
    rw [hcomp, eval₂_eq]
    refine sum_congr rfl fun d _ => ?_
    simp only [evalVar, aeval_monomial, map_one, one_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [mul_comm]
    rfl
  have hπ : ∀ w, evalPair u z w π = ∑ τ, c τ z * evalPair u (z ∘ levelPerm ν τ) w E := by
    intro w
    simp only [π, map_sum, map_mul, hE, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    have h1 : evalPair u z w (rename Sum.inl (q d)) = evalVar u z (q d) := by
      rw [evalPair, aeval_rename]; rfl
    have h2 : evalPair u z w (rename Sum.inr (E'.coeff d)) = evalVar u w (E'.coeff d) := by
      rw [evalPair, aeval_rename]; rfl
    rw [h1, h2, ← hq d z hz, hc _ z hz, sum_mul]
    exact sum_congr rfl fun τ _ => by ring
  have hdiag : ∀ y : Var ν → Fin N, evalPair u y y E = Stage.levelDelta u y := fun y => by
    simp [E, Stage.levelDelta, evalPair]
  have hoff : ∀ σ τ, τ ≠ σ → evalPair u (z ∘ levelPerm ν τ) (z ∘ levelPerm ν σ) E = 0 := by
    intro σ τ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    obtain ⟨r, s, hrs, he⟩ : ∃ r s : Fin (ν i), r < s ∧ τ i r = σ i s := by
      by_contra hcon
      push Not at hcon
      have hle : ∀ s, s ≤ (τ i)⁻¹ (σ i s) := fun s => not_lt.1 fun h =>
        hcon _ s h (by simp)
      refine hi (Equiv.ext fun s => ?_)
      have hsum : ∑ s, (((τ i)⁻¹ * σ i) s : ℕ) = ∑ s : Fin (ν i), (s : ℕ) :=
        Equiv.sum_comp ((τ i)⁻¹ * σ i) fun s => (s : ℕ)
      have := (sum_eq_sum_iff_of_le fun s _ => Fin.le_def.1 (hle s)).1 hsum.symm s (mem_univ s)
      have h' : (τ i)⁻¹ (σ i s) = s := (Fin.ext this).symm
      conv_lhs => rw [← h']
      simp
    refine (map_prod _ _ _).trans (prod_eq_zero (mem_univ (⟨i, r⟩ : Var ν)) ?_)
    rw [map_prod]
    refine prod_eq_zero (mem_Ioi.2 hrs) ?_
    simp [evalPair, levelPerm, he]
  rw [hc G z hz, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [hπ, Fintype.sum_eq_single σ fun τ hτ => by rw [hoff σ τ hτ, mul_zero], hdiag,
    levelDelta_comp]
  have hne := Stage.levelDelta_ne_zero hu hz
  rcases Int.units_eq_one_or (levelSign σ) with h | h <;> simp [h] <;> field_simp

end QuantumGroup.PositivityRoute
