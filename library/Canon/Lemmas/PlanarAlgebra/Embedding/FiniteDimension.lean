/-
Finite dimension of the spaces of a positive planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Positivity bounds the dimensions

In a calculus of cups, caps and insertions whose spaces without points are spanned by the empty
diagram, let the closure of `adj x * x` be positive for every non-zero box `x` on the unshaded
side.  The boxes with `N` points then carry an inner product, and for orthonormal `v i` the sum of
the `v i` placed above their reflections is a projection on `N` strings of trace equal to the
number of the `v i`.  So there are at most `δ ^ N` of them, and every space is finite-dimensional.
A shaded planar star algebra with the axioms of a subfactor planar algebra other than finite
dimension therefore has finite-dimensional spaces.
-/

noncomputable section

namespace PlanarEmbedding

open scoped ComplexConjugate

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SliceCalculus

/-- A string on the left loses no box, as the string closes to a loop. -/
theorem eq_zero_of_ins_one (K : SliceCalculus W) (hδ : K.δ ≠ 0) {j : ℕ} {y : W true}
    (hy : y ∈ K.gr true j) (h0 : K.ins 1 y (K.cup 0 (K.unit false)) = 0) : y = 0 := by
  have hz : K.cup 0 (K.unit false) ∈ K.gr false 2 := K.cup_mem (K.unit_mem _) le_rfl
  have hu := K.unit_mem true
  have hc : K.cup 0 (K.unit true) ∈ K.gr true 2 := K.cup_mem hu le_rfl
  have hc2 : K.cup 1 (K.cup 0 (K.unit true)) ∈ K.gr true (2 + 2) := K.cup_mem hc (by omega)
  have hz1 : K.ins 1 (K.cup 0 (K.unit false)) (K.cup 0 (K.unit true)) =
      K.cup 1 (K.cup 0 (K.unit true)) :=
    (K.ins_cup (p := 1) (q := 0) rfl (K.unit_mem false) hc (by omega) le_rfl).trans
      (congrArg (K.cup 1) (K.unit_ins (p := 1) rfl hc (by omega)))
  have e : K.ins 1 (K.ins 1 y (K.cup 0 (K.unit false))) (K.cup 0 (K.unit true)) =
      K.ins 2 y (K.cup 1 (K.cup 0 (K.unit true))) :=
    (K.ins_ins (p := 1) (q := 1) rfl rfl hz hy hc (by omega) (by omega)).trans
      (congrArg (K.ins 2 y) hz1)
  rw [h0, map_zero, LinearMap.zero_apply] at e
  have e1 : (0 : W true) = K.ins 0 y (K.cup 0 (K.unit true)) :=
    ((map_zero (K.cap 0)).symm.trans (congrArg (K.cap 0) e)).trans
      ((K.cap_ins_left (p := 0) (q := 0) rfl hy hc2 le_rfl (Nat.zero_le 2)).trans
        (congrArg (K.ins 0 y) (K.cap_cup_succ (p := 0) hc (by omega))))
  have e2 := congrArg (K.cap (0 + j)) e1
  rw [map_zero, K.cap_ins_right (m := 0) (shade_zero true).symm hy hc le_rfl le_rfl,
    K.cap_cup_self hu le_rfl, map_smul, K.ins_unit hy] at e2
  exact (smul_eq_zero.1 e2.symm).resolve_left (by exact_mod_cast hδ)

end SliceCalculus

/-- A calculus with a linear coefficient of the empty diagram and positive closures. -/
structure PositiveCalculus (W : Bool → Type*) [∀ s, AddCommGroup (W s)]
    [∀ s, Module ℂ (W s)] extends StarCalculus W where
  /-- The coefficient of the empty diagram. -/
  coeff : W false →ₗ[ℂ] ℂ
  coeff_unit : coeff (unit false) = 1
  eq_coeff_smul : ∀ {y : W false}, y ∈ gr false 0 → y = coeff y • unit false
  δ_pos : 0 < δ
  positive : ∀ {n : ℕ} {x : W false}, x ∈ gr false (n + n) → x ≠ 0 →
    ∃ r : ℝ, 0 < r ∧
      coeff (contractWith (W := W) cap (s := false) 0 n
        (contractWith (W := W) cap (s := false) n n (ins 0 (adj x) x))) = (r : ℂ)

namespace PositiveCalculus

variable (K : PositiveCalculus W) {N : ℕ}

/-- The pairing of two boxes with `N` points. -/
def pair (x y : W false) (N : ℕ) : ℂ :=
  K.coeff (K.act 0 N (K.adj x) y)

/-- Pairing is conjugate symmetric. -/
theorem conj_pair {x y : W false} (hN : Even N) (hx : x ∈ K.gr false N) (hy : y ∈ K.gr false N) :
    conj (K.pair y x N) = K.pair x y N := by
  have hm : K.act 0 N (K.adj y) x ∈ K.gr false 0 :=
    K.act_mem (r := 0) (by simpa using K.adj_mem hy) (by simpa using hx)
  have e : K.adj (K.act 0 N (K.adj y) x) = K.act 0 N (K.adj x) y := by
    rw [K.adj_act (a := 0) (by simpa using hN) (by simpa using K.adj_mem hy) (by simpa using hx),
      K.adj_adj]
  rw [K.eq_coeff_smul hm, map_smulₛₗ, K.adj_unit] at e
  rw [pair, pair, ← e, map_smul, K.coeff_unit, smul_eq_mul, mul_one]

/-- Pairing a box with itself is positive. -/
theorem pair_self {n : ℕ} {x : W false} (hx : x ∈ K.gr false (n + n)) (hne : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ K.pair x x (n + n) = (r : ℂ) := by
  obtain ⟨r, hr, he⟩ := K.positive hx hne
  refine ⟨r, hr, ?_⟩
  rw [pair, SliceCalculus.act_apply, K.contract_add, Nat.zero_add]
  exact he

/-- The inner product of the boxes with `n + n` points. -/
@[reducible] def core (n : ℕ) : InnerProductSpace.Core ℂ (K.gr false (n + n)) where
  inner x y := K.pair x.1 y.1 (n + n)
  conj_inner_symm x y := K.conj_pair ⟨n, rfl⟩ x.2 y.2
  re_inner_nonneg x := by
    rcases eq_or_ne x.1 0 with hx | hx
    · simp [pair, hx]
    · obtain ⟨r, hr, he⟩ := K.pair_self x.2 hx
      simp [he, hr.le]
  definite x hx := by
    by_contra hne
    obtain ⟨r, hr, he⟩ := K.pair_self x.2 fun h => hne (Subtype.ext h)
    exact hr.ne' (by simpa [he] using hx)
  add_left x y z := by simp [pair]
  smul_left x y r := by simp [pair]

/-- A box with `N` points above the reflection of one. -/
def outer (v w : W false) (N : ℕ) : W false :=
  K.act N 0 v (K.adj w)

variable {v w v' w' : W false}

/-- A box with `N` points above the reflection of one has `N + N` points. -/
theorem outer_mem (hv : v ∈ K.gr false N) (hw : w ∈ K.gr false N) :
    K.outer v w N ∈ K.gr false (N + N) :=
  K.act_mem (by simpa using hv) (by simpa using K.adj_mem hw)

/-- Composing two such boxes pairs their inner halves. -/
theorem outer_act (hv : v ∈ K.gr false N) (hw : w ∈ K.gr false N) (hv' : v' ∈ K.gr false N)
    (hw' : w' ∈ K.gr false N) :
    K.act N N (K.outer v w N) (K.outer v' w' N) = K.pair w v' N • K.outer v w' N := by
  have ha : K.adj w' ∈ K.gr false N := K.adj_mem hw'
  have hm : K.act 0 N (K.adj w) v' ∈ K.gr false 0 :=
    K.act_mem (r := 0) (by simpa using K.adj_mem hw) (by simpa using hv')
  have hout := K.outer_mem hv' hw'
  simp only [outer] at hout ⊢
  rw [K.act_assoc (c := N) (b := 0) (a := N) (r := N) (f := v) (g := K.adj w)
      (by simpa using hv) (by simpa using K.adj_mem hw) hout,
    ← K.act_assoc (c := 0) (b := N) (a := 0) (r := N) (f := K.adj w) (g := v') (y := K.adj w')
      (by simpa using K.adj_mem hw) (by simpa using hv') (by simpa using ha),
    K.eq_coeff_smul hm, map_smul, LinearMap.smul_apply, map_smul]
  congr 1
  rw [SliceCalculus.act_apply (c := 0) (b := 0), SliceCalculus.contract_zero,
    K.unit_ins (shade_zero false).symm ha (Nat.zero_le _)]

/-- Reflecting such a box exchanges its halves. -/
theorem adj_outer (hN : Even N) (hv : v ∈ K.gr false N) (hw : w ∈ K.gr false N) :
    K.adj (K.outer v w N) = K.outer w v N := by
  rw [outer, K.adj_act (a := N) (by simpa using hN) (by simpa using hv)
    (by simpa using K.adj_mem hw), K.adj_adj, outer]

/-- The closure of such a box is the pairing of its halves. -/
theorem contract_outer (hN : Even N) (hv : v ∈ K.gr false N) (hw : w ∈ K.gr false N) :
    K.coeff (K.contract 0 N (K.outer v w N)) = K.pair w v N := by
  rw [outer, K.contract_act_comm (by simpa using hN) (by simpa using hv)
    (by simpa using K.adj_mem hw), SliceCalculus.contract_zero, pair]

/-- The closure of `N` strings. -/
theorem coeff_contract_idn (N : ℕ) :
    K.coeff (K.contract 0 N (K.idn false N)) = (K.δ : ℂ) ^ N := by
  induction N with
  | zero => simp [K.coeff_unit]
  | succ n ih =>
    rw [K.contract_add n 1 0, Nat.zero_add, SliceCalculus.idn_succ, SliceCalculus.contract_succ,
      SliceCalculus.contract_zero, K.cap_cup_self (K.idn_mem n) (Nat.le_add_right n n), map_smul,
      map_smul, ih, smul_eq_mul, pow_succ']

/-- Orthonormal boxes are at most as many as the closure of the strings is large. -/
theorem card_le {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → W false)
    (hv : ∀ i, v i ∈ K.gr false (n + n))
    (ho : ∀ i j, i ≠ j → K.pair (v i) (v j) (n + n) = 0)
    (h1 : ∀ i, K.pair (v i) (v i) (n + n) = 1) :
    (Fintype.card ι : ℝ) ≤ K.δ ^ (n + n) := by
  classical
  set p : W false := ∑ i, K.outer (v i) (v i) (n + n)
  have hp : p ∈ K.gr false (n + n + (n + n)) :=
    Submodule.sum_mem _ fun i _ => K.outer_mem (hv i) (hv i)
  have hpar : Even (n + n + (n + n)) := ⟨n + n, rfl⟩
  have hpp : K.act (n + n) (n + n) p p = p := by
    simp only [p, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [K.outer_act (hv i) (hv i) (hv i) (hv i), h1, one_smul]
    · intro j _ hj
      rw [K.outer_act (hv j) (hv j) (hv i) (hv i), ho j i hj, zero_smul]
    · simp
  have hadj : K.adj p = p := by
    simp only [p, map_sum, K.adj_outer ⟨n, rfl⟩ (hv _) (hv _)]
  set q : W false := K.idn false (n + n) - p
  have hi := K.idn_mem (s := false) (n + n)
  have hq : q ∈ K.gr false (n + n + (n + n)) := Submodule.sub_mem _ hi hp
  have hqq : K.act (n + n) (n + n) (K.adj q) q = q := by
    rw [show K.adj q = q by simp [q, map_sub, hadj, K.adj_idn]]
    simp only [q, map_sub, LinearMap.sub_apply, K.idn_act hi, K.idn_act hp,
      K.act_idn hp hpar, hpp, sub_self, sub_zero]
  have hval : K.coeff (K.contract 0 (n + n) q) = ((K.δ ^ (n + n) - Fintype.card ι : ℝ) : ℂ) := by
    simp [q, p, map_sub, map_sum, K.coeff_contract_idn, K.contract_outer ⟨n, rfl⟩ (hv _) (hv _),
      h1]
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0, map_zero, map_zero, eq_comm, Complex.ofReal_eq_zero] at hval
    linarith
  · obtain ⟨r, hr, he⟩ := K.positive hq h0
    have he' : K.coeff (K.contract 0 (n + n) (K.act (n + n) (n + n) (K.adj q) q)) = (r : ℂ) := he
    rw [hqq, hval, Complex.ofReal_inj] at he'
    linarith

/-- The unshaded side is finite-dimensional. -/
theorem finite_false (n : ℕ) : FiniteDimensional ℂ (K.gr false (n + n)) := by
  refine Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt (rank_le fun s hs => ?_)
    (Cardinal.natCast_lt_aleph0 (n := ⌊K.δ ^ (n + n)⌋₊)))
  let _ := (K.core n).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (K.gr false (n + n)) := InnerProductSpace.ofCore (K.core n).toCore
  let S := Submodule.span ℂ (s : Set (K.gr false (n + n)))
  have : FiniteDimensional ℂ S := FiniteDimensional.span_finset ℂ s
  let b := stdOrthonormalBasis ℂ S
  have hpair : ∀ i j, K.pair (b i).1.1 (b j).1.1 (n + n) = if i = j then 1 else 0 :=
    fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  refine Nat.le_floor ?_
  have hc := K.card_le (fun i => (b i).1.1) (fun i => (b i).1.2)
    (fun i j hij => by simp [hpair, hij]) (fun i => by simp [hpair])
  rwa [Fintype.card_fin, finrank_span_finset_eq_card hs] at hc

/-- A string on the left embeds the shaded side in the unshaded one. -/
theorem finite_true (n : ℕ) : FiniteDimensional ℂ (K.gr true (n + n)) := by
  have := K.finite_false (n + 1)
  have hz : K.cup 0 (K.unit false) ∈ K.gr false 2 := K.cup_mem (K.unit_mem _) le_rfl
  let f : K.gr true (n + n) →ₗ[ℂ] K.gr false (n + 1 + (n + 1)) :=
    ((K.ins 1).flip (K.cup 0 (K.unit false))).restrict fun y hy => by
      rw [LinearMap.flip_apply, show n + 1 + (n + 1) = 2 + (n + n) by omega]
      exact K.ins_mem (p := 1) rfl hy hz (by omega)
  refine FiniteDimensional.of_injective f ((injective_iff_map_eq_zero f).2 fun y hy => ?_)
  exact Subtype.ext (K.eq_zero_of_ins_one K.δ_pos.ne' y.2 (congrArg Subtype.val hy))

end PositiveCalculus

open ShadedPlanar

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

/-- Positivity of the trace makes the spaces of a planar algebra finite-dimensional. -/
theorem finiteDimensional_of_positive (h : IsPlanarStarAlgebra O)
    (hne : O.empty false ≠ 0)
    (hspan : ∀ x : P (false, 0), ∃ c : ℂ, c • O.empty false = x) (hδ : 0 < δ)
    (hloop : HasLoopValue O (δ : ℂ))
    (hpos : ∀ (n : ℕ) (x : P (false, n)), x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ O.rightTrace (O.mul (O.star x) x) = (r : ℂ)) (c : Colour) :
    FiniteDimensional ℂ (P c) := by
  have hscalar : ∀ {x : P (false, 0)} {a : ℂ}, a • O.empty false = x → O.scalar false x = a := by
    intro x a ha
    have hu : ∃! d : ℂ, d • O.empty false = x :=
      ⟨a, ha, fun d hd => smul_left_injective ℂ hne (hd.trans ha.symm)⟩
    rw [Operations.scalar, dif_pos hu]
    exact smul_left_injective ℂ hne (hu.exists.choose_spec.trans ha.symm)
  let ev : Tower P false →ₗ[ℂ] ℂ :=
    { toFun := fun y => O.scalar false (y 0)
      map_add' := fun x y => by
        obtain ⟨a, ha⟩ := hspan (x 0)
        obtain ⟨b, hb⟩ := hspan (y 0)
        rw [hscalar ha, hscalar hb]
        exact hscalar (by rw [add_smul, ha, hb]; rfl)
      map_smul' := fun r x => by
        obtain ⟨a, ha⟩ := hspan (x 0)
        rw [hscalar ha]
        exact hscalar (by rw [RingHom.id_apply, smul_eq_mul, mul_smul, ha]; rfl) }
  have hev : ∀ a : P (false, 0), ev (towerSingle (c := (false, 0)) a) = O.scalar false a :=
    fun a => by simp [ev, towerSingle]
  let K : PositiveCalculus (Tower P) :=
    { toStarCalculus := starCalculus h hloop
      coeff := ev
      coeff_unit := (hev (O.empty false)).trans (hscalar (one_smul ℂ _))
      eq_coeff_smul := fun {y} hy => by
        obtain ⟨a, ha⟩ := hspan (y 0)
        funext k
        rcases eq_or_ne k 0 with rfl | hk
        · show y 0 = O.scalar false (y 0) • towerUnit O false 0
          rw [hscalar ha, ← ha]
          simp [towerUnit, towerSingle, Operations.empty]
          rfl
        · rw [hy k (by omega), Pi.smul_apply]
          simp [starCalculus, sliceCalculus, towerUnit, towerSingle, Pi.single_eq_of_ne hk]
      δ_pos := hδ
      positive := fun {n x} hx hne' => by
        rcases tower_cases hx with rfl | ⟨k, a, hk, rfl⟩
        · exact absurd rfl hne'
        obtain rfl : k = n := by omega
        obtain ⟨r, hr, he⟩ := hpos k a fun ha => hne' (by rw [ha, map_zero])
        refine ⟨r, hr, he ▸ ?_⟩
        show ev (contractWith (W := Tower P) (towerCap h.toIsPlanarAlgebra) 0 k
          ((starCalculus h hloop).act k k (towerAdj h (towerSingle (c := (false, k)) a))
            (towerSingle (c := (false, k)) a))) = _
        rw [towerAdj_single, ← towerSingle_mul, ← towerSingle_closeRight, Operations.rightTrace,
          ← hev] }
  obtain ⟨s, n⟩ := c
  have : FiniteDimensional ℂ (towerGr P s (n + n)) :=
    match s with
    | false => K.finite_false n
    | true => K.finite_true n
  exact FiniteDimensional.of_injective
    ((towerSingle (P := P) (c := (s, n))).codRestrict (towerGr P s (n + n)) fun a => by
      have := towerSingle_mem (P := P) (c := (s, n)) a
      rwa [two_mul] at this)
    fun x y e => Pi.single_injective (M := fun k => P (s, k)) n (congrArg Subtype.val e)

end PlanarEmbedding

end
