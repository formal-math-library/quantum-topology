/-
From a flag through a point of the torus to the line of the highest weight.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Bruhat
import Canon.Lemmas.StatementNotions.GenusOne.FlaggedPoints
import Mathlib.Algebra.CharZero.Infinite

/-!
# From any flag to the highest line

Lemmas only.  Let `s` be a point of the torus and `g` a point of the group such that `g⁻¹ s g` lies
in the Borel subgroup, with the torus part `s`.  By the decomposition of Bruhat, the leading part of
the image of the highest line under `g` is its image under an element of the Weyl group that fixes
`s`.  If the reflections that fix `s` generate these elements, a cone that contains the image under
`g` and has enough symmetry contains the highest line.

## Main definitions

* `HopfAlgebra.CellDatum.MovesTorus`: a point acts on the torus by an automorphism of its
  characters.
* `HopfAlgebra.repMatrix`: the matrix of a point in a representation.

## Main results

* `StatementNotions.GenusOne.single_mem_of_isFlagged`
-/

noncomputable section

open HopfAlgebra
open Multiplicative (ofAdd)
open scoped Matrix

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y]

namespace CellDatum

variable (D : CellDatum k H ι X Y)

/-- The point `n` moves the torus by the automorphism `w` of the characters, over all algebras. -/
def MovesTorus (n : Points k H k) (w : X ≃ₗ[ℤ] X) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (t : Multiplicative X →* R),
    pointsMap k H (Algebra.ofId k R) n * D.tor t =
      D.tor (t.comp (AddMonoidHom.toMultiplicative w.toLinearMap.toAddMonoidHom)) *
        pointsMap k H (Algebra.ofId k R) n

variable {D} {n m : Points k H k} {v w : X ≃ₗ[ℤ] X}

theorem MovesTorus.mul (hn : D.MovesTorus n w) (hm : D.MovesTorus m v) :
    D.MovesTorus (n * m) (v * w) := fun R _ _ t => by
  rw [map_mul, mul_assoc, hm R t, ← mul_assoc, hn R, mul_assoc]
  rfl

theorem MovesTorus.inv (hn : D.MovesTorus n w) : D.MovesTorus n⁻¹ w⁻¹ := fun R _ _ t => by
  rw [map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hn R, mul_inv_cancel_right]
  refine congrArg D.tor (MonoidHom.ext fun x => congrArg (fun y => t (ofAdd y)) ?_)
  exact (w.symm_apply_apply x.toAdd).symm

theorem movesTorus_one : D.MovesTorus 1 1 := fun R _ _ t => by
  rw [map_one, one_mul, mul_one]
  rfl

theorem movesTorus_w (i : ι) : D.MovesTorus (D.w i) (D.P.reflection i) := fun R _ _ t => by
  rw [map_w, w_tor]
  rfl

/-- The products of reflections come from products of the Weyl representatives. -/
theorem exists_movesTorus {S : Set ι} (hw : w ∈ Subgroup.closure (D.P.reflection '' S)) :
    ∃ n ∈ Subgroup.closure ((fun i => (D.w i : Points k H k)) '' S), D.MovesTorus n w := by
  induction hw using Subgroup.closure_induction with
  | mem w h =>
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨_, Subgroup.subset_closure ⟨i, hi, rfl⟩, movesTorus_w i⟩
  | one => exact ⟨1, one_mem _, movesTorus_one⟩
  | mul v w _ _ hv hw =>
    obtain ⟨n, hn, hn'⟩ := hv
    obtain ⟨m, hm, hm'⟩ := hw
    exact ⟨m * n, mul_mem hm hn, hm'.mul hn'⟩
  | inv w _ hw =>
    obtain ⟨n, hn, hn'⟩ := hw
    exact ⟨n⁻¹, inv_mem hn, hn'.inv⟩

/-- The products of Weyl representatives move the torus by products of reflections. -/
theorem exists_movesTorus_of_mem {b : D.P.Base} (hn : n ∈ D.weylPoints b) :
    ∃ w ∈ Subgroup.closure (Set.range D.P.reflection), D.MovesTorus n w := by
  induction hn using Subgroup.closure_induction with
  | mem n h =>
    obtain ⟨i, -, rfl⟩ := h
    exact ⟨_, Subgroup.subset_closure ⟨i, rfl⟩, movesTorus_w i⟩
  | one => exact ⟨1, one_mem _, movesTorus_one⟩
  | mul n m _ _ hn hm =>
    obtain ⟨w, hw, hw'⟩ := hn
    obtain ⟨v, hv, hv'⟩ := hm
    exact ⟨v * w, mul_mem hv hw, hw'.mul hv'⟩
  | inv n _ hn =>
    obtain ⟨w, hw, hw'⟩ := hn
    exact ⟨w⁻¹, inv_mem hw, hw'.inv⟩

end CellDatum

/-- The matrix of a point in a representation. -/
def repMatrix {N : ℕ} {R : Type*} [CommRing R] [Algebra k R] (c : Fin N → Fin N → H)
    (g : Points k H R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun l m => g.toAlgHom (c l m)

section Comatrix

variable {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c) {R : Type u}
  [CommRing R] [Algebra k R]

include hc in
theorem repMatrix_mul (g h : Points k H R) :
    repMatrix c (g * h) = repMatrix c g * repMatrix c h :=
  map_comatrix_convMul hc g.val h.val

include hc in
theorem repMatrix_one : repMatrix c (1 : Points k H R) = 1 :=
  map_comatrix_convOne hc

variable {D : CellDatum k H ι X Y} {χ : Fin N → X}
  (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)

include hχ in
theorem repMatrix_tor (t : Multiplicative X →* R) :
    repMatrix c (D.tor t) = Matrix.diagonal fun i => t (ofAdd (χ i)) := by
  ext i j
  change AddMonoidAlgebra.lift k R X t (D.torus (c i j)) = _
  rw [hχ, Matrix.diagonal_apply]
  split_ifs
  · rw [AddMonoidAlgebra.lift_single, one_smul]
  · rw [map_zero]

include hc hχ in
/-- A point that moves the torus permutes the weights. -/
theorem eq_of_repMatrix_ne_zero [Infinite k] {n : Points k H k} {w : X ≃ₗ[ℤ] X}
    (hn : D.MovesTorus n w) {l m : Fin N} (h : repMatrix c n l m ≠ 0) : χ m = w (χ l) := by
  have h1 (t : Multiplicative X →* k) : t (ofAdd (χ m)) = t (ofAdd (w (χ l))) := by
    have h2 := congrFun₂ (congrArg (repMatrix c) (show n * D.tor t = _ * n from hn k t)) l m
    rw [repMatrix_mul hc, repMatrix_mul hc, repMatrix_tor hχ, repMatrix_tor hχ,
      Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at h2
    exact mul_right_cancel₀ h h2
  have h2 := eq_zero_of_forall_lift (K := k) D.exists_addMonoidHom_ne_zero
    (c := AddMonoidAlgebra.single (χ m) 1 - AddMonoidAlgebra.single (w (χ l)) 1)
    (fun t => by simp [h1 t])
  rw [sub_eq_zero] at h2
  exact Finsupp.single_left_injective one_ne_zero (congrArg AddMonoidAlgebra.coeff h2)

open StatementNotions.GenusOne in
include hc hχ in
/-- The points of the Borel subgroup are flagged in every representation. -/
theorem exists_repMatrix_mem_flagAlgebra [NeZero (2 : k)] {n : ℕ} (V : WeightRep D.torus n)
    {b : D.P.Base} {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {p : Points k H R}
    (hp : p ∈ D.borel b R) : ∃ t : Multiplicative X →* R, V.IsFlagged r p t ∧
      repMatrix c p ∈ flagAlgebra R (fun i => D.P.toLinearMap (χ i) r) ∧
        ∀ i, repMatrix c p i i = t (ofAdd (χ i)) := by
  classical
  let e : Fin (N + n) ≃ Fin N ⊕ Fin n := finSumFinEquiv.symm
  let B : Fin N ⊕ Fin n → Fin N ⊕ Fin n → H := fun i j =>
    Matrix.fromBlocks (Matrix.of c) 0 0 (Matrix.of V.c) i j
  have he (i j : Fin (N + n)) : i = j ↔ e i = e j := e.injective.eq_iff.symm
  let U : WeightRep D.torus (N + n) :=
    { c := fun i j => B (e i) (e j)
      χ := fun i => Sum.elim χ V.χ (e i)
      isComatrix := by
        refine ⟨fun i j => ?_, fun i j => ?_⟩
        · rw [← e.symm.sum_comp, Fintype.sum_sum_type]
          simp only [Equiv.apply_symm_apply]
          rcases e i with p | p <;> rcases e j with q | q <;> simp [B, hc.1, V.isComatrix.1]
        · simp only [he]
          rcases e i with p | p <;> rcases e j with q | q <;> simp [B, hc.2, V.isComatrix.2]
      adjoin_eq_top := by
        refine eq_top_iff.2 (V.adjoin_eq_top ▸ Algebra.adjoin_mono ?_)
        rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
        · exact .inl ⟨(e.symm (.inr i), e.symm (.inr j)), by simp [B]⟩
        · exact .inr ⟨(e.symm (.inr i), e.symm (.inr j)), by simp [B]⟩
      torus_c := fun i j => by
        simp only [he]
        rcases e i with p | p <;> rcases e j with q | q <;> simp [B, hχ, V.torus_c] }
  obtain ⟨t, ht, ht'⟩ := WeightRep.exists_isFlagged (V := U) hr hp
  have h (l m : Fin N) : U.mat p (e.symm (.inl l)) (e.symm (.inl m)) = repMatrix c p l m := by
    rw [WeightRep.mat_apply]
    simp only [U, Equiv.apply_symm_apply, B, Matrix.fromBlocks_apply₁₁]
    rfl
  have h' (l m : Fin n) : U.mat p (e.symm (.inr l)) (e.symm (.inr m)) = V.mat p l m := by
    rw [WeightRep.mat_apply]
    simp only [U, Equiv.apply_symm_apply, B, Matrix.fromBlocks_apply₂₂]
    rfl
  have hU (l : Fin N) : U.χ (e.symm (.inl l)) = χ l := by simp [U]
  have hU' (l : Fin n) : U.χ (e.symm (.inr l)) = V.χ l := by simp [U]
  refine ⟨t, ⟨fun l m hlm hle => ?_, fun l => ?_⟩, fun l m hlm hle => ?_, fun l => ?_⟩
  · rw [← h']
    exact ht _ _ (fun h => hlm (Sum.inr_injective (e.symm.injective h))) (by
      simpa only [WeightRep.exps, hU'] using hle)
  · rw [← h', ht', hU']
  · rw [← h]
    exact ht _ _ (fun h => hlm (Sum.inl_injective (e.symm.injective h))) (by
      simpa only [WeightRep.exps, hU] using hle)
  · rw [← h, ht', hU]

end Comatrix

namespace WeightRep

variable {D : CellDatum k H ι X Y} {n : ℕ} {V : WeightRep D.torus n} {r : Y}

/-- Conjugates of flagged points by points of the Borel subgroup keep the diagonal. -/
theorem IsFlagged.conj [NeZero (2 : k)] {b : D.P.Base} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
    {v y : Points k H k} (hv : v ∈ D.borel b k) {t : Multiplicative X →* k}
    (hy : V.IsFlagged r y t) : V.IsFlagged r (v * y * v⁻¹) t := by
  obtain ⟨a, ha⟩ := exists_isFlagged (V := V) hr hv
  obtain ⟨a', ha'⟩ := exists_isFlagged (V := V) hr (inv_mem hv)
  refine ⟨((ha.mul hy).mul ha').1, fun i => ?_⟩
  have h1 : a (ofAdd (V.χ i)) * a' (ofAdd (V.χ i)) = 1 := by
    have h := (ha.mul ha').2 i
    rw [mul_inv_cancel, mat_one, Matrix.one_apply_eq] at h
    exact h.symm
  rw [((ha.mul hy).mul ha').2 i, MonoidHom.mul_apply, MonoidHom.mul_apply, mul_right_comm, h1,
    one_mul]

/-- If a point moves the torus by `w` and carries a flagged point with the diagonal `t` to one with
the same diagonal, then `w` fixes `t`. -/
theorem apply_eq_of_isFlagged [Infinite k] (hD : Function.Surjective D.torus)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {p q m : Points k H k} {w : X ≃ₗ[ℤ] X} (hm : D.MovesTorus m w) {t : Multiplicative X →* k}
    (hp : V.IsFlagged r p t) (hq : V.IsFlagged r q t) (h : m * q = p * m) (x : X) :
    t (ofAdd (w x)) = t (ofAdd x) := by
  have hmat {l i : Fin n} (h : V.mat m l i ≠ 0) : V.χ i = w (V.χ l) :=
    eq_of_repMatrix_ne_zero V.isComatrix V.torus_c hm h
  have hflag {A : Matrix (Fin n) (Fin n) k}
      (hA : A ∈ StatementNotions.GenusOne.flagAlgebra k (V.exps r)) {i j : Fin n} (hij : i ≠ j)
      (hχ : V.χ i = V.χ j) : A i j = 0 :=
    hA i j hij (by simp only [exps, hχ, le_refl])
  have hχ (l : Fin n) : t (ofAdd (w (V.χ l))) = t (ofAdd (V.χ l)) := by
    obtain ⟨i, hi⟩ : ∃ i, V.mat m l i ≠ 0 := by
      by_contra! h0
      have h1 := congrFun₂ (V.mat_mul_inv m) l l
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun i _ => by rw [h0, zero_mul],
        Matrix.one_apply_eq] at h1
      exact zero_ne_one h1
    have h1 := congrFun₂ (congrArg V.mat h) l i
    rw [mat_mul, mat_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i,
      Finset.sum_eq_single l, hp.2, hq.2, mul_comm] at h1
    · rw [← hmat hi]
      exact mul_right_cancel₀ hi h1
    · intro j _ hj
      by_cases h0 : V.mat m j i = 0
      · rw [h0, mul_zero]
      · rw [hflag hp.1 hj.symm (w.injective ((hmat hi).symm.trans (hmat h0))), zero_mul]
    · simp
    · intro j _ hj
      by_cases h0 : V.mat m l j = 0
      · rw [h0, zero_mul]
      · rw [hflag hq.1 hj ((hmat h0).trans (hmat hi).symm), mul_zero]
    · simp
  let t' : Multiplicative X →* k :=
    t.comp (AddMonoidHom.toMultiplicative w.toLinearMap.toAddMonoidHom)
  have h1 : (AddMonoidAlgebra.lift k k X t').comp (D.torus : H →ₐ[k] AddMonoidAlgebra k X) =
      (AddMonoidAlgebra.lift k k X t).comp (D.torus : H →ₐ[k] AddMonoidAlgebra k X) := by
    refine AlgHom.ext_of_adjoin_eq_top hV ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change AddMonoidAlgebra.lift k k X t' (D.torus (V.c i j)) =
      AddMonoidAlgebra.lift k k X t (D.torus (V.c i j))
    rw [V.torus_c]
    split_ifs
    · rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
      exact congrArg _ (hχ i)
    · rw [map_zero, map_zero]
  obtain ⟨f, hf⟩ := hD (AddMonoidAlgebra.single x 1)
  have h2 := AlgHom.congr_fun h1 f
  change AddMonoidAlgebra.lift k k X t' (D.torus f) =
    AddMonoidAlgebra.lift k k X t (D.torus f) at h2
  rw [hf, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, one_smul, one_smul] at h2
  exact h2

end WeightRep

end HopfAlgebra

namespace StatementNotions.GenusOne

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]

/-- **From any flag to the highest line.** A cone that contains a flag through the point `s` of the
torus, is stable under the root points that commute with `s` and contains leading parts, contains
the highest line. -/
theorem single_mem_of_isFlagged (D : CellDatum k H ι X Y) [D.P.IsReduced]
    (hD : Function.Surjective D.torus) (b : D.P.Base) {r : Y}
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {n : ℕ} (V : WeightRep D.torus n)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) {N : ℕ}
    {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    {i₀ : Fin N} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
    {s : Multiplicative X →* k}
    (hs : ∀ w ∈ Subgroup.closure (Set.range D.P.reflection),
      (∀ x, s (ofAdd (w x)) = s (ofAdd x)) →
        w ∈ Subgroup.closure (D.P.reflection '' {i | s (ofAdd (D.P.root i)) = 1}))
    {Z : Set (Fin N → k)} (hZ : ∀ (a : k), ∀ v ∈ Z, a • v ∈ Z)
    (hx : ∀ (i : ι) (a : k), s (ofAdd (D.P.root i)) = 1 → ∀ v ∈ Z,
      (Matrix.of fun l m => (D.x i a).toAlgHom (c l m)) *ᵥ v ∈ Z)
    (hl : ∀ v ∈ Z, ∀ a : ℤ, (∀ j, D.P.toLinearMap (χ j) r < a → v j = 0) →
      (fun j => if D.P.toLinearMap (χ j) r = a then v j else 0) ∈ Z)
    {g : Points k H k} (hg : V.IsFlagged r (g⁻¹ * D.tor s * g) s)
    (hgZ : (fun j => g.toAlgHom (c j i₀)) ∈ Z) : Pi.single i₀ 1 ∈ Z := by
  classical
  obtain ⟨u, hu, m, hm, v, hv, rfl⟩ := D.exists_bruhat b g
  replace hu : u ∈ D.borel b k := hu
  replace hv : v ∈ D.borel b k := hv
  obtain ⟨w, hw, hmw⟩ := CellDatum.exists_movesTorus_of_mem hm
  -- the Weyl element fixes the point of the torus
  have hfix : ∀ x, s (ofAdd (w x)) = s (ofAdd x) :=
    WeightRep.apply_eq_of_isFlagged hD hV hmw
      (WeightRep.IsFlagged.conj hr (inv_mem hu) (WeightRep.isFlagged_tor s)) (hg.conj hr hv)
      (by group)
  obtain ⟨m', hm', hmw'⟩ := CellDatum.exists_movesTorus (hs w hw hfix)
  let ρ (p : Points k H k) : Matrix (Fin N) (Fin N) k := repMatrix c p
  have hmul (p q : Points k H k) : ρ (p * q) = ρ p * ρ q := repMatrix_mul hc p q
  have hinv (p : Points k H k) : ρ p⁻¹ * ρ p = 1 := by
    rw [← hmul, inv_mul_cancel]
    exact repMatrix_one hc
  -- the cone is stable under the Weyl element
  have hG : m'⁻¹ ∈ {p : Points k H k | ∀ v ∈ Z, ρ p *ᵥ v ∈ Z} := by
    let G : Subgroup (Points k H k) :=
      { carrier := {p | (∀ v ∈ Z, ρ p *ᵥ v ∈ Z) ∧ ∀ v ∈ Z, ρ p⁻¹ *ᵥ v ∈ Z}
        mul_mem' := fun {p q} hp hq => ⟨fun v hv => by
          rw [hmul, ← Matrix.mulVec_mulVec]
          exact hp.1 _ (hq.1 v hv), fun v hv => by
          rw [mul_inv_rev, hmul, ← Matrix.mulVec_mulVec]
          exact hq.2 _ (hp.2 v hv)⟩
        one_mem' := by
          have h1 : ρ 1 = 1 := repMatrix_one hc
          simp [h1]
        inv_mem' := fun {p} hp => ⟨hp.2, by rw [inv_inv]; exact hp.1⟩ }
    have hx' {i : ι} (hi : s (ofAdd (D.P.root i)) = 1) (a : k) : D.x i a ∈ G :=
      ⟨hx i a hi, by rw [D.x_inv]; exact hx i (-a) hi⟩
    have hle : Subgroup.closure ((fun i => (D.w i : Points k H k)) ''
        {i | s (ofAdd (D.P.root i)) = 1}) ≤ G := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : s (ofAdd (D.P.root (D.opp i))) = 1 := by
        have h1 : s (ofAdd (D.P.root i)) * s (ofAdd (D.P.root (D.opp i))) = 1 := by
          rw [← map_mul, ← ofAdd_add, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply_self, add_neg_cancel, ofAdd_zero, map_one]
        rwa [hi, one_mul] at h1
      exact mul_mem (mul_mem (hx' hi 1) (hx' hi' (-1))) (hx' hi 1)
    exact (hle hm').2
  -- the leading part of the flag
  obtain ⟨tu, -, hu₁, hu₂⟩ := exists_repMatrix_mem_flagAlgebra hc hχ V hr hu
  obtain ⟨tv, -, hv₁, hv₂⟩ := exists_repMatrix_mem_flagAlgebra hc hχ V hr hv
  have hne (t : Multiplicative X →* k) (x : Multiplicative X) : t x ≠ 0 :=
    ((Group.isUnit x).map t).ne_zero
  let μ : X := w.symm (χ i₀)
  have hμ {l : Fin N} (h : ρ m l i₀ ≠ 0) : χ l = μ :=
    w.eq_symm_apply.2 (eq_of_repMatrix_ne_zero hc hχ hmw h).symm
  have hlead (j : Fin N) (hj : D.P.toLinearMap (χ j) r ≤ D.P.toLinearMap μ r) :
      ρ (u * m * v) j i₀ = tu (ofAdd μ) * tv (ofAdd (χ i₀)) * ρ m j i₀ := by
    rw [hmul, Matrix.mul_apply, Finset.sum_eq_single i₀ (fun l _ hl => by
      rw [show ρ v l i₀ = 0 from hv₁ l i₀ hl (hi₀ l hl).le, mul_zero]) (by simp),
      show ρ v i₀ i₀ = _ from hv₂ i₀, hmul, Matrix.mul_apply, Finset.sum_eq_single j
      (fun l _ hl => ?_) (by simp), show ρ u j j = _ from hu₂ j, mul_right_comm]
    · by_cases h : ρ m j i₀ = 0
      · rw [h, mul_zero, mul_zero]
      · rw [hμ h]
    · by_cases h : ρ m l i₀ = 0
      · rw [h, mul_zero]
      · rw [show ρ u j l = 0 from hu₁ j l hl.symm (by simpa only [hμ h] using hj), zero_mul]
  have hmZ : (fun j => ρ m j i₀) ∈ Z := by
    have h0 {j : Fin N} (hj : D.P.toLinearMap (χ j) r ≠ D.P.toLinearMap μ r) : ρ m j i₀ = 0 := by
      by_contra h
      exact hj (by rw [hμ h])
    have h := hZ (tu (ofAdd μ) * tv (ofAdd (χ i₀)))⁻¹ _ (hl _ hgZ (D.P.toLinearMap μ r)
      fun j hj => (hlead j hj.le).trans (by rw [h0 hj.ne, mul_zero]))
    refine (congrArg (· ∈ Z) (funext fun j => ?_)).mp h
    rw [Pi.smul_apply, smul_eq_mul]
    split_ifs with hj
    · rw [show (u * m * v).toAlgHom (c j i₀) = _ from hlead j hj.le,
        inv_mul_cancel_left₀ (mul_ne_zero (hne _ _) (hne _ _))]
    · rw [mul_zero, h0 hj]
  -- back to the highest line
  have hz : (fun j => ρ (m'⁻¹ * m) j i₀) ∈ Z := by
    refine (congrArg (· ∈ Z) (funext fun j => ?_)).mp (hG _ hmZ)
    rw [hmul, Matrix.mul_apply]
    rfl
  have hzμ {j : Fin N} (hj : j ≠ i₀) : ρ (m'⁻¹ * m) j i₀ = 0 := by
    by_contra h
    have h1 := eq_of_repMatrix_ne_zero hc hχ (hmw'.inv.mul hmw) h
    rw [mul_inv_cancel] at h1
    exact (hi₀ j hj).ne (by rw [h1]; rfl)
  have hz₀ : ρ (m'⁻¹ * m) i₀ i₀ ≠ 0 := fun h => by
    have h1 := congrFun₂ (hinv (m'⁻¹ * m)) i₀ i₀
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ => ?_, Matrix.one_apply_eq] at h1
    · exact zero_ne_one h1
    · by_cases hl : l = i₀
      · rw [hl, h, mul_zero]
      · rw [hzμ hl, mul_zero]
  refine (congrArg (· ∈ Z) (funext fun j => ?_)).mp (hZ (ρ (m'⁻¹ * m) i₀ i₀)⁻¹ _ hz)
  rw [Pi.smul_apply, smul_eq_mul]
  obtain rfl | hj := eq_or_ne j i₀
  · rw [inv_mul_cancel₀ hz₀, Pi.single_eq_same]
  · rw [hzμ hj, mul_zero, Pi.single_eq_of_ne hj]

end StatementNotions.GenusOne

end
