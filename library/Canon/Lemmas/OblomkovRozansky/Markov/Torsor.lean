/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingLoci
import Canon.Lemmas.OblomkovRozansky.Markov.StepObjects
import Canon.Lemmas.OblomkovRozansky.Markov.TorsorRow

/-!
# Moving a crossing one strand: the torsor

On the graph of a crossing of the strands `i + 1` and `i + 2` the middle and last of three frames
lie over the locus of the last strands, and the first one is, in the frame of the last, a frame of
rank `n` with a free first row, which also determines its `Y`.  So this graph lies over the graph
of the crossing of the strands `i` and `i + 1` of rank `n` with the outer frames exchanged for the
middle, as a torsor of the first row of the first copy, and pulling back along it is an
isomorphism on Čech homology.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.crossingTorsor`: the map.

## Main results

* `OblomkovRozansky.Markov.isRowTorsor_crossingTorsor`.
* `OblomkovRozansky.Markov.nonempty_cech_crossingTorsor`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

theorem blockUnit_eq_mul {c g h : GL (Fin (n + 1)) ℂ} (e : c = g * h) (hg : FirstColumn g.val)
    (hh : FirstColumn h.val) (hc : FirstColumn c.val) :
    blockUnit c hc = blockUnit g hg * blockUnit h hh := by
  subst e
  exact Units.ext (submatrix_succ_mul hg)

theorem blockUnit_inv {g : GL (Fin (n + 1)) ℂ} (hg : FirstColumn g.val) :
    blockUnit g⁻¹ (inv_succ_zero hg) = (blockUnit g hg)⁻¹ :=
  Units.ext rfl

theorem blockUnit_congr {g h : GL (Fin (n + 1)) ℂ} (e : g = h) (hg : FirstColumn g.val) :
    blockUnit g hg = blockUnit h (e ▸ hg) := by
  subst e
  rfl

/-- An invertible matrix of rank `n` with a first row and column of the identity. -/
def bordered (m : GL (Fin n) ℂ) : GL (Fin (n + 1)) ℂ where
  val := Matrix.of fun p q => Fin.cases (Fin.cases 1 (fun _ => 0) q)
    (fun p' => Fin.cases 0 (fun q' => m.val p' q') q) p
  inv := Matrix.of fun p q => Fin.cases (Fin.cases 1 (fun _ => 0) q)
    (fun p' => Fin.cases 0 (fun q' => (m⁻¹).val p' q') q) p
  val_inv := by
    ext p q
    refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q <;>
      simp [-Matrix.coe_units_inv, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
        (Fin.succ_ne_zero _).symm]
    exact (Matrix.mul_apply (M := m.val) (N := (m⁻¹).val)).symm.trans
      ((congrFun (congrFun m.mul_inv p') q').trans Matrix.one_apply)
  inv_val := by
    ext p q
    refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q <;>
      simp [-Matrix.coe_units_inv, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
        (Fin.succ_ne_zero _).symm]
    exact (Matrix.mul_apply (M := (m⁻¹).val) (N := m.val)).symm.trans
      ((congrFun (congrFun m.inv_mul p') q').trans Matrix.one_apply)

theorem firstColumn_bordered (m : GL (Fin n) ℂ) : FirstColumn (bordered m).val := fun i => by
  simp [bordered]

theorem blockUnit_bordered (m : GL (Fin n) ℂ) :
    blockUnit (bordered m) (firstColumn_bordered m) = m :=
  Units.ext (Matrix.ext fun p q => by simp [blockUnit, bordered])

/-- The conjugate of a strictly upper triangular matrix by a matrix whose first column vanishes
below the diagonal, with strictly upper triangular block, is strictly upper triangular. -/
theorem strict_conj {c : GL (Fin (n + 1)) ℂ} (hc : FirstColumn c.val)
    {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hY : ∀ p q, q ≤ p → Y p q = 0)
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : ∀ p q, q ≤ p → B p q = 0)
    (h : (blockUnit c hc).val * Y.submatrix Fin.succ Fin.succ * ((blockUnit c hc)⁻¹).val = B)
    (p q : Fin (n + 1)) (hpq : q ≤ p) : (c.val * Y * (c⁻¹).val) p q = 0 := by
  have hF : FirstColumn Y := fun i => hY _ _ (Fin.zero_le _)
  have h00 : (c.val * Y * (c⁻¹).val) 0 0 = 0 := by
    simp [-Matrix.coe_units_inv, mul_apply, Fin.sum_univ_succ, inv_succ_zero hc,
      show ∀ i, Y i 0 = 0 from fun i => hY i 0 (Fin.zero_le _)]
  revert hpq
  refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q <;> intro hpq
  · exact h00
  · exact absurd hpq (not_le.2 (Fin.succ_pos q'))
  · exact firstColumn_conj hc hF p'
  · have e := congrFun (congrFun (submatrix_succ_conj hc hF) p') q'
    rw [Matrix.submatrix_apply] at e
    rw [e, h]
    exact hB p' q' (Fin.succ_le_succ_iff.1 hpq)

/-- Translating both sides of an equality of adjoint matrices. -/
theorem adjoint_translate {N : ℕ} (c g h : GL (Fin N) ℂ) {Y Y' : Matrix (Fin N) (Fin N) ℂ}
    (e : g.val * Y * (g⁻¹).val = h.val * Y' * (h⁻¹).val) :
    (c * g).val * Y * ((c * g)⁻¹).val = (c * h).val * Y' * ((c * h)⁻¹).val := by
  simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc] at e ⊢
  simp only [← Matrix.mul_assoc] at e ⊢
  rw [Matrix.mul_assoc c.val g.val Y, Matrix.mul_assoc c.val (g.val * Y), e]
  simp only [← Matrix.mul_assoc]

variable (i : Fin (n - 1))

/-- The graph of the crossing of rank `n + 1` on three frames. -/
abbrev crossingThree : BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ)
    (n + 1) 3 :=
  (threeStrands n).restrictSpace (threeGraph (nextCrossing i))

/-- The graph of the crossing of rank `n` on a middle frame. -/
abbrev crossingMid : BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ)
    (n + 1) 3 :=
  (midStrands n).restrictSpace (midGraph i)

variable {i}

theorem firstColumn_transition {z : (threeStrands n).Point}
    (hz : z ∈ threeGraph (nextCrossing i)) :
    FirstColumn ((z.1.config.g 1)⁻¹ * z.1.config.g 0).val := fun k =>
  mem_parabolicLocus.1 hz.1 k.succ 0 (Fin.succ_pos k) fun e =>
    Fin.succ_ne_zero (leftStrand i) ((leftStrand_nextCrossing i).symm.trans
      (congrArg Prod.snd e).symm)

theorem firstColumn_back (z : (threeStrands n).Point) :
    FirstColumn ((z.1.config.g 2)⁻¹ * z.1.config.g 0).val :=
  z.2.1

theorem firstColumn_back_one {z : (threeStrands n).Point}
    (hz : z ∈ threeGraph (nextCrossing i)) :
    FirstColumn ((z.1.config.g 2)⁻¹ * z.1.config.g 1).val := by
  rw [show (z.1.config.g 2)⁻¹ * z.1.config.g 1 =
    (z.1.config.g 2)⁻¹ * z.1.config.g 0 * ((z.1.config.g 1)⁻¹ * z.1.config.g 0)⁻¹ by group,
    Units.val_mul]
  exact (firstColumn_back z).mul (inv_succ_zero (firstColumn_transition hz))

theorem adjoint_eq {z : (threeStrands n).Point} (hz : z ∈ threeGraph (nextCrossing i)) :
    (z.1.config.g 1).val * z.1.config.Y 1 * ((z.1.config.g 1)⁻¹).val =
      (z.1.config.g 0).val * z.1.config.Y 0 * ((z.1.config.g 0)⁻¹).val :=
  hz.2

theorem select_mem_strandsLocus {z : (threeStrands n).Point}
    (hz : z ∈ threeGraph (nextCrossing i)) :
    (framedSelect ![1, 2]).toFun z.1 ∈ strandsLocus n :=
  ⟨firstColumn_back_one hz, z.2.2⟩

/-- The middle frame of rank `n`: the first frame in the frame of the last, without its first row
and column. -/
def middlePoint (z : (threeStrands n).Point) : (midFibre n).Point :=
  ⟨⟨0, fun _ => ConfigPoint.g ((framedBlock n).toFun ((threeOuter n).toFun z)) 0,
    fun _ => ConfigPoint.Y ((framedBlock n).toFun ((threeOuter n).toFun z)) 0,
    fun _ => ConfigPoint.Y_strict ((framedBlock n).toFun ((threeOuter n).toFun z)) 0⟩, rfl⟩

theorem mem_parabolic_succ_iff {t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (ht : FirstColumn t)
    (i : Fin (n - 1)) :
    (∀ k l : Fin (n + 1), l < k →
        (k, l) ≠ (rightStrand (n := n + 1) (nextCrossing i),
          leftStrand (n := n + 1) (nextCrossing i)) → t k l = 0) ↔
      ∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand i, leftStrand i) → t k.succ l.succ = 0 := by
  rw [leftStrand_nextCrossing, rightStrand_nextCrossing]
  constructor
  · intro h k l hkl hne
    exact h _ _ (Fin.succ_lt_succ_iff.2 hkl) fun e => hne
      (Prod.ext (Fin.succ_injective _ (congrArg Prod.fst e))
        (Fin.succ_injective _ (congrArg Prod.snd e)))
  · intro h k l
    refine Fin.cases ?_ (fun k' => ?_) k
    · exact fun hkl => absurd hkl (Fin.not_lt_zero l)
    · refine Fin.cases ?_ (fun l' => ?_) l
      · exact fun _ _ => ht k'
      · exact fun hkl hne => h k' l' (Fin.succ_lt_succ_iff.1 hkl) fun e => hne
          (Prod.ext (congrArg (fun x => x.1.succ) e) (congrArg (fun x => x.2.succ) e))

/-- The middle and first frames of rank `n` under a point of the graph lie on the graph. -/
theorem mem_midGraph {z : (threeStrands n).Point} (hz : z ∈ threeGraph (nextCrossing i)) :
    ((⟨(framedSelect ![1, 2]).toFun z.1, select_mem_strandsLocus hz⟩, middlePoint z) :
      (midStrands n).Point) ∈ midGraph i := by
  set p : (midStrands n).Point :=
    (⟨(framedSelect ![1, 2]).toFun z.1, select_mem_strandsLocus hz⟩, middlePoint z)
  have h1 := firstColumn_back_one hz
  have h0 := firstColumn_back z
  have hg0 : ConfigPoint.g ((midPair n).toFun p) 0 = blockUnit _ h1 := rfl
  have hg1 : ConfigPoint.g ((midPair n).toFun p) 1 = blockUnit _ h0 := rfl
  refine (mem_parabolicGraph (n := n) (i := i) (z := (midPair n).toFun p)).2 ⟨?_, ?_⟩
  · refine mem_parabolicLocus.2 fun k l hkl hne => ?_
    have e : (blockUnit _ h1)⁻¹ * blockUnit _ h0 = blockUnit _ (firstColumn_transition hz) := by
      rw [inv_mul_eq_iff_eq_mul]
      exact blockUnit_eq_mul (by group) h1 (firstColumn_transition hz) h0
    show ((ConfigPoint.g ((midPair n).toFun p) 0)⁻¹ *
      ConfigPoint.g ((midPair n).toFun p) 1).val k l = 0
    rw [hg0, hg1, e]
    exact (mem_parabolic_succ_iff (firstColumn_transition hz) i).1
      (mem_parabolicLocus.1 hz.1) k l hkl hne
  · have e := congrArg (fun A => A.submatrix Fin.succ Fin.succ)
      (adjoint_translate (z.1.config.g 2)⁻¹ _ _ (adjoint_eq hz))
    rw [submatrix_succ_conj h1 (fun q => z.1.config.Y_strict 1 q.succ 0 (Fin.zero_le _)),
      submatrix_succ_conj h0 (fun q => z.1.config.Y_strict 0 q.succ 0 (Fin.zero_le _))] at e
    exact e

variable (i) in
/-- **The graph of the crossing of rank `n + 1` over that of rank `n`.** -/
def crossingTorsor : CopyMap (crossingThree i) (crossingMid i) where
  toFun z := ⟨(⟨(framedSelect ![1, 2]).toFun z.1.1, select_mem_strandsLocus z.2⟩,
    middlePoint z.1), mem_midGraph z.2⟩
  copies := ![1, 0, 2]
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular := by
    rintro a ⟨b, hb, rfl⟩
    suffices ∀ f ∈ prodRing (framedStrands n).ring (midFibre n).ring,
        (fun z : (crossingThree i).Point => f ((⟨(framedSelect ![1, 2]).toFun z.1.1,
          select_mem_strandsLocus z.2⟩, middlePoint z.1) : (midStrands n).Point)) ∈
          (crossingThree i).ring from this b hb
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, ⟨d, hd, rfl⟩, rfl⟩ | ⟨c, ⟨d, hd, rfl⟩, rfl⟩
      · exact ⟨_, ⟨_, (framedSelect ![1, 2]).regular d hd, rfl⟩, rfl⟩
      · suffices h : (fun z : (threeStrands n).Point => d (middlePoint z).1) ∈
            (threeStrands n).ring from ⟨_, h, rfl⟩
        induction hd using Algebra.adjoin_induction with
        | mem y hy =>
          rcases hy with ((⟨q, rfl⟩ | ⟨⟨c, p, q⟩, rfl⟩) | ⟨c, rfl⟩) | ⟨⟨c, p, q⟩, rfl⟩
          · exact Subalgebra.zero_mem _
          · exact (threeOuter n).regular _ ((framedBlock n).regular _ (g_mem_configRing 0 p q))
          · exact (threeOuter n).regular _ ((framedBlock n).regular _ (detInv_mem_configRing 0))
          · exact (threeOuter n).regular _ ((framedBlock n).regular _ (Y_mem_configRing 0 p q))
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add x y _ _ hx hy => exact add_mem hx hy
        | mul x y _ _ hx hy => exact mul_mem hx hy
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul h z := by
    have hb := ((threeOuter n).map_smul h z.1)
    have e := (congrArg (framedBlock n).toFun hb).trans
      ((framedBlock n).map_smul _ ((threeOuter n).toFun z.1))
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · exact ((framedSelect ![1, 2]).map_smul h z.1.1).trans (congrArg (· •
        (framedSelect ![1, 2]).toFun z.1.1)
          (Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)))
    · refine ConfigPoint.ext ?_ (funext fun _ => ?_) (funext fun _ => ?_)
      · show (0 : Matrix (Fin n) (Fin n) ℂ) = (_ : ℂ) • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _)
        simp
      · exact congrArg (fun x : ConfigPoint n 2 => x.g 0) e
      · exact congrArg (fun x : ConfigPoint n 2 => x.Y 0) e

/-- The point over a point of the graph of rank `n` with the first row of the identity. -/
theorem exists_sectionPoint (p : (crossingMid i).Point) :
    ∃ z : (crossingThree i).Point, z.1.1.v = p.1.1.1.v ∧ z.1.1.config.X = p.1.1.1.config.X ∧
      z.1.1.config.g = ![p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0), p.1.1.1.config.g 0,
        p.1.1.1.config.g 1] ∧
      z.1.1.config.Y = ![((p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0))⁻¹ *
          p.1.1.1.config.g 0).val * p.1.1.1.config.Y 0 *
          (((p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0))⁻¹ * p.1.1.1.config.g 0)⁻¹).val,
        p.1.1.1.config.Y 0, p.1.1.1.config.Y 1] := by
  obtain ⟨⟨⟨q, hq⟩, m⟩, hp⟩ := p
  set m0 := m.1.g 0
  set h0 := q.config.g 0
  set h1 := q.config.g 1
  have hw : FirstColumn (h1⁻¹ * h0).val := hq.1
  have hb := firstColumn_bordered m0
  set c := (h1 * bordered m0)⁻¹ * h0 with hc
  have hce : c = (bordered m0)⁻¹ * (h1⁻¹ * h0) := by rw [hc]; group
  have hcF : FirstColumn c.val := by
    rw [hce, Units.val_mul]
    exact FirstColumn.mul (inv_succ_zero hb) hw
  have hbu : blockUnit c hcF = m0⁻¹ * blockUnit _ hw := by
    rw [blockUnit_eq_mul hce (inv_succ_zero hb) hw, blockUnit_inv hb, blockUnit_bordered]
  have hgraph := (mem_parabolicGraph (n := n) (i := i)).1 hp
  have hY : (blockUnit c hcF).val * (q.config.Y 0).submatrix Fin.succ Fin.succ *
      ((blockUnit c hcF)⁻¹).val = m.1.Y 0 := by
    have e := adjoint_translate m0⁻¹ (blockUnit _ hw) m0
      (Y := (q.config.Y 0).submatrix Fin.succ Fin.succ) (Y' := m.1.Y 0) hgraph.2
    rw [← hbu, inv_mul_cancel] at e
    simpa using e
  let P : ConfigPoint (n + 1) 3 :=
    { X := q.config.X
      g := ![h1 * bordered m0, h0, h1]
      Y := ![c.val * q.config.Y 0 * (c⁻¹).val, q.config.Y 0, q.config.Y 1]
      Y_strict := fun k => by
        fin_cases k
        · exact strict_conj hcF (q.config.Y_strict 0) (m.1.Y_strict 0) hY
        · exact q.config.Y_strict 0
        · exact q.config.Y_strict 1 }
  have hz : (⟨P, q.v⟩ : FramedPoint (n + 1) 3) ∈ threeLocus n := by
    refine ⟨?_, hq.2⟩
    show FirstColumn (h1⁻¹ * (h1 * bordered m0)).val
    rw [inv_mul_cancel_left]
    exact hb
  refine ⟨⟨⟨⟨P, q.v⟩, hz⟩, ?_⟩, rfl, rfl, rfl, rfl⟩
  refine (mem_parabolicGraph (n := n + 1) (i := nextCrossing i)).2 ⟨?_, ?_⟩
  · refine mem_parabolicLocus.2 ?_
    have ht : FirstColumn (h0⁻¹ * (h1 * bordered m0)).val := by
      rw [show h0⁻¹ * (h1 * bordered m0) = c⁻¹ by rw [hc]; group]
      exact inv_succ_zero hcF
    refine (mem_parabolic_succ_iff ht i).2 fun k l hkl hne => ?_
    have h := mem_parabolicLocus.1 hgraph.1 k l hkl hne
    have e : blockUnit (h0⁻¹ * (h1 * bordered m0)) ht = (blockUnit _ hw)⁻¹ * m0 := by
      rw [blockUnit_congr (show h0⁻¹ * (h1 * bordered m0) = c⁻¹ by rw [hc]; group),
        blockUnit_inv hcF, hbu]
      group
    show (blockUnit (h0⁻¹ * (h1 * bordered m0)) ht).val k l = 0
    rw [e]
    exact h
  · show h0.val * q.config.Y 0 * (h0⁻¹).val = (h1 * bordered m0).val *
      (c.val * q.config.Y 0 * (c⁻¹).val) * ((h1 * bordered m0)⁻¹).val
    have e : h0 = h1 * bordered m0 * c := by rw [hc]; group
    conv_lhs => rw [e]
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

variable (i) in
/-- The section. -/
def sectionPoint (p : (crossingMid i).Point) : (crossingThree i).Point :=
  (exists_sectionPoint p).choose

theorem sectionPoint_spec (p : (crossingMid i).Point) :
    (sectionPoint i p).1.1.v = p.1.1.1.v ∧
      (sectionPoint i p).1.1.config.X = p.1.1.1.config.X ∧
      (sectionPoint i p).1.1.config.g = ![p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0),
        p.1.1.1.config.g 0, p.1.1.1.config.g 1] ∧
      (sectionPoint i p).1.1.config.Y = ![((p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0))⁻¹ *
          p.1.1.1.config.g 0).val * p.1.1.1.config.Y 0 *
          (((p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0))⁻¹ * p.1.1.1.config.g 0)⁻¹).val,
        p.1.1.1.config.Y 0, p.1.1.1.config.Y 1] :=
  (exists_sectionPoint p).choose_spec

theorem crossingTorsor_sectionPoint (p : (crossingMid i).Point) :
    (crossingTorsor i).toFun (sectionPoint i p) = p := by
  obtain ⟨hv, hX, hg, hY⟩ := sectionPoint_spec p
  set z := sectionPoint i p
  have hw : FirstColumn ((p.1.1.1.config.g 1)⁻¹ * p.1.1.1.config.g 0).val := p.1.1.2.1
  have hsel : ((framedSelect ![1, 2]).toFun z.1.1 : FramedPoint (n + 1) 2) = p.1.1.1 := by
    refine (FramedPoint.mk.injEq _ _ _ _).mpr ⟨ConfigPoint.ext hX ?_ ?_, hv⟩ <;> funext k <;>
      fin_cases k
    · exact congrFun hg 1
    · exact congrFun hg 2
    · exact congrFun hY 1
    · exact congrFun hY 2
  refine Subtype.ext (Prod.ext (Subtype.ext hsel) (Subtype.ext
    (ConfigPoint.ext p.1.2.2.symm (funext fun k => ?_) (funext fun k => ?_))))
  · rw [Subsingleton.elim k 0]
    show blockUnit ((z.1.1.config.g 2)⁻¹ * z.1.1.config.g 0) (firstColumn_back z.1) = _
    exact (blockUnit_congr (h := bordered (p.1.2.1.g 0)) (by
      rw [congrFun hg 2, congrFun hg 0]
      exact inv_mul_cancel_left _ _) (firstColumn_back z.1)).trans (blockUnit_bordered _)
  · rw [Subsingleton.elim k 0]
    show (z.1.1.config.Y 0).submatrix Fin.succ Fin.succ = _
    have hb := firstColumn_bordered (p.1.2.1.g 0)
    have hce : (p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0))⁻¹ * p.1.1.1.config.g 0 =
        (bordered (p.1.2.1.g 0))⁻¹ * ((p.1.1.1.config.g 1)⁻¹ * p.1.1.1.config.g 0) := by group
    rw [congrFun hY 0, Matrix.cons_val_zero, submatrix_succ_conj
      (by rw [hce, Units.val_mul]; exact FirstColumn.mul (inv_succ_zero hb) hw)
      (fun q => p.1.1.1.config.Y_strict 0 q.succ 0 (Fin.zero_le _)),
      blockUnit_eq_mul hce (inv_succ_zero hb) hw, blockUnit_inv hb, blockUnit_bordered]
    have e := adjoint_translate (p.1.2.1.g 0)⁻¹ (blockUnit _ hw) (p.1.2.1.g 0)
      (Y := (p.1.1.1.config.Y 0).submatrix Fin.succ Fin.succ) (Y' := p.1.2.1.Y 0)
      ((mem_parabolicGraph (n := n) (i := i)).1 p.2).2
    rw [inv_mul_cancel] at e
    simpa using e

theorem g_mem_crossingMid (k : Fin 2) (a b : Fin (n + 1)) :
    (fun p : (crossingMid i).Point => (p.1.1.1.config.g k).val a b) ∈ (crossingMid i).ring :=
  ⟨_, fst_mem_prodRing ⟨_, config_mem_framedRing (g_mem_configRing k a b), rfl⟩, rfl⟩

theorem Y_mem_crossingMid (k : Fin 2) (a b : Fin (n + 1)) :
    (fun p : (crossingMid i).Point => p.1.1.1.config.Y k a b) ∈ (crossingMid i).ring :=
  ⟨_, fst_mem_prodRing ⟨_, config_mem_framedRing (Y_mem_configRing k a b), rfl⟩, rfl⟩

theorem detInv_mem_crossingMid (k : Fin 2) :
    (fun p : (crossingMid i).Point => ((p.1.1.1.config.g k).val.det)⁻¹) ∈ (crossingMid i).ring :=
  ⟨_, fst_mem_prodRing ⟨_, config_mem_framedRing (detInv_mem_configRing k), rfl⟩, rfl⟩

theorem bordered_mem_crossingMid (a b : Fin (n + 1)) :
    (fun p : (crossingMid i).Point => (bordered (p.1.2.1.g 0)).val a b) ∈
      (crossingMid i).ring := by
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _
  · exact Subalgebra.zero_mem _
  · exact ⟨_, snd_mem_prodRing ⟨_, g_mem_configRing 0 a' b', rfl⟩, rfl⟩

theorem det_bordered (m : GL (Fin n) ℂ) : (bordered m).val.det = m.val.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by
    simp [bordered]]
  simp [bordered, Matrix.submatrix]
  rfl

theorem detInv_frame_mem_crossingMid :
    (fun p : (crossingMid i).Point =>
      ((p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0)).val.det)⁻¹) ∈ (crossingMid i).ring := by
  convert Subalgebra.mul_mem _ (detInv_mem_crossingMid (i := i) 1)
    (show (fun p : (crossingMid i).Point => ((p.1.2.1.g 0).val.det)⁻¹) ∈ (crossingMid i).ring from
      ⟨_, snd_mem_prodRing ⟨_, detInv_mem_configRing 0, rfl⟩, rfl⟩) using 1
  funext p
  rw [Units.val_mul, Matrix.det_mul, det_bordered, mul_inv, Pi.mul_apply]

theorem frame_mem_crossingMid (a b : Fin (n + 1)) :
    (fun p : (crossingMid i).Point => (p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0)).val a b) ∈
      (crossingMid i).ring := by
  simpa [Units.val_mul] using
    matrixMul_mem (g_mem_crossingMid 1) bordered_mem_crossingMid a b

theorem comp_sectionPoint_mem {a : (crossingThree i).Point → ℂ}
    (ha : a ∈ (crossingThree i).ring) :
    (fun p => a (sectionPoint i p)) ∈ (crossingMid i).ring := by
  obtain ⟨b, ⟨d, hd, rfl⟩, rfl⟩ := ha
  show (fun p => d (sectionPoint i p).1.1) ∈ (crossingMid i).ring
  have hv := fun p : (crossingMid i).Point => (sectionPoint_spec p).1
  have hX := fun p : (crossingMid i).Point => (sectionPoint_spec p).2.1
  have hg := fun p : (crossingMid i).Point => (sectionPoint_spec p).2.2.1
  have hY := fun p : (crossingMid i).Point => (sectionPoint_spec p).2.2.2
  induction hd using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨q, rfl⟩
    · induction hc using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨⟨p, q⟩, rfl⟩ | ⟨⟨k, p, q⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, p, q⟩, rfl⟩
        · simp only [show ∀ z, (sectionPoint i z).1.1.config.X = z.1.1.1.config.X from hX]
          exact ⟨_, fst_mem_prodRing ⟨_, config_mem_framedRing (X_mem_configRing p q), rfl⟩, rfl⟩
        · simp only [show ∀ z, (sectionPoint i z).1.1.config.g = _ from hg]
          fin_cases k
          · exact frame_mem_crossingMid p q
          · exact g_mem_crossingMid 0 p q
          · exact g_mem_crossingMid 1 p q
        · simp only [show ∀ z, (sectionPoint i z).1.1.config.g = _ from hg]
          fin_cases k
          · exact detInv_frame_mem_crossingMid
          · exact detInv_mem_crossingMid 0
          · exact detInv_mem_crossingMid 1
        · simp only [show ∀ z, (sectionPoint i z).1.1.config.Y = _ from hY]
          fin_cases k
          · have hi : ∀ a b, (fun p : (crossingMid i).Point =>
                ((p.1.1.1.config.g 1 * bordered (p.1.2.1.g 0))⁻¹).val a b) ∈
                (crossingMid i).ring := fun a b => by
              simpa [Matrix.coe_units_inv, Matrix.mul_inv_rev] using
                matrixInv_mem frame_mem_crossingMid detInv_frame_mem_crossingMid a b
            have hgi : ∀ a b, (fun p : (crossingMid i).Point =>
                ((p.1.1.1.config.g 0)⁻¹).val a b) ∈ (crossingMid i).ring := fun a b => by
              simpa [Matrix.coe_units_inv] using
                matrixInv_mem (g_mem_crossingMid 0) (detInv_mem_crossingMid 0) a b
            have hc1 := fun a b => matrixMul_mem hi (g_mem_crossingMid 0) a b
            have hc2 := fun a b => matrixMul_mem hgi frame_mem_crossingMid a b
            simpa [Units.val_mul, _root_.mul_inv_rev] using
              matrixMul_mem (matrixMul_mem hc1 (Y_mem_crossingMid 0)) hc2 p q
          · exact Y_mem_crossingMid 0 p q
          · exact Y_mem_crossingMid 1 p q
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · simp only [show ∀ z, (sectionPoint i z).1.1.v = z.1.1.1.v from hv]
      exact ⟨_, fst_mem_prodRing ⟨_, v_mem_framedRing q, rfl⟩, rfl⟩
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem groupHom_mulSingle (b : borelSubgroup (n + 1)) :
    (crossingTorsor i).groupHom (1, Pi.mulSingle 0 b, 1) = (1, Pi.mulSingle 1 b, 1) :=
  Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> simp [CopyMap.groupHom,
    crossingTorsor]) rfl)

theorem mulSingle_smul_eq_self {b : borelSubgroup (n + 1)} (hb : borelDropFirst b = 1)
    (p : (crossingMid i).Point) :
    ((1, Pi.mulSingle 1 b, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) • p = p := by
  set h : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3 := (1, Pi.mulSingle 1 b, 1)
  have e₁ : restrictHom (GL (Fin (n + 1)) ℂ) (n + 1) (Fin.succAboveOrderEmb (1 : Fin 3)) h = 1 :=
    Prod.ext rfl (Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl)
  have e₂ : midHom n h = 1 :=
    Prod.ext ((congrArg (framedBlock n).groupPart e₁).trans (map_one _))
      (Prod.ext (funext fun k => by
        fin_cases k
        · exact map_one borelDropFirst
        · exact hb
        · exact map_one borelDropFirst) rfl)
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (congrArg (· • p.1.1) e₁).trans (one_smul _ _)
  · exact (congrArg (fun g => (g • (show (proj13 n).fibre.Point from p.1.2))) e₂).trans
      (one_smul _ _)

theorem isRowTorsor_crossingTorsor : (crossingTorsor i).IsRowTorsor 0 where
  groupPart_eq := rfl
  copies_bijective := by
    show Function.Bijective (![1, 0, 2] : Fin 3 → Fin 3)
    decide
  row_smul h hh p := by
    obtain ⟨b, hb, rfl⟩ := eq_mulSingle_of_mem_rowGroup hh
    rw [groupHom_mulSingle]
    exact mulSingle_smul_eq_self hb p
  exists_coordinates := by
    let w : (crossingThree i).Point → GL (Fin (n + 1)) ℂ := fun z =>
      (z.1.1.config.g 2)⁻¹ * z.1.1.config.g 0
    refine ⟨fun j z => (w z).val 0 j.succ * ((w z)⁻¹).val 0 0, fun j => ⟨?_, fun g z => ?_⟩,
      fun j j' t z => ?_⟩
    · have hg : ∀ k a b, (fun z : (crossingThree i).Point => (z.1.1.config.g k).val a b) ∈
          (crossingThree i).ring := fun k a b =>
        ⟨_, ⟨_, config_mem_framedRing (g_mem_configRing k a b), rfl⟩, rfl⟩
      have hgi : ∀ k a b, (fun z : (crossingThree i).Point =>
          ((z.1.1.config.g k)⁻¹).val a b) ∈ (crossingThree i).ring := fun k a b => by
        simpa [Matrix.coe_units_inv] using matrixInv_mem (hg k)
          (show (fun z : (crossingThree i).Point => ((z.1.1.config.g k).val.det)⁻¹) ∈
            (crossingThree i).ring from
            ⟨_, ⟨_, config_mem_framedRing (detInv_mem_configRing k), rfl⟩, rfl⟩) a b
      refine Subalgebra.mul_mem _ ?_ ?_
      · simpa [w, Units.val_mul] using matrixMul_mem (hgi 2) (hg 0) 0 j.succ
      · simpa [w, Units.val_mul, _root_.mul_inv_rev] using matrixMul_mem (hgi 0) (hg 2) 0 0
    · have e : w ((((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3)) • z) = w z := by
        show (g * z.1.1.config.g 2 * (1 : GL (Fin (n + 1)) ℂ)⁻¹)⁻¹ *
          (g * z.1.1.config.g 0 * (1 : GL (Fin (n + 1)) ℂ)⁻¹) = _
        simp [w, mul_assoc]
      simp only [e]
    · have hroot : (rootSubgroup (Root.firstRow 0 j') t :
          EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3)⁻¹ =
          rootSubgroup (Root.firstRow 0 j') (-t) := rootSubgroup_inv _ t
      have e : (w ((rootSubgroup (Root.firstRow 0 j') t :
          EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3)⁻¹ • z)) =
          w z * (borelTransvection 0 j'.succ (Fin.succ_pos j') t : GL (Fin (n + 1)) ℂ) := by
        rw [hroot]
        show (1 * z.1.1.config.g 2 * (((1 : borelSubgroup (n + 1)) : GL (Fin (n + 1)) ℂ))⁻¹)⁻¹ *
          (1 * z.1.1.config.g 0 *
            ((borelTransvection 0 j'.succ (Fin.succ_pos j') (-t) : borelSubgroup (n + 1)) :
              GL (Fin (n + 1)) ℂ)⁻¹) = _
        have hinv : ((borelTransvection 0 j'.succ (Fin.succ_pos j') (-t) :
            borelSubgroup (n + 1)) : GL (Fin (n + 1)) ℂ)⁻¹ =
            (borelTransvection 0 j'.succ (Fin.succ_pos j') t : borelSubgroup (n + 1)) :=
          Units.ext (by simp [borelTransvection])
        rw [hinv]
        simp [w, mul_assoc]
      have hF : FirstColumn (w z).val := firstColumn_back z.1
      have hinv0 : (w z).val 0 0 * ((w z)⁻¹).val 0 0 = 1 := by
        have h := congrFun (congrFun (w z).mul_inv 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Finset.sum_eq_zero fun q _ => by
          rw [show ((w z)⁻¹).val q.succ 0 = 0 from inv_succ_zero hF q, mul_zero],
          add_zero] at h
        exact h.trans (Matrix.one_apply_eq 0)
      simp only [e, Units.val_mul, _root_.mul_inv_rev]
      set T := ((borelTransvection 0 j'.succ (Fin.succ_pos j') t : borelSubgroup (n + 1)) :
        GL (Fin (n + 1)) ℂ)
      have h1 : (T⁻¹.val * ((w z)⁻¹).val) 0 0 = ((w z)⁻¹).val 0 0 := by
        show (transvection (0 : Fin (n + 1)) j'.succ (-t) * ((w z)⁻¹).val) 0 0 = _
        rw [transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
          Matrix.single_mul_apply_same, show ((w z)⁻¹).val j'.succ 0 = 0 from inv_succ_zero hF j',
          mul_zero, add_zero]
      have h2 : ((w z).val * T.val) 0 j.succ =
          (w z).val 0 j.succ + if j = j' then t * (w z).val 0 0 else 0 := by
        show ((w z).val * transvection (0 : Fin (n + 1)) j'.succ t) 0 j.succ = _
        rw [transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
        congr 1
        split_ifs with hj
        · subst hj
          rw [Matrix.mul_single_apply_same, mul_comm]
        · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (fun h => hj (Fin.succ_injective _ h))]
      rw [h1, h2, add_mul]
      split_ifs
      · rw [mul_assoc, hinv0, mul_one]
      · simp
  exists_section := by
    refine ⟨sectionPoint i, fun a ha => comp_sectionPoint_mem ha, crossingTorsor_sectionPoint,
      fun z => ?_⟩
    obtain ⟨hv, hX, hg, hY⟩ := sectionPoint_spec ((crossingTorsor i).toFun z)
    set s := sectionPoint i ((crossingTorsor i).toFun z)
    set g0 := z.1.1.config.g 0
    set g2 := z.1.1.config.g 2
    have hF := firstColumn_back z.1
    have hbF : FirstColumn (g0⁻¹ * (g2 * bordered (blockUnit _ hF))).val := by
      rw [show g0⁻¹ * (g2 * bordered (blockUnit _ hF)) = (g2⁻¹ * g0)⁻¹ * bordered (blockUnit _ hF)
        by group, Units.val_mul]
      exact FirstColumn.mul (inv_succ_zero hF) (firstColumn_bordered _)
    have hblock : blockUnit (g0⁻¹ * (g2 * bordered (blockUnit _ hF))) hbF = 1 := by
      rw [blockUnit_eq_mul (show g0⁻¹ * (g2 * bordered (blockUnit _ hF)) =
          (g2⁻¹ * g0)⁻¹ * bordered (blockUnit _ hF) by group)
        (inv_succ_zero hF) (firstColumn_bordered _) hbF, blockUnit_bordered,
        blockUnit_inv hF, inv_mul_cancel]
    let b : borelSubgroup (n + 1) := ⟨g0⁻¹ * (g2 * bordered (blockUnit _ hF)), fun p q hpq => by
      revert hpq
      refine Fin.cases ?_ (fun p' => ?_) p
      · exact fun hpq => absurd hpq (Fin.not_lt_zero q)
      refine Fin.cases ?_ (fun q' => ?_) q <;> intro hpq
      · exact hbF p'
      · have h := congrFun (congrFun (congrArg (fun m : GL (Fin n) ℂ => m.val) hblock) p') q'
        exact h.trans (Matrix.one_apply_ne (fun e => by
          rw [e] at hpq; exact lt_irrefl _ hpq))⟩
    refine ⟨(1, Pi.mulSingle 0 b, 1), mulSingle_mem_rowGroup 0 (Subtype.ext hblock), ?_⟩
    refine Subtype.ext (Subtype.ext ((FramedPoint.mk.injEq _ _ _ _).mpr
      ⟨ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_), ?_⟩))
    · show (((1 : ℂˣ)⁻¹ ^ 2 : ℂˣ) : ℂ) • ((1 : GL (Fin (n + 1)) ℂ).val * s.1.1.config.X * _) = _
      rw [hX]
      simp [crossingTorsor, framedSelect, selectCopies]
    · show 1 * s.1.1.config.g k * ((Pi.mulSingle 0 b : Fin 3 → borelSubgroup (n + 1)) k :
        GL (Fin (n + 1)) ℂ)⁻¹ = z.1.1.config.g k
      rw [hg]
      fin_cases k
      · show 1 * (g2 * bordered (blockUnit _ hF)) *
          (g0⁻¹ * (g2 * bordered (blockUnit _ hF)))⁻¹ = g0
        group
      · simp [crossingTorsor, framedSelect, selectCopies]
      · simp [crossingTorsor, framedSelect, selectCopies]
    · show ((((1 : ℂˣ) ^ 2 * (1 : ℂˣ) ^ 2 : ℂˣ) : ℂ)) •
        (((Pi.mulSingle 0 b : Fin 3 → borelSubgroup (n + 1)) k : GL (Fin (n + 1)) ℂ).val *
          s.1.1.config.Y k * _) = z.1.1.config.Y k
      rw [hY]
      fin_cases k
      · have e := adjoint_translate g0⁻¹ _ _ (adjoint_eq z.2)
        rw [inv_mul_cancel] at e
        simp only [one_pow, one_mul, Units.val_one, one_smul, Fin.zero_eta, Pi.mulSingle_eq_same,
          Matrix.cons_val_zero]
        show (g0⁻¹ * (g2 * bordered (blockUnit _ hF))).val *
          (((g2 * bordered (blockUnit _ hF))⁻¹ * z.1.1.config.g 1).val * z.1.1.config.Y 1 *
            (((g2 * bordered (blockUnit _ hF))⁻¹ * z.1.1.config.g 1)⁻¹).val) *
          ((g0⁻¹ * (g2 * bordered (blockUnit _ hF)))⁻¹).val = z.1.1.config.Y 0
        generalize g2 * bordered (blockUnit _ hF) = d
        simpa [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc] using e
      · simp [crossingTorsor, framedSelect, selectCopies]
      · simp [crossingTorsor, framedSelect, selectCopies]
    · show ((1 : ℂˣ) : ℂ) • ((1 : GL (Fin (n + 1)) ℂ).val *ᵥ s.1.1.v) = z.1.1.v
      rw [hv]
      simp [crossingTorsor, framedSelect]

theorem cochainDegree_rowTorus {m ℓ : ℕ} (k : Fin ℓ) (t : ℂˣ) (q r : ℤ) (ε : ZMod 2) :
    cochainDegree (m + 1) ℓ q r ε (rowTorus k t, 1) = 1 := by
  simp [cochainDegree, rowTorus]

theorem torusHom_rowTorus (t : ℂˣ) :
    (crossingTorsor i).torusHom (rowTorus 0 t) = rowTorus 1 t :=
  Prod.ext (funext fun k => by
    fin_cases k <;> simp [CopyMap.torusHom, crossingTorsor, rowTorus]) rfl

/-- **Pulling back along the torsor of a moved crossing is an isomorphism on Čech homology**, for
a factorisation of zero on which the first row of the middle copy acts trivially. -/
theorem nonempty_cech_crossingTorsor
    (P : MixedFactorization (crossingMid i) (0 : (crossingMid i).Point → ℂ))
    (hP : ∀ b : borelSubgroup (n + 1), borelDropFirst b = 1 →
      P.rep (1, Pi.mulSingle 1 b, 1) = 1)
    (hlift : ∀ w, ∃ f ∈ regularMaps (crossingMid i).ring P.carrier,
      (∀ (r : Root (n + 1) 3) t,
        (crossingMid i).mapRep P.rep ((crossingTorsor i).rootPart r t) f = f) ∧
          ∀ z, f ((crossingTorsor i).toFun z) = w)
    {ι : Type} [Fintype ι] [LinearOrder ι] (c : (crossingMid i).CoverFamily ι)
    (hc : ∀ j t, c.weight j (rowTorus 1 t) = 1) (q t : ℤ) (ε : ZMod 2) :
    Nonempty ((P.cechModule c).Homology Finset.univ (cochainDegree (n + 1) 3 q t ε) ≃ₗ[ℂ]
      (((crossingTorsor i).pullbackObj P hlift).cechModule
        (CoverFamily.pull (crossingTorsor i) c)).Homology Finset.univ
          (cochainDegree (n + 1) 3 q t ε)) := by
  have h := isRowTorsor_crossingTorsor.nonempty_homology_equiv (P := P) (fun x hx => by
      obtain ⟨b, hb, rfl⟩ := eq_mulSingle_of_mem_rowGroup hx
      rw [groupHom_mulSingle]
      exact hP b hb) hlift c (fun j u => by rw [torusHom_rowTorus]; exact hc j u)
    (cochainDegree (n + 1) 3 q t ε) fun u => by
      rw [torusHom_rowTorus]
      exact cochainDegree_rowTorus 1 u q t ε
  rwa [cochainDegree_signedTorusMap (θ := (crossingTorsor i).torusHom) (fun _ => rfl)] at h

end OblomkovRozansky.Markov
