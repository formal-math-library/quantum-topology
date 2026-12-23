import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Kernel
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Expressions in the classes of the first nodes

A choice is a coordinate for every group and for every node.  The expressions of stage `n` are
the functions of the choice that are polynomial, with the parameters as scalars, in the classes
of the groups and of the nodes before the `n`-th.  The monic polynomials with the coordinates of a
kernel set, or of the room left at a node, as roots have coefficients of this kind, and an
expression of stage `n + 1` is a polynomial over stage `n` in the coordinate picked at node `n`.

## Main results

* `HodgeRiemann.Configuration.IsValid.exists_kernelPoly`
* `HodgeRiemann.Configuration.IsValid.exists_stepPoly`
* `HodgeRiemann.Configuration.IsValid.exists_eq_eval_of_mem_exprs`
-/

open Finset Polynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) (k : ℕ)

/-- A coordinate for every group and for every node. -/
abbrev Choice : Type := (Fin c.numGroups → X) × (Fin c.numNodes → X)

/-- The parameter of a coordinate. -/
noncomputable abbrev coord (x : X) : MvPolynomial (c.Param k) ℝ := MvPolynomial.X (Sum.inl x)

/-- The functions of the choices that are polynomial in the classes of the groups and of the
nodes before the `n`-th. -/
noncomputable def exprs (n : ℕ) :
    Subalgebra (MvPolynomial (c.Param k) ℝ) (c.Choice → MvPolynomial (c.Param k) ℝ) :=
  Algebra.adjoin _
    ((fun (s : Fin c.numNodes) d => c.chern d.2 (c.nodeBlock s) (some s)) ''
        {s | (s : ℕ) < n} ∪
      Set.range fun g d => c.coord k (d.1 g))

/-- The value of an expression at a choice. -/
noncomputable def evalAt (n : ℕ) (d : c.Choice) :
    c.exprs k n →ₐ[MvPolynomial (c.Param k) ℝ] MvPolynomial (c.Param k) ℝ :=
  (Pi.evalAlgHom (MvPolynomial (c.Param k) ℝ) (fun _ => MvPolynomial (c.Param k) ℝ) d).comp
    (c.exprs k n).val

variable {c k}

theorem evalAt_apply {n : ℕ} (d : c.Choice) (F : c.exprs k n) :
    c.evalAt k n d F = (F : c.Choice → MvPolynomial (c.Param k) ℝ) d := rfl

theorem exprs_mono {m n : ℕ} (h : m ≤ n) : c.exprs k m ≤ c.exprs k n :=
  Algebra.adjoin_mono (Set.union_subset_union_left _
    (Set.image_mono fun _ hs => lt_of_lt_of_le hs h))

theorem chern_mem_exprs {n : ℕ} (v : V) {o : Option (Fin c.numNodes)}
    (ho : ∀ s, o = some s → (s : ℕ) < n ∧ c.nodeBlock s = v) :
    (fun d : c.Choice => c.chern d.2 v o) ∈ c.exprs k n := by
  cases o with
  | none =>
    have : (fun d : c.Choice => c.chern (k := k) d.2 v none) = 0 := by
      funext d
      simp [chern, upSet]
    rw [this]
    exact zero_mem _
  | some s =>
    obtain ⟨hs, rfl⟩ := ho s rfl
    exact Algebra.subset_adjoin (Or.inl ⟨s, hs, rfl⟩)

theorem group_mem_exprs (n : ℕ) (g : Fin c.numGroups) :
    (fun d : c.Choice => c.coord k (d.1 g)) ∈ c.exprs k n :=
  Algebra.subset_adjoin (Or.inr ⟨g, rfl⟩)

/-- An expression of stage `n` depends on the choices of the groups and of the nodes before the
`n`-th. -/
theorem apply_eq_of_mem_exprs {n : ℕ} {F : c.Choice → MvPolynomial (c.Param k) ℝ}
    (hF : F ∈ c.exprs k n) {d d' : c.Choice} (h₁ : d.1 = d'.1)
    (h₂ : ∀ s : Fin c.numNodes, (s : ℕ) < n → d.2 s = d'.2 s) : F d = F d' := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with ⟨s, hs, rfl⟩ | ⟨g, rfl⟩
    · simp only [chern]
      rw [c.upSet_congr _ (o := some s) (pick := d.2) (pick' := d'.2) fun u hu t ht =>
        h₂ t (lt_of_le_of_lt (show (t : ℕ) ≤ u from ht) (by cases hu; exact hs))]
    · simp [h₁]
  | algebraMap r => rfl
  | add F G _ _ hF hG => simp [hF, hG]
  | mul F G _ _ hF hG => simp [hF, hG]

variable (hc : c.IsValid) {p₀ : Fin c.numNodes → X}
  (hp₀ : ∀ r, p₀ r ∈ c.upSet p₀ (c.nodeBlock r) (c.up r) \ c.lowSet p₀ (c.low r))

include hc hp₀

omit hp₀ in
/-- The coordinate picked at a node is a difference of classes. -/
theorem IsValid.coord_pick {r : Fin c.numNodes} {pick : Fin c.numNodes → X}
    (h : c.IsPickBelow ((r : ℕ) + 1) pick) :
    c.coord k (pick r) =
      c.chern pick (c.nodeBlock r) (some r) - c.chern pick (c.nodeBlock r) (c.up r) := by
  have hr := mem_sdiff.1 (h r (Nat.lt_succ_self _))
  have hupB : c.upSet pick (c.nodeBlock r) (c.up r) ⊆ c.blockSet (c.nodeBlock r) := by
    rcases hl : c.up r with _ | s
    · exact subset_rfl
    · rw [← hc.up_block r s hl]
      exact kernel_subset_blockSet hc pick s
  simp only [chern]
  rw [show c.upSet pick (c.nodeBlock r) (some r) = c.kernel pick r from rfl, kernel_eq,
    sdiff_erase (hupB hr.1), sum_insert (by simp [hr.1]), add_sub_cancel_right]

/-- The monic polynomial with the coordinates of a kernel set as roots has expressions of the
next stage as coefficients. -/
theorem IsValid.exists_kernelPoly : ∀ r : Fin c.numNodes,
    ∃ N : (c.exprs k ((r : ℕ) + 1))[X], N.Monic ∧ ∀ d : c.Choice,
      c.IsPickBelow ((r : ℕ) + 1) d.2 → N.map (c.evalAt k _ d).toRingHom =
        Lagrange.nodal (c.kernel d.2 r) (c.coord k) := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    set a : c.exprs k ((r : ℕ) + 1) :=
      ⟨_, sub_mem (chern_mem_exprs (o := some r) (c.nodeBlock r)
          (by rintro _ ⟨⟩; exact ⟨Nat.lt_succ_self _, rfl⟩))
        (chern_mem_exprs (o := c.up r) (c.nodeBlock r) fun s hs =>
          ⟨lt_trans (c.up_lt r s hs) (Nat.lt_succ_self _), hc.up_block r s hs⟩)⟩
    obtain ⟨M, hM, hMd⟩ : ∃ M : (c.exprs k ((r : ℕ) + 1))[X], M.Monic ∧ ∀ d : c.Choice,
        c.IsPickBelow ((r : ℕ) + 1) d.2 → M.map (c.evalAt k _ d).toRingHom =
          Lagrange.nodal (c.upSet d.2 (c.nodeBlock r) (c.up r)) (c.coord k) := by
      rcases hl : c.up r with _ | s
      · refine ⟨Lagrange.nodal (c.blockSet (c.nodeBlock r)) fun x => algebraMap _ _ (c.coord k x),
          Lagrange.nodal_monic, fun d _ => ?_⟩
        simp [Lagrange.nodal, Polynomial.map_prod, upSet]
      · have hs := c.up_lt r s hl
        obtain ⟨N, hN, hNd⟩ := ih s hs
        refine ⟨N.map (Subalgebra.inclusion (exprs_mono (Nat.succ_le_succ hs.le))).toRingHom,
          hN.map _, fun d hd => ?_⟩
        rw [Polynomial.map_map]
        exact hNd d (hd.mono (Nat.succ_le_succ hs.le))
    have : Nontrivial (c.exprs k ((r : ℕ) + 1)) :=
      (c.evalAt k _ (Function.const _ (p₀ r), p₀)).toRingHom.domain_nontrivial
    have hdeg : (Polynomial.X - C a).degree ≤ M.degree := by
      rw [degree_X_sub_C, degree_eq_natDegree hM.ne_zero, Nat.one_le_cast]
      have h₀ := hMd (Function.const _ (p₀ r), p₀) (c.isPickBelow_all hp₀ _)
      rw [← hM.natDegree_map (c.evalAt k _ (Function.const _ (p₀ r), p₀)).toRingHom, h₀,
        Lagrange.natDegree_nodal]
      exact card_pos.2 ⟨p₀ r, (mem_sdiff.1 (hp₀ r)).1⟩
    refine ⟨M /ₘ (Polynomial.X - C a), ?_, fun d hd => ?_⟩
    · rw [Monic, leadingCoeff_divByMonic_of_monic (monic_X_sub_C a) hdeg]
      exact hM
    · rw [map_divByMonic _ (monic_X_sub_C a), hMd d hd, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, kernel_eq]
      rw [show (c.evalAt k _ d).toRingHom a = c.coord k (d.2 r) from (hc.coord_pick hd).symm]
      rw [Lagrange.nodal_eq_mul_nodal_erase (mem_sdiff.1 (hd r (Nat.lt_succ_self _))).1,
        mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

/-- The monic polynomial with the coordinates of the kernel set of an optional node as roots. -/
theorem IsValid.exists_optPoly (r : Fin c.numNodes) :
    (∃ N : (c.exprs k r)[X], N.Monic ∧ ∀ d : c.Choice, c.IsPickBelow r d.2 →
        N.map (c.evalAt k _ d).toRingHom =
          Lagrange.nodal (c.upSet d.2 (c.nodeBlock r) (c.up r)) (c.coord k)) ∧
      ∃ N : (c.exprs k r)[X], N.Monic ∧ ∀ d : c.Choice, c.IsPickBelow r d.2 →
        N.map (c.evalAt k _ d).toRingHom =
          Lagrange.nodal (c.lowSet d.2 (c.low r)) (c.coord k) := by
  have key : ∀ s < r, ∃ N : (c.exprs k r)[X], N.Monic ∧ ∀ d : c.Choice,
      c.IsPickBelow r d.2 → N.map (c.evalAt k _ d).toRingHom =
        Lagrange.nodal (c.kernel d.2 s) (c.coord k) := fun s hs => by
    obtain ⟨N, hN, hNd⟩ := hc.exists_kernelPoly hp₀ (k := k) s
    refine ⟨N.map (Subalgebra.inclusion (exprs_mono (Nat.succ_le_of_lt hs))).toRingHom,
      hN.map _, fun d hd => ?_⟩
    rw [Polynomial.map_map]
    exact hNd d (hd.mono (Nat.succ_le_of_lt hs))
  constructor
  · rcases hl : c.up r with _ | s
    · exact ⟨Lagrange.nodal (c.blockSet (c.nodeBlock r)) fun x => algebraMap _ _ (c.coord k x),
        Lagrange.nodal_monic, fun d _ => by simp [Lagrange.nodal, Polynomial.map_prod, upSet]⟩
    · exact key s (c.up_lt r s hl)
  · rcases hl : c.low r with _ | s
    · exact ⟨1, monic_one, fun d _ => by simp [lowSet]⟩
    · exact key s (c.low_lt r s hl)

/-- The monic polynomial with the coordinates left for a node as roots. -/
theorem IsValid.exists_stepPoly (r : Fin c.numNodes) :
    ∃ T : (c.exprs k r)[X], T.Monic ∧ ∀ d : c.Choice, c.IsPickBelow r d.2 →
      T.map (c.evalAt k _ d).toRingHom = Lagrange.nodal
        (c.upSet d.2 (c.nodeBlock r) (c.up r) \ c.lowSet d.2 (c.low r)) (c.coord k) := by
  obtain ⟨⟨U, hU, hUd⟩, L, hL, hLd⟩ := hc.exists_optPoly hp₀ (k := k) r
  refine ⟨U /ₘ L, ?_, fun d hd => ?_⟩
  · let d : c.Choice := (Function.const _ (p₀ r), p₀)
    have : Nontrivial (c.exprs k r) := (c.evalAt k _ d).toRingHom.domain_nontrivial
    have hdeg : L.degree ≤ U.degree := by
      rw [degree_eq_natDegree hL.ne_zero, degree_eq_natDegree hU.ne_zero, Nat.cast_le,
        ← hL.natDegree_map (c.evalAt k _ d).toRingHom, hLd d (c.isPickBelow_all hp₀ _),
        ← hU.natDegree_map (c.evalAt k _ d).toRingHom, hUd d (c.isPickBelow_all hp₀ _),
        Lagrange.natDegree_nodal, Lagrange.natDegree_nodal]
      exact card_le_card (hc.low_subset_up p₀ r hp₀)
    rw [Monic, leadingCoeff_divByMonic_of_monic hL hdeg]
    exact hU
  · rw [map_divByMonic _ hL, hUd d hd, hLd d hd]
    have h : Lagrange.nodal (c.upSet d.2 (c.nodeBlock r) (c.up r)) (c.coord k) =
        Lagrange.nodal (c.lowSet d.2 (c.low r)) (c.coord k) * Lagrange.nodal
          (c.upSet d.2 (c.nodeBlock r) (c.up r) \ c.lowSet d.2 (c.low r)) (c.coord k) := by
      simp only [Lagrange.nodal]
      rw [← prod_sdiff (hc.lowSet_subset_upSet hp₀ hd), mul_comm]
    rw [h, mul_divByMonic_cancel_left _ Lagrange.nodal_monic]

omit hp₀ in
/-- An expression of the next stage is a polynomial over a stage in the coordinate picked at
the node of that stage. -/
theorem IsValid.exists_eq_eval_of_mem_exprs (r : Fin c.numNodes)
    {F : c.Choice → MvPolynomial (c.Param k) ℝ} (hF : F ∈ c.exprs k ((r : ℕ) + 1)) :
    ∃ P : (c.exprs k r)[X], ∀ d : c.Choice, c.IsPickBelow ((r : ℕ) + 1) d.2 →
      F d = (P.map (c.evalAt k _ d).toRingHom).eval (c.coord k (d.2 r)) := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with ⟨s, hs, rfl⟩ | ⟨g, rfl⟩
    · rcases (Nat.lt_succ_iff.1 hs).lt_or_eq with hsr | hsr
      · exact ⟨C ⟨_, chern_mem_exprs (o := some s) _ (by rintro _ ⟨⟩; exact ⟨hsr, rfl⟩)⟩,
          fun d _ => by simp [evalAt_apply]⟩
      obtain rfl : s = r := Fin.ext hsr
      refine ⟨C ⟨_, chern_mem_exprs (c.nodeBlock s) fun u hu =>
        ⟨c.up_lt s u hu, hc.up_block s u hu⟩⟩ + Polynomial.X, fun d hd => ?_⟩
      simp [evalAt_apply, hc.coord_pick (k := k) hd]
    · exact ⟨C ⟨_, group_mem_exprs _ g⟩, fun d _ => by simp [evalAt_apply]⟩
  | algebraMap a => exact ⟨C (algebraMap _ _ a), fun d _ => by simp⟩
  | add F G _ _ hF hG =>
    obtain ⟨P, hP⟩ := hF
    obtain ⟨Q, hQ⟩ := hG
    exact ⟨P + Q, fun d hd => by simp [hP d hd, hQ d hd]⟩
  | mul F G _ _ hF hG =>
    obtain ⟨P, hP⟩ := hF
    obtain ⟨Q, hQ⟩ := hG
    exact ⟨P * Q, fun d hd => by simp [hP d hd, hQ d hd]⟩

end HodgeRiemann.Configuration
