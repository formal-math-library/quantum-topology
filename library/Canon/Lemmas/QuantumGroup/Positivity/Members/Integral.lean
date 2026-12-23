/-
Localisation sums as iterated sums over flags and over the roots of the line layer.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Kernel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Lagrange

/-!
# Iterated localisation sums

The localisation sum of a configuration is a weighted sum over the flag points of sums over the
roots of the line layer. The inner sum depends on the roots only through their nodal polynomial.

## Main definitions and results

* `HodgeRiemann.Configuration.integral`: the iterated sum of a family of polynomials in the
  class of the line layer;
* `HodgeRiemann.Configuration.localSum_eq_integral`;
* `HodgeRiemann.Configuration.root_injective`: the roots are simple.
-/

open MvPolynomial Finset

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) {k : ℕ}

variable {c}

theorem upSet_subset_blockSet (hc : c.IsValid) (pick : Fin c.numNodes → X) {v : V}
    {o : Option (Fin c.numNodes)} (ho : ∀ s, o = some s → c.nodeBlock s = v) :
    c.upSet pick v o ⊆ c.blockSet v := by
  rcases o with _ | s
  · exact subset_rfl
  · rw [← ho s rfl]
    exact kernel_subset_blockSet hc pick s

variable (c) in
/-- The sum of the parameters outside a kernel set drops by the coordinates gained. -/
theorem chern_sub_chern (pick : Fin c.numNodes → X) (v : V)
    {o o' : Option (Fin c.numNodes)} (h : c.upSet pick v o ⊆ c.upSet pick v o')
    (h' : c.upSet pick v o' ⊆ c.blockSet v) :
    (c.chern pick v o : MvPolynomial (c.Param k) ℝ) - c.chern pick v o' =
      ∑ x ∈ c.upSet pick v o' \ c.upSet pick v o, MvPolynomial.X (Sum.inl x) := by
  rw [chern, chern, sub_eq_iff_eq_add, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ⟨hb, hn⟩
      by_cases hx : x ∈ c.upSet pick v o'
      · exact Or.inl ⟨hx, hn⟩
      · exact Or.inr ⟨hb, hx⟩
    · rintro (⟨hx, hn⟩ | ⟨hb, hn⟩)
      · exact ⟨h' hx, hn⟩
      · exact ⟨hb, fun hx => hn (h hx)⟩
  · exact disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (mem_sdiff.1 hx).1

/-- Raising an optional node by one coordinate lowers its class by that coordinate. -/
theorem exists_sdiff_eq_singleton (pick : Fin c.numNodes → X) (v : V)
    {o o' : Option (Fin c.numNodes)} (h : c.upSet pick v o ⊆ c.upSet pick v o')
    (h' : c.upSet pick v o' ⊆ c.blockSet v)
    (hcard : (c.upSet pick v o).card + 1 = (c.upSet pick v o').card) :
    ∃ x, c.upSet pick v o' \ c.upSet pick v o = {x} ∧
      (c.chern pick v o : MvPolynomial (c.Param k) ℝ) - c.chern pick v o' =
        MvPolynomial.X (Sum.inl x) := by
  obtain ⟨x, hx⟩ := card_eq_one.1 (show (c.upSet pick v o' \ c.upSet pick v o).card = 1 by
    rw [card_sdiff_of_subset h]; omega)
  exact ⟨x, hx, by rw [chern_sub_chern c pick v h h', hx, sum_singleton]⟩

omit [Fintype X] in
/-- In a chain that gains one coordinate at each level, the coordinates gained differ. -/
theorem eq_of_gain_eq {n : ℕ} {K : Fin (n + 1) → Finset X}
    (hK : ∀ r : Fin n, K r.castSucc ⊆ K r.succ) {r r' : Fin n} {x : X}
    (hx : x ∈ K r.succ \ K r.castSucc) (hx' : x ∈ K r'.succ \ K r'.castSucc) : r = r' := by
  have hmono : Monotone K := Fin.monotone_iff_le_succ.2 hK
  rcases lt_trichotomy r r' with h | h | h
  · exact absurd (hmono (show r.succ ≤ r'.castSucc from h) (mem_sdiff.1 hx).1)
      (mem_sdiff.1 hx').2
  · exact h
  · exact absurd (hmono (show r'.succ ≤ r.castSucc from h) (mem_sdiff.1 hx').1)
      (mem_sdiff.1 hx).2

variable (arr : Fin k → c.Arrow)

/-- The root of an entry is a difference of two coordinates and the parameter of its arrow. -/
theorem exists_root_some_eq (hc : c.IsValid) (ha : ∀ a, (arr a).IsValid) (p : c.FlagPoint)
    (e : c.Entry arr) :
    ∃ x y, x ∈ c.upSet p.1.2 (arr e.1).srcBlock ((arr e.1).src e.2.1.1.succ) \
        c.upSet p.1.2 (arr e.1).srcBlock ((arr e.1).src e.2.1.1.castSucc) ∧
      y ∈ c.upSet p.1.2 (arr e.1).tgtBlock ((arr e.1).tgt e.2.1.2.succ) \
        c.upSet p.1.2 (arr e.1).tgtBlock ((arr e.1).tgt e.2.1.2.castSucc) ∧
      c.root arr p (some e) =
        MvPolynomial.X (Sum.inl x) - MvPolynomial.X (Sum.inl y) - MvPolynomial.X (Sum.inr e.1) := by
  obtain ⟨a, ⟨r, s⟩, hrs⟩ := e
  obtain ⟨x, hx, hx'⟩ := exists_sdiff_eq_singleton (k := k) p.1.2 (arr a).srcBlock
    ((ha a).src_step p.1.2 p.2.2.1 r).1 (upSet_subset_blockSet hc _ ((ha a).src_block _))
    ((ha a).src_step p.1.2 p.2.2.1 r).2
  obtain ⟨y, hy, hy'⟩ := exists_sdiff_eq_singleton (k := k) p.1.2 (arr a).tgtBlock
    ((ha a).tgt_step p.1.2 p.2.2.1 s).1 (upSet_subset_blockSet hc _ ((ha a).tgt_block _))
    ((ha a).tgt_step p.1.2 p.2.2.1 s).2
  exact ⟨x, y, hx ▸ mem_singleton_self x, hy ▸ mem_singleton_self y, by rw [root, hx', hy']⟩

/-- The roots of the line layer at a flag point are simple. -/
theorem root_injective (hc : c.IsValid) (ha : ∀ a, (arr a).IsValid) (p : c.FlagPoint) :
    Function.Injective (c.root arr p) := by
  have hne : ∀ e, c.root arr p (some e) ≠ 0 := fun e h => by
    obtain ⟨x, y, -, -, he⟩ := exists_root_some_eq arr hc ha p e
    rw [he] at h
    simpa using congrArg (MvPolynomial.eval fun i => if i = Sum.inr e.1 then (1 : ℝ) else 0) h
  have hblock : ∀ (a : Fin k) (r : Fin (arr a).srcLen) (x : X),
      x ∈ c.upSet p.1.2 (arr a).srcBlock ((arr a).src r.succ) → c.block x = (arr a).srcBlock :=
    fun a r x hx => (mem_filter.1 (upSet_subset_blockSet hc _ ((ha a).src_block _) hx)).2
  have hblock' : ∀ (a : Fin k) (s : Fin (arr a).tgtLen) (x : X),
      x ∈ c.upSet p.1.2 (arr a).tgtBlock ((arr a).tgt s.succ) → c.block x = (arr a).tgtBlock :=
    fun a s x hx => (mem_filter.1 (upSet_subset_blockSet hc _ ((ha a).tgt_block _) hx)).2
  rintro (_ | e) (_ | e') h
  · rfl
  · exact absurd h.symm (hne e')
  · exact absurd h (hne e)
  · obtain ⟨x, y, hx, hy, he⟩ := exists_root_some_eq arr hc ha p e
    obtain ⟨x', y', hx', hy', he'⟩ := exists_root_some_eq arr hc ha p e'
    rw [he, he'] at h
    obtain ⟨a, ⟨r, s⟩, hrs⟩ := e
    obtain ⟨a', ⟨r', s'⟩, hrs'⟩ := e'
    obtain rfl : a = a' := by
      by_contra hne
      simpa [hne, Ne.symm hne] using
        congrArg (MvPolynomial.eval fun i => if i = Sum.inr a then (1 : ℝ) else 0) h
    have hxy : ∀ {x y}, c.block x = (arr a).srcBlock → c.block y = (arr a).tgtBlock → x ≠ y :=
      fun {x y} hx hy hxy => (ha a).ne (by rw [← hx, ← hy, hxy])
    obtain rfl : x = x' := by
      by_contra hne
      simpa [Ne.symm hne, (hxy (hblock a r x (mem_sdiff.1 hx).1)
        (hblock' a s y (mem_sdiff.1 hy).1)).symm, (hxy (hblock a r x (mem_sdiff.1 hx).1)
        (hblock' a s' y' (mem_sdiff.1 hy').1)).symm] using
        congrArg (MvPolynomial.eval fun i => if i = Sum.inl x then (1 : ℝ) else 0) h
    obtain rfl : y = y' := by
      have := (sub_right_injective (sub_left_injective h))
      exact Sum.inl_injective (MvPolynomial.X_injective this)
    obtain rfl : r = r' := eq_of_gain_eq
      (K := fun i => c.upSet p.1.2 (arr a).srcBlock ((arr a).src i))
      (fun r => ((ha a).src_step p.1.2 p.2.2.1 r).1) hx hx'
    obtain rfl : s = s' := eq_of_gain_eq
      (K := fun i => c.upSet p.1.2 (arr a).tgtBlock ((arr a).tgt i))
      (fun r => ((ha a).tgt_step p.1.2 p.2.2.1 r).1) hy hy'
    rfl

variable (c) (k) in
/-- The weights of the tower of flags at a flag point. -/
noncomputable def flagTangent (p : c.FlagPoint) : MvPolynomial (c.Param k) ℝ :=
  (∏ g, ∏ s ∈ (c.span g).erase (p.1.1 g),
      if c.isDual g then MvPolynomial.X (Sum.inl (p.1.1 g)) - MvPolynomial.X (Sum.inl s)
      else MvPolynomial.X (Sum.inl s) - MvPolynomial.X (Sum.inl (p.1.1 g))) *
    ∏ r, ∏ a ∈ c.kernel p.1.2 r \ c.lowSet p.1.2 (c.low r),
      (MvPolynomial.X (Sum.inl (p.1.2 r)) - MvPolynomial.X (Sum.inl a))

variable (c) (k) in
/-- The weights of the pins at a flag point. -/
noncomputable def flagPinned (p : c.FlagPoint) : MvPolynomial (c.Param k) ℝ :=
  ∏ g, (match c.pin g with
    | none => 1
    | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel p.1.2 r,
        (MvPolynomial.X (Sum.inl b) - MvPolynomial.X (Sum.inl (p.1.1 g)))) *
    match c.pinRest g with
    | none => 1
    | some r => ∏ b ∈ c.blockSet (c.nodeBlock r) \ c.kernel p.1.2 r,
        ∏ s ∈ (c.span g).erase (p.1.1 g),
          (MvPolynomial.X (Sum.inl b) - MvPolynomial.X (Sum.inl s))

theorem flagTangent_ne_zero (p : c.FlagPoint) : c.flagTangent k p ≠ 0 := by
  refine mul_ne_zero ?_ ?_ <;> refine prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 ?_
  · intro s hs
    split <;> simp [sub_eq_zero, (mem_erase.1 hs).1, Ne.symm (mem_erase.1 hs).1]
  · intro a ha
    rw [kernel_eq] at ha
    simp [sub_eq_zero, Ne.symm (mem_erase.1 (mem_sdiff.1 ha).1).1]

variable (c) (k) in
/-- The field of the localisation sums. -/
abbrev Scalar : Type := FractionRing (MvPolynomial (c.Param k) ℝ)

variable (c) (k) in
/-- The embedding of the parameters in the field of the localisation sums. -/
noncomputable abbrev toScalar : MvPolynomial (c.Param k) ℝ →+* c.Scalar k := algebraMap _ _

/-- The weighted sum over the flag points. -/
noncomputable def flagSum (H : c.FlagPoint → (c.Scalar k)) : (c.Scalar k) :=
  ∑ p, H p * c.toScalar k (c.flagPinned k p) / c.toScalar k (c.flagTangent k p)

/-- The nodal polynomial of the roots of the line layer at a flag point. -/
noncomputable def rootPoly (p : c.FlagPoint) : Polynomial (c.Scalar k) :=
  Lagrange.nodal univ fun e => c.toScalar k (c.root arr p e)

/-- The sum over the roots of the line layer at a flag point. -/
noncomputable def layerSum (p : c.FlagPoint) (Q : Polynomial (c.Scalar k)) : (c.Scalar k) :=
  ∑ e, Q.eval (c.toScalar k (c.root arr p e)) /
    (Polynomial.derivative (rootPoly arr p)).eval (c.toScalar k (c.root arr p e))

/-- The localisation sum of a family of polynomials in the class of the line layer. -/
noncomputable def integral (H : c.FlagPoint → Polynomial (c.Scalar k)) : (c.Scalar k) :=
  flagSum fun p => layerSum arr p (H p)

variable (c) (k) in
/-- The value of the generator of a node at a flag point. -/
noncomputable def nodeValue (p : c.FlagPoint) (r : Fin c.numNodes) : c.Scalar k :=
  c.toScalar k (c.chern p.1.2 (c.nodeBlock r) (some r))

variable (c) (k) in
/-- The value of the generator of a group at a flag point. -/
noncomputable def groupClass (p : c.FlagPoint) (g : Fin c.numGroups) : c.Scalar k :=
  c.toScalar k (if c.isDual g then MvPolynomial.X (Sum.inl (p.1.1 g))
    else -MvPolynomial.X (Sum.inl (p.1.1 g)))

variable (c) (k) in
/-- The values of the generators at a flag point, as polynomials in the class of the line
layer. -/
noncomputable def polyValue (p : c.FlagPoint) :
    MvPolynomial c.Gen ℝ →ₐ[ℝ] Polynomial (c.Scalar k) :=
  MvPolynomial.aeval (Sum.elim (fun r => Polynomial.C (c.nodeValue k p r))
    (Sum.elim (fun g => Polynomial.C (c.groupClass k p g)) fun _ => Polynomial.X))

theorem eval_polyValue (p : c.Point arr) (f : MvPolynomial c.Gen ℝ) :
    (c.polyValue k p.1 f).eval (c.toScalar k (c.root arr p.1 p.2)) =
      c.toScalar k (c.value arr p f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [polyValue, value, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply ℝ (c.Scalar k) (Polynomial (c.Scalar k)),
      Polynomial.algebraMap_eq,
      Polynomial.eval_C, IsScalarTower.algebraMap_apply ℝ (MvPolynomial (c.Param k) ℝ) (c.Scalar k)]
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, Polynomial.eval_mul, hf]
    congr 1
    rcases i with r | g | u <;> simp [polyValue, nodeValue, groupClass, value]

theorem localSum_eq_integral (f : MvPolynomial c.Gen ℝ) :
    c.localSum arr f = integral arr fun p => c.polyValue k p f := by
  rw [localSum, integral, flagSum, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [layerSum, sum_mul, Finset.sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [eval_polyValue arr (p, e) f, rootPoly]
  have h := Lagrange.eval_nodal_derivative_eval_node_eq
    (v := fun e => c.toScalar k (c.root arr p e)) (mem_univ e)
  beta_reduce at h
  have ht : c.tangent arr (p, e) = c.flagTangent k p *
      ∏ e' ∈ univ.erase e, (c.root arr p e - c.root arr p e') := rfl
  have hp : c.pinned arr (p, e) = c.flagPinned k p := rfl
  rw [h, Lagrange.eval_nodal, ht, hp, map_mul, map_mul, map_prod]
  simp only [map_sub]
  ring

end HodgeRiemann.Configuration
