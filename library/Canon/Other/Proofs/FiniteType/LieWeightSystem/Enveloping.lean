import Canon.Other.Proofs.FiniteType.LieWeightSystem.Superalgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# The universal enveloping superalgebra

The tensor algebra of a Lie superalgebra modulo the supercommutator relations.

## Main definitions

* `Canon.FiniteType.LieSuperalgebra.EnvelopingAlgebra`: the universal enveloping superalgebra.
* `Canon.FiniteType.LieSuperalgebra.envelopingGrading`: its decomposition into even and odd parts.

The two parts are spanned by the products of homogeneous generators of even and of odd total
parity. That they meet only in zero, in every characteristic, follows from the algebra homomorphism
into the group algebra of `ZMod 2` over the enveloping algebra which records the parity.
-/

namespace Canon.FiniteType.LieSuperalgebra

universe u v

variable {K : Type u} {L : Type v} [Field K] [AddCommGroup L] [Module K L]

/-- The relations of the enveloping superalgebra: for homogeneous elements the supercommutator of
their tensors is the tensor of their bracket. -/
def EnvelopingRel (g : LieSuperalgebra K L) (a b : TensorAlgebra K L) : Prop :=
  ∃ (i j : ZMod 2), ∃ x ∈ g.part i, ∃ y ∈ g.part j,
    a = TensorAlgebra.ι K x * TensorAlgebra.ι K y -
        koszulSign K i j • (TensorAlgebra.ι K y * TensorAlgebra.ι K x) ∧
      b = TensorAlgebra.ι K (g.bracket x y)

/-- The universal enveloping superalgebra of a Lie superalgebra: the quotient of its tensor algebra
by the two-sided ideal which makes the supercommutator of two homogeneous elements their bracket.


-/
def EnvelopingAlgebra (g : LieSuperalgebra K L) : Type max u v :=
  RingQuot g.EnvelopingRel
deriving Inhabited, Ring, Algebra K

/-- The canonical map of a Lie superalgebra into its universal enveloping superalgebra.

-/
noncomputable def toEnvelopingAlgebra (g : LieSuperalgebra K L) : L →ₗ[K] g.EnvelopingAlgebra :=
  (RingQuot.mkAlgHom K g.EnvelopingRel).toLinearMap ∘ₗ TensorAlgebra.ι K

variable (g : LieSuperalgebra K L)

/-- The span of the products of homogeneous generators whose parities add up to `i`. -/
def envelopingPart (i : ZMod 2) : Submodule K g.EnvelopingAlgebra :=
  Submodule.span K {v | ∃ w : List (ZMod 2 × L), (∀ p ∈ w, p.2 ∈ g.part p.1) ∧
    (w.map Prod.fst).sum = i ∧ (w.map fun p => g.toEnvelopingAlgebra p.2).prod = v}

/-- A generator lies in the part of its parity. -/
theorem toEnvelopingAlgebra_mem_envelopingPart {i : ZMod 2} {x : L} (hx : x ∈ g.part i) :
    g.toEnvelopingAlgebra x ∈ g.envelopingPart i :=
  Submodule.subset_span ⟨[(i, x)], by simp [hx], by simp, by simp⟩

/-- The unit is even. -/
theorem one_mem_envelopingPart : (1 : g.EnvelopingAlgebra) ∈ g.envelopingPart 0 :=
  Submodule.subset_span ⟨[], by simp, by simp, by simp⟩

/-- Products add parities. -/
theorem mul_mem_envelopingPart {i j : ZMod 2} {v w : g.EnvelopingAlgebra}
    (hv : v ∈ g.envelopingPart i) (hw : w ∈ g.envelopingPart j) :
    v * w ∈ g.envelopingPart (i + j) := by
  induction hv, hw using Submodule.span_induction₂ with
  | mem_mem v w hv hw =>
    obtain ⟨a, ha, rfl, rfl⟩ := hv
    obtain ⟨b, hb, rfl, rfl⟩ := hw
    exact Submodule.subset_span
      ⟨a ++ b, fun p hp => (List.mem_append.1 hp).elim (ha p) (hb p), by simp, by simp⟩
  | zero_left w _ => simp
  | zero_right v _ => simp
  | add_left u v w _ _ _ hu hv => simpa [add_mul] using add_mem hu hv
  | add_right u v w _ _ _ hu hv => simpa [mul_add] using add_mem hu hv
  | smul_left c v w _ _ h => simpa [smul_mul_assoc] using Submodule.smul_mem _ c h
  | smul_right c v w _ _ h => simpa [mul_smul_comm] using Submodule.smul_mem _ c h

/-- The even and the odd products of generators span the enveloping superalgebra. -/
theorem envelopingPart_sup_eq_top : g.envelopingPart 0 ⊔ g.envelopingPart 1 = ⊤ := by
  set S := g.envelopingPart 0 ⊔ g.envelopingPart 1
  have hle : ∀ i, g.envelopingPart i ≤ S := fun i =>
    match i with
    | 0 => le_sup_left
    | 1 => le_sup_right
  have hmul : ∀ v ∈ S, ∀ w ∈ S, v * w ∈ S := fun v hv w hw => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hw
    rw [add_mul, mul_add, mul_add]
    exact add_mem (add_mem (hle _ (g.mul_mem_envelopingPart ha hc))
      (hle _ (g.mul_mem_envelopingPart ha hd))) (add_mem (hle _ (g.mul_mem_envelopingPart hb hc))
      (hle _ (g.mul_mem_envelopingPart hb hd)))
  refine Submodule.eq_top_iff'.2 fun v => ?_
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective K g.EnvelopingRel v
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem r (hle 0 g.one_mem_envelopingPart)
  | ι x =>
    have hx := Submodule.projection_add_projection_eq_self g.isCompl x
    change g.toEnvelopingAlgebra x ∈ S
    rw [← hx, map_add]
    exact add_mem
      (hle 0 (g.toEnvelopingAlgebra_mem_envelopingPart (Submodule.projection_apply_mem _ _)))
      (hle 1 (g.toEnvelopingAlgebra_mem_envelopingPart (Submodule.projection_apply_mem _ _)))
  | mul a b ha hb => rw [map_mul]; exact hmul _ ha _ hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- An algebra homomorphism into the group algebra of `ZMod 2` records the parity. -/
theorem exists_parityHom :
    ∃ φ : g.EnvelopingAlgebra →ₐ[K] AddMonoidAlgebra g.EnvelopingAlgebra (ZMod 2),
      ∀ i, ∀ v ∈ g.envelopingPart i, φ v = AddMonoidAlgebra.single i v := by
  let e := g.toEnvelopingAlgebra
  let at' (i : ZMod 2) : L →ₗ[K] AddMonoidAlgebra g.EnvelopingAlgebra (ZMod 2) :=
    (AddMonoidAlgebra.lsingle (R := K) i) ∘ₗ e
  let f := at' 0 ∘ₗ (g.part 0).projection (g.part 1) g.isCompl +
    at' 1 ∘ₗ (g.part 1).projection (g.part 0) g.isCompl.symm
  have hf : ∀ i, ∀ x ∈ g.part i, f x = AddMonoidAlgebra.single i (e x) := fun i x hx =>
    match i with
    | 0 => by
      simp [f, at', Submodule.projection_apply_of_mem_left g.isCompl hx,
        Submodule.projection_apply_of_mem_right g.isCompl.symm hx]
    | 1 => by
      simp [f, at', Submodule.projection_apply_of_mem_right g.isCompl hx,
        Submodule.projection_apply_of_mem_left g.isCompl.symm hx]
  have hrel : ∀ ⦃i j : ZMod 2⦄, ∀ x ∈ g.part i, ∀ y ∈ g.part j,
      e x * e y - koszulSign K i j • (e y * e x) = e (g.bracket x y) := fun i j x hx y hy => by
    have h := RingQuot.mkAlgHom_rel K (s := g.EnvelopingRel) ⟨i, j, x, hx, y, hy, rfl, rfl⟩
    simp only [map_sub, map_mul, map_smul] at h
    exact h
  let φ : g.EnvelopingAlgebra →ₐ[K] AddMonoidAlgebra g.EnvelopingAlgebra (ZMod 2) :=
    RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K f, fun {a b} h => by
      obtain ⟨i, j, x, hx, y, hy, rfl, rfl⟩ := h
      simp only [map_sub, map_mul, map_smul, TensorAlgebra.lift_ι_apply, hf i x hx, hf j y hy,
        hf _ _ (g.bracket_mem x hx y hy), AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.smul_single, ← hrel x hx y hy, add_comm j i,
        ← AddMonoidAlgebra.single_sub]⟩
  have hφ : ∀ i, ∀ x ∈ g.part i, φ (e x) = AddMonoidAlgebra.single i (e x) := fun i x hx =>
    (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans
      ((TensorAlgebra.lift_ι_apply f x).trans (hf i x hx))
  refine ⟨φ, fun i v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl, rfl⟩ := hv
    induction w with
    | nil => simp [AddMonoidAlgebra.one_def]
    | cons p w ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul]
      rw [hφ _ _ (hw p List.mem_cons_self), ih fun q hq => hw q (List.mem_cons_of_mem _ hq),
        AddMonoidAlgebra.single_mul_single]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha, AddMonoidAlgebra.smul_single]

/-- No non-zero element is both even and odd. -/
theorem isCompl_envelopingPart : IsCompl (g.envelopingPart 0) (g.envelopingPart 1) := by
  refine ⟨Submodule.disjoint_def.2 fun v h0 h1 => ?_, codisjoint_iff.2 g.envelopingPart_sup_eq_top⟩
  obtain ⟨φ, hφ⟩ := g.exists_parityHom
  have h := congrArg (fun a => a.coeff 0) ((hφ 0 v h0).symm.trans (hφ 1 v h1))
  simpa using h

/-- The parity of the universal enveloping superalgebra, induced by that of the tensor algebra: the
even part is spanned by the products of homogeneous generators of even total parity, the odd part
by those of odd total parity.

-/
def envelopingGrading : SuperGrading K g.EnvelopingAlgebra where
  part := g.envelopingPart
  isCompl := g.isCompl_envelopingPart

end Canon.FiniteType.LieSuperalgebra
