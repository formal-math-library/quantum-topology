/-
Products of commuting idempotent operators and the quotient by what they kill.
-/
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Commuting idempotent operators

Let `B p`, for `p` in a finite set, be pairwise commuting idempotent endomorphisms of a module
`Q`.  Their product is again idempotent, and the vectors it fixes are the vectors fixed by every
`B p`: the common fixed space, which for the Hamiltonian `∑ p, (1 - B p)` of Levin and Wen is the
space of ground states.

* `StringNet.isIdempotentElem_noncommProd`: the product is idempotent.
* `StringNet.noncommProd_apply_eq_self_iff`: the product fixes `x` if and only if every `B p`
  does.
* `StringNet.range_noncommProd`: the range of the product is the common fixed space.
* `StringNet.sub_noncommProd_apply_mem`: `x - (∏ p, B p) x` lies in every submodule that contains
  all the `x - B p x`.
* `StringNet.span_le_ker_noncommProd`: the product kills the span of vectors each of which is
  killed by some `B p`.
* `StringNet.comp_noncommProd_eq_noncommProd_comp`: a linear map that intertwines the `B p`
  with endomorphisms `B' p` of another module intertwines the products.
* `StringNet.bijective_comp_subtype_of_comp_eq`: a surjective linear map `q` from `Q` that does
  not distinguish `x` from `B p x`, and whose kernel is killed by the product, restricts to a
  bijection from the common fixed space.
* `StringNet.bijective_mkQ_comp_subtype`: if a submodule `K` is spanned by vectors each of which
  is killed by some `B p`, and contains all the `x - B p x`, then the common fixed space maps
  isomorphically onto the quotient `Q ⧸ K`.

The last statement is the passage from the string-net space of a punctured surface to that of
the closed surface: `K` is spanned by the differences between a loop around a puncture and its
dimension, and the string-net space of the closed surface is the space of ground states.
-/

namespace StringNet

variable {k : Type*} [CommRing k] {Q : Type*} [AddCommGroup Q] [Module k Q]
  {V : Type*} [DecidableEq V] (B : V → Module.End k Q)

/-- The product of pairwise commuting idempotent endomorphisms is idempotent. -/
theorem isIdempotentElem_noncommProd (hB : ∀ p, IsIdempotentElem (B p)) (s : Finset V)
    (hcomm : (s : Set V).Pairwise fun p q => Commute (B p) (B q)) :
    IsIdempotentElem (s.noncommProd B hcomm) := by
  induction s using Finset.induction_on with
  | empty => simp [IsIdempotentElem]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hs : (s : Set V).Pairwise fun p q => Commute (B p) (B q) :=
      hcomm.mono fun p hp => by simpa using Or.inr hp
    have hc : Commute (B a) (s.noncommProd B hs) :=
      Finset.noncommProd_commute _ _ _ _ fun q hq =>
        hcomm.of_refl (by simp) (by simpa using Or.inr hq)
    exact (hB a).mul_of_commute hc (ih hs)

/-- The product of pairwise commuting idempotent endomorphisms fixes a vector if and only if
every factor fixes it. -/
theorem noncommProd_apply_eq_self_iff (hB : ∀ p, IsIdempotentElem (B p)) (s : Finset V)
    (hcomm : (s : Set V).Pairwise fun p q => Commute (B p) (B q)) (x : Q) :
    s.noncommProd B hcomm x = x ↔ ∀ p ∈ s, B p x = x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : (s : Set V).Pairwise fun p q => Commute (B p) (B q) :=
      hcomm.mono fun p hp => by simpa using Or.inr hp
    have hc : Commute (B a) (s.noncommProd B hs) :=
      Finset.noncommProd_commute _ _ _ _ fun q hq =>
        hcomm.of_refl (by simp) (by simpa using Or.inr hq)
    have hP := isIdempotentElem_noncommProd B hB s hs
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.forall_mem_insert, ← ih hs]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : B a (s.noncommProd B hs x) = x := h
      have h1 : (B a * B a) (s.noncommProd B hs x) = B a (s.noncommProd B hs x) := by
        rw [(hB a).eq]
      rw [Module.End.mul_apply, h'] at h1
      have hPP : s.noncommProd B hs (s.noncommProd B hs x) = s.noncommProd B hs x :=
        congrArg (fun f : Module.End k Q => f x) hP.eq
      have hPB : s.noncommProd B hs (B a (s.noncommProd B hs x)) =
          B a (s.noncommProd B hs (s.noncommProd B hs x)) :=
        congrArg (fun f : Module.End k Q => f (s.noncommProd B hs x)) hc.eq.symm
      rw [h', hPP, h'] at hPB
      exact ⟨h1, hPB⟩
    · rw [Module.End.mul_apply, h.2, h.1]

/-- The range of the product of pairwise commuting idempotent endomorphisms, indexed by a finite
type, is the space of the vectors fixed by all of them. -/
theorem range_noncommProd [Fintype V] (hB : ∀ p, IsIdempotentElem (B p))
    (hcomm : Pairwise fun p q => Commute (B p) (B q)) :
    LinearMap.range (Finset.univ.noncommProd B (hcomm.set_pairwise _)) =
      ⨅ p, LinearMap.ker (B p - 1) := by
  ext x
  have hP := isIdempotentElem_noncommProd B hB Finset.univ (hcomm.set_pairwise _)
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero]
  rw [← (noncommProd_apply_eq_self_iff B hB Finset.univ (hcomm.set_pairwise _) x).trans
    ⟨fun h p => h p (Finset.mem_univ p), fun h p _ => h p⟩]
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  rw [← Module.End.mul_apply, hP.eq]

/-- The difference between a vector and its image under a product of endomorphisms lies in
every submodule that contains the differences between every vector and its image under each
factor. -/
theorem sub_noncommProd_apply_mem (K : Submodule k Q) (s : Finset V)
    (hcomm : (s : Set V).Pairwise fun p q => Commute (B p) (B q))
    (hK : ∀ p ∈ s, ∀ x, x - B p x ∈ K) (x : Q) : x - s.noncommProd B hcomm x ∈ K := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : (s : Set V).Pairwise fun p q => Commute (B p) (B q) :=
      hcomm.mono fun p hp => by simpa using Or.inr hp
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Module.End.mul_apply]
    have h1 := ih hs fun p hp => hK p (Finset.mem_insert_of_mem hp)
    have h2 := hK a (Finset.mem_insert_self a s) (s.noncommProd B hs x)
    rw [← sub_add_sub_cancel x (s.noncommProd B hs x)]
    exact K.add_mem h1 h2

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- **The common fixed space of commuting idempotents as a quotient.**  Let `B p` be pairwise
commuting idempotent endomorphisms of `Q`, indexed by a finite type, and let `q` be a surjective
linear map from `Q` that does not distinguish `x` from `B p x` and whose kernel is killed by the
product of the `B p`.  Then `q` restricts to a bijection from the space of the vectors fixed by
every `B p`. -/
theorem bijective_comp_subtype_of_comp_eq [Fintype V] (hB : ∀ p, IsIdempotentElem (B p))
    (hcomm : Pairwise fun p q => Commute (B p) (B q)) (q : Q →ₗ[k] W)
    (hq : Function.Surjective q) (hqB : ∀ p, q ∘ₗ B p = q)
    (hker : LinearMap.ker q ≤
      LinearMap.ker (Finset.univ.noncommProd B (hcomm.set_pairwise _))) :
    Function.Bijective (q ∘ₗ (⨅ p, LinearMap.ker (B p - 1)).subtype) := by
  have hcomm' : ((Finset.univ : Finset V) : Set V).Pairwise fun p q => Commute (B p) (B q) :=
    (hcomm.set_pairwise _)
  have hsub : ∀ x : Q, x - Finset.univ.noncommProd B hcomm' x ∈ LinearMap.ker q := fun x =>
    sub_noncommProd_apply_mem B _ Finset.univ hcomm'
      (fun p _ x => by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hqB, sub_self]) x
  have hrange := range_noncommProd B hB hcomm
  have hP := isIdempotentElem_noncommProd B hB Finset.univ hcomm'
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h
    obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (Finset.univ.noncommProd B hcomm') := by
      rw [hrange]
      exact hx
    have h0 : Finset.univ.noncommProd B hcomm' (Finset.univ.noncommProd B hcomm' y) = 0 :=
      hker h
    rw [← Module.End.mul_apply, hP.eq] at h0
    exact Subtype.ext h0
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    have hPx : Finset.univ.noncommProd B hcomm' x ∈ ⨅ p, LinearMap.ker (B p - 1) := by
      rw [← hrange]
      exact ⟨x, rfl⟩
    refine ⟨⟨Finset.univ.noncommProd B hcomm' x, hPx⟩, ?_⟩
    have h := hsub x
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm

/-- The product of the endomorphisms `B p` kills the span of a set of vectors each of which is
killed by some `B p`. -/
theorem span_le_ker_noncommProd [Fintype V]
    (hcomm : Pairwise fun p q => Commute (B p) (B q)) (gen : Set Q)
    (hgen : ∀ g ∈ gen, ∃ p, B p g = 0) :
    Submodule.span k gen ≤
      LinearMap.ker (Finset.univ.noncommProd B (hcomm.set_pairwise _)) := by
  refine Submodule.span_le.2 fun g hg => ?_
  obtain ⟨p, hp⟩ := hgen g hg
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ p) B,
    Module.End.mul_apply, hp, map_zero]

/-- A linear map that intertwines each of the endomorphisms `B p` with an endomorphism `B' p`
of another module intertwines their products. -/
theorem comp_noncommProd_eq_noncommProd_comp {Q' : Type*} [AddCommGroup Q'] [Module k Q']
    (B' : V → Module.End k Q') (τ : Q →ₗ[k] Q') (s : Finset V)
    (hcomm : (s : Set V).Pairwise fun p q => Commute (B p) (B q))
    (hcomm' : (s : Set V).Pairwise fun p q => Commute (B' p) (B' q))
    (h : ∀ p ∈ s, τ ∘ₗ B p = B' p ∘ₗ τ) :
    τ ∘ₗ s.noncommProd B hcomm = s.noncommProd B' hcomm' ∘ₗ τ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.noncommProd_empty]
    rfl
  | insert a s ha ih =>
    have hs : (s : Set V).Pairwise fun p q => Commute (B p) (B q) :=
      hcomm.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hs' : (s : Set V).Pairwise fun p q => Commute (B' p) (B' q) :=
      hcomm'.mono (Finset.coe_subset.2 (Finset.subset_insert a s))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h a (Finset.mem_insert_self a s),
      LinearMap.comp_assoc, ih hs hs' fun p hp => h p (Finset.mem_insert_of_mem hp),
      LinearMap.comp_assoc]

/-- **The common fixed space of commuting idempotents as a quotient by a span.**  Let `B p` be
pairwise commuting idempotent endomorphisms of `Q`, indexed by a finite type, and let `K` be the
submodule spanned by a set of vectors each of which is killed by some `B p`.  If `K` contains
`x - B p x` for all `p` and `x`, then the quotient map `Q → Q ⧸ K` restricts to a bijection from
the space of the vectors fixed by every `B p`. -/
theorem bijective_mkQ_comp_subtype [Fintype V] (hB : ∀ p, IsIdempotentElem (B p))
    (hcomm : Pairwise fun p q => Commute (B p) (B q)) (gen : Set Q)
    (hgen : ∀ g ∈ gen, ∃ p, B p g = 0)
    (hK : ∀ p x, x - B p x ∈ Submodule.span k gen) :
    Function.Bijective ((Submodule.span k gen).mkQ ∘ₗ
      (⨅ p, LinearMap.ker (B p - 1)).subtype) := by
  refine bijective_comp_subtype_of_comp_eq B hB hcomm _ (Submodule.mkQ_surjective _)
    (fun p => ?_) ?_
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, eq_comm, ← sub_eq_zero,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    exact hK p x
  · rw [Submodule.ker_mkQ]
    exact span_le_ker_noncommProd B hcomm gen hgen

end StringNet
