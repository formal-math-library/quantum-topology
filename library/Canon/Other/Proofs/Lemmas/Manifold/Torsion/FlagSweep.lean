import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantFamily
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagCount

/-!
# The difference of invariants as sweeps of the flags

Let faces be read in space by points and their flags by further points, joined to those of their
first and last faces by edges. If a field and a second one are joined to fields with equal degrees
on Seifert chains, and the chains of indices change by the signed edges, then the difference of
their invariants is minus the signed sweeps from the last faces, plus those from the first faces,
minus twice the sweep of the chain of indices. The signed edges turn the chain of the indices of
the faces into one of the indices of the flags.

## Main results

* `Canon.EndingFlag.fieldInvariant_sub_eq_flagSweep`
* `Canon.EndingFlag.singularBoundary_add_sum_last`,
  `Canon.EndingFlag.singularBoundary_add_sum_first`
-/

noncomputable section

open Finset

namespace Canon.EndingFlag

open FieldDegree

open scoped Classical

variable {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} {q : ι → Prop} {m : ℕ}

/-- The difference of the invariants of two fields, on chains where fields joined to them have
equal degrees, is the sum over the flags of the sweeps of their edges less twice the sweep of the
chain of indices. -/
theorem fieldInvariant_sub_eq_flagSweep [DecidablePred q] {N : ℕ} {P : Type*}
    (W : P → P → Fin N → ℤ) (pt : ι → P)
    (b : EndingFlag lt q m → P) {g g' x x' : (EuclideanSpace ℝ (Fin 3)) →
        (EuclideanSpace ℝ (Fin 3))} {S cb : Fin N → singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    {ξ : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
        (e e' : EndingFlag lt q m → SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ i, fieldInvariant x (S i) (cb i) (ξ + ∑ f, (-1 : ℤ) ^ f.deg • (e f).toChain) =
      fieldInvariant g (S i) (cb i) ξ)
    (h' : ∀ i, fieldInvariant x' (S i) (cb i)
        (-ξ + ∑ f : {f : EndingFlag lt q m // q f.first}, (-1 : ℤ) ^ f.1.deg • (e' f.1).toChain) =
      fieldInvariant g' (S i) (cb i) (-ξ))
    (hdeg : ∀ i, sphereDegree (fieldPush x 2 (S i) - cb i) =
      sphereDegree (fieldPush x' 2 (S i) - cb i))
    (hW : ∀ i f, sweepDegree (S i) (e f).toChain = W (pt f.last) (b f) i)
    (hW' : ∀ i f, q f.first → sweepDegree (S i) (e' f).toChain = W (pt f.first) (b f) i) :
    (fun i => fieldInvariant g (S i) (cb i) ξ - fieldInvariant g' (S i) (cb i) (-ξ)) =
      (-(∑ f : EndingFlag lt q m, (-1 : ℤ) ^ f.deg • W (pt f.last) (b f)) +
        ∑ f : {f : EndingFlag lt q m // q f.first}, (-1 : ℤ) ^ f.1.deg • W (pt f.1.first) (b f.1)) +
        (-2 : ℤ) • fun i => sweepDegree (S i) ξ := by
  funext i
  rw [FieldDegree.fieldInvariant_sub_eq_sweepDegree (h i) (h' i) (hdeg i)]
  have h1 : ∀ f : {f : EndingFlag lt q m // q f.first},
      sweepDegree (S i) ((-1 : ℤ) ^ f.1.deg • (e' f.1).toChain) =
        (-1 : ℤ) ^ f.1.deg * W (pt f.1.first) (b f.1) i := fun f => by
    rw [map_zsmul, hW' i f.1 f.2, smul_eq_mul]
  simp only [map_sum, h1, map_zsmul, hW, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

variable {X : Type*} [AddCommGroup X] {c : ι → ℤ}

/-- Signed sums over a set of flags of the differences of values at a flag and at one of its faces,
added to the signed values at the faces, leave the values at the flags, when the flags at each
face count to the coefficient of its value. -/
theorem sum_add_sum_sub_eq [DecidablePred q] {F : Type*} [Fintype F] (s : F → ℤ) (face : F → ι)
    (hface : ∀ f, q (face f)) (hc : ∀ r, q r → ∑ f ∈ univ.filter (face · = r), s f = c r)
    (u : F → X) (v : ι → X) :
    (∑ r ∈ univ.filter q, c r • v r) + ∑ f, s f • (u f - v (face f)) = ∑ f, s f • u f := by
  have h : ∑ f, s f • v (face f) = ∑ r ∈ univ.filter q, c r • v r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := face) (t := univ.filter q)
      fun f _ => mem_filter.2 ⟨mem_univ _, hface f⟩]
    refine sum_congr rfl fun r hr => ?_
    rw [← hc r (mem_filter.1 hr).2, Finset.sum_smul]
    exact sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2]
  simp only [zsmul_sub, sum_sub_distrib, h]
  abel

/-- The signed edges from the last faces turn a chain of the indices of the faces into one of the
indices of all flags, when the flags ending at each face count to its index. -/
theorem singularBoundary_add_sum_last [DecidablePred q]
    {ξ : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    {c : ι → ℤ} (v : ι → (EuclideanSpace ℝ (Fin 3)))
    (u : EndingFlag lt q m → (EuclideanSpace ℝ (Fin 3)))
    (hξ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 ξ = ∑ r ∈ univ.filter q, c r • pointChain
        (v r))
    (hc : ∀ r, q r → ∑ f ∈ univ.filter (fun f : EndingFlag lt q m => f.last = r),
      (-1 : ℤ) ^ f.deg = c r)
    (e : EndingFlag lt q m → singularChains (EuclideanSpace ℝ (Fin 3)) 1)
    (he : ∀ f, singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (e f) = pointChain (u f) - pointChain
        (v f.last)) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (ξ + ∑ f, (-1 : ℤ) ^ f.deg • e f) =
      ∑ f : EndingFlag lt q m, (-1 : ℤ) ^ f.deg • pointChain (u f) := by
  simp only [map_add, map_sum, map_zsmul, hξ, he]
  exact sum_add_sum_sub_eq (fun f : EndingFlag lt q m => (-1 : ℤ) ^ f.deg) last mem_last hc
    (fun f => pointChain (u f)) fun r => pointChain (v r)

/-- The signed edges from the first faces turn minus a chain of the indices of the faces into one
of the indices of the flags that start in the set, when the flags starting at each face count to
minus its index. -/
theorem singularBoundary_add_sum_first [DecidablePred q]
    {ξ : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    {c : ι → ℤ} (v : ι → (EuclideanSpace ℝ (Fin 3)))
    (u : EndingFlag lt q m → (EuclideanSpace ℝ (Fin 3)))
    (hξ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 ξ = ∑ r ∈ univ.filter q, c r • pointChain
        (v r))
    (hc : ∀ r, q r → ∑ f ∈ univ.filter (fun f : EndingFlag lt q m => f.first = r),
      (-1 : ℤ) ^ f.deg = -c r)
    (e : EndingFlag lt q m → singularChains (EuclideanSpace ℝ (Fin 3)) 1)
    (he : ∀ f, q f.first →
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (e f) = pointChain (u f) - pointChain
          (v f.first)) :
    singularBoundary (EuclideanSpace ℝ (Fin 3)) 0
        (-ξ + ∑ f : {f : EndingFlag lt q m // q f.first}, (-1 : ℤ) ^ f.1.deg • e f.1) =
      ∑ f : {f : EndingFlag lt q m // q f.first}, (-1 : ℤ) ^ f.1.deg • pointChain (u f.1) := by
  have he' : ∀ f : {f : EndingFlag lt q m // q f.first},
      singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (e f.1) = pointChain (u f.1) - pointChain
          (v f.1.first) :=
    fun f => he f.1 f.2
  simp only [map_add, map_neg, map_sum, map_zsmul, hξ, he', ← sum_neg_distrib]
  rw [sum_congr (s₁ := univ.filter q) rfl fun r _ => (neg_zsmul (pointChain (v r)) (c r)).symm]
  exact sum_add_sum_sub_eq (q := q) (c := fun r => -c r)
    (fun f : {f : EndingFlag lt q m // q f.first} => (-1 : ℤ) ^ f.1.deg) (fun f => f.1.first)
    (fun f => f.2) (fun r hr => by
      rw [← hc r hr]
      exact sum_bij (fun f _ => f.1)
        (fun f hf => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2⟩)
        (fun f _ f' _ h => Subtype.ext h)
        (fun f hf => ⟨⟨f, (mem_filter.1 hf).2.symm ▸ hr⟩,
          mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2⟩, rfl⟩)
        fun f _ => rfl)
    (fun f => pointChain (u f.1)) fun r => pointChain (v r)

end Canon.EndingFlag

end
