import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantPull
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpanningIndependence

/-!
# Families of fields and spanning chains that cross their zeros

A family of fields on a manifold, read in the complement of a link, that is the fixed collar field
near the link and vanishes only in compact parts of regions keeps the invariant when the chain of
the indices is changed within those parts. As the invariant does not depend on the spanning chain,
this holds for every spanning chain off the ends of the edges of the chains of indices, also where
it crosses the parts.

## Main results

* `Canon.Link.IsOpenTubeFamily.fieldInvariant_eq_of_family`
* `Canon.FieldDegree.fieldInvariant_sub_eq_sweepDegree`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

namespace FieldDegree

/-- Two fields with equal degrees on a spanning chain, joined to a field and a second one, have
there a difference of invariants made of sweeps. -/
theorem fieldInvariant_sub_eq_sweepDegree {g g' x x' : (EuclideanSpace ℝ (Fin 3)) →
    (EuclideanSpace ℝ (Fin 3))} {S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    {ξ ζ ζ' : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (h : fieldInvariant x S cb (ξ + ζ) = fieldInvariant g S cb ξ)
    (h' : fieldInvariant x' S cb (-ξ + ζ') = fieldInvariant g' S cb (-ξ))
    (hdeg : sphereDegree (fieldPush x 2 S - cb) = sphereDegree (fieldPush x' 2 S - cb)) :
    fieldInvariant g S cb ξ - fieldInvariant g' S cb (-ξ) =
      -2 * sweepDegree S ξ - sweepDegree S ζ + sweepDegree S ζ' := by
  rw [← h, ← h']
  simp only [fieldInvariant, map_add, map_neg, hdeg]
  ring

end FieldDegree

namespace Link.IsOpenTubeFamily

open FieldDegree

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {M : Type}
    [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A family that is the collar field near the link and vanishes only in the given parts keeps the
invariant on every spanning chain off a finite set holding its zeros at both ends and the ends of
the edges, for chains of the indices that differ within the parts. -/
theorem fieldInvariant_eq_of_family [T2Space M] (hτ : L.IsOpenTubeFamily τ)
    (hs : ∀ i, tubeSign (τ i) ≠ 0) {f : (EuclideanSpace ℝ (Fin 3)) → M}
    (hf : ∀ x ∈ L.complement, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hinj : InjOn f L.complement) {ι : Type*} (I : Finset ι) {U A : ι → Set M}
    (hU : ∀ s ∈ I, IsOpen (U s) ∧ ContractibleSpace (U s) ∧ U s ⊆ f '' L.complement ∧
      IsCompact (A s) ∧ A s ⊆ U s ∧ ∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p})))
    (hdis : (I : Set ι).PairwiseDisjoint U) {F : ℝ → ∀ q : M, TangentSpace (𝓡 3) q}
    (hF : ContinuousOn (fun z : ℝ × M => (⟨z.2, F z.1 z.2⟩ : TangentBundle (𝓡 3) M))
      (Icc (0 : ℝ) 1 ×ˢ (f '' L.complement)))
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ L.complement, F t (f x) = 0 → ∃ s ∈ I, f x ∈ A s)
    (hT : ∀ x ∈ thinCollar τ (1 / 4), ∀ s ∈ I, f x ∉ A s)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ thinCollar τ (1 / 4), F t (f x) = F 0 (f x))
    (hcol : EqOn (pullVector f (F 0)) (collarField τ) (thinCollar τ (1 / 4)))
    {P₀ P₁ Q : Finset (EuclideanSpace ℝ (Fin 3))} (hP₀ : IsSingularField L.complement
        (pullVector f (F 0)) P₀)
    (hP₁ : IsSingularField L.complement (pullVector f (F 1)) P₁) (hP₀Q : P₀ ⊆ Q) (hP₁Q : P₁ ⊆ Q)
    (hQ : ∀ p ∈ Q, ∃ s ∈ I, f p ∈ A s) {S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : S ∈ chainsWithin (L.complement \ ↑Q) 2)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin (thinCollar τ (1 / 4)) 1)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (collarField τ) 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S))
    {η ζ : singularChains (EuclideanSpace ℝ (Fin 3)) 1}
    (hη : η ∈ chainsOf fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => e
        (stdSimplex.vertex 0) ∈ Q ∧
      e (stdSimplex.vertex 1) ∈ Q ∧ ∀ t, e t ∉ thinCollar τ (1 / 4))
    (hζ : ζ ∈ chainsOf fun e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1 => e
        (stdSimplex.vertex 0) ∈ Q ∧
      e (stdSimplex.vertex 1) ∈ Q ∧ ∀ t, ∃ s ∈ I, e t ∈ L.complement ∧ f (e t) ∈ A s)
    (hη₀ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 η =
      ∑ p ∈ P₀, fieldIndex (pullVector f (F 0)) p • pointChain p)
    (hζ₁ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 0 (η + ζ) =
      ∑ p ∈ P₁, fieldIndex (pullVector f (F 1)) p • pointChain p) :
    fieldInvariant (pullVector f (F 1)) S cb (η + ζ) =
      fieldInvariant (pullVector f (F 0)) S cb η := by
  set K := thinCollar τ (1 / 4)
  have hK : ∀ x ∈ L.complement ∩ K, ∀ s ∈ I, f x ∉ A s := fun x hx => hT x hx.2
  have hb₀ : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb =
      fieldPush (pullVector f (F 0)) 1 (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S) :=
    hb.trans (fieldPush_congr hcol hSK).symm
  have hcol₁ : EqOn (pullVector f (F 1)) (collarField τ) K := fun x hx => by
    rw [← hcol hx]
    simp only [pullVector, hfix 1 (right_mem_Icc.2 zero_le_one) x hx]
  have hSZ : S ∈ chainsWithin L.complement 2 := chainsWithin_mono sdiff_subset hS
  obtain ⟨S', hS', hS'b, heq⟩ := exists_spanning_fieldInvariant_pullVector_eq hf
    L.isCompact_image.isClosed.isOpen_compl hinj I hU hdis hF hzero (T := K) hK
    (fun t ht x hx => hfix t ht x hx.2) hSZ
    (chainsWithin_mono (subset_inter hτ.thinCollar_subset_complement subset_rfl) hSK)
  have hsub : L.complement \ ⋃ s ∈ I, f ⁻¹' A s ⊆ L.complement \ ↑Q := fun x hx =>
    ⟨hx.1, fun hq => by
      obtain ⟨s, hs, h⟩ := hQ x hq
      exact hx.2 (mem_iUnion₂.2 ⟨s, hs, h⟩)⟩
  have hS'Q : S' ∈ chainsWithin (L.complement \ ↑Q) 2 := chainsWithin_mono hsub hS'
  have hedge : ∀ e : SingularSimplex (EuclideanSpace ℝ (Fin 3)) 1, e (stdSimplex.vertex 0) ∈ Q →
      e (stdSimplex.vertex 1) ∈ Q → (∀ t, e t ∉ K) →
      IsSweepEdge (L.complement \ ↑Q) K e := fun e h0 h1 hK' =>
    ⟨fun h => h.2 h0, fun h => h.2 h1, hK'⟩
  have hη' : η ∈ chainsOf (IsSweepEdge (L.complement \ ↑Q) K) :=
    chainsOf_le (fun e he => toChain_mem_chainsOf (hedge e he.1 he.2.1 he.2.2)) hη
  have hζ' : ζ ∈ chainsOf (IsSweepEdge (L.complement \ ↑Q) K) := by
    refine chainsOf_le (fun e he => toChain_mem_chainsOf (hedge e he.1 he.2.1 fun t ht => ?_)) hζ
    obtain ⟨s, hs, -, hA⟩ := he.2.2 t
    exact hT _ ht s hs hA
  have hKQ : ∀ P ⊆ Q, Disjoint K (↑P : Set (EuclideanSpace ℝ (Fin 3))) := fun P hPQ =>
      Set.disjoint_left.2 fun x hx hP => by
    obtain ⟨s, hs, h⟩ := hQ x (hPQ hP)
    exact hT x hx s hs h
  rw [hτ.fieldInvariant_eq_of_collarField hs hP₀ (by norm_num) le_rfl hcol (hKQ P₀ hP₀Q)
      (sdiff_subset_sdiff_right (Finset.coe_subset.2 hP₀Q)) hS hS'Q hS'b hSK hcb hb₀ hη' hη₀,
    hτ.fieldInvariant_eq_of_collarField hs hP₁ (by norm_num) le_rfl hcol₁ (hKQ P₁ hP₁Q)
      (sdiff_subset_sdiff_right (Finset.coe_subset.2 hP₁Q)) hS hS'Q hS'b hSK hcb
      (hb.trans (fieldPush_congr hcol₁ hSK).symm) (add_mem hη' hζ') hζ₁]
  refine heq cb hcb hb₀ η (η + ζ) ?_
  rw [add_sub_cancel_left]
  refine chainsOf_le (fun e he => toChain_mem_chainsOf fun t => ?_) hζ
  obtain ⟨s, hs, hz, hA⟩ := he.2.2 t
  exact ⟨s, hs, hz, hA⟩

end Link.IsOpenTubeFamily

end Canon

end
