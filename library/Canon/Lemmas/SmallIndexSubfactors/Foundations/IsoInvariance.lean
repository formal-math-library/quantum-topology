import Canon.Lemmas.Subfactor.ProjectionGraph
import Canon.Lemmas.Subfactor.Gap.Lattice
import Canon.Lemmas.Subfactor.Gap.Dual

/-!
# Invariance of the weighted principal graph under isomorphism

An injective map that carries one increasing sequence of algebras with projections onto another
gives a bijection of the vertices of the graphs of new projections that keeps depths and edges
and sends a class to the class of the images of its members. So isomorphic λ-lattices have the
same weighted graded principal graph.

## Main results

* `SmallIndexSubfactors.exists_projectionVertex_equiv`: the bijection of vertices.
* `SmallIndexSubfactors.exists_wgraph_equiv`: weighted principal graphs of isomorphic lattices.
-/

open LambdaLattice (IsMinimalProjection ProjectionEquiv)
open Module Subfactor

namespace SmallIndexSubfactors

universe u v

section Map

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {C : Type v} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-- An injective map carrying one sequence of algebras with projections onto another gives a
bijection of the vertices of the two graphs of new projections that keeps depth, base and edges,
and under which the image of a representative is equivalent to the representative. -/
theorem exists_projectionVertex_equiv (φ : B →⋆ₐ[ℂ] C) (hφ : Function.Injective φ)
    {A : ℕ → StarSubalgebra ℂ B} {A' : ℕ → StarSubalgebra ℂ C} {e : ℕ → B} {e' : ℕ → C}
    (hA : ∀ k, (A k).map φ = A' k) (he : ∀ k, φ (e k) = e' k) (hmono : Monotone A')
    (h : IsMinimalProjection (A 0) 1 ∧ (1 : B) ∉ projectionIdeal A e 0)
    (h' : IsMinimalProjection (A' 0) 1 ∧ (1 : C) ∉ projectionIdeal A' e' 0) :
    ∃ σ : ProjectionVertex A e ≃ ProjectionVertex A' e',
      σ (projectionGraph A e h).base = (projectionGraph A' e' h').base ∧
        ∀ v, (σ v).1 = v.1 ∧ ProjectionEquiv (A' v.1) (φ v.2.out.1) (σ v).2.out.1 ∧
          ∀ w, (projectionGraph A' e' h').adj (σ v) (σ w) = (projectionGraph A e h).adj v w := by
  obtain rfl : A' = fun k => (A k).map φ := funext fun k => (hA k).symm
  have hI : ∀ k (p : B),
      φ p ∈ projectionIdeal (fun k => (A k).map φ) e' k ↔ p ∈ projectionIdeal A e k := fun k p => by
    rw [← map_projectionIdeal φ hA he k]
    exact Function.Injective.mem_set_image (f := φ) hφ
  let f : ∀ k, {p : B // IsMinimalProjection (A k) p ∧ p ∉ projectionIdeal A e k} →
      {p : C // IsMinimalProjection ((A k).map φ) p ∧
        p ∉ projectionIdeal (fun k => (A k).map φ) e' k} := fun k p =>
    ⟨φ p.1, (isMinimalProjection_map_subalgebra_iff φ hφ p.2.1.1).2 p.2.1,
      fun hm => p.2.2 ((hI k p.1).1 hm)⟩
  let F : ProjectionVertex A e → ProjectionVertex (fun k => (A k).map φ) e' := fun v =>
    ⟨v.1, Quot.map (f v.1)
      (fun _ _ hab => (projectionEquiv_map_subalgebra_iff φ hφ).2 hab) v.2⟩
  have hinj : Function.Injective F := by
    rintro ⟨k, a⟩ ⟨l, b⟩ hab
    obtain rfl : k = l := congrArg Sigma.fst hab
    induction a using Quot.ind with | mk a => ?_
    induction b using Quot.ind with | mk b => ?_
    have h1 : Quot.mk _ (f k a) = Quot.mk _ (f k b) := eq_of_heq (Sigma.mk.inj_iff.1 hab).2
    have h2 : ProjectionEquiv ((A k).map φ) (f k a).1 (f k b).1 := by
      have ha := projectionEquiv_quot_out (fun k => (A k).map φ) e' k (f k a)
      rw [h1] at ha
      exact ha.symm.trans (f k a).2.1.2.1.isIdempotentElem (f k b).2.1.2.1.isIdempotentElem
        (projectionEquiv_quot_out (fun k => (A k).map φ) e' k (f k b))
    exact congrArg (Sigma.mk k) (Quot.sound ((projectionEquiv_map_subalgebra_iff φ hφ).1 h2))
  have hsurj : Function.Surjective F := by
    rintro ⟨k, b⟩
    induction b using Quot.ind with | mk b => ?_
    obtain ⟨b, hb, hb'⟩ := b
    have hmem : b ∈ (A k).map φ := hb.1
    obtain ⟨a, ha, rfl⟩ := StarSubalgebra.mem_map.1 hmem
    exact ⟨⟨k, Quot.mk _ ⟨a, (isMinimalProjection_map_subalgebra_iff φ hφ ha).1 hb,
      fun hm => hb' ((hI k a).2 hm)⟩⟩, rfl⟩
  have hout : ∀ v : ProjectionVertex A e,
      ProjectionEquiv ((A v.1).map φ) (φ v.2.out.1) (F v).2.out.1 := by
    rintro ⟨k, a⟩
    have hq : (F ⟨k, a⟩).2 = Quot.mk _ (f k a.out) := by
      change Quot.map (f k) (fun a b hab => (projectionEquiv_map_subalgebra_iff φ hφ).2 hab) a = _
      conv_lhs => rw [← Quot.out_eq a]
      rfl
    rw [hq]
    exact (projectionEquiv_quot_out (fun k => (A k).map φ) e' k (f k a.out)).symm
  have hcount : ∀ v w : ProjectionVertex A e, v.1 ≤ w.1 →
      finrank ℂ (projectionCorner A w.1 v.2.out.1 w.2.out.1) =
        finrank ℂ (projectionCorner (fun k => (A k).map φ) w.1 (F v).2.out.1 (F w).2.out.1) :=
    fun v w hvw => by
      rw [← finrank_projectionCorner_congr hmono hvw (v.2.out.2.1.2.1.isIdempotentElem.map φ)
        (F v).2.out.2.1.2.1.isIdempotentElem (w.2.out.2.1.2.1.isIdempotentElem.map φ)
        (F w).2.out.2.1.2.1.isIdempotentElem (hout v) (hout w), ← map_projectionCorner φ hA]
      exact (Submodule.equivMapOfInjective _ hφ _).finrank_eq
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, ?_, fun v => ⟨rfl, hout v, fun w => ?_⟩⟩
  · exact congrArg (Sigma.mk 0) (Quot.sound ⟨1, one_mem _, by simp [f], by simp⟩)
  · change (if w.1 = v.1 + 1 then finrank ℂ (projectionCorner (fun k => (A k).map φ) w.1 _ _)
      else if v.1 = w.1 + 1 then finrank ℂ (projectionCorner (fun k => (A k).map φ) v.1 _ _)
      else 0) =
      if w.1 = v.1 + 1 then finrank ℂ (projectionCorner A w.1 v.2.out.1 w.2.out.1)
      else if v.1 = w.1 + 1 then finrank ℂ (projectionCorner A v.1 w.2.out.1 v.2.out.1) else 0
    by_cases h1 : w.1 = v.1 + 1
    · rw [if_pos h1, if_pos h1, hcount v w (by omega)]
      rfl
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : v.1 = w.1 + 1
      · rw [if_pos h2, if_pos h2, hcount w v (by omega)]
        rfl
      · rw [if_neg h2, if_neg h2]

end Map

section Lattice

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {𝔅 : Type v} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- An isomorphism of λ-lattices gives a bijection of the vertices of the principal graphs that
keeps the base, the depths, the numbers of edges and the trace weights and sends a class to the
class of the images of its members. -/
theorem exists_vertex_equiv_of_starAlgEquiv (φ : 𝔄 ≃⋆ₐ[ℂ] 𝔅)
    (hφ : ∀ i j x, x ∈ L.alg i j ↔ φ x ∈ L'.alg i j) (he : ∀ j, φ (L.e j) = L'.e j)
    (htr : ∀ x, L'.tr (φ x) = L.tr x) :
    ∃ σ : L.PrincipalVertex ≃ L'.PrincipalVertex, σ L.wgraph.base = L'.wgraph.base ∧
      ∀ v, L'.wgraph.depth (σ v) = L.wgraph.depth v ∧ L'.wgraph.wt (σ v) = L.wgraph.wt v ∧
        ProjectionEquiv (L'.alg 0 v.1) (φ v.2.out.1) (σ v).2.out.1 ∧
        ∀ w, L'.wgraph.adj (σ v) (σ w) = L.wgraph.adj v w := by
  have hd := LambdaLattice.Isomorphic.modulus_eq (L := L) (L' := L') ⟨φ, hφ, he, htr⟩
  have hA : ∀ k, (L.alg 0 k).map (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) = L'.alg 0 k := fun k => by
    ext y
    refine ⟨?_, fun hy => ⟨φ.symm y, (hφ 0 k _).2 (by simpa using hy), by simp⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (hφ 0 k x).1 hx
  obtain ⟨σ, hbase, hσ⟩ := exists_projectionVertex_equiv (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) φ.injective
    hA (fun k => he k) (fun i j hij => L'.alg_mono 0 i 0 j le_rfl hij)
    L.isMinimalProjection_one L'.isMinimalProjection_one
  refine ⟨σ, hbase, fun v => ⟨(hσ v).1, ?_, (hσ v).2⟩⟩
  change L'.modulus ^ (σ v).1 * (L'.tr (σ v).2.out.1).re =
    L.modulus ^ v.1 * (L.tr v.2.out.1).re
  rw [show L'.modulus ^ (σ v).1 = L.modulus ^ v.1 by rw [(hσ v).1, hd]]
  exact congrArg (fun z : ℂ => L.modulus ^ v.1 * z.re)
    ((ProjectionEquiv.tr_eq L' (hσ v).2.1).symm.trans (htr _))

/-- Isomorphic λ-lattices have the same weighted principal graph: a bijection of the vertices
keeps the base, the depths, the numbers of edges and the trace weights. -/
theorem exists_wgraph_equiv (h : L.Isomorphic L') :
    ∃ σ : L.PrincipalVertex ≃ L'.PrincipalVertex, σ L.wgraph.base = L'.wgraph.base ∧
      ∀ v, L'.wgraph.depth (σ v) = L.wgraph.depth v ∧ L'.wgraph.wt (σ v) = L.wgraph.wt v ∧
        ∀ w, L'.wgraph.adj (σ v) (σ w) = L.wgraph.adj v w := by
  obtain ⟨φ, hφ, he, htr⟩ := h
  obtain ⟨σ, hbase, hσ⟩ := exists_vertex_equiv_of_starAlgEquiv φ hφ he htr
  exact ⟨σ, hbase, fun v => ⟨(hσ v).1, (hσ v).2.1, (hσ v).2.2.2⟩⟩

end Lattice

end SmallIndexSubfactors
