/-
The principal graphs of a planar algebra and of a λ-lattice with the same algebras.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape
import Canon.Lemmas.SmallIndexSubfactors.Duality.TwistedGraphs

/-!
# Principal graphs of planar algebras and of λ-lattices

A subfactor planar algebra and a λ-lattice have a principal graph each. When the algebras
`A 0 k` of the λ-lattice are the algebras `P (+, k)` of the planar algebra, with the same inclusions
and Jones projections, the two graphs are isomorphic.

## Main definitions

* `SharedLemmasB.LatticePrincipalGraph.IsRealization`: the algebras of a λ-lattice are those of a
  planar algebra.

## Main results

* `SharedLemmasB.LatticePrincipalGraph.exists_equiv_principalVertex`: the isomorphism of the graphs.
-/

open LambdaLattice Module PlanarEmbedding ShadedPlanar

universe u

namespace SharedLemmasB.LatticePrincipalGraph

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The algebras `P (+, k)` of a planar algebra are the algebras `A 0 k` of a λ-lattice: the linear
maps `φ k` are injective with these images and respect products, adjoints, inclusions and Jones
projections. -/
structure IsRealization (O : Operations P) (L : LambdaLattice 𝔄)
    (φ : ∀ k, P (false, k) →ₗ[ℂ] 𝔄) : Prop where
  injective : ∀ k, Function.Injective (φ k)
  mem_iff : ∀ k y, y ∈ L.alg 0 k ↔ ∃ x, φ k x = y
  map_mul : ∀ k x y, φ k (O.mul x y) = φ k x * φ k y
  map_star : ∀ k x, φ k (O.star x) = star (φ k x)
  map_incl : ∀ k x, φ (k + 1) (O.incl x) = φ k x
  map_jonesProjection : ∀ m, φ (m + 2) (O.jonesProjection m) = L.e (m + 1)

namespace IsRealization

variable {O : Operations P} {δ : ℝ} {L : LambdaLattice 𝔄} {φ : ∀ k, P (false, k) →ₗ[ℂ] 𝔄}
  (hφ : IsRealization O L φ)
include hφ

/-- The values lie in the algebras of the λ-lattice. -/
theorem mem {k : ℕ} (x : P (false, k)) : φ k x ∈ L.alg 0 k :=
  (hφ.mem_iff k _).2 ⟨x, rfl⟩

/-- The unit goes to the unit. -/
theorem map_unit (h : IsSubfactor O δ) (k : ℕ) : φ k (O.unit false k) = 1 := by
  obtain ⟨x, hx⟩ := (hφ.mem_iff k 1).1 (one_mem _)
  have e : O.mul x (O.unit false k) = x :=
    (boxEquiv h k).injective (by rw [boxEquiv_mul, boxEquiv_unit, mul_one])
  rw [← one_mul (φ k _), ← hx, ← hφ.map_mul, e]

/-- The minimal projections are the same. -/
theorem isMinimalProjection_iff (h : IsSubfactor O δ) {k : ℕ} (p : P (false, k)) :
    O.IsMinimalProjection p ↔ LambdaLattice.IsMinimalProjection (L.alg 0 k) (φ k p) := by
  have hp : IsStarProjection (boxEquiv h k p) ↔ IsStarProjection (φ k p) := by
    rw [← isProjection_iff h, Operations.IsProjection, isStarProjection_iff', ← hφ.map_star,
      ← hφ.map_mul, (hφ.injective k).eq_iff, (hφ.injective k).eq_iff, and_comm]
  rw [PlanarEmbedding.isMinimalProjection_iff h, IsMinimalProj, LambdaLattice.IsMinimalProjection,
    hp, and_iff_right (hφ.mem p), (boxEquiv h k).map_ne_zero_iff,
    ← map_ne_zero_iff (φ k) (hφ.injective k)]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H y hy => ?_, fun H y => ?_⟩)
  · obtain ⟨x, rfl⟩ := (hφ.mem_iff k y).1 hy
    obtain ⟨c, hc⟩ := H (boxEquiv h k x)
    rw [← boxEquiv_mul, ← boxEquiv_mul, ← map_smul, (boxEquiv h k).injective.eq_iff] at hc
    exact ⟨c, by rw [← hφ.map_mul, ← hφ.map_mul, hc, map_smul]⟩
  · obtain ⟨x, rfl⟩ := (boxEquiv h k).surjective y
    obtain ⟨c, hc⟩ := H _ (hφ.mem x)
    rw [← hφ.map_mul, ← hφ.map_mul, ← map_smul, (hφ.injective k).eq_iff] at hc
    exact ⟨c, by rw [← boxEquiv_mul, ← boxEquiv_mul, hc, map_smul]⟩

/-- The ideals of the last Jones projections are the same. -/
theorem map_basicIdeal (k : ℕ) : (O.basicIdeal k).map (φ k) = L.basicIdeal k := by
  match k with
  | 0 =>
    refine (Submodule.map_bot _).trans (Submodule.span_eq_bot.2 ?_).symm
    rintro _ ⟨x, -, y, -, rfl⟩
    rw [L.e_zero, mul_zero, zero_mul]
  | 1 => exact (Submodule.map_bot _).trans L.basicIdeal_zero_add_one.symm
  | m + 2 =>
    rw [Operations.basicIdeal, Submodule.map_span, LambdaLattice.basicIdeal]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨_, hφ.mem (O.incl x), _, hφ.mem (O.incl y), ?_⟩
      rw [hφ.map_mul, hφ.map_mul, hφ.map_jonesProjection]
      rfl
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      have he : star (L.e (m + 1)) = L.e (m + 1) :=
        (L.e_isStarProjection (m + 1) (by omega)).isSelfAdjoint.star_eq
      obtain ⟨a, ha, hax⟩ := L.exists_mem_mul_e_eq (i := 0) (j := m + 1) (by omega) hx
      obtain ⟨b, hb, hby⟩ := L.exists_mem_mul_e_eq (i := 0) (j := m + 1) (by omega) (star_mem hy)
      have hby' := congrArg star hby
      rw [star_mul, star_mul, he, star_star] at hby'
      obtain ⟨a, rfl⟩ := (hφ.mem_iff _ _).1 ha
      obtain ⟨b', hb'⟩ := (hφ.mem_iff _ _).1 (star_mem hb)
      refine Submodule.subset_span ⟨_, ⟨a, b', rfl⟩, ?_⟩
      rw [hφ.map_mul, hφ.map_mul, hφ.map_jonesProjection, hφ.map_incl, hφ.map_incl, hb', hax,
        mul_assoc, hby', ← mul_assoc]
      rfl

/-- Equivalence of projections is the same. -/
theorem mvNEquiv_iff {k : ℕ} (p q : P (false, k)) :
    O.MvNEquiv p q ↔ ProjectionEquiv (L.alg 0 k) (φ k p) (φ k q) := by
  constructor
  · rintro ⟨v, hp, hq⟩
    exact ⟨φ k v, hφ.mem v, by rw [← hφ.map_star, ← hφ.map_mul, hp],
      by rw [← hφ.map_star, ← hφ.map_mul, hq]⟩
  · rintro ⟨v, hv, hp, hq⟩
    obtain ⟨v, rfl⟩ := (hφ.mem_iff k v).1 hv
    rw [← hφ.map_star, ← hφ.map_mul] at hp hq
    exact ⟨v, hφ.injective k hp, hφ.injective k hq⟩

/-- The dimension that counts edges is that of a corner of the λ-lattice. -/
theorem edgeDim_eq {k : ℕ} (p : P (false, k)) (q : P (false, k + 1)) :
    O.edgeDim p q = finrank ℂ (L.corner (k + 1) (φ (k + 1) q) (φ k p)) := by
  rw [Operations.edgeDim,
    (Submodule.equivMapOfInjective (φ (k + 1)) (hφ.injective _) _).finrank_eq,
    Submodule.map_span]
  have e : φ (k + 1) '' {z | ∃ x, O.mul (O.mul q x) (O.incl p) = z} =
      (L.corner (k + 1) (φ (k + 1) q) (φ k p) : Set 𝔄) := by
    ext y
    rw [SetLike.mem_coe, L.mem_corner]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, hφ.mem x, by rw [hφ.map_mul, hφ.map_mul, hφ.map_incl]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ := (hφ.mem_iff _ _).1 hx
      exact ⟨_, ⟨x, rfl⟩, by rw [hφ.map_mul, hφ.map_mul, hφ.map_incl]⟩
  rw [e, Submodule.span_eq]

/-- **The principal graphs agree.** The principal graph of a subfactor planar algebra is isomorphic,
as a graph with a base vertex, to that of every λ-lattice with the same algebras. -/
theorem exists_equiv_principalVertex (h : IsSubfactor O δ) :
    ∃ e : O.GraphVertex ≃ L.PrincipalVertex,
      e (Operations.principalGraph h).2 = L.principalGraph.base ∧
        ∀ v w, L.principalGraph.adj (e v) (e w) = (Operations.principalGraph h).1.adj v w := by
  have hV : ∀ {k : ℕ} (p : P (false, k)), O.IsMinimalProjection p ∧ p ∉ O.basicIdeal k ↔
      LambdaLattice.IsMinimalProjection (L.alg 0 k) (φ k p) ∧ φ k p ∉ L.basicIdeal k :=
    fun {k} p => and_congr (hφ.isMinimalProjection_iff h p) (not_congr (by
      rw [← hφ.map_basicIdeal]
      exact (Function.Injective.mem_set_image (hφ.injective k)).symm))
  let E' : ∀ k, {p : P (false, k) // O.IsMinimalProjection p ∧ p ∉ O.basicIdeal k} ≃
      {p : 𝔄 // LambdaLattice.IsMinimalProjection (L.alg 0 k) p ∧ p ∉ L.basicIdeal k} := fun k =>
    Equiv.ofBijective (fun p => ⟨φ k p.1, (hV p.1).1 p.2⟩)
      ⟨fun p q e => Subtype.ext (hφ.injective k (congrArg Subtype.val e)), fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hφ.mem_iff k y).1 hy.1.1
        exact ⟨⟨x, (hV x).2 hy⟩, rfl⟩⟩
  let E : ∀ k, O.Vertex k ≃ Quot fun p q : {p : 𝔄 //
      LambdaLattice.IsMinimalProjection (L.alg 0 k) p ∧ p ∉ L.basicIdeal k} =>
        ProjectionEquiv (L.alg 0 k) p.1 q.1 :=
    fun k => Quot.congr (E' k) fun p q => hφ.mvNEquiv_iff p.1 q.1
  let e : O.GraphVertex ≃ L.PrincipalVertex := Equiv.sigmaCongrRight E
  have hout : ∀ k (a : O.Vertex k),
      ProjectionEquiv (L.alg 0 k) (φ k a.out.1) (E k a).out.1 := fun k a => by
    have ha : E k a = Quot.mk _ (E' k a.out) := congrArg (E k) (Quot.out_eq a).symm
    rw [ha]
    exact L.projectionEquiv_out k (E' k a.out)
  have hup : ∀ v w, w.1 = v.1 + 1 → L.principalGraph.adj (e v) (e w) = O.upEdges v w := by
    rintro ⟨n, a⟩ ⟨_, b⟩ rfl
    have ha := (E' n a.out).2.1.2.1
    have hb := (E' (n + 1) b.out).2.1.2.1
    have ha' := (E n a).out.2.1.2.1
    have hb' := (E (n + 1) b).out.2.1.2.1
    refine (L.adj_eq_finrank_corner (v := e ⟨n, a⟩) (w := e ⟨n + 1, b⟩) rfl rfl).trans ?_
    refine Eq.trans ?_ (dif_pos rfl).symm
    refine Eq.trans ?_ (hφ.edgeDim_eq _ _).symm
    exact (SmallIndexSubfactors.finrank_corner_congr ha ha' hb hb'
      (SmallIndexSubfactors.projectionEquiv_mono (L.alg_mono _ _ _ _ le_rfl (Nat.le_succ n))
        (hout n a)) (hout (n + 1) b)).symm.trans
      (L.finrank_corner_comm (n + 1) ha.isSelfAdjoint.star_eq hb.isSelfAdjoint.star_eq)
  refine ⟨e, ?_, fun v w => ?_⟩
  · exact congrArg (Sigma.mk 0) (congrArg (Quot.mk _) (Subtype.ext (hφ.map_unit h 0)))
  · show _ = O.upEdges v w + O.upEdges w v
    by_cases h1 : w.1 = v.1 + 1
    · rw [hup v w h1, show O.upEdges w v = 0 from dif_neg (by omega), add_zero]
    by_cases h2 : v.1 = w.1 + 1
    · rw [L.principalGraph.adj_comm, hup w v h2, show O.upEdges v w = 0 from dif_neg h1, zero_add]
    · rw [show O.upEdges v w = 0 from dif_neg h1, show O.upEdges w v = 0 from dif_neg h2]
      exact (if_neg h1).trans (if_neg h2)

end IsRealization

end SharedLemmasB.LatticePrincipalGraph
