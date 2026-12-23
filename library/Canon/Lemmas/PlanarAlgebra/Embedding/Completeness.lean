/-
The boxes of the edges at a vertex add up to its projection with one string added.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Vertices

/-!
# Completeness at a vertex

The projection of a vertex of depth `k`, with one string added, is the sum of the projections
onto the ranges of the boxes of the darts that leave the vertex.  The part outside the ideal of
the boxes factoring through fewer strings is covered by the edges upwards, since these exhaust
the classes of minimal projections there; the part inside factors through depth `k - 1` and is
covered by the edges downwards.  So a system of vertices with finitely many members is an edge
frame.

## Main definitions

* `PlanarEmbedding.VertexSystem.edgeFrame`: the frame of a finite system of vertices.

## Main results

* `PlanarEmbedding.VertexSystem.complete`: completeness.
-/

noncomputable section

namespace PlanarEmbedding

open SubfactorCalculus Module Finset

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {Vtx : ℕ → Type*} (S : VertexSystem K Vtx)

namespace VertexSystem

variable [Fintype S.Dart] [DecidableEq S.Dart] [DecidableEq (Σ n, Vtx n)]

/-- The projection onto the ranges of the boxes of the darts at a vertex fixes each of them. -/
theorem act_sum_edge {f : S.Dart} :
    K.act ((S.src f).1 + 1) ((S.src f).1 + 1)
        (∑ e with S.src e = S.src f,
          K.act ((S.src f).1 + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)))
        (S.edge f) = S.edge f := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single f]
  · rw [K.act_assoc (S.edge_mem f) (S.adj_edge_mem f) (S.edge_mem f), S.adj_edge_edge rfl,
      if_pos rfl, S.edge_proj]
  · intro e he hne
    have h : S.src e = S.src f := (Finset.mem_filter.mp he).2
    rw [← h, K.act_assoc (S.edge_mem e) (S.adj_edge_mem e) (h ▸ S.edge_mem f),
      S.adj_edge_edge h, if_neg hne, map_zero]
  · exact fun h => (h (by simp)).elim

omit [Fintype S.Dart] [DecidableEq S.Dart] [DecidableEq (Σ n, Vtx n)] in
/-- An element of a space between projections whose frame is killed is killed. -/
theorem act_adj_eq_zero_of_mem_corner {n : ℕ} {c : Vtx n} {a : Vtx (n + 1)} {R : W false}
    (hR : ∀ f : S.Dart, S.src f = ⟨n + 1, a⟩ → K.act (n + 1 + 1) (n + 1 + 1) R (S.edge f) = 0)
    {x : K.EndBox (n + 1)} (hx : x ∈ corner (EndBox.addStrand (S.rep n c)) (S.rep (n + 1) a)) :
    K.act (n + 1 + 1) (n + 1 + 1) R (K.adj (EndBox.val x)) = 0 := by
  rw [← (S.isFrame_edgeBox c a).span_eq (S.minimal _ _).2.1 (Fintype.card_fin _)] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have h := hR (.inr ⟨⟨n, c⟩, a, i⟩) rfl
    rw [show S.edge (.inr ⟨⟨n, c⟩, a, i⟩) =
      (Real.sqrt (S.lam ⟨n, c⟩ / S.lam ⟨n + 1, a⟩) : ℂ) •
        K.adj (EndBox.val (S.edgeBox c a i)) from rfl, map_smul, smul_eq_zero] at h
    exact h.resolve_left (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (div_pos (S.lam_pos _) (S.lam_pos _))).ne')
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, map_smulₛₗ, map_smul, hx, smul_zero]

omit [Fintype S.Dart] [DecidableEq S.Dart] [DecidableEq (Σ n, Vtx n)] in
/-- A box from fewer strings, composed with the ideal, is killed by the projection of a
vertex. -/
theorem act_comp_through_eq_zero {n : ℕ} (a : Vtx (n + 1)) {f : W false}
    (hf : f ∈ K.gr false (n + 1 + 1 + n)) {z : W false} (hz : z ∈ K.through n) :
    K.act (n + 1 + 1) n (K.act (n + 1) (n + 1) (EndBox.val (S.rep (n + 1) a)) f) z = 0 := by
  rw [K.act_assoc_add (m := 1) (r := n) (EndBox.val_mem _) hf (K.through_le n hz)]
  match n, a, hf, hz with
  | 0, _, _, hz => simp [(Submodule.mem_bot ℂ).1 hz]
  | 1, _, _, hz => simp [(Submodule.mem_bot ℂ).1 hz]
  | j + 2, a, hf, hz =>
    refine (Submodule.span_le (p := LinearMap.ker
      ((K.act (j + 2 + 1) (j + 2 + 1) (EndBox.val (S.rep (j + 2 + 1) a))) ∘ₗ
        K.act (j + 2 + 1 + 1) (j + 2) f))).2 ?_ hz
    rintro _ ⟨f', hf', g', hg', rfl⟩
    have hff : K.act (j + 2 + 1 + 1) (j + 2) f f' ∈ K.gr false (j + 2 + 1 + 1 + j) :=
      K.act_mem hf (K.mem_of_eq hf' (by omega))
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      ← K.act_assoc hf (K.mem_of_eq hf' (by omega)) hg',
      ← K.act_assoc_add (m := 1) (r := j + 2) (EndBox.val_mem _) hff hg',
      K.act_eq_zero_of_fewer (j := j + 1) (S.minimal _ a) (S.not_mem _ a) (by omega)
        ⟨j + 2, by omega⟩ (K.mem_of_eq hff (by omega)), map_zero, LinearMap.zero_apply]

omit [Fintype S.Dart] [DecidableEq S.Dart] [DecidableEq (Σ n, Vtx n)] in
/-- A box that kills the boxes of all darts at a vertex kills the ideal under its projection. -/
theorem act_proj_through_eq_zero {k : ℕ} (a : Vtx k) {R : W false}
    (hRm : R ∈ K.gr false (k + 1 + (k + 1)))
    (hR : ∀ f : S.Dart, S.src f = ⟨k, a⟩ → K.act (k + 1) (k + 1) R (S.edge f) = 0) :
    ∀ z ∈ K.through (k + 1),
      K.act (k + 1) (k + 1) R
        (K.act (k + 1) (k + 1) (EndBox.val (EndBox.addStrand (S.rep k a))) z) = 0 := by
  intro z hz
  match k, a, R, hRm, hR, hz with
  | 0, _, _, _, _, hz => simp [(Submodule.mem_bot ℂ).1 hz]
  | n + 1, a, R, hRm, hR, hz =>
      refine (Submodule.span_le (p := LinearMap.ker
        (K.act (n + 1 + 1) (n + 1 + 1) (R) ∘ₗ
          K.act (n + 1 + 1) (n + 1 + 1) (EndBox.val (EndBox.addStrand (S.rep (n + 1) a)))))).2 ?_ hz
      rintro _ ⟨f, hf, g, hg, rfl⟩
      set F := K.act (n + 1) (n + 1) (EndBox.val (S.rep (n + 1) a)) f with hFdef
      have hf' : f ∈ K.gr false (n + 1 + 1 + n) := hf
      have hF : F ∈ K.gr false (n + 1 + 1 + n) := K.mem_of_eq
        (K.act_mem (EndBox.val_mem _) (K.mem_of_eq hf' (show _ = n + 1 + (n + 1) by omega)))
        (by omega)
      have hpar : Even (n + 1 + 1 + n) := ⟨n + 1, by omega⟩
      suffices hRF : K.act (n + 1 + 1) (n + 1 + 1) (R) F = 0 by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, EndBox.val_addStrand,
          K.cup_act (r := n + 2) (EndBox.val_mem _) (K.act_mem hf hg),
          ← K.act_assoc_add (m := 1) (r := n + 2) (EndBox.val_mem _) hf' hg, ← hFdef,
          ← K.act_assoc hRm hF hg, hRF, map_zero, LinearMap.zero_apply]
      obtain ⟨N, e, he, -, hsum⟩ := (EndBox.isPosTrace (K := K) n).exists_decomposition
        (IsStarProjection.one (K.EndBox n))
      have hFsum : F = ∑ i, K.act (n + 1 + 1) n F (EndBox.val (e i)) := by
        rw [← map_sum, ← map_sum, hsum, EndBox.val_one, K.act_idn hF hpar]
      rw [hFsum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hei : EndBox.val (e i) ∈ K.through n
      · rw [hFdef, S.act_comp_through_eq_zero a hf' hei, map_zero]
      obtain ⟨c, u, hu, hu'⟩ := S.exhaust n (e i) (he i).1 hei
      have hur : star u * S.rep n c = star u := by
        have h := congrArg star ((EndBox.isPosTrace n).mul_eq_self_left (S.minimal n c).1 hu')
        rwa [star_mul, (S.minimal n c).1.isSelfAdjoint.star_eq] at h
      set G := K.act (n + 1 + 1) n F (EndBox.val (star u)) with hGdef
      have hG : G ∈ K.gr false (n + 1 + 1 + n) := K.act_mem hF (EndBox.val_mem _)
      set G' : K.EndBox (n + 1) := EndBox.of G (K.mem_of_eq hG (by omega))
      have hpG : S.rep (n + 1) a * G' = G' := by
        refine EndBox.ext ?_
        have hpF : K.act (n + 1) (n + 1) (EndBox.val (S.rep (n + 1) a)) F = F := by
          rw [hFdef, ← K.act_assoc (EndBox.val_mem _) (EndBox.val_mem _) (r := n + 1)
            (K.mem_of_eq hf' (by omega))]
          exact congrArg (fun x => K.act (n + 1) (n + 1) x f) (S.proj_act ⟨n + 1, a⟩)
        rw [EndBox.val_mul, EndBox.val_of, hGdef,
          ← K.act_assoc_add (m := 1) (r := n) (EndBox.val_mem _) hF (EndBox.val_mem _), hpF]
      have hGr : G' * EndBox.addStrand (S.rep n c) = G' := by
        refine EndBox.ext ?_
        rw [EndBox.val_mul, EndBox.val_of, EndBox.val_addStrand,
          K.act_cup_self hpar (K.mem_of_eq hG (by omega)) (EndBox.val_mem _), hGdef,
          K.act_assoc hF (EndBox.val_mem _) (EndBox.val_mem _), ← EndBox.val_mul, hur]
      have hmem : star G' ∈ corner (EndBox.addStrand (S.rep n c)) (S.rep (n + 1) a) := by
        rw [mem_corner_iff (EndBox.isStarProjection_addStrand (S.minimal n c).1).isIdempotentElem
          (S.minimal (n + 1) a).1.isIdempotentElem]
        have h1 := congrArg star hGr
        have h2 := congrArg star hpG
        rw [star_mul, (EndBox.isStarProjection_addStrand (S.minimal n c).1).isSelfAdjoint.star_eq]
          at h1
        rw [star_mul, (S.minimal (n + 1) a).1.isSelfAdjoint.star_eq] at h2
        exact ⟨h1, h2⟩
      have hRG := S.act_adj_eq_zero_of_mem_corner hR hmem
      rw [← EndBox.val_star, star_star, EndBox.val_of] at hRG
      rw [← hu, EndBox.val_mul, ← K.act_assoc hF (EndBox.val_mem _) (EndBox.val_mem _), ← hGdef,
        ← K.act_assoc hRm hG (EndBox.val_mem u), hRG, map_zero,
        LinearMap.zero_apply]

/-- **Completeness**: the boxes of the darts at a vertex give a resolution of its projection
with one string added. -/
theorem complete (v : Σ n, Vtx n) :
    ∑ e with S.src e = v, K.act (v.1 + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)) =
      K.cup v.1 (S.proj v) := by
  obtain ⟨k, a⟩ := v
  show ∑ e with S.src e = (⟨k, a⟩ : Σ n, Vtx n),
    K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)) = K.cup k (EndBox.val (S.rep k a))
  have hTr : ∀ e ∈ ({e | S.src e = ⟨k, a⟩} : Finset S.Dart),
      K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)) ∈
          K.gr false (k + 1 + (k + 1)) ∧
        K.act (k + 1) (k + 1) (K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)))
            (K.cup k (EndBox.val (S.rep k a))) =
          K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)) := by
    intro e he
    have hs : S.src e = ⟨k, a⟩ := (Finset.mem_filter.mp he).2
    have hem : S.edge e ∈ K.gr false (k + 1 + (S.tgt e).1) := by
      have h := S.edge_mem e
      rwa [hs] at h
    have ham : K.adj (S.edge e) ∈ K.gr false ((S.tgt e).1 + (k + 1)) := by
      have h := S.adj_edge_mem e
      rwa [hs] at h
    have hcup : K.act (S.tgt e).1 (k + 1) (K.adj (S.edge e))
        (K.cup k (EndBox.val (S.rep k a))) = K.adj (S.edge e) := by
      have h := S.adj_edge_cup_proj e
      rw [hs] at h
      exact h
    refine ⟨K.act_mem hem ham, ?_⟩
    rw [K.act_assoc hem ham (r := k + 1)
      (show K.cup k (EndBox.val (S.rep k a)) ∈ K.gr false (k + 1 + (k + 1)) from
        EndBox.val_mem (EndBox.addStrand (S.rep k a)))]
    exact congrArg _ hcup
  set Sm : K.EndBox (k + 1) := EndBox.of
    (∑ e with S.src e = (⟨k, a⟩ : Σ n, Vtx n),
      K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e)))
    (Submodule.sum_mem _ fun e he => (hTr e he).1) with hSm
  set P : K.EndBox (k + 1) := EndBox.addStrand (S.rep k a) with hPdef
  set R : K.EndBox (k + 1) := P - Sm with hRdef
  have hP : IsStarProjection P := EndBox.isStarProjection_addStrand (S.minimal k a).1
  suffices hR0 : R = 0 by
    exact (congrArg EndBox.val (sub_eq_zero.mp hR0)).symm
  have hRP : R * P = R := by
    have hSP : Sm * P = Sm := by
      refine EndBox.ext ?_
      rw [EndBox.val_mul, hSm, EndBox.val_of, hPdef, EndBox.val_addStrand, map_sum,
        LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun e he => (hTr e he).2
    rw [hRdef, sub_mul, hP.isIdempotentElem.eq, hSP]
  have hkill : ∀ f : S.Dart, S.src f = ⟨k, a⟩ →
      K.act (k + 1) (k + 1) (EndBox.val R) (S.edge f) = 0 := by
    intro f hf
    have h1 : K.act (k + 1) (k + 1) (∑ e with S.src e = (⟨k, a⟩ : Σ n, Vtx n),
        K.act (k + 1) (S.tgt e).1 (S.edge e) (K.adj (S.edge e))) (S.edge f) = S.edge f := by
      have h := S.act_sum_edge (f := f)
      rw [hf] at h
      exact h
    have h2 : K.act k k (EndBox.val (S.rep k a)) (S.edge f) = S.edge f := by
      have h := S.proj_edge f
      rw [hf] at h
      exact h
    have hm : S.edge f ∈ K.gr false (k + 1 + (S.tgt f).1) := by
      have h := S.edge_mem f
      rwa [hf] at h
    rw [hRdef, map_sub, map_sub, LinearMap.sub_apply, hPdef, EndBox.val_addStrand,
      K.cup_act (r := (S.tgt f).1) (EndBox.val_mem _) hm, hSm, EndBox.val_of]
    exact sub_eq_zero.mpr (h2.trans h1.symm)
  have hin := S.act_proj_through_eq_zero a (EndBox.val_mem R) hkill
  obtain ⟨N, e, he, -, hsum⟩ := (EndBox.isPosTrace (K := K) (k + 1)).exists_decomposition hP
  rw [← hRP, ← hsum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hei : EndBox.val (e i) ∈ K.through (k + 1)
  · refine EndBox.ext ?_
    rw [← (he i).2.1, EndBox.val_mul, EndBox.val_mul, map_zero]
    exact hin _ hei
  obtain ⟨b, u, hu, hu'⟩ := S.exhaust (k + 1) (e i) (he i).1 hei
  have hue : u * e i = u := (EndBox.isPosTrace (k + 1)).mul_eq_self (he i).1.1 hu
  have hru : S.rep (k + 1) b * u = u :=
    (EndBox.isPosTrace (k + 1)).mul_eq_self_left (S.minimal (k + 1) b).1 hu'
  have hmem : star u ∈ corner P (S.rep (k + 1) b) := by
    rw [mem_corner_iff hP.isIdempotentElem (S.minimal (k + 1) b).1.isIdempotentElem]
    have h1 := congrArg star hue
    have h2 := congrArg star hru
    rw [star_mul, (he i).1.1.isSelfAdjoint.star_eq] at h1
    rw [star_mul, (S.minimal (k + 1) b).1.isSelfAdjoint.star_eq] at h2
    exact ⟨by rw [← h1, ← mul_assoc, (he i).2.1], h2⟩
  have hRu : R * star u = 0 := by
    rw [hPdef, ← (S.isFrame_edgeBox a b).span_eq (S.minimal _ _).2.1 (Fintype.card_fin _)] at hmem
    generalize star u = x at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      refine EndBox.ext ?_
      rw [EndBox.val_mul, map_zero]
      exact hkill (.inl ⟨⟨k, a⟩, b, j⟩) rfl
    | zero => exact mul_zero _
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [mul_smul_comm, hx, smul_zero]
  rw [← hu, ← mul_assoc, hRu, zero_mul]

/-- A finite system of vertices, with the boxes of its darts, is an edge frame. -/
def edgeFrame [Fintype (Σ n, Vtx n)] : EdgeFrame K (Σ n, Vtx n) S.Dart where
  src := S.src
  tgt := S.tgt
  rev := S.rev
  rev_rev := S.rev_rev
  src_rev := S.src_rev
  dep := Sigma.fst
  lam := S.lam
  lam_pos := S.lam_pos
  proj := S.proj
  edge := S.edge
  dep_parity := S.dep_parity
  proj_mem := S.proj_mem
  adj_proj := S.adj_proj
  proj_act := S.proj_act
  trace_proj := S.trace_proj
  schur := S.schur
  scalar := S.scalar
  edge_mem := S.edge_mem
  proj_edge := S.proj_edge
  edge_proj := S.edge_proj
  orth _ _ h hne := (S.adj_edge_edge h).trans (if_neg hne)
  norm _ := (S.adj_edge_edge rfl).trans (if_pos rfl)
  complete := S.complete
  edge_rev := S.edge_rev

end VertexSystem

end PlanarEmbedding

end
