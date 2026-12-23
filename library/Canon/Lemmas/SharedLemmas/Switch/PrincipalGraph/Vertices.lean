import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.Ideal

/-!
# The vertices and edges of the principal graph

The dimension that counts edges only depends on the classes of the projections.  Decomposing a
minimal projection with one more strand into minimal ones gives the neighbours of its vertex, so
the traces are an eigenvector of the adjacency matrix.

## Main results

* `Level.adj_vertexMk`: the number of edges does not depend on the representatives.
* `Level.sum_adj_vertex_mul_vertexDim`: the eigenvector.
-/

noncomputable section

namespace SharedLemmas.Subfactor

open ShadedPlanar Module
open scoped ComplexConjugate

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

namespace Level

variable {h : IsSubfactor O δ} {n m : ℕ} {p q : Level h n}

/-- The dimension is not zero when some element between the two projections is not. -/
theorem mult_ne_zero {x : Level h n} (hx : q * x * p ≠ 0) : mult q p ≠ 0 := by
  intro h0
  have hbot := Submodule.finrank_eq_zero.1 h0
  exact hx ((Submodule.mem_bot ℂ).1 (hbot ▸ Submodule.subset_span ⟨x, rfl⟩))

/-- The adjoint exchanges the two sides of the space between two projections. -/
theorem mult_comm (hp : star p = p) (hq : star q = q) : mult p q = mult q p := by
  have key : ∀ {a b : Level h n}, star a = a → star b = b → ∀ {z : Level h n},
      z ∈ Submodule.span ℂ {z | ∃ x, a * x * b = z} →
        star z ∈ Submodule.span ℂ {z | ∃ x, b * x * a = z} := by
    intro a b ha hb z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      exact Submodule.subset_span ⟨star x, by rw [star_mul, star_mul, ha, hb, mul_assoc]⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx
  have e := rank_eq_of_equiv_equiv (starRingEnd ℂ : ℂ → ℂ)
    ({ toFun := fun z => ⟨star z.1, key hp hq z.2⟩
       invFun := fun z => ⟨star z.1, key hq hp z.2⟩
       left_inv := fun z => Subtype.ext (star_star _)
       right_inv := fun z => Subtype.ext (star_star _)
       map_add' := fun x y => Subtype.ext (star_add _ _) } :
      Submodule.span ℂ {z | ∃ x, p * x * q = z} ≃+ Submodule.span ℂ {z | ∃ x, q * x * p = z})
    (Function.Involutive.bijective fun c => Complex.conj_conj c)
    fun c x => Subtype.ext (star_smul c x.1)
  simp only [mult, finrank, e]

/-- The space between a projection from two levels below and an included one is the space between
the two projections in the level in the middle. -/
theorem mult_lift (r : Level h m) (p : Level h (m + 1)) :
    mult (lift h m r) (incl p) = mult (incl r) p := by
  let f : Level h (m + 1) →ₗ[ℂ] Level h (m + 2) :=
    LinearMap.mulLeft ℂ (jones h m) ∘ₗ (incl : Level h (m + 1) →⋆ₐ[ℂ] Level h (m + 2)).toLinearMap
  have hfa : ∀ y, f y = jones h m * incl y := fun _ => rfl
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun y hy => by_contra fun hy0 => ?_
    obtain ⟨t, ht, he⟩ := exists_tr_star_mul_self (star_ne_zero.2 hy0)
    have h0 := tr_jones_mul_incl (y * star y)
    rw [star_star] at he
    rw [map_mul incl, ← mul_assoc, ← hfa, hy, zero_mul, map_zero, he, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul] at h0
    exact (mul_pos (inv_pos.2 h.pos_delta) ht).ne (Complex.ofReal_injective h0)
  have key : ∀ y, lift h m r * incl y * incl p = f (incl r * y * p) := fun y => by
    rw [hfa, lift_apply, ← jones_mul_incl_incl, map_mul, map_mul]
    simp only [mul_assoc]
  have hset : {z | ∃ x, lift h m r * x * incl p = z} = f '' {z | ∃ x, incl r * x * p = z} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := exists_jones_mul_eq x
      refine ⟨_, ⟨y, rfl⟩, ?_⟩
      rw [← key, lift_apply, mul_assoc _ _ x, hy, ← mul_assoc]
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨incl y, key y⟩
  rw [mult, hset, ← Submodule.map_span, ← (Submodule.equivMapOfInjective f hf _).finrank_eq, mult]

/-- The inclusion preserves equivalence. -/
theorem mvNEquiv_incl (H : O.MvNEquiv p q) : O.MvNEquiv (incl p) (incl q) := by
  obtain ⟨u, hu, hu'⟩ := mvNEquiv_iff.1 H
  exact mvNEquiv_iff.2 ⟨incl u, by rw [← map_star, ← map_mul, hu],
    by rw [← map_star, ← map_mul, hu']⟩

/-! ### Vertices -/

/-- A class of depth `n` as a vertex of the principal graph. -/
def vertex (a : O.Vertex n) : O.GraphVertex := ⟨n, a⟩

/-- A vertex is determined by its class. -/
theorem vertex_injective : Function.Injective (vertex : O.Vertex n → O.GraphVertex) :=
  sigma_mk_injective

/-- Equivalence is an equivalence relation on the minimal projections outside the ideal. -/
theorem equivalence_mvNEquiv (h : IsSubfactor O δ) (n : ℕ) :
    Equivalence fun p q : {p : P (false, n) //
      O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n} => O.MvNEquiv p.1 q.1 :=
  ⟨fun p => mvNEquiv_refl (h := h) p.2.1.1, fun H => mvNEquiv_symm (h := h) H,
    fun {p _ r} H H' => mvNEquiv_trans (h := h) p.2.1.1 r.2.1.1 H H'⟩

variable (h) in
/-- The projection that represents a vertex. -/
def rep (a : O.Vertex n) : Level h n := Operations.GraphVertex.rep (vertex a)

/-- The representative of a vertex is a minimal projection. -/
theorem isMinimalProjection_rep (a : O.Vertex n) : O.IsMinimalProjection (rep h a) :=
  (Quot.out a).2.1

/-- The representative of a vertex is a projection. -/
theorem isStarProjection_rep (a : O.Vertex n) : IsStarProjection (rep h a) :=
  (isMinimalProjection_iff.1 (isMinimalProjection_rep a)).1

/-- The representative of a vertex is outside the ideal. -/
theorem rep_notMem_ideal (a : O.Vertex n) : rep h a ∉ ideal h n :=
  (Quot.out a).2.2

/-- Vertices with equivalent representatives are equal. -/
theorem eq_of_mvNEquiv_rep {a b : O.Vertex n} (H : O.MvNEquiv (rep h a) (rep h b)) : a = b := by
  rw [← Quot.out_eq a, ← Quot.out_eq b]
  exact Quot.sound H

/-- A minimal projection outside the ideal is equivalent to the representative of its vertex. -/
theorem mvNEquiv_rep_vertexMk (hp : O.IsMinimalProjection p ∧ p ∉ ideal h n) :
    O.MvNEquiv p (rep h (O.vertexMk p hp).2) :=
  (equivalence_mvNEquiv h n).eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq (O.vertexMk p hp).2).symm)

/-- The trace of the representative of a vertex is its weight. -/
theorem tr_rep (a : O.Vertex n) :
    tr h n (rep h a) = (O.vertexDim (vertex a) : ℂ) := by
  obtain ⟨⟨hp, hs⟩, h0, -⟩ := isMinimalProjection_iff.1 (isMinimalProjection_rep (h := h) a)
  obtain ⟨r, -, hr⟩ := exists_tr_star_mul_self h0
  rw [hs.star_eq, hp.eq] at hr
  have e : O.vertexDim (vertex a) = r :=
    (congrArg Complex.re ((rightTrace_eq h _).trans hr)).trans (Complex.ofReal_re r)
  rw [hr, e]

/-! ### Edges -/

/-- The number of edges upwards, computed on the representatives. -/
theorem upEdges_succ (a : O.Vertex n) (b : O.Vertex (n + 1)) :
    O.upEdges (vertex a) (vertex b) =
      mult (rep h b) (incl (rep h a)) :=
  dif_pos rfl

/-- There are no edges upwards to a vertex that is not one level higher. -/
theorem upEdges_eq_zero {v w : O.GraphVertex} (hne : w.1 ≠ v.1 + 1) : O.upEdges v w = 0 :=
  dif_neg hne

/-- The number of edges may be computed on any representatives. -/
theorem adj_vertexMk (h : IsSubfactor O δ) (p : P (false, n))
    (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal n) (q : P (false, n + 1))
    (hq : O.IsMinimalProjection q ∧ q ∉ O.basicIdeal (n + 1)) :
    (O.principalGraph h).1.adj (O.vertexMk p hp) (O.vertexMk q hq) = O.edgeDim p q := by
  have hp' := (isMinimalProjection_iff (h := h).1 hp.1).1
  have hq' := (isMinimalProjection_iff (h := h).1 hq.1).1
  show O.upEdges _ _ + O.upEdges _ _ = _
  rw [upEdges_eq_zero (v := O.vertexMk q hq) (w := O.vertexMk p hp) (show n ≠ n + 1 + 1 by omega),
    Nat.add_zero]
  exact (upEdges_succ (h := h) _ _).trans
    (mult_congr (isStarProjection_rep _) hq' ((isStarProjection_rep _).map incl) (hp'.map incl)
      (mvNEquiv_symm (mvNEquiv_rep_vertexMk hq))
      (mvNEquiv_incl (mvNEquiv_symm (mvNEquiv_rep_vertexMk hp))))

/-- Below a minimal projection outside the ideal with one more strand, every minimal projection in
the ideal comes from a vertex two levels below. -/
theorem exists_mvNEquiv_lift_rep {p : Level h (m + 1)} (hp : O.IsMinimalProjection p)
    (hpI : p ∉ ideal h (m + 1)) {e : Level h (m + 2)} (he : O.IsMinimalProjection e)
    (heI : e ∈ ideal h (m + 2)) (hpe : incl p * e = e) :
    ∃ b : O.Vertex m, O.MvNEquiv (lift h m (rep h b)) e := by
  obtain ⟨r, hr, hre⟩ := exists_mvNEquiv_lift he heI
  obtain ⟨hes, he0, -⟩ := isMinimalProjection_iff.1 he
  have hl := isMinimalProjection_lift hr
  have hps := (isMinimalProjection_iff.1 hp).1.isSelfAdjoint.star_eq
  have hrI : r ∉ ideal h m := by
    intro hrI
    obtain ⟨v, hv, hve, hvs, -⟩ := exists_isometry hes (isMinimalProjection_iff.1 hl).1
      (mvNEquiv_symm hre)
    have hep : e * incl p = e := by
      have := congrArg star hpe
      rwa [star_mul, hes.isSelfAdjoint.star_eq, ← map_star, hps] at this
    obtain ⟨y, hy⟩ := exists_jones_mul_eq v
    have hv0 : v = 0 := by
      calc v = lift h m r * v * incl p := by rw [hv, ← hve, mul_assoc, hep]
        _ = jones h m * incl (incl r * y * p) := by
            rw [lift_apply, mul_assoc _ _ v, hy, ← mul_assoc, ← jones_mul_incl_incl]
            simp only [map_mul, mul_assoc]
        _ = 0 := by
            rw [mul_eq_zero_of_mem_ideal hp hpI (mul_mem_ideal_right (incl_mem_ideal hrI)),
              map_zero, mul_zero]
    exact he0 (by rw [← hvs, hv0, mul_zero])
  have hb := mvNEquiv_rep_vertexMk (h := h) ⟨hr, hrI⟩
  exact ⟨_, mvNEquiv_trans (isMinimalProjection_lift (isMinimalProjection_rep _)).1 he.1
    (mvNEquiv_symm (mvNEquiv_lift hb)) hre⟩

section Eigenvector

variable [Fintype O.GraphVertex]

/-- A sum over the edges upwards from a vertex runs over the next level. -/
theorem sum_upEdges_left [Fintype (O.Vertex (n + 1))] (a : O.Vertex n) (f : O.GraphVertex → ℂ) :
    ∑ w, (O.upEdges (vertex a) w : ℂ) * f w =
      ∑ b : O.Vertex (n + 1), (mult (rep h b) (incl (rep h a)) : ℂ) * f (vertex b) := by
  refine (Fintype.sum_of_injective _ vertex_injective _ _ (fun w hw => ?_) fun b => ?_).symm
  · rw [upEdges_eq_zero fun e => ?_, Nat.cast_zero, zero_mul]
    obtain ⟨k, b⟩ := w
    obtain rfl : k = n + 1 := e
    exact hw ⟨b, rfl⟩
  · rw [upEdges_succ (h := h)]

/-- A sum over the edges upwards to a vertex runs over the level below. -/
theorem sum_upEdges_right [Fintype (O.Vertex n)] (a : O.Vertex (n + 1)) (f : O.GraphVertex → ℂ) :
    ∑ w, (O.upEdges w (vertex a) : ℂ) * f w =
      ∑ b : O.Vertex n, (mult (rep h a) (incl (rep h b)) : ℂ) * f (vertex b) := by
  refine (Fintype.sum_of_injective _ vertex_injective _ _ (fun w hw => ?_) fun b => ?_).symm
  · rw [upEdges_eq_zero fun e => ?_, Nat.cast_zero, zero_mul]
    obtain ⟨k, b⟩ := w
    obtain rfl : n = k := Nat.succ_injective e
    exact hw ⟨b, rfl⟩
  · rw [upEdges_succ (h := h)]

/-- Decomposing a minimal projection with one more strand: the weights are an eigenvector of the
adjacency matrix. -/
theorem sum_adj_vertex_mul_vertexDim (h : IsSubfactor O δ) (a : O.Vertex n) :
    ∑ w, ((O.principalGraph h).1.adj (vertex a) w : ℂ) * (O.vertexDim w : ℂ) =
      δ * O.vertexDim (vertex a) := by
  have : ∀ n, Fintype (O.Vertex n) := fun n => Fintype.ofInjective _ vertex_injective
  have hsplit : ∑ w, ((O.principalGraph h).1.adj (vertex a) w : ℂ) * (O.vertexDim w : ℂ) =
      (∑ w, (O.upEdges (vertex a) w : ℂ) * (O.vertexDim w : ℂ)) +
        ∑ w, (O.upEdges w (vertex a) : ℂ) * (O.vertexDim w : ℂ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [← add_mul, ← Nat.cast_add]; rfl
  have hall : ∀ {e : Level h (n + 1)}, O.IsMinimalProjection e → e ∉ ideal h (n + 1) →
      ∃ b : O.Vertex (n + 1), O.MvNEquiv (rep h b) e := fun he heI =>
    ⟨_, mvNEquiv_symm (mvNEquiv_rep_vertexMk ⟨he, heI⟩)⟩
  rw [hsplit, ← tr_rep (h := h) a, ← tr_incl, sum_upEdges_left (h := h)]
  cases n with
  | zero =>
    rw [tr_eq_sum_mult (q := rep h) isMinimalProjection_rep (fun b c => eq_of_mvNEquiv_rep)
      ((isStarProjection_rep a).map incl) fun e he _ => hall he fun heI => ?_]
    · simp only [tr_rep]
      refine add_eq_left.2 (Finset.sum_eq_zero fun w _ => ?_)
      rw [upEdges_eq_zero (show 0 ≠ w.1 + 1 by omega), Nat.cast_zero, zero_mul]
    · obtain e0 | ⟨m, hm⟩ := eq_zero_or_of_mem_ideal heI
      · exact he.2.1 e0
      · omega
  | succ m =>
    have key := tr_eq_sum_mult (p := incl (rep h a))
      (q := Sum.elim (rep h : O.Vertex (m + 2) → _) fun b : O.Vertex m => lift h m (rep h b))
      (fun j => ?_) (fun j k H => ?_) ((isStarProjection_rep a).map incl) fun e he hae => ?_
    · rw [key, Fintype.sum_sum_type, sum_upEdges_right (h := h)]
      simp only [Sum.elim_inl, Sum.elim_inr, tr_lift, mult_lift, tr_rep]
      refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
      rw [mult_comm (isStarProjection_rep a).isSelfAdjoint.star_eq
        ((isStarProjection_rep b).map incl).isSelfAdjoint.star_eq]
    · rcases j with b | b
      exacts [isMinimalProjection_rep (h := h) b,
        isMinimalProjection_lift (isMinimalProjection_rep b)]
    · have hlift := fun b : O.Vertex m => (isMinimalProjection_iff.1
        (isMinimalProjection_lift (isMinimalProjection_rep (h := h) b))).1
      rcases j with b | b <;> rcases k with c | c
      · rw [eq_of_mvNEquiv_rep (h := h) H]
      · exact absurd (mem_ideal_of_mvNEquiv (isStarProjection_rep b) (hlift c) H
          (lift_mem_ideal _)) (rep_notMem_ideal b)
      · exact absurd (mem_ideal_of_mvNEquiv (isStarProjection_rep c) (hlift b) (mvNEquiv_symm H)
          (lift_mem_ideal _)) (rep_notMem_ideal c)
      · rw [eq_of_mvNEquiv_rep (mvNEquiv_of_lift (isMinimalProjection_rep b)
          (isMinimalProjection_rep c) H)]
    · by_cases heI : e ∈ ideal h (m + 2)
      · obtain ⟨b, hb⟩ := exists_mvNEquiv_lift_rep (isMinimalProjection_rep a) (rep_notMem_ideal a)
          he heI hae
        exact ⟨Sum.inr b, hb⟩
      · obtain ⟨b, hb⟩ := hall he heI
        exact ⟨Sum.inl b, hb⟩

end Eigenvector

end Level

end SharedLemmas.Subfactor

end
