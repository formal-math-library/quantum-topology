/-
Representatives of the vertices of the principal graph and the boxes of its edges.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.BoxAlgebra
import Canon.Lemmas.PlanarAlgebra.Embedding.Frame
import Canon.Lemmas.PlanarAlgebra.Embedding.Ideal
import Canon.Lemmas.PlanarAlgebra.Embedding.TracialStarAlgebra

/-!
# Vertices and edges

A system of vertices chooses, at every depth `n`, representatives of all classes of minimal
projections of the boxes on `n` strings outside the ideal of the boxes that factor through fewer
strings.  Boxes between different vertices vanish.  An edge from a vertex `a` of depth `n` up to
a vertex `b` of depth `n + 1` is a member of a fixed orthonormal family of boxes from `b` into
`a` with one string added; the box of the same edge taken downwards is a multiple of its
reflection.  These boxes are orthonormal at every vertex.

## Main definitions

* `PlanarEmbedding.VertexSystem`: the representatives.
* `PlanarEmbedding.VertexSystem.Dart`, `edge`: the darts and their boxes.

## Main results

* `PlanarEmbedding.VertexSystem.schur`: there are no boxes between different vertices.
* `PlanarEmbedding.VertexSystem.adj_edge_edge`: orthonormality.
-/

noncomputable section

namespace PlanarEmbedding

open SubfactorCalculus Module

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SubfactorCalculus

namespace EndBox

variable {K : SubfactorCalculus W} {n : ℕ}

/-- The closure is a faithful positive trace. -/
theorem isPosTrace (n : ℕ) : IsPosTrace (closure K n) :=
  ⟨closure_mul_comm, fun _ hx => closure_star_mul_self_pos hx⟩

/-- A box with one more string on its right. -/
def addStrand (x : K.EndBox n) : K.EndBox (n + 1) :=
  of (K.cup n (val x))
    (K.mem_of_eq (K.cup_mem (val_mem x) (Nat.le_add_right n n)) (by omega))

/-- The box under one more string is a cup in the middle. -/
@[simp] theorem val_addStrand (x : K.EndBox n) : val (addStrand x) = K.cup n (val x) := rfl

/-- A projection with one more string is a projection. -/
theorem isStarProjection_addStrand {p : K.EndBox n} (hp : IsStarProjection p) :
    IsStarProjection (addStrand p) := by
  refine ⟨ext ?_, ext ?_⟩
  · have h : K.act n n (val p) (val p) = val p := congrArg val hp.isIdempotentElem.eq
    rw [val_mul, val_addStrand, K.cup_act (r := n + 1) (val_mem p)
      (K.mem_of_eq (K.cup_mem (val_mem p) (Nat.le_add_right n n)) (by omega))]
    exact (K.act_cup (q := 0) ⟨n, rfl⟩ (val_mem p) (val_mem p) (Nat.zero_le _)).trans
      (by rw [h, Nat.add_zero])
  · rw [val_star, val_addStrand, K.adj_cup (val_mem p) (Nat.le_add_right n n),
      Nat.add_sub_cancel, ← val_star, hp.isSelfAdjoint.star_eq]

end EndBox

variable (K : SubfactorCalculus W)

/-- A minimal projection outside the ideal kills the ideal. -/
theorem act_through_eq_zero {n : ℕ} {p : K.EndBox n} (hp : IsMinimalProj p)
    (hn : EndBox.val p ∉ K.through n) {z : W false} (hz : z ∈ K.through n) :
    K.act n n (EndBox.val p) z = 0 := by
  set Z : K.EndBox n := EndBox.of z (K.through_le n hz)
  obtain ⟨c, hc⟩ := hp.2.2 (Z * star Z)
  have hmem : EndBox.val (p * (Z * star Z) * p) ∈ K.through n := by
    rw [EndBox.val_mul, EndBox.val_mul, EndBox.val_mul, EndBox.val_star, EndBox.val_of]
    exact K.through_act (EndBox.val_mem p) (K.act_through (EndBox.val_mem p)
      (K.through_act (K.adj_mem (K.through_le n hz)) hz))
  have hc0 : c = 0 := by
    by_contra h
    apply hn
    rw [hc, map_smul] at hmem
    have := Submodule.smul_mem _ c⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ h, one_smul] at this
  have h0 : star Z * p = 0 := by
    apply (EndBox.isPosTrace n).star_mul_self_eq_zero.1
    rw [hc0, zero_smul] at hc
    rw [star_mul, star_star, hp.1.isSelfAdjoint.star_eq]
    simpa only [mul_assoc] using hc
  have h1 : p * Z = 0 := by
    have := congrArg star h0
    rwa [star_mul, star_star, hp.1.isSelfAdjoint.star_eq, star_zero] at this
  simpa [Z] using congrArg EndBox.val h1

/-- A minimal projection outside the ideal kills every box coming from fewer strings. -/
theorem act_eq_zero_of_fewer {n j : ℕ} {p : K.EndBox n} (hp : IsMinimalProj p)
    (hn : EndBox.val p ∉ K.through n) (hj : j < n) (hpar : Even (n + j)) {f : W false}
    (hf : f ∈ K.gr false (n + j)) : K.act n n (EndBox.val p) f = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, n = j + 2 * (i + 1) := by
    obtain ⟨h, hh⟩ := hpar
    exact ⟨h - j - 1, by omega⟩
  exact K.act_eq_zero_of_lt (EndBox.val_mem p) (fun z hz => K.act_through_eq_zero hp hn hz) hf

end SubfactorCalculus

/-- Representatives, depth by depth, of the classes of minimal projections outside the ideal of
the boxes that factor through fewer strings. -/
structure VertexSystem (K : SubfactorCalculus W) (Vtx : ℕ → Type*) where
  /-- The representing projection of a vertex. -/
  rep : ∀ n, Vtx n → K.EndBox n
  minimal : ∀ n a, IsMinimalProj (rep n a)
  not_mem : ∀ n a, EndBox.val (rep n a) ∉ K.through n
  inj : ∀ n a b, ProjEquiv (rep n a) (rep n b) → a = b
  exhaust : ∀ n (p : K.EndBox n), IsMinimalProj p → EndBox.val p ∉ K.through n →
    ∃ a, ProjEquiv p (rep n a)

namespace VertexSystem

variable {K : SubfactorCalculus W} {Vtx : ℕ → Type*} (S : VertexSystem K Vtx)

/-- The box of the projection of a vertex. -/
def proj (v : Σ n, Vtx n) : W false :=
  EndBox.val (S.rep v.1 v.2)

/-- The weight of a vertex: its closure. -/
def lam (v : Σ n, Vtx n) : ℝ :=
  (EndBox.closure K v.1 (S.rep v.1 v.2)).re

/-- The weight is the closure, which is real and positive. -/
theorem lam_spec (v : Σ n, Vtx n) :
    0 < S.lam v ∧ EndBox.closure K v.1 (S.rep v.1 v.2) = (S.lam v : ℂ) := by
  obtain ⟨r, hr, he⟩ := (EndBox.isPosTrace v.1).exists_map_eq_pos (S.minimal v.1 v.2).1
    (S.minimal v.1 v.2).2.1
  have hl : S.lam v = r := by rw [lam, he, Complex.ofReal_re]
  exact ⟨hl ▸ hr, hl ▸ he⟩

/-- Weights are positive. -/
theorem lam_pos (v : Σ n, Vtx n) : 0 < S.lam v := (S.lam_spec v).1

/-- The closure of the projection of a vertex. -/
theorem trace_proj (v : Σ n, Vtx n) :
    K.coeff (K.contract 0 v.1 (S.proj v)) = (S.lam v : ℂ) :=
  (S.lam_spec v).2

/-- The projection of a vertex has twice its depth many points. -/
theorem proj_mem (v : Σ n, Vtx n) : S.proj v ∈ K.gr false (v.1 + v.1) :=
  EndBox.val_mem _

/-- The projection of a vertex is self-adjoint. -/
theorem adj_proj (v : Σ n, Vtx n) : K.adj (S.proj v) = S.proj v :=
  congrArg EndBox.val (S.minimal v.1 v.2).1.isSelfAdjoint.star_eq

/-- The projection of a vertex is idempotent. -/
theorem proj_act (v : Σ n, Vtx n) : K.act v.1 v.1 (S.proj v) (S.proj v) = S.proj v :=
  congrArg EndBox.val (S.minimal v.1 v.2).1.isIdempotentElem.eq

/-- There are no boxes between different vertices. -/
theorem schur (v w : Σ n, Vtx n) (x : W false) (hpar : Even (v.1 + w.1))
    (hx : x ∈ K.gr false (v.1 + w.1)) (hl : K.act v.1 v.1 (S.proj v) x = x)
    (hr : K.act v.1 w.1 x (S.proj w) = x) (hne : v ≠ w) : x = 0 := by
  rcases lt_trichotomy w.1 v.1 with h | h | h
  · rw [← hl]
    exact K.act_eq_zero_of_fewer (S.minimal v.1 v.2) (S.not_mem v.1 v.2) h hpar hx
  · obtain ⟨n, a⟩ := v
    obtain ⟨n', b⟩ := w
    dsimp only at h
    subst h
    have h0 := (EndBox.isPosTrace _).mul_mul_eq_zero_of_not_projEquiv (S.minimal n' a)
      (S.minimal n' b) (fun h => hne (by rw [S.inj n' a b h])) (EndBox.of x hx)
    have h1 := congrArg EndBox.val h0
    simp only [EndBox.val_mul, EndBox.val_of, map_zero] at h1
    rwa [show K.act n' n' (EndBox.val (S.rep n' a)) x = x from hl,
      show K.act n' n' x (EndBox.val (S.rep n' b)) = x from hr] at h1
  · have hr' := congrArg K.adj hr
    rw [K.adj_act ⟨_, rfl⟩ hx (S.proj_mem w), S.adj_proj] at hr'
    have hx' : K.adj x ∈ K.gr false (w.1 + v.1) := K.mem_of_eq (K.adj_mem hx) (by omega)
    have h0 : K.adj x = 0 := by
      rw [← hr']
      exact K.act_eq_zero_of_fewer (S.minimal w.1 w.2) (S.not_mem w.1 w.2) h
        (by rwa [Nat.add_comm]) hx'
    rw [← K.adj_adj x, h0, map_zero]

/-- The boxes from a vertex to itself are multiples of its projection. -/
theorem scalar (v : Σ n, Vtx n) (x : W false) (hx : x ∈ K.gr false (v.1 + v.1))
    (hl : K.act v.1 v.1 (S.proj v) x = x) (hr : K.act v.1 v.1 x (S.proj v) = x) :
    x = (K.coeff (K.contract 0 v.1 x) / (S.lam v : ℂ)) • S.proj v := by
  obtain ⟨c, hc⟩ := (S.minimal v.1 v.2).exists_smul (x := EndBox.of x hx) (EndBox.ext hl)
    (EndBox.ext hr)
  have h : x = c • S.proj v := congrArg EndBox.val hc
  conv_rhs => rw [h, map_smul, map_smul, S.trace_proj, smul_eq_mul,
    mul_div_assoc, div_self (Complex.ofReal_ne_zero.mpr (S.lam_pos v).ne'), mul_one]
  exact h

/-! ### Darts -/

/-- The number of edges from `a` at depth `n` up to `b` at depth `n + 1`. -/
def count {n : ℕ} (a : Vtx n) (b : Vtx (n + 1)) : ℕ :=
  finrank ℂ (corner (EndBox.addStrand (S.rep n a)) (S.rep (n + 1) b))

/-- A full orthonormal family of boxes from `b` into `a` with one string added. -/
def edgeBox {n : ℕ} (a : Vtx n) (b : Vtx (n + 1)) : Fin (S.count a b) → K.EndBox (n + 1) :=
  ((EndBox.isPosTrace (n + 1)).exists_frame
    (EndBox.isStarProjection_addStrand (S.minimal n a).1) (S.minimal (n + 1) b)).choose

/-- The defining property of the boxes of edges. -/
theorem isFrame_edgeBox {n : ℕ} (a : Vtx n) (b : Vtx (n + 1)) :
    IsFrame (EndBox.addStrand (S.rep n a)) (S.rep (n + 1) b) (S.edgeBox a b) :=
  ((EndBox.isPosTrace (n + 1)).exists_frame
    (EndBox.isStarProjection_addStrand (S.minimal n a).1) (S.minimal (n + 1) b)).choose_spec

/-- An edge, given by its lower end, its upper end and its number among the parallel ones. -/
abbrev Up : Type _ := Σ v : Σ n, Vtx n, Σ b : Vtx (v.1 + 1), Fin (S.count v.2 b)

/-- A dart: an edge upwards or downwards. -/
abbrev Dart : Type _ := S.Up ⊕ S.Up

/-- The source of a dart. -/
def src : S.Dart → Σ n, Vtx n
  | .inl u => u.1
  | .inr u => ⟨u.1.1 + 1, u.2.1⟩

/-- The target of a dart. -/
def tgt : S.Dart → Σ n, Vtx n
  | .inl u => ⟨u.1.1 + 1, u.2.1⟩
  | .inr u => u.1

/-- The opposite dart. -/
def rev : S.Dart → S.Dart :=
  Sum.swap

/-- The box of a dart. -/
def edge : S.Dart → W false
  | .inl u => EndBox.val (S.edgeBox u.1.2 u.2.1 u.2.2)
  | .inr u => (Real.sqrt (S.lam u.1 / S.lam ⟨u.1.1 + 1, u.2.1⟩) : ℂ) •
      K.adj (EndBox.val (S.edgeBox u.1.2 u.2.1 u.2.2))

/-- The opposite of the opposite dart. -/
theorem rev_rev (e : S.Dart) : S.rev (S.rev e) = e := Sum.swap_swap e

/-- The opposite dart starts at the target. -/
theorem src_rev (e : S.Dart) : S.src (S.rev e) = S.tgt e := by cases e <;> rfl

/-- The opposite dart ends at the source. -/
theorem tgt_rev (e : S.Dart) : S.tgt (S.rev e) = S.src e := by cases e <;> rfl

/-- The depths at the two ends of a dart differ by one. -/
theorem dep_parity (e : S.Dart) : Even ((S.src e).1 + 1 + (S.tgt e).1) := by
  cases e with
  | inl u => exact ⟨u.1.1 + 1, rfl⟩
  | inr u => exact ⟨u.1.1 + 1, show u.1.1 + 1 + 1 + u.1.1 = _ by omega⟩

/-- The box of a dart has one point more than the depths of its ends. -/
theorem edge_mem (e : S.Dart) : S.edge e ∈ K.gr false ((S.src e).1 + 1 + (S.tgt e).1) := by
  cases e with
  | inl u => exact EndBox.val_mem _
  | inr u =>
    refine Submodule.smul_mem _ _ (K.mem_of_eq (K.adj_mem (EndBox.val_mem _)) ?_)
    show _ = u.1.1 + 1 + 1 + u.1.1
    omega

/-- The box of a dart is absorbed by the projection at its source. -/
theorem proj_edge (e : S.Dart) :
    K.act (S.src e).1 (S.src e).1 (S.proj (S.src e)) (S.edge e) = S.edge e := by
  rcases e with ⟨⟨n, a⟩, b, i⟩ | ⟨⟨n, a⟩, b, i⟩
  · have h := congrArg EndBox.val ((S.isFrame_edgeBox a b).1 i).1
    rw [EndBox.val_mul, EndBox.val_addStrand,
      K.cup_act (r := n + 1) (EndBox.val_mem _) (EndBox.val_mem _)] at h
    exact h
  · have h := congrArg star ((S.isFrame_edgeBox a b).1 i).2
    rw [star_mul, (S.minimal (n + 1) b).1.isSelfAdjoint.star_eq] at h
    show K.act (n + 1) (n + 1) (EndBox.val (S.rep (n + 1) b)) ((_ : ℂ) • _) = _
    rw [map_smul]
    exact congrArg _ (congrArg EndBox.val h)

/-- The box of a dart absorbs the projection at its target. -/
theorem edge_proj (e : S.Dart) :
    K.act ((S.src e).1 + 1) (S.tgt e).1 (S.edge e) (S.proj (S.tgt e)) = S.edge e := by
  rcases e with ⟨⟨n, a⟩, b, i⟩ | ⟨⟨n, a⟩, b, i⟩
  · exact congrArg EndBox.val ((S.isFrame_edgeBox a b).1 i).2
  · have h := congrArg EndBox.val ((S.isFrame_edgeBox a b).1 i).1
    rw [EndBox.val_mul, EndBox.val_addStrand,
      K.cup_act (r := n + 1) (EndBox.val_mem _) (EndBox.val_mem _)] at h
    have h' := congrArg K.adj h
    rw [K.adj_act (a := n + 1 + 1) ⟨n + 1, by omega⟩ (EndBox.val_mem (S.rep n a))
      (show EndBox.val (S.edgeBox a b i) ∈ K.gr false (n + (n + 1 + 1)) from
        K.mem_of_eq (EndBox.val_mem _) (show n + 1 + (n + 1) = _ by omega))] at h'
    show K.act (n + 1 + 1) n ((_ : ℂ) • _) (EndBox.val (S.rep n a)) = _
    rw [map_smul, LinearMap.smul_apply]
    refine congrArg _ ?_
    rwa [show K.adj (EndBox.val (S.rep n a)) = EndBox.val (S.rep n a) from S.adj_proj ⟨n, a⟩]
      at h'

/-- The box of the opposite dart is a multiple of the reflected box. -/
theorem edge_rev (e : S.Dart) :
    S.edge (S.rev e) =
      (Real.sqrt (S.lam (S.src e) / S.lam (S.tgt e)) : ℂ) • K.adj (S.edge e) := by
  cases e with
  | inl u => rfl
  | inr u =>
    show EndBox.val (S.edgeBox u.1.2 u.2.1 u.2.2) =
      (Real.sqrt (S.lam ⟨u.1.1 + 1, u.2.1⟩ / S.lam u.1) : ℂ) •
        K.adj ((Real.sqrt (S.lam u.1 / S.lam ⟨u.1.1 + 1, u.2.1⟩) : ℂ) •
          K.adj (EndBox.val (S.edgeBox u.1.2 u.2.1 u.2.2)))
    rw [map_smulₛₗ, K.adj_adj, Complex.conj_ofReal, smul_smul, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (div_pos (S.lam_pos _) (S.lam_pos _)).le]
    have h : S.lam ⟨u.1.1 + 1, u.2.1⟩ / S.lam u.1 *
        (S.lam u.1 / S.lam ⟨u.1.1 + 1, u.2.1⟩) = 1 := by
      field_simp [(S.lam_pos u.1).ne', (S.lam_pos ⟨u.1.1 + 1, u.2.1⟩).ne']
    rw [h, Real.sqrt_one, Complex.ofReal_one, one_smul]

/-- The reflected box of a dart has the points of the box. -/
theorem adj_edge_mem (e : S.Dart) :
    K.adj (S.edge e) ∈ K.gr false ((S.tgt e).1 + ((S.src e).1 + 1)) :=
  K.mem_of_eq (K.adj_mem (S.edge_mem e)) (by omega)

/-- The reflected box of a dart is absorbed by the projection at the target. -/
theorem proj_adj_edge (e : S.Dart) :
    K.act (S.tgt e).1 (S.tgt e).1 (S.proj (S.tgt e)) (K.adj (S.edge e)) = K.adj (S.edge e) := by
  conv_rhs => rw [← S.edge_proj e, K.adj_act ⟨_, rfl⟩ (S.edge_mem e) (S.proj_mem _), S.adj_proj]

/-- The reflected box of a dart absorbs a string added to the projection at the source. -/
theorem adj_edge_cup_proj (e : S.Dart) :
    K.act (S.tgt e).1 ((S.src e).1 + 1) (K.adj (S.edge e))
      (K.cup (S.src e).1 (S.proj (S.src e))) = K.adj (S.edge e) := by
  have hpar : Even ((S.tgt e).1 + 1 + (S.src e).1) := by
    convert S.dep_parity e using 1; omega
  rw [K.act_cup_self hpar (S.adj_edge_mem e) (S.proj_mem (S.src e))]
  conv_rhs => rw [← S.proj_edge e, K.adj_act (a := (S.tgt e).1 + 1)
    (by rwa [Nat.add_comm] at hpar) (S.proj_mem _) (K.mem_of_eq (S.edge_mem e) (by omega)),
    S.adj_proj]

/-- Boxes of darts with the same source are orthonormal. -/
theorem adj_edge_edge [DecidableEq S.Dart] {e f : S.Dart} (h : S.src e = S.src f) :
    K.act (S.tgt e).1 ((S.src e).1 + 1) (K.adj (S.edge e)) (S.edge f) =
      if e = f then S.proj (S.tgt e) else 0 := by
  have hf : S.edge f ∈ K.gr false ((S.src e).1 + 1 + (S.tgt f).1) := h ▸ S.edge_mem f
  set x := K.act (S.tgt e).1 ((S.src e).1 + 1) (K.adj (S.edge e)) (S.edge f) with hxdef
  have hx : x ∈ K.gr false ((S.tgt e).1 + (S.tgt f).1) := K.act_mem (S.adj_edge_mem e) hf
  have hxl : K.act (S.tgt e).1 (S.tgt e).1 (S.proj (S.tgt e)) x = x := by
    rw [hxdef, ← K.act_assoc (S.proj_mem _) (S.adj_edge_mem e) hf, S.proj_adj_edge]
  have hxr : K.act (S.tgt e).1 (S.tgt f).1 x (S.proj (S.tgt f)) = x := by
    rw [hxdef, K.act_assoc (S.adj_edge_mem e) hf (S.proj_mem _)]
    have := S.edge_proj f
    rw [← h] at this
    rw [this]
  by_cases htgt : S.tgt e = S.tgt f
  · rw [← htgt] at hx hxr
    have hval : x = if e = f then S.proj (S.tgt e) else 0 := by
      rcases e with ⟨⟨n, a⟩, b, i⟩ | ⟨⟨n, a⟩, b, i⟩ <;>
        rcases f with ⟨⟨m, c⟩, d, j⟩ | ⟨⟨m, c⟩, d, j⟩
      · simp only [src, tgt, Sigma.mk.injEq] at h htgt
        obtain ⟨rfl, hac⟩ := h
        obtain rfl := eq_of_heq hac
        obtain rfl := eq_of_heq htgt.2
        have h2 := congrArg EndBox.val ((S.isFrame_edgeBox a b).2 i j)
        rw [EndBox.val_mul, EndBox.val_star] at h2
        rw [hxdef]
        refine h2.trans ?_
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_pos rfl]
          rfl
        · rw [if_neg hij, if_neg (fun he => hij (by cases he; rfl)), map_zero]
      · exfalso
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg Sigma.fst htgt
        simp only [src, tgt] at h1 h2
        omega
      · exfalso
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg Sigma.fst htgt
        simp only [src, tgt] at h1 h2
        omega
      · simp only [src, tgt, Sigma.mk.injEq] at h htgt
        obtain ⟨rfl, hac⟩ := htgt
        obtain rfl := eq_of_heq hac
        obtain rfl := eq_of_heq h.2
        set θ := S.edgeBox a b
        set c : ℝ := Real.sqrt (S.lam ⟨n, a⟩ / S.lam ⟨n + 1, b⟩) with hcdef
        have hx' : x = (c * c : ℂ) • K.cap n (EndBox.val (θ i * star (θ j))) := by
          rw [hxdef]
          show K.act n (n + 1 + 1) (K.adj ((c : ℂ) • K.adj (EndBox.val (θ i))))
            ((c : ℂ) • K.adj (EndBox.val (θ j))) = _
          simp only [map_smulₛₗ, LinearMap.smul_apply, K.adj_adj, Complex.conj_ofReal,
            smul_smul, RingHom.id_apply]
          rw [K.act_succ, EndBox.val_mul, EndBox.val_star]
        have hclose : K.coeff (K.contract 0 n (K.cap n (EndBox.val (θ i * star (θ j))))) =
            if i = j then (S.lam ⟨n + 1, b⟩ : ℂ) else 0 := by
          have hc1 : K.contract 0 (n + 1) (EndBox.val (θ i * star (θ j))) =
              K.contract 0 n (K.cap n (EndBox.val (θ i * star (θ j)))) := by
            rw [K.contract_add n 1 0, Nat.zero_add]
            rfl
          rw [← hc1, ← EndBox.closure_apply, EndBox.closure_mul_comm,
            (S.isFrame_edgeBox a b).2 j i]
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, if_pos rfl]
            exact (S.lam_spec ⟨n + 1, b⟩).2
          · rw [if_neg (Ne.symm hij), if_neg hij, map_zero]
        have hs := S.scalar ⟨n, a⟩ x hx hxl hxr
        have hcoef : K.coeff (K.contract 0 n x) =
            if i = j then (S.lam ⟨n, a⟩ : ℂ) else 0 := by
          rw [hx', map_smul, map_smul, hclose, smul_eq_mul, ← Complex.ofReal_mul, hcdef,
            Real.mul_self_sqrt (div_pos (S.lam_pos _) (S.lam_pos _)).le]
          split_ifs with hij
          · rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (S.lam_pos _).ne']
          · rw [mul_zero]
        rw [hs]
        show (K.coeff (K.contract 0 n x) / _) • _ = _
        rw [hcoef]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_pos rfl, div_self (Complex.ofReal_ne_zero.mpr (S.lam_pos _).ne'),
            one_smul]
          rfl
        · rw [if_neg hij, zero_div, zero_smul, if_neg (fun he => hij (by cases he; rfl))]
    exact hval
  · rw [if_neg (fun he => htgt (by rw [he]))]
    refine S.schur _ _ x ?_ hx hxl hxr htgt
    have h1 := S.dep_parity e
    have h2 := S.dep_parity f
    rw [← h] at h2
    rw [Nat.even_iff] at h1 h2 ⊢
    omega

end VertexSystem

end PlanarEmbedding

end
