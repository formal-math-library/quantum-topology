/-
Finite-index free subgroups with special quotient, from the halfspaces of a cube complex.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.SpecialQuotient
import Canon.Lemmas.Topology.CubeComplex.QuotientSpecial

/-!
# Special quotients from the separability criterion

A nonpositively curved cube complex with a cubical action is given together with a halfspace
system on its vertices whose steps are the edges. Under the hypotheses of the separability
criterion a normal subgroup of finite index acts freely on the space and has a special quotient
complex.

Freeness on vertices and the conditions on hyperplanes at a common vertex give freeness on all
points: an element fixing a point permutes the sides of the cube around it, so it fixes each
direction and each corner of that cube.
-/

universe u v w

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

/-- Two sides of a cube in one direction, at corners that agree in that direction, are
parallel. -/
theorem parallel_side {n : ℕ} (e : K.cell n) {c c' : Fin n → Bool} {i : Fin n}
    (hi : c i = c' i) : K.Parallel (K.side e c i) (K.side e c' i) := by
  classical
  have hstep : ∀ (c : Fin n → Bool) (j : Fin n), i ≠ j →
      K.Parallel (K.side e c i) (K.side e (Function.update c j (!c j)) i) := by
    intro c j hij
    let fr : Fin 2 ↪ Fin n := ⟨![i, j], fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
    obtain ⟨e', ψ, hr, hv, hψ⟩ := K.exists_face_of e (m := 2) ⟨fr, fun _ => false, c⟩
    obtain ⟨k, rfl⟩ : i ∈ Set.range ψ.free := hr ▸ ⟨0, rfl⟩
    obtain ⟨l, rfl⟩ : j ∈ Set.range ψ.free := hr ▸ ⟨1, rfl⟩
    let c₂ : Fin 2 → Bool := fun m => xor (ψ.flip m) (c (ψ.free m))
    have hc : ψ.applyCorner c₂ = c := by
      funext m
      by_cases hm : m ∈ Set.range ψ.free
      · obtain ⟨m, rfl⟩ := hm
        simp [c₂]
      · rw [ψ.applyCorner_fixed _ hm]
        exact hv m (hr ▸ hm)
    have hu : ψ.applyCorner (Function.update c₂ l (!c₂ l)) =
        Function.update c (ψ.free l) (!c (ψ.free l)) := by
      funext m
      rcases eq_or_ne m (ψ.free l) with rfl | hml
      · simp [c₂]
      · rw [Function.update_of_ne hml, ← congrFun hc m]
        by_cases hm : m ∈ Set.range ψ.free
        · obtain ⟨m, rfl⟩ := hm
          simp [Function.update_of_ne (fun h => hml (congrArg ψ.free h) : m ≠ l)]
        · rw [ψ.applyCorner_fixed _ hm, ψ.applyCorner_fixed _ hm]
    have h₁ := hψ.side_eq c₂ k
    have h₂ := hψ.side_eq (Function.update c₂ l (!c₂ l)) k
    rw [hc] at h₁
    rw [hu] at h₂
    rw [h₁, h₂]
    exact .rel _ _ ⟨e', c₂, k, l, fun h => hij (congrArg ψ.free h), K.isEdgeAt_side _ _ _,
      K.isEdgeAt_side _ _ _⟩
  have key : ∀ s : Finset (Fin n),
      K.Parallel (K.side e c i) (K.side e (s.piecewise c' c) i) := by
    intro s
    induction s using Finset.induction with
    | empty => rw [Finset.piecewise_empty]; exact .refl _
    | @insert j s hj ih =>
      rw [Finset.piecewise_insert]
      by_cases heq : s.piecewise c' c j = c' j
      · rwa [← heq, Function.update_eq_self]
      · have hji : i ≠ j := by
          rintro rfl
          exact heq (by rw [Finset.piecewise_eq_of_notMem _ _ _ hj, hi])
        rw [Bool.eq_not_of_ne (Ne.symm heq)]
        exact ih.trans _ _ _ (hstep _ j hji)
  simpa [Finset.piecewise] using key Finset.univ

variable {G : Type v} [Group G] [MulAction G X]

/-- Freeness on vertices and the conditions on hyperplanes at a common vertex give freeness on
all points. -/
theorem IsCubicalAction.isCancelSMul_of_ends (hact : K.IsCubicalAction G)
    (hNPC : K.IsNonpositivelyCurved)
    (hfix : ∀ (g : G) (e : K.cell 0), g • K.cubeCentre ⟨0, e⟩ = K.cubeCentre ⟨0, e⟩ → g = 1)
    (hsame : ∀ (g : G) (a b : K.End), a.origin = b.origin →
      K.SameHyperplane ((hact g).mapEnd a) b → a = b)
    (hside : ∀ (g : G) (a : K.End), ¬K.Parallel ((hact g).mapEnd a) a.reverse) :
    IsCancelSMul G X := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun g x hx => ?_
  obtain ⟨n, e, y, hy, rfl⟩ := K.exists_interior x
  obtain ⟨e', σ, hσ⟩ := hact g n e
  have heq := K.eq_of_interior_eq (σ.isInterior_apply hy) hy ((hσ y).symm.trans hx)
  obtain rfl : e' = e := congrArg Prod.fst (eq_of_heq (Sigma.mk.injEq .. ▸ heq).2)
  -- every direction and every corner is kept
  have hdir : ∀ i, σ.perm i = i := fun i => by
    let c : Fin n → Bool := fun _ => false
    have hp : K.SameHyperplane ((hact g).mapEnd (K.side e' c (σ.perm i))) (K.side e' c i) := by
      rw [(hact g).mapEnd_side hσ]
      by_cases hb : σ.cornerImage c i = c i
      · exact Or.inl (parallel_side e' hb)
      · refine Or.inr ?_
        rw [← side_update]
        exact parallel_side e' (by simpa using Bool.eq_not_of_ne hb)
    have := hsame g _ _ (by rw [origin_side, origin_side]) hp
    exact hNPC.1 n e' c _ _ _ (K.isEdgeAt_side e' c _) (this ▸ K.isEdgeAt_side e' c i)
  have hflip : ∀ (c : Fin n → Bool) i, σ.cornerImage c i = c i := fun c i => by
    by_contra hb
    refine hside g (K.side e' c i) ?_
    rw [← side_update]
    conv_lhs => rw [← hdir i]
    rw [(hact g).mapEnd_side hσ]
    exact parallel_side e' (by simpa using Bool.eq_not_of_ne hb)
  -- hence the vertex at a corner is fixed
  obtain ⟨e₀, ψ, -, hv, hψ⟩ := K.exists_face_of e' (m := 0)
    ⟨⟨Fin.elim0, fun a => a.elim0⟩, Fin.elim0, fun _ => false⟩
  refine hfix g e₀ ?_
  have hc : K.cubeCentre ⟨0, e₀⟩ = K.map e' (corner fun _ => false) := by
    rw [cubeCentre, ← hψ]
    congr 1
    funext j
    have hj : j ∉ Set.range ψ.free := fun ⟨k, _⟩ => k.elim0
    rw [ψ.apply_fixed _ hj, hv j fun ⟨k, _⟩ => k.elim0]
    rfl
  rw [hc]
  refine (hσ _).trans ?_
  rw [σ.apply_corner, funext (hflip _)]

open MulAction

variable {V : Type w} {P : Type*} [MulAction G V] [MulAction G P]

/-- **Virtually special from separability.** Let the vertices `V` of a nonpositively curved
complex with a cubical action carry a halfspace system whose steps are the edges, equivariantly,
with parallel edges on the same sides and crossing at a common vertex the same as adjacency.
Under the hypotheses of the separability criterion a normal subgroup of finite index acts freely
and its quotient complex is special. -/
theorem IsCubicalAction.exists_finiteIndex_isSpecial_quotient (hact : K.IsCubicalAction G)
    (hNPC : K.IsNonpositivelyCurved) (S : HalfspaceSystem V P) (point : V → X)
    (hpoint : Function.Injective point) (hpoint_smul : ∀ (g : G) v, point (g • v) = g • point v)
    (hcentre : ∀ e : K.cell 0, ∃ v, point v = K.cubeCentre ⟨0, e⟩)
    (start : K.End → V) (hstart : ∀ a, point (start a) = a.origin)
    (hyp : K.End → P) (hyp_smul : ∀ g a, hyp ((hact g).mapEnd a) = g • hyp a)
    (hedge : ∀ a : K.End, S.Step (start a) (hyp a) (start a.reverse))
    (hparallel : ∀ a b, K.Parallel a b →
      hyp a = hyp b ∧ S.side (hyp a) (start a) = S.side (hyp a) (start b))
    (hunique : ∀ a b : K.End, a.origin = b.origin → hyp a = hyp b → a = b)
    (hadjacent : ∀ a b, K.Adjacent a b → S.Crosses (hyp a) (hyp b))
    (hcrosses : ∀ a b : K.End, a.origin = b.origin → S.Crosses (hyp a) (hyp b) → K.Adjacent a b)
    (hstep : ∀ (g : G) {v p w}, S.Step v p w → S.Step (g • v) (g • p) (g • w))
    [Finite (orbitRel.Quotient G V)] (hnext : ∀ v, {p | ∃ w, S.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) [Group.ResiduallyFinite G]
    (hsep : ∀ p : P, (stabilizer G p).IsSeparable)
    (hsides : ∀ (p : P) (A : Subgroup G),
      (∀ g, g ∈ A ↔ g • p = p ∧ ∀ v, S.side p (g • v) = S.side p v) → A.IsSeparable)
    (hdouble : ∀ p q : P, S.Crosses p q → ∀ x,
      (∀ a ∈ stabilizer G q, ∀ b ∈ stabilizer G p, a * b ≠ x) →
      ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
        ∀ a ∈ stabilizer G q, ∀ b ∈ stabilizer G p, ∀ n ∈ N, a * b * n ≠ x) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsCancelSMul N X ∧
      ∃ L : CubeComplex (MulAction.orbitRel.Quotient N X),
        K.IsQuotientComplex N L ∧ L.IsSpecial := by
  obtain ⟨N, hN, hfin, hgood⟩ := HalfspaceSystem.exists_finiteIndex_special hstep hnext hstab
    hsep hsides hdouble
  have hrev : ∀ a : K.End, hyp a.reverse = hyp a := fun a => by
    have h := (hedge a.reverse).symm
    rw [End.reverse_reverse] at h
    exact (hedge a (hyp a.reverse)).1 h.side_ne
  have hsameHyp : ∀ {a b}, K.SameHyperplane a b → hyp a = hyp b := fun {a b} h =>
    h.elim (fun h => (hparallel a b h).1) fun h => (hparallel a _ h).1.trans (hrev b)
  have hnear : ∀ {a b : K.End}, a.origin = b.origin →
      ∃ u, (∃ w, S.Step u (hyp a) w) ∧ ∃ w, S.Step u (hyp b) w := fun {a b} h =>
    ⟨start a, ⟨_, hedge a⟩, start b.reverse,
      hpoint ((hstart a).trans (h.trans (hstart b).symm)) ▸ hedge b⟩
  have start_smul : ∀ (g : G) a, start ((hact g).mapEnd a) = g • start a := fun g a =>
    hpoint (by rw [hstart, (hact g).origin_mapEnd, hpoint_smul, hstart])
  have hactN : K.IsCubicalAction N := fun g => hact g
  have hsame : ∀ (g : N) (a b : K.End), a.origin = b.origin →
      K.SameHyperplane ((hactN g).mapEnd a) b → a = b := fun g a b ho h => by
    obtain ⟨u, hu, hu'⟩ := hnear ho
    exact hunique a b ho
      ((hgood g g.2).2.1 u _ _ hu hu' ((hyp_smul g a).symm.trans (hsameHyp h))).1
  have hside : ∀ (g : N) (a : K.End), ¬K.Parallel ((hactN g).mapEnd a) a.reverse := by
    intro g a h
    obtain ⟨h₁, h₂⟩ := hparallel _ _ h
    have hg : (g : G) • hyp a = hyp a := (hyp_smul g a).symm.trans (h₁.trans (hrev a))
    have hkeep := ((hgood g g.2).2.1 (start a) _ _ ⟨_, hedge a⟩ ⟨_, hedge a⟩ hg).2 (start a)
    have e₁ : hyp ((hactN g).mapEnd a) = hyp a := (hyp_smul g a).trans hg
    rw [e₁, show start ((hactN g).mapEnd a) = (g : G) • start a from start_smul g a, hkeep] at h₂
    exact (hedge a).side_ne h₂
  have hfree : IsCancelSMul N X := hactN.isCancelSMul_of_ends hNPC (fun g e h => by
    obtain ⟨v, hv⟩ := hcentre e
    rw [← hv] at h
    exact Subtype.ext ((hgood g g.2).1 v (hpoint ((hpoint_smul g v).trans h)))) hsame hside
  obtain ⟨L, hL⟩ := hactN.exists_isQuotientComplex
  refine ⟨N, hN, hfin, hfree, L, hL, hL.isSpecial hactN hNPC hsame hside ?_⟩
  intro g a b a₂ b₂ ho _ hab ha hb
  obtain ⟨u, hu, hu'⟩ := hnear ho
  refine hcrosses a b ho ((hgood g g.2).2.2 u _ _ hu hu' ?_)
  rw [← hyp_smul g a, hsameHyp hb]
  exact (hsameHyp ha : hyp ((hact (g : G)).mapEnd a) = hyp a₂) ▸ hadjacent a₂ b₂ hab

end CubeComplex
