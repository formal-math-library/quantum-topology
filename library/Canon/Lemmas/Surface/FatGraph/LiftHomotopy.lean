/-
Homotopies of maps of a graph from lifts to a simply connected cover.
-/
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Quotient

/-!
# Homotopies from lifts

Two maps of a graph into a space with a simply connected cover are homotopic when their darts
have lifts whose starts, and whose ends, differ vertex by vertex by one deck transformation.

* `Surface.FatGraph.double`: twice a parameter, held at the end.
* `Surface.FatGraph.exists_square`: four paths round a square bound a square in a simply
  connected space, the two vertical ones run at double speed.
* `Surface.FatGraph.homotopic_of_lifts`: the criterion.
* `Surface.FatGraph.IsPathLift`: a lift of an edge path between two points of the cover, with the
  rules for empty, composed and reversed paths.
* `Surface.FatGraph.homotopic_of_pathLifts`: the criterion for maps of graphs.
-/

noncomputable section

open unitInterval

namespace Surface

namespace FatGraph

/-- Twice a parameter, held at the end. -/
def double : C(I, I) :=
  ⟨fun s => Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)), by fun_prop⟩

/-- In a simply connected space two paths whose ends are joined by two others span a square. -/
theorem exists_square {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (γ₀ γ₁ a b : C(I, X)) (ha₀ : a 0 = γ₀ 0) (ha₁ : a 1 = γ₁ 0) (hb₀ : b 0 = γ₀ 1)
    (hb₁ : b 1 = γ₁ 1) :
    ∃ K : C(I × I, X), (∀ t, K (0, t) = γ₀ t) ∧ (∀ t, K (1, t) = γ₁ t) ∧
      (∀ s, K (s, 0) = a (double s)) ∧ ∀ s, K (s, 1) = b (double s) := by
  let pr : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hpr0 : ∀ x : ℝ, x ≤ 0 → pr x = 0 := fun x hx => Set.projIcc_of_le_left _ hx
  have hpr1 : ∀ x : ℝ, 1 ≤ x → pr x = 1 := fun x hx => Set.projIcc_of_right_le _ hx
  have hI : ∀ t : I, pr t = t := fun t => Set.projIcc_val _ t
  -- the path round three sides
  let P : C(ℝ, X) := ⟨fun x => if x ≤ 0 then a (pr (-x)) else if x ≤ 1 then γ₀ (pr x)
      else b (pr (x - 1)), by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun x hx => ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun x hx => ?_
      change x = 1 at hx
      rw [hpr1 x hx.ge, hpr0 _ (by linarith), hb₀]
    · change x = 0 at hx
      rw [if_pos (by linarith), hpr0 _ (by linarith), hpr0 _ hx.le, ha₀]⟩
  have hPa : ∀ s : I, P (-(s : ℝ)) = a s := fun s => by
    show (if -(s : ℝ) ≤ 0 then a (pr (- -(s : ℝ))) else _) = _
    rw [if_pos (neg_nonpos.2 s.2.1), neg_neg, hI]
  have hPγ : ∀ t : I, P t = γ₀ t := fun t => by
    show (if (t : ℝ) ≤ 0 then a (pr (-(t : ℝ))) else
      if (t : ℝ) ≤ 1 then γ₀ (pr t) else b (pr ((t : ℝ) - 1))) = _
    rw [if_pos t.2.2, hI]
    split_ifs with h0
    · obtain rfl : t = 0 := le_antisymm (Subtype.coe_le_coe.1 h0) t.2.1
      rw [hpr0 _ (by simp), ha₀]
    · rfl
  have hPb : ∀ s : I, P (1 + (s : ℝ)) = b s := fun s => by
    show (if 1 + (s : ℝ) ≤ 0 then a (pr (-(1 + (s : ℝ)))) else
      if 1 + (s : ℝ) ≤ 1 then γ₀ (pr (1 + (s : ℝ))) else b (pr (1 + (s : ℝ) - 1))) = _
    rw [if_neg (by linarith [s.2.1]), add_sub_cancel_left, hI]
    split_ifs with h1
    · obtain rfl : s = 0 := le_antisymm (Subtype.coe_le_coe.1 (by simpa using h1)) s.2.1
      rw [hpr1 _ (by simp), hb₀]
    · rfl
  let Q : Path (γ₁ 0) (γ₁ 1) :=
    { toFun := fun t => P (3 * (t : ℝ) - 1)
      continuous_toFun := by fun_prop
      source' := by
        show P (3 * ((0 : I) : ℝ) - 1) = _
        rw [show 3 * ((0 : I) : ℝ) - 1 = -((1 : I) : ℝ) by norm_num, hPa, ha₁]
      target' := by
        show P (3 * ((1 : I) : ℝ) - 1) = _
        rw [show 3 * ((1 : I) : ℝ) - 1 = 1 + ((1 : I) : ℝ) by norm_num, hPb, hb₁] }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic Q ⟨γ₁, rfl, rfl⟩
  let f : I × I → X := fun p => P (-(2 * (p.1 : ℝ)) + (1 + 4 * (p.1 : ℝ)) * p.2)
  let g : I × I → X := fun p => H (pr (2 * (p.1 : ℝ) - 1), p.2)
  have hfg : ∀ p : I × I, (p.1 : ℝ) = 1 / 2 → f p = g p := fun p hp => by
    show _ = H (pr (2 * (p.1 : ℝ) - 1), p.2)
    rw [hpr0 _ (by linarith), H.apply_zero]
    show P _ = P (3 * (p.2 : ℝ) - 1)
    congr 1
    rw [hp]
    ring
  let K : C(I × I, X) := ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then f p else g p,
    Continuous.if_le (by fun_prop) (H.continuous.comp (by fun_prop)) (by fun_prop)
      continuous_const hfg⟩
  refine ⟨K, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · show (if ((0 : I) : ℝ) ≤ 1 / 2 then f (0, t) else _) = _
    rw [if_pos (by norm_num)]
    show P _ = _
    rw [show -(2 * ((0 : I) : ℝ)) + (1 + 4 * ((0 : I) : ℝ)) * t = (t : ℝ) by simp, hPγ]
  · show (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else g (1, t)) = _
    rw [if_neg (by norm_num)]
    show H (pr _, t) = _
    rw [hpr1 _ (by norm_num), H.apply_one]
  · show (if (s : ℝ) ≤ 1 / 2 then f (s, 0) else g (s, 0)) = _
    split_ifs with hs
    · show P _ = a (pr (2 * (s : ℝ)))
      rw [← hPa]
      congr 1
      show _ = -((Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)) : I) : ℝ)
      rw [Set.projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith⟩]
      simp
    · show H (_, 0) = a (pr (2 * (s : ℝ)))
      rw [Path.Homotopy.source, hpr1 _ (by linarith), ha₁]
  · show (if (s : ℝ) ≤ 1 / 2 then f (s, 1) else g (s, 1)) = _
    split_ifs with hs
    · show P _ = b (pr (2 * (s : ℝ)))
      rw [← hPb]
      congr 1
      show _ = 1 + ((Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)) : I) : ℝ)
      rw [Set.projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith⟩]
      simp
      ring
    · show H (_, 1) = b (pr (2 * (s : ℝ)))
      rw [Path.Homotopy.target, hpr1 _ (by linarith), hb₁]

/-- **Homotopic maps from lifts.**  Let `p` be a quotient covering map from a simply connected
space.  If the darts have lifts under two maps such that one deck transformation carries the two
starts of a dart to those of the next dart at its vertex, and one carries the two starts of the
reversed dart to the two ends of the dart, then the maps are homotopic. -/
theorem homotopic_of_lifts {S E Γ : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group Γ]
    [MulAction Γ E] [SimplyConnectedSpace E] {p : E → S} (hp : IsQuotientCoveringMap p Γ)
    {G : FatGraph} {F₀ F₁ : C(G.Space, S)} (γ₀ γ₁ : G.Dart → C(I, E))
    (h₀ : ∀ d t, p (γ₀ d t) = F₀ (Space.mk d t)) (h₁ : ∀ d t, p (γ₁ d t) = F₁ (Space.mk d t))
    (hσ : ∀ d, ∃ g : Γ, g • γ₀ d 0 = γ₀ (G.σ d) 0 ∧ g • γ₁ d 0 = γ₁ (G.σ d) 0)
    (hτ : ∀ d, ∃ g : Γ, g • γ₀ (G.τ d) 0 = γ₀ d 1 ∧ g • γ₁ (G.τ d) 0 = γ₁ d 1) :
    F₀.Homotopic F₁ := by
  have := hp.toContinuousConstSMul
  have hv : ∀ d d', G.SameVertex d d' →
      ∃ g : Γ, g • γ₀ d 0 = γ₀ d' 0 ∧ g • γ₁ d 0 = γ₁ d' 0 := by
    intro d d' h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => exact ⟨1, one_smul _ _, one_smul _ _⟩
    | succ i ih =>
      obtain ⟨g, e₀, e₁⟩ := ih
      obtain ⟨g', e₀', e₁'⟩ := hσ ((G.σ ^ i) d)
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨g' * g, by rw [mul_smul, e₀, e₀'], by rw [mul_smul, e₁, e₁']⟩
  let r : G.Dart → G.Dart := fun d => (Quotient.mk (Equiv.Perm.SameCycle.setoid G.σ) d).out
  have hr : ∀ d, G.SameVertex (r d) d := fun d =>
      Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid G.σ) d
  have hrσ : ∀ d, r (G.σ d) = r d := fun d =>
    congrArg Quotient.out (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2
      (Equiv.Perm.SameCycle.refl G.σ d)))
  -- the paths of the vertices
  have hp' : ∀ d, ∃ a : C(I, E), a 0 = γ₀ d 0 ∧ a 1 = γ₁ d 0 := fun d => by
    obtain ⟨q⟩ := PathConnectedSpace.joined (γ₀ d 0) (γ₁ d 0)
    exact ⟨q.toContinuousMap, q.source, q.target⟩
  choose a ha₀ ha₁ using hp'
  refine homotopic_of_darts
    (fun d => ⟨fun s => p (a (r d) (double s)), hp.continuous.comp (by fun_prop)⟩)
    (fun d => by simp only [hrσ d]) fun d => ?_
  obtain ⟨g, g₀, g₁⟩ := hv _ _ (hr d)
  obtain ⟨g', g₀', g₁'⟩ := hv _ _ (hr (G.τ d))
  obtain ⟨t, t₀, t₁⟩ := hτ d
  have hpg : ∀ (x : Γ) e, p (x • e) = p e := fun x e => hp.apply_eq_iff_mem_orbit.2 ⟨x, rfl⟩
  obtain ⟨K, k₀, k₁, kl, kr⟩ := exists_square (γ₀ d) (γ₁ d)
    ⟨fun s => g • a (r d) s, (a (r d)).continuous.const_smul g⟩
    ⟨fun s => (t * g') • a (r (G.τ d)) s, (a (r (G.τ d))).continuous.const_smul (t * g')⟩
    (by simp [ha₀, g₀]) (by simp [ha₁, g₁]) (by simp [ha₀, mul_smul, g₀', t₀])
    (by simp [ha₁, mul_smul, g₁', t₁])
  refine ⟨⟨fun z => p (K z), hp.continuous.comp K.continuous⟩, fun t => ?_, fun t => ?_,
    fun s => ?_, fun s => ?_⟩
  · exact (congrArg p (k₀ t)).trans (h₀ d t)
  · exact (congrArg p (k₁ t)).trans (h₁ d t)
  · exact (congrArg p (kl s)).trans (hpg g _)
  · exact (congrArg p (kr s)).trans (hpg (t * g') _)

/-- The edge path `l` from the vertex of `u`, seen in `S` by `Θ`, has a lift from `e` to `e'`. -/
def IsPathLift {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] (p : E → S) {G : FatGraph}
    (Θ : C(G.Space, S)) (u : G.Dart) (l : List G.Dart) (e e' : E) : Prop :=
  ∃ γ : ℝ → E, Continuous γ ∧ (∀ s, p (γ s) = Θ (G.pathPoint u l s)) ∧ γ 0 = e ∧
    γ l.length = e'

section PathLift

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {p : E → S} {G : FatGraph}
  {Θ : C(G.Space, S)} {u v w a : G.Dart} {l l' : List G.Dart} {e e' e'' : E}

/-- The empty path lifts to a point over its vertex. -/
theorem isPathLift_nil (h : p e = Θ (Space.mk u 0)) : IsPathLift p Θ u [] e e :=
  ⟨fun _ => e, continuous_const, fun s => by rw [pathPoint_nil]; exact h, rfl, rfl⟩

/-- A lift of a dart is a lift of its path. -/
theorem isPathLift_singleton (γ : C(I, E)) (h : ∀ t, p (γ t) = Θ (Space.mk a t)) :
    IsPathLift p Θ u [a] (γ 0) (γ 1) :=
  ⟨fun s => γ (Set.projIcc 0 1 zero_le_one s), by fun_prop,
    fun s => by simp [pathPoint, h], by simp, by simp⟩

/-- Lifts are composed with the paths. -/
theorem IsPathLift.append (h : IsPathLift p Θ u l e e') (h' : IsPathLift p Θ v l' e' e'')
    (hl : G.IsWalk u l v) (hl' : G.IsWalk v l' w) : IsPathLift p Θ u (l ++ l') e e'' := by
  obtain ⟨γ, hc, hγ, h₀, h₁⟩ := h
  obtain ⟨γ', hc', hγ', h₀', h₁'⟩ := h'
  refine ⟨fun s => if s ≤ (l.length : ℝ) then γ s else γ' (s - l.length), ?_, fun s => ?_, ?_, ?_⟩
  · refine Continuous.if_le hc (hc'.comp (by fun_prop)) continuous_id continuous_const
      fun s hs => ?_
    change s = (l.length : ℝ) at hs
    subst hs
    rw [sub_self, h₁, h₀']
  · dsimp only
    split_ifs with hs
    · rw [hγ, hl.pathPoint_append_of_le hl' hs]
    · rw [hγ', hl.pathPoint_append_of_ge hl' (le_of_not_ge hs)]
  · dsimp only
    rw [if_pos (Nat.cast_nonneg _), h₀]
  · dsimp only
    rw [List.length_append, Nat.cast_add]
    split_ifs with hs
    · have hz : (l'.length : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
      rw [hz, add_zero, h₁, ← h₀', ← h₁', hz]
    · rw [add_sub_cancel_left, h₁']

/-- The reversed path has the reversed lift. -/
theorem IsPathLift.revWalk (h : IsPathLift p Θ u l e e') (hl : G.IsWalk u l v) :
    IsPathLift p Θ v (G.revWalk l) e' e := by
  obtain ⟨γ, hc, hγ, h₀, h₁⟩ := h
  refine ⟨fun s => γ (l.length - s), hc.comp (by fun_prop), fun s => ?_, by simp [h₁],
    by simp [h₀]⟩
  rw [hγ, ← hl.pathPoint_revWalk ((l.length : ℝ) - s), sub_sub_cancel]

/-- A lift of a path from one dart is one from any other dart at its vertex. -/
theorem IsPathLift.congr_start (h : IsPathLift p Θ u l e e') (hl : G.IsWalk u l v)
    (hw : G.SameVertex w u) : IsPathLift p Θ w l e e' := by
  obtain ⟨γ, hc, hγ, h₀, h₁⟩ := h
  exact ⟨γ, hc, fun s => by rw [hl.pathPoint_congr hw, hγ], h₀, h₁⟩

/-- **Homotopic maps from lifted paths.**  A map of graphs `g` from `G` to `H` makes the surfaces'
pictures of the two graphs homotopic, when starts `P₀` and `P₁` of lifts over the darts move by
one deck transformation round each vertex and every dart and its image lift to paths whose ends
are one translate of the starts of the reversed dart. -/
theorem homotopic_of_pathLifts {Γ : Type*} [Group Γ] [MulAction Γ E] [SimplyConnectedSpace E]
    (hp : IsQuotientCoveringMap p Γ) {H : FatGraph} (Θ' : C(H.Space, S)) {g : WalkMap G H}
    {F : C(G.Space, H.Space)} (hF : g.IsSpaceMap F) (P₀ P₁ : G.Dart → E)
    (hσ : ∀ d, ∃ t : Γ, t • P₀ d = P₀ (G.σ d) ∧ t • P₁ d = P₁ (G.σ d))
    (hτ : ∀ d, ∃ t : Γ, IsPathLift p Θ d [d] (P₀ d) (t • P₀ (G.τ d)) ∧
      IsPathLift p Θ' (g.base d) (g.word d) (P₁ d) (t • P₁ (G.τ d))) :
    Θ.Homotopic (Θ'.comp F) := by
  choose t ht₀ ht₁ using hτ
  choose γ₀ hc₀ hp₀ hs₀ he₀ using ht₀
  choose γ₁ hc₁ hp₁ hs₁ he₁ using ht₁
  refine homotopic_of_lifts hp (fun d => ⟨fun s => γ₀ d s, (hc₀ d).comp continuous_subtype_val⟩)
    (fun d => ⟨fun s => γ₁ d (((g.word d).length : ℝ) * (s : ℝ)), (hc₁ d).comp (by fun_prop)⟩)
    (fun d s => ?_) (fun d s => ?_) (fun d => ?_) fun d => ⟨t d, ?_, ?_⟩
  · show p (γ₀ d s) = _
    rw [hp₀]
    simp [pathPoint]
  · show p (γ₁ d _) = Θ' (F (Space.mk d s))
    rw [hp₁, hF d s]
    rfl
  · obtain ⟨x, hx₀, hx₁⟩ := hσ d
    exact ⟨x, by simpa [hs₀] using hx₀, by simpa [hs₁] using hx₁⟩
  · simpa [hs₀] using (he₀ d).symm
  · simpa [hs₁] using (he₁ d).symm

end PathLift

end FatGraph

end Surface

end
