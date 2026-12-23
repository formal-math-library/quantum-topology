/-
A representative kills no cycle of its graph.
-/
import Canon.Lemmas.Surface.FatGraph.CompositeStrands
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Lemmas.Surface.FatGraph.SpaceHomotopy
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cycles and representatives

The classes of edge paths in the homology of the graph are read from the numbers of times they
run forwards and backwards over the edges, and are paired with maps of the graph to the circle.

* `Surface.FatGraph.IsBalanced`: every edge is crossed as often forwards as backwards.
* `Surface.FatGraph.Represents.isBalanced_of_wordImage`: a closed path whose image is balanced is
  balanced, as the map of a representative is a homotopy equivalence permuting the circles.
-/

noncomputable section

open scoped Classical
open unitInterval

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- An edge path runs over every edge as often forwards as backwards. -/
def IsBalanced (G : FatGraph) (l : List G.Dart) : Prop :=
  ∀ e, l.count e = l.count (G.τ e)

/-- Antisymmetric weights which vanish where a path is not balanced sum to zero along it. -/
theorem sum_map_eq_zero {l : List G.Dart} {ω : G.Dart → ℝ} (hω : ∀ d, ω (G.τ d) = -ω d)
    (h : ∀ d, l.count d = l.count (G.τ d) ∨ ω d = 0) : (l.map ω).sum = 0 := by
  have e : (l.map ω).sum = ∑ d, (l.count d : ℝ) * ω d := by
    rw [Finset.sum_list_map_count]
    simp only [nsmul_eq_mul]
    exact Finset.sum_subset (Finset.subset_univ _) fun d _ hd => by
      simp [List.count_eq_zero.2 (fun h => hd (List.mem_toFinset.2 h))]
  have e' : ∑ d, (l.count d : ℝ) * ω d = -∑ d, (l.count d : ℝ) * ω d := by
    let P : Equiv.Perm G.Dart := ⟨G.τ, G.τ, G.τ_τ, G.τ_τ⟩
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv P _ _ fun d => ?_
    show _ = -((l.count (G.τ d) : ℝ) * ω (G.τ d))
    rw [hω]
    rcases h d with hd | hd
    · rw [← hd]
      ring
    · simp [hd]
  linarith [e, e']

/-- Antisymmetric weights of the darts sum to zero along a balanced path. -/
theorem IsBalanced.sum_eq_zero {l : List G.Dart} (h : G.IsBalanced l) {ω : G.Dart → ℝ}
    (hω : ∀ d, ω (G.τ d) = -ω d) : (l.map ω).sum = 0 :=
  sum_map_eq_zero hω fun d => Or.inl (h d)

/-! ### Windings -/

/-- A path in the circle has a lift whose ends differ by the given amount. -/
def HasWinding (γ : C(I, AddCircle (1 : ℝ))) (x : ℝ) : Prop :=
  ∃ L : C(I, ℝ), (∀ t, ((L t : ℝ) : AddCircle (1 : ℝ)) = γ t) ∧ L 1 - L 0 = x

theorem eq_of_coe_eq {L L' : C(I, ℝ)} (h : ∀ t, ((L t : ℝ) : AddCircle (1 : ℝ)) = L' t)
    (h0 : L 0 = L' 0) : L = L' :=
  DFunLike.ext' <| (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq L.continuous L'.continuous
    (funext h) 0 h0

/-- The winding of a path is determined. -/
theorem HasWinding.unique {γ : C(I, AddCircle (1 : ℝ))} {x y : ℝ} (h : HasWinding γ x)
    (h' : HasWinding γ y) : x = y := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨L', hL', rfl⟩ := h'
  have hc : ((L 0 - L' 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, hL, hL', sub_self]
  have e : L = L' + ContinuousMap.const I (L 0 - L' 0) := eq_of_coe_eq (fun t => by
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    rw [AddCircle.coe_add, hc, add_zero, hL, hL']) (by simp)
  rw [e, ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
    ContinuousMap.const_apply]
  ring

/-- Every path in the circle has a winding. -/
theorem exists_hasWinding (γ : C(I, AddCircle (1 : ℝ))) : ∃ x, HasWinding γ x := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (γ 0)
  refine ⟨_, (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath γ a ha.symm, fun t => ?_, rfl⟩
  exact congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts γ a ha.symm) t

/-- Closed paths keep their winding through a homotopy. -/
theorem HasWinding.of_homotopy (K : C(I × I, AddCircle (1 : ℝ))) (hK : ∀ s, K (s, 0) = K (s, 1))
    {x : ℝ} (h : HasWinding (K.comp ⟨fun t => (0, t), by fun_prop⟩) x) :
    HasWinding (K.comp ⟨fun t => (1, t), by fun_prop⟩) x := by
  obtain ⟨L, hL, rfl⟩ := h
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  set Λ := cov.liftHomotopy K L fun t => (hL t).symm with hΛ
  have hlift : ∀ p, ((Λ p : ℝ) : AddCircle (1 : ℝ)) = K p := fun p =>
    congr_fun (cov.liftHomotopy_lifts K L _) p
  let δ : C(I, ℝ) := ⟨fun s => Λ (s, 1) - Λ (s, 0), by fun_prop⟩
  have hδ : δ = ContinuousMap.const I (δ 0) := eq_of_coe_eq (fun t => by
    simp [δ, hlift, hK]) rfl
  refine ⟨Λ.comp ⟨fun t => (1, t), by fun_prop⟩, fun t => hlift _, ?_⟩
  have e := DFunLike.congr_fun hδ 1
  simp only [δ, ContinuousMap.coe_mk, ContinuousMap.const_apply] at e
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  simp only [ContinuousMap.coe_mk]
  rw [e]
  exact congrArg₂ (· - ·) (cov.liftHomotopy_zero K L _ 1) (cov.liftHomotopy_zero K L _ 0)

variable (Ψ : C(G.Space, AddCircle (1 : ℝ))) {ω : G.Dart → ℝ}

/-- The path of a dart in the circle. -/
def dartMap (d : G.Dart) : C(I, AddCircle (1 : ℝ)) :=
  ⟨fun t => Ψ (Space.mk d t), Ψ.continuous.comp (continuous_quot_mk.comp (by fun_prop))⟩

theorem dartMap_apply (d : G.Dart) (t : I) : dartMap Ψ d t = Ψ (Space.mk d t) := rfl

/-- The windings of a dart and of its reverse are opposite. -/
theorem HasWinding.dart_τ {d : G.Dart} {x y : ℝ} (h : HasWinding (dartMap Ψ d) x)
    (h' : HasWinding (dartMap Ψ (G.τ d)) y) : y = -x := by
  obtain ⟨L, hL, rfl⟩ := h
  refine h'.unique ⟨L.comp ⟨σ, continuous_symm⟩, fun t => (hL _).trans ?_, by simp⟩
  simp only [dartMap_apply]
  show Ψ (Space.mk d (σ t)) = _
  rw [← mk_τ d (σ t), symm_symm]

/-- An edge path lifts with the sum of the windings of its darts. -/
theorem IsWalk.exists_winding_lift (hω : ∀ d, HasWinding (dartMap Ψ d) (ω d)) {u v : G.Dart}
    {l : List G.Dart} (h : G.IsWalk u l v) :
    ∃ L : ℝ → ℝ, Continuous L ∧
      (∀ s, ((L s : ℝ) : AddCircle (1 : ℝ)) = Ψ (G.pathPoint u l s)) ∧
      L l.length - L 0 = (l.map ω).sum := by
  induction l generalizing u with
  | nil =>
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (Ψ (Space.mk u 0))
    exact ⟨fun _ => a, continuous_const, fun s => by rw [pathPoint_nil]; exact ha, by simp⟩
  | cons a l ih =>
    obtain ⟨L', hc', hL', hsum⟩ := ih h.2
    obtain ⟨La, hLa, hwa⟩ := hω a
    set c := La 1 - L' 0 with hc
    have hc0 : ((c : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [hc, AddCircle.coe_sub, hLa, hL', h.2.pathPoint_of_le le_rfl, dartMap_apply, mk_one,
        sub_self]
    have hjoin : L' 0 + c = La 1 := by simp [hc]
    refine ⟨fun s => if s ≤ 1 then La (Set.projIcc 0 1 zero_le_one s) else L' (s - 1) + c, ?_,
      fun s => ?_, ?_⟩
    · refine Continuous.if_le (La.continuous.comp continuous_projIcc)
        ((hc'.comp (by fun_prop)).add continuous_const) continuous_id continuous_const
            fun s hs => ?_
      change s = 1 at hs
      subst hs
      simp [Set.projIcc_right, hjoin]
    · dsimp only
      split_ifs with hs
      · rw [h.pathPoint_cons_of_le hs, hLa]
        rfl
      · rw [h.pathPoint_cons_of_ge (le_of_not_ge hs), AddCircle.coe_add, hc0, add_zero, hL']
    · have hlen : ((a :: l).length : ℝ) = l.length + 1 := by simp
      simp only [hlen, Set.projIcc_left, zero_le_one, if_true, List.map_cons, List.sum_cons]
      rw [← hwa, ← hsum]
      split_ifs with h1
      · have h0 : (l.length : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
        simp [h0, Set.projIcc_right]
      · rw [add_sub_cancel_right, hc]
        show _ - La 0 = _
        ring

/-- Integer weights give a map of the graph to the circle with these windings. -/
theorem exists_circleMap (n : G.Dart → ℤ) (hn : ∀ d, n (G.τ d) = -n d) :
    ∃ Ψ : C(G.Space, AddCircle (1 : ℝ)), ∀ d, HasWinding (dartMap Ψ d) (n d) := by
  obtain ⟨Ψ, hΨ⟩ := exists_spaceLift
    (fun d => (⟨fun t : I => (((n d : ℝ) * t : ℝ) : AddCircle (1 : ℝ)),
      (AddCircle.continuous_mk' 1).comp (by fun_prop)⟩ : C(I, AddCircle (1 : ℝ))))
    (fun d t => by
      simp only [ContinuousMap.coe_mk, hn, coe_symm_eq, Int.cast_neg]
      rw [show -(n d : ℝ) * (1 - t) = (n d : ℝ) * t - (n d : ℝ) by ring, AddCircle.coe_sub,
        (show ((n d : ℝ) : AddCircle (1 : ℝ)) = 0 from
          (AddCircle.coe_eq_zero_iff 1).2 ⟨n d, by simp⟩), sub_zero]
      rfl)
    fun d => by simp
  exact ⟨Ψ, fun d => ⟨⟨fun t : I => (n d : ℝ) * t, by fun_prop⟩, fun t => (hΨ d t).symm,
    by simp⟩⟩

/-! ### The projection of the blown up graph -/

/-- The darts of an edge path of the blown up graph which are not on circles. -/
def unblow (L : List G.blowUp.Dart) : List G.Dart :=
  L.filterMap Sum.getLeft?

@[simp] theorem unblow_append (L L' : List G.blowUp.Dart) :
    unblow (L ++ L') = unblow L ++ unblow L' :=
  List.filterMap_append

@[simp] theorem unblow_circleArc (k : ℕ) (h : G.Dart) : unblow (G.circleArc k h) = [] := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [circleArc]
    split
    · exact ih _
    · rfl

@[simp] theorem unblow_cons_inl (d : G.Dart) (L : List G.blowUp.Dart) :
    unblow ((Sum.inl d : G.blowUp.Dart) :: L) = d :: unblow L := rfl

@[simp] theorem unblow_cons_inr (p : {d // d ∈ G.marked} × Bool) (L : List G.blowUp.Dart) :
    unblow ((Sum.inr p : G.blowUp.Dart) :: L) = unblow L := rfl

theorem unblow_revWalk (L : List G.blowUp.Dart) :
    unblow (G.blowUp.revWalk L) = G.revWalk (unblow L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [revWalk_cons, unblow_append, ih]
    rcases x with d | p
    · rw [show unblow (Sum.inl d :: L) = d :: unblow L from rfl, revWalk_cons]
      rfl
    · rw [show unblow (Sum.inr p :: L) = unblow L from rfl,
        show unblow [G.blowUp.τ (Sum.inr p)] = ([] : List G.Dart) from rfl, List.append_nil]

/-- Every edge path lifts to the blown up graph. -/
theorem IsWalk.exists_unblow {u v : G.Dart} {l : List G.Dart} (h : G.IsWalk u l v) :
    ∃ L, G.blowUp.IsWalk (.inl u) L (.inl v) ∧ unblow L = l := by
  induction l generalizing u with
  | nil =>
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (h : G.SameVertex u v)
    exact ⟨_, isWalk_circleArc n u, unblow_circleArc n u⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h.1
    obtain ⟨L, hL, hLl⟩ := ih h.2
    refine ⟨G.circleArc n u ++ (.inl a :: L), ?_, ?_⟩
    · refine (isWalk_circleArc n u).append ⟨?_, hL⟩
      rw [hn]
      exact SameVertex.refl _ _
    · rw [unblow_append, unblow_circleArc, List.nil_append]
      exact congrArg (a :: ·) hLl

theorem sum_map_elim (ω : G.Dart → ℝ) (L : List G.blowUp.Dart) :
    (L.map (Sum.elim ω fun _ => 0)).sum = ((unblow L).map ω).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rcases x with d | p
    · exact congrArg (ω d + ·) ih
    · exact (congrArg ((0 : ℝ) + ·) ih).trans (zero_add _)

/-- Weights of the blown up graph which vanish round every circle are, up to a potential,
weights of the darts of the graph. -/
theorem exists_potential {ω : G.blowUp.Dart → ℝ} (hω : ∀ x, ω (G.blowUp.τ x) = -ω x)
    (hc : ∀ h ∈ G.marked, ((G.circleArc (G.steps h h) h).map ω).sum = 0) :
    ∃ η : G.Dart → ℝ, (∀ d, η (G.τ d) = -η d) ∧ ∀ x M,
      G.blowUp.IsWalk x M x → (M.map ω).sum = ((unblow M).map η).sum := by
  let arc : ℕ → G.Dart → ℝ := fun k h => ((G.circleArc k h).map ω).sum
  have harc : ∀ i j h, arc (i + j) h = arc i h + arc j ((G.σ ^ i) h) := fun i j h => by
    simp [arc, circleArc_add]
  -- an arc only depends on its end
  have hend : ∀ {r : G.Dart}, r ∈ G.marked → ∀ i, arc i r = arc (i % G.steps r r) r := by
    intro r hr i
    have hp : (G.σ ^ G.steps r r) r = r := pow_steps (SameVertex.refl G r)
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i (G.steps r r) with hi | hi
      · rw [Nat.mod_eq_of_lt hi]
      · have hpos := steps_pos (SameVertex.refl G r)
        have e : arc (G.steps r r) r = 0 := hc r hr
        rw [show i = G.steps r r + (i - G.steps r r) by omega, harc, hp, e, zero_add,
          ih _ (by omega), Nat.add_mod_left]
  have hend' : ∀ {r : G.Dart}, r ∈ G.marked → ∀ i j, (G.σ ^ i) r = (G.σ ^ j) r →
      arc i r = arc j r := by
    intro r hr i j hij
    rw [hend hr i, hend hr j]
    congr 1
    have hpos := steps_pos (SameVertex.refl G r)
    have hper : ∀ k, (G.σ ^ k) r = (G.σ ^ (k % G.steps r r)) r := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases lt_or_ge k (G.steps r r) with hk | hk
        · rw [Nat.mod_eq_of_lt hk]
        · conv_lhs => rw [show k = (k - G.steps r r) + G.steps r r by omega, pow_add,
            Equiv.Perm.mul_apply, pow_steps (SameVertex.refl G r), ih _ (by omega),
            ← Nat.mod_eq_sub_mod hk]
    rw [hper i, hper j] at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact pow_ne_pow h (by have := Nat.mod_lt j hpos; omega) hij
    · exact pow_ne_pow h (by have := Nat.mod_lt i hpos; omega) hij.symm
  let root : G.Dart → G.Dart := fun h => (Quotient.mk (Equiv.Perm.SameCycle.setoid G.σ) h).out
  have hroot : ∀ h, G.SameVertex (root h) h := fun h =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid G.σ) h))
  let p : G.Dart → ℝ := fun h => arc (G.steps (root h) h) (root h)
  have p0 : ∀ {h}, h ∉ G.marked → p h = 0 := fun {h} hh => by
    simp [p, arc, circleArc_of_notMem fun hm => hh ((hroot h).mem_marked.1 hm)]
  have pσ : ∀ d, ∀ hd : d ∈ G.marked, p (G.σ d) = p d + ω (.inr (⟨d, hd⟩, true)) := by
    intro d hd
    have hr : root (G.σ d) = root d := by
      simp only [root]
      exact congrArg Quotient.out (Quotient.sound (sameVertex_σ d).symm)
    have hm : root d ∈ G.marked := (hroot d).mem_marked.2 hd
    have e : (G.σ ^ (G.steps (root d) d + 1)) (root d) = G.σ d := by
      rw [pow_succ', Equiv.Perm.mul_apply, pow_steps (hroot d)]
    simp only [p, hr]
    rw [← hend' hm (G.steps (root d) d + 1) _ (e.trans (pow_steps (hr ▸ hroot (G.σ d))).symm),
      harc, pow_steps (hroot d)]
    simp only [arc, circleArc, dif_pos hd]
    exact congrArg (_ + ·) (add_zero _)
  let q : G.blowUp.Dart → ℝ
    | .inl d => p d
    | .inr (d, true) => p d.1
    | .inr (d, false) => p (G.σ d.1)
  have qσ : ∀ x, q (G.blowUp.σ x) = q x := by
    rintro (d | ⟨d, _ | _⟩)
    · by_cases hd : d ∈ G.marked
      · rw [G.blowUp_σ_inl hd]
      · have e : G.blowUp.σ (.inl d) = .inl (G.σ d) := dif_neg hd
        rw [e]
        exact (p0 fun h => hd ((G.σ_mem_marked d).1 h)).trans (p0 hd).symm
    · rfl
    · show p (G.σ (G.σ⁻¹ d.1)) = p d.1
      rw [show G.σ (G.σ⁻¹ d.1) = d.1 from G.σ.apply_symm_apply d.1]
  have qv : ∀ {x y}, G.blowUp.SameVertex x y → q x = q y := by
    intro x y h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, qσ]; exact ih
  let η : G.Dart → ℝ := fun d => ω (.inl d) + p d - p (G.τ d)
  refine ⟨η, fun d => ?_, fun x M hM => ?_⟩
  · simp only [η, G.τ_τ]
    exact (congrArg (fun t => t + p (G.τ d) - p d) (hω (.inl d))).trans (by ring)
  suffices ∀ x y M, G.blowUp.IsWalk x M y →
      (M.map ω).sum = ((unblow M).map η).sum + q y - q x by
    rw [this x x M hM, add_sub_cancel_right]
  intro x y M
  induction M generalizing x with
  | nil =>
    intro h
    rw [qv (h : G.blowUp.SameVertex x y)]
    show (0 : ℝ) = 0 + q y - q y
    ring
  | cons a M ih =>
    rintro ⟨ha, h⟩
    rw [List.map_cons, List.sum_cons, ih _ h, qv ha]
    rcases a with d | ⟨d, _ | _⟩
    · show _ + (_ + q y - p (G.τ d)) =
        ω (.inl d) + p d - p (G.τ d) + ((unblow M).map η).sum + q y - p d
      ring
    · have e : ω (.inr (d, false)) = -ω (.inr (d, true)) := hω (.inr (d, true))
      show _ + (_ + q y - p d.1) = ((unblow M).map η).sum + q y - p (G.σ d.1)
      rw [pσ _ d.2]
      linarith [e]
    · show _ + (_ + q y - p (G.σ d.1)) = ((unblow M).map η).sum + q y - p d.1
      rw [pσ _ d.2]
      linarith

/-! ### Fat maps on blown up graphs -/

namespace FatMap

variable (g : FatMap G H)

theorem unblow_forwardArc (x y : g.Strands) : unblow (g.forwardArc x y) = [] := by
  rw [forwardArc_eq, unblow_circleArc]

theorem unblow_junction (x y : g.Strands) : unblow (g.junction x y) = [] := by
  rw [junction]
  split_ifs
  · rfl
  · exact g.unblow_forwardArc _ _
  · rw [unblow_revWalk, unblow_forwardArc]
    rfl

theorem unblow_blowUpWord : ∀ x : G.blowUp.Dart,
    unblow (g.blowUpWord x) = (x.getLeft?.map g.word).getD []
  | .inr (d, true) => g.unblow_forwardArc _ _
  | .inr (d, false) => by
    show unblow (H.blowUp.revWalk _) = _
    rw [unblow_revWalk, unblow_forwardArc]
    rfl
  | .inl d => by
    show unblow (g.edgeWord d) = g.word d
    rw [g.edgeWord_eq, unblow_append, unblow_append, g.unblow_junction, g.unblow_junction,
      List.nil_append, List.append_nil]
    have key : ∀ k, k ≤ (g.word d).length → unblow (g.innerWord d k) = (g.word d).take k := by
      intro k
      induction k with
      | zero => intro; rfl
      | succ k ih =>
        intro hk
        rw [innerWord_succ g (by omega), List.take_succ_eq_append_getElem (by omega), unblow_append,
          unblow_append, ih (by omega)]
        congr 1
        have e : unblow (g.junctionAt d k) = [] := by
          rw [junctionAt]
          split_ifs
          exacts [g.unblow_junction _ _, rfl]
        rw [e]
        rfl
    rw [key _ le_rfl, List.take_length]

theorem unblow_wordImage {gb : WalkMap G.blowUp H.blowUp} (hgb : gb.word = g.blowUpWord)
    (L : List G.blowUp.Dart) : unblow (gb.wordImage L) = g.toWalkMap.wordImage (unblow L) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [WalkMap.wordImage_cons, unblow_append, ih, hgb, g.unblow_blowUpWord]
    rcases x with d | p <;> rfl

/-- The image of a whole circle is a whole circle. -/
theorem wordImage_circleArc_steps {gb : WalkMap G.blowUp H.blowUp} (hgb : gb.word = g.blowUpWord)
    {d : G.Dart} (hd : d ∈ G.marked) :
    gb.wordImage (G.circleArc (G.steps d d) d) =
      H.circleArc (H.steps (g.base d) (g.base d)) (g.base d) := by
  have hv := SameVertex.refl G d
  rw [IsLexComp.wordImage_circleArc hgb hd _ (steps_pos hv) le_rfl, pow_steps hv, forwardArc_eq,
    arcLen_self, g.over_first]

end FatMap

/-! ### Representatives -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) 1 S]
  {o : Manifold.Orientation (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) S}
  {f : HomeoMod o (∅ : Set S)}

/-- A representative kills no cycle: a closed edge path with balanced image is balanced. -/
theorem Represents.isBalanced_of_wordImage {g : FatMap G G} (h : Represents g f) {u : G.Dart}
    {l : List G.Dart} (hl : G.IsWalk u l u) (hb : G.IsBalanced (g.toWalkMap.wordImage l)) :
    G.IsBalanced l := by
  obtain ⟨θ, φ, gb, F, -, hword, -, hF, hhom⟩ := h
  obtain ⟨r, hr, -⟩ := exists_retraction G.blowUp
  -- the inverse up to homotopy
  let back : C(S, G.blowUp.Space) := r.comp ((θ.symm : C(_, _)).comp (φ.1.symm : C(S, S)))
  let F' : C(G.blowUp.Space, G.blowUp.Space) :=
    back.comp ((θ : C(_, _)).comp G.blowUp.toThickening)
  have hinv : (F'.comp F).Homotopic (ContinuousMap.id _) := by
    have hh := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl back) hhom
    have e : back.comp (((φ.1 : C(S, S)).comp (θ : C(_, _))).comp G.blowUp.toThickening) =
        ContinuousMap.id _ := by
      refine ContinuousMap.ext fun z => ?_
      simp [back]
      exact DFunLike.congr_fun hr z
    rw [e] at hh
    exact hh
  intro e
  let n : G.Dart → ℤ := fun d => (if d = e then 1 else 0) - if d = G.τ e then 1 else 0
  let n' : G.blowUp.Dart → ℤ := Sum.elim n fun _ => 0
  have hn' : ∀ x, n' (G.blowUp.τ x) = -n' x := by
    rintro (d | p)
    · show n (G.τ d) = -n d
      have e1 : G.τ d = e ↔ d = G.τ e :=
        ⟨fun h => by rw [← h, G.τ_τ], fun h => by rw [h, G.τ_τ]⟩
      have e2 : G.τ d = G.τ e ↔ d = e := (Function.Involutive.injective G.τ_τ).eq_iff
      simp only [n, e1, e2]
      ring
    · exact neg_zero.symm
  obtain ⟨Ω, hΩ⟩ := exists_circleMap n' hn'
  choose ω hω using fun x => exists_hasWinding (dartMap (Ω.comp F') x)
  have hωτ : ∀ x, ω (G.blowUp.τ x) = -ω x := fun x => (hω x).dart_τ _ (hω _)
  -- closed paths keep their winding under the inverse
  have key : ∀ x L, G.blowUp.IsWalk x L x →
      ((gb.wordImage L).map ω).sum = (L.map fun y => (n' y : ℝ)).sum := by
    intro x L hL
    obtain ⟨A, hA, hAL, hAsum⟩ := hL.exists_winding_lift Ω hΩ
    obtain ⟨B, hB, hBL, hBsum⟩ := (gb.isWalk_wordImage hL).exists_winding_lift (Ω.comp F') hω
    obtain ⟨ρ, hρ, -, hρ0, hρ1, hρx⟩ := WalkMap.exists_speed hF hL
    obtain ⟨K⟩ := hinv
    let K' : C(I × I, AddCircle (1 : ℝ)) := Ω.comp
      (K.toContinuousMap.comp ⟨fun p => (p.1, hL.toMap p.2), by fun_prop⟩)
    have hclosed : ∀ s, K' (s, 0) = K' (s, 1) := fun s => by
      simp [K', IsWalk.toMap_apply, hL.pathPoint_of_le le_rfl, hL.pathPoint_of_ge le_rfl]
    have h1 := HasWinding.of_homotopy K' hclosed
      (x := ((gb.wordImage L).map ω).sum)
      ⟨⟨fun t => B (ρ (L.length * (t : ℝ))), by fun_prop⟩, fun t => ?_, by
        simp [hρ0, hρ1, hBsum]⟩
    · refine h1.unique ⟨⟨fun t => A (L.length * (t : ℝ)), by fun_prop⟩, fun t => ?_, by
        simp [hAsum]⟩
      simp [K', IsWalk.toMap_apply, hAL]
    · simp only [ContinuousMap.coe_mk, hBL, K', ContinuousMap.comp_apply,
        IsWalk.toMap_apply, ContinuousMap.Homotopy.coe_toContinuousMap,
        ContinuousMap.Homotopy.apply_zero]
      rw [hρx _ (mul_nonneg (Nat.cast_nonneg _) t.2.1)]
  obtain ⟨η, hη, hsum⟩ := exists_potential hωτ fun q hq => by
    obtain ⟨d, hd, hdq⟩ := g.exists_marked_over q hq
    have hcirc : ∀ {p : G.Dart}, p ∈ G.marked →
        G.blowUp.IsWalk (.inl p) (G.circleArc (G.steps p p) p) (.inl p) := fun {p} _ => by
      have := isWalk_circleArc (G.steps p p) p
      rwa [pow_steps (SameVertex.refl G p)] at this
    have h0 := key _ _ (hcirc hd)
    rw [g.wordImage_circleArc_steps hword hd] at h0
    have hz : ((G.circleArc (G.steps d d) d).map fun y => (n' y : ℝ)).sum = 0 := by
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      rcases y with y | y
      · exfalso
        have := List.mem_filterMap.2 ⟨_, hy, (Sum.getLeft?_inl : _ = some y)⟩
        exact List.not_mem_nil ((congrArg (fun m : List G.Dart => y ∈ m)
          (unblow_circleArc (G.steps d d) d)).mp this)
      · simp [n']
    rw [hz] at h0
    -- a circle from another of its darts
    obtain ⟨j, rfl⟩ := hdq.exists_nat_pow_eq
    set b := g.base d
    have hb1 := pow_steps (SameVertex.refl G b)
    have hb2 : (G.σ ^ G.steps ((G.σ ^ j) b) ((G.σ ^ j) b)) b = b := by
      apply (G.σ ^ j).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply,
        pow_steps (SameVertex.refl G _)]
    have hlen : G.steps ((G.σ ^ j) b) ((G.σ ^ j) b) = G.steps b b := by
      refine le_antisymm (steps_le (steps_pos (SameVertex.refl G b)) ?_)
        (steps_le (steps_pos (SameVertex.refl G _)) hb2)
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, hb1]
    have e := congrArg (fun L => (List.map ω L).sum)
      ((circleArc_add (H := G) j (G.steps b b) b).symm.trans
        ((congrArg (G.circleArc · b) (add_comm j (G.steps b b))).trans
          (circleArc_add (H := G) (G.steps b b) j b)))
    simp only [List.map_append, List.sum_append, hb1, h0, zero_add] at e
    rw [hlen]
    linarith
  obtain ⟨L, hL, hLl⟩ := hl.exists_unblow
  have h1 := key _ L hL
  rw [hsum _ _ (gb.isWalk_wordImage hL), g.unblow_wordImage hword, hLl, hb.sum_eq_zero hη] at h1
  have h2 : (L.map fun y => (n' y : ℝ)).sum = ((l.map fun d => (n d : ℝ))).sum := by
    rw [← hLl, ← sum_map_elim]
    congr 2
    funext y
    rcases y with y | y <;> simp [n']
  have h3 : ∀ m : List G.Dart, (m.map fun d => (n d : ℝ)).sum =
      (m.count e : ℝ) - m.count (G.τ e) := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq, n]
      split_ifs <;> push_cast <;> ring
  rw [h2, h3] at h1
  exact_mod_cast (sub_eq_zero.1 h1.symm)

end FatGraph

end Surface

end
