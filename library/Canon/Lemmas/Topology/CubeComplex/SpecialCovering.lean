import Canon.Lemmas.Topology.CubeComplex.EndMap
import Canon.Lemmas.Topology.CubeComplex.Labelling.Hyperplanes
import Canon.Lemmas.Topology.CubeComplex.Edge
import Mathlib.Topology.Homotopy.Lifting

/-!
# Coverings of special cube complexes

A combinatorial map that is a covering is an isomorphism on the link of each vertex and keeps
parallel edges parallel. Hence a complex covering a nonpositively curved one is nonpositively
curved, and a complex covering a special one is special.
-/

noncomputable section

universe u v

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {K : CubeComplex X} {L : CubeComplex Y} {f : X → Y}

namespace IsCombinatorialMap

variable (h : K.IsCombinatorialMap L f) (hf : IsCoveringMap f)

include h hf

/-- A cube of the base lifts to a cube through any point over one of its corners. -/
theorem exists_lift_at_corner {n : ℕ} (q : L.cell n) (d : Fin n → Bool) (x₀ : X)
    (h₀ : f x₀ = L.map q (corner d)) :
    ∃ (e : K.cell n) (σ : CubeIsometry n) (c : Fin n → Bool),
      (∀ x, f (K.map e x) = L.map q (σ.apply x)) ∧ σ.cornerImage c = d ∧
        K.map e (corner c) = x₀ := by
  have hpush : ∀ i, Continuous fun p : unitInterval × Cube n =>
      turn (d i) (p.1 * turn (d i) (p.2 i)) := fun i =>
    (continuous_turn _).comp (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
        ((continuous_turn _).comp ((continuous_apply i).comp continuous_snd)))) _)
  let H : C(unitInterval × Cube n, Y) :=
    (L.map q).comp ⟨fun p i => turn (d i) (p.1 * turn (d i) (p.2 i)), continuous_pi hpush⟩
  have H0 : ∀ x, H (0, x) = f (ContinuousMap.const (Cube n) x₀ x) := by
    intro x
    rw [ContinuousMap.const_apply, h₀]
    refine congrArg (L.map q) (funext fun i => ?_)
    cases hd : d i <;> simp [turn, corner, endPoint, hd]
  have H1 : ∀ x, H (1, x) = L.map q x := fun x =>
    congrArg (L.map q) (funext fun i => by simp)
  let F := hf.liftHomotopy H (ContinuousMap.const _ x₀) H0
  have hF : ∀ p, f (F p) = H p := congrFun (hf.liftHomotopy_lifts H _ H0)
  let g : Cube n → X := fun x => F (1, x)
  have hg : Continuous g := F.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hfg : ∀ x, f (g x) = L.map q x := fun x => (hF _).trans (H1 x)
  have hgd : g (corner d) = x₀ := by
    have hconst : ∀ t, H (t, corner d) = H (0, corner d) := by
      intro t
      refine congrArg (L.map q) (funext fun i => ?_)
      cases hd : d i <;> simp [turn, corner, endPoint, hd]
    have := hf.const_of_comp (g := fun t => F (t, corner d))
      (F.continuous.comp (Continuous.prodMk continuous_id continuous_const))
      (fun t t' => by rw [hF, hF, hconst t, hconst t']) 1 0
    exact this.trans (hf.liftHomotopy_zero H _ H0 _)
  obtain ⟨⟨m, e, y⟩, ⟨hy, hey⟩, -⟩ := K.existsUnique_interior (g (midpoint n))
  obtain ⟨q', σ, hq⟩ := h m e
  have key := L.eq_of_interior_eq (σ.isInterior_apply hy) (isInterior_midpoint n)
    (by rw [← hq, hey, hfg])
  obtain rfl : m = n := congrArg Sigma.fst key
  simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at key
  obtain ⟨rfl, hσy⟩ := key
  refine ⟨e, σ, σ.symm.cornerImage d, hq, σ.cornerImage_symm d, ?_⟩
  have heq : g = fun x => K.map e (σ.symm.apply x) :=
    hf.eq_of_comp_eq hg ((K.map e).continuous.comp σ.symm.continuous_apply)
      (funext fun x => by simp [hfg, hq]) (midpoint m)
      (by rw [show σ.symm.apply (midpoint m) = y by rw [← hσy, CubeIsometry.symm_apply]]
          exact hey.symm)
  rw [← σ.symm.apply_corner, ← congrFun heq, hgd]

/-- A covering is injective on the ends at one vertex. -/
theorem injOn_mapEnd (x₀ : X) : Set.InjOn h.mapEnd {a | a.origin = x₀} := by
  intro a ha b hb hab
  refine End.eq_of_map_turn (congrFun (hf.eq_of_comp_eq ?_ ?_ (funext fun t => ?_) 0 ?_))
  · exact (K.map a.1).continuous.comp (continuous_pi fun _ => continuous_turn a.2)
  · exact (K.map b.1).continuous.comp (continuous_pi fun _ => continuous_turn b.2)
  · simp only [Function.comp_apply]
    rw [h.map_turn, h.map_turn, hab]
  · have h0 : ∀ c : K.End, K.map c.1 (fun _ => turn c.2 0) = c.origin := fun c => by
      cases hc : c.2 <;> simp [End.origin, turn, endPoint, hc]
    rw [h0, h0]
    exact (ha : a.origin = x₀).trans (hb : b.origin = x₀).symm

/-- Ends at one vertex whose images are the ends at a corner are the ends at a corner. -/
theorem exists_endsAt_eq {s : Set K.End} {a₀ : K.End} (ha₀ : a₀ ∈ s)
    (hs : ∀ a ∈ s, a.origin = a₀.origin) {n : ℕ} {q : L.cell n} {d : Fin n → Bool}
    (hq : L.endsAt q d = h.mapEnd '' s) :
    ∃ (e : K.cell n) (c : Fin n → Bool), K.endsAt e c = s := by
  have h₀ : f a₀.origin = L.map q (corner d) := by
    rw [← h.origin_mapEnd]
    obtain ⟨i, hi⟩ : h.mapEnd a₀ ∈ L.endsAt q d := hq ▸ Set.mem_image_of_mem _ ha₀
    rw [hi.eq_side, origin_side]
  obtain ⟨e, σ, c, hσ, hd, hc⟩ := h.exists_lift_at_corner hf q d _ h₀
  refine ⟨e, c, ((h.injOn_mapEnd hf a₀.origin).image_eq_image_iff (fun a ha => ?_) hs).1 ?_⟩
  · obtain ⟨i, hi⟩ := ha
    exact (hi.eq_side ▸ origin_side K e c i).trans hc
  · rw [h.image_endsAt hσ, hd, hq]

/-- Ends at one vertex with adjacent images are adjacent. -/
theorem adjacent_of_mapEnd {a b : K.End} (ho : a.origin = b.origin)
    (hab : L.Adjacent (h.mapEnd a) (h.mapEnd b)) : K.Adjacent a b := by
  obtain ⟨hne, q, d, hqd⟩ := hab
  obtain ⟨e, c, hec⟩ := h.exists_endsAt_eq hf (s := {a, b}) (Set.mem_insert a _)
    (by rintro x (rfl | rfl); exacts [rfl, ho.symm]) (by rw [hqd, Set.image_pair])
  exact ⟨fun hab => hne (congrArg h.mapEnd hab), e, c, hec⟩

/-- A covering keeps adjacent ends adjacent. -/
theorem adjacent_mapEnd {a b : K.End} (hab : K.Adjacent a b) :
    L.Adjacent (h.mapEnd a) (h.mapEnd b) :=
  h.mapEnd_adjacent hab fun he => hab.1 (h.injOn_mapEnd hf _ rfl hab.origin_eq.symm he)

end IsCombinatorialMap

/-- A cube complex covering a nonpositively curved one is nonpositively curved. -/
theorem IsNonpositivelyCurved.of_isCoveringMap (hL : L.IsNonpositivelyCurved)
    (h : K.IsCombinatorialMap L f) (hf : IsCoveringMap f) : K.IsNonpositivelyCurved := by
  classical
  obtain ⟨h1, h2, h3⟩ := hL
  refine ⟨fun n e c i j a hi hj => ?_, fun n e e' c c' he => ?_, fun s hs hp => ?_⟩
  · obtain ⟨q, σ, hq⟩ := h n e
    obtain ⟨i', rfl⟩ := σ.perm.surjective i
    obtain ⟨j', rfl⟩ := σ.perm.surjective j
    refine congrArg σ.perm (h1 n q (σ.cornerImage c) i' j' (h.mapEnd a) ?_ ?_)
    · rw [hi.eq_side, h.mapEnd_side hq]
      exact L.isEdgeAt_side _ _ _
    · rw [hj.eq_side, h.mapEnd_side hq]
      exact L.isEdgeAt_side _ _ _
  · obtain ⟨q, σ, hq⟩ := h _ e
    obtain ⟨q', σ', hq'⟩ := h _ e'
    have hxc : K.map e (corner c) = K.map e' (corner c') := by
      obtain ⟨i, hi⟩ : K.side e c 0 ∈ K.endsAt e' c' := he ▸ ⟨0, K.isEdgeAt_side e c 0⟩
      rw [← K.origin_side e c 0, hi.eq_side, K.origin_side]
    obtain ⟨rfl, hd⟩ := h2 n q q' (σ.cornerImage c) (σ'.cornerImage c')
      (by rw [← h.image_endsAt hq, ← h.image_endsAt hq', he])
    have hback : ∀ (τ : CubeIsometry (n + 1)) (b : Fin (n + 1) → Bool) (u : unitInterval),
        τ.symm.apply (fun i => turn (τ.cornerImage b i) u) = fun i => turn (b i) u := by
      intro τ b u
      have hτ : τ.apply (fun i => turn (b i) u) = fun i => turn (τ.cornerImage b i) u := by
        funext i
        change turn (τ.flip i) (turn (b (τ.perm i)) u) = _
        rw [← turn_xor]
        rfl
      rw [← hτ, CubeIsometry.symm_apply]
    have hcorner : ∀ b : Fin (n + 1) → Bool, (fun i => turn (b i) (0 : unitInterval)) = corner b :=
      fun b => funext fun i => by cases hb : b i <;> simp [turn, corner, endPoint, hb]
    have heq := hf.eq_of_comp_eq ((K.map e).continuous.comp σ.symm.continuous_apply)
      ((K.map e').continuous.comp σ'.symm.continuous_apply)
      (funext fun x => by simp [hq, hq'])
      (fun i => turn (σ.cornerImage c i) 0) (by
        simp only [Function.comp_apply]
        rw [hback, hd, hback, hcorner, hcorner]
        exact hxc)
    have hval := congrFun heq fun i => turn (σ.cornerImage c i) oneThird
    simp only [Function.comp_apply] at hval
    rw [hback, hd, hback] at hval
    have hint : ∀ b : Fin (n + 1) → Bool, IsInterior fun i => turn (b i) oneThird := fun b i =>
      turn_mem_Ioo (b i) (t := oneThird) (by constructor <;> norm_num [oneThird])
    have key := K.eq_of_interior_eq (hint c) (hint c') hval
    simp only [Sigma.mk.injEq, true_and, heq_eq_eq, Prod.mk.injEq] at key
    refine ⟨key.1, funext fun i => ?_⟩
    have hi := congrArg Subtype.val (congrFun key.2 i)
    revert hi
    cases c i <;> cases c' i <;> simp [coe_turn, oneThird] <;> norm_num
  · obtain ⟨a₀, ha₀⟩ := hs
    have ho : ∀ a ∈ s, a.origin = a₀.origin := fun a ha => by
      by_cases hne : a = a₀
      · rw [hne]
      · exact (hp ha ha₀ hne).origin_eq
    obtain ⟨n, q, d, hqd⟩ := h3 (s.image h.mapEnd) ⟨_, Finset.mem_image_of_mem _ ha₀⟩ (by
      rw [Finset.coe_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact h.adjacent_mapEnd hf (hp ha hb fun hab => hne (congrArg h.mapEnd hab)))
    obtain ⟨e, c, hec⟩ := h.exists_endsAt_eq hf (s := (s : Set K.End)) ha₀ ho
      (by rw [hqd, Finset.coe_image])
    exact ⟨n, e, c, hec⟩

/-- A cube complex covering a special one is special. -/
theorem IsSpecial.of_isCoveringMap (hL : L.IsSpecial) (h : K.IsCombinatorialMap L f)
    (hf : IsCoveringMap f) : K.IsSpecial := by
  obtain ⟨hN, hT, hS, hD, hI⟩ := hL
  refine ⟨hN.of_isCoveringMap h hf, fun a ha => hT (h.mapEnd a) ?_, ?_, ?_, ?_⟩
  · rw [← h.mapEnd_reverse]
    exact h.mapEnd_parallel ha
  · rintro ⟨a, b, hab, hs⟩
    exact hS ⟨_, _, h.adjacent_mapEnd hf hab, h.mapEnd_sameHyperplane hs⟩
  · rintro ⟨a, b, hne, ho, hp, hn⟩
    exact hD ⟨_, _, fun he => hne (h.injOn_mapEnd hf _ rfl ho.symm he),
      by rw [h.origin_mapEnd, h.origin_mapEnd, ho], h.mapEnd_parallel hp,
      fun he => hn (h.adjacent_of_mapEnd hf ho he)⟩
  · rintro ⟨a, b, a', b', -, ⟨hadj, ha, hb⟩, ho, hn⟩
    refine hI ⟨_, _, _, _, fun hs => hS ⟨_, _, h.adjacent_mapEnd hf hadj, ?_⟩,
      ⟨h.adjacent_mapEnd hf hadj, h.mapEnd_sameHyperplane ha, h.mapEnd_sameHyperplane hb⟩,
      by rw [h.origin_mapEnd, h.origin_mapEnd, ho],
      fun he => hn (h.adjacent_of_mapEnd hf ho he)⟩
    have he := sameHyperplane_equivalence (K := L)
    exact he.trans (he.trans (he.symm (h.mapEnd_sameHyperplane ha)) hs)
      (h.mapEnd_sameHyperplane hb)

end CubeComplex

end
