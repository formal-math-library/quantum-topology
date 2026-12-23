import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChartGluing
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.BlockClosure
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotChart

/-!
# Surgery on Y-graphs in slots of time

In a closed word followed by straight strands each slot of time holds a copy of the model box. By
surgery on the Y-graphs of a set of slots, the identity away from the boxes, the straight strands
in these slots become the track of the model.

## Main definitions

* `Canon.YGraphModel.slotMotion`: the track in a set of slots.
* `Canon.YGraphModel.slotPoint`: the closed curves, over one period.
* `Canon.YGraphModel.slotYGraph`: the Y-graph of a slot, in the sphere.

## Main results

* `Canon.YGraphModel.IsBoxModel.isYGraphFamily_slotYGraph`
* `Canon.YGraphModel.IsBoxModel.exists_slotGluing`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

namespace Canon.YGraphModel

open StrandSystem
open UnknotTube (V)
open BraidWord (track)
open SphereThree (northPole)

variable {N n d : ℕ} {e : V → V} {θ σ : Bool × Fin 3 → Circle × ℂ → V} {ψ : V → V} {K : Set V}
  {U : Track 3} {J : BraidWord 3}

namespace IsBoxModel

variable (h : IsBoxModel e θ σ ψ K U J)

include h

/-- The point of a line in the box is off the cores of the surgery. -/
theorem boxPoint_notMem_core (q : Fin 3) (t : ℝ) (c : Bool × Fin 3) :
    boxPoint (base q) t ∉ coreCircle (e ∘ θ c) := by
  rintro ⟨z, hz⟩
  exact (h.mem_box _ ((h.isStandardTubes.1 c).2 (mem_range_self _))).2 q t hz

/-- The track of the model stays in the box while it moves. -/
theorem boxPoint_track_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (q : Fin 3) :
    boxPoint (U.point q t) t ∈ box := by
  rw [← h.map_line q t]
  by_cases hK : boxPoint (base q) t ∈ K
  · exact h.subset_box (h.gluing.mem_support h.range_subset h.fix hK
      (h.boxPoint_notMem_core q t))
  · rw [h.fix _ hK]
    refine ⟨⟨?_, ?_⟩, by simp [boxPoint, base], ht⟩ <;>
      fin_cases q <;> norm_num [boxPoint, base]

theorem track_eq_base (q : Fin 3) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : U.point q t = base q := by
  rcases ht with ht | ht
  · exact U.before q t ht
  · rw [U.after q t (h.len_le.trans ht), h.perm_eq]
    rfl

end IsBoxModel

/-- The track `U` in the slots of `S`, rest in the others. -/
def slotMotion (U : Track 3) (S : Finset (Fin d)) (k : Fin d) (q : Fin 3) (t : ℝ) : ℝ × ℝ :=
  if k ∈ S then U.point q t else base q

theorem slotMotion_empty (U : Track 3) (k : Fin d) (q : Fin 3) (t : ℝ) :
    slotMotion U (∅ : Finset (Fin d)) k q t = base q :=
  if_neg (Finset.notMem_empty k)

theorem IsBoxModel.isBlockMotion_slotMotion (h : IsBoxModel e θ σ ψ K U J)
    (S : Finset (Fin d)) :
    IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) (slotMotion U S) d := by
  refine isBlockMotion_slots (fun k q => ?_) (fun k q t ht => ?_) (fun k t => ?_)
    fun k q t h₀ h₁ => ?_
  all_goals by_cases hk : k ∈ S
  · exact (show slotMotion U S k q = U.point q from funext fun t => if_pos hk) ▸ U.contDiff q
  · exact (show slotMotion U S k q = fun _ => base q from funext fun t =>
        if_neg hk) ▸ contDiff_const
  · simpa [slotMotion, hk] using h.track_eq_base q ht
  · simp [slotMotion, hk]
  · simpa [slotMotion, hk] using U.injective t
  · simpa [slotMotion, hk] using base_injective
  · simpa [slotMotion, hk, boxPoint] using (h.boxPoint_track_mem ⟨h₀, h₁⟩ q).1
  · rw [slotMotion, if_neg hk]
    constructor <;> fin_cases q <;> norm_num [base]

/-- Where a point of the word followed by the motions is at the time `x` of one period. -/
def slotPoint (n : ℕ) (v : BraidWord N) (F : Fin d → Fin 3 → ℝ → ℝ × ℝ) (p : Fin N) (x : ℝ) :
    ℝ × ℝ :=
  (track v).point p (x * (v.length + d + 1)) +
    (blockPoint n (fun k : Fin d => (k : ℝ)) F ((track v).perm p)
      (x * (v.length + d + 1) - v.length) - base ((track v).perm p))

theorem sweep_slotSystem_point (hN : n + 3 * d ≤ N) (v : BraidWord N)
    {F : Fin d → Fin 3 → ℝ → ℝ × ℝ}
    (hF : IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d) (p : Fin N) (x : ℝ) :
    sweep x ((slotSystem hN v hF).point p x) =
      sweep (Int.fract x) (slotPoint n v F (((track v).perm ^ ⌊x⌋) p) (Int.fract x)) := by
  conv_lhs => arg 1; rw [← Int.fract_add_floor x]
  rw [sweep_add_int]
  simp [slotSystem, Track.close, repeatPoint, Track.appendAt, blockTrack, slotPoint]

/-- The chart of the slot `k` of the closed word. -/
def slotChart (n : ℕ) (v : BraidWord N) (d : ℕ) (k : Fin d) (p : V) : SphereThree :=
  toSphereThree (slotMap (n + 3 * k) (v.length + k) (v.length + d + 1) p)

theorem isPositiveEmbeddingOn_slotChart (n : ℕ) (v : BraidWord N) (k : Fin d) :
    Clasper.IsPositiveEmbeddingOn (ManifoldOrientation.sphere 3) box (slotChart n v d k) :=
  (isPositiveEmbeddingOn_slotMap _ (by positivity) (by positivity)
    (by linarith [show (k : ℝ) + 1 ≤ d by exact_mod_cast k.isLt])).comp_on isOpen_box isOpen_univ
      (fun _ _ => mem_univ _) isPositiveEmbeddingOn_toSphereThree

theorem disjoint_slotChart (n : ℕ) (v : BraidWord N) :
    Pairwise fun j k : Fin d => Disjoint (slotChart n v d j '' box) (slotChart n v d k '' box) := by
  intro j k hjk
  have hb : ∀ i : Fin d, (i : ℝ) + 1 ≤ d := fun i => by exact_mod_cast i.isLt
  rw [show ∀ i : Fin d, slotChart n v d i '' box = toSphereThree ''
      (slotMap (n + 3 * i) (v.length + i) (v.length + d + 1) '' box) from
    fun i => (image_image toSphereThree _ box).symm,
    show ∀ i : Fin d, slotChart n v d i '' box = toSphereThree ''
      (slotMap (n + 3 * i) (v.length + i) (v.length + d + 1) '' box) from
    fun i => (image_image toSphereThree _ box).symm]
  refine (disjoint_image_iff toSphereThree_injective).2 (disjoint_slotMap (by positivity)
    (by positivity) (by linarith [hb j]) (by positivity) (by linarith [hb k]) ?_)
  rcases lt_or_gt_of_ne hjk with hl | hl
  · left
    linarith [show (j : ℝ) + 1 ≤ k from by exact_mod_cast (show (j : ℕ) + 1 ≤ k from hl)]
  · right
    linarith [show (k : ℝ) + 1 ≤ j from by exact_mod_cast (show (k : ℕ) + 1 ≤ j from hl)]

/-- A point of a closed curve is that of a moving line in a slot or is the same for all motions
and outside the slots. -/
theorem slotPoint_cases (hN : n + 3 * d ≤ N) (v : BraidWord N) (p : Fin N) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    (∃ (k : Fin d) (q : Fin 3) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
      ∀ F, IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d →
        toSphereThree (sweep x (slotPoint n v F p x)) = slotChart n v d k (boxPoint (F k q t) t)) ∨
    ∃ v₀ : ℝ × ℝ, (∀ F, IsBlockMotion (fun k : Fin d => (k : ℝ)) (fun _ => 1) F d →
        slotPoint n v F p x = v₀) ∧
      ∀ k, toSphereThree (sweep x v₀) ∉ slotChart n v d k '' box := by
  set L : ℝ := v.length + d + 1
  have hL : 0 < L := by positivity
  set s := x * L - v.length with hs
  have hb : ∀ k : Fin d, (v.length : ℝ) + k + 1 ≤ L := fun k => by
    linarith [show (k : ℝ) + 1 ≤ d by exact_mod_cast k.isLt]
  have hout : ∀ (v₀ : ℝ × ℝ) (k : Fin d), toSphereThree (sweep x v₀) ∈ slotChart n v d k '' box →
      s - k ∈ Ioo (0 : ℝ) 1 ∧ ∃ y ∈ box, v₀ = toBlock (n + 3 * k) (y 0, y 1) := fun v₀ k hm => by
    obtain ⟨y, hy, e⟩ := hm
    obtain ⟨hθ, hv⟩ := sweep_eq_of_mem (Ioo_subset_Ico_self (angle_mem hL (by positivity) (hb k)
      hy.2.2)) hx (toSphereThree_injective e)
    refine ⟨?_, y, hy, hv.symm⟩
    rw [show s - k = y 2 by rw [hs, ← hθ, div_mul_cancel₀ _ hL.ne']; ring]
    exact hy.2.2
  rcases le_or_gt s 0 with hs₀ | hs₀
  · -- in the word
    refine .inr ⟨(track v).point p (x * L), fun F hF => ?_, fun k hm => ?_⟩
    · simp only [slotPoint]
      rw [blockPoint_eq_base_of_outside hN hF (.inl hs₀), sub_self, add_zero]
    · linarith [(hout _ k hm).1.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hT : (track v).point p (x * L) = base ((track v).perm p) :=
    (track v).after p _ (show (v.length : ℝ) ≤ x * L by linarith)
  set p' := (track v).perm p
  have hpt : ∀ F : Fin d → Fin 3 → ℝ → ℝ × ℝ,
      slotPoint n v F p x = blockPoint n (fun k : Fin d => (k : ℝ)) F p' s := fun F => by
    show (track v).point p (x * L) + _ = _
    rw [hT, add_sub_cancel]
  by_cases hmv : ∃ k q, p' = blockPlace hN k q ∧ (k : ℝ) < s ∧ s < k + 1
  · -- a moving point
    obtain ⟨k, q, hp, h₁, h₂⟩ := hmv
    refine .inl ⟨k, q, s - k, ⟨by linarith, by linarith⟩, fun F _ => ?_⟩
    rw [hpt, hp, blockPoint_blockPlace, slotChart, slotMap_boxPoint]
    congr 2
    rw [eq_div_iff (show (v.length : ℝ) + d + 1 ≠ 0 from hL.ne'), hs]
    ring
  · -- a point at rest
    refine .inr ⟨base p', fun F hF => ?_, fun k hm => ?_⟩
    · rw [hpt]
      by_cases hp : ∃ k q, p' = blockPlace hN k q
      · obtain ⟨k, q, hp⟩ := hp
        rw [hp]
        refine blockPoint_eq_base hN hF ?_ q
        by_contra hc
        simp only [not_or, not_le] at hc
        exact hmv ⟨k, q, hp, hc.1, hc.2⟩
      · exact blockPoint_of_not hN _ _ (fun k q e => hp ⟨k, q, e⟩) _
    · obtain ⟨⟨h₁, h₂⟩, y, hy, hv⟩ := hout _ k hm
      have hy₁ := congrArg Prod.fst hv
      simp [base, toBlock] at hy₁
      have l : ((n + 3 * k : ℕ) : ℝ) < ((p' : ℕ) + 1 : ℕ) := by push_cast; linarith [hy.1.1]
      have u : (((p' : ℕ) + 1 : ℕ) : ℝ) < ((n + 3 * k + 4 : ℕ) : ℝ) := by
        push_cast; linarith [hy.1.2]
      rw [Nat.cast_lt] at l u
      exact hmv ⟨k, ⟨(p' : ℕ) - (n + 3 * k), by omega⟩,
        Fin.ext (by simp only [blockPlace]; omega), by linarith, by linarith⟩

/-- The Y-graph of the slot `k`, in the sphere. -/
def slotYGraph (e : V → V) (n : ℕ) (v : BraidWord N) (d : ℕ) (k : Fin d) (p : V) : SphereThree :=
  slotChart n v d k (e p)

/-- A Y-graph in space inside the source of a positive embedding is carried to a Y-graph. -/
theorem isYGraph_comp {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {W : Set V} {g : V → M} (hW : IsOpen W)
    (hg : Clasper.IsPositiveEmbeddingOn o W g) (he : IsYGraph (standardOrientation 3) e)
    (hm : ∀ p ∈ yGraphDomain, e p ∈ W) : IsYGraph o fun p => g (e p) := by
  have hl : ∀ p ∈ yGraphDomain, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (e p) := fun p hp =>
    isLocalDiffeomorphAt_of_injOn hW hg.2.1 hg.injOn
      (fun _ hy => (hg.preservesOrientationAt hy).bijective) (hm p hp)
  refine ⟨?_, fun p hp => (he.isLocalDiffeomorphAt p hp).comp _ _ (hl p hp), fun p hp => ?_⟩
  · have h' : IsOpenEmbedding fun p : yGraphDomain => (⟨e p, hm p p.2⟩ : W) :=
      IsOpenEmbedding.of_comp _ hW.isOpenEmbedding_subtypeVal he.isOpenEmbedding
    exact hg.1.comp h'
  · exact PreservesOrientationAt.comp (f := e) (g := g) (hg.preservesOrientationAt (hm p hp))
      (he.orientation p hp) ((hl p hp).mdifferentiableAt (by simp))
      ((he.isLocalDiffeomorphAt p hp).mdifferentiableAt (by simp))

namespace IsBoxModel

variable (h : IsBoxModel e θ σ ψ K U J) (hN : n + 3 * d ≤ N) (v : BraidWord N)

include h

theorem slotYGraph_image_subset (k : Fin d) :
    slotYGraph e n v d k '' yGraphDomain ⊆ slotChart n v d k '' box :=
  image_subset_iff.2 fun p hp => mem_image_of_mem _ (h.mem_box p hp).1

/-- The model chart put in a slot is a Y-graph of the sphere. -/
theorem isYGraph_slotYGraph (k : Fin d) :
    IsYGraph (ManifoldOrientation.sphere 3) (slotYGraph e n v d k) :=
  isYGraph_comp (g := slotChart n v d k) isOpen_box
      (isPositiveEmbeddingOn_slotChart n v k) h.isYGraph
    fun p hp => (h.mem_box p hp).1

/-- The Y-graphs of the slots form a family. -/
theorem isYGraphFamily_slotYGraph :
    IsYGraphFamily (ManifoldOrientation.sphere 3) (slotYGraph e n v d) where
  yGraph := h.isYGraph_slotYGraph v
  disjoint j k hjk :=
    (disjoint_slotChart n v hjk).mono (h.slotYGraph_image_subset v j)
      (h.slotYGraph_image_subset v k)

/-- The closed word followed by straight strands is off the Y-graphs. -/
theorem slotPoint_notMem_yGraph (hN : n + 3 * d ≤ N) (p : Fin N) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (k : Fin d) :
    toSphereThree (sweep x (slotPoint n v (slotMotion U (∅ : Finset (Fin d))) p x)) ∉
      slotYGraph e n v d k '' yGraphDomain := by
  have h₀ := h.isBlockMotion_slotMotion (d := d) ∅
  rcases slotPoint_cases hN v p hx with ⟨j, q, t, ht, hj⟩ | ⟨v₀, hv₀, hout⟩
  · rw [hj _ h₀, slotMotion_empty]
    rintro ⟨y, hy, ey⟩
    have hbox : boxPoint (base q) t ∈ box := by
      refine ⟨⟨?_, ?_⟩, by simp [boxPoint, base], ht⟩ <;>
        fin_cases q <;> norm_num [boxPoint, base]
    obtain rfl : k = j := by
      by_contra hkj
      exact disjoint_left.1 (disjoint_slotChart n v hkj)
        (mem_image_of_mem _ (h.mem_box y hy).1) ⟨_, hbox, ey.symm⟩
    exact (h.mem_box y hy).2 q t
      ((isPositiveEmbeddingOn_slotChart n v k).injOn (h.mem_box y hy).1 hbox ey)
  · rw [hv₀ _ h₀]
    exact fun hm => hout k (h.slotYGraph_image_subset v k hm)

/-- Surgery on the Y-graphs of the slots in `S` gives the sphere back and makes the straight
strands in these slots the track of the model. -/
theorem exists_slotGluing (hN : n + 3 * d ≤ N) (S : Finset (Fin d)) :
    ∃ σ' φ, IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
        (fun c : S × Bool × Fin 3 => slotYGraph e n v d c.1 ∘ θ c.2) σ' φ ∧
      (∀ (p : Fin N) (x : ℝ), x ∈ Ico (0 : ℝ) 1 →
        φ (toSphereThree (sweep x (slotPoint n v (slotMotion U (∅ : Finset (Fin d))) p x))) =
          toSphereThree (sweep x (slotPoint n v (slotMotion U S) p x))) ∧
      ∀ y, y ≠ northPole → (∀ c : S × Bool × Fin 3,
        y ∉ coreCircle (slotYGraph e n v d c.1 ∘ θ c.2)) → φ y ≠ northPole := by
  obtain ⟨G, hG, hGbox, hGid⟩ := exists_squeeze h.isCompact h.subset_box
  set g : S → V → SphereThree := fun i => slotChart n v d i ∘ G
  have hg : ∀ i : S, Clasper.IsPositiveEmbeddingOn (ManifoldOrientation.sphere 3) univ (g i) :=
    fun i => hG.comp_on isOpen_univ isOpen_box (fun p _ => hGbox p)
      (isPositiveEmbeddingOn_slotChart n v i.1)
  have himage : ∀ i : S, g i '' K = slotChart n v d i '' K := fun i => by
    rw [image_comp, show G '' K = K from
      (image_congr fun p hp => hGid p hp).trans (image_id' K)]
  have hd : Pairwise fun i j : S => Disjoint (g i '' K) (g j '' K) := fun i j hij => by
    show Disjoint (g i '' K) (g j '' K)
    rw [himage, himage]
    exact (disjoint_slotChart n v (Subtype.coe_injective.ne hij)).mono (image_mono h.subset_box)
      (image_mono h.subset_box)
  obtain ⟨σ', φ, hgl, hmap, hfix⟩ := Clasper.IsPositiveEmbeddingOn.exists_gluing_family hg hd
    h.gluing h.isCompact h.range_subset h.fix
  have hτ : (fun c : S × Bool × Fin 3 => g c.1 ∘ (e ∘ θ c.2)) =
      fun c => slotYGraph e n v d c.1 ∘ θ c.2 := funext fun c => funext fun z => by
    show slotChart n v d c.1 (G (e (θ c.2 z))) = slotChart n v d c.1 (e (θ c.2 z))
    rw [hGid (e (θ c.2 z)) (h.range_subset c.2 ⟨z, rfl⟩)]
  refine ⟨σ', φ, hτ ▸ hgl, fun p x hx => ?_, fun y hy hcore => ?_⟩
  · have h₀ := h.isBlockMotion_slotMotion (d := d) ∅
    have hS := h.isBlockMotion_slotMotion S
    rcases slotPoint_cases hN v p hx with ⟨k, q, t, ht, hk⟩ | ⟨v₀, hv₀, hout⟩
    · rw [hk _ h₀, hk _ hS, slotMotion_empty]
      have hbox : boxPoint (base q) t ∈ box := by
        refine ⟨⟨?_, ?_⟩, by simp [boxPoint, base], ht⟩ <;>
          fin_cases q <;> norm_num [boxPoint, base]
      have hmiss : ∀ i : S, (i : Fin d) ≠ k →
          slotChart n v d k (boxPoint (base q) t) ∉ g i '' K := fun i hi hm => by
        rw [himage] at hm
        exact disjoint_left.1 (disjoint_slotChart n v hi) (image_mono h.subset_box hm)
          (mem_image_of_mem _ hbox)
      by_cases hkS : k ∈ S
      · rw [slotMotion, if_pos hkS, ← h.map_line q t]
        by_cases hK : boxPoint (base q) t ∈ K
        · have hψK := h.gluing.mem_support h.range_subset h.fix hK (h.boxPoint_notMem_core q t)
          have hm := hmap ⟨k, hkS⟩ _ (h.boxPoint_notMem_core q t) fun j hj => by
            show slotChart n v d k (G (boxPoint (base q) t)) ∉ _
            rw [hGid _ hK]
            exact hmiss j fun e => hj (Subtype.ext e)
          simpa [g, hGid _ hK, hGid _ hψK] using hm
        · rw [h.fix _ hK]
          refine hfix _ fun i hm => ?_
          by_cases hik : (i : Fin d) = k
          · rw [himage, hik] at hm
            obtain ⟨y, hy, ey⟩ := hm
            exact hK ((isPositiveEmbeddingOn_slotChart n v k).injOn (h.subset_box hy) hbox ey ▸ hy)
          · exact hmiss i hik hm
      · rw [slotMotion, if_neg hkS]
        exact hfix _ fun i => hmiss i fun e => hkS (e ▸ i.2)
    · rw [hv₀ _ h₀, hv₀ _ hS]
      exact hfix _ fun i hm => hout i (image_mono h.subset_box (himage i ▸ hm))
  · by_cases hin : ∃ i, y ∈ g i '' K
    · obtain ⟨i, p, hp, rfl⟩ := hin
      have hpc : ∀ c, p ∉ coreCircle (e ∘ θ c) := fun c ⟨z, hz⟩ => hcore (i, c) ⟨z, by
        rw [← congrFun hτ (i, c)]
        exact congrArg (g i) hz⟩
      rw [hmap i p hpc fun j hj hm => disjoint_left.1 (hd hj) hm (mem_image_of_mem _ hp)]
      exact toSphereThree_ne_northPole _
    · rw [hfix y fun i hm => hin ⟨i, hm⟩]
      exact hy

end IsBoxModel

end Canon.YGraphModel

end
