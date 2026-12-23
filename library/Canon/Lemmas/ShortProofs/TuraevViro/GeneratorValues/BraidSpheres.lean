/-
The two tree spheres left by erasing either edge to a branch that crosses its neighbour.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorSpheres
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidTree

/-!
# The tree spheres of a braiding

A decomposition has a 2-cell that runs from `K` around the branch `b` to `L'` and through `a`, and
one that runs from `K'` through the edge `U` with the branch `c` to `L`, every disc being bounded
by one loop at a leaf of a branch.  Erasing the edge of `L` leaves the tree sphere with the
branches in the order `b`, `c`, `a`, erasing the edge of `K` the one with the order `c`, `b`, `a`.

## Main results

* `crossingEnds`, `crossingLeaves`: the far ends and the leaves of the branches.
* `vert_crossing`: the ends of the edges.
* `isTreeSphere_uncrossed`, `isTreeSphere_crossed`: the two tree spheres.
-/

universe v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet TreeShape

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {o : Orientation M} {o' : Orientation M'}
  {baseX : F → D} {base' : F' → D'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Y' : F' → Option (Center C)} {b c a : TreeShape} {K L U : D}

/-- The far ends of the edges in the three branches. -/
def crossingEnds (M : CombinatorialMapB D V E F) (b c a : TreeShape) (K L U : D) : List V :=
  (b.spikes (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) ++
    c.spikes (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) ++
    a.spikes (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L))).map
      fun i => M.vert (M.flip i)

/-- The leaves of the three branches. -/
def crossingLeaves (M : CombinatorialMapB D V E F) (b c a : TreeShape) (K L U : D) : List D :=
  b.leaves (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) ++
    c.leaves (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) ++
    a.leaves (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L))

variable (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) K = b.len (a.len 0 + 1) + 1)
  (hL : b.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) = M.flip L)
  (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip K) = c.len 2 + 2)
  (hU : (M.rot⁻¹ * M.flip) (M.flip K) = U)
  (hU' : c.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) = M.flip U)
  (hl : (M.rot⁻¹ * M.flip) (M.flip U) = L)
  (hb₀ : b.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) K))
  (hc₀ : c.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) U))
  (ha₀ : a.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) (M.flip L)))
  (hd : ∀ i ∈ crossingLeaves M b c a K L U, walk M (M.flip i) = [M.flip i])
  (hcov : ∀ f, f = M.face K ∨ f = M.face (M.flip K) ∨
    ∃ i ∈ crossingLeaves M b c a K L U, M.face (M.flip i) = f)
  (hnd : (M.vert (M.flip K) :: M.vert (M.flip U) :: crossingEnds M b c a K L U).Nodup)
  (hfar : ∀ p, p ∈ M.vert (M.flip K) :: M.vert (M.flip U) :: crossingEnds M b c a K L U ↔
    p ≠ M.vert K)

include hn hL hm hU hU' hl in
/-- The ends of the edges. -/
theorem vert_crossing :
    M.vert U = M.vert K ∧ M.vert L = M.vert K ∧ M.vert (M.flip L) = M.vert (M.flip K) ∧
      M.face L = M.face (M.flip K) ∧ M.face (M.flip L) = M.face K := by
  obtain ⟨hwK, -, -, hwk, -, hsLK⟩ := walks_braid hn hL hm hU hU' hl
  have hvU : M.vert U = M.vert K := by
    rw [← hU, ← vert_flip_eq_vert_next, M.flip_flip]
  have hvL : M.vert L = M.vert K := by
    rw [← hl, ← vert_flip_eq_vert_next, M.flip_flip, hvU]
  refine ⟨hvU, hvL, ?_, (mem_walk_iff M _ _).1 (by rw [hwk]; simp),
    (mem_walk_iff M _ _).1 (by rw [hwK]; simp)⟩
  rw [vert_flip_eq_vert_next, hsLK]

include hn hL hm hU hU' hl hb₀ hc₀ ha₀ hd hcov hnd hfar in
/-- **The tree sphere with the branches uncrossed.** -/
theorem isTreeSphere_uncrossed (hc : EraseCompatible M M' ι L o o' baseX base')
    {base'' : F' → D'} (hb : ∀ f, M'.face (base'' f) = f) {f₁ : F'} (hY : Y' f₁ = none)
    (hf : hc.1.faceMap (M.face L) = f₁) (hK : ι (base'' f₁) = K) :
    IsTreeSphere M' base'' Y' f₁ (spike b (spike c a)) := by
  obtain ⟨-, -, -, hfL, hfl⟩ := vert_crossing hn hL hm hU hU' hl
  obtain ⟨-, -, hwl, -, hwL, hsLK⟩ := walks_braid hn hL hm hU hU' hl
  set s := ⇑(M.rot⁻¹ * M.flip) with hs
  set Lb := List.iterate s (s K) (b.len 0) with hLb
  set Lc := List.iterate s (s U) (c.len 0) with hLc
  set La := List.iterate s (s (M.flip L)) (a.len 0) with hLa
  replace hsLK : s L = M.flip K := hsLK
  have hx : ι (base' f₁) = (M.rot⁻¹ * M.flip) L := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hT : (walk M L).tail ++ (walk M (M.flip L)).tail =
      (M.flip K :: U :: (Lc ++ [M.flip U])) ++ (La ++ K :: Lb) := by
    rw [hwL, hwl]
    rfl
  have hN : ((walk M L).tail ++ (walk M (M.flip L)).tail).length =
      c.len 0 + (a.len 0 + (b.len 0 + 1) + 1) + 1 + 1 := by
    rw [hT, hLa, hLb, hLc]
    simp
  obtain ⟨hl₁, hwrap⟩ := EraseCompatible.iterate_new_eq hc f₁ hx hσ hN
  rw [hT, show (M.rot⁻¹ * M.flip) L = M.flip K from hsLK] at hl₁
  rw [show (M.rot⁻¹ * M.flip) L = M.flip K from hsLK] at hwrap
  change M.flip K :: σ (M.flip K) :: List.iterate σ (σ (σ (M.flip K))) _ =
    M.flip K :: U :: ((Lc ++ [M.flip U]) ++ (La ++ K :: Lb)) at hl₁
  obtain ⟨-, hl₁⟩ := List.cons.inj hl₁
  obtain ⟨hσk, hl₁⟩ := List.cons.inj hl₁
  rw [hσk, List.append_assoc] at hl₁
  obtain ⟨hsc, hcl, hrest⟩ := iterate_segment (m := a.len 0 + (b.len 0 + 1)) hl₁
  obtain ⟨hsa, hK', hlb⟩ := iterate_segment (m := b.len 0) hrest
  have hsb : ∀ m < b.len 0, σ^[m] (σ K) = s^[m] (s K) := fun m hm' =>
    iterate_eq_of_list_eq hlb hm'
  have hbl : b.last σ (σ K) = M.flip K := by
    rw [show c.len 0 + (a.len 0 + (b.len 0 + 1) + 1) + 1 + 1 =
      (b.len 0 + 1) + (a.len 0 + ((c.len 0 + 1 + 1) + 1)) by omega,
      Function.iterate_add_apply σ (b.len 0 + 1), Function.iterate_add_apply σ (a.len 0),
      Function.iterate_succ_apply' σ (c.len 0 + 1 + 1), Function.iterate_succ_apply σ (c.len 0 + 1),
      hσk, Function.iterate_succ_apply σ (c.len 0), hcl, hK',
      Function.iterate_succ_apply σ (b.len 0), b.iterate_len] at hwrap
    exact hwrap
  have hcl' : c.last σ (σ U) = M.flip U := (c.iterate_len σ 0 (σ U)).symm.trans hcl
  have hleaves : (spike b (spike c a)).leaves σ K = crossingLeaves M b c a K L U := by
    simp only [leaves, hbl, hσk, hcl', crossingLeaves]
    rw [← map_leaves σ s id b 0 hsb, ← map_leaves σ s id c 0 hsc, ← map_leaves σ s id a 0 hsa]
    simp
  have hspikes : (spike b (spike c a)).spikes σ K =
      K :: (b.spikes s (s K) ++ U :: (c.spikes s (s U) ++ a.spikes s (s (M.flip L)))) := by
    simp only [spikes, hbl, hσk, hcl']
    rw [← map_spikes σ s id b 0 hsb, ← map_spikes σ s id c 0 hsc, ← map_spikes σ s id a 0 hsa]
    simp
  have hperm : (((spike b (spike c a)).spikes σ K).map fun i => M.vert (M.flip i)).Perm
      (M.vert (M.flip K) :: M.vert (M.flip U) :: crossingEnds M b c a K L U) := by
    classical
    rw [hspikes, List.perm_iff_count]
    intro x
    simp only [crossingEnds, ← hs, List.map_cons, List.map_append, List.count_cons,
      List.count_append]
    omega
  refine isTreeSphere_of_erase_steps hc hb hY hf hK hσ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hN]
    simp only [len]
    rw [len_eq_add c, len_eq_add b (c.len (a.len 0 + 1) + 1 + 1), len_eq_add c (a.len 0 + 1)]
    omega
  · simp only [Paired, hbl, hσk, hcl']
    have hpair := paired_of_map σ s id (fl := ⇑M.flip) (fl' := ⇑M.flip) Function.injective_id
      fun _ => rfl
    exact ⟨hpair b 0 hsb hb₀, ⟨hpair c 0 hsc hc₀, hpair a 0 hsa ha₀, trivial⟩, trivial⟩
  · rw [hleaves]; exact hd
  · rw [hwL]; simp
  · rw [hwl]; simp
  · rw [hleaves, hfL, hfl]
    intro f
    rcases hcov f with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact hperm.nodup_iff.2 hnd
  · intro p
    rw [hperm.mem_iff, hfar]

include hn hL hm hU hU' hl hb₀ hc₀ ha₀ hd hcov hnd hfar in
/-- **The tree sphere with the branches crossed.** -/
theorem isTreeSphere_crossed (hc : EraseCompatible M M' ι (M.flip K) o o' baseX base') {f₂ : F'}
    (hY : Y' f₂ = none) (hf : hc.1.faceMap (M.face (M.flip K)) = f₂) :
    IsTreeSphere M' base' Y' f₂ (spike c (spike b a)) := by
  obtain ⟨hvU, -, hvl, -, -⟩ := vert_crossing hn hL hm hU hU' hl
  obtain ⟨hwK, hW, -, hwk, -, -⟩ := walks_braid hn hL hm hU hU' hl
  set s := ⇑(M.rot⁻¹ * M.flip) with hs
  set Lb := List.iterate s (s K) (b.len 0)
  set Lc := List.iterate s (s U) (c.len 0) with hLc
  set La := List.iterate s (s (M.flip L)) (a.len 0)
  have hx : ι (base' f₂) = (M.rot⁻¹ * M.flip) (M.flip K) := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hT : (walk M (M.flip K)).tail ++ (walk M (M.flip (M.flip K))).tail =
      U :: (Lc ++ M.flip U :: L :: (Lb ++ M.flip L :: La)) := by
    rw [hwk, M.flip_flip, hwK]
    simp
  have hN : ((walk M (M.flip K)).tail ++ (walk M (M.flip (M.flip K))).tail).length =
      c.len 0 + (b.len (a.len 0 + 1) + 1 + 1) + 1 := by
    rw [hT, ← hW, hLc]
    simp
  obtain ⟨hl₂, -⟩ := EraseCompatible.iterate_new_eq hc f₂ hx hσ hN
  rw [hT, show (M.rot⁻¹ * M.flip) (M.flip K) = U from hU] at hl₂
  change U :: List.iterate σ (σ U) (c.len 0 + (b.len (a.len 0 + 1) + 1 + 1)) =
    U :: (Lc ++ _) at hl₂
  obtain ⟨hsc, hcl, hrest⟩ := iterate_segment (List.cons.inj hl₂).2
  change σ (M.flip U) :: List.iterate σ (σ (σ (M.flip U))) (b.len (a.len 0 + 1)) = L :: _ at hrest
  obtain ⟨hσu, hrest⟩ := List.cons.inj hrest
  rw [hσu, ← hW] at hrest
  obtain ⟨hsb, hbl, hsa⟩ := b.branch_steps (σ := σ) (s := s) (n := a.len 0)
    (fun i hi => iterate_eq_of_list_eq hrest hi)
  rw [hL] at hbl hsa
  rw [hbl] at hsa
  have hcl' : c.last σ (σ U) = M.flip U := (c.iterate_len σ 0 (σ U)).symm.trans hcl
  have hleaves : (spike c (spike b a)).leaves σ U =
      c.leaves s (s U) ++ (b.leaves s (s K) ++ a.leaves s (s (M.flip L))) := by
    simp only [leaves, hcl', hσu, hbl]
    rw [← map_leaves σ s id b 0 hsb, ← map_leaves σ s id c 0 hsc, ← map_leaves σ s id a 0 hsa]
    simp
  have hmem : ∀ i, i ∈ (spike c (spike b a)).leaves σ U ↔ i ∈ crossingLeaves M b c a K L U :=
    fun i => by
      rw [hleaves, crossingLeaves]
      simp only [List.mem_append]
      tauto
  have hspikes : (spike c (spike b a)).spikes σ U =
      U :: (c.spikes s (s U) ++ L :: (b.spikes s (s K) ++ a.spikes s (s (M.flip L)))) := by
    simp only [spikes, hcl', hσu, hbl]
    rw [← map_spikes σ s id b 0 hsb, ← map_spikes σ s id c 0 hsc, ← map_spikes σ s id a 0 hsa]
    simp
  have hperm : (((spike c (spike b a)).spikes σ U).map fun i => M.vert (M.flip i)).Perm
      (M.vert (M.flip K) :: M.vert (M.flip U) :: crossingEnds M b c a K L U) := by
    classical
    rw [hspikes, List.perm_iff_count]
    intro x
    simp only [crossingEnds, ← hs, List.map_cons, List.map_append, List.count_cons,
      List.count_append, hvl]
    omega
  refine isTreeSphere_of_erase_steps hc hc.2.2.2.2.1 hY hf (hx.trans hU) hσ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hN]
    simp only [len]
    rw [len_eq_add c (b.len (a.len 0 + 1) + 1 + 1)]
  · simp only [Paired, hcl', hσu, hbl]
    have hpair := paired_of_map σ s id (fl := ⇑M.flip) (fl' := ⇑M.flip) Function.injective_id
      fun _ => rfl
    exact ⟨hpair c 0 hsc hc₀, ⟨hpair b 0 hsb hb₀, hpair a 0 hsa ha₀, trivial⟩, trivial⟩
  · exact fun i hi => hd i ((hmem i).1 hi)
  · rw [hwk]; simp
  · rw [M.flip_flip, hwK]; simp
  · rw [M.flip_flip]
    intro f
    rcases hcov f with h | h | ⟨i, hi, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨i, (hmem i).2 hi, h⟩)
  · exact hperm.nodup_iff.2 hnd
  · intro p
    rw [hperm.mem_iff, hfar, hvU]

end ShortProofs.TuraevViroExtended
