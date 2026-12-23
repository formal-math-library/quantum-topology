/-
The two tree spheres left by erasing a side of the triangle between two slid trees.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistSpheres

/-!
# The tree spheres of a slide

A decomposition has a triangle with the sides `flip L`, `P`, `Q` and a 2-cell that runs from `L`
through three branches of plane trees, every disc being bounded by one loop at a leaf of a branch.
Erasing the edge of `L` leaves the tree sphere of the nested shape, erasing that of `Q` the tree
sphere of the shape with the branches beside each other.

## Main results

* `TreeShape.map_leaves`, `TreeShape.map_spikes`, `TreeShape.paired_of_map`: the darts of a word
  along a map of darts.
* `isTreeSphere_of_erase_steps`: a tree sphere from the steps along the merged 2-cell.
* `isTreeSphere_nested`, `isTreeSphere_beside`: the two tree spheres.
-/

universe v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet

namespace TreeShape

variable {ι ι' : Type t} (s : ι → ι) (s' : ι' → ι') (j : ι → ι')

/-- The leaves are carried to the leaves. -/
theorem map_leaves : ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'},
    (∀ m < T.len n, j (s^[m] i) = s'^[m] i') → (T.leaves s i).map j = T.leaves s' i'
  | nil, _, _, _, _ => rfl
  | leaf r, n, i, i', hj => by
    simp only [leaves, List.map_cons]
    exact congrArg₂ List.cons (hj 0 (by simp only [len]; omega))
      (map_leaves r n fun m hm => hj (m + 1) (by simp only [len]; omega))
  | spike a r, n, i, i', hj => by
    simp only [leaves, List.map_append]
    exact congrArg₂ (· ++ ·) (map_leaves a _ (map_branch s s' j hj))
      (map_leaves r n (map_rest s s' j hj))

/-- The first darts of the edges are carried to those of the edges. -/
theorem map_spikes : ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'},
    (∀ m < T.len n, j (s^[m] i) = s'^[m] i') → (T.spikes s i).map j = T.spikes s' i'
  | nil, _, _, _, _ => rfl
  | leaf r, n, i, i', hj =>
    map_spikes r n fun m hm => hj (m + 1) (by simp only [len]; omega)
  | spike a r, n, i, i', hj => by
    simp only [spikes, List.map_cons, List.map_append]
    exact congrArg₂ List.cons (hj 0 (by simp only [len]; omega))
      (congrArg₂ (· ++ ·) (map_spikes a _ (map_branch s s' j hj))
        (map_spikes r n (map_rest s s' j hj)))

/-- Branches that close up still do on the darts that are carried to them. -/
theorem paired_of_map {fl : ι → ι} {fl' : ι' → ι'} (hinj : Function.Injective j)
    (hfl : ∀ x, j (fl x) = fl' (j x)) : ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'},
    (∀ m < T.len n, j (s^[m] i) = s'^[m] i') → T.Paired s' fl' i' → T.Paired s fl i
  | nil, _, _, _, _, _ => trivial
  | leaf r, n, _, _, hj, hp =>
    paired_of_map hinj hfl r n (fun m hm => hj (m + 1) (by simp only [len]; omega)) hp
  | spike a r, n, i, i', hj, hp =>
    ⟨paired_of_map hinj hfl a _ (map_branch s s' j hj) hp.1,
      paired_of_map hinj hfl r n (map_rest s s' j hj) hp.2.1,
      hinj ((map_last s s' j a (r.len n) (map_branch s s' j hj)).trans
        (hp.2.2.trans ((congrArg fl' (hj 0 (by simp only [len]; omega))).symm.trans
          (hfl i).symm)))⟩

end TreeShape

open TreeShape

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {o : Orientation M} {o' : Orientation M'}
  {base : F → D} {base' : F' → D'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Y' : F' → Option (Center C)}

/-- A tree sphere left by an erasure, from the steps `σ` along the merged 2-cell on the darts of
the decomposition with the edge. -/
theorem isTreeSphere_of_erase_steps {d : D} (hc : EraseCompatible M M' ι d o o' base base')
    {base'' : F' → D'} {f₀ : F'} (hb : ∀ f, M'.face (base'' f) = f) (hY : Y' f₀ = none)
    (hf : hc.1.faceMap (M.face d) = f₀) {T : TreeShape} {i₀ : D} (hi : ι (base'' f₀) = i₀)
    {σ : D → D} (hσ : ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x))
    (hlen : ((walk M d).tail ++ (walk M (M.flip d)).tail).length = T.len 0)
    (hT : T.Paired σ M.flip i₀) (hd : ∀ i ∈ T.leaves σ i₀, walk M (M.flip i) = [M.flip i])
    (h₁ : (walk M d).length ≠ 1) (h₂ : (walk M (M.flip d)).length ≠ 1)
    (hcov : ∀ f, f = M.face d ∨ f = M.face (M.flip d) ∨
      ∃ i ∈ T.leaves σ i₀, M.face (M.flip i) = f)
    (hnd : ((T.spikes σ i₀).map fun i => M.vert (M.flip i)).Nodup)
    (hfar : ∀ p, p ∈ (T.spikes σ i₀).map (fun i => M.vert (M.flip i)) ↔ p ≠ M.vert i₀) :
    IsTreeSphere M' base'' Y' f₀ T := by
  subst hf
  set f₀ := hc.1.faceMap (M.face d)
  set s := ⇑(M'.rot⁻¹ * M'.flip) with hs
  set z := base'' f₀
  have hn : Function.minimalPeriod s z = T.len 0 := by
    have hw := congrArg List.length (hc.map_walk_new _ hc.new_faceMap)
    rw [List.length_map, walk, List.length_iterate, hlen] at hw
    obtain ⟨m, -, hm⟩ := ((M'.face_eq_iff _ _).1
      ((hc.2.2.2.2.1 f₀).trans (hb f₀).symm)).exists_pow_eq'
    rw [← Equiv.Perm.iterate_eq_pow] at hm
    rw [show z = _ from hm.symm, hs, Function.minimalPeriod_apply_iterate
      ((M'.rot⁻¹ * M'.flip).injective.mem_periodicPts _), hw]
  have hj : ∀ m < T.len 0, ι (s^[m] z) = σ^[m] i₀ := fun m _ => by
    rw [← hi]
    exact Function.Semiconj.iterate_right (fun y => (hσ y).symm) m z
  have hl := map_leaves s σ ι T 0 hj
  have hsp := map_spikes s σ ι T 0 hj
  refine ⟨hb, hY, hn, paired_of_map s σ ι hc.1.injective hc.1.flip_apply T 0 hj hT, ?_, ?_, ?_, ?_⟩
  · intro i hi'
    have hw := hd (ι i) (hl ▸ List.mem_map_of_mem hi')
    rw [← hc.1.flip_apply] at hw
    have hone := walk_eq_singleton_of_erase hc.1 (z := M'.flip i) rfl hw h₁ h₂
    have hm : base'' (M'.face (M'.flip i)) ∈ walk M' (M'.flip i) :=
      (mem_walk_iff M' _ _).2 (hb _)
    rw [hone, List.mem_singleton] at hm
    rw [hm, hone]
  · intro f hf
    obtain ⟨g, rfl⟩ := hc.1.faceMap_surjective f
    rcases hcov g with rfl | rfl | ⟨c, hc', rfl⟩
    · exact absurd rfl hf
    · exact absurd ((hc.1.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)) hf
    · rw [← hl] at hc'
      obtain ⟨i, hi', rfl⟩ := List.mem_map.1 hc'
      exact ⟨i, hi', by rw [← hc.1.faceMap_face, hc.1.flip_apply]⟩
  · rw [← hsp, List.map_map] at hnd
    refine List.Nodup.of_map hc.1.vertEquiv ?_
    rw [List.map_map]
    convert hnd using 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, hc.1.vertEquiv_vert, hc.1.flip_apply]
  · intro p
    rw [← List.mem_map_of_injective hc.1.vertEquiv.injective, List.map_map,
      ← hc.1.vertEquiv.injective.ne_iff, hc.1.vertEquiv_vert, hi, ← hfar, ← hsp, List.map_map]
    refine Eq.to_iff (congrArg (_ ∈ ·) (List.map_congr_left fun i _ => ?_))
    simp only [Function.comp_apply, hc.1.vertEquiv_vert, hc.1.flip_apply]

variable {a r c : TreeShape} {L P Q : D}

/-- The far ends of the edges in the three branches. -/
def branchEnds (M : CombinatorialMapB D V E F) (a r c : TreeShape) (L P Q : D) : List V :=
  (a.spikes (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) ++
    r.spikes (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) ++
    c.spikes (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip P))).map
      fun i => M.vert (M.flip i)

/-- The leaves of the three branches. -/
def branchLeaves (M : CombinatorialMapB D V E F) (a r c : TreeShape) (L P Q : D) : List D :=
  a.leaves (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) ++
    r.leaves (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) ++
    c.leaves (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip P))

variable (hΔ : walk M (M.flip L) = [M.flip L, P, Q])
  (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len (r.len (c.len 0 + 1) + 1) + 1)
  (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
  (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip Q)) = M.flip P)
  (ha : a.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) L))
  (hr : r.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) (M.flip Q)))
  (hc' : c.Paired (⇑(M.rot⁻¹ * M.flip)) M.flip ((M.rot⁻¹ * M.flip) (M.flip P)))
  (hd : ∀ i ∈ branchLeaves M a r c L P Q, walk M (M.flip i) = [M.flip i])
  (hcov : ∀ f, f = M.face L ∨ f = M.face (M.flip L) ∨
    ∃ i ∈ branchLeaves M a r c L P Q, M.face (M.flip i) = f)
  (hnd : (M.vert (M.flip L) :: M.vert (M.flip P) :: branchEnds M a r c L P Q).Nodup)
  (hfar : ∀ p, p ∈ M.vert (M.flip L) :: M.vert (M.flip P) :: branchEnds M a r c L P Q ↔
    p ≠ M.vert L)

include hΔ in
/-- The ends of the sides of the triangle. -/
theorem vert_triangle :
    M.vert P = M.vert L ∧ M.vert (M.flip Q) = M.vert (M.flip L) := by
  obtain ⟨h1, -, h3, -⟩ := steps_triangle hΔ
  refine ⟨?_, ?_⟩
  · rw [← h1, ← vert_flip_eq_vert_next, M.flip_flip]
  · rw [vert_flip_eq_vert_next, h3]

include hΔ hn hQ hP ha hr hc' hd hcov hnd hfar in
/-- **The tree sphere of the nested shape.** -/
theorem isTreeSphere_nested (hc : EraseCompatible M M' ι (M.flip L) o o' base base') {f₁ : F'}
    (hY : Y' f₁ = none) (hf : hc.1.faceMap (M.face (M.flip L)) = f₁) :
    IsTreeSphere M' base' Y' f₁ (spike (spike a r) c) := by
  set s := ⇑(M.rot⁻¹ * M.flip) with hs
  obtain ⟨hP₁, -, -, hT₁⟩ := steps_triangle hΔ
  obtain ⟨-, hT₂, -⟩ := tail_branches hn hQ hP
  obtain ⟨hvP, hvQ⟩ := vert_triangle hΔ
  have hx : ι (base' f₁) = (M.rot⁻¹ * M.flip) (M.flip L) := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hN : ((walk M (M.flip L)).tail ++ (walk M (M.flip (M.flip L))).tail).length =
      a.len (r.len (c.len 0 + 1) + 1) + 2 := by
    rw [hT₁, M.flip_flip, hT₂]
    simp
  obtain ⟨hl₁, -⟩ := EraseCompatible.iterate_new_eq hc f₁ hx hσ hN
  rw [hT₁, M.flip_flip, hT₂, hP₁] at hl₁
  change P :: σ P :: List.iterate σ (σ (σ P)) _ = P :: Q :: _ at hl₁
  obtain ⟨-, hl₁⟩ := List.cons.inj hl₁
  obtain ⟨hσP, hl₁⟩ := List.cons.inj hl₁
  rw [hσP] at hl₁
  have hseg : ∀ m < a.len (r.len (c.len 0 + 1) + 1), σ^[m] (σ Q) = s^[m] (s L) :=
    fun m hm => iterate_eq_of_list_eq hl₁ hm
  obtain ⟨hsa, hq, hrest⟩ := a.branch_steps hseg
  rw [hQ] at hq hrest
  rw [hq] at hrest
  obtain ⟨hsr, hp, hsc⟩ := r.branch_steps hrest
  rw [hP] at hp hsc
  rw [hp] at hsc
  have hleaves : (spike (spike a r) c).leaves σ P = branchLeaves M a r c L P Q := by
    simp only [leaves, last, hσP, hq, hp, branchLeaves]
    rw [← map_leaves σ s id a 0 hsa, ← map_leaves σ s id r 0 hsr,
      ← map_leaves σ s id c 0 hsc]
    simp
  have hspikes : (spike (spike a r) c).spikes σ P =
      P :: Q :: (a.spikes s (s L) ++ r.spikes s (s (M.flip Q)) ++ c.spikes s (s (M.flip P))) := by
    simp only [spikes, last, hσP, hq, hp]
    rw [← map_spikes σ s id a 0 hsa, ← map_spikes σ s id r 0 hsr,
      ← map_spikes σ s id c 0 hsc]
    simp
  have hperm : (((spike (spike a r) c).spikes σ P).map fun i => M.vert (M.flip i)).Perm
      (M.vert (M.flip L) :: M.vert (M.flip P) :: branchEnds M a r c L P Q) := by
    rw [hspikes, List.map_cons, List.map_cons, hvQ]
    exact List.Perm.swap _ _ _
  refine isTreeSphere_of_erase_steps hc hc.2.2.2.2.1 hY hf (hx.trans hP₁) hσ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hN]
    simp only [len]
  · simp only [Paired, last, hσP, hq, hp]
    have hpair := paired_of_map σ s id (fl := ⇑M.flip) (fl' := ⇑M.flip) Function.injective_id
      fun _ => rfl
    exact ⟨⟨hpair a 0 hsa ha,
      hpair r 0 hsr hr, trivial⟩,
      hpair c 0 hsc hc', trivial⟩
  · rw [hleaves]; exact hd
  · rw [hΔ]; simp
  · rw [M.flip_flip, walk, List.length_iterate, hn, len_eq_add a]
    omega
  · rw [hleaves, M.flip_flip]
    intro f
    rcases hcov f with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact hperm.nodup_iff.2 hnd
  · intro p
    rw [hperm.mem_iff, hfar, hvP]

include hΔ hn hQ hP ha hr hc' hd hcov hnd hfar in
/-- **The tree sphere with the branches beside each other.** -/
theorem isTreeSphere_beside (hc : EraseCompatible M M' ι Q o o' base base')
    {base'' : F' → D'} (hb : ∀ f, M'.face (base'' f) = f) {f₂ : F'}
    (hY : Y' f₂ = none) (hf : hc.1.faceMap (M.face Q) = f₂) (hL : ι (base'' f₂) = L) :
    IsTreeSphere M' base'' Y' f₂ (spike a (spike r c)) := by
  set s := ⇑(M.rot⁻¹ * M.flip) with hs
  obtain ⟨hlP, hPQ, hQl, -⟩ := steps_triangle hΔ
  replace hlP : s (M.flip L) = P := hlP
  replace hPQ : s P = Q := hPQ
  replace hQl : s Q = M.flip L := hQl
  obtain ⟨-, -, hR⟩ := tail_branches hn hQ hP
  replace hR : s^[r.len (c.len 0 + 1)] (s (M.flip Q)) = L := hR
  have hper : ∀ (m : ℕ) (x : D), Function.minimalPeriod s (s^[m] x) = Function.minimalPeriod s x :=
    fun m x => Function.minimalPeriod_apply_iterate
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts x) m
  have hsQ : s^[2] (M.flip L) = Q := (congrArg s hlP).trans hPQ
  have hsq : s^[a.len 0 + 1] L = M.flip Q :=
    (Function.iterate_succ_apply s _ L).trans ((a.iterate_len s 0 (s L)).trans hQ)
  have h3 : Function.minimalPeriod s (M.flip L) = 3 := by
    have := congrArg List.length hΔ
    rwa [List.length_iterate] at this
  have hwQ : walk M Q = [Q, M.flip L, P] := by
    rw [walk, ← hsQ, hper, h3, hsQ]
    change [Q, s Q, s (s Q)] = _
    rw [hQl, hlP]
  have hwq : (walk M (M.flip Q)).tail =
      List.iterate s (s (M.flip Q)) (a.len (r.len (c.len 0 + 1) + 1)) := by
    rw [walk, ← hsq, hper, hn, hsq]
    rfl
  have hfQ : M.face Q = M.face (M.flip L) := (M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; exact hQl⟩
  have hfq : M.face (M.flip Q) = M.face L := by
    refine ((M.face_eq_iff _ _).2 ⟨(a.len 0 + 1 : ℕ), ?_⟩).symm
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact hsq
  obtain ⟨hvP, hvQ⟩ := vert_triangle hΔ
  have hx : ι (base' f₂) = (M.rot⁻¹ * M.flip) Q := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hT : (walk M Q).tail ++ (walk M (M.flip Q)).tail =
      M.flip L :: P :: List.iterate s (s (M.flip Q)) (a.len (r.len (c.len 0 + 1) + 1)) := by
    rw [hwQ, hwq]
    rfl
  have hN : ((walk M Q).tail ++ (walk M (M.flip Q)).tail).length =
      a.len (r.len (c.len 0 + 1) + 1) + 2 := by
    rw [hT]
    simp
  obtain ⟨hl₂, hwrap⟩ := EraseCompatible.iterate_new_eq hc f₂ hx hσ hN
  rw [hT, show (M.rot⁻¹ * M.flip) Q = M.flip L from hQl] at hl₂
  rw [show (M.rot⁻¹ * M.flip) Q = M.flip L from hQl] at hwrap
  change M.flip L :: σ (M.flip L) :: List.iterate σ (σ (σ (M.flip L))) _ =
    M.flip L :: P :: _ at hl₂
  obtain ⟨-, hl₂⟩ := List.cons.inj hl₂
  obtain ⟨hσl, hl₂⟩ := List.cons.inj hl₂
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hσl] at hwrap
  rw [hσl] at hl₂
  have hN' : a.len (r.len (c.len 0 + 1) + 1) = r.len (c.len 0 + 1) + (a.len 0 + 1) := by
    rw [a.len_eq_add]; omega
  have hseg : ∀ m < a.len (r.len (c.len 0 + 1) + 1), σ^[m] (σ P) = s^[m] (s (M.flip Q)) :=
    fun m hm => iterate_eq_of_list_eq hl₂ hm
  have hσR : σ^[r.len (c.len 0 + 1)] (σ P) = L := (hseg _ (by omega)).trans hR
  have hsa : ∀ m < a.len 0, σ^[m] (σ L) = s^[m] (s L) := fun m hm => by
    have := hseg (m + 1 + r.len (c.len 0 + 1)) (by omega)
    rwa [Function.iterate_add_apply σ, hσR, Function.iterate_succ_apply σ,
      Function.iterate_add_apply s, hR, Function.iterate_succ_apply s] at this
  have hl : a.last σ (σ L) = M.flip L := by
    refine (a.iterate_len σ 0 (σ L)).symm.trans ?_
    rw [← Function.iterate_succ_apply]
    conv_lhs => rw [← hσR, ← Function.iterate_add_apply]
    rw [show a.len 0 + 1 + r.len (c.len 0 + 1) = a.len (r.len (c.len 0 + 1) + 1) by omega]
    exact hwrap
  have hrest : ∀ m < r.len (c.len 0 + 1), σ^[m] (σ P) = s^[m] (s (M.flip Q)) :=
    fun m hm => hseg m (by omega)
  obtain ⟨hsr, hp, hsc⟩ := r.branch_steps hrest
  rw [hP] at hp hsc
  rw [hp] at hsc
  have hleaves : (spike a (spike r c)).leaves σ L = branchLeaves M a r c L P Q := by
    simp only [leaves, hl, hσl, hp, branchLeaves]
    rw [← map_leaves σ s id a 0 hsa, ← map_leaves σ s id r 0 hsr,
      ← map_leaves σ s id c 0 hsc]
    simp
  have hspikes : (spike a (spike r c)).spikes σ L =
      L :: (a.spikes s (s L) ++ P :: (r.spikes s (s (M.flip Q)) ++ c.spikes s (s (M.flip P)))) := by
    simp only [spikes, hl, hσl, hp]
    rw [← map_spikes σ s id a 0 hsa, ← map_spikes σ s id r 0 hsr,
      ← map_spikes σ s id c 0 hsc]
    simp
  have hperm : (((spike a (spike r c)).spikes σ L).map fun i => M.vert (M.flip i)).Perm
      (M.vert (M.flip L) :: M.vert (M.flip P) :: branchEnds M a r c L P Q) := by
    rw [hspikes, List.map_cons]
    refine List.Perm.cons _ ((List.perm_middle.map _).trans ?_)
    rw [List.map_cons, branchEnds, List.append_assoc]
  refine isTreeSphere_of_erase_steps hc hb hY hf hL hσ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hN]
    simp only [len]
    rw [len_eq_add a, len_eq_add r, len_eq_add a (r.len 0 + (c.len 0 + 1) + 1 + 1)]
    omega
  · simp only [Paired, hl, hσl, hp]
    have hpair := paired_of_map σ s id (fl := ⇑M.flip) (fl' := ⇑M.flip) Function.injective_id
      fun _ => rfl
    exact ⟨hpair a 0 hsa ha,
      ⟨hpair r 0 hsr hr,
      hpair c 0 hsc hc', trivial⟩, trivial⟩
  · rw [hleaves]; exact hd
  · rw [hwQ]; simp
  · rw [walk, List.length_iterate, ← hsq, hper, hn, len_eq_add a]
    omega
  · rw [hleaves, hfQ, hfq]
    intro f
    rcases hcov f with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact hperm.nodup_iff.2 hnd
  · intro p
    rw [hperm.mem_iff, hfar]

end ShortProofs.TuraevViroExtended
