/-
The annulus between two loops cut along an edge and the same edge wound once around it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSphere
import Canon.Lemmas.StringNet.EdgeErasureLift

/-!
# The annulus with a straight and a wound edge

Two loops, an edge `L` between their vertices and an edge `Q` that runs once more around the
annulus cut it into two triangles.  Erasing either edge leaves the tree sphere of two loops joined
by the other edge.

## Main results

* `branch_of_walk`: the period and the last side of such a triangle.
* `isTreeSphere_straight`, `isTreeSphere_wound`: the two tree spheres.
-/

universe v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory StringNet TreeShape

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}

/-- The steps along the sides of a 2-cell with three sides. -/
theorem branch_of_walk {L x q : D} (h : walk M L = [L, x, q]) :
    Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = (leaf nil).len 1 + 1 ∧
      (leaf nil).last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = q := by
  have hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = 3 := by
    simpa using congrArg List.length h
  refine ⟨hn, ?_⟩
  rw [walk, hn] at h
  exact (List.cons.inj (List.cons.inj (List.cons.inj h).2).2).1

/-- A side that is the only side of its 2-cell is alone there. -/
theorem face_ne_of_walk_singleton {c d : D} (h : walk M c = [c]) (hd : (walk M d).length ≠ 1) :
    M.face c ≠ M.face d := fun e => by
  have hm : d ∈ walk M c := (mem_walk_iff M c d).2 e.symm
  rw [h, List.mem_singleton] at hm
  subst hm
  exact hd (congrArg List.length h)

variable {d : D}

/-- A loop that bounds a 2-cell off the erased edge still does. -/
theorem walk_eq_singleton_of_erase (h : M.IsEdgeErasure M' ι d) {z : D'} {c : D} (hz : ι z = c)
    (hc : walk M c = [c]) (h₁ : (walk M d).length ≠ 1) (h₂ : (walk M (M.flip d)).length ≠ 1) :
    walk M' z = [z] := by
  have hw : (walk M' z).map ι = [c] := by
    rw [← hc, ← hz]
    exact h.map_iterate_faceStep_of_ne z (hz ▸ face_ne_of_walk_singleton hc h₁)
      (hz ▸ face_ne_of_walk_singleton hc h₂)
  obtain ⟨a, ha, ha'⟩ := List.map_eq_singleton_iff.1 hw
  rw [ha, h.injective (ha'.trans hz.symm)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : Orientation M}
  {o' : Orientation M'} {baseX : F → D} {base' : F' → D'}

/-- The tree sphere of two loops joined by an edge that remains when an edge is erased. -/
theorem isTreeSphere_of_erase (hc : EraseCompatible M M' ι d o o' baseX base')
    {L x y : D} {base'' : F' → D'} (hb : ∀ f, M'.face (base'' f) = f)
    {Y' : F' → Option (Center C)} (hY : Y' (hc.1.faceMap (M.face d)) = none)
    (hw : (walk M' (base'' (hc.1.faceMap (M.face d)))).map ι = [L, x, M.flip L, y])
    (hx : walk M (M.flip x) = [M.flip x]) (hy : walk M (M.flip y) = [M.flip y])
    (h₁ : (walk M d).length ≠ 1) (h₂ : (walk M (M.flip d)).length ≠ 1)
    (hcov : ∀ f, f = M.face d ∨ f = M.face (M.flip d) ∨ f = M.face (M.flip x) ∨
      f = M.face (M.flip y))
    (hne : M.vert L ≠ M.vert (M.flip L))
    (hV : ∀ p, p = M.vert L ∨ p = M.vert (M.flip L)) :
    IsTreeSphere M' base'' Y' (hc.1.faceMap (M.face d)) (spike (leaf nil) (leaf nil)) := by
  set f₀ := hc.1.faceMap (M.face d)
  set s := ⇑(M'.rot⁻¹ * M'.flip) with hs
  set z := base'' f₀
  have hn : Function.minimalPeriod s z = 4 := by
    simpa only [walk, List.length_map, List.length_iterate, List.length_cons, List.length_nil,
      Nat.reduceAdd] using congrArg List.length hw
  rw [walk, hn] at hw
  change [ι z, ι (s z), ι (s (s z)), ι (s (s (s z)))] = _ at hw
  simp only [List.cons.injEq, and_true] at hw
  obtain ⟨h0, h1, h2, h3⟩ := hw
  have hlast : s (s z) = M'.flip z := hc.1.injective (by rw [h2, hc.1.flip_apply, h0])
  have hleaves : (spike (leaf nil) (leaf nil)).leaves s z = [s z, s (s (s z))] := rfl
  have hspikes : (spike (leaf nil) (leaf nil)).spikes s z = [z] := rfl
  have hloop : ∀ i c, ι i = c → walk M (M.flip c) = [M.flip c] →
      walk M' (base'' (M'.face (M'.flip i))) = [M'.flip i] := by
    intro i c hic hc'
    have hone := walk_eq_singleton_of_erase hc.1 (z := M'.flip i) (c := M.flip c)
      (by rw [hc.1.flip_apply, hic]) hc' h₁ h₂
    have hm : base'' (M'.face (M'.flip i)) ∈ walk M' (M'.flip i) :=
      (mem_walk_iff M' _ _).2 (hb _)
    rw [hone, List.mem_singleton] at hm
    rw [hm, hone]
  refine ⟨hb, hY, hn, ⟨trivial, trivial, hlast⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hleaves] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hloop _ x h1 hx
    · exact hloop _ y h3 hy
  · intro f hf
    obtain ⟨g, rfl⟩ := hc.1.faceMap_surjective f
    rw [hleaves]
    rcases hcov g with rfl | rfl | rfl | rfl
    · exact absurd rfl hf
    · exact absurd ((hc.1.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)) hf
    · exact ⟨s z, by simp, by rw [← hc.1.faceMap_face, hc.1.flip_apply, h1]⟩
    · exact ⟨s (s (s z)), by simp, by rw [← hc.1.faceMap_face, hc.1.flip_apply, h3]⟩
  · rw [hspikes]
    simp
  · intro p
    rw [hspikes]
    obtain ⟨w, rfl⟩ := M'.vert_surjective p
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    rw [Ne, hc.1.vert_eq_iff, hc.1.vert_eq_iff, hc.1.flip_apply]
    change M.vert (ι w) = M.vert (M.flip (ι z)) ↔ ¬M.vert (ι w) = M.vert (ι z)
    rw [h0]
    exact ⟨fun e e' => hne (e'.symm.trans e), (hV _).resolve_left⟩

variable {L x Q y : D}

/-- **The tree sphere with the straight edge.** -/
theorem isTreeSphere_straight (hc : EraseCompatible M M' ι (M.flip Q) o o' baseX base')
    {Y' : F' → Option (Center C)} (hY : Y' (hc.1.faceMap (M.face (M.flip Q))) = none)
    (hL : walk M L = [L, x, M.flip Q]) (hl : walk M (M.flip L) = [M.flip L, y, Q])
    (hx : walk M (M.flip x) = [M.flip x]) (hy : walk M (M.flip y) = [M.flip y])
    (hcov : ∀ f, f = M.face L ∨ f = M.face (M.flip L) ∨ f = M.face (M.flip x) ∨
      f = M.face (M.flip y))
    (hne : M.vert L ≠ M.vert (M.flip L))
    (hV : ∀ p, p = M.vert L ∨ p = M.vert (M.flip L)) :
    IsTreeSphere M' base' Y' (hc.1.faceMap (M.face (M.flip Q))) (spike (leaf nil) (leaf nil)) := by
  obtain ⟨hn, hl'⟩ := branch_of_walk hL
  obtain ⟨hm, hl''⟩ := branch_of_walk hl
  set s := ⇑(M.rot⁻¹ * M.flip)
  have key : ∀ {u v w : D}, walk M u = [u, v, w] → walk M w = [w, u, v] ∧ M.face w = M.face u := by
    intro u v w h
    have hp : Function.minimalPeriod s u = 3 := by
      simpa only [walk, List.length_iterate, List.length_cons, List.length_nil, Nat.reduceAdd]
        using congrArg List.length h
    have hcyc : s^[3] u = u := hp ▸ Function.iterate_minimalPeriod
    rw [walk, hp] at h
    change [u, s u, s (s u)] = _ at h
    simp only [List.cons.injEq, and_true] at h
    obtain ⟨-, hv, hw⟩ := h
    have hwu : s w = u := by rw [← hw]; exact hcyc
    refine ⟨?_, (mem_walk_iff M u w).1 ?_⟩
    · have : Function.minimalPeriod s w = 3 := by
        rw [← hw, show s (s u) = s^[2] u from rfl, Function.minimalPeriod_apply_iterate
          ((M.rot⁻¹ * M.flip).injective.mem_periodicPts u), hp]
      rw [walk, this]
      change [w, s w, s (s w)] = _
      rw [hwu, hv]
    · rw [walk, hp]
      change w ∈ [u, s u, s (s u)]
      simp [← hw]
  obtain ⟨hwq, hfq⟩ := key hL
  obtain ⟨hwQ, hfQ⟩ := key hl
  have h2 : M.flip (M.flip Q) = Q := M.flip_flip Q
  refine isTreeSphere_of_erase hc hc.2.2.2.2.1 hY ?_ hx hy (by rw [hwq]; simp)
    (by rw [h2, hwQ]; simp) (by rw [h2, hfq, hfQ]; exact hcov) hne hV
  rw [hc.map_walk_new _ hc.new_faceMap, hwq, h2, hwQ]
  rfl

/-- **The tree sphere with the wound edge.** -/
theorem isTreeSphere_wound (hc : EraseCompatible M M' ι L o o' baseX base')
    {base'' : F' → D'} (hb : ∀ f, M'.face (base'' f) = f)
    (hQ : ι (base'' (hc.1.faceMap (M.face L))) = Q)
    {Y' : F' → Option (Center C)} (hY : Y' (hc.1.faceMap (M.face L)) = none)
    (hL : walk M L = [L, x, M.flip Q]) (hl : walk M (M.flip L) = [M.flip L, y, Q])
    (hx : walk M (M.flip x) = [M.flip x]) (hy : walk M (M.flip y) = [M.flip y])
    (hcov : ∀ f, f = M.face L ∨ f = M.face (M.flip L) ∨ f = M.face (M.flip x) ∨
      f = M.face (M.flip y))
    (hne : M.vert Q ≠ M.vert (M.flip Q))
    (hV : ∀ p, p = M.vert Q ∨ p = M.vert (M.flip Q)) :
    IsTreeSphere M' base'' Y' (hc.1.faceMap (M.face L)) (spike (leaf nil) (leaf nil)) := by
  refine isTreeSphere_of_erase hc hb hY ?_ hx hy (by rw [hL]; simp) (by rw [hl]; simp) hcov hne hV
  set f₀ := hc.1.faceMap (M.face L)
  set s := ⇑(M'.rot⁻¹ * M'.flip)
  set z := base' f₀
  have hw : (walk M' z).map ι = [x, M.flip Q, y, Q] := by
    rw [hc.map_walk_new _ hc.new_faceMap, hL, hl]
    rfl
  have hn : Function.minimalPeriod s z = 4 := by
    simpa only [walk, List.length_map, List.length_iterate, List.length_cons, List.length_nil,
      Nat.reduceAdd] using congrArg List.length hw
  have hcyc : s^[4] z = z := hn ▸ Function.iterate_minimalPeriod
  rw [walk, hn] at hw
  change [ι z, ι (s z), ι (s (s z)), ι (s (s (s z)))] = _ at hw
  simp only [List.cons.injEq, and_true] at hw
  obtain ⟨h0, h1, h2, h3⟩ := hw
  have he : base'' f₀ = s^[3] z := hc.1.injective (hQ.trans h3.symm)
  have hp : Function.minimalPeriod s (base'' f₀) = 4 := by
    rw [he, Function.minimalPeriod_apply_iterate
      ((M'.rot⁻¹ * M'.flip).injective.mem_periodicPts z), hn]
  rw [walk, hp, he]
  change [ι (s (s (s z))), ι (s (s (s (s z)))), ι (s (s (s (s (s z))))),
    ι (s (s (s (s (s (s z))))))] = _
  rw [show s (s (s (s z))) = z from hcyc, h0, h1, h2, h3]

end ShortProofs.TuraevViroExtended
