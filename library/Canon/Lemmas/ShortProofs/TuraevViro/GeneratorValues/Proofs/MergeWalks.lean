/-
The walks round the 2-cells between the two surfaces of a merge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.CircleVertexLink
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipErase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipMap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeScalar

/-!
# The 2-cells between the two surfaces of a merge

Three triangles `e₁e₃e₂`, `e₁e₀e₃` and `e₁e₂e₀` at a vertex `e₁` become, when the edge `e₁e₃`,
the vertex and the remaining edge are erased in this order, first a quadrilateral beside a
triangle and at the end one triangle `e₀e₃e₂`.  The other 2-cells keep their sides.

## Main results

* `walk_four_next`: the sides of a 2-cell with four sides from the second one.
* `map_walk_kept`: a 2-cell away from the merged edge keeps its sides.
* `exists_mergeWalks`: the sides of the three 2-cells of a merge by their ends.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure)

section Maps

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- The sides of a 2-cell with four sides from the second one. -/
theorem walk_four_next {a₀ a₁ a₂ a₃ x : D} (h : walk M x = [a₀, a₁, a₂, a₃]) :
    walk M a₁ = [a₁, a₂, a₃, a₀] := by
  have hl : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) x = 4 := by
    have := congrArg List.length h
    simpa [walk] using this
  have hit := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := x)
  have hl' := Function.minimalPeriod_apply (f := ⇑(M.rot⁻¹ * M.flip)) (x := x)
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts x)
  rw [hl] at hit hl'
  rw [walk, hl] at h
  simp only [List.iterate, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
  rw [walk, hl']
  simp only [List.iterate, List.cons.injEq, and_true, true_and]
  exact hit

variable {D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D'] [Finite D'']
  {M' : CombinatorialMapB D' V' E' F'} {M'' : CombinatorialMapB D'' V'' E'' F''}
  {ι : D' → D} {d : D} {κ : D'' → D'} {x : D'}
  (he : M.IsVertexErasure M' ι d) (hE : M'.IsEdgeErasure M'' κ x)
  (hm : isMerged M ι d x = true)

include he hm

omit [Finite D''] in
/-- A side whose 2-cell is at neither side of the merged edge is not merged. -/
theorem isMerged_eq_false {y : D'} (h₁ : M'.face y ≠ M'.face x)
    (h₂ : M'.face y ≠ M'.face (M'.flip x)) : isMerged M ι d y = false := by
  refine Bool.eq_false_iff.2 fun h => ?_
  rcases (isMerged_eq_true_iff x).1 hm with hx | hx <;>
    rcases (isMerged_eq_true_iff y).1 h with hy | hy
  · exact h₁ (congrArg M'.face (he.injective (hy.trans hx.symm)))
  · refine h₂ (congrArg M'.face (he.injective ?_))
    rw [he.flip_apply_flip x hx, hy]
  · refine h₂ (congrArg M'.face (he.injective ?_))
    rw [he.flip_apply_flip_rot x hx, hy]
  · exact h₁ (congrArg M'.face (he.injective (hy.trans hx.symm)))

omit [Finite D''] in
/-- The later sides of the 2-cells at the merged edge are not merged. -/
theorem isMerged_eq_false_of_mem_tail (hne : M'.face x ≠ M'.face (M'.flip x)) {z y : D'}
    (hz : z = x ∨ z = M'.flip x) (hy : y ∈ (walk M' z).tail) : isMerged M ι d y = false := by
  have hc : walk M' z = z :: (walk M' z).tail := CombinatorialMapB.iterate_eq_cons_tail _ _
    (Function.minimalPeriod_pos_of_mem_periodicPts
      ((M'.rot⁻¹ * M'.flip).injective.mem_periodicPts z))
  have hnot : y ≠ z := fun e => by
    have := nodup_walk M' z
    rw [hc, List.nodup_cons] at this
    exact this.1 (e ▸ hy)
  have hf : M'.face y = M'.face z := (mem_walk_iff M' z y).1 (List.mem_of_mem_tail hy)
  refine Bool.eq_false_iff.2 fun h => ?_
  have hy' : y = x ∨ y = M'.flip x := by
    rcases (isMerged_eq_true_iff x).1 hm with hx | hx <;>
      rcases (isMerged_eq_true_iff y).1 h with hy | hy
    · exact Or.inl (he.injective (hy.trans hx.symm))
    · exact Or.inr (he.injective (by rw [he.flip_apply_flip x hx, hy]))
    · exact Or.inr (he.injective (by rw [he.flip_apply_flip_rot x hx, hy]))
    · exact Or.inl (he.injective (hy.trans hx.symm))
  rcases hz with rfl | rfl <;> rcases hy' with rfl | rfl
  exacts [hnot rfl, hne hf.symm, hne hf, hnot rfl]

include hE in
/-- **A 2-cell away from the merged edge keeps its sides.** -/
theorem map_walk_kept {y : D''} (h₁ : M.face (ι (κ y)) ≠ M.face (ι x))
    (h₂ : M.face (ι (κ y)) ≠ M.face (ι (M'.flip x))) :
    walk M (ι (κ y)) = (walk M'' y).map fun z => ι (κ z) := by
  have h₁' : M'.face (κ y) ≠ M'.face x := fun e => h₁ ((he.face_eq_iff _ _).1 e)
  have h₂' : M'.face (κ y) ≠ M'.face (M'.flip x) := fun e => h₂ ((he.face_eq_iff _ _).1 e)
  rw [walk_eq_map_of_not_isMerged he fun z hz =>
      isMerged_eq_false he hm (fun e => h₁' (((mem_walk_iff M' _ z).1 hz).symm.trans e))
        fun e => h₂' (((mem_walk_iff M' _ z).1 hz).symm.trans e),
    show walk M' (κ y) = _ from (hE.map_iterate_faceStep_of_ne y h₁' h₂').symm, List.map_map]
  rfl

end Maps

section Surface

variable {n₁ n₂ : ℕ} {ι : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {D₀ V₀ E₀ F₀ D₁ V₁ E₁ F₁ : Type} [Finite D₀] [Finite D₁]
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {o₀ : StringNet.Orientation M₀} {ι₁ : D₀ → K₁.Dart} {dT : K₁.Dart}
  {b₁ : {b : K₁.OrdTriangle ⊕ ι → K₁.Dart // ∀ f, T.toMap.face (b f) = f}}
  {b₀ : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}}
  {ιv : D₁ → D₀} {dv : D₀} {κ : K₂.Dart → D₁} {x : D₁} {E : Fin 4 → Fin n₁}

/-- **The sides of the three 2-cells of a merge**, by their ends. -/
theorem exists_mergeWalks
    (hc₁ : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
    (he : M₀.IsVertexErasure M₁ ιv dv) (hE : M₁.IsEdgeErasure T'.toMap κ x)
    (hm : isMerged M₀ ιv dv x = true) {t u t₀ : K₁.OrdTriangle}
    (ht : T.face dT = Sum.inl t) (hu : T.face (T.toMap.flip dT) = Sum.inl u)
    (ht₀ : ({E 0, E 1, E 2} : Finset (Fin n₁)) = {t₀.1.1, t₀.1.2.1, t₀.1.2.2})
    (hEi : Function.Injective E) (hdT : dT.1 = (E 1, E 3))
    (hdTu : ((T.rot⁻¹ * Dart.flip K₁) dT).1 = (E 3, E 2))
    (hdTw : ((T.rot⁻¹ * Dart.flip K₁) (T.toMap.flip dT)).1 = (E 1, E 0))
    (hx : (ι₁ (ιv x)).1 = (E 2, E 1)) (hx' : (ι₁ (ιv (M₁.flip x))).1 = (E 0, E 1)) :
    T.face (ι₁ (ιv (M₁.flip x))) = Sum.inl t₀ ∧
      M₀.face (ιv x) = hc₁.1.faceMap (T.toMap.face dT) ∧
      M₀.face (ιv (M₁.flip x)) ≠ M₀.face (ιv x) ∧
      (∃ a₀ a₂ a₃ : D₀,
        walk M₀ (b₀.1 (M₀.face (ιv x))) = [a₀, ιv x, a₂, a₃] ∧
        walk M₀ (ιv x) = [ιv x, a₂, a₃, a₀] ∧
        ι₁ a₀ = (T.rot⁻¹ * Dart.flip K₁) dT ∧
        (ι₁ a₂).1 = (E 1, E 0) ∧ (ι₁ a₃).1 = (E 0, E 3)) ∧
      (∃ c₁ c₂ : D₀, walk M₀ (ιv (M₁.flip x)) = [ιv (M₁.flip x), c₁, c₂] ∧
        (ι₁ c₁).1 = (E 1, E 2) ∧ (ι₁ c₂).1 = (E 2, E 0)) ∧
      ((T.rot⁻¹ * Dart.flip K₁) (ι₁ (ιv (M₁.flip x)))).1 = (E 1, E 2) ∧
      ∀ y, κ y = (M₁.rot⁻¹ * M₁.flip) x → ∃ y' y'' : K₂.Dart,
        walk T'.toMap y = [y, y', y''] ∧ (ι₁ (ιv (κ y))).1 = (E 0, E 3) ∧
        (ι₁ (ιv (κ y'))).1 = (E 3, E 2) ∧ (ι₁ (ιv (κ y''))).1 = (E 2, E 0) := by
  obtain ⟨wt, -, wt₂, -, -⟩ := triangle_cycle T ht
  obtain ⟨wu, -, wu₂, -, hsetu⟩ := triangle_cycle T hu
  have hfd : (T.toMap.flip dT).1 = (E 3, E 1) :=
    Prod.ext (Prod.ext_iff.1 hdT).2 (Prod.ext_iff.1 hdT).1
  rw [hdTu, hdT] at wt₂
  rw [hdTw, hfd] at wu₂
  rw [hfd, hdTw] at hsetu
  dsimp only at wt₂ wu₂ hsetu
  -- the quadrilateral
  set new := hc₁.1.faceMap (T.toMap.face dT) with hnew
  have hu₀ : ι₁ (b₀.1 new) = (T.toMap.rot⁻¹ * T.toMap.flip) dT := hc₁.new_faceMap
  have hwalk₀ := hc₁.map_walk_new new hu₀
  rw [wt, show walk T.toMap (T.toMap.flip dT) = _ from wu] at hwalk₀
  simp only [List.tail_cons, List.cons_append, List.nil_append, List.map_eq_cons_iff,
    List.map_eq_nil_iff] at hwalk₀
  obtain ⟨a₀, _, hw₀, i₀, a₁, _, rfl, i₁, a₂, _, rfl, i₂, a₃, _, rfl, i₃, rfl⟩ := hwalk₀
  obtain rfl : a₁ = ιv x :=
    hc₁.1.injective (Subtype.ext ((congrArg Subtype.val i₁).trans (wt₂.trans hx.symm)))
  have hnew' : M₀.face (ιv x) = new :=
    ((mem_walk_iff M₀ _ (ιv x)).1 (by rw [hw₀]; simp)).trans (b₀.2 new)
  have hne₁ : M₁.face x ≠ M₁.face (M₁.flip x) := hE.face_ne
  have hne : M₀.face (ιv (M₁.flip x)) ≠ M₀.face (ιv x) := fun e =>
    hne₁ ((he.face_eq_iff _ _).2 e.symm)
  have hw₁ := walk_four_next hw₀
  -- the triangle
  set z := ιv (M₁.flip x) with hzdef
  have hfz₁ : T.toMap.face (ι₁ z) ≠ T.toMap.face dT := fun e => hne (by
    rw [← hc₁.1.faceMap_face z, e, hnew'])
  have hfz₂ : T.toMap.face (ι₁ z) ≠ T.toMap.face (T.toMap.flip dT) := fun e => hne (by
    rw [← hc₁.1.faceMap_face z, e, hc₁.faceMap_face_flip, hnew'])
  have hft₀ : T.face (ι₁ z) = Sum.inl t₀ := by
    refine (face_eq_or_face_swap_eq T (d := ι₁ z) (t := t₀) ?_).resolve_right fun e => ?_
    · rw [hx', triangleVertices, ← ht₀]
      simp [Finset.insert_subset_iff]
    · have hs : (ι₁ z).swap = ι₁ a₂ := Subtype.ext (by
        rw [i₂, hdTw]
        exact Prod.ext (congrArg Prod.snd hx') (congrArg Prod.fst hx'))
      have h2 : T.face (ι₁ a₂) = T.face (T.toMap.flip dT) := by
        rw [i₂]
        exact face_next T.toMap (T.toMap.flip dT)
      rw [hs, h2, hu] at e
      obtain rfl : u = t₀ := Sum.inl.inj e
      have : E 2 ∈ ({E 3, E 1, E 0} : Finset (Fin n₁)) := by
        rw [hsetu, ← ht₀]
        simp
      simp [hEi.eq_iff] at this
  obtain ⟨wc, hc₁', hc₂', hc₀, hsetc⟩ := triangle_cycle T hft₀
  have hn : ((T.rot⁻¹ * Dart.flip K₁) (ι₁ z)).1 = (E 1, E 2) := by
    refine Prod.ext (hc₁'.trans (congrArg Prod.snd hx')) ?_
    have hmem : ((T.rot⁻¹ * Dart.flip K₁) (ι₁ z)).1.2 ∈ ({E 0, E 1, E 2} : Finset (Fin n₁)) := by
      rw [ht₀, ← hsetc]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd ((congrArg Prod.fst hx').trans h.symm) hc₀
    · exact absurd ((hc₁'.trans (congrArg Prod.snd hx')).trans h.symm)
        ((T.rot⁻¹ * Dart.flip K₁) (ι₁ z)).2.1
    · exact h
  have hwz : (walk M₀ z).map ι₁ = walk T.toMap (ι₁ z) :=
    hc₁.1.map_iterate_faceStep_of_ne z hfz₁ hfz₂
  rw [show walk T.toMap (ι₁ z) = _ from wc] at hwz
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff] at hwz
  obtain ⟨z', _, hwz', iz, c₁, _, rfl, j₁, c₂, _, rfl, j₂, rfl⟩ := hwz
  obtain rfl : z' = z := hc₁.1.injective iz
  have hc₂e : (ι₁ c₂).1 = (E 2, E 0) := by
    rw [j₂, hc₂', hn, hx']
  refine ⟨hft₀, hnew', hne, ⟨a₀, a₂, a₃, by rw [hnew']; exact hw₀, hw₁, i₀, by rw [i₂, hdTw],
    by rw [i₃]; exact wu₂⟩, ⟨c₁, c₂, hwz', by rw [j₁, hn], hc₂e⟩, hn, fun y hy => ?_⟩
  -- the merged triangle
  have hty₁ := (walk_merged he hm fun w hw =>
    isMerged_eq_false_of_mem_tail he hm hne₁ (Or.inl rfl) hw).symm.trans hw₁
  have hty₂ := (walk_merged he ((isMerged_flip he x).trans hm) fun w hw =>
    isMerged_eq_false_of_mem_tail he hm hne₁ (Or.inr rfl) hw).symm.trans hwz'
  simp only [List.cons.injEq, true_and] at hty₁ hty₂
  have hwy : (walk T'.toMap y).map (fun w => ι₁ (ιv (κ w))) = [ι₁ a₃, ι₁ a₀, ι₁ c₂] := by
    have h : ((walk T'.toMap y).map κ).map ιv = [a₃, a₀, c₂] := by
      rw [show (walk T'.toMap y).map κ = _ from hE.map_iterate_faceStep y hy, List.map_append]
      exact congrArg₂ (· ++ ·) hty₁.2 hty₂.2.2
    have h' := congrArg (List.map ι₁) h
    rw [List.map_map, List.map_map] at h'
    exact h'
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff] at hwy
  obtain ⟨y₀, _, hwy', k₀, y', _, rfl, k₁, y'', _, rfl, k₂, rfl⟩ := hwy
  have hhead : y₀ = y := by
    have := congrArg List.head? hwy'
    rw [show walk T'.toMap y = y :: (walk T'.toMap y).tail from
      CombinatorialMapB.iterate_eq_cons_tail _ _ (Function.minimalPeriod_pos_of_mem_periodicPts
        ((T'.toMap.rot⁻¹ * T'.toMap.flip).injective.mem_periodicPts y))] at this
    exact (Option.some.inj this).symm
  subst hhead
  exact ⟨y', y'', hwy', by rw [k₀, i₃]; exact wu₂, by rw [k₁, i₀, hdTu], by rw [k₂]; exact hc₂e⟩

end Surface

end ShortProofs.TuraevViroExtended
