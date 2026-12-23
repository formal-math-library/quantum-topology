/-
The shape of a band on a tube between two bands of subdivided rims.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CirclePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeDiscs
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeRim

/-!
# The shape of a band on a tube

When the rims of the two bands are subdivided trees, the first read from the circle at its end of
the tube, the rim of the band on the tube is the subdivided tree with the first one grafted at the
leaf of the other circle, and its paths are those of the two rims other than the two circles,
besides the edge of the tube.

## Main results

* `IsBandIn.exists_treePathShape_tube`: **the shape.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

/-- The listed sides of a list of paths. -/
abbrev pathSides {R : Type*} (Ps : List (List R)) : List R :=
  (Ps.map fun A => A.tail.reverse).flatten

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} [Finite Rm₁] [Finite Rm₂]
  {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ q₁ : Orientation M₁} {o₂ q₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂} {i₁ : κ₁} {i₂ : κ₂}
  {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ a₂ : Rm₂} {TP TQ : TreeShape}
  {arcs₁ segs₁ PU₁ PT₁ : List (List Rm₁)} {arcs₂ segs₂ PU₂ PT₂ : List (List Rm₂)}
  {cs₁ : List κ₁} {cs₂ : List κ₂} {σ₂ p₂ : Rm₂ → Rm₂} {d₂ : Rm₂ → κ₂}
  {sgn₁ : Rm₁ → Bool} {sgn₂ : Rm₂ → Bool}

open Classical in
/-- **The shape of a band on a tube.** -/
theorem IsBandIn.exists_treePathShape_tube [Nonempty κ] (hTP : TP ≠ .nil)
    (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁)
    (hpair₁ : ∀ b, pair₁ b ≠ b → M₁.flip (j₁ b) = j₁ (pair₁ b))
    (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ (.leaf TP) arcs₁ (i₁ :: cs₁) segs₁)
    (hPs₁ : (PU₁ ++ (S₁.side i₁).reverse :: PT₁).Perm (rimPaths S₁ arcs₁ (i₁ :: cs₁)))
    (hq₁ : ∀ b, q₁.1 (M₁.flip (j₁ b)) = sgn₁ b)
    (hsgn₁ : ∀ a ∈ pathSides (PU₁ ++ PT₁), sgn₁ (S₁.next a) = sgn₁ a)
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂)
    (hpair₂ : ∀ b, pair₂ b ≠ b → M₂.flip (j₂ b) = j₂ (pair₂ b))
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ TQ arcs₂ cs₂ segs₂)
    (hPs₂ : (PU₂ ++ (S₂.side i₂).reverse :: PT₂).Perm (rimPaths S₂ arcs₂ cs₂))
    (hS₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂
      (pathSides (PU₂ ++ (S₂.side i₂).reverse :: PT₂)) b₂ TQ σ₂ p₂ d₂)
    (hhead₂ : segs₂.head? ≠ some (S₂.side i₂).reverse)
    (ha₂ : (S₂.side i₂).reverse.head? = some a₂)
    (hq₂ : ∀ b, q₂.1 (M₂.flip (j₂ b)) = sgn₂ b)
    (hsgn₂ : ∀ a ∈ pathSides (PU₂ ++ PT₂), sgn₂ (S₂.next a) = sgn₂ a)
    {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
    {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ i₂)}}
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) :
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs Ps : List (List Rm)) (cs : List κ) (σ p : Rm → Rm)
      (d : Rm → κ) (sgn : Rm → Bool),
      IsSubdividedRim S pair b₀ (TQ.graft σ₂ a₂ TP b₂) arcs cs segs ∧
      Ps.Perm (rimPaths S arcs cs) ∧
      Ps.map (·.map j) = (PU₁ ++ PT₁).map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
        (PU₂ ++ PT₂).map (·.map fun b => Sum.inl (Sum.inr (j₂ b))) ++ [[Sum.inr true]] ∧
      cs.map (fun c => (disc c).1) = cs₂.flatMap (fun c =>
        if c = i₂ then cs₁.map (fun c => Sum.inl (disc₁ c)) else [Sum.inr (disc₂ c)]) ∧
      IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ (TQ.graft σ₂ a₂ TP b₂)
        σ p d ∧
      ((TQ.graft σ₂ a₂ TP b₂).leaves σ b₀).map d = cs ∧
      (∀ b, (tubeOrientation ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
        (sumOrientation q₁ q₂) (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).1
          ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
            (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).flip (j b)) = sgn b) ∧
      (∀ a ∈ pathSides Ps, sgn (S.next a) = sgn a) ∧
      (pathSides Ps).map j = (((pathSides PU₁ ++ pathSides PT₁).map j₁).map Sum.inl ++
        ((pathSides PU₂ ++ pathSides PT₂).map j₂).map Sum.inr).map Sum.inl ∧
      j b₀ = (if b₂ = a₂ then Sum.inr true else Sum.inl (Sum.inr (j₂ b₂))) ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      ∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none := by
  set g₁ : Rm₁ → (D₁ ⊕ D₂) ⊕ Bool := fun b => Sum.inl (Sum.inl (j₁ b))
  set g₂ : Rm₂ → (D₁ ⊕ D₂) ⊕ Bool := fun b => Sum.inl (Sum.inr (j₂ b))
  set C₁ := (S₁.side i₁).reverse
  set C₂ := (S₂.side i₂).reverse
  set back : List ((D₁ ⊕ D₂) ⊕ Bool) → List ((D₁ ⊕ D₂) ⊕ Bool) := fun A =>
    (A.map (Sum.map (Sum.map M₁.flip M₂.flip) not)).reverse
  have : Nonempty κ₁ := ⟨i₁⟩
  -- the first rim read from the circle
  obtain ⟨R₁, rfl, hR₁⟩ : ∃ R₁, segs₁ = C₁ :: R₁ ∧ TP.IsSegmentWord
      (fun A => (A.map pair₁).reverse) R₁ arcs₁ (cs₁.map fun c => (S₁.side c).reverse) := by
    have hw := hrim₁.segWord
    rw [List.map_cons] at hw
    cases hw with
    | leaf hr => exact ⟨_, rfl, hr⟩
  have hback₁ : ∀ A ∈ arcs₁, (A.map pair₁).reverse.map g₁ = back (A.map g₁) := fun A hA => by
    simp only [back, List.map_reverse, List.map_map]
    refine congrArg List.reverse (List.map_congr_left fun x hx => ?_)
    rcases hrim₁.arc_or_circle (List.mem_append_left _ hA) with ⟨-, hA'⟩ | ⟨hc, -⟩
    · show g₁ (pair₁ x) = _
      simp [g₁, hpair₁ x (hA' x hx).1]
    · exact absurd (hrim₁.notMem_map_pair (List.mem_append_left _ hA) hx
        (by rw [List.mem_map]; exact ⟨x, List.mem_flatten.2 ⟨A, hA, hx⟩, hc x hx⟩)) not_false
  have hback₂ : ∀ A ∈ arcs₂, (A.map pair₂).reverse.map g₂ = back (A.map g₂) := fun A hA => by
    simp only [back, List.map_reverse, List.map_map]
    refine congrArg List.reverse (List.map_congr_left fun x hx => ?_)
    rcases hrim₂.arc_or_circle (List.mem_append_left _ hA) with ⟨-, hA'⟩ | ⟨hc, -⟩
    · show g₂ (pair₂ x) = _
      simp [g₂, hpair₂ x (hA' x hx).1]
    · exact absurd (hrim₂.notMem_map_pair (List.mem_append_left _ hA) hx
        (by rw [List.mem_map]; exact ⟨x, List.mem_flatten.2 ⟨A, hA, hx⟩, hc x hx⟩)) not_false
  -- the second rim through the circle
  have hC₂ : C₂ ∈ rimPaths S₂ arcs₂ cs₂ := hPs₂.mem_iff.1 (by simp [C₂])
  obtain ⟨P, Q, hsegs₂⟩ := List.append_of_mem (hrim₂.mem_segs.1 _ hC₂)
  have hPne : P ≠ [] := fun e => hhead₂ (by simp [hsegs₂, e, C₂])
  have hPQ : C₂ ∉ P ∧ C₂ ∉ Q := by
    have hn := hrim₂.nodup_segs
    rw [hsegs₂, List.nodup_middle, List.nodup_cons, List.mem_append] at hn
    exact not_or.1 hn.1
  obtain ⟨cP, cQ, hcs₂⟩ := List.append_of_mem (hrim₂.covered i₂)
  have hcPQ : ∀ c ∈ cP ++ cQ, c ≠ i₂ ∧ (S₂.side c).reverse ≠ C₂ := fun c hc => by
    have hn := hrim₂.nodup_circles
    rw [hcs₂, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons,
      ← List.map_append] at hn
    have e : (S₂.side c).reverse ≠ C₂ := fun e => hn.1 (List.mem_map.2 ⟨c, hc, e⟩)
    exact ⟨fun e' => e (by rw [e']), e⟩
  have hi₁ : i₁ ∉ cs₁ := (List.nodup_cons.1 hrim₁.nodup_discs).1
  -- the discs
  set Ld : List (F₁ ⊕ F₂) := cs₂.flatMap (fun c =>
    if c = i₂ then cs₁.map (fun c => Sum.inl (disc₁ c)) else [Sum.inr (disc₂ c)]) with hLd
  have hLd' : Ld = cP.map (fun c => Sum.inr (disc₂ c)) ++ cs₁.map (fun c => Sum.inl (disc₁ c)) ++
      cQ.map (fun c => Sum.inr (disc₂ c)) := by
    rw [hLd, hcs₂, List.flatMap_append, List.flatMap_cons, if_pos rfl, List.append_assoc]
    congr 1
    · exact (List.flatMap_congr fun c hc =>
        if_neg (hcPQ c (List.mem_append_left _ hc)).1).trans List.map_eq_flatMap.symm
    · congr 1
      exact (List.flatMap_congr fun c hc =>
        if_neg (hcPQ c (List.mem_append_right _ hc)).1).trans List.map_eq_flatMap.symm
  have hcov : ∀ c, (disc c).1 ∈ Ld := fun c => by
    obtain ⟨hn₁, hn₂, hc⟩ := h.disc_tube c
    rw [hLd']
    rcases hf : (disc c).1 with f | f <;> rw [hf] at hn₁ hn₂ hc
    · obtain ⟨c₁, rfl⟩ := h₁.exists_disc f (by
        rw [Sum.elim_inl] at hc; rw [hc]; exact Option.some_ne_none _)
      have hne : c₁ ≠ i₁ := fun e => hn₁ (by rw [e])
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨c₁, (List.mem_cons.1 (hrim₁.covered c₁)).resolve_left hne, rfl⟩)
    · obtain ⟨c₁, rfl⟩ := h₂.exists_disc f (by
        rw [Sum.elim_inr] at hc; rw [hc]; exact Option.some_ne_none _)
      have hne : c₁ ≠ i₂ := fun e => hn₂ (by rw [e])
      have hm := hrim₂.covered c₁
      simp only [hcs₂, List.mem_append, List.mem_cons, hne, false_or] at hm
      simp only [List.mem_append, List.mem_map]
      exact hm.elim (fun e => Or.inl (Or.inl ⟨c₁, e, rfl⟩)) fun e => Or.inr ⟨c₁, e, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : List κ, cs.map (fun c => (disc c).1) = Ld := by
    have hr : Ld ∈ Set.range (List.map fun c => (disc c).1) := by
      rw [Set.range_list_map]
      intro f hf
      rw [hLd'] at hf
      simp only [List.mem_append, List.mem_map] at hf
      rcases hf with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
      · exact h.exists_disc_tube Sum.inr_ne_inl (fun e => (hcPQ c (List.mem_append_left _ hc)).1
          (h₂.disc_injective (Sum.inr_injective e))) (by simp [h₂.colour_eq])
      · exact h.exists_disc_tube (fun e => hi₁ (h₁.disc_injective (Sum.inl_injective e) ▸ hc))
          Sum.inl_ne_inr (by simp [h₁.colour_eq])
      · exact h.exists_disc_tube Sum.inr_ne_inl (fun e => (hcPQ c (List.mem_append_right _ hc)).1
          (h₂.disc_injective (Sum.inr_injective e))) (by simp [h₂.colour_eq])
    exact hr
  have hcsall : ∀ c, c ∈ cs := fun c => by
    obtain ⟨c', hc', e⟩ := List.mem_map.1 (hcs.symm ▸ hcov c)
    rwa [← h.disc_injective (Subtype.ext e)]
  have hcirc : (cs.map fun c => ((S.side c).map j).reverse) =
      (cs₂.map fun c => (S₂.side c).reverse).flatMap (fun x =>
        if x = C₂ then cs₁.map (fun c => (S₁.side c).reverse.map g₁) else [x.map g₂]) := by
    let G : F₁ ⊕ F₂ → List ((D₁ ⊕ D₂) ⊕ Bool) := fun f =>
      ((walk (sumMap M₁ M₂) (sumBase base₁.1 base₂.1 f)).map
        fun x => Sum.inl ((sumMap M₁ M₂).flip x)).reverse
    have hG₁ : ∀ c, G (Sum.inl (disc₁ c)) = (S₁.side c).reverse.map g₁ := fun c => by
      simp only [G]
      rw [map_walk_sum_inl h₁ o₂ c]
      exact (List.map_reverse ..).symm
    have hG₂ : ∀ c, G (Sum.inr (disc₂ c)) = (S₂.side c).reverse.map g₂ := fun c => by
      simp only [G]
      rw [map_walk_sum_inr h₂ o₁ c]
      exact (List.map_reverse ..).symm
    calc (cs.map fun c => ((S.side c).map j).reverse) = Ld.map G := by
          rw [← hcs, List.map_map]
          exact List.map_congr_left fun c _ => congrArg List.reverse (h.map_side_tube c)
      _ = _ := by
          rw [hLd', hcs₂, List.map_append (l₁ := cP), List.map_cons, List.flatMap_append,
            List.flatMap_cons, if_pos rfl, List.map_append, List.map_append, List.map_map,
            List.map_map, List.map_map, List.append_assoc]
          congr 1
          · rw [List.map_eq_flatMap, List.flatMap_map]
            refine List.flatMap_congr fun c hc => ?_
            rw [if_neg (hcPQ c (List.mem_append_left _ hc)).2, Function.comp_apply, hG₂]
          · congr 1
            · exact List.map_congr_left fun c _ => hG₁ c
            · rw [List.map_eq_flatMap, List.flatMap_map]
              refine List.flatMap_congr fun c hc => ?_
              rw [if_neg (hcPQ c (List.mem_append_right _ hc)).2, Function.comp_apply, hG₂]
  -- the word of the grafted tree
  have hsame : ∀ A ∈ cs₂.map (fun c => (S₂.side c).reverse),
      A.headD b₂ = C₂.headD b₂ → A = C₂ := fun A hA e => by
    have hA' : A ∈ rimPaths S₂ arcs₂ cs₂ := List.mem_append_right _ hA
    obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil (hrim₂.ne_nil A (hrim₂.mem_segs.1 A hA'))
    refine hrim₂.eq_of_mem hA' hC₂ (x := x) List.mem_cons_self ?_
    rw [show x = C₂.headD b₂ from e, List.headD_eq_head?_getD, ha₂]
    exact List.mem_of_head? ha₂
  have harcs : ∀ A ∈ arcs₂, A ≠ C₂ ∧ (A.map pair₂).reverse ≠ C₂ := fun A hA => by
    have hn := hrim₂.segWord.perm.nodup_iff.1 hrim₂.nodup_segs
    have hc : C₂ ∈ cs₂.map fun c => (S₂.side c).reverse :=
      List.mem_map.2 ⟨i₂, hrim₂.covered i₂, rfl⟩
    rw [List.nodup_append, List.nodup_append] at hn
    exact ⟨hn.1.2.2 A hA C₂ hc, fun e => hn.2.2 C₂ (List.mem_append_right _ hc) _
      (List.mem_map.2 ⟨A, hA, e⟩) rfl⟩
  have ha₂' : C₂.headD b₂ = a₂ := by rw [List.headD_eq_head?_getD, ha₂]; rfl
  obtain ⟨AD, hw, hAD⟩ := hrim₂.segWord.graft (hd := fun A => A.headD b₂) (back' := back)
    (fun A => A.map g₂) hback₂ (hR₁.map (back' := back) (fun A => A.map g₁) hback₁) (c := C₂)
    [Sum.inr true] b₂ (hrim₂.iterate_eq hPs₂ hS₂) hsame harcs
  rw [ha₂', List.map_map] at hw
  rw [Function.comp_def, ← hcirc] at hw
  have hfilter : (cs₂.map fun c => (S₂.side c).reverse).filter (fun x => x = C₂) = [C₂] := by
    rw [List.filter_eq, List.count_eq_one_of_mem hrim₂.nodup_circles
      (List.mem_map.2 ⟨i₂, hrim₂.covered i₂, rfl⟩), List.replicate_one]
  rw [hfilter, List.flatMap_singleton] at hAD
  -- the segments
  set SD := segs₂.flatMap fun x =>
    if x = C₂ then [Sum.inr true] :: (R₁.map (·.map g₁) ++ [back [Sum.inr true]])
    else [x.map g₂]
  have hSD : SD = P.map (·.map g₂) ++
      ([Sum.inr true] :: (R₁.map (·.map g₁) ++ [[Sum.inr false]]) ++ Q.map (·.map g₂)) := by
    simp only [SD, hsegs₂, List.flatMap_append, List.flatMap_cons, if_true]
    congr 1
    · refine (List.flatMap_congr fun x hx => if_neg ?_).trans List.map_eq_flatMap.symm
      intro e
      exact hPQ.1 (e ▸ hx)
    · congr 1
      refine (List.flatMap_congr fun x hx => if_neg ?_).trans List.map_eq_flatMap.symm
      intro e
      exact hPQ.2 (e ▸ hx)
  have hne₂ : ∀ A ∈ segs₂, A ≠ [] := hrim₂.ne_nil
  have hne : ∀ A ∈ SD, A ≠ [] := by
    intro A hA
    rw [hSD] at hA
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hA
    rcases hA with ⟨B, hB, rfl⟩ | (rfl | ⟨B, hB, rfl⟩ | rfl) | ⟨B, hB, rfl⟩
    · simpa using hne₂ B (by simp [hsegs₂, hB])
    · simp
    · simpa using hrim₁.ne_nil B (List.mem_cons_of_mem _ hB)
    · simp
    · simpa using hne₂ B (by simp [hsegs₂, hB])
  have hd₀ : SD.flatten.head? = some (g₂ b₂) := by
    obtain ⟨A, segs', e, hA⟩ := hrim₂.head_eq
    obtain ⟨A', P', rfl⟩ := List.exists_cons_of_ne_nil hPne
    rw [hsegs₂, List.cons_append] at e
    obtain ⟨rfl, -⟩ := List.cons.inj e
    obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil (hne₂ A' (by simp [hsegs₂]))
    rw [List.headD_cons] at hA
    simp [hSD, hA]
  obtain ⟨hc₁, hcl₁, hnd₁, hall₁⟩ := hrim₁.cycle_at (P := []) (Q := R₁) rfl
  obtain ⟨hc₂, hcl₂, hnd₂, hall₂⟩ := hrim₂.cycle_at hsegs₂
  rw [List.append_nil] at hc₁ hcl₁ hnd₁ hall₁
  have hR₁ne : R₁.flatten ≠ [] ∧ (Q ++ P).flatten ≠ [] := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · generalize cs₁.map (fun c => (S₁.side c).reverse) = L at hR₁
      cases hR₁ with
      | nil => exact hTP rfl
      | leaf hr =>
        exact hrim₁.ne_nil _ (by simp) (List.flatten_eq_nil_iff.1 e _ List.mem_cons_self)
      | spike ha hr =>
        exact hrim₁.ne_nil _ (by simp) (List.flatten_eq_nil_iff.1 e _ List.mem_cons_self)
    · obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil P hPne
      exact hne₂ A (by simp [hsegs₂, hA]) ((List.flatten_eq_nil_iff.1 e) A (by simp [hA]))
  have hrot : SD.flatten.IsRotated (tubeRim j₁ j₂ R₁.flatten (Q ++ P).flatten) := by
    rw [hSD, List.flatten_append, List.flatten_append]
    refine List.isRotated_append.trans ?_
    simp [tubeRim, List.map_flatten, List.flatten_append, g₁, g₂]
    exact List.IsRotated.refl _
  obtain ⟨pair, b₀, arcs, segs, hrim, hsegs, harcsj, hb₀, hpair, hpair'⟩ :=
    h₁.exists_subdividedRim_tube hR₁ne.1 hc₁
      (fun x hx y hy => hcl₁ x (by rwa [List.getLast?_append_of_ne_nil _ hR₁ne.1]) y
        (by rw [List.head?_append, hy]; rfl))
      hnd₁ (fun b => (hall₁ b).imp List.mem_reverse.1 id)
      h₂ hR₁ne.2 hc₂
      (fun x hx y hy => hcl₂ x (by rwa [List.getLast?_append_of_ne_nil _ hR₁ne.2]) y
        (by rw [List.head?_append, hy]; rfl))
      hnd₂ (fun b => (hall₂ b).imp List.mem_reverse.1 id)
      h hΓ₁ hΓ₂ hΓt hcsall hw hne hrot hd₀
  -- the paths
  have hinj := h.cutRim.injective
  have : Nonempty Rm := ⟨b₀⟩
  set PsD := (PU₁ ++ PT₁).map (·.map g₁) ++ (PU₂ ++ PT₂).map (·.map g₂) ++
    [[(Sum.inr true : (D₁ ⊕ D₂) ⊕ Bool)]]
  have hpathsj : (rimPaths S arcs cs).map (·.map j) =
      AD ++ cs.map fun c => ((S.side c).map j).reverse := by
    rw [List.map_append, harcsj, List.map_map]
    exact congrArg _ (List.map_congr_left fun c _ => List.map_reverse ..)
  have hperm : PsD.Perm ((rimPaths S arcs cs).map (·.map j)) := by
    have e₁ : ((PU₁ ++ PT₁).map (·.map g₁)).Perm ((arcs₁.map (·.map g₁)) ++
        cs₁.map fun c => (S₁.side c).reverse.map g₁) := by
      have e := (List.perm_middle.symm.trans hPs₁).trans List.perm_middle
      have := ((List.Perm.cons_inv e).map (·.map g₁))
      rwa [List.map_append (l₁ := arcs₁), List.map_map] at this
    have e₂ : ((PU₂ ++ PT₂).map (·.map g₂)).Perm ((arcs₂.map (·.map g₂)) ++
        (cP.map fun c => (S₂.side c).reverse.map g₂) ++
        cQ.map fun c => (S₂.side c).reverse.map g₂) := by
      have hPs₂' := hPs₂
      rw [rimPaths, hcs₂, List.map_append, List.map_cons, ← List.append_assoc] at hPs₂'
      have e := (List.perm_middle.symm.trans hPs₂').trans List.perm_middle
      have := ((List.Perm.cons_inv e).map (·.map g₂))
      rwa [List.map_append (l₁ := _ ++ _), List.map_append (l₁ := arcs₂), List.map_map,
        List.map_map] at this
    have e₃ : (cs.map fun c => ((S.side c).map j).reverse) =
        (cP.map fun c => (S₂.side c).reverse.map g₂) ++
        (cs₁.map fun c => (S₁.side c).reverse.map g₁) ++
        cQ.map fun c => (S₂.side c).reverse.map g₂ := by
      rw [hcirc, hcs₂, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
        if_pos rfl, List.flatMap_map, List.flatMap_map, List.append_assoc]
      congr 1
      · exact (List.flatMap_congr fun c hc =>
          if_neg (hcPQ c (List.mem_append_left _ hc)).2).trans List.map_eq_flatMap.symm
      · congr 1
        exact (List.flatMap_congr fun c hc =>
          if_neg (hcPQ c (List.mem_append_right _ hc)).2).trans List.map_eq_flatMap.symm
    rw [hpathsj, e₃]
    refine Multiset.coe_eq_coe.1 ?_
    have n₁ := Multiset.coe_eq_coe.2 e₁
    have n₂ := Multiset.coe_eq_coe.2 e₂
    have n₃ := Multiset.coe_eq_coe.2 hAD
    simp only [PsD, ← Multiset.coe_add, ← Multiset.cons_coe] at n₁ n₂ n₃ ⊢
    rw [n₁, n₂, n₃]
    simp only [Multiset.coe_nil, add_zero, ← Multiset.singleton_add]
    abel
  set gj := Function.invFun j
  have hgj : ∀ A : List Rm, (A.map j).map gj = A := fun A => by
    rw [List.map_map, (Function.invFun_comp hinj : gj ∘ j = id), List.map_id]
  set Ps := PsD.map (·.map gj)
  have hPs : Ps.Perm (rimPaths S arcs cs) := by
    refine (hperm.map _).trans (List.Perm.of_eq ?_)
    rw [List.map_map]
    exact (List.map_congr_left fun A _ => hgj A).trans (List.map_id _)
  have hPsj : Ps.map (·.map j) = PsD := by
    rw [List.map_map]
    refine (List.map_congr_left fun A hA => ?_).trans (List.map_id _)
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 (hperm.mem_iff.1 hA)
    exact congrArg (List.map j) (hgj B)
  obtain ⟨σ, p, d, hS, hd⟩ := hrim.exists_treePathShape_perm hPs
  have hl : (pathSides Ps).map j = (((pathSides PU₁ ++ pathSides PT₁).map j₁).map Sum.inl ++
      ((pathSides PU₂ ++ pathSides PT₂).map j₂).map Sum.inr).map Sum.inl := by
    have e : (pathSides Ps).map j = pathSides PsD := by
      rw [← hPsj]
      simp [pathSides, List.map_flatten, List.map_map, Function.comp_def, List.map_reverse,
        List.map_tail]
    rw [e]
    simp [pathSides, PsD, List.map_flatten, List.map_map, Function.comp_def, List.map_reverse,
      List.map_tail, g₁, g₂]
  let sgn : Rm → Bool := fun b => (tubeOrientation ⟨sumBase base₁.1 base₂.1,
      face_sumBase base₁.2 base₂.2⟩ (sumOrientation q₁ q₂)
      (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).1
    ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
      (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).flip (j b))
  have hsgn : ∀ a ∈ pathSides Ps, sgn (S.next a) = sgn a := by
    intro a ha
    simp only [pathSides, List.mem_flatten, List.mem_map] at ha
    obtain ⟨_, ⟨A, hA, rfl⟩, ha⟩ := ha
    obtain ⟨u, x, v, hAe⟩ := exists_eq_append_of_mem_tail (List.mem_reverse.1 ha)
    rw [hrim.next_eq (hrim.mem_segs.1 A (hPs.mem_iff.1 hA)) hAe]
    have hAj : A.map j ∈ PsD := hPsj ▸ List.mem_map_of_mem hA
    rw [hAe] at hAj
    simp only [PsD, List.mem_append, List.mem_map, List.mem_singleton] at hAj
    rcases hAj with (⟨B, hB, e⟩ | ⟨B, hB, e⟩) | e
    · simp only [List.map_append, List.map_cons] at e
      obtain ⟨u', r', rfl, -, e⟩ := List.map_eq_append_iff.1 e
      obtain ⟨x', r'', rfl, hx, e⟩ := List.map_eq_cons_iff.1 e
      obtain ⟨a', v', rfl, hja, -⟩ := List.map_eq_cons_iff.1 e
      have hB' : u' ++ x' :: a' :: v' ∈ rimPaths S₁ arcs₁ (i₁ :: cs₁) := hPs₁.mem_iff.1 (by
        rcases hB with hB | hB <;> simp [hB])
      have hmem : a' ∈ pathSides (PU₁ ++ PT₁) := List.mem_flatten.2 ⟨_, List.mem_map_of_mem
        (List.mem_append.2 hB), List.mem_reverse.2 (by rcases u' with _ | _ <;> simp)⟩
      have hs := hsgn₁ a' hmem
      rw [hrim₁.next_eq (hrim₁.mem_segs.1 _ hB') rfl, ← hq₁ x', ← hq₁ a'] at hs
      simp only [sgn, ← hx, ← hja]
      exact hs
    · simp only [List.map_append, List.map_cons] at e
      obtain ⟨u', r', rfl, -, e⟩ := List.map_eq_append_iff.1 e
      obtain ⟨x', r'', rfl, hx, e⟩ := List.map_eq_cons_iff.1 e
      obtain ⟨a', v', rfl, hja, -⟩ := List.map_eq_cons_iff.1 e
      have hB' : u' ++ x' :: a' :: v' ∈ rimPaths S₂ arcs₂ cs₂ := hPs₂.mem_iff.1 (by
        rcases hB with hB | hB <;> simp [hB])
      have hmem : a' ∈ pathSides (PU₂ ++ PT₂) := List.mem_flatten.2 ⟨_, List.mem_map_of_mem
        (List.mem_append.2 hB), List.mem_reverse.2 (by rcases u' with _ | _ <;> simp)⟩
      have hs := hsgn₂ a' hmem
      rw [hrim₂.next_eq (hrim₂.mem_segs.1 _ hB') rfl, ← hq₂ x', ← hq₂ a'] at hs
      simp only [sgn, ← hx, ← hja]
      exact hs
    · have := congrArg List.length e
      simp at this
      omega
  refine ⟨pair, b₀, arcs, segs, Ps, cs, σ, p, d, sgn, hrim, hPs, hPsj, hcs,
    hS.congr_sign hsgn, hd, fun b => rfl, hsgn, hl, ?_, hpair, hpair'⟩
  rw [hb₀, if_neg]
  intro e
  have hb₂P : b₂ ∈ (Q ++ P).flatten := by
    obtain ⟨A, segs', he, hA⟩ := hrim₂.head_eq
    obtain ⟨A', P', rfl⟩ := List.exists_cons_of_ne_nil hPne
    rw [hsegs₂, List.cons_append] at he
    obtain ⟨rfl, -⟩ := List.cons.inj he
    obtain ⟨x, u, rfl⟩ := List.exists_cons_of_ne_nil (hne₂ A' (by simp [hsegs₂]))
    rw [List.headD_cons] at hA
    simp [hA]
  exact (List.nodup_append.1 hnd₂).2.2 a₂ (List.mem_of_head? ha₂) b₂ hb₂P e.symm

end ShortProofs.TuraevViroExtended
