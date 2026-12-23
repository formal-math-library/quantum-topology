/-
The rims of trees glued along tubes, with the stems cut at the branches.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SameShape
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeDiscs
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeRim

/-!
# The rims of glued trees

A part whose rim is read from the circle at its end of a tube is grafted at a leaf of a second
part that hangs on one arc.  In the rim of the band on the tube that arc and the edge of the tube
are one segment, the stem, which ends at the branch of the first part; when the first part is one
branch, its arc joins the stem.  Applied to the two tubes of pants glued to pants and an annulus
this gives the rims of the two trees, with their segments as lists of darts.

## Main results

* `IsSubdividedRim.reread`: one rim cut into segments in another way.
* `IsBandIn.colour_flip_ne_none`: across a side that is its own partner is a disc.
* `IsBandIn.isNextIn_segs`, `IsBandIn.exists_third_at_branch`: the turns and the third edge at
  a branch.
* `IsBandIn.exists_graftedRim_tube`: **the grafted rim.**
* `IsBandIn.exists_extendedRim_tube`: **the arc continued through a tube.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet TreeShape

namespace IsSubdividedRim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs segs : List (List Rm)} {cs : List κ}
  (h : IsSubdividedRim S pair b₀ T arcs cs segs)

include h

/-- Partners have each other as partners. -/
theorem pair_pair (b : Rm) : pair (pair b) = b := by
  obtain ⟨A, hA, hbA⟩ := List.mem_flatten.1 (h.cover b)
  rcases List.mem_append.1 (h.segWord.perm.mem_iff.1 hA) with hp | hp
  · rcases h.arc_or_circle hp with ⟨hA', -⟩ | ⟨hfix, -⟩
    · exact h.pair_arc b (List.mem_flatten.2 ⟨A, hA', hbA⟩)
    · rw [hfix b hbA, hfix b hbA]
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hbA)
    rw [h.pair_arc a (List.mem_flatten.2 ⟨B, hB, ha⟩)]

/-- The rim has no repetitions. -/
theorem nodup_flatten : segs.flatten.Nodup :=
  (h.segWord.perm.flatten).nodup_iff.2 h.nodup

/-- An arc back, renamed by a map under which partners are flips. -/
theorem map_back {X : Type*} {g : Rm → X} {φ : X → X}
    (hφ : ∀ b, pair b ≠ b → φ (g b) = g (pair b)) {A : List Rm} (hA : A ∈ arcs) :
    (A.map pair).reverse.map g = ((A.map g).map φ).reverse := by
  simp only [List.map_reverse, List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun x hx => (hφ x fun e => ?_).symm)
  exact h.notMem_map_pair (List.mem_append_left _ hA) hx
    (List.mem_map.2 ⟨x, List.mem_flatten.2 ⟨A, hA, hx⟩, e⟩)

/-- **One rim cut in another way**: segments with the same cyclic word that follow each other as
the darts of a tree. -/
theorem reread [Finite Rm] {T' : TreeShape} {arcs' segs' : List (List Rm)} {cs' : List κ}
    (hw : T'.IsSegmentWord (fun A => (A.map pair).reverse) segs' arcs'
      (cs'.map fun c => (S.side c).reverse))
    (hne : ∀ A ∈ segs', A ≠ []) (hrot : segs'.flatten.IsRotated segs.flatten) {b₁ : Rm}
    (hb : segs'.flatten.head? = some b₁) (hcs : ∀ c, c ∈ cs') :
    IsSubdividedRim S pair b₁ T' arcs' cs' segs' := by
  obtain ⟨hc, hl⟩ := h.isChain_flatten
  obtain ⟨hc', hl'⟩ := isChain_close_of_isRotated hrot hc hl
  have hsymm : ∀ {x y : Rm}, S.next y = x → (⇑S.next⁻¹) x = y := fun e => by
    rw [← e]
    exact S.next.symm_apply_apply _
  refine ⟨hw, hne, iterate_minimalPeriod_eq_of_isChain _ (hrot.nodup_iff.2 h.nodup_flatten)
    (hc'.imp fun _ _ e => hsymm e) ?_ hb, fun b => hrot.mem_iff.2 (h.cover b),
    fun b _ => h.pair_pair b, h.pair_circle, hcs⟩
  obtain ⟨x, hx⟩ : ∃ x, segs'.flatten.getLast? = some x :=
    ⟨_, List.getLast?_eq_some_getLast fun e => by simp [e] at hb⟩
  rw [hx, hb, Option.map_some, hsymm (hl' x hx b₁ hb)]

end IsSubdividedRim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Across a side that is its own partner is a disc. -/
theorem IsBandIn.colour_flip_ne_none {Rm κ D V E F : Type t} [Finite D]
    {S : BandShape C Rm κ} {M : CombinatorialMapB D V E F} {o : Orientation M}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
    {j : Rm → D} {disc : κ → F} (h : IsBandIn S M o base Y Γ j disc) {pair : Rm → Rm} {b₀ : Rm}
    {T : TreeShape} {arcs segs : List (List Rm)} {cs : List κ}
    (hrim : IsSubdividedRim S pair b₀ T arcs cs segs) {b : Rm} (hb : pair b = b) :
    Y (M.face (M.flip (j b))) ≠ none := by
  obtain ⟨c, hc⟩ := hrim.exists_side_of_pair_eq hb
  have hd : M.flip (j b) ∈ walk M (base.1 (disc c)) := by
    rw [← h.side_eq]
    exact List.mem_map_of_mem hc
  rw [((mem_walk_iff M _ _).1 hd).trans (base.2 _), h.colour_eq]
  exact Option.some_ne_none _

section Branch

variable {Rm κ D V E F : Type t} [Finite D] [Finite Rm] {S : BandShape C Rm κ}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : Rm → D} {disc : κ → F} {pair : Rm → Rm} {b₀ : Rm} {T : TreeShape}
  {arcs segs : List (List Rm)} {cs : List κ} {P Q Z : List (List Rm)} {A A' : List Rm}

/-- Where a segment follows another the spine turns from it back to the other. -/
theorem IsBandIn.isNextIn_segs (h : IsBandIn S M o base Y Γ j disc)
    (hrim : IsSubdividedRim S pair b₀ T arcs cs segs) (he : segs = P ++ A :: A' :: Q)
    (hA : A ≠ []) (hA' : A' ≠ []) :
    IsNextIn M Γ (j (A'.head hA')) (M.flip (j (A.getLast hA))) := by
  obtain ⟨hc, -, -, -⟩ := hrim.cycle_at he
  rw [List.cons_append, List.flatten_cons] at hc
  obtain ⟨-, -, hlink⟩ := List.isChain_append.1 hc
  rw [← hlink _ (List.getLast?_eq_some_getLast hA) _ (by
    rw [List.head?_append_of_ne_nil _ hA']; exact List.head?_eq_some_head hA')]
  exact h.isNextIn_next _

/-- **The third edge at a branch**: where the arc `AQ` follows the arc `AP` and `R` follows `AQ`
back, `R` starts at their common point, apart from the two. -/
theorem IsBandIn.exists_third_at_branch {AP AQ R : List Rm}
    (h : IsBandIn S M o base Y Γ j disc) (hrim : IsSubdividedRim S pair b₀ T arcs cs segs)
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b)) (hP : AP ≠ []) (hQ : AQ ≠ [])
    (hmem : AP ∈ arcs ∧ AQ ∈ arcs)
    (he : segs = P ++ AP :: AQ :: (Q ++ (AQ.map pair).reverse :: R :: Z)) (hR : R ≠ [])
    (hback : R ≠ (AP.map pair).reverse) :
    ∃ d, M.vert d = M.vert (j (AQ.head hQ)) ∧ M.edge d ∈ Γ ∧ d ≠ j (AQ.head hQ) ∧
      d ≠ M.flip (j (AP.getLast hP)) := by
  have hbQ : (AQ.map pair).reverse ≠ [] := by simp [hQ]
  have hflip : ∀ A ∈ arcs, ∀ x ∈ A, M.flip (j x) = j (pair x) := fun A hA x hx =>
    hpair x fun e => hrim.notMem_map_pair (List.mem_append_left _ hA) hx
      (List.mem_map.2 ⟨x, List.mem_flatten.2 ⟨A, hA, hx⟩, e⟩)
  have hn := (h.isNextIn_segs hrim (P := P ++ AP :: AQ :: Q) (A := (AQ.map pair).reverse) (A' := R)
    (Q := Z) (by simp [he]) hbQ hR).vert_eq
  have hlast : M.flip (j ((AQ.map pair).reverse.getLast hbQ)) = j (AQ.head hQ) := by
    simp [List.getLast_reverse, List.head_map, ← hflip AQ hmem.2 _ (List.head_mem hQ),
      M.flip_flip]
  rw [hlast] at hn
  have hsegs : R ∈ segs ∧ AQ ∈ segs ∧ (AP.map pair).reverse ∈ segs :=
    ⟨by simp [he], by simp [he], hrim.mem_segs.2 AP hmem.1⟩
  have hdisj : ∀ {X : List Rm}, X ∈ segs → R ≠ X → ∀ x ∈ X, R.head hR ≠ x :=
    fun {X} hX hne x hx e => by
      have : Std.Symm (@List.Disjoint Rm) := ⟨fun _ _ d => d.symm⟩
      exact (List.nodup_flatten.1 hrim.nodup_flatten).2.forall hsegs.1 hX hne (List.head_mem hR)
        (e ▸ hx)
  refine ⟨j (R.head hR), hn.symm, (h.edge_mem _).1, fun e => ?_, fun e => ?_⟩
  · refine hdisj hsegs.2.1 (fun e' => ?_) _ (List.head_mem hQ) (h.cutRim.injective e)
    have hnd := hrim.nodup_segs
    rw [he, List.nodup_append] at hnd
    simp [e'] at hnd
  · rw [hflip AP hmem.1 _ (List.getLast_mem hP)] at e
    exact hdisj hsegs.2.2 hback (pair (AP.getLast hP))
      (List.mem_reverse.2 (List.mem_map_of_mem (List.getLast_mem hP))) (h.cutRim.injective e)

end Branch

section Tube

variable {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} [Finite Rm₁] [Finite Rm₂]
  {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂}
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ : Orientation M₁} {o₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂} {i₁ : κ₁} {i₂ : κ₂}
  {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂} {TP q c : TreeShape}
  {arcs₁ R₁ : List (List Rm₁)} {cs₁ : List κ₁}
  {Wq Wc aq ac : List (List Rm₂)} {cq cc : List κ₂} {B : List Rm₂}
  {Γ : Set ((E₁ ⊕ E₂) ⊕ PUnit.{t + 1})} {j : Rm → (D₁ ⊕ D₂) ⊕ Bool}
  {disc : κ → {a : F₁ ⊕ F₂ // a ≠ Sum.inr (disc₂ i₂)}}

open Classical in
/-- Segments of the word of the tube, arranged as the darts of a tree, are the rim. -/
private theorem IsBandIn.exists_cutRim_tube
    (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁) (hR₁ : R₁ ≠ [])
    (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ (leaf TP) arcs₁ (i₁ :: cs₁)
      ((S₁.side i₁).reverse :: R₁))
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂)
    {T₂ : TreeShape} {arcs₂ : List (List Rm₂)}
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ T₂ arcs₂
      (cq ++ i₂ :: cc) (Wq ++ B :: (S₂.side i₂).reverse :: (B.map pair₂).reverse :: Wc))
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) {T : TreeShape}
    {SD AD : List (List ((D₁ ⊕ D₂) ⊕ Bool))}
    (hw : T.IsSegmentWord (fun A => (A.map (Sum.map (Sum.map M₁.flip M₂.flip) not)).reverse) SD AD
      (((cq.map fun i => (S₂.side i).reverse).map
          (·.map fun b => Sum.inl (Sum.inr (j₂ b)))) ++
        ((cs₁.map fun i => (S₁.side i).reverse).map (·.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
          (cc.map fun i => (S₂.side i).reverse).map (·.map fun b => Sum.inl (Sum.inr (j₂ b))))))
    (hne : ∀ A ∈ SD, A ≠ [])
    (hflat : SD.flatten = (Wq.flatten ++ B).map (fun b => Sum.inl (Sum.inr (j₂ b))) ++
      Sum.inr true :: (R₁.flatten.map (fun b => Sum.inl (Sum.inl (j₁ b))) ++
        Sum.inr false :: ((B.map pair₂).reverse ++ Wc.flatten).map
          fun b => Sum.inl (Sum.inr (j₂ b)))) :
    let g₂ : Rm₂ → (D₁ ⊕ D₂) ⊕ Bool := fun b => Sum.inl (Sum.inr (j₂ b))
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs : List (List Rm)) (cs : List κ),
      IsSubdividedRim S pair b₀ (T) arcs cs segs ∧
      segs.map (·.map j) = SD ∧
      arcs.map (·.map j) = AD ∧
      cs.map (fun i => (disc i).1) = cq.map (fun i => Sum.inr (disc₂ i)) ++
        cs₁.map (fun i => Sum.inl (disc₁ i)) ++ cc.map (fun i => Sum.inr (disc₂ i)) ∧
      j b₀ = g₂ b₂ ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      ∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none := by
  intro g₂
  set g₁ : Rm₁ → (D₁ ⊕ D₂) ⊕ Bool := fun b => Sum.inl (Sum.inl (j₁ b))
  set back : List ((D₁ ⊕ D₂) ⊕ Bool) → List ((D₁ ⊕ D₂) ⊕ Bool) := fun A =>
    (A.map (Sum.map (Sum.map M₁.flip M₂.flip) not)).reverse
  -- the discs
  have hnd := hrim₂.nodup_discs
  rw [List.nodup_middle, List.nodup_cons] at hnd
  have hi₁ : i₁ ∉ cs₁ := (List.nodup_cons.1 hrim₁.nodup_discs).1
  set Ld : List (F₁ ⊕ F₂) := cq.map (fun i => Sum.inr (disc₂ i)) ++
    cs₁.map (fun i => Sum.inl (disc₁ i)) ++ cc.map (fun i => Sum.inr (disc₂ i)) with hLd
  obtain ⟨cs, hcs⟩ : ∃ cs : List κ, cs.map (fun i => (disc i).1) = Ld := by
    have hr : Ld ∈ Set.range (List.map fun i => (disc i).1) := by
      rw [Set.range_list_map]
      intro f hf
      simp only [hLd, List.mem_append, List.mem_map] at hf
      rcases hf with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
      · exact h.exists_disc_tube Sum.inr_ne_inl (fun e => hnd.1 (List.mem_append_left _
          (h₂.disc_injective (Sum.inr_injective e) ▸ hi))) (by simp [h₂.colour_eq])
      · exact h.exists_disc_tube (fun e => hi₁ (h₁.disc_injective (Sum.inl_injective e) ▸ hi))
          Sum.inl_ne_inr (by simp [h₁.colour_eq])
      · exact h.exists_disc_tube Sum.inr_ne_inl (fun e => hnd.1 (List.mem_append_right _
          (h₂.disc_injective (Sum.inr_injective e) ▸ hi))) (by simp [h₂.colour_eq])
    exact hr
  have hcsall : ∀ i, i ∈ cs := fun i => by
    obtain ⟨hn₁, hn₂, hcol⟩ := h.disc_tube i
    have hmem : (disc i).1 ∈ Ld := by
      rcases hf : (disc i).1 with f | f <;> rw [hf] at hn₁ hn₂ hcol
      · obtain ⟨i', rfl⟩ := h₁.exists_disc f (by
          rw [Sum.elim_inl] at hcol; rw [hcol]; exact Option.some_ne_none _)
        have hne : i' ≠ i₁ := fun e => hn₁ (by rw [e])
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨i', (List.mem_cons.1 (hrim₁.covered i')).resolve_left hne, rfl⟩))
      · obtain ⟨i', rfl⟩ := h₂.exists_disc f (by
          rw [Sum.elim_inr] at hcol; rw [hcol]; exact Option.some_ne_none _)
        have hne : i' ≠ i₂ := fun e => hn₂ (by rw [e])
        have hm := hrim₂.covered i'
        simp only [List.mem_append, List.mem_cons, hne, false_or] at hm
        simp only [hLd, List.mem_append, List.mem_map]
        exact hm.elim (fun e => Or.inl (Or.inl ⟨i', e, rfl⟩)) fun e => Or.inr ⟨i', e, rfl⟩
    obtain ⟨i', hi', e⟩ := List.mem_map.1 (hcs.symm ▸ hmem)
    rwa [← h.disc_injective (Subtype.ext e)]
  have hcirc : (cs.map fun i => ((S.side i).map j).reverse) =
      ((cq.map fun i => (S₂.side i).reverse).map (·.map g₂)) ++
        ((cs₁.map fun i => (S₁.side i).reverse).map (·.map g₁) ++
          (cc.map fun i => (S₂.side i).reverse).map (·.map g₂)) := by
    let G : F₁ ⊕ F₂ → List ((D₁ ⊕ D₂) ⊕ Bool) := fun f =>
      ((walk (sumMap M₁ M₂) (sumBase base₁.1 base₂.1 f)).map
        fun x => Sum.inl ((sumMap M₁ M₂).flip x)).reverse
    have hG₁ : ∀ i, G (Sum.inl (disc₁ i)) = (S₁.side i).reverse.map g₁ := fun i => by
      simp only [G]
      rw [map_walk_sum_inl h₁ o₂ i]
      exact (List.map_reverse ..).symm
    have hG₂ : ∀ i, G (Sum.inr (disc₂ i)) = (S₂.side i).reverse.map g₂ := fun i => by
      simp only [G]
      rw [map_walk_sum_inr h₂ o₁ i]
      exact (List.map_reverse ..).symm
    calc (cs.map fun i => ((S.side i).map j).reverse) = Ld.map G := by
          rw [← hcs, List.map_map]
          exact List.map_congr_left fun i _ => congrArg List.reverse (h.map_side_tube i)
      _ = _ := by
          rw [hLd, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map,
            List.map_map, List.map_map, List.map_map, List.append_assoc]
          simp only [Function.comp_def, hG₁, hG₂]
  rw [← hcirc] at hw
  have hd₀ : SD.flatten.head? = some (g₂ b₂) := by
    obtain ⟨A, segs', e, hA⟩ := hrim₂.head_eq
    obtain ⟨x, u, hx⟩ := List.exists_cons_of_ne_nil (hrim₂.ne_nil A (by rw [e]; simp))
    subst hx
    rw [List.headD_cons] at hA
    subst hA
    rcases Wq with _ | ⟨A, Wq⟩ <;> simp only [List.nil_append, List.cons_append] at e <;>
      obtain ⟨rfl, -⟩ := List.cons.inj e <;> simp [hflat, g₂]
  have hsegs₂ : Wq ++ B :: (S₂.side i₂).reverse :: (B.map pair₂).reverse :: Wc =
      (Wq ++ [B]) ++ (S₂.side i₂).reverse :: ((B.map pair₂).reverse :: Wc) := by simp
  obtain ⟨hc₁, hcl₁, hnd₁, hall₁⟩ := hrim₁.cycle_at (P := []) (Q := R₁) rfl
  obtain ⟨hc₂, hcl₂, hnd₂, hall₂⟩ := hrim₂.cycle_at hsegs₂
  rw [List.append_nil] at hc₁ hcl₁ hnd₁ hall₁
  set L₂ := (((B.map pair₂).reverse :: Wc) ++ (Wq ++ [B])).flatten
  have hne' : R₁.flatten ≠ [] ∧ L₂ ≠ [] := by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨A, hA⟩ := List.exists_mem_of_ne_nil R₁ hR₁
      exact hrim₁.ne_nil A (by simp [hA]) (List.flatten_eq_nil_iff.1 e A hA)
    · exact hrim₂.ne_nil B (by simp) (List.flatten_eq_nil_iff.1 e B (by simp))
  have hrot : SD.flatten.IsRotated (tubeRim j₁ j₂ R₁.flatten L₂) := by
    rw [hflat]
    refine List.isRotated_append.trans ?_
    simp [tubeRim, L₂]
    exact List.IsRotated.refl _
  obtain ⟨pair, b₀, arcs, segs, hrim, hsegs, harcsj, hb₀, hpair, hpair'⟩ :=
    h₁.exists_subdividedRim_tube hne'.1 hc₁
      (fun x hx y hy => hcl₁ x (by rwa [List.getLast?_append_of_ne_nil _ hne'.1]) y
        (by rw [List.head?_append, hy]; rfl))
      hnd₁ (fun b => (hall₁ b).imp List.mem_reverse.1 id)
      h₂ hne'.2 hc₂
      (fun x hx y hy => hcl₂ x (by rwa [List.getLast?_append_of_ne_nil _ hne'.2]) y
        (by rw [List.head?_append, hy]; rfl))
      hnd₂ (fun b => (hall₂ b).imp List.mem_reverse.1 id)
      h hΓ₁ hΓ₂ hΓt hcsall hw hne hrot hd₀
  exact ⟨pair, b₀, arcs, segs, cs, hrim, hsegs, harcsj, hcs, hb₀, hpair, hpair'⟩

open Classical in
/-- **The grafted rim.**  The second part has the arc `B` to its circle at the tube, between the
branches `q` and `c`; the first is read from its circle at the tube. -/
theorem IsBandIn.exists_graftedRim_tube
    (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁)
    (hp₁ : ∀ b, pair₁ b ≠ b → M₁.flip (j₁ b) = j₁ (pair₁ b)) (hR₁ : R₁ ≠ [])
    (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ (leaf TP) arcs₁ (i₁ :: cs₁)
      ((S₁.side i₁).reverse :: R₁))
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂)
    (hp₂ : ∀ b, pair₂ b ≠ b → M₂.flip (j₂ b) = j₂ (pair₂ b))
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ (q.append (spike (leaf nil) c)) (aq ++ B :: ac)
      (cq ++ i₂ :: cc) (Wq ++ B :: (S₂.side i₂).reverse :: (B.map pair₂).reverse :: Wc))
    (hq : q.IsSegmentWord (fun A => (A.map pair₂).reverse) Wq aq
      (cq.map fun i => (S₂.side i).reverse))
    (hc : c.IsSegmentWord (fun A => (A.map pair₂).reverse) Wc ac
      (cc.map fun i => (S₂.side i).reverse))
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) :
    let g₁ : Rm₁ → (D₁ ⊕ D₂) ⊕ Bool := fun b => Sum.inl (Sum.inl (j₁ b))
    let g₂ : Rm₂ → (D₁ ⊕ D₂) ⊕ Bool := fun b => Sum.inl (Sum.inr (j₂ b))
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs : List (List Rm)) (cs : List κ),
      IsSubdividedRim S pair b₀ (q.append (spike TP c)) arcs cs segs ∧
      segs.map (·.map j) = Wq.map (·.map g₂) ++ (B.map g₂ ++ [Sum.inr true]) ::
        (R₁.map (·.map g₁) ++ (Sum.inr false :: (B.map pair₂).reverse.map g₂) ::
          Wc.map (·.map g₂)) ∧
      arcs.map (·.map j) = aq.map (·.map g₂) ++ (B.map g₂ ++ [Sum.inr true]) ::
        (arcs₁.map (·.map g₁) ++ ac.map (·.map g₂)) ∧
      cs.map (fun i => (disc i).1) = cq.map (fun i => Sum.inr (disc₂ i)) ++
        cs₁.map (fun i => Sum.inl (disc₁ i)) ++ cc.map (fun i => Sum.inr (disc₂ i)) ∧
      j b₀ = g₂ b₂ ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      ∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none := by
  intro g₁ g₂
  let back := fun A : List ((D₁ ⊕ D₂) ⊕ Bool) =>
    (A.map (Sum.map (Sum.map M₁.flip M₂.flip) not)).reverse
  have hback₁ : ∀ A ∈ arcs₁, (A.map pair₁).reverse.map g₁ = back (A.map g₁) := fun A hA =>
    hrim₁.map_back (fun b hb => congrArg (fun d => Sum.inl (Sum.inl d)) (hp₁ b hb)) hA
  have hback₂ : ∀ A ∈ aq ++ B :: ac, (A.map pair₂).reverse.map g₂ = back (A.map g₂) := fun A hA =>
    hrim₂.map_back (fun b hb => congrArg (fun d => Sum.inl (Sum.inr d)) (hp₂ b hb)) hA
  have hTP : TP.IsSegmentWord (fun A => (A.map pair₁).reverse) R₁ arcs₁
      (cs₁.map fun i => (S₁.side i).reverse) := by
    have hw := hrim₁.segWord
    rw [List.map_cons] at hw
    cases hw with
    | leaf hr => exact hr
  have hstem : back (B.map g₂ ++ [Sum.inr true]) =
      Sum.inr false :: (B.map pair₂).reverse.map g₂ := by
    rw [hback₂ B (by simp)]
    simp [back]
  refine h₁.exists_cutRim_tube hR₁ hrim₁ h₂ hrim₂ h hΓ₁ hΓ₂ hΓt
    (hstem ▸ (hq.map (fun A => A.map g₂) fun A hA => hback₂ A (List.mem_append_left _ hA)).append
      (.spike (hTP.map (fun A => A.map g₁) hback₁)
        (hc.map (fun A => A.map g₂) fun A hA => hback₂ A (by simp [hA]))))
    (fun A hA => ?_) (by simp [List.map_flatten, g₁, g₂])
  simp only [List.mem_append, List.mem_cons, List.mem_map] at hA
  rcases hA with ⟨A, hA, rfl⟩ | rfl | ⟨A, hA, rfl⟩ | rfl | ⟨A, hA, rfl⟩
  · simpa using hrim₂.ne_nil A (by simp [hA])
  · simp
  · simpa using hrim₁.ne_nil A (by simp [hA])
  · simp
  · simpa using hrim₂.ne_nil A (by simp [hA])

open Classical in
/-- **The arc continued through a tube.**  When the first part is one arc `A` with the branch `a`
at its end, the arc `B`, the tube and `A` make one stem. -/
theorem IsBandIn.exists_extendedRim_tube {a : TreeShape} {A : List Rm₁}
    {Ra aa : List (List Rm₁)} {ca : List κ₁}
    (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁)
    (hp₁ : ∀ b, pair₁ b ≠ b → M₁.flip (j₁ b) = j₁ (pair₁ b))
    (hrim₁ : IsSubdividedRim S₁ pair₁ b₁ (leaf (spike a nil)) (A :: aa) (i₁ :: ca)
      ((S₁.side i₁).reverse :: A :: (Ra ++ [(A.map pair₁).reverse])))
    (ha : a.IsSegmentWord (fun A => (A.map pair₁).reverse) Ra aa
      (ca.map fun i => (S₁.side i).reverse))
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂)
    (hp₂ : ∀ b, pair₂ b ≠ b → M₂.flip (j₂ b) = j₂ (pair₂ b))
    (hrim₂ : IsSubdividedRim S₂ pair₂ b₂ (q.append (spike (leaf nil) c)) (aq ++ B :: ac)
      (cq ++ i₂ :: cc) (Wq ++ B :: (S₂.side i₂).reverse :: (B.map pair₂).reverse :: Wc))
    (hq : q.IsSegmentWord (fun A => (A.map pair₂).reverse) Wq aq
      (cq.map fun i => (S₂.side i).reverse))
    (hc : c.IsSegmentWord (fun A => (A.map pair₂).reverse) Wc ac
      (cc.map fun i => (S₂.side i).reverse))
    (h : IsBandIn S (tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1,
        face_sumBase base₁.2 base₂.2⟩ (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂)))
      (tubeOrientation _ (sumOrientation o₁ o₂) Sum.inl_ne_inr) (tubeBase _ _ Sum.inl_ne_inr)
      (tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)) Γ j disc)
    (hΓ₁ : ∀ x, Sum.inl (Sum.inl (M₁.edge x)) ∈ Γ ↔ M₁.edge x ∈ Γ₁ ∧
      ¬(M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁))
    (hΓ₂ : ∀ x, Sum.inl (Sum.inr (M₂.edge x)) ∈ Γ ↔ M₂.edge x ∈ Γ₂ ∧
      ¬(M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂))
    (hΓt : Sum.inr PUnit.unit ∈ Γ) :
    let g₁ : Rm₁ → (D₁ ⊕ D₂) ⊕ Bool := fun b => Sum.inl (Sum.inl (j₁ b))
    let g₂ : Rm₂ → (D₁ ⊕ D₂) ⊕ Bool := fun b => Sum.inl (Sum.inr (j₂ b))
    let stem := B.map g₂ ++ Sum.inr true :: A.map g₁
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs : List (List Rm)) (cs : List κ),
      IsSubdividedRim S pair b₀ (q.append (spike a c)) arcs cs segs ∧
      segs.map (·.map j) = Wq.map (·.map g₂) ++ stem :: (Ra.map (·.map g₁) ++
        ((A.map pair₁).reverse.map g₁ ++ Sum.inr false :: (B.map pair₂).reverse.map g₂) ::
          Wc.map (·.map g₂)) ∧
      arcs.map (·.map j) = aq.map (·.map g₂) ++ stem ::
        (aa.map (·.map g₁) ++ ac.map (·.map g₂)) ∧
      cs.map (fun i => (disc i).1) = cq.map (fun i => Sum.inr (disc₂ i)) ++
        ca.map (fun i => Sum.inl (disc₁ i)) ++ cc.map (fun i => Sum.inr (disc₂ i)) ∧
      j b₀ = g₂ b₂ ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      ∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none := by
  intro g₁ g₂ stem
  let back := fun A : List ((D₁ ⊕ D₂) ⊕ Bool) =>
    (A.map (Sum.map (Sum.map M₁.flip M₂.flip) not)).reverse
  have hback₁ : ∀ X ∈ A :: aa, (X.map pair₁).reverse.map g₁ = back (X.map g₁) := fun X hX =>
    hrim₁.map_back (fun b hb => congrArg (fun d => Sum.inl (Sum.inl d)) (hp₁ b hb)) hX
  have hback₂ : ∀ X ∈ aq ++ B :: ac, (X.map pair₂).reverse.map g₂ = back (X.map g₂) := fun X hX =>
    hrim₂.map_back (fun b hb => congrArg (fun d => Sum.inl (Sum.inr d)) (hp₂ b hb)) hX
  have hstem : back stem = (A.map pair₁).reverse.map g₁ ++
      Sum.inr false :: (B.map pair₂).reverse.map g₂ := by
    rw [hback₁ A (by simp), hback₂ B (by simp)]
    simp [back, stem]
  refine h₁.exists_cutRim_tube (by simp) hrim₁ h₂ hrim₂ h hΓ₁ hΓ₂ hΓt
    (hstem ▸ (hq.map (fun X => X.map g₂) fun X hX => hback₂ X (List.mem_append_left _ hX)).append
      (.spike (ha.map (fun X => X.map g₁) fun X hX => hback₁ X (List.mem_cons_of_mem _ hX))
        (hc.map (fun X => X.map g₂) fun X hX => hback₂ X (by simp [hX]))))
    (fun X hX => ?_) (by simp [stem, List.map_flatten, g₁, g₂])
  simp only [List.mem_append, List.mem_cons, List.mem_map] at hX
  rcases hX with ⟨X, hX, rfl⟩ | rfl | ⟨X, hX, rfl⟩ | rfl | ⟨X, hX, rfl⟩
  · simpa using hrim₂.ne_nil X (by simp [hX])
  · simp [stem]
  · simpa using hrim₁.ne_nil X (by simp [hX])
  · simp
  · simpa using hrim₂.ne_nil X (by simp [hX])

end Tube

end ShortProofs.TuraevViroExtended
