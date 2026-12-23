/-
The rim of a band on a tube between two bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOfTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimOrder
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SumMap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeReduced
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTurns

/-!
# The rim of a band on a tube

The rim of each of two bands is a cycle through the circle of the disc at an end of a tube.  On
the tube, with the two circles left out of the spine, the rim is the rest of the first cycle and
the rest of the second, joined by the two sides of the edge of the tube.  Cut into segments
arranged as the word of a tree, it is a subdivided rim.

## Main results

* `IsBandIn.disc_turns`: the turns of a rim at the marked point of a disc.
* `IsBandIn.exists_subdividedRim_tube`: **the rim on the tube.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

section Disc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Rm κ : Type t}
  {S : BandShape C Rm κ} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Y : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : κ → F}

/-- A far side is in the cell of a disc exactly when the side is along the disc. -/
theorem IsBandIn.face_flip_eq_iff (h : IsBandIn S M o base Y Γ j disc) (i : κ) (b : Rm) :
    M.face (M.flip (j b)) = disc i ↔ b ∈ S.side i := by
  refine ⟨fun e => ?_, fun hb => ?_⟩
  · have : M.flip (j b) ∈ walk M (base.1 (disc i)) :=
      (mem_walk_iff M _ _).2 (e.trans (base.2 _).symm)
    rw [← h.side_eq, List.mem_map] at this
    obtain ⟨b', hb', e'⟩ := this
    rwa [h.cutRim.injective (M.flip.injective e')] at hb'
  · have : M.flip (j b) ∈ walk M (base.1 (disc i)) := by
      rw [← h.side_eq]
      exact List.mem_map_of_mem hb
    exact ((mem_walk_iff M _ _).1 this).trans (base.2 _)

/-- A side is on a disc exactly when it is along the disc. -/
theorem IsBandIn.onDisc_iff (h : IsBandIn S M o base Y Γ j disc) (i : κ) (b : Rm) :
    (M.face (j b) = disc i ∨ M.face (M.flip (j b)) = disc i) ↔ b ∈ S.side i := by
  rw [or_iff_right, h.face_flip_eq_iff]
  intro e
  have := h.face_side b
  rw [e, h.colour_eq] at this
  exact Option.some_ne_none _ this

/-- The sides along a disc, in the two orders. -/
theorem IsBandIn.exists_side_ends (h : IsBandIn S M o base Y Γ j disc) (i : κ) :
    ∃ e z, (S.side i).reverse.head? = some e ∧ (S.side i).reverse.getLast? = some z ∧
      M.flip (j z) = base.1 (disc i) ∧ M.rot (base.1 (disc i)) = j e := by
  set φ := (⇑(M.rot⁻¹ * M.flip))
  set N := Function.minimalPeriod φ (base.1 (disc i))
  have hpos : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts
    ((M.rot⁻¹ * M.flip).injective.mem_periodicPts _)
  have hw := h.side_eq i
  have hlen : (S.side i).length = N := by
    have e := congrArg List.length hw
    rw [walk, List.length_iterate, List.length_map] at e
    exact e
  have hget : ∀ m (hm : m < N), M.flip (j ((S.side i)[m]'(hlen ▸ hm))) = φ^[m] (base.1 (disc i)) :=
    fun m hm => by
      have e := List.getElem_of_eq hw (i := m) (by simpa [hlen] using hm)
      rw [List.getElem_map] at e
      exact e.trans (List.getElem_iterate ..)
  refine ⟨(S.side i)[N - 1]'(by omega), (S.side i)[0]'(by omega), ?_, ?_, hget 0 hpos, ?_⟩
  · rw [List.head?_reverse, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [hlen]
  · rw [List.getLast?_reverse, List.head?_eq_getElem?, List.getElem?_eq_getElem]
  · have e : φ^[N - 1 + 1] (base.1 (disc i)) = base.1 (disc i) := by
      rw [Nat.sub_add_cancel hpos]
      exact Function.iterate_minimalPeriod
    rw [Function.iterate_succ_apply', ← hget _ (by omega)] at e
    simp only [φ, Equiv.Perm.mul_apply, M.flip_flip] at e
    rw [← e]
    exact M.rot.apply_symm_apply _

/-- **The turns of a rim at the marked point of a disc**: `L` is the rim behind the circle. -/
theorem IsBandIn.disc_turns (h : IsBandIn S M o base Y Γ j disc) (i : κ) {L : List Rm}
    (hc : ((S.side i).reverse ++ L).IsChain fun x y => S.next y = x)
    (hclose : ∀ x ∈ L.getLast?, ∀ y ∈ (S.side i).reverse.head?, S.next y = x) :
    L.IsChain (fun x y => IsNextIn M Γ (j y) (M.flip (j x))) ∧
      (∀ y ∈ L.head?, IsNextIn M Γ (j y) (base.1 (disc i))) ∧
      ∀ x ∈ L.getLast?, IsNextIn M Γ (M.rot (base.1 (disc i))) (M.flip (j x)) := by
  obtain ⟨e, z, he, hz, hzb, heb⟩ := h.exists_side_ends i
  obtain ⟨-, hcL, hlink⟩ := List.isChain_append.1 hc
  have next : ∀ {x y}, S.next y = x → IsNextIn M Γ (j y) (M.flip (j x)) := fun {x y} hxy =>
    hxy ▸ h.isNextIn_next y
  refine ⟨hcL.imp fun x y => next, fun y hy => ?_, fun x hx => ?_⟩
  · rw [← hzb]
    exact next (hlink z hz y hy)
  · rw [heb]
    exact next (hclose x hx e he)

end Disc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm Rm₁ Rm₂ κ κ₁ κ₂ : Type t} {S : BandShape C Rm κ} {S₁ : BandShape C Rm₁ κ₁}
  {S₂ : BandShape C Rm₂ κ₂} {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {o₁ : Orientation M₁} {o₂ : Orientation M₂}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Γ₁ : Set E₁} {Γ₂ : Set E₂}
  {j₁ : Rm₁ → D₁} {j₂ : Rm₂ → D₂} {disc₁ : κ₁ → F₁} {disc₂ : κ₂ → F₂} {i₁ : κ₁} {i₂ : κ₂}

/-- Turns of the first part are turns side by side. -/
theorem IsNextIn.sum_inl {x y : D₁} (h : IsNextIn M₁ Γ₁ x y) :
    IsNextIn (sumMap M₁ M₂) {e | Sum.elim (· ∈ Γ₁) (· ∈ Γ₂) e} (Sum.inl x) (Sum.inl y) := by
  obtain ⟨n, hn, hm⟩ := h
  have key : ∀ m, (⇑(sumMap M₁ M₂).rot)^[m] (Sum.inl x) = Sum.inl ((⇑M₁.rot)^[m] x) :=
    fun m => (Function.Semiconj.iterate_right (f := Sum.inl) (fun _ => rfl) m x).symm
  exact ⟨n, by rw [key, hn], fun m hm' he => hm m hm' (by rw [key] at he; exact he)⟩

/-- Turns of the second part are turns side by side. -/
theorem IsNextIn.sum_inr {x y : D₂} (h : IsNextIn M₂ Γ₂ x y) :
    IsNextIn (sumMap M₁ M₂) {e | Sum.elim (· ∈ Γ₁) (· ∈ Γ₂) e} (Sum.inr x) (Sum.inr y) := by
  obtain ⟨n, hn, hm⟩ := h
  have key : ∀ m, (⇑(sumMap M₁ M₂).rot)^[m] (Sum.inr x) = Sum.inr ((⇑M₂.rot)^[m] x) :=
    fun m => (Function.Semiconj.iterate_right (f := Sum.inr) (fun _ => rfl) m x).symm
  exact ⟨n, by rw [key, hn], fun m hm' he => hm m hm' (by rw [key] at he; exact he)⟩

/-- The rim on the tube, from the tube round the first part and on round the second. -/
abbrev tubeRim (j₁ : Rm₁ → D₁) (j₂ : Rm₂ → D₂) (L₁ : List Rm₁) (L₂ : List Rm₂) :
    List ((D₁ ⊕ D₂) ⊕ Bool) :=
  Sum.inr true :: ((L₁.map fun b => Sum.inl (Sum.inl (j₁ b))) ++
    Sum.inr false :: L₂.map fun b => Sum.inl (Sum.inr (j₂ b)))

open Classical in
/-- **The rim of a band on a tube**: the rests of the two rims, joined by the edge of the tube. -/
theorem IsBandIn.exists_subdividedRim_tube
    (h₁ : IsBandIn S₁ M₁ o₁ base₁ Y₁ Γ₁ j₁ disc₁) {L₁ : List Rm₁} (hL₁ : L₁ ≠ [])
    (hc₁ : ((S₁.side i₁).reverse ++ L₁).IsChain fun x y => S₁.next y = x)
    (hclose₁ : ∀ x ∈ L₁.getLast?, ∀ y ∈ (S₁.side i₁).reverse.head?, S₁.next y = x)
    (hnd₁ : ((S₁.side i₁).reverse ++ L₁).Nodup) (hall₁ : ∀ b, b ∈ S₁.side i₁ ∨ b ∈ L₁)
    (h₂ : IsBandIn S₂ M₂ o₂ base₂ Y₂ Γ₂ j₂ disc₂) {L₂ : List Rm₂} (hL₂ : L₂ ≠ [])
    (hc₂ : ((S₂.side i₂).reverse ++ L₂).IsChain fun x y => S₂.next y = x)
    (hclose₂ : ∀ x ∈ L₂.getLast?, ∀ y ∈ (S₂.side i₂).reverse.head?, S₂.next y = x)
    (hnd₂ : ((S₂.side i₂).reverse ++ L₂).Nodup) (hall₂ : ∀ b, b ∈ S₂.side i₂ ∨ b ∈ L₂)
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
    (hΓt : Sum.inr PUnit.unit ∈ Γ) {T : TreeShape} {SD AD : List (List ((D₁ ⊕ D₂) ⊕ Bool))}
    {cs : List κ} (hcs : ∀ c, c ∈ cs)
    (hw : T.IsSegmentWord (fun A => (A.map (Sum.map (Sum.map M₁.flip M₂.flip) not)).reverse)
      SD AD (cs.map fun c => ((S.side c).map j).reverse))
    (hne : ∀ A ∈ SD, A ≠ []) (hrot : SD.flatten.IsRotated (tubeRim j₁ j₂ L₁ L₂))
    {d₀ : (D₁ ⊕ D₂) ⊕ Bool} (hd₀ : SD.flatten.head? = some d₀) :
    ∃ (pair : Rm → Rm) (b₀ : Rm) (arcs segs : List (List Rm)),
      IsSubdividedRim S pair b₀ T arcs cs segs ∧ segs.map (·.map j) = SD ∧
      arcs.map (·.map j) = AD ∧ j b₀ = d₀ ∧
      (∀ b, pair b ≠ b → Sum.map (Sum.map M₁.flip M₂.flip) not (j b) = j (pair b)) ∧
      ∀ b, pair b = b → tubeColours (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) (Sum.elim Y₁ Y₂)
        ((tubeMap (sumMap M₁ M₂) ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
          (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))).face
            (Sum.map (Sum.map M₁.flip M₂.flip) not (j b))) ≠ none := by
  set bS : {b : F₁ ⊕ F₂ → D₁ ⊕ D₂ // ∀ f, (sumMap M₁ M₂).face (b f) = f} :=
    ⟨sumBase base₁.1 base₂.1, face_sumBase base₁.2 base₂.2⟩
  set N := tubeMap (sumMap M₁ M₂) bS (Sum.inl_ne_inr (a := disc₁ i₁) (b := disc₂ i₂))
  set Γ₀ : Set (E₁ ⊕ E₂) := {e | Sum.elim (· ∈ Γ₁) (· ∈ Γ₂) e}
  have hout₁ : ∀ b ∈ L₁, b ∉ S₁.side i₁ := fun b hb hb' =>
    (List.nodup_append.1 hnd₁).2.2 b (List.mem_reverse.2 hb') b hb rfl
  have hout₂ : ∀ b ∈ L₂, b ∉ S₂.side i₂ := fun b hb hb' =>
    (List.nodup_append.1 hnd₂).2.2 b (List.mem_reverse.2 hb') b hb rfl
  have hne₁ : ∀ b, j₁ b ≠ base₁.1 (disc₁ i₁) := fun b e => by
    have := h₁.face_side b
    rw [e, base₁.2, h₁.colour_eq] at this
    exact Option.some_ne_none _ this
  have hne₂ : ∀ b, j₂ b ≠ base₂.1 (disc₂ i₂) := fun b e => by
    have := h₂.face_side b
    rw [e, base₂.2, h₂.colour_eq] at this
    exact Option.some_ne_none _ this
  -- the two marked points
  obtain ⟨e₁, z₁, he₁, hz₁, hzb₁, heb₁⟩ := h₁.exists_side_ends i₁
  obtain ⟨e₂, z₂, he₂, hz₂, hzb₂, heb₂⟩ := h₂.exists_side_ends i₂
  obtain ⟨hch₁, hin₁, hout₁'⟩ := h₁.disc_turns i₁ hc₁ hclose₁
  obtain ⟨hch₂, hin₂, hout₂'⟩ := h₂.disc_turns i₂ hc₂ hclose₂
  have hsub : ∀ e, Sum.inl e ∈ Γ → e ∈ Γ₀ := by
    rintro (e | e) he
    · obtain ⟨x, rfl⟩ := M₁.edge_surjective e
      exact ((hΓ₁ x).1 he).1
    · obtain ⟨x, rfl⟩ := M₂.edge_surjective e
      exact ((hΓ₂ x).1 he).1
  have hcor : ∀ i, (sumMap M₁ M₂).edge
      (tubeCorner bS (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) i) ∈ Γ₀ := by
    rintro (_ | _)
    · exact show M₁.edge (base₁.1 (disc₁ i₁)) ∈ Γ₁ from hzb₁ ▸ (h₁.edge_mem z₁).2
    · exact show M₂.edge (base₂.1 (disc₂ i₂)) ∈ Γ₂ from hzb₂ ▸ (h₂.edge_mem z₂).2
  have hx₁ : ∀ b i,
      Sum.inl (j₁ b) ≠ tubeCorner bS (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) i := by
    rintro b (_ | _) e
    exacts [hne₁ b (Sum.inl_injective e), Sum.inl_ne_inr e]
  have hx₂ : ∀ b i,
      Sum.inr (j₂ b) ≠ tubeCorner bS (Sum.inl (disc₁ i₁)) (Sum.inr (disc₂ i₂)) i := by
    rintro b (_ | _) e
    exacts [Sum.inr_ne_inl e, hne₂ b (Sum.inr_injective e)]
  have hoff₁ : ∀ x, (M₁.face x = disc₁ i₁ ∨ M₁.face (M₁.flip x) = disc₁ i₁) →
      Sum.inl ((sumMap M₁ M₂).edge (Sum.inl x)) ∉ Γ := fun x hx he => ((hΓ₁ x).1 he).2 hx
  have hoff₂ : ∀ x, (M₂.face x = disc₂ i₂ ∨ M₂.face (M₂.flip x) = disc₂ i₂) →
      Sum.inl ((sumMap M₁ M₂).edge (Sum.inr x)) ∉ Γ := fun x hx he => ((hΓ₂ x).1 he).2 hx
  let R : ((D₁ ⊕ D₂) ⊕ Bool) → ((D₁ ⊕ D₂) ⊕ Bool) → Prop := fun x y =>
    IsNextIn N Γ y (N.flip x)
  -- into and out of the tube
  have into₁ : ∀ b ∈ L₁.head?, R (Sum.inr true) (Sum.inl (Sum.inl (j₁ b))) := fun b hb =>
    (hin₁ b hb).sum_inl.tube_into (i := false) Sum.inl_ne_inr hcor (hx₁ b) hsub
      (hoff₁ _ (Or.inl (base₁.2 _)))
  have into₂ : ∀ b ∈ L₂.head?, R (Sum.inr false) (Sum.inl (Sum.inr (j₂ b))) := fun b hb =>
    (hin₂ b hb).sum_inr.tube_into (i := true) Sum.inl_ne_inr hcor (hx₂ b) hsub
      (hoff₂ _ (Or.inl (base₂.2 _)))
  have out₁ : ∀ b ∈ L₁.getLast?, R (Sum.inl (Sum.inl (j₁ b))) (Sum.inr false) := fun b hb =>
    (hout₁' b hb).sum_inl.tube_out (i := false) Sum.inl_ne_inr hcor
      (fun i => by
        show Sum.inl (M₁.rot _) ≠ _
        rw [heb₁]; exact hx₁ e₁ i) hsub
      (hoff₁ _ (by
        rw [heb₁, h₁.onDisc_iff]
        exact List.mem_reverse.1 (List.mem_of_head? he₁)))
  have out₂ : ∀ b ∈ L₂.getLast?, R (Sum.inl (Sum.inr (j₂ b))) (Sum.inr true) := fun b hb =>
    (hout₂' b hb).sum_inr.tube_out (i := true) Sum.inl_ne_inr hcor
      (fun i => by
        show Sum.inr (M₂.rot _) ≠ _
        rw [heb₂]; exact hx₂ e₂ i) hsub
      (hoff₂ _ (by
        rw [heb₂, h₂.onDisc_iff]
        exact List.mem_reverse.1 (List.mem_of_head? he₂)))
  have hchain : (tubeRim j₁ j₂ L₁ L₂).IsChain R ∧
      ∀ x ∈ (tubeRim j₁ j₂ L₁ L₂).getLast?, ∀ y ∈ (tubeRim j₁ j₂ L₁ L₂).head?, R x y := by
    refine ⟨List.isChain_cons.2 ⟨?_, List.isChain_append.2
      ⟨List.isChain_map _ |>.2 (hch₁.imp fun x y e => e.sum_inl.tube Sum.inl_ne_inr hcor (hx₁ y)
        hsub), List.isChain_cons.2 ⟨?_, List.isChain_map _ |>.2 (hch₂.imp fun x y e =>
          e.sum_inr.tube Sum.inl_ne_inr hcor (hx₂ y) hsub)⟩, ?_⟩⟩, ?_⟩
    · intro y hy
      rw [List.head?_append_of_ne_nil _ (by simpa using hL₁), List.head?_map,
        Option.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact into₁ b hb
    · intro y hy
      rw [List.head?_map, Option.mem_map] at hy
      obtain ⟨b, hb, rfl⟩ := hy
      exact into₂ b hb
    · intro x hx y hy
      rw [List.getLast?_map, Option.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy ▸ out₁ b hb
    · intro x hx y hy
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_cons_of_ne_nil (by simpa using hL₂), List.getLast?_map, Option.mem_map] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hy ▸ out₂ b hb
  obtain ⟨hch, hcl⟩ := isChain_close_of_isRotated hrot hchain.1 hchain.2
  have hnd : (tubeRim j₁ j₂ L₁ L₂).Nodup := by
    simp [tubeRim, List.nodup_cons, List.nodup_append,
      (List.nodup_append.1 hnd₁).2.1.map (f := fun b => (Sum.inl (Sum.inl (j₁ b)) :
        (D₁ ⊕ D₂) ⊕ Bool)) (Sum.inl_injective.comp (Sum.inl_injective.comp h₁.cutRim.injective)),
      (List.nodup_append.1 hnd₂).2.1.map (f := fun b => (Sum.inl (Sum.inr (j₂ b)) :
        (D₁ ⊕ D₂) ⊕ Bool)) (Sum.inl_injective.comp (Sum.inr_injective.comp h₂.cutRim.injective))]
  refine h.exists_subdividedRim hcs hw hne hd₀ (hrot.nodup_iff.2 hnd) (fun z => ?_) hch
    fun x hx => hcl x hx d₀ hd₀
  rw [hrot.mem_iff]
  rcases z with (x | x) | b
  · refine Iff.trans (b := ∃ b ∈ L₁, j₁ b = x) ⟨?_, ?_⟩ (by simp [tubeRim])
    · rintro ⟨hY, he⟩
      obtain ⟨he, hd⟩ := (hΓ₁ x).1 he
      have hY' : Y₁ (M₁.face x) = none := by
        by_contra hY'
        exact (tubeColours_face_ne_none Sum.inl_ne_inr _ _).2 ⟨_, rfl,
          fun e => hd (Or.inl (Sum.inl_injective e)), Sum.inl_ne_inr, hY'⟩ hY
      obtain ⟨b, rfl⟩ := h₁.cutRim.mem_range.2 ⟨hY', he⟩
      rw [h₁.onDisc_iff] at hd
      exact ⟨b, (hall₁ b).resolve_left hd, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨by_contra fun hY => ?_, (hΓ₁ _).2 ⟨(h₁.edge_mem b).1, ?_⟩⟩
      · obtain ⟨y, hy, -, -, hy'⟩ := (tubeColours_face_ne_none Sum.inl_ne_inr _ _).1 hY
        obtain rfl := Sum.inl_injective hy
        exact hy' (h₁.face_side b)
      · rw [h₁.onDisc_iff]
        exact hout₁ b hb
  · refine Iff.trans (b := ∃ b ∈ L₂, j₂ b = x) ⟨?_, ?_⟩ (by simp [tubeRim])
    · rintro ⟨hY, he⟩
      obtain ⟨he, hd⟩ := (hΓ₂ x).1 he
      have hY' : Y₂ (M₂.face x) = none := by
        by_contra hY'
        exact (tubeColours_face_ne_none Sum.inl_ne_inr _ _).2 ⟨_, rfl, Sum.inr_ne_inl,
          fun e => hd (Or.inl (Sum.inr_injective e)), hY'⟩ hY
      obtain ⟨b, rfl⟩ := h₂.cutRim.mem_range.2 ⟨hY', he⟩
      rw [h₂.onDisc_iff] at hd
      exact ⟨b, (hall₂ b).resolve_left hd, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨by_contra fun hY => ?_, (hΓ₂ _).2 ⟨(h₂.edge_mem b).1, ?_⟩⟩
      · obtain ⟨y, hy, -, -, hy'⟩ := (tubeColours_face_ne_none Sum.inl_ne_inr _ _).1 hY
        obtain rfl := Sum.inl_injective hy
        exact hy' (h₂.face_side b)
      · rw [h₂.onDisc_iff]
        exact hout₂ b hb
  · refine iff_of_true ⟨by_contra fun hY => ?_, hΓt⟩ (by cases b <;> simp [tubeRim])
    obtain ⟨y, hy, -⟩ := (tubeColours_face_ne_none Sum.inl_ne_inr _ _).1 hY
    exact Sum.inr_ne_inl hy

end ShortProofs.TuraevViroExtended

end
