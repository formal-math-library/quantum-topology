/-
The two erasures of a 2-cell with two sides on string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureSquares
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.NetRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PendantRemoval
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingVertex
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelTrans

/-!
# A 2-cell with two sides

An ordinary 2-cell has the two sides `flip L` and `Q`, so the edges of `L` and `Q` are parallel.
The decompositions without either edge are isomorphic, the edge left taking the place of the one
erased.  On string nets the two erasures agree along this isomorphism: a net is one with the
coevaluation at the 2-cell, and contracting it along either edge gives back the other vertex.

## Main results

* `exists_cellRelabel_digon`: the isomorphism.
* `rebase_erase_eq_relabelNet_of_digon`: **the two erasures agree.**
-/

universe w v u' t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel)

section Maps

variable {D V E F D₀ V₀ E₀ F₀ D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D₀] [Finite D₂]
  {K : CombinatorialMapB D V E F} {K₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {K₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {i₀ : D₀ → D} {i₂ : D₂ → D} {L Q : D}

/-- The steps around a 2-cell with two sides. -/
theorem steps_digon (hΔ : walk K (K.flip L) = [K.flip L, Q]) :
    (K.rot⁻¹ * K.flip) (K.flip L) = Q ∧ (K.rot⁻¹ * K.flip) Q = K.flip L ∧
      walk K Q = [Q, K.flip L] ∧ K.rot Q = L ∧ K.rot (K.flip L) = K.flip Q := by
  have hn : Function.minimalPeriod (⇑(K.rot⁻¹ * K.flip)) (K.flip L) = 2 := by
    simpa using congrArg List.length hΔ
  have h := Function.iterate_minimalPeriod (f := ⇑(K.rot⁻¹ * K.flip)) (x := K.flip L)
  rw [hn] at h
  have hl := hΔ
  rw [walk, hn] at hl
  have h₁ : (K.rot⁻¹ * K.flip) (K.flip L) = Q := (List.cons.inj (List.cons.inj hl).2).1
  have h₂ : (K.rot⁻¹ * K.flip) Q = K.flip L := by rw [← h₁]; exact h
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · have hp : Function.minimalPeriod (⇑(K.rot⁻¹ * K.flip)) Q = 2 := by
      rw [← h₁]
      exact (Function.minimalPeriod_apply
        ((K.rot⁻¹ * K.flip).injective.mem_periodicPts _)).trans hn
    rw [walk, hp]
    simp only [List.iterate, h₂]
  · have := h₁
    rw [Equiv.Perm.mul_apply, K.flip_flip, Equiv.Perm.inv_eq_iff_eq] at this
    exact this.symm
  · have := h₂
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at this
    exact this.symm

/-- A first return with one or two steps. -/
theorem rot_eq_of_return {d : D} (h : K.IsEdgeErasure K₂ i₂ d) {z z' : D₂}
    (e : K.rot (i₂ z) = i₂ z' ∨
      (K.rot (i₂ z) = d ∨ K.rot (i₂ z) = K.flip d) ∧ K.rot (K.rot (i₂ z)) = i₂ z') :
    K₂.rot z = z' := by
  obtain ⟨n, hn, hm⟩ := h.rot_apply z
  refine h.injective ?_
  rcases n with _ | n
  · rcases e with e | ⟨e, -⟩
    · exact hn.trans (by simpa using e)
    · simp only [zero_add, Function.iterate_one] at hn
      exact absurd (hn.trans rfl) (e.elim (fun e' h' => h.ne_left _ (h'.trans e'))
        fun e' h' => h.ne_right _ (h'.trans e'))
  rcases e with e | ⟨-, e⟩
  · have := hm 0 n.succ_pos
    simp only [zero_add, Function.iterate_one, e] at this
    exact absurd this fun h' => h'.elim (h.ne_left _) (h.ne_right _)
  rcases n with _ | n
  · exact hn.trans (by simpa [Function.iterate_succ_apply'] using e)
  · have := hm 1 (by omega)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, e] at this
    exact absurd this fun h' => h'.elim (h.ne_left _) (h.ne_right _)

open Classical in
/-- **The isomorphism of the two erasures**: `L` takes the place of `Q`. -/
theorem exists_cellRelabel_digon (h₀ : K.IsEdgeErasure K₀ i₀ (K.flip L))
    (h₂ : K.IsEdgeErasure K₂ i₂ Q) (hΔ : walk K (K.flip L) = [K.flip L, Q]) :
    ∃ R : CellRelabel K₀ K₂, ∀ z, i₂ (R.dart z) =
      if i₀ z = Q then L else if i₀ z = K.flip Q then K.flip L else i₀ z := by
  obtain ⟨hstep, -, -, hrQ, hrL⟩ := steps_digon hΔ
  have hQL' : Q ≠ K.flip L := fun e => by
    have := List.Nodup.of_map id (l := [K.flip L, Q]) (by
      rw [List.map_id, ← hΔ]; exact nodup_walk K _)
    simp [e] at this
  have hQL : Q ≠ L := fun e => h₀.face_ne (by
    rw [K.flip_flip]
    exact ((mem_walk_iff K _ _).1 (by rw [hΔ]; simp : Q ∈ walk K (K.flip L))).symm.trans
      (congrArg K.face e))
  have hvL : K.vert L ≠ K.vert (K.flip L) := fun e => h₀.vert_ne (by rw [K.flip_flip]; exact e.symm)
  have hvQ : K.vert Q ≠ K.vert (K.flip Q) := h₂.vert_ne
  have hrot : ∀ x, K.vert (K.rot x) = K.vert x := K.vert_rot_eq
  set sub : D → D := fun x => if x = Q then L else if x = K.flip Q then K.flip L else x with hsub
  have hoff : ∀ z, i₀ z ≠ L ∧ i₀ z ≠ K.flip L := fun z =>
    ⟨fun e => h₀.ne_right z (by rw [e, K.flip_flip]), h₀.ne_left z⟩
  have hsub' : ∀ z, sub (i₀ z) ≠ Q ∧ sub (i₀ z) ≠ K.flip Q := fun z => by
    simp only [hsub]
    split_ifs with h h'
    · exact ⟨hQL.symm, fun e => hQL' (K.flip.injective (by rw [K.flip_flip, ← e]))⟩
    · exact ⟨hQL'.symm, fun e => hQL (K.flip.injective e).symm⟩
    · exact ⟨h, h'⟩
  have hex : ∀ z, ∃ y, i₂ y = sub (i₀ z) := fun z => h₂.exists_eq (hsub' z).1 (hsub' z).2
  choose φ hφ using hex
  have hLL : K.flip L ≠ L := K.flip_ne L
  have hback : ∀ x, x ≠ L → x ≠ K.flip L →
      (if sub x = L then Q else if sub x = K.flip L then K.flip Q else sub x) = x := by
    intro x h h'
    simp only [hsub]
    by_cases e : x = Q
    · simp [e]
    by_cases e' : x = K.flip Q
    · subst e'
      simp [e, hLL]
    simp [e, e', h, h']
  have hsinj : ∀ a b, sub (i₀ a) = sub (i₀ b) → a = b := fun a b e => h₀.injective (by
    rw [← hback _ (hoff a).1 (hoff a).2, e, hback _ (hoff b).1 (hoff b).2])
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b e => hsinj a b (by rw [← hφ, e, hφ]), fun y => ?_⟩
    obtain ⟨x, hx, hxL, hxL'⟩ : ∃ x, sub x = i₂ y ∧ x ≠ L ∧ x ≠ K.flip L := by
      simp only [hsub]
      by_cases h : i₂ y = L
      · exact ⟨Q, by rw [if_pos rfl, h], hQL, hQL'⟩
      by_cases h' : i₂ y = K.flip L
      · refine ⟨K.flip Q, ?_, fun e => hQL' (by rw [← e, K.flip_flip]),
          fun e => hQL (K.flip.injective e)⟩
        rw [if_neg (K.flip_ne Q), if_pos rfl, h']
      exact ⟨i₂ y, by rw [if_neg (h₂.ne_left y), if_neg (h₂.ne_right y)], h, h'⟩
    obtain ⟨z, rfl⟩ := h₀.exists_eq (y := x) hxL' (by rwa [K.flip_flip])
    exact ⟨z, h₂.injective ((hφ z).trans hx)⟩
  have hflip : ∀ z, φ (K₀.flip z) = K₂.flip (φ z) := fun z => h₂.injective (by
    rw [hφ, h₂.flip_apply, hφ, h₀.flip_apply]
    simp only [hsub]
    by_cases h : i₀ z = Q
    · rw [h, if_pos rfl, if_neg (K.flip_ne Q), if_pos rfl]
    by_cases h' : i₀ z = K.flip Q
    · rw [h', K.flip_flip, if_pos rfl, if_neg (K.flip_ne Q), if_pos rfl, K.flip_flip]
    rw [if_neg h, if_neg h', if_neg fun e => h' (by rw [← e, K.flip_flip]),
      if_neg fun e => h (K.flip.injective e)])
  have hrotφ : ∀ z, φ (K₀.rot z) = K₂.rot (φ z) := fun z => by
    refine (rot_eq_of_return h₂ ?_).symm
    rw [hφ, hφ]
    obtain ⟨hz, hz'⟩ := hoff z
    set x := i₀ z
    have hx' : i₀ (K₀.rot z) = if K.rot x = L ∨ K.rot x = K.flip L then K.rot (K.rot x)
        else K.rot x := by
      split_ifs with hc
      · obtain ⟨y, hy⟩ := h₀.exists_eq (y := K.rot (K.rot x))
          (by
            rcases hc with e | e <;> rw [e]
            · exact fun e' => hvL (by rw [← e', hrot])
            · exact fun e' => hz' (K.rot.injective (e.trans e'.symm)))
          (by
            rw [K.flip_flip]
            rcases hc with e | e <;> rw [e]
            · exact fun e' => hz (K.rot.injective (e.trans e'.symm))
            · exact fun e' => hvL (by rw [← hrot (K.flip L), e']))
        rw [rot_eq_of_return h₀ (z := z) (Or.inr ⟨by rw [K.flip_flip]; exact hc.symm, hy.symm⟩),
          hy]
      · obtain ⟨y, hy⟩ := h₀.exists_eq (y := K.rot x) (fun e => hc (Or.inr e))
          (by rw [K.flip_flip]; exact fun e => hc (Or.inl e))
        rw [rot_eq_of_return h₀ (z := z) (Or.inl hy.symm), hy]
    rw [hx']
    simp only [hsub]
    by_cases h : x = Q
    · rw [h, if_pos rfl, hrQ, if_pos (Or.inl rfl)]
      have h1 : K.rot L ≠ K.flip Q := fun e => hvQ (by rw [← e, hrot, ← hrQ, hrot])
      by_cases e : K.rot L = Q
      · exact Or.inr ⟨Or.inl e, by rw [if_pos e, e, hrQ]⟩
      · exact Or.inl (by rw [if_neg e, if_neg h1])
    rw [if_neg h]
    have hne : K.rot x ≠ L := fun e => h (K.rot.injective (e.trans hrQ.symm))
    by_cases h' : x = K.flip Q
    · rw [h'] at hne ⊢
      rw [if_pos rfl, hrL]
      by_cases e : K.rot (K.flip Q) = K.flip L
      · refine Or.inr ⟨Or.inr rfl, ?_⟩
        rw [if_pos (Or.inr e), e, hrL, if_neg (K.flip_ne Q), if_pos rfl]
      · have hc : ¬(K.rot (K.flip Q) = L ∨ K.rot (K.flip Q) = K.flip L) :=
          fun hc => hc.elim hne e
        refine Or.inr ⟨Or.inr rfl, ?_⟩
        rw [if_neg hc,
          if_neg fun e' => hvQ ((congrArg K.vert e').symm.trans (hrot _)),
          if_neg fun e' =>
          hQL (K.flip.injective (K.rot.injective (e'.trans hrL.symm)))]
    rw [if_neg h']
    by_cases e : K.rot x = K.flip L
    · refine Or.inl ?_
      rw [if_pos (Or.inr e), e, hrL, if_neg (K.flip_ne Q), if_pos rfl]
    have hc : ¬(K.rot x = L ∨ K.rot x = K.flip L) := fun hc => hc.elim hne e
    rw [if_neg hc]
    by_cases e₁ : K.rot x = Q
    · exact Or.inr ⟨Or.inl e₁, by rw [if_pos e₁, e₁, hrQ]⟩
    by_cases e₂ : K.rot x = K.flip Q
    · exact absurd (K.rot.injective (e₂.trans hrL.symm)) hz'
    exact Or.inl (by rw [if_neg e₁, if_neg e₂])
  exact ⟨CellRelabel.ofDart (Equiv.ofBijective φ hbij) hrotφ hflip, hφ⟩

end Maps

section Cells

variable {C : Type u'} [Category.{v} C] [MonoidalCategory C]
  {D V E F D₀ V₀ E₀ F₀ D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D₀] [Finite D₂]
  {K : CombinatorialMapB D V E F} {K₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {K₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {i₀ : D₀ → D} {i₂ : D₂ → D} {L Q : D}
  {sK : Orientation K} {o₀ : Orientation K₀} {o₂ : Orientation K₂} {g gB : F → D}
  {g₀ : F₀ → D₀} {g₂ : F₂ → D₂} {U : F → Option (Center C)} {U₀ : F₀ → Option (Center C)}
  {U₂ : F₂ → Option (Center C)}

open Classical in
/-- **The cells and signs of the two erasures correspond**, and off the new cell the first sides
do. -/
theorem cells_digon (hc₀ : EraseCompatible K K₀ i₀ (K.flip L) sK o₀ g g₀)
    (hc₂ : EraseCompatible K K₂ i₂ Q sK o₂ gB g₂) (hΔ : walk K (K.flip L) = [K.flip L, Q])
    (hs : sK.1 L = sK.1 Q) (hface : K.face (K.flip Q) = K.face L)
    (hU₀ : ∀ f, U₀ (hc₀.1.faceMap f) = U f) (hU₂ : ∀ f, U₂ (hc₂.1.faceMap f) = U f)
    (hoff : ∀ f, f ≠ K.face Q → f ≠ K.face (K.flip Q) → g f = gB f) (R : CellRelabel K₀ K₂)
    (hR : ∀ z, i₂ (R.dart z) =
      if i₀ z = Q then L else if i₀ z = K.flip Q then K.flip L else i₀ z) :
    (∀ f, R.face (hc₀.1.faceMap f) = hc₂.1.faceMap f) ∧ (∀ f, U₀ f = U₂ (R.face f)) ∧
      (∀ z, o₀.1 z = o₂.1 (R.dart z)) ∧
      ∀ f, f ≠ hc₂.1.faceMap (K.face Q) → g₂ f = R.dart (g₀ (R.face.symm f)) := by
  have hQ : K.face Q = K.face (K.flip L) := (mem_walk_iff K _ _).1 (by rw [hΔ]; simp)
  have hmem : ∀ x, (K.face x = K.face Q ∨ K.face x = K.face (K.flip Q)) ↔
      (K.face x = K.face (K.flip L) ∨ K.face x = K.face (K.flip (K.flip L))) := fun x => by
    rw [hQ, hface, K.flip_flip]
  have hfm : ∀ f, R.face (hc₀.1.faceMap f) = hc₂.1.faceMap f := fun f => by
    obtain ⟨x, rfl⟩ := K.face_surjective f
    obtain ⟨z, hz⟩ := K₀.face_surjective (hc₀.1.faceMap (K.face x))
    rw [← hz, R.map_face, ← hc₂.1.faceMap_face, hR, hc₂.1.faceMap_eq_iff]
    rw [← hc₀.1.faceMap_face, hc₀.1.faceMap_eq_iff, ← hmem, ← hmem] at hz
    split_ifs with e e'
    · rw [e] at hz
      rcases hz with h | ⟨-, h⟩
      exacts [Or.inr ⟨Or.inr hface.symm, Or.inl h.symm⟩, Or.inr ⟨Or.inr hface.symm, h⟩]
    · rw [e'] at hz
      rcases hz with h | ⟨-, h⟩
      exacts [Or.inr ⟨Or.inl hQ.symm, Or.inr h.symm⟩, Or.inr ⟨Or.inl hQ.symm, h⟩]
    · exact hz
  refine ⟨hfm, fun f => ?_, fun z => ?_, fun f hf => ?_⟩
  · obtain ⟨z, rfl⟩ := K₀.face_surjective f
    rw [← hc₀.1.faceMap_face, hU₀, hfm, hU₂]
  · rw [hc₀.2.1, hc₂.2.1, hR]
    split_ifs with e e'
    · rw [e, hs]
    · rw [e', sK.2, sK.2, hs]
    · rfl
  have hne : ¬(K.face (i₂ (g₂ f)) = K.face Q ∨ K.face (i₂ (g₂ f)) = K.face (K.flip Q)) := fun e =>
    hf (hc₂.eq_faceMap_of_new f ((hc₂.new_iff f).1 e))
  obtain ⟨h₁, h₂⟩ := not_or.1 hne
  obtain ⟨h₁', h₂'⟩ := not_or.1 fun e => hne ((hmem _).2 e)
  have e₂ := hc₂.base_old f fun e => hne ((hc₂.new_iff f).2 e)
  have hf' : R.face.symm f = hc₀.1.faceMap (K.face (i₂ (g₂ f))) :=
    R.face.injective (by rw [Equiv.apply_symm_apply, hfm, hc₂.faceMap_face_base'])
  have e₀ := hc₀.base_old _ (hc₀.not_new_faceMap _ h₁' h₂')
  rw [hc₀.face_base'_faceMap _ h₁' h₂', ← hf'] at e₀
  refine hc₂.1.injective ?_
  rw [hR, ← e₀, hoff _ h₁ h₂, e₂, if_neg fun e => h₁ (congrArg K.face e),
    if_neg fun e => h₂ (congrArg K.face e)]

end Cells

end ShortProofs.TuraevViroExtended
