/-
The square of an edge erasure and a vertex erasure with its signs and first sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseCommute
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.EraseSquare

/-!
# The square of erasures on decorated decompositions

An edge erasure with compatible signs and first sides, and a vertex erasure off that edge, give
compatible signs and first sides on the decomposition with both erased, so that contracting along
the edge and bundling at the vertex commute on string nets.

## Main results

* `exists_face_eq_erasure`: every cell has a side off the erased edge.
* `exists_eraseCompatible_square`: the decorated square.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open StringNet

variable {D V E F D₁ V₁ E₁ F₁ D' V' E' F' : Type t} [Finite D] [Finite D₁] [Finite D']
  {M : CombinatorialMapB D V E F} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {M' : CombinatorialMapB D' V' E' F'}

/-- Every cell has a side off an edge that can be erased. -/
theorem exists_face_eq_erasure {ι : D' → D} {d : D} (hE : M.IsEdgeErasure M' ι d) (f : F) :
    ∃ x, M.face (ι x) = f := by
  obtain ⟨y, rfl⟩ := M.face_surjective f
  have main : ∀ e, (e = d ∨ e = M.flip d) → ∃ x, M.face (ι x) = M.face e := by
    intro e he
    have hne : M.face e ≠ M.face (M.flip e) := by
      rcases he with rfl | rfl
      · exact hE.face_ne
      · rw [M.flip_flip]
        exact hE.face_ne.symm
    have hve : M.vert e ≠ M.vert (M.flip e) := by
      rcases he with rfl | rfl
      · exact hE.vert_ne
      · rw [M.flip_flip]
        exact hE.vert_ne.symm
    have hs : M.face ((M.rot⁻¹ * M.flip) e) = M.face e :=
      ((M.face_eq_iff _ _).2 ⟨1, zpow_one (M.rot⁻¹ * M.flip) ▸ rfl⟩).symm
    have h₁ : (M.rot⁻¹ * M.flip) e ≠ e := fun hc => hve (by
      have : M.flip e = M.rot e := Equiv.Perm.inv_eq_iff_eq.1 hc
      rw [this, M.vert_rot_eq])
    have h₂ : (M.rot⁻¹ * M.flip) e ≠ M.flip e := fun hc => hne (by rw [← hc, hs])
    obtain ⟨x, hx⟩ := hE.exists_eq (y := (M.rot⁻¹ * M.flip) e)
      (by rcases he with rfl | rfl; exacts [h₁, fun hc => h₂ (hc.trans (M.flip_flip d).symm)])
      (by rcases he with rfl | rfl; exacts [h₂, h₁])
    exact ⟨x, by rw [hx, hs]⟩
  by_cases h₁ : y = d
  · exact main y (Or.inl h₁)
  by_cases h₂ : y = M.flip d
  · exact main y (Or.inr h₂)
  obtain ⟨x, rfl⟩ := hE.exists_eq h₁ h₂
  exact ⟨x, rfl⟩

variable {κ : D₁ → D} {v : D} {ι : D' → D} {d : D} {d₁ : D₁}
  {o : Orientation M} {o₁ : Orientation M₁} {o' : Orientation M'}
  {base : F → D} {base₁ : F₁ → D₁} {base' : F' → D'}

/-- **The decorated square of an edge erasure and a vertex erasure.** -/
theorem exists_eraseCompatible_square (h : M.IsVertexErasure M₁ κ v)
    (hc : EraseCompatible M M' ι d o o' base base') (hι : ∀ x, o₁.1 x = o.1 (κ x))
    (hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f))
    (hbase₁ : ∀ f, M₁.face (base₁ f) = f) (hd : κ d₁ = d) (hm : isMerged M κ v d₁ = false) :
    ∃ (D₁' V₁' E₁' F₁' : Type t) (_ : Finite D₁') (M₁' : CombinatorialMapB D₁' V₁' E₁' F₁')
      (κ' : D₁' → D') (ι₁ : D₁' → D₁) (v' : D') (o₁' : Orientation M₁') (base₁' : F₁' → D₁'),
      M'.IsVertexErasure M₁' κ' v' ∧
      ∃ hc₁ : EraseCompatible M₁ M₁' ι₁ d₁ o₁ o₁' base₁ base₁',
        (∀ x, o₁'.1 x = o'.1 (κ' x)) ∧ (∀ x, ι (κ' x) = κ (ι₁ x)) ∧ ι v' = v ∧
        (∀ f, base' (M'.face (κ' (base₁' f))) = κ' (base₁' f)) ∧
        ∀ f, hc.1.faceMap (M.face (κ (base₁ f))) =
          M'.face (κ' (base₁' (hc₁.1.faceMap f))) := by
  have hne : κ d₁ ≠ M.flip v ∧ κ d₁ ≠ M.flip (M.rot v) := by
    rw [Bool.eq_false_iff, Ne, isMerged_eq_true_iff, not_or] at hm
    exact hm
  subst hd
  obtain ⟨D₁', V₁', E₁', F₁', _, M₁', κ', ι₁, v', h', hE₁, hsq, hv⟩ :=
    exists_eraseSquare h hc.1 rfl hne.1 hne.2
  have hfl : κ (M₁.flip d₁) = M.flip (κ d₁) := h.flip_apply d₁ hne.1 hne.2
  have hstep : κ ((M₁.rot⁻¹ * M₁.flip) d₁) = (M.rot⁻¹ * M.flip) (κ d₁) :=
    h.faceStep_of_ne d₁ fun e => e.elim hne.1 hne.2
  let o₁' : Orientation M₁' := ⟨fun x => o₁.1 (ι₁ x), fun x =>
    (congrArg o₁.1 (hE₁.flip_apply x)).trans (o₁.2 _)⟩
  have hfirst : ∀ z, base (M.face (κ z)) = κ (base₁ (M₁.face z)) := fun z => by
    have e : M.face (κ (base₁ (M₁.face z))) = M.face (κ z) := (h.face_eq_iff _ _).1 (hbase₁ _)
    rw [← e, hbase]
  have hrange : ∀ g, base' g ∈ Set.range κ' := fun g => by
    obtain ⟨z, hz⟩ : ι (base' g) ∈ Set.range κ := by
      rcases hc.2.2.2.2.2 g with e | e
      · exact ⟨_, hstep.trans e.symm⟩
      · obtain ⟨z, hz⟩ := h.exists_face_eq (M.face (ι (base' g)))
        rw [← e, ← hz, hfirst]
        exact ⟨_, rfl⟩
    rw [h'.range_eq, Set.mem_compl_iff]
    have hrot : ι (M'.rot v') = M.rot v := by
      rw [apply_rot_of_notMem hc.1 (x := v') ?_, hv]
      rw [hv]
      intro e
      rcases e with e | e
      · exact h.ne_right d₁ e.symm
      · exact h.ne_right _ (hfl.trans e.symm)
    intro e
    rcases e with e | e
    · exact h.ne_left z (by rw [hz, e, hv])
    · exact h.ne_right z (by rw [hz, Set.mem_singleton_iff.1 e, hrot])
  choose up hup using hrange
  let base₁' : F₁' → D₁' := fun f => up (h'.faceEquiv f)
  have hb₁' : ∀ f, M₁'.face (base₁' f) = f := fun f =>
    h'.faceEquiv.injective (by rw [h'.faceEquiv_face, hup, hc.2.2.2.2.1])
  have hc₁ : EraseCompatible M₁ M₁' ι₁ d₁ o₁ o₁' base₁ base₁' := by
    refine ⟨hE₁, fun _ => rfl, h.injective ?_, h.injective ?_, hb₁', fun f => ?_⟩
    · rw [← hfirst, hc.2.2.1]
    · rw [← hfirst, hfl, hc.2.2.2.1]
    · have hκ : κ (ι₁ (base₁' f)) = ι (base' (h'.faceEquiv f)) := by rw [← hsq, hup]
      refine (hc.2.2.2.2.2 (h'.faceEquiv f)).imp (fun e => ?_) fun e => ?_
      · exact h.injective (by rw [hκ, e, hstep])
      · exact h.injective (by rw [← hfirst, hκ, e])
  refine ⟨D₁', V₁', E₁', F₁', ‹_›, M₁', κ', ι₁, v', o₁', base₁', h', hc₁, fun x => ?_, hsq, hv,
    fun f => ?_, fun f => ?_⟩
  · change o₁.1 (ι₁ x) = o'.1 (κ' x)
    rw [hι, ← hsq, hc.2.1]
  · rw [hup, hc.2.2.2.2.1]
  · obtain ⟨x, rfl⟩ := exists_face_eq_erasure hE₁ f
    rw [hc₁.1.faceMap_face, (h.face_eq_iff _ _).1 (hbase₁ (M₁.face (ι₁ x))), ← hsq,
      hc.1.faceMap_face]
    exact (h'.face_eq_iff _ _).1 (hb₁' _).symm

end ShortProofs.TuraevViroExtended
