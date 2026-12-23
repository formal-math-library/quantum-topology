/-
A circle of a spine met at one vertex.
-/
import Canon.Lemmas.CombinatorialMap.SurfaceMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRim

/-!
# Circles of a spine met at one vertex

The rest of the spine meets the boundary of a cell at its marked vertex alone.  Without the edges
of this circle the spine loses the other vertices of the circle, one less than edges, keeps its
other ends and stays joined.

## Main definitions

* `IsHangingCircle`: the condition.

## Main results

* `IsHangingCircle.onSpine_iff`: the vertices of the rest of the spine.
* `IsHangingCircle.reflTransGen`: **the rest stays joined.**
* `IsHangingCircle.card_eq`: **its count.**
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CombinatorialMapB

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ : Set E} {f : F} {m : V}

/-- The edges of the spine off the circle of `f`. -/
def offCircle (M : CombinatorialMapB D V E F) (Γ : Set E) (f : F) : Set E :=
  {e ∈ Γ | ∀ d, M.edge d = e → M.face d ≠ f}

/-- The spine `Γ` contains the circle of the cell `f` and meets it at the vertex `m` alone. -/
structure IsHangingCircle (M : CombinatorialMapB D V E F) (Γ : Set E) (f : F) (m : V) : Prop where
  mem : ∀ d, M.face d = f → M.edge d ∈ Γ
  face_flip : ∀ d, M.face d = f → M.face (M.flip d) ≠ f
  vert_inj : ∀ d d', M.face d = f → M.face d' = f → M.vert d = M.vert d' → d = d'
  exists_mark : ∃ d, M.face d = f ∧ M.vert d = m
  only : ∀ d d', M.face d = f → M.vert d ≠ m → M.vert d' = M.vert d → M.edge d' ∈ Γ →
    M.face d' = f ∨ M.face (M.flip d') = f
  exists_off : ∃ d, M.vert d = m ∧ M.edge d ∈ Γ ∧ M.face d ≠ f ∧ M.face (M.flip d) ≠ f

/-- An edge is off the circle when neither of its sides is on it. -/
theorem edge_mem_offCircle {d : D} :
    M.edge d ∈ offCircle M Γ f ↔ M.edge d ∈ Γ ∧ M.face d ≠ f ∧ M.face (M.flip d) ≠ f := by
  refine ⟨fun h => ⟨h.1, h.2 d rfl, h.2 _ (M.edge_flip_eq d)⟩, fun h => ⟨h.1, fun d' e => ?_⟩⟩
  rcases (M.edge_eq_iff _ _).1 e with e | e
  · exact e ▸ h.2.1
  · intro he
    refine h.2.2 ?_
    rw [e, M.flip_flip]
    exact he

/-- The other end of a side is the start of the next. -/
theorem exists_vert_flip (d : D) :
    ∃ d', M.face d' = M.face d ∧ M.vert d' = M.vert (M.flip d) := by
  refine ⟨(M.rot⁻¹ * M.flip) d, ((M.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm, ?_⟩
  rw [Equiv.Perm.mul_apply, ← vert_rot_eq M]
  simp

/-- An edge of the circle joins two vertices of the circle. -/
theorem exists_vert_of_circle {d : D} (hd : M.face d = f ∨ M.face (M.flip d) = f) :
    ∃ d', M.face d' = f ∧ M.vert d' = M.vert d := by
  rcases hd with hd | hd
  · exact ⟨d, hd, rfl⟩
  · obtain ⟨d', hf, hv⟩ := exists_vert_flip (M := M) (M.flip d)
    exact ⟨d', hf.trans hd, hv.trans (by rw [M.flip_flip])⟩

namespace IsHangingCircle

variable (h : IsHangingCircle M Γ f m)

include h

/-- An edge of the rest ends off the circle or at the mark. -/
theorem vert_eq_mark {d z : D} (hz : M.face z = f) (hv : M.vert d = M.vert z)
    (hd : M.edge d ∈ offCircle M Γ f) : M.vert z = m := by
  by_contra hne
  have hd' := edge_mem_offCircle.1 hd
  rcases h.only z d hz hne hv hd'.1 with e | e
  exacts [hd'.2.1 e, hd'.2.2 e]

/-- The mark is on the rest. -/
theorem onSpine_mark : OnSpine M (offCircle M Γ f) m := by
  obtain ⟨d, hv, hd, hf, hf'⟩ := h.exists_off
  exact ⟨d, hv, edge_mem_offCircle.2 ⟨hd, hf, hf'⟩⟩

/-- **The vertices of the rest**: those of the spine but the others of the circle. -/
theorem onSpine_iff (v : V) : OnSpine M (offCircle M Γ f) v ↔
    OnSpine M Γ v ∧ ∀ z, M.face z = f → M.vert z = v → v = m := by
  refine ⟨fun ⟨d, hv, hd⟩ => ⟨⟨d, hv, hd.1⟩, fun z hz e => ?_⟩, fun ⟨⟨d, hv, hd⟩, hm⟩ => ?_⟩
  · rw [← e]
    exact h.vert_eq_mark hz (hv.trans e.symm) hd
  · by_cases hf : M.face d = f ∨ M.face (M.flip d) = f
    · obtain ⟨z, hz, e⟩ := exists_vert_of_circle hf
      rw [hm z hz (e.trans hv)]
      exact h.onSpine_mark
    · exact ⟨d, hv, edge_mem_offCircle.2 ⟨hd, not_or.1 hf⟩⟩

/-- Off the mark the rest has no free end. -/
theorem exists_ne {d : D} (hd : M.edge d ∈ offCircle M Γ f) (hv : M.vert d ≠ m)
    (hne : ∀ d, M.edge d ∈ Γ → ∃ d', d' ≠ d ∧ M.vert d' = M.vert d ∧ M.edge d' ∈ Γ) :
    ∃ d', d' ≠ d ∧ M.vert d' = M.vert d ∧ M.edge d' ∈ offCircle M Γ f := by
  obtain ⟨d', hne', hv', hd'⟩ := hne d hd.1
  refine ⟨d', hne', hv', edge_mem_offCircle.2 ⟨hd', not_or.1 fun hf => hv ?_⟩⟩
  obtain ⟨z, hz, e⟩ := exists_vert_of_circle hf
  rw [← hv', ← e]
  exact h.vert_eq_mark hz (hv'.symm.trans e.symm) hd

/-- **The rest stays joined.** -/
theorem reflTransGen
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    {v w : V} (hv : OnSpine M (offCircle M Γ f) v) (hw : OnSpine M (offCircle M Γ f) w) :
    Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ offCircle M Γ f ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w := by
  classical
  let φ : V → V := fun v => if ∃ z, M.face z = f ∧ M.vert z = v then m else v
  have hφ : ∀ v, OnSpine M (offCircle M Γ f) v → φ v = v := fun v hv => by
    by_cases hc : ∃ z, M.face z = f ∧ M.vert z = v
    · obtain ⟨z, hz, e⟩ := hc
      rw [show φ v = m from if_pos ⟨z, hz, e⟩]
      exact (((h.onSpine_iff v).1 hv).2 z hz e).symm
    · exact if_neg hc
  have key := (hjoin v w ((h.onSpine_iff v).1 hv).1 ((h.onSpine_iff w).1 hw).1).lift' φ
    (p := fun a b => ∃ d, M.edge d ∈ offCircle M Γ f ∧ M.vert d = a ∧ M.vert (M.flip d) = b) ?_
  · simpa only [Function.onFun, hφ v hv, hφ w hw] using key
  rintro _ _ ⟨d, hd, rfl, rfl⟩
  by_cases hf : M.face d = f ∨ M.face (M.flip d) = f
  · rw [Function.onFun]
    have h₁ := exists_vert_of_circle hf
    have h₂ := exists_vert_of_circle (d := M.flip d) (by rw [M.flip_flip]; exact hf.symm)
    rw [show φ (M.vert d) = m from if_pos h₁, show φ (M.vert (M.flip d)) = m from if_pos h₂]
  · rw [Function.onFun]
    have ho : M.edge d ∈ offCircle M Γ f := edge_mem_offCircle.2 ⟨hd, not_or.1 hf⟩
    have ho' : M.edge (M.flip d) ∈ offCircle M Γ f := by rwa [M.edge_flip_eq]
    rw [hφ _ ⟨d, rfl, ho⟩, hφ _ ⟨_, rfl, ho'⟩]
    exact .single ⟨d, ho, rfl, rfl⟩

/-- **The count of the rest**: as many edges as vertices go, and one more. -/
theorem card_eq [Finite V] [Finite E] : Nat.card {v // OnSpine M (offCircle M Γ f) v} + Nat.card Γ =
    Nat.card {v // OnSpine M Γ v} + Nat.card (offCircle M Γ f) + 1 := by
  let C : Set D := {d | M.face d = f}
  have hv : (M.vert '' C).ncard = C.ncard :=
    Set.InjOn.ncard_image fun d hd d' hd' e => h.vert_inj d d' hd hd' e
  have he : (M.edge '' C).ncard = C.ncard := by
    refine Set.InjOn.ncard_image fun d hd d' hd' e => ?_
    rcases (M.edge_eq_iff _ _).1 e with e | e
    · exact e.symm
    · exact absurd (e ▸ (show M.face d' = f from hd') : M.face (M.flip d) = f) (h.face_flip d hd)
  obtain ⟨z, hz, hzm⟩ := h.exists_mark
  have hΓ : offCircle M Γ f = Γ \ M.edge '' C := Set.ext fun e =>
    ⟨fun he => ⟨he.1, fun ⟨d, hd, e'⟩ => he.2 d e' hd⟩,
      fun he => ⟨he.1, fun d e' hd => he.2 ⟨d, hd, e'⟩⟩⟩
  have hsub : M.edge '' C ⊆ Γ := by
    rintro _ ⟨d, hd, rfl⟩
    exact h.mem d hd
  have hR : M.vert '' C \ {m} ⊆ {v | OnSpine M Γ v} := by
    rintro _ ⟨⟨d, hd, rfl⟩, -⟩
    exact ⟨d, rfl, h.mem d hd⟩
  have hV : {v | OnSpine M (offCircle M Γ f) v} = {v | OnSpine M Γ v} \ (M.vert '' C \ {m}) := by
    ext v
    rw [Set.mem_sdiff, Set.mem_ofPred_eq, h.onSpine_iff]
    exact and_congr_right fun _ =>
      ⟨fun hm ⟨⟨d, hd, e⟩, hne⟩ => hne (hm d hd e),
        fun hm d hd e => by_contra fun hne => hm ⟨⟨d, hd, e⟩, hne⟩⟩
  change Nat.card {v | OnSpine M (offCircle M Γ f) v} + _ = Nat.card {v | OnSpine M Γ v} + _ + 1
  have h₁ := Set.ncard_sdiff hR
  have h₂ := Set.ncard_sdiff hsub
  have h₃ := Set.ncard_le_ncard hR
  have h₄ := Set.ncard_le_ncard hsub
  have h₅ := Set.ncard_sdiff_singleton_add_one (a := m) (s := M.vert '' C) ⟨z, hz, hzm⟩
  rw [hV, hΓ]
  simp only [Nat.card_coe_set_eq]
  omega

end IsHangingCircle

end ShortProofs.TuraevViroExtended

end
