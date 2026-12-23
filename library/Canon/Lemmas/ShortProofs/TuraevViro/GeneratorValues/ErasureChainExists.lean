/-
Existence of chains of vertex erasures.
-/
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChain

/-!
# Chains of vertex erasures exist

Vertices of valency two can be erased one after another along paths that are read from a kept
dart, when the orientation runs through them and no first side is at them.

## Main results

* `exists_vertexChain`: the chain for a list of vertices.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- **A chain of erasures for a list of vertices.**  Every dart in the list starts a vertex of
valency two through which the orientation runs, the vertices are different, no first side is at
them, and the other end of each dart is kept or is the second dart of an earlier vertex. -/
theorem exists_vertexChain : ∀ {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : F → D) (_ : ∀ f, M.face (base f) = f)
    (Z : F → Option (Center C)) (l : List D),
    (∀ v ∈ l, M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ o.1 (M.rot v) = !o.1 v) →
    (l.map M.vert).Nodup → (∀ f, ∀ v ∈ l, base f ≠ v ∧ base f ≠ M.rot v) →
    (∀ (a : List D) (v : D) (b : List D), l = a ++ v :: b →
      (∀ w ∈ l, M.flip v ≠ w ∧ M.flip v ≠ M.rot w) ∨ ∃ w ∈ a, M.flip v = M.rot w) →
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (base' : F' → D') (Z' : F' → Option (Center C)) (ι : D' → D)
      (T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'),
      VertexChain k M o base Z M' o' base' Z' ι l T
  | D, V, E, F, _, M, o, base, _, Z, [], _, _, _, _ =>
    ⟨D, V, E, F, ‹_›, M, o, base, Z, id, LinearMap.id, .refl ..⟩
  | D, V, E, F, _, M, o, base, hb, Z, v :: l, h₁, h₂, h₃, h₄ => by
    obtain ⟨hrr, hne, hov⟩ := h₁ v List.mem_cons_self
    have hkept : ∀ w ∈ v :: l, M.flip v ≠ w ∧ M.flip v ≠ M.rot w :=
      (h₄ [] v l rfl).resolve_right fun ⟨_, hw, _⟩ => List.not_mem_nil hw
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, κ, h⟩ := M.exists_isVertexErasure hrr hne
      fun e => (hkept v List.mem_cons_self).2 e.symm
    simp only [List.map_cons, List.nodup_cons] at h₂
    have hvert : ∀ u ∈ l, M.vert u ≠ M.vert v := fun u hu e =>
      h₂.1 (e ▸ List.mem_map_of_mem hu)
    have hrot : ∀ u, M.vert (M.rot u) = M.vert u := fun u =>
      ((M.vert_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
    have hsurv : ∀ u ∈ l, ∃ u', κ u' = u := fun u hu => h.exists_eq
      (fun e => hvert u hu (by rw [e])) fun e => hvert u hu (by rw [e, hrot])
    have hof : ∀ x, o.1 (κ (M₁.flip x)) = !o.1 (κ x) := fun x => by
      by_cases e₁ : κ x = M.flip v
      · rw [h.flip_apply_flip x e₁, e₁, o.2, o.2, hov]
      · by_cases e₂ : κ x = M.flip (M.rot v)
        · rw [h.flip_apply_flip_rot x e₂, e₂, o.2, o.2, hov, Bool.not_not]
        · rw [h.flip_apply x e₁ e₂, o.2]
    have hbex : ∀ f, ∃ z, M₁.face z = f ∧ κ z = base (h.faceEquiv f) := fun f => by
      obtain ⟨z, hz⟩ := h.exists_eq (y := base (h.faceEquiv f))
        (h₃ _ v List.mem_cons_self).1 (h₃ _ v List.mem_cons_self).2
      exact ⟨z, h.faceEquiv.injective (by rw [h.faceEquiv_face, hz, hb]), hz⟩
    choose base₁ hb₁ hκb using hbex
    have hbase : ∀ f, base (M.face (κ (base₁ f))) = κ (base₁ f) := fun f => by
      rw [hκb, hb]
    obtain ⟨l₁, rfl⟩ : ∃ l₁ : List D₁, l₁.map κ = l := by
      refine ⟨l.attach.map fun u => (hsurv u.1 u.2).choose, ?_⟩
      rw [List.map_map]
      conv_rhs => rw [← l.attach_map_subtype_val]
      exact List.map_congr_left fun u _ => (hsurv u.1 u.2).choose_spec
    obtain ⟨D', V', E', F', _, M', o', base', Z', ι, T, P⟩ := exists_vertexChain M₁
      ⟨fun x => o.1 (κ x), hof⟩ base₁ hb₁ (fun f => Z (M.face (κ (base₁ f)))) l₁ (fun u hu => by
        obtain ⟨a₁, a₂, a₃⟩ := h₁ (κ u) (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
        refine ⟨h.injective ?_, fun e => a₂ ?_, ?_⟩
        · rw [h.rot_apply, h.rot_apply, a₁]
        · rw [← h.rot_apply, e]
        · show o.1 (κ (M₁.rot u)) = !o.1 (κ u)
          rw [h.rot_apply, a₃])
      (by
        refine (List.nodup_map_iff_inj_on ?_).2 fun u hu u' hu' e => ?_
        · exact List.Nodup.of_map κ (List.Nodup.of_map M.vert h₂.2)
        · exact h.injective (List.inj_on_of_nodup_map h₂.2 (List.mem_map_of_mem hu)
            (List.mem_map_of_mem hu') ((h.vert_eq_iff _ _).1 e)))
      (fun f u hu => by
        obtain ⟨a₁, a₂⟩ := h₃ (h.faceEquiv f) (κ u)
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))
        refine ⟨fun e => a₁ ?_, fun e => a₂ ?_⟩
        · rw [← hκb, e]
        · rw [← hκb, e, h.rot_apply])
      (fun a u b hab => by
        have hl : v :: l₁.map κ = (v :: a.map κ) ++ κ u :: b.map κ := by
          rw [hab, List.map_append, List.map_cons, List.cons_append]
        have hu : κ u ∈ l₁.map κ := List.mem_map_of_mem (by rw [hab]; simp)
        have hnf : κ u ≠ M.flip v := fun e => (hkept _ (List.mem_cons_of_mem _ hu)).1 e.symm
        by_cases hm : κ u = M.flip (M.rot v)
        · -- the path continues through the erased vertex to the kept end
          left
          intro w hw
          have hw' := hkept _ (List.mem_cons_of_mem v (List.mem_map_of_mem (f := κ) hw))
          refine ⟨fun e => hw'.1 ?_, fun e => hw'.2 ?_⟩
          · rw [← h.flip_apply_flip_rot u hm, e]
          · rw [← h.flip_apply_flip_rot u hm, e, h.rot_apply]
        · have hfl := h.flip_apply u hnf hm
          rcases h₄ _ _ _ hl with hk | ⟨w, hw, e⟩
          · left
            intro w hw
            have hw' := hk _ (List.mem_cons_of_mem v (List.mem_map_of_mem (f := κ) hw))
            refine ⟨fun e => hw'.1 ?_, fun e => hw'.2 ?_⟩
            · rw [← hfl, e]
            · rw [← hfl, e, h.rot_apply]
          · rcases List.mem_cons.1 hw with rfl | hw
            · exact absurd (by rw [← e, M.flip_flip]) hm
            · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
              exact Or.inr ⟨w', hw', h.injective (by rw [hfl, e, h.rot_apply])⟩)
    exact ⟨D', V', E', F', ‹_›, M', o', base', Z', κ ∘ ι, _,
      .step h (fun _ => rfl) hbase hb₁ (fun _ => rfl) P⟩
termination_by _ _ _ _ _ _ _ _ _ _ l => l.length
decreasing_by subst_vars; simp

end ShortProofs.TuraevViroExtended
