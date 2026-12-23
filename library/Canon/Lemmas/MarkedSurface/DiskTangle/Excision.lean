/-
Sweeping the boundary circle of a disc onto a crosscut.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.LoopCrossed

/-!
# Excising a piece of a disc

Let `B` be a closed disc of a marked surface with boundary circle `C`, let `γ` be an arc of `C`
and `β` a crosscut of `B` with the same end points.  The crosscut cuts `B` into two discs, one
bounded by `γ ∪ β` and one, the lens, bounded by `α ∪ β`, where `α` is the other arc of `C`.
A sweep of `α` across the lens replaces the loop `C` of a diagram by the loop `γ ∪ β`: the small
loop that is left when the lens is excised from the disc.  This is how a loop or a monogon that
is crossed by the rest of the diagram is reduced to a small one that is not.

## Main results

* `MarkedSurface.IsDisk.exists_isDisk_of_crosscut_of_subset`: the lens between a crosscut and
  the arc of the boundary circle complementary to a given arc.
* `MarkedSurface.IsStateSum.union_circle_eq_of_crosscut`: a state sum that is invariant under
  sweeps takes the same value on `K₀ ∪ C` and on `K₀ ∪ (γ ∪ β)`.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- **The lens between a crosscut and an arc of the boundary circle.**  Let `γ` be an arc of the
boundary circle `C` of a closed disc `B` and let `β` be an arc in `B` with the same end points
that meets `C` only in them.  Then the rest of `C` is an arc `α` with the same end points, and
`α ∪ β` bounds a closed disc in `B`, with open interior if the interior of `B` is open, which
meets `γ` only in the end points. -/
theorem IsDisk.exists_isDisk_of_crosscut_of_subset {B C γ β : Set S} {a b : S}
    (hB : IsDisk B C) (hBo : IsOpen (B \ C)) (hγ : Jordan.IsArc γ a b) (hγC : γ ⊆ C)
    (hβ : Jordan.IsArc β a b) (hβB : β ⊆ B) (hβC : β ∩ C = {a, b}) :
    ∃ α E : Set S, Jordan.IsArc α a b ∧ α ∪ γ = C ∧ α ∩ γ = {a, b} ∧ IsDisk E (α ∪ β) ∧
      IsOpen (E \ (α ∪ β)) ∧ E ⊆ B ∧ E ∩ γ ⊆ {a, b} := by
  obtain ⟨Γ₁, Γ₂, E₁, E₂, h₁, h₂, hun, hint, hE₁, hE₂, hEun, hEint, ho₁, ho₂⟩ :=
    hB.exists_isDisk_of_crosscut hBo hβ hβB hβC
  -- the statement for the arc of the circle that contains `γ`
  have key : ∀ Γ Γ' E E' : Set S, Jordan.IsArc Γ a b → Jordan.IsArc Γ' a b → Γ' ∪ Γ = C →
      Γ' ∩ Γ = {a, b} → IsDisk E (β ∪ Γ) → IsDisk E' (β ∪ Γ') → E' ⊆ B → E ∩ E' = β →
      IsOpen (E' \ (β ∪ Γ')) → γ \ {a, b} ⊆ Γ →
      ∃ α E : Set S, Jordan.IsArc α a b ∧ α ∪ γ = C ∧ α ∩ γ = {a, b} ∧ IsDisk E (α ∪ β) ∧
        IsOpen (E \ (α ∪ β)) ∧ E ⊆ B ∧ E ∩ γ ⊆ {a, b} := by
    intro Γ Γ' E E' hΓ hΓ' hun' hint' hE hE' hE'B hEE' ho' hsub
    have hγΓ : γ ⊆ Γ := fun x hx => by
      by_cases hxab : x ∈ ({a, b} : Set S)
      · rcases hxab with rfl | rfl
        · exact hΓ.left_mem
        · exact hΓ.right_mem
      · exact hsub ⟨hx, hxab⟩
    have hΓγ : γ = Γ := hγ.eq_of_subset hΓ hγΓ
    subst hΓγ
    have hγE : γ ⊆ E := by
      obtain ⟨f, -, rfl, hfC⟩ := hE
      intro x hx
      have hx' : x ∈ f '' {z | ‖(z : ℂ)‖ = 1} := hfC ▸ Or.inr hx
      obtain ⟨w, -, rfl⟩ := hx'
      exact mem_range_self w
    refine ⟨Γ', E', hΓ', hun', hint', by rwa [union_comm], by rwa [union_comm], hE'B, ?_⟩
    rintro x ⟨hxE', hxγ⟩
    have hxβ : x ∈ β := hEE' ▸ ⟨hγE hxγ, hxE'⟩
    exact hβC ▸ ⟨hxβ, hγC hxγ⟩
  have hpre : IsPreconnected (γ \ {a, b}) := hγ.isPreconnected_diff_endpoints
  have hcover : γ \ {a, b} ⊆ Γ₁ ∪ Γ₂ := fun x hx => hun ▸ hγC hx.1
  have hdisj : γ \ {a, b} ∩ (Γ₁ ∩ Γ₂) = ∅ := by
    rw [hint, sdiff_inter_self]
  have hE₁B : E₁ ⊆ B := hEun ▸ subset_union_left
  have hE₂B : E₂ ⊆ B := hEun ▸ subset_union_right
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ h₁.isClosed h₂.isClosed hcover
    hdisj with hsub | hsub
  · exact key Γ₁ Γ₂ E₁ E₂ h₁ h₂ (by rw [union_comm, hun]) (by rw [inter_comm, hint]) hE₁ hE₂
      hE₂B hEint ho₂ hsub
  · exact key Γ₂ Γ₁ E₂ E₁ h₂ h₁ hun hint hE₂ hE₁ hE₁B (by rw [inter_comm, hEint]) ho₁ hsub

variable {N : Set S → StateModule M}

/-- **Excising a lens from a disc.**  Let the state sum `N` be invariant under sweeps, let `C`
be the boundary circle of a closed disc `B` with open interior whose only possible marked point
is `a`, and let the rest `K₀` of the diagram `K₀ ∪ C` cross `C` off `a`.  Let `γ` be an arc of
`C` from `a` to `b` and `β` a crosscut of `B` from `a` to `b`, both meeting `K₀` at most in `a`,
such that `K₀ ∪ (γ ∪ β)` is a diagram.  Then `N (K₀ ∪ C) = N (K₀ ∪ (γ ∪ β))`: the rest of the
circle is swept onto the crosscut. -/
theorem IsStateSum.union_circle_eq_of_crosscut
    (hsweep : ∀ (B K₀ α β : Set S) (a b : S), IsSweep M B K₀ α β a b →
      (a ∉ M → ∃ U ∈ 𝓝 a, K₀ ∩ B ∩ U ⊆ {a}) → (b ∉ M → ∃ U ∈ 𝓝 b, K₀ ∩ B ∩ U ⊆ {b}) →
      N (K₀ ∪ α) = N (K₀ ∪ β))
    {B C K₀ γ β : Set S} {a b : S} (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hBM : B ∩ M ⊆ {a}) (hK₀ : IsClosed K₀)
    (hcross : ∀ x ∈ K₀ ∩ C, x ≠ a → CrossesAt K₀ C x) (hd : IsCurveDiagram M (K₀ ∪ C))
    (hγ : Jordan.IsArc γ a b) (hγC : γ ⊆ C) (hβ : Jordan.IsArc β a b) (hβB : β ⊆ B)
    (hβC : β ∩ C = {a, b}) (hKγ : K₀ ∩ γ ⊆ {a}) (hKβ : K₀ ∩ β ⊆ {a}) (haK : a ∉ M → a ∉ K₀)
    (hd' : IsCurveDiagram M (K₀ ∪ (γ ∪ β))) : N (K₀ ∪ C) = N (K₀ ∪ (γ ∪ β)) := by
  obtain ⟨α, E, hα, hαγ, hαγi, hE, hEo, hEB, hEγ⟩ :=
    hB.exists_isDisk_of_crosscut_of_subset hBo hγ hγC hβ hβB hβC
  have hab : a ≠ b := hγ.ne
  have hαC : α ⊆ C := hαγ ▸ subset_union_left
  have hbK : b ∉ K₀ := fun hb => hab (mem_singleton_iff.1 (hKβ ⟨hb, hβ.right_mem⟩)).symm
  have hαβ : α ∩ β = {a, b} := by
    refine Subset.antisymm (fun x hx => hβC ▸ ⟨hx.2, hαC hx.1⟩) ?_
    rintro x (rfl | rfl)
    · exact ⟨hα.left_mem, hβ.left_mem⟩
    · exact ⟨hα.right_mem, hβ.right_mem⟩
  have hsw : IsSweep M E (K₀ ∪ γ) α β a b := by
    refine ⟨hE, hEo, fun x hx => Or.inl (hBM ⟨hEB hx.1, hx.2⟩), hα, hβ, hαβ,
      hK₀.union hγ.isClosed, fun x hx hxa hxb => ?_, ?_, ?_⟩
    · have hxγ : x ∉ γ := fun hxγ => by
        have hx' : x ∈ ({a, b} : Set S) := by
          rcases hx.2 with hxα | hxβ
          · exact hαγi ▸ ⟨hxα, hxγ⟩
          · exact hβC ▸ ⟨hxβ, hγC hxγ⟩
        exact hx'.elim hxa hxb
      have hxK : x ∈ K₀ := hx.1.resolve_right hxγ
      have hxβ : x ∉ β := fun hxβ => hxa (mem_singleton_iff.1 (hKβ ⟨hxK, hxβ⟩))
      have hxα : x ∈ α := hx.2.resolve_right hxβ
      obtain ⟨e, hxe, hx0, hK, hC⟩ := hcross x ⟨hxK, hαC hxα⟩ hxa
      rw [image_inter_source_eq_iff] at hK hC
      obtain ⟨e', hxe', hx0', hK', hC'⟩ := exists_chart_of_forall_of_isOpen e hxe
        (hγ.isClosed.union hβ.isClosed).isOpen_compl (by simp [hxγ, hxβ] : x ∈ (γ ∪ β)ᶜ)
        (Homeomorph.refl ℂ) (K₁ := K₀ ∪ γ) (K₂ := α ∪ β) (A₁ := {z | z.im = 0})
        (A₂ := {z | z.re = 0})
        (fun y hy hyU => ⟨fun hy' => (hK y hy).1 (hy'.resolve_right fun h => hyU (Or.inl h)),
          fun hy' => Or.inl ((hK y hy).2 hy')⟩)
        (fun y hy hyU => ⟨fun hy' => (hC y hy).1
            (hαC (hy'.resolve_right fun h => hyU (Or.inr h))),
          fun hy' => Or.inl (((hαγ ▸ (hC y hy).2 hy' : y ∈ α ∪ γ)).resolve_right
            fun h => hyU (Or.inl h))⟩)
      exact ⟨e', hxe', hx0'.trans hx0, hK', hC'⟩
    · rwa [union_assoc, union_comm γ α, hαγ]
    · rwa [union_assoc]
  have h := hsweep E (K₀ ∪ γ) α β a b hsw
    (fun haM => ⟨K₀ᶜ ∩ {b}ᶜ, (hK₀.isOpen_compl.inter isOpen_compl_singleton).mem_nhds
        ⟨haK haM, hab⟩, fun y hy => by
      have hyγ : y ∈ γ := hy.1.1.resolve_left hy.2.1
      exact (hEγ ⟨hy.1.2, hyγ⟩).resolve_right hy.2.2⟩)
    (fun _ => ⟨K₀ᶜ ∩ {a}ᶜ, (hK₀.isOpen_compl.inter isOpen_compl_singleton).mem_nhds
        ⟨hbK, hab.symm⟩, fun y hy => by
      have hyγ : y ∈ γ := hy.1.1.resolve_left hy.2.1
      exact (hEγ ⟨hy.1.2, hyγ⟩).resolve_left hy.2.2⟩)
  rwa [union_assoc, union_comm γ α, hαγ, union_assoc] at h

end MarkedSurface
