/-
Simple diagrams and general position are local conditions; homeomorphisms with a given support.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Assemble
import Canon.Lemmas.MarkedSurface.Moves.Chain

/-!
# Local conditions on diagrams and supports of homeomorphisms

Being a simple diagram, and being in general position with a given diagram, are conditions on the
germs of a set at its points.  Hence a set which agrees, on each of two open sets covering the
space, with a simple diagram in general position with `K` is itself such a diagram.  This file
also collects what is used about a homeomorphism which fixes every point outside a set `A`, and
composes the homeomorphisms of a chain of crosscut moves.

## Main results

* `MarkedSurface.IsSimpleDiagram.of_cover`, `MarkedSurface.InGeneralPosition.of_cover`: gluing
  over an open cover by two sets.
* `MarkedSurface.exists_homeomorph_of_chain`: a chain of crosscut moves in discs inside `U` is
  the effect of one homeomorphism supported in a compact subset of `U`.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Gluing over an open cover -/

/-- A set that agrees near `p` with one that looks like `A` in a chart at `p` does so too. -/
private theorem exists_chart_of_inter_eq {K K' U : Set S} {p : S} {A : Set ℂ}
    (hK : ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K ∩ e.source) = A ∩ e.target)
    (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K' ∩ e.source) = A ∩ e.target := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  ext z
  constructor
  · rintro ⟨x, ⟨hxK', hxs, hxU⟩, rfl⟩
    have hxK : x ∈ K := ((Set.ext_iff.1 h x).2 ⟨hxK', hxU⟩).1
    have hA : e x ∈ A ∩ e.target := (Set.ext_iff.1 hKe (e x)).1 ⟨x, ⟨hxK, hxs⟩, rfl⟩
    exact ⟨hA.1, (e.restrOpen U hU).map_source ⟨hxs, hxU⟩⟩
  · rintro ⟨hzA, hzt, hzU⟩
    obtain ⟨x, ⟨hxK, hxs⟩, rfl⟩ := (Set.ext_iff.1 hKe z).2 ⟨hzA, hzt⟩
    have hxU : x ∈ U := by
      have h1 : e.symm (e x) ∈ U := hzU
      rwa [e.left_inv hxs] at h1
    exact ⟨x, ⟨((Set.ext_iff.1 h x).1 ⟨hxK, hxU⟩).1, hxs, hxU⟩, rfl⟩

omit [TopologicalSpace S] in
/-- A point of `O` which lies in `T` lies in every set that agrees with `T` on `O`. -/
theorem mem_of_inter_eq {T T' O : Set S} (he : T ∩ O = T' ∩ O) {x : S} (hxO : x ∈ O)
    (hx : x ∈ T) : x ∈ T' := by
  have h : x ∈ T ∩ O := ⟨hx, hxO⟩
  rw [he] at h
  exact h.1

/-- A set which agrees on each of two open sets covering the space with a closed set is
closed. -/
theorem isClosed_of_cover {T T₁ T₂ O₁ O₂ : Set S} (h₁ : IsClosed T₁) (h₂ : IsClosed T₂)
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hcov : ∀ x, x ∈ O₁ ∨ x ∈ O₂) (he₁ : T ∩ O₁ = T₁ ∩ O₁)
    (he₂ : T ∩ O₂ = T₂ ∩ O₂) : IsClosed T := by
  have key : ∀ {T' O : Set S}, IsClosed T' → IsOpen O → T ∩ O = T' ∩ O → ∀ x ∈ O, x ∉ T →
      Tᶜ ∈ 𝓝 x := by
    intro T' O hT' hO he x hxO hxT
    have hxT' : x ∉ T' := fun h => hxT (mem_of_inter_eq he.symm hxO h)
    refine Filter.mem_of_superset ((hO.inter hT'.isOpen_compl).mem_nhds ⟨hxO, hxT'⟩) ?_
    rintro y ⟨hyO, hyT'⟩ hyT
    exact hyT' (mem_of_inter_eq he hyO hyT)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rcases hcov x with hxO | hxO
  · exact key h₁ hO₁ he₁ x hxO hx
  · exact key h₂ hO₂ he₂ x hxO hx

/-- A set which agrees on each of two open sets covering the space with a simple diagram is a
simple diagram. -/
theorem IsSimpleDiagram.of_cover [T2Space S] {T T₁ T₂ O₁ O₂ : Set S}
    (h₁ : IsSimpleDiagram M T₁) (h₂ : IsSimpleDiagram M T₂) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hcov : ∀ x, x ∈ O₁ ∨ x ∈ O₂) (he₁ : T ∩ O₁ = T₁ ∩ O₁) (he₂ : T ∩ O₂ = T₂ ∩ O₂) :
    IsSimpleDiagram M T := by
  have hsub : T ⊆ T₁ ∪ T₂ := fun x hx => by
    rcases hcov x with hxO | hxO
    · exact Or.inl (mem_of_inter_eq he₁ hxO hx)
    · exact Or.inr (mem_of_inter_eq he₂ hxO hx)
  have hloc : ∀ p ∈ T, ∃ T' O : Set S, IsSimpleDiagram M T' ∧ IsOpen O ∧ p ∈ O ∧ p ∈ T' ∧
      T' ∩ O = T ∩ O := by
    intro p hp
    rcases hcov p with hpO | hpO
    · exact ⟨T₁, O₁, h₁, hO₁, hpO, mem_of_inter_eq he₁ hpO hp, he₁.symm⟩
    · exact ⟨T₂, O₂, h₂, hO₂, hpO, mem_of_inter_eq he₂ hpO hp, he₂.symm⟩
  refine ⟨⟨?_, fun p hp hpM => ?_, fun p hp hpM => ?_, ?_⟩, fun p hp => ?_⟩
  · exact (h₁.1.isCompact.union h₂.1.isCompact).of_isClosed_subset
      (isClosed_of_cover h₁.1.isCompact.isClosed h₂.1.isCompact.isClosed hO₁ hO₂ hcov he₁ he₂)
      hsub
  · obtain ⟨T', O, hT', hO, hpO, hpT', he⟩ := hloc p hp
    exact (hT'.1.unmarked p hpT' hpM).imp (fun h => exists_chart_of_inter_eq h hO hpO he)
      fun h => exists_chart_of_inter_eq h hO hpO he
  · obtain ⟨T', O, hT', hO, hpO, hpT', he⟩ := hloc p hp
    obtain ⟨dirs, hne, hnorm, hch⟩ := hT'.1.marked p hpT' hpM
    exact ⟨dirs, hne, hnorm, hch.imp (fun h => exists_chart_of_inter_eq h hO hpO he)
      fun h => ⟨h.1, h.2.of_inter_eq hO hpO he⟩⟩
  · refine (h₁.1.finite_marked.union h₂.1.finite_marked).subset fun x hx => ?_
    exact (hsub hx.1).imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩
  · obtain ⟨T', O, hT', hO, hpO, hpT', he⟩ := hloc p hp.1
    exact hT'.2 p ⟨hpT', hp.2.1, exists_chart_of_inter_eq hp.2.2 hO hpO he.symm⟩

/-- A curve diagram which agrees on each of two open sets covering the space with a set in
general position with `K` is in general position with `K`. -/
theorem InGeneralPosition.of_cover [T2Space S] {K T T₁ T₂ O₁ O₂ : Set S}
    (hK : IsCurveDiagram M K) (hT : IsCurveDiagram M T) (h₁ : InGeneralPosition M K T₁)
    (h₂ : InGeneralPosition M K T₂) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hcov : ∀ x, x ∈ O₁ ∨ x ∈ O₂) (he₁ : T ∩ O₁ = T₁ ∩ O₁) (he₂ : T ∩ O₂ = T₂ ∩ O₂) :
    InGeneralPosition M K T :=
  inGeneralPosition_of_forall_isGeneralAt hK hT fun x hx => by
    rcases hcov x with hxO | hxO
    · exact (h₁.isGeneralAt hx).of_inter_eq hO₁ hxO he₁.symm
    · exact (h₂.isGeneralAt hx).of_inter_eq hO₂ hxO he₂.symm

/-! ### Homeomorphisms -/

/-- A homeomorphism which fixes every point outside `A` maps `A` to itself. -/
theorem apply_mem_iff_of_forall_notMem {u : S ≃ₜ S} {A : Set S} (hu : ∀ x, x ∉ A → u x = x)
    {x : S} : u x ∈ A ↔ x ∈ A := by
  constructor
  · intro h
    by_contra hx
    rw [hu x hx] at h
    exact hx h
  · intro h
    by_contra hx
    have h1 : u (u x) = u x := hu _ hx
    rw [u.injective h1] at hx
    exact hx h

/-- The inverse of a homeomorphism which fixes every point outside `A` fixes every point
outside `A`. -/
theorem symm_apply_eq_of_forall_notMem {u : S ≃ₜ S} {A : Set S} (hu : ∀ x, x ∉ A → u x = x)
    {x : S} (hx : x ∉ A) : u.symm x = x := by
  rw [Homeomorph.symm_apply_eq, hu x hx]

/-- Outside `A`, the image of a set under a homeomorphism which fixes every point outside `A` is
the set itself. -/
theorem mem_image_iff_of_forall_notMem {u : S ≃ₜ S} {A : Set S} (hu : ∀ x, x ∉ A → u x = x)
    (T : Set S) {x : S} (hx : x ∉ A) : x ∈ u '' T ↔ x ∈ T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyA : y ∉ A := fun h => hx ((apply_mem_iff_of_forall_notMem hu).2 h)
    rwa [hu y hyA]
  · intro h
    exact ⟨x, h, hu x hx⟩

/-- **A chain of crosscut moves is the effect of one homeomorphism.**  A chain of crosscut moves
in discs inside `U` is the effect of one homeomorphism, which fixes every point outside a compact
subset of `U`. -/
theorem exists_homeomorph_of_chain [T2Space S] {U : Set S} (n : ℕ) (κ : ℕ → Set S)
    (h : ∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ U) :
    ∃ (u : S ≃ₜ S) (A : Set S), IsCompact A ∧ A ⊆ U ∧ (∀ x, x ∉ A → u x = x) ∧
      u '' κ 0 = κ n := by
  induction n with
  | zero => exact ⟨Homeomorph.refl S, ∅, isCompact_empty, empty_subset U, fun x _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨u, A, hA, hAU, hu, huκ⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨B, C, hBC, hBU⟩ := h n (Nat.lt_succ_self n)
    obtain ⟨g, hg, hgκ⟩ := hBC.exists_homeomorph
    refine ⟨u.trans g, A ∪ B, hA.union hBC.isDisk.isCompact, union_subset hAU hBU,
      fun x hx => ?_, ?_⟩
    · have hxA : x ∉ A := fun h => hx (Or.inl h)
      have hxB : x ∉ B \ C := fun h => hx (Or.inr h.1)
      change g (u x) = x
      rw [hu x hxA, hg x hxB]
    · change (fun x => g (u x)) '' κ 0 = κ (n + 1)
      rw [← hgκ, ← huκ, image_image]

end MarkedSurface
