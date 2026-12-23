/-
The two sides of a separating curve.
-/
import Canon.Lemmas.Surface.DualCurveComplement

/-!
# The sides of a separating curve

A simple closed curve that parts a connected space with charts in the plane is approached at each
of its points by both parts, and near each of its points each part is preconnected.

## Main results

* `Surface.exists_open_sides_of_not_isPreconnected`
-/

open Topology Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [PreconnectedSpace S]

/-- **The sides of a separating curve.** If a simple closed curve separates, its complement
consists of two open sets with the curve in both closures, each preconnected near each point of
the curve in arbitrarily small open sets. -/
theorem exists_open_sides_of_not_isPreconnected
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) {a : Set S}
    (ha : IsSimpleClosedCurve a) (hsep : ¬IsPreconnected aᶜ) :
    ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = aᶜ ∧ a ⊆ closure U ∧
      a ⊆ closure V ∧ ∀ x ∈ a, ∀ O ∈ 𝓝 x, ∃ W ⊆ O, IsOpen W ∧ x ∈ W ∧
        IsPreconnected (W ∩ U) ∧ IsPreconnected (W ∩ V) := by
  obtain ⟨γ, hγ, hγa⟩ := id ha
  have hac : IsClosed a := hγa ▸ (isCompact_range hγ.continuous).isClosed
  obtain ⟨u, v, hu, hv, hsub, ⟨x₁, hx₁, hx₁u⟩, ⟨x₂, hx₂, hx₂v⟩, hne⟩ :
      ∃ u v : Set S, IsOpen u ∧ IsOpen v ∧ aᶜ ⊆ u ∪ v ∧ (aᶜ ∩ u).Nonempty ∧
        (aᶜ ∩ v).Nonempty ∧ ¬(aᶜ ∩ (u ∩ v)).Nonempty := by
    simpa [IsPreconnected] using hsep
  set U := aᶜ ∩ u with hUdef
  set V := aᶜ ∩ v with hVdef
  have hU : IsOpen U := hac.isOpen_compl.inter hu
  have hV : IsOpen V := hac.isOpen_compl.inter hv
  have hd : Disjoint U V := disjoint_left.2 fun x h h' => hne ⟨x, h.1, h.2, h'.2⟩
  have hun : U ∪ V = aᶜ := by rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
  -- the part of the curve that one side does not approach is open and closed in it
  have hloc : ∀ c ∈ a, ∀ O ∈ 𝓝 c, ∃ W P N : Set S, W ⊆ O ∧ IsOpen W ∧ c ∈ W ∧
      IsPreconnected P ∧ IsPreconnected N ∧ W \ a = P ∪ N ∧ W ∩ a ⊆ closure P ∩ closure N ∧
      (P ⊆ U ∨ P ⊆ V) ∧ (N ⊆ U ∨ N ⊆ V) := fun c hc O hO => by
    obtain ⟨W, P, N, hW, hcW, hWO, hP, hN, hPN, hcl⟩ := exists_two_sides hS ha hc hO
    have hside : ∀ T, IsPreconnected T → T ⊆ W \ a → T ⊆ U ∨ T ⊆ V := fun T hT hTW =>
      hT.subset_or_subset hU hV hd (hTW.trans fun x hx => hun.ge hx.2)
    exact ⟨W, P, N, hWO, hW, hcW, hP, hN, hPN, hcl, hside P hP (hPN ▸ subset_union_left),
      hside N hN (hPN ▸ subset_union_right)⟩
  have hboth : ∀ c ∈ a, c ∈ closure U ∩ closure V := by
    by_contra! hcon
    obtain ⟨c₀, hc₀, hc₀'⟩ := hcon
    have key : ∀ X Y : Set S, IsOpen X → IsOpen Y → Disjoint X Y → X ∪ Y = aᶜ →
        Y.Nonempty → (∀ c ∈ a, ∀ O ∈ 𝓝 c, ∃ W P N : Set S, W ⊆ O ∧ IsOpen W ∧ c ∈ W ∧
          W \ a = P ∪ N ∧ W ∩ a ⊆ closure P ∩ closure N ∧
          (P ⊆ X ∨ P ⊆ Y) ∧ (N ⊆ X ∨ N ⊆ Y)) → X.Nonempty → c₀ ∉ closure Y → False := by
      intro X Y hX hY hXY hXYu hYne hl hXne hc
      set A : Set S := ⋃₀ {W | IsOpen W ∧ W \ a ⊆ X} with hA
      set B : Set S := ⋃₀ {W | IsOpen W ∧ W ∩ a ⊆ closure Y} with hB
      have hAY : ∀ x ∈ A, x ∈ a → x ∉ closure Y := by
        rintro x ⟨W, ⟨hW, hWX⟩, hxW⟩ hxa hxY
        obtain ⟨y, hyW, hyY⟩ := mem_closure_iff.1 hxY W hW hxW
        exact hXY.le_bot ⟨hWX ⟨hyW, fun h => (hXYu.le (Or.inr hyY)) h⟩, hyY⟩
      have hcover : a ⊆ A ∪ B := fun c hc => by
        obtain ⟨W, P, N, -, hW, hcW, hPN, hcl, hP, hN⟩ := hl c hc univ Filter.univ_mem
        rcases hP with hP | hP
        · rcases hN with hN | hN
          · exact Or.inl ⟨W, ⟨hW, hPN ▸ union_subset hP hN⟩, hcW⟩
          · exact Or.inr ⟨W, ⟨hW, fun x hx => closure_mono hN (hcl hx).2⟩, hcW⟩
        · exact Or.inr ⟨W, ⟨hW, fun x hx => closure_mono hP (hcl hx).1⟩, hcW⟩
      have hpre : IsPreconnected a := hγa ▸ isPreconnected_range hγ.continuous
      have hAo : IsOpen A := isOpen_sUnion fun W hW => hW.1
      have hBo : IsOpen B := isOpen_sUnion fun W hW => hW.1
      have hno : ∀ x ∈ a, x ∈ B → x ∈ closure Y := by
        rintro x hxa ⟨W, ⟨-, hW⟩, hxW⟩
        exact hW ⟨hxW, hxa⟩
      have hall : ∀ x ∈ a, x ∈ A := fun x hx => by
        refine (hcover hx).resolve_right fun hxB => ?_
        have hc₀A : c₀ ∈ A := (hcover hc₀).resolve_right fun h => hc (hno c₀ hc₀ h)
        obtain ⟨y, hya, hyA, hyB⟩ :=
          hpre A B hAo hBo hcover ⟨c₀, hc₀, hc₀A⟩ ⟨x, hx, hxB⟩
        exact hAY y hyA hya (hno y hya hyB)
      have hclosed : IsClosed Y := closure_subset_iff_isClosed.1 fun y hy => by
        by_contra hyY
        by_cases hya : y ∈ a
        · exact hAY y (hall y hya) hya hy
        · obtain ⟨z, hzX, hzY⟩ :=
            mem_closure_iff.1 hy X hX ((hXYu.ge hya).resolve_right hyY)
          exact hXY.le_bot ⟨hzX, hzY⟩
      rcases isClopen_iff.1 ⟨hclosed, hY⟩ with h | h
      · exact hYne.ne_empty h
      · exact hXne.ne_empty (disjoint_univ.1 (h ▸ hXY))
    by_cases hcV : c₀ ∈ closure V
    · refine key V U hV hU hd.symm (union_comm U V ▸ hun) ⟨x₁, hx₁, hx₁u⟩ (fun c hc O hO => ?_)
        ⟨x₂, hx₂, hx₂v⟩ fun h => hc₀' ⟨h, hcV⟩
      obtain ⟨W, P, N, h1, h2, h3, -, -, h4, h5, h6, h7⟩ := hloc c hc O hO
      exact ⟨W, P, N, h1, h2, h3, h4, h5, h6.symm, h7.symm⟩
    · refine key U V hU hV hd hun ⟨x₂, hx₂, hx₂v⟩ (fun c hc O hO => ?_) ⟨x₁, hx₁, hx₁u⟩ hcV
      obtain ⟨W, P, N, h1, h2, h3, -, -, h4, h5, h6, h7⟩ := hloc c hc O hO
      exact ⟨W, P, N, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨U, V, hU, hV, hd, hun, fun c hc => (hboth c hc).1, fun c hc => (hboth c hc).2,
    fun c hc O hO => ?_⟩
  obtain ⟨W, P, N, hWO, hW, hcW, hP, hN, hPN, -, hPs, hNs⟩ := hloc c hc O hO
  refine ⟨W, hWO, hW, hcW, ?_⟩
  have hmeet : ∀ T, c ∈ closure T → ∃ x ∈ W, x ∈ T := fun T hT => mem_closure_iff.1 hT W hW hcW
  obtain ⟨p, hpW, hpU⟩ := hmeet U (hboth c hc).1
  obtain ⟨q, hqW, hqV⟩ := hmeet V (hboth c hc).2
  have hpa : p ∈ W \ a := ⟨hpW, hun.le (Or.inl hpU)⟩
  have hqa : q ∈ W \ a := ⟨hqW, hun.le (Or.inr hqV)⟩
  have heq : ∀ {X Y T R : Set S}, Disjoint X Y → T ⊆ X → R ⊆ Y → W \ a = T ∪ R →
      X ⊆ aᶜ → W ∩ X = T := fun hXY hT hR he hXa =>
    Subset.antisymm (fun x hx => (he.le ⟨hx.1, hXa hx.2⟩).resolve_right fun h =>
      hXY.le_bot ⟨hx.2, hR h⟩) fun x hx => ⟨(he.ge (Or.inl hx)).1, hT hx⟩
  have hUa : U ⊆ aᶜ := inter_subset_left
  have hVa : V ⊆ aᶜ := inter_subset_left
  rcases hPs with hPu | hPv <;> rcases hNs with hNu | hNv
  · exact absurd (hPN ▸ union_subset hPu hNu) fun h => hd.le_bot ⟨h hqa, hqV⟩
  · rw [heq hd hPu hNv hPN hUa, heq hd.symm hNv hPu (union_comm P N ▸ hPN) hVa]
    exact ⟨hP, hN⟩
  · rw [heq hd hNu hPv (union_comm P N ▸ hPN) hUa, heq hd.symm hPv hNu hPN hVa]
    exact ⟨hN, hP⟩
  · exact absurd (hPN ▸ union_subset hPv hNv) fun h => hd.le_bot ⟨hpU, h hpa⟩

end Surface
