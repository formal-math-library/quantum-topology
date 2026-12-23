/-
Ideal triangulations are filling systems to which no arc can be added.
-/
import Canon.Lemmas.FareySet.FareyUnique
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Descent

/-!
# Ideal triangulations as filling systems

The lifts of the edges of an ideal triangulation of a surface form a filling system. A point with
finitely many edges is the lift of a free interval; otherwise two of its corners are translates of
each other, and it is the lift of a free circle.

## Main results

* `StatementNotions.OpenModuli.isFilling_of_isLabelling`.
* `StatementNotions.OpenModuli.isFreePart_of_isLabelling`.
-/

namespace StatementNotions.OpenModuli

open FareySet FareySet.IdealTriangulation

variable {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] {label : Sym2 C → Option ι}
  (hl : IsLabelling G label)

include hl

/-- A pair that crosses no edge is an edge. -/
theorem isSome_of_sees {x y : C} (hxy : x ≠ y) (h : Sees {s | (label s).isSome} x y) :
    (label s(x, y)).isSome := by
  by_contra hn
  obtain ⟨t, ht, hc⟩ := hl.exists_crosses s(x, y) (by simpa using hxy)
    (Option.not_isSome_iff_eq_none.1 hn)
  exact h t ht hc.symm

/-- The edges of an ideal triangulation form a filling system. -/
theorem isFilling_of_isLabelling : IsFilling G {s | (label s).isSome} where
  ne x y h e := by
    have := hl.label_eq_none_of_isDiag s(x, y) (by simpa using e)
    simp [this] at h
  smul_mem g x y h := by
    have := hl.label_smul g s(x, y)
    rw [Sym2.map_mk] at this
    simpa [this] using h
  not_crosses s hs t ht := hl.not_crosses s t hs ht
  side_mem x y hxy h := isSome_of_sees hl hxy fun s _ hc => by
    induction s using Sym2.ind with
    | _ e f =>
      rw [crosses_comm, crosses_iff] at hc
      rcases hc with ⟨hc, -⟩ | ⟨hc, -⟩
      exacts [h _ hc, h _ hc]
  exists_mem x := by
    obtain ⟨a, b, c, hab, hbc, hac⟩ := hl.exists_three
    obtain ⟨y, hy⟩ : ∃ y, x ≠ y := by
      by_cases h : x = a
      exacts [⟨b, h ▸ hab⟩, ⟨a, h⟩]
    by_cases h : (label s(x, y)).isSome
    · exact ⟨y, h⟩
    · obtain ⟨u, -, -, -, -, hu, -⟩ := exists_first_crossed_of_label hl.not_crosses
        hl.finite_crosses hl.exists_crosses hy (Option.not_isSome_iff_eq_none.1 h)
      exact ⟨u, hu⟩
  finite_crosses x y := (hl.finite_crosses s(x, y)).subset fun s hs => ⟨hs.1, hs.2.symm⟩
  finite_sees x y z hxy hyz hzx h₁ h₂ h₃ := by
    refine (Set.toFinite {x, y, z}).subset fun w ⟨h₄, h₅, h₆⟩ => ?_
    by_contra hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    have e₁ := isSome_of_sees hl hxy h₁
    have e₂ := isSome_of_sees hl hyz h₂
    have e₃ := isSome_of_sees hl hzx h₃
    have c₁ := h₄ _ e₂
    have c₂ := h₅ _ e₃
    have c₃ := h₆ _ e₁
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [crosses_iff, hL] at *
    grind

/-- Every point is the lift of a free interval or of a free circle. -/
theorem isFreePart_of_isLabelling {n : ℕ} {side : Fin n → Fin 3 → ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G label side π) (x : C) : IsFreePart G x := by
  have hb := isFilling_of_isLabelling hl
  have face : ∀ {a b c : C}, (label s(a, b)).isSome → sbtw a c b →
      ∃ z, sbtw a z b ∧ (label s(a, z)).isSome ∧ (label s(z, b)).isSome := fun h hc =>
    exists_face_of_label hl.not_crosses hl.finite_crosses hl.exists_crosses h hc
  set N := {y | (label s(x, y)).isSome} with hN
  have hxN : ∀ y ∈ N, y ≠ x := fun y hy => (hb.ne x y hy).symm
  obtain ⟨w, hw⟩ := hb.exists_mem x
  by_cases hfin : N.Finite
  · right
    obtain ⟨L, h0, hL⟩ := exists_linearOrder_sbtw x
    constructor
    · obtain ⟨u, hu, hmin⟩ := Set.exists_min_image N id hfin ⟨w, hw⟩
      refine ⟨u, hxN u hu, fun c hc => ?_⟩
      obtain ⟨z, hz, hxz, -⟩ := face hu hc
      refine (hmin z hxz).not_gt ?_
      have := h0 u
      clear hmin
      simp only [hL] at hz
      grind
    · obtain ⟨u, hu, hmax⟩ := Set.exists_max_image N id hfin ⟨w, hw⟩
      refine ⟨u, hxN u hu, fun c hc => ?_⟩
      obtain ⟨z, hz, -, hxz⟩ := face (by rw [Sym2.eq_swap]; exact hu) hc
      rw [Sym2.eq_swap] at hxz
      refine (hmax z hxz).not_gt ?_
      have := h0 z
      have := hxN z hxz
      clear hmax
      simp only [hL] at hz
      grind
  · left
    have hinf : {y ∈ N | ∃ c, sbtw x c y}.Infinite := by
      intro hf
      refine hfin ((hf.union (t := {y ∈ N | ¬ ∃ c, sbtw x c y}) ?_).subset fun y hy => ?_)
      · refine Set.Subsingleton.finite fun y hy y' hy' => ?_
        by_contra hne
        rcases sbtw_or_sbtw (hxN y hy.1).symm (hxN y' hy'.1).symm hne with h | h
        exacts [hy'.2 ⟨y, h⟩, hy.2 ⟨y', h⟩]
      · by_cases h : ∃ c, sbtw x c y
        exacts [Or.inl ⟨hy, h⟩, Or.inr ⟨hy, h⟩]
    have hz : ∀ y ∈ {y ∈ N | ∃ c, sbtw x c y}, ∃ z, IsCorner label x z y := by
      rintro y ⟨hy, c, hc⟩
      obtain ⟨z, hz, h₁, h₂⟩ := face hy hc
      exact ⟨z, hz, h₁, h₂, by rw [Sym2.eq_swap]; exact hy⟩
    choose! z hz using hz
    obtain ⟨y, hy, y', hy', hne, he⟩ := hinf.exists_ne_map_eq_of_mapsTo
      (f := fun y => π (x, z y, y)) (t := Set.univ) (fun _ _ => trivial) Set.finite_univ
    obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ (hz y hy) (hz y' hy')).1 he
    have h₁ : g • x = x := congrArg Prod.fst hg
    have h₂ : g • y = y' := congrArg (fun p => p.2.2) hg
    exact ⟨g, fun e => hne (by rw [← h₂, e, one_smul]), h₁⟩

end StatementNotions.OpenModuli
