/-
The side of a curve through the ends of a prism that keeps four of its tails.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PrismChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.SteadyLinks

/-!
# A quadrilateral side in a prism

A side of a curve through both ends of a prism that has four tails and four crossed edges holds one
side of the prism with the four tails and no crossing, and the third edges there are crossed.  So
it is a prism over that side when this is a lake, and when it is glued and the edges along it
reach lakes it has only the four darts of glued regions and its crossed edges lead to none.

## Main results

* `PatternedComplex.IsPrism.exists_uncrossed_side`.
* `PatternedComplex.IsPrism.isPrismSide_of_lake`, `IsPrism.kind_of_glued`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex} {d : Fin C.size} {V : Finset (Fin C.size)}

/-- The four darts on the rim of a side of a prism from a vertical. -/
def sideDarts (v : Fin C.size) : Finset (Fin C.size) :=
  {v, C.next v, C.next (C.next v), C.next (C.next (C.next v))}

/-- Membership of the four darts. -/
theorem mem_sideDarts {v a : Fin C.size} : a ∈ sideDarts v ↔
    a = v ∨ a = C.next v ∨ a = C.next (C.next v) ∨ a = C.next (C.next (C.next v)) := by
  simp [sideDarts]

/-- The darts of a side are in its region. -/
theorem sameRegion_of_mem_sideDarts {v a : Fin C.size} (h : a ∈ sideDarts v) :
    C.SameRegion v a := by
  rcases mem_sideDarts.1 h with rfl | rfl | rfl | rfl
  exacts [Perm.SameCycle.refl _ _, sameRegion_iterate_next 1 _, sameRegion_iterate_next 2 _,
    sameRegion_iterate_next 3 _]

namespace IsPrism

variable (h : IsPrism d V)
include h

/-- The region of a vertical consists of the darts of its side. -/
theorem mem_sideDarts_of_sameRegion {v a : Fin C.size} (hv : v ∈ V) (ha : C.SameRegion v a) :
    a ∈ sideDarts v := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate ha
  clear ha
  induction n with
  | zero => exact mem_sideDarts.2 (Or.inl rfl)
  | succ n ih =>
    rw [iterate_succ_apply']
    rcases mem_sideDarts.1 ih with e | e | e | e <;> rw [e] <;> refine mem_sideDarts.2 ?_
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl)), Or.inl (h.rim v hv)]

/-- A side has four darts. -/
theorem card_sideDarts {v : Fin C.size} (hv : v ∈ V) : (sideDarts v).card = 4 := by
  have h₁ : C.next (C.next v) ∈ V := h.next_next_mem v hv
  have h₂ : C.next v ∉ V := h.next_not_mem v hv
  have h₃ : C.next (C.next (C.next v)) ∉ V := h.next_not_mem _ h₁
  have e₁ : v ≠ C.next v := fun e => h₂ (e ▸ hv)
  have e₂ : v ≠ C.next (C.next v) := (h.next_next_ne v hv).symm
  have e₃ : v ≠ C.next (C.next (C.next v)) := fun e => h₃ (e ▸ hv)
  have e₄ : C.next v ≠ C.next (C.next v) := fun e => h₂ (e.symm ▸ h₁)
  have e₅ : C.next v ≠ C.next (C.next (C.next v)) := fun e => e₂ (C.next.injective e)
  have e₆ : C.next (C.next v) ≠ C.next (C.next (C.next v)) := fun e => h₃ (e ▸ h₁)
  simp [sideDarts, -next_apply, e₁, e₂, e₃, e₄, e₅, e₆]

/-- Before a vertical on its rim lies the reversed end edge at its tail. -/
theorem flip_rot_rot_eq {v : Fin C.size} (hv : v ∈ V) :
    C.flip (C.rot (C.rot v)) = C.next (C.next (C.next v)) := by
  refine C.next.injective ?_
  rw [next_flip_rot_rot, h.rim v hv]

variable {X N : Finset (Fin C.size)}

/-- The darts on a side are those at the tails of its verticals. -/
theorem card_eq_three_mul (hN : C.IsCurveSide X N) (hsub : N ⊆ cellDarts d) :
    N.card = 3 * ({v ∈ N | v ∈ V} : Finset (Fin C.size)).card := by
  set W : Finset (Fin C.size) := {v ∈ N | v ∈ V}
  have e : N = W ∪ W.image C.rot ∪ W.image (fun v => C.rot (C.rot v)) := by
    ext x
    simp only [W, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun hx => ?_, ?_⟩
    · have hp := hsub hx
      rw [← h.darts] at hp
      simp only [productDarts, Finset.mem_union, Finset.mem_image] at hp
      rcases hp with (hv | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
      · exact Or.inl (Or.inl ⟨hx, hv⟩)
      · exact Or.inl (Or.inr ⟨v, ⟨(hN.rot_mem_iff v).1 hx, hv⟩, rfl⟩)
      · exact Or.inr ⟨v, ⟨(hN.rot_mem_iff v).1 ((hN.rot_mem_iff _).1 hx), hv⟩, rfl⟩
    · rintro ((⟨hx, -⟩ | ⟨v, ⟨hv, -⟩, rfl⟩) | ⟨v, ⟨hv, -⟩, rfl⟩)
      exacts [hx, hN.rot_mem v hv, hN.rot_mem _ (hN.rot_mem v hv)]
  conv_lhs => rw [e]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ C.rot.injective,
    Finset.card_image_of_injective W (f := fun v => C.rot (C.rot v))
      (C.rot.injective.comp C.rot.injective)]
  · omega
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx'
    exact h.rot_notMem (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hx).2
  · refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact h.rot_rot_notMem (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hx).2
    · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 hx
      obtain rfl := C.rot.injective e
      exact h.rot_notMem (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2

variable (hB : C.IsBridgeless) (hX : C.IsNormalCrossing X)
  {s : Fin C.size → ZMod 2} (hs : IsCrossingPotential X s)
  (hcr : ∀ e, C.rot e ∈ V → C.Crosses X e)
include hX hs hcr

/-- On a crossed side the edges at both ends are crossed. -/
theorem next_three_mem {w : Fin C.size} (hw : w ∈ V) (hn : C.next w ∈ X) :
    C.next (C.next (C.next w)) ∈ X := by
  by_contra h3
  have hnv : ∀ v ∈ V, v ∉ X := fun v hv => h.notMem_of_crosses hX hs hcr hv
  have h2 := hs.two_le_card (d := w) ⟨_, hn, sameRegion_iterate_next 1 w⟩
  have hone : ({x ∈ X | C.SameRegion w x} : Finset (Fin C.size)) ⊆ {C.next w} := fun x hx => by
    obtain ⟨hxX, hwx⟩ := Finset.mem_filter.1 hx
    rcases mem_sideDarts.1 (h.mem_sideDarts_of_sameRegion hw hwx) with rfl | rfl | rfl | rfl
    · exact absurd hxX (hnv _ hw)
    · exact Finset.mem_singleton_self _
    · exact absurd hxX (hnv _ (h.next_next_mem w hw))
    · exact absurd hxX h3
  have := (Finset.card_le_card hone).trans_eq (Finset.card_singleton _)
  omega

/-- The side through an uncrossed end edge at a vertical lies in the side of the curve. -/
theorem sideDarts_subset (hN : C.IsCurveSide X N) {v : Fin C.size} (hvN : v ∈ N) (hv : v ∈ V)
    (hn : C.next v ∉ X) : (∀ a ∈ sideDarts v, a ∈ N ∧ a ∉ X) := by
  have hnv : ∀ u ∈ V, u ∉ X := fun u hu => h.notMem_of_crosses hX hs hcr hu
  have h₁ := hN.next_mem hvN (hnv v hv)
  have h₂ := hN.next_mem h₁ hn
  have hv₂ := h.next_next_mem v hv
  have h₃ := hN.next_mem h₂ (hnv _ hv₂)
  intro a ha
  rcases mem_sideDarts.1 ha with rfl | rfl | rfl | rfl
  · exact ⟨hvN, hnv _ hv⟩
  · exact ⟨h₁, hn⟩
  · exact ⟨h₂, hnv _ hv₂⟩
  · refine ⟨h₃, fun h3 => hn ?_⟩
    have := h.next_three_mem hX hs hcr hv₂ h3
    rwa [h.rim v hv] at this

include hB

/-- **The third edge at a vertical of an uncrossed side is crossed**: else both sides there are
uncrossed and no edge of the side of the curve is crossed. -/
theorem rot_mem_of_uncrossed (hN : C.IsCurveSide X N) (hleg : (legDarts X N).card = 4)
    {u : Fin C.size} (huV : u ∈ V) (huN : u ∈ N) (hside : ∀ a ∈ sideDarts u, a ∈ N ∧ a ∉ X)
    (hcov : ∀ x ∈ N, ∃ a ∈ sideDarts u, AtTail x a) : C.rot u ∈ X := by
  have hnv : ∀ u ∈ V, u ∉ X := fun u hu => h.notMem_of_crosses hX hs hcr hu
  by_contra hru
  have hfu : C.flip u ∈ N := (hN.flip_mem_iff u huN).2 (hnv u huV)
  have hnx : C.next (C.flip u) ∉ X := by rwa [next_apply, C.flip_flip]
  have hB' := h.sideDarts_subset hX hs hcr hN hfu (h.flip_mem u huV) hnx
  have hfu₂ : C.flip (C.next (C.next u)) = C.next (C.next (C.flip u)) := by
    obtain ⟨a, ha, hta⟩ := hcov _ (hB' _ (mem_sideDarts.2 (Or.inr (Or.inr (Or.inl rfl))))).1
    have hV' := h.next_next_mem _ (h.flip_mem u huV)
    have hne' : C.next (C.next (C.flip u)) ∉ sideDarts u := fun hm => hB u <| by
      refine (sameRegion_of_mem_sideDarts hm).trans ?_
      exact (sameRegion_iterate_next 2 (C.flip u)).symm
    rcases hta with rfl | rfl | rfl
    · exact absurd ha hne'
    · rcases mem_sideDarts.1 ha with e | e | e | e
      · exact absurd (e.symm ▸ huV) (h.rot_notMem hV')
      · rw [C.next_apply u] at e
        exact absurd (C.rot.injective e) (fun e' => h.next_next_ne _ (h.flip_mem u huV) e')
      · exact absurd (e.symm ▸ h.next_next_mem u huV) (h.rot_notMem hV')
      · rw [C.next_apply (C.next (C.next u))] at e
        exact (C.rot.injective e).symm
    · rcases mem_sideDarts.1 ha with e | e | e | e
      · exact absurd (e.symm ▸ huV) (h.rot_rot_notMem hV')
      · rw [C.next_apply u] at e
        exact absurd (by rw [C.rot.injective e]; exact h.flip_mem u huV) (h.rot_notMem hV')
      · exact absurd (e.symm ▸ h.next_next_mem u huV) (h.rot_rot_notMem hV')
      · rw [C.next_apply (C.next (C.next u))] at e
        exact absurd (by rw [C.rot.injective e]; exact h.flip_mem _ (h.next_next_mem u huV))
          (h.rot_notMem hV')
  obtain ⟨x, hx⟩ : (legDarts X N).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hxN, hxX⟩ := Finset.mem_filter.1 hx
  obtain ⟨a, ha, hxa⟩ := hcov x hxN
  have hax : AtTail a x := (atTail_iff_of_atTail hxa x).2 (Or.inl rfl)
  -- every dart at these tails is in one of the two sides or reverses one of them
  have huse : ∀ y ∈ N, y ∈ sideDarts u ∨ y ∈ sideDarts (C.flip u) ∨
      C.flip y ∈ sideDarts u ∨ C.flip y ∈ sideDarts (C.flip u) → y ∉ X := by
    rintro y - (hy | hy | hy | hy) hyX
    · exact (hside y hy).2 hyX
    · exact (hB' y hy).2 hyX
    · exact (hside _ hy).2 (hX.flip_mem y hyX)
    · exact (hB' _ hy).2 (hX.flip_mem y hyX)
  refine huse x hxN ?_ hxX
  simp only [mem_sideDarts] at ha ⊢
  have hu₂ := h.next_next_mem u huV
  have e₁ : C.rot u = C.next (C.flip u) := (C.next_flip u).symm
  have e₂ : C.rot (C.next (C.next u)) = C.next (C.next (C.next (C.flip u))) := by
    rw [← C.next_flip (C.next (C.next u)), hfu₂]
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hax with rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inl (Or.inr (Or.inl e₁)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (h.flip_rot_rot_eq huV))))))
  · exact Or.inl (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    rw [← h.flip_rot_rot_eq (h.flip_mem u huV), next_apply]
  · refine Or.inr (Or.inl (Or.inl ?_))
    rw [next_apply, C.rot_rot_rot]
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr e₂))))
  · refine Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ?_))))
    rw [h.flip_rot_rot_eq hu₂, h.rim u huV]
  · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rw [C.next_apply (C.next (C.next u)), hfu₂]
    rw [h.flip_rot_rot_eq (h.next_next_mem _ (h.flip_mem u huV)), h.rim _ (h.flip_mem u huV)]
  · refine Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ?_))))
    rw [C.next_apply (C.next (C.next u)), C.rot_rot_rot, hfu₂]

omit hB in
/-- When one edge from a side is crossed, so is the next. -/
private theorem rot_next_mem {u : Fin C.size} (hu : u ∈ V) (hr : C.rot u ∈ X) :
    C.rot (C.next u) ∈ X := by
  have hw : C.next (C.flip u) ∈ X := by rwa [next_apply, C.flip_flip]
  have := hX.flip_mem _ (h.next_three_mem hX hs hcr (h.flip_mem u hu) hw)
  rwa [← h.flip_rot_rot_eq (h.flip_mem u hu), C.flip_flip, ← next_apply] at this

omit hB hX hs hcr in
/-- Each dart of the side is at the tail of a vertical of it. -/
private theorem exists_vertical_atTail (hN : C.IsCurveSide X N) (hsub : N ⊆ cellDarts d)
    {x : Fin C.size} (hx : x ∈ N) : ∃ u, u ∈ N ∧ u ∈ V ∧ AtTail u x := by
  have hp := hsub hx
  rw [← h.darts] at hp
  simp only [productDarts, Finset.mem_union, Finset.mem_image] at hp
  rcases hp with (hv | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact ⟨x, hx, hv, Or.inl rfl⟩
  · exact ⟨v, (hN.rot_mem_iff v).1 hx, hv, Or.inr (Or.inl rfl)⟩
  · exact ⟨v, (hN.rot_mem_iff v).1 ((hN.rot_mem_iff _).1 hx), hv, Or.inr (Or.inr rfl)⟩

/-- **A side with four tails and four crossed edges holds an uncrossed side** with these tails,
and the third edges there are crossed. -/
theorem exists_uncrossed_side (hN : C.IsCurveSide X N) (hsub : N ⊆ cellDarts d)
    (hleg : (legDarts X N).card = 4) (h12 : N.card = 12) :
    ∃ v ∈ V, (∀ a ∈ sideDarts v, a ∈ N ∧ a ∉ X ∧ C.rot a ∈ X) ∧
      ∀ x ∈ N, ∃ a ∈ sideDarts v, AtTail x a := by
  have hW := h.card_eq_three_mul hN hsub
  set W : Finset (Fin C.size) := {v ∈ N | v ∈ V} with hWdef
  have hnv : ∀ u ∈ V, u ∉ X := fun u hu => h.notMem_of_crosses hX hs hcr hu
  have hWmem : ∀ {u}, u ∈ W ↔ u ∈ N ∧ u ∈ V := fun {u} => by simp [hWdef]
  have hWflip : ∀ u ∈ W, C.flip u ∈ W := fun u hu => hWmem.2
    ⟨(hN.flip_mem_iff u (hWmem.1 hu).1).2 (hnv u (hWmem.1 hu).2), h.flip_mem u (hWmem.1 hu).2⟩
  have htail : ∀ x ∈ N, ∃ u ∈ W, AtTail u x := fun x hx =>
    (h.exists_vertical_atTail hN hsub hx).imp fun u hu => ⟨hWmem.2 ⟨hu.1, hu.2.1⟩, hu.2.2⟩
  obtain ⟨w, hw, hwX⟩ : ∃ w ∈ W, C.rot w ∉ X := by
    by_contra hall
    have hall : ∀ w ∈ W, C.rot w ∈ X := by simpa using hall
    have hleg' : legDarts X N = W.image C.rot := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_filter.2 ⟨hN.rot_mem u (hWmem.1 hu).1, hall u hu⟩
      · rw [hleg, Finset.card_image_of_injective _ C.rot.injective]
        omega
    obtain ⟨u, hu⟩ : W.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x, hx, hrx⟩ := hcr (C.rot (C.rot u)) ((C.rot_rot_rot u).symm ▸ (hWmem.1 hu).2)
    obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hrx
    have hstep : ∀ m, C.next^[m] (C.rot (C.rot u)) ∈ N ∧ C.next^[m] (C.rot (C.rot u)) ∉ X := by
      intro m
      induction m with
      | zero =>
        refine ⟨hN.rot_mem _ (hN.rot_mem u (hWmem.1 hu).1), fun hxX => ?_⟩
        have hmem : C.rot (C.rot u) ∈ legDarts X N :=
          Finset.mem_filter.2 ⟨hN.rot_mem _ (hN.rot_mem u (hWmem.1 hu).1), hxX⟩
        rw [hleg'] at hmem
        obtain ⟨v, hv, e⟩ := Finset.mem_image.1 hmem
        exact h.rot_notMem (hWmem.1 hu).2 (C.rot.injective e ▸ (hWmem.1 hv).2)
      | succ m ih =>
        rw [iterate_succ_apply']
        have hin := hN.next_mem ih.1 ih.2
        refine ⟨hin, fun hxX => ?_⟩
        have hV' := h.rot_mem_of_sameRegion ((C.rot_rot_rot u).symm ▸ (hWmem.1 hu).2)
          ((sameRegion_iterate_next m _).trans (sameRegion_iterate_next 1 _))
        have hmem : C.next (C.next^[m] (C.rot (C.rot u))) ∈ legDarts X N :=
          Finset.mem_filter.2 ⟨hin, hxX⟩
        rw [hleg'] at hmem
        obtain ⟨v, hv, e⟩ := Finset.mem_image.1 hmem
        exact h.rot_rot_notMem (hWmem.1 hv).2 (e ▸ hV')
    exact (hstep n).2 hx
  -- the side from the other end of that vertical
  obtain ⟨v, rfl⟩ := C.flip.surjective w
  have hv : v ∈ W := C.flip_flip v ▸ hWflip _ hw
  obtain ⟨hvN, hvV⟩ := hWmem.1 hv
  have hA := h.sideDarts_subset hX hs hcr hN hvN hvV hwX
  have hv₂ : C.next (C.next v) ∈ W := hWmem.2
    ⟨(hA _ (mem_sideDarts.2 (Or.inr (Or.inr (Or.inl rfl))))).1, h.next_next_mem v hvV⟩
  have hne : C.next (C.next v) ≠ C.flip v := fun e => hB v <| by
    have h2 : C.SameRegion v (C.next (C.next v)) := sameRegion_iterate_next 2 v
    rwa [e] at h2
  have hWeq : W = {v, C.flip v, C.next (C.next v), C.flip (C.next (C.next v))} := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hv, hw, hv₂, hWflip _ hv₂]
    · have e₁ : v ≠ C.flip v := (C.flip_ne v).symm
      have e₂ : v ≠ C.next (C.next v) := (h.next_next_ne v hvV).symm
      have e₃ : v ≠ C.flip (C.next (C.next v)) := fun e => hne (by
        conv_rhs => rw [e, C.flip_flip])
      have e₄ : C.flip v ≠ C.flip (C.next (C.next v)) := fun e => e₂ (C.flip.injective e)
      have e₅ : C.next (C.next v) ≠ C.flip (C.next (C.next v)) := (C.flip_ne _).symm
      rw [show ({v, C.flip v, C.next (C.next v), C.flip (C.next (C.next v))} :
        Finset (Fin C.size)).card = 4 from by simp [-next_apply, e₁, e₂, e₃, hne.symm, e₄, e₅]]
      omega
  have hcover : ∀ x ∈ N, ∃ a ∈ sideDarts v, AtTail x a := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := htail x hx
    rw [hWeq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    suffices ∃ a ∈ sideDarts v, AtTail u a from
      this.imp fun a ha => ⟨ha.1, (atTail_iff_of_atTail hux a).2 ha.2⟩
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨_, mem_sideDarts.2 (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨_, mem_sideDarts.2 (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
    · exact ⟨_, mem_sideDarts.2 (Or.inr (Or.inr (Or.inl rfl))), Or.inl rfl⟩
    · exact ⟨_, mem_sideDarts.2 (Or.inr (Or.inr (Or.inr rfl))), Or.inr (Or.inl rfl)⟩
  have h1 := h.rot_mem_of_uncrossed hB hX hs hcr hN hleg hvV hvN hA hcover
  have hv₂' := hWmem.1 hv₂
  have hperm : ∀ a, a ∈ sideDarts (C.next (C.next v)) ↔ a ∈ sideDarts v := fun a => by
    simp only [mem_sideDarts, h.rim v hvV]
    tauto
  have h3 := h.rot_mem_of_uncrossed hB hX hs hcr hN hleg hv₂'.2 hv₂'.1
    (fun a ha => hA a ((hperm a).1 ha))
    (fun x hx => (hcover x hx).imp fun a ha => ⟨(hperm a).2 ha.1, ha.2⟩)
  have hother := fun u => h.rot_next_mem hX hs hcr (u := u)
  refine ⟨v, hvV, fun a ha => ⟨(hA a ha).1, (hA a ha).2, ?_⟩, hcover⟩
  rcases mem_sideDarts.1 ha with rfl | rfl | rfl | rfl
  exacts [h1, hother v hvV h1, h3, hother _ hv₂'.2 h3]

/-- When that side is a lake the side of the curve is a prism over it. -/
theorem isPrismSide_of_lake (hsep : C.HasSeparateCaps) (hN : C.IsCurveSide X N)
    (hsub : N ⊆ cellDarts d)
    (hleg : (legDarts X N).card = 4) (h12 : N.card = 12) :
    IsPrismSide X N ∨ ∃ v ∈ V, C.kind v = .glued ∧
      (∀ a ∈ sideDarts v, a ∈ N ∧ a ∉ X ∧ C.rot a ∈ X) ∧
        ∀ x ∈ N, ∃ a ∈ sideDarts v, AtTail x a := by
  obtain ⟨v, hv, hA, hcov⟩ := h.exists_uncrossed_side hB hX hs hcr hN hsub hleg h12
  rcases hk : C.kind v with _ | _ | _
  · exact Or.inr ⟨v, hv, hk, hA, hcov⟩
  · refine Or.inl ⟨v, (hA v (mem_sideDarts.2 (Or.inl rfl))).1, hk, ?_, fun x hx => ?_⟩
    · rintro ⟨y, hy, hvy⟩
      exact (hA y (h.mem_sideDarts_of_sameRegion hv hvy)).2.1 hy
    · obtain ⟨a, ha, hxa⟩ := hcov x hx
      exact ⟨a, hxa, sameRegion_of_mem_sideDarts ha, (hA a ha).2.2⟩
  · -- a cap does not meet an end along an edge
    have hend : C.kind (C.flip (C.next v)) = .lake := by
      rw [next_apply, ← kind_rot]
      exact h.kind_end_dart (by rw [C.rot_rot_rot]; exact h.flip_mem v hv)
    have hm := hsep _ hend
    rw [boundaryMate_eq_flip (fun e => by rw [hend] at e; cases e)
      (by rw [C.flip_flip, next_apply, C.kind_next, hk]; decide),
      C.flip_flip, next_apply, C.kind_next, hk] at hm
    cases hm

omit hB hs hcr in
/-- A glued uncrossed side whose verticals reach lakes has the only glued darts of the side of the
curve, and the crossed edges there lead to no glued region. -/
theorem kind_of_glued {v : Fin C.size} (hv : v ∈ V) (hk : C.kind v = .glued)
    (hnb : ∀ u ∈ N, u ∈ V → ¬ C.IsBridge u)
    (hA : ∀ a ∈ sideDarts v, a ∈ N ∧ a ∉ X ∧ C.rot a ∈ X)
    (hcov : ∀ x ∈ N, ∃ a ∈ sideDarts v, AtTail x a) :
    (∀ x ∈ N, C.kind x = .glued → x ∈ sideDarts v) ∧
      ∀ x ∈ N, x ∈ X → C.kind (C.flip x) ≠ .glued := by
  have hflip : ∀ u ∈ V, u ∈ sideDarts v → C.kind (C.flip u) ≠ .glued := fun u hu hua hku =>
    hnb u (hA u hua).1 hu
      ⟨(C.kind_eq_of_sameRegion (sameRegion_of_mem_sideDarts hua)).trans hk, hku⟩
  have hkinds : ∀ a ∈ sideDarts v, C.kind (C.rot a) ≠ .glued ∧ C.kind (C.rot (C.rot a)) ≠ .glued ∧
      C.rot (C.rot a) ∉ X := by
    have hpair : ∀ u ∈ V, u ∈ sideDarts v → C.next u ∈ sideDarts v →
        C.next (C.next (C.next u)) ∈ sideDarts v → ∀ a, a = u ∨ a = C.next u →
          C.kind (C.rot a) ≠ .glued ∧ C.kind (C.rot (C.rot a)) ≠ .glued ∧
            C.rot (C.rot a) ∉ X := by
      intro u hu hua _ hu3 a ha
      have hend : ∀ w ∈ V, C.kind (C.rot (C.rot w)) = .lake := fun w hw => by
        exact h.kind_end_dart (by rwa [C.rot_rot_rot])
      rcases ha with ha | ha <;> subst ha
      · refine ⟨by rw [kind_rot]; exact hflip _ hu hua, by simp [hend _ hu], fun hr => ?_⟩
        have := hX.flip_mem _ hr
        rw [h.flip_rot_rot_eq hu] at this
        exact (hA _ hu3).2.1 this
      · rw [next_apply, C.rot_rot_rot]
        refine ⟨by simp [hend _ (h.flip_mem u hu)], hflip u hu hua, fun hr => ?_⟩
        exact (hA u hua).2.1 (C.flip_flip u ▸ hX.flip_mem _ hr)
    intro a ha
    have hrim := h.rim v hv
    rcases mem_sideDarts.1 ha with e | e | e | e
    · exact hpair v hv (mem_sideDarts.2 (Or.inl rfl)) (mem_sideDarts.2 (Or.inr (Or.inl rfl)))
        (mem_sideDarts.2 (Or.inr (Or.inr (Or.inr rfl)))) a (Or.inl e)
    · exact hpair v hv (mem_sideDarts.2 (Or.inl rfl)) (mem_sideDarts.2 (Or.inr (Or.inl rfl)))
        (mem_sideDarts.2 (Or.inr (Or.inr (Or.inr rfl)))) a (Or.inr e)
    · exact hpair _ (h.next_next_mem v hv) (mem_sideDarts.2 (Or.inr (Or.inr (Or.inl rfl))))
        (mem_sideDarts.2 (Or.inr (Or.inr (Or.inr rfl))))
        (mem_sideDarts.2 (Or.inr (Or.inl (by rw [hrim])))) a (Or.inl e)
    · exact hpair _ (h.next_next_mem v hv) (mem_sideDarts.2 (Or.inr (Or.inr (Or.inl rfl))))
        (mem_sideDarts.2 (Or.inr (Or.inr (Or.inr rfl))))
        (mem_sideDarts.2 (Or.inr (Or.inl (by rw [hrim])))) a (Or.inr e)
  refine ⟨fun x hx hxk => ?_, fun x hx hxX => ?_⟩ <;> obtain ⟨a, ha, hxa⟩ := hcov x hx <;>
    obtain ⟨k₁, k₂, k₃⟩ := hkinds a ha <;>
    rcases (atTail_iff_of_atTail hxa x).2 (Or.inl rfl) with rfl | rfl | rfl
  · exact ha
  · exact absurd hxk k₁
  · exact absurd hxk k₂
  · exact absurd hxX (hA _ ha).2.1
  · rw [← kind_rot]
    exact k₂
  · exact absurd hxX k₃

end IsPrism

namespace IsPrism

/-- Two glued sides of a prism have eight darts. -/
theorem eight_le_card_glued (hd : IsPrism d V) {v w : Fin C.size} (hv : v ∈ V) (hw : w ∈ V)
    (hvd : v ∈ cellDarts d) (hwd : w ∈ cellDarts d) (hvk : C.kind v = .glued)
    (hwk : C.kind w = .glued) (hdis : Disjoint (sideDarts v) (sideDarts w)) :
    8 ≤ ({x ∈ cellDarts d | C.kind x = .glued} : Finset (Fin C.size)).card := by
  have hsub : ∀ {a}, a ∈ cellDarts d → C.kind a = .glued →
      sideDarts a ⊆ ({x ∈ cellDarts d | C.kind x = .glued} : Finset _) := fun {a} had hak y hy =>
    Finset.mem_filter.2 ⟨PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
      (PatternedComplex.mem_cellDarts.1 had)
      (cellSetoid_of_sameRegion (sameRegion_of_mem_sideDarts hy))),
      (C.kind_eq_of_sameRegion (sameRegion_of_mem_sideDarts hy)).trans hak⟩
  refine le_trans ?_ (Finset.card_le_card (Finset.union_subset (hsub hvd hvk) (hsub hwd hwk)))
  rw [Finset.card_union_of_disjoint hdis, hd.card_sideDarts hv, hd.card_sideDarts hw]

/-- A bridge and a glued side without bridge away from it need seven verticals. -/
theorem twentyfour_lt_weight_of_bridge (hd : IsPrism d V) (hB : C.IsBridgeless) {x v : Fin C.size}
    (hxd : x ∈ cellDarts d) (hxV : x ∈ V) (hxb : C.IsBridge x) (hv : v ∈ V)
    (hvk : C.kind v = .glued) (hvd : v ∈ cellDarts d) (hxv : x ∉ sideDarts v)
    (hvb : ∀ a ∈ sideDarts v, a ∈ V → ¬ C.IsBridge a) :
    24 < weight (cellDarts d) := by
  have hmem : ∀ {a y}, a ∈ cellDarts d → C.SameRegion a y → y ∈ cellDarts d := fun had hy =>
    PatternedComplex.mem_cellDarts.2 (Setoid.trans' _ (PatternedComplex.mem_cellDarts.1 had)
      (cellSetoid_of_sameRegion hy))
  set w := C.next (C.next v) with hwdef
  set z := C.next (C.next x) with hzdef
  have hsv : C.SameRegion v w := sameRegion_iterate_next 2 v
  have hsx : C.SameRegion x z := sameRegion_iterate_next 2 x
  have hW : ∀ {a}, a ∈ ({v, w} : Finset (Fin C.size)) →
      a ∈ cellDarts d ∧ a ∈ V ∧ a ∈ sideDarts v ∧ C.kind (C.flip a) ≠ .glued := by
    intro a ha
    have h : a = v ∨ a = w := by simpa using ha
    have hs : a ∈ sideDarts v :=
      mem_sideDarts.2 (h.elim Or.inl fun e => Or.inr (Or.inr (Or.inl e)))
    have haV : a ∈ V := h.elim (fun e => e ▸ hv) fun e => e ▸ hd.next_next_mem v hv
    exact ⟨hmem hvd (sameRegion_of_mem_sideDarts hs), haV, hs, fun hk => hvb a hs haV
      ⟨(C.kind_eq_of_sameRegion (sameRegion_of_mem_sideDarts hs)).trans hvk, hk⟩⟩
  have h4 : (({v, w} : Finset (Fin C.size)) ∪ ({v, w} : Finset _).image C.flip).card = 4 := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ C.flip.injective,
      Finset.card_pair (hd.next_next_ne v hv).symm]
    refine Finset.disjoint_left.2 fun a ha hf => ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hf
    exact (hW hb).2.2.2
      ((C.kind_eq_of_sameRegion (sameRegion_of_mem_sideDarts (hW ha).2.2.1)).trans hvk)
  have h3 : ({x, C.flip x, z} : Finset (Fin C.size)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, (C.flip_ne x).symm, (hd.next_next_ne x hxV).symm,
      fun e => hB x (e.symm ▸ hsx), rfl⟩
  have hzk : C.kind z = .glued := (C.kind_eq_of_sameRegion hsx).trans hxb.1
  have hdis : Disjoint ({x, C.flip x, z} : Finset (Fin C.size))
      (({v, w} : Finset (Fin C.size)) ∪ ({v, w} : Finset _).image C.flip) := by
    refine Finset.disjoint_left.2 fun a ha ha' => ?_
    have hA : a = x ∨ a = C.flip x ∨ a = z := by simpa using ha
    have hak : C.kind a = .glued := by
      rcases hA with rfl | rfl | rfl
      exacts [hxb.1, hxb.2, hzk]
    rcases Finset.mem_union.1 ha' with hW' | hW'
    · obtain ⟨-, -, hs, hf⟩ := hW hW'
      rcases hA with rfl | rfl | rfl
      · exact hf hxb.2
      · exact hf (by rw [C.flip_flip]; exact hxb.1)
      · exact hxv (hd.mem_sideDarts_of_sameRegion hv
          ((sameRegion_of_mem_sideDarts hs).trans hsx.symm))
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hW'
      exact (hW hb).2.2.2 hak
  have h7 : 7 ≤ ({y ∈ cellDarts d | y ∈ V} : Finset (Fin C.size)).card := by
    refine le_trans ?_ (Finset.card_le_card
      (s := ({x, C.flip x, z} : Finset (Fin C.size)) ∪
        (({v, w} : Finset (Fin C.size)) ∪ ({v, w} : Finset _).image C.flip)) fun a ha => ?_)
    · rw [Finset.card_union_of_disjoint hdis, h3, h4]
    refine Finset.mem_filter.2 ?_
    rcases Finset.mem_union.1 ha with h | h
    · have h : a = x ∨ a = C.flip x ∨ a = z := by simpa using h
      rcases h with rfl | rfl | rfl
      exacts [⟨hxd, hxV⟩, ⟨flip_mem_cellDarts hxd, hd.flip_mem _ hxV⟩,
        ⟨hmem hxd hsx, hd.next_next_mem x hxV⟩]
    · rcases Finset.mem_union.1 h with h | h
      · exact ⟨(hW h).1, (hW h).2.1⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
        exact ⟨flip_mem_cellDarts (hW hb).1, hd.flip_mem _ (hW hb).2.1⟩
  have hV8 : 3 * ({y ∈ cellDarts d | y ∈ V} : Finset _).card = (cellDarts d).card := by
    refine (hd.card_eq_three_mul (X := ∅) ⟨fun y hy => ?_, fun y hy => ?_⟩ subset_rfl).symm
    · exact PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
        (PatternedComplex.mem_cellDarts.1 hy) (circleSetoid_left C.rot C.flip y))
    · simp [flip_mem_cellDarts hy]
  have h2 := Finset.card_le_card (s := ({x, C.flip x} : Finset (Fin C.size)))
    (t := bridgeDarts (cellDarts d)) fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Finset.mem_filter.2 ⟨hxd, hxb⟩
      · rw [Finset.mem_singleton.1 hy]
        exact Finset.mem_filter.2 ⟨flip_mem_cellDarts hxd, hxb.2,
          by rw [C.flip_flip]; exact hxb.1⟩
  rw [Finset.card_pair (C.flip_ne x).symm] at h2
  simp only [weight]
  omega

end IsPrism

end NormalSurfaces.Knottedness.PatternedComplex
