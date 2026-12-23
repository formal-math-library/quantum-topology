/-
A Jordan cell with a crosscut is parametrised by a rectangle, with prescribed maps of two opposite
edges and of the axis.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies

/-!
# Rectangles in Jordan cells with a crosscut

Let `A` be a crosscut of a Jordan curve `J = J₁ ∪ J₂` between the points `a` and `b`, and let
`ℓ` and `r` be disjoint arcs of `J` through `a` and through `b`, parametrised by `[-1, 1]` with
`ℓ 0 = a` and `r 0 = b`, whose halves over `[0, 1]` lie on `J₁` and whose halves over `[-1, 0]`
lie on `J₂`. Then the closed cell of `J` is the image of the rectangle `[0, 1] × [-1, 1]` under
a continuous injective map which is `ℓ` on the left edge, `r` on the right edge and a given
parametrisation of the crosscut on the axis (`Jordan.IsCut.exists_rectangle_param`).

The crosscut divides the cell into two cells. The boundary of each consists of four arcs: the
crosscut, the halves of `ℓ` and of `r`, and the piece of `J₁` or `J₂` between their ends
(`Jordan.IsArc.exists_middle`). By the Schoenflies theorem each of the two cells is the image of
a square with these four arcs as the images of its sides (`Jordan.exists_param_unitSquare`), and
the two squares are glued along the axis.
-/

open Set

namespace Jordan

section Arc

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A path that is injective on the unit interval, runs in an arc and starts at the first end
point of the arc, runs along an initial piece of the arc. -/
theorem exists_image_eq_image_Icc {β ℓ : ℝ → X} (hβ : ContinuousOn β (Icc 0 1))
    (hβi : InjOn β (Icc 0 1)) (hℓ : ContinuousOn ℓ (Icc 0 1)) (hℓi : InjOn ℓ (Icc 0 1))
    (hsub : ℓ '' Icc 0 1 ⊆ β '' Icc 0 1) (h0 : ℓ 0 = β 0) :
    ∃ s ∈ Ioc (0 : ℝ) 1, β s = ℓ 1 ∧ ℓ '' Icc 0 1 = β '' Icc 0 s := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinv : ContinuousOn (Function.invFunOn β (Icc 0 1)) (β '' Icc 0 1) :=
    continuousOn_invFunOn isCompact_Icc hβ hβi
  have hleft : LeftInvOn (Function.invFunOn β (Icc 0 1)) β (Icc 0 1) := hβi.leftInvOn_invFunOn
  have hmem : ∀ y ∈ Icc (0 : ℝ) 1, Function.invFunOn β (Icc 0 1) (ℓ y) ∈ Icc (0 : ℝ) 1 :=
    fun y hy => Function.invFunOn_mem (hsub (mem_image_of_mem ℓ hy))
  have hβφ : ∀ y ∈ Icc (0 : ℝ) 1, β (Function.invFunOn β (Icc 0 1) (ℓ y)) = ℓ y :=
    fun y hy => Function.invFunOn_eq (hsub (mem_image_of_mem ℓ hy))
  have hφc : ContinuousOn (fun y => Function.invFunOn β (Icc 0 1) (ℓ y)) (Icc 0 1) :=
    hinv.comp hℓ fun y hy => hsub (mem_image_of_mem ℓ hy)
  have hφi : InjOn (fun y => Function.invFunOn β (Icc 0 1) (ℓ y)) (Icc 0 1) :=
    fun y hy y' hy' h => hℓi hy hy' (by rw [← hβφ y hy, ← hβφ y' hy']; exact congrArg β h)
  have hφ0 : Function.invFunOn β (Icc 0 1) (ℓ 0) = 0 := by
    rw [h0]
    exact hleft h01
  have hmono : StrictMonoOn (fun y => Function.invFunOn β (Icc 0 1) (ℓ y)) (Icc 0 1) := by
    rcases hφc.strictMonoOn_of_injOn_Icc' zero_le_one hφi with h | h
    · exact h
    · exfalso
      have h1 := h h01 h11 zero_lt_one
      simp only [hφ0] at h1
      linarith [(hmem 1 h11).1]
  refine ⟨Function.invFunOn β (Icc 0 1) (ℓ 1), ⟨?_, (hmem 1 h11).2⟩, hβφ 1 h11, ?_⟩
  · have h1 := hmono h01 h11 zero_lt_one
    simpa only [hφ0] using h1
  · have himg : (fun y => Function.invFunOn β (Icc 0 1) (ℓ y)) '' Icc 0 1 =
        Icc 0 (Function.invFunOn β (Icc 0 1) (ℓ 1)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact ⟨(hmem y hy).1, hmono.monotoneOn hy h11 hy.2⟩
      · have h1 := intermediate_value_Icc zero_le_one hφc
        simpa only [hφ0] using h1
    rw [← himg, image_image]
    exact image_congr fun y hy => (hβφ y hy).symm

/-- **The middle piece of an arc.** Between a path along an arc from its first end point and a
disjoint path along the arc from its second end point, the rest of the arc is the image of a
path from the end of the first path to the end of the second, which meets the two paths in these
ends only. -/
theorem IsArc.exists_middle {A : Set X} {a b : X} (hA : IsArc A a b) {ℓ r : ℝ → X}
    (hℓ : ContinuousOn ℓ (Icc 0 1)) (hℓi : InjOn ℓ (Icc 0 1)) (hℓA : ℓ '' Icc 0 1 ⊆ A)
    (hℓ0 : ℓ 0 = a) (hr : ContinuousOn r (Icc 0 1)) (hri : InjOn r (Icc 0 1))
    (hrA : r '' Icc 0 1 ⊆ A) (hr0 : r 0 = b) (hd : Disjoint (ℓ '' Icc 0 1) (r '' Icc 0 1)) :
    ∃ t : ℝ → X, ContinuousOn t (Icc 0 1) ∧ InjOn t (Icc 0 1) ∧ t 0 = ℓ 1 ∧ t 1 = r 1 ∧
      ℓ '' Icc 0 1 ∪ t '' Icc 0 1 ∪ r '' Icc 0 1 = A ∧
      t '' Icc 0 1 ∩ ℓ '' Icc 0 1 = {t 0} ∧ t '' Icc 0 1 ∩ r '' Icc 0 1 = {t 1} := by
  obtain ⟨β, hβ, hβi, rfl, rfl, rfl⟩ := hA
  obtain ⟨s₁, hs₁, hβs₁, himg₁⟩ := exists_image_eq_image_Icc hβ hβi hℓ hℓi hℓA hℓ0
  -- the reversed arc
  have hrev : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hβ' : ContinuousOn (fun t => β (1 - t)) (Icc 0 1) := hβ.comp (by fun_prop) hrev
  have hβ'i : InjOn (fun t => β (1 - t)) (Icc 0 1) := fun s hs t ht h => by
    have := hβi (hrev hs) (hrev ht) h
    linarith
  have himg' : (fun t => β (1 - t)) '' Icc 0 1 = β '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hrev ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hrev ht, by simp⟩
  obtain ⟨u, hu, hβu, himg₂⟩ := exists_image_eq_image_Icc hβ' hβ'i hr hri
    (by rw [himg']; exact hrA) (by simpa using hr0)
  have himg₂' : r '' Icc 0 1 = β '' Icc (1 - u) 1 := by
    rw [himg₂]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
  have hlt : s₁ < 1 - u := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : β (1 - u) ∈ ℓ '' Icc 0 1 := by
      rw [himg₁]
      exact mem_image_of_mem β ⟨by linarith [hu.2], hle⟩
    have h2 : β (1 - u) ∈ r '' Icc 0 1 := by
      rw [himg₂']
      exact mem_image_of_mem β ⟨le_rfl, by linarith [hu.1]⟩
    exact hd.le_bot ⟨h1, h2⟩
  have hsub : Icc s₁ (1 - u) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hs₁.1.le (by linarith [hu.1])
  have himgt : (fun x : ℝ => β ((1 - u - s₁) * x + s₁)) '' Icc 0 1 = β '' Icc s₁ (1 - u) := by
    have h1 := image_affine_Icc' (sub_pos.2 hlt) s₁ 0 1
    rw [← image_image β (fun x : ℝ => (1 - u - s₁) * x + s₁), h1]
    congr 2 <;> ring
  have hmaps : MapsTo (fun x : ℝ => (1 - u - s₁) * x + s₁) (Icc 0 1) (Icc s₁ (1 - u)) := by
    intro x hx
    have h1 : 0 ≤ (1 - u - s₁) * x := mul_nonneg (sub_pos.2 hlt).le hx.1
    have h2 : (1 - u - s₁) * x ≤ (1 - u - s₁) * 1 :=
      mul_le_mul_of_nonneg_left hx.2 (sub_pos.2 hlt).le
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun x => β ((1 - u - s₁) * x + s₁), (hβ.mono hsub).comp (by fun_prop) hmaps, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 := hβi (hsub (hmaps hx)) (hsub (hmaps hy)) hxy
    have h2 : (1 - u - s₁) * x = (1 - u - s₁) * y := by linarith
    exact mul_left_cancel₀ (sub_pos.2 hlt).ne' h2
  · simp only [mul_zero, zero_add]
    exact hβs₁
  · simp only [mul_one]
    rw [← hβu]
    congr 1
    ring
  · rw [himgt, himg₁, himg₂', ← image_union, ← image_union,
      Icc_union_Icc_eq_Icc hs₁.1.le hlt.le,
      Icc_union_Icc_eq_Icc (by linarith [hu.2]) (by linarith [hu.1])]
  · rw [himgt, himg₁, ← hβi.image_inter hsub (Icc_subset_Icc le_rfl hs₁.2), inter_comm,
      Icc_inter_Icc_eq_singleton hs₁.1.le hlt.le, image_singleton]
    simp
  · rw [himgt, himg₂', ← hβi.image_inter hsub (Icc_subset_Icc (by linarith [hu.2]) le_rfl),
      Icc_inter_Icc_eq_singleton hlt.le (by linarith [hu.1]), image_singleton]
    simp only [mul_one]
    congr 2
    ring

end Arc

/-- A closed Jordan domain whose boundary is made of four arcs, parametrised by the unit
interval like the four sides of the unit square, is the image of the unit square under a map
that is continuous and injective on the square and is the given parametrisation on each
side. -/
theorem exists_param_unitSquare {b l r t : ℝ → ℂ} (hb : ContinuousOn b (Icc 0 1))
    (hl : ContinuousOn l (Icc 0 1)) (hr : ContinuousOn r (Icc 0 1)) (ht : ContinuousOn t (Icc 0 1))
    (hbi : InjOn b (Icc 0 1)) (hli : InjOn l (Icc 0 1)) (hri : InjOn r (Icc 0 1))
    (hti : InjOn t (Icc 0 1)) (h00 : b 0 = l 0) (h10 : b 1 = r 0) (h01 : t 0 = l 1)
    (h11 : t 1 = r 1) (hbt : Disjoint (b '' Icc 0 1) (t '' Icc 0 1))
    (hlr : Disjoint (l '' Icc 0 1) (r '' Icc 0 1))
    (hbl : b '' Icc 0 1 ∩ l '' Icc 0 1 = {b 0}) (hbr : b '' Icc 0 1 ∩ r '' Icc 0 1 = {b 1})
    (htl : t '' Icc 0 1 ∩ l '' Icc 0 1 = {t 0}) (htr : t '' Icc 0 1 ∩ r '' Icc 0 1 = {t 1})
    {Γ : Set ℂ} (hΓ : Γ = b '' Icc 0 1 ∪ l '' Icc 0 1 ∪ r '' Icc 0 1 ∪ t '' Icc 0 1) :
    ∃ G : ℂ → ℂ, ContinuousOn G unitSquare ∧ InjOn G unitSquare ∧ G '' unitSquare = cell Γ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, G ⟨x, 0⟩ = b x) ∧ (∀ y ∈ Icc (0 : ℝ) 1, G ⟨0, y⟩ = l y) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, G ⟨1, y⟩ = r y) ∧ ∀ x ∈ Icc (0 : ℝ) 1, G ⟨x, 1⟩ = t x := by
  obtain ⟨γQ, hγQ, hinjQ, hrQ⟩ := isJordanCurve_frontier_unitSquare
  have hmemQ : ∀ ζ, γQ ζ ∈ frontier unitSquare := fun ζ => hrQ ▸ mem_range_self ζ
  have hc : Continuous (squareGlue b l r t ∘ γQ) :=
    (continuousOn_squareGlue hb hl hr ht h00 h10 h01 h11).comp_continuous hγQ hmemQ
  have hi : Function.Injective (squareGlue b l r t ∘ γQ) := fun ζ ζ' h =>
    hinjQ (injOn_squareGlue hbi hli hri hti h00 h10 h01 h11 hbt hlr hbl hbr htl htr (hmemQ ζ)
      (hmemQ ζ') h)
  have hrange : range (squareGlue b l r t ∘ γQ) = Γ := by
    rw [range_comp, hrQ, image_squareGlue h00 h10 h01 h11, hΓ]
  obtain ⟨G, hGc, hGi, hGim, hGb⟩ := schoenflies hγQ hinjQ hc hi
  rw [hrange] at hGim
  have hcell : cell (range γQ) = unitSquare := by
    rw [hrQ]
    exact inside_union_frontier_unitSquare
  rw [hcell] at hGc hGi hGim
  have hfr : ∀ w ∈ frontier unitSquare, G w = squareGlue b l r t w := by
    intro w hw
    rw [← hrQ] at hw
    obtain ⟨ζ, rfl⟩ := hw
    exact hGb ζ
  have hmem : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (y = 0 ∨ x = 0 ∨ x = 1 ∨ y = 1) → (⟨x, y⟩ : ℂ) ∈ frontier unitSquare := by
    intro x y hx hy h
    rw [frontier_unitSquare]
    exact ⟨⟨hx.1, hx.2, hy.1, hy.2⟩, h⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨G, hGc, hGi, hGim, fun x hx => ?_, fun y hy => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [hfr _ (hmem x 0 hx h0 (Or.inl rfl))]
    exact squareGlue_bottom x
  · rw [hfr _ (hmem 0 y h0 hy (Or.inr (Or.inl rfl)))]
    exact squareGlue_left h00 y
  · rw [hfr _ (hmem 1 y h1 hy (Or.inr (Or.inr (Or.inl rfl))))]
    exact squareGlue_right h10 y
  · rw [hfr _ (hmem x 1 hx h1 (Or.inr (Or.inr (Or.inr rfl))))]
    exact squareGlue_top h01 h11 x

variable {J J₁ J₂ A : Set ℂ} {a b : ℂ}

/-- One of the two cells of a crosscut is the image of the unit square under a continuous
injective map which is a given parametrisation of the crosscut on the bottom side and, on the
left and on the right side, given paths along the arc of the curve from the two ends of the
crosscut. -/
theorem IsCut.exists_param_left (h : IsCut J J₁ J₂ A a b) {ℓ r α : ℝ → ℂ}
    (hℓ : ContinuousOn ℓ (Icc 0 1)) (hℓi : InjOn ℓ (Icc 0 1)) (hℓ₁ : ℓ '' Icc 0 1 ⊆ J₁)
    (hℓ0 : ℓ 0 = a) (hr : ContinuousOn r (Icc 0 1)) (hri : InjOn r (Icc 0 1))
    (hr₁ : r '' Icc 0 1 ⊆ J₁) (hr0 : r 0 = b) (hd : Disjoint (ℓ '' Icc 0 1) (r '' Icc 0 1))
    (hα : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1)) (hαA : α '' Icc 0 1 = A)
    (hα0 : α 0 = a) (hα1 : α 1 = b) :
    ∃ G : ℂ → ℂ, ContinuousOn G unitSquare ∧ InjOn G unitSquare ∧
      G '' unitSquare = cell (J₁ ∪ A) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G ⟨x, 0⟩ = α x) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, G ⟨0, y⟩ = ℓ y) ∧ ∀ y ∈ Icc (0 : ℝ) 1, G ⟨1, y⟩ = r y := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨t, htc, hti, ht0, ht1, hJ₁, htℓ, htr⟩ :=
    h.left.exists_middle hℓ hℓi hℓ₁ hℓ0 hr hri hr₁ hr0 hd
  -- the crosscut meets the arc in its two ends
  have hend : ∀ x ∈ α '' Icc 0 1, x ∈ J₁ → x = a ∨ x = b := by
    intro x hx hx₁
    rw [hαA] at hx
    have hx' : x ∈ ({a, b} : Set ℂ) := by
      rw [← h.left_inter_arc]
      exact ⟨hx₁, hx⟩
    exact hx'
  have haℓ : a ∈ ℓ '' Icc 0 1 := ⟨0, h0, hℓ0⟩
  have hbr : b ∈ r '' Icc 0 1 := ⟨0, h0, hr0⟩
  have hat : a ∉ t '' Icc 0 1 := by
    intro hmem
    have h2 : a ∈ ({t 0} : Set ℂ) := htℓ ▸ (⟨hmem, haℓ⟩ : a ∈ t '' Icc 0 1 ∩ ℓ '' Icc 0 1)
    rw [mem_singleton_iff, ht0, ← hℓ0] at h2
    exact zero_ne_one (hℓi h0 h1 h2)
  have hbt : b ∉ t '' Icc 0 1 := by
    intro hmem
    have h2 : b ∈ ({t 1} : Set ℂ) := htr ▸ (⟨hmem, hbr⟩ : b ∈ t '' Icc 0 1 ∩ r '' Icc 0 1)
    rw [mem_singleton_iff, ht1, ← hr0] at h2
    exact zero_ne_one (hri h0 h1 h2)
  have hℓJ : ℓ '' Icc 0 1 ⊆ J₁ := hℓ₁
  have htJ : t '' Icc 0 1 ⊆ J₁ := by
    rw [← hJ₁]
    exact subset_union_right.trans subset_union_left
  -- the crosscut does not meet the top side
  have hαt : Disjoint (α '' Icc 0 1) (t '' Icc 0 1) := by
    rw [disjoint_left]
    intro x hx hxt
    rcases hend x hx (htJ hxt) with rfl | rfl
    · exact hat hxt
    · exact hbt hxt
  -- the crosscut meets the left side in `a` and the right side in `b`
  have hαℓ : α '' Icc 0 1 ∩ ℓ '' Icc 0 1 = {α 0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_image_of_mem α h0, hα0 ▸ haℓ⟩)
    rintro x ⟨hx, hxℓ⟩
    rcases hend x hx (hℓJ hxℓ) with rfl | rfl
    · exact hα0.symm
    · exact absurd hbr (disjoint_left.1 hd hxℓ)
  have hαr : α '' Icc 0 1 ∩ r '' Icc 0 1 = {α 1} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_image_of_mem α h1, hα1 ▸ hbr⟩)
    rintro x ⟨hx, hxr⟩
    rcases hend x hx (hr₁ hxr) with rfl | rfl
    · exact absurd hxr (disjoint_left.1 hd haℓ)
    · exact hα1.symm
  have hΓ : J₁ ∪ A = α '' Icc 0 1 ∪ ℓ '' Icc 0 1 ∪ r '' Icc 0 1 ∪ t '' Icc 0 1 := by
    rw [hαA, ← hJ₁]
    ext x
    simp only [mem_union]
    tauto
  obtain ⟨G, hGc, hGi, hGim, hGb, hGl, hGr, -⟩ := exists_param_unitSquare hα hℓ hr htc hαi hℓi
    hri hti (hα0.trans hℓ0.symm) (hα1.trans hr0.symm) ht0 ht1 hαt hd hαℓ hαr htℓ htr hΓ
  exact ⟨G, hGc, hGi, hGim, hGb, hGl, hGr⟩

/-- **A rectangle in a Jordan cell with a crosscut.** Let `A` be a crosscut of the Jordan curve
`J = J₁ ∪ J₂` between `a` and `b`, parametrised by `α`, and let `ℓ`, `r` be disjoint arcs of `J`
through `a` and `b`, parametrised by `[-1, 1]`, whose halves over `[0, 1]` lie on `J₁` and whose
halves over `[-1, 0]` lie on `J₂`. The closed cell of `J` is the image of the rectangle
`[0, 1] × [-1, 1]` under a continuous injective map which is `ℓ` on the left edge, `r` on the
right edge and `α` on the axis. -/
theorem IsCut.exists_rectangle_param (h : IsCut J J₁ J₂ A a b) {ℓ r α : ℝ → ℂ}
    (hℓ : ContinuousOn ℓ (Icc (-1) 1)) (hℓi : InjOn ℓ (Icc (-1) 1))
    (hℓ₁ : ℓ '' Icc 0 1 ⊆ J₁) (hℓ₂ : ℓ '' Icc (-1) 0 ⊆ J₂) (hℓ0 : ℓ 0 = a)
    (hr : ContinuousOn r (Icc (-1) 1)) (hri : InjOn r (Icc (-1) 1))
    (hr₁ : r '' Icc 0 1 ⊆ J₁) (hr₂ : r '' Icc (-1) 0 ⊆ J₂) (hr0 : r 0 = b)
    (hd : Disjoint (ℓ '' Icc (-1) 1) (r '' Icc (-1) 1))
    (hα : ContinuousOn α (Icc 0 1)) (hαi : InjOn α (Icc 0 1)) (hαA : α '' Icc 0 1 = A)
    (hα0 : α 0 = a) (hα1 : α 1 = b) :
    ∃ Ψ : ℝ × ℝ → ℂ, ContinuousOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      InjOn Ψ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      Ψ '' (Icc 0 1 ×ˢ Icc (-1) 1) = cell J ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, Ψ (0, y) = ℓ y ∧ Ψ (1, y) = r y) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Ψ (t, 0) = α t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hup : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hneg : MapsTo (fun y : ℝ => -y) (Icc 0 1) (Icc (-1) 1) := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hnegimg : ∀ f : ℝ → ℂ, (fun y => f (-y)) '' Icc 0 1 = f '' Icc (-1) 0 := by
    intro f
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simp⟩
  have hlow : Icc (-1 : ℝ) 0 ⊆ Icc (-1) 1 := Icc_subset_Icc le_rfl zero_le_one
  -- the two squares
  obtain ⟨G₁, hG₁c, hG₁i, hG₁im, hG₁b, hG₁l, hG₁r⟩ := h.exists_param_left (hℓ.mono hup)
    (hℓi.mono hup) hℓ₁ hℓ0 (hr.mono hup) (hri.mono hup) hr₁ hr0
    (hd.mono (image_mono hup) (image_mono hup)) hα hαi hαA hα0 hα1
  obtain ⟨G₂, hG₂c, hG₂i, hG₂im, hG₂b, hG₂l, hG₂r⟩ := h.symm.exists_param_left
    (ℓ := fun y => ℓ (-y)) (r := fun y => r (-y)) (hℓ.comp (by fun_prop) hneg)
    (fun y hy y' hy' e => neg_injective (hℓi (hneg hy) (hneg hy') e))
    (by rw [hnegimg]; exact hℓ₂) (by simpa using hℓ0) (hr.comp (by fun_prop) hneg)
    (fun y hy y' hy' e => neg_injective (hri (hneg hy) (hneg hy') e))
    (by rw [hnegimg]; exact hr₂) (by simpa using hr0)
    (by rw [hnegimg, hnegimg]; exact hd.mono (image_mono hlow) (image_mono hlow))
    hα hαi hαA hα0 hα1
  -- the two halves of the rectangle
  have hι₁ : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hι₂ : Continuous fun p : ℝ × ℝ => (⟨p.1, -p.2⟩ : ℂ) :=
    hι₁.comp (continuous_fst.prodMk continuous_snd.neg)
  have hm₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (⟨p.1, p.2⟩ : ℂ) ∈ unitSquare :=
    fun p hp => ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have hm₂ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0, (⟨p.1, -p.2⟩ : ℂ) ∈ unitSquare :=
    fun p hp => ⟨hp.1.1, hp.1.2, by simpa using hp.2.2, by simpa using neg_le.1 hp.2.1⟩
  have hE₁ : EqOn (fun p : ℝ × ℝ => if 0 ≤ p.2 then G₁ ⟨p.1, p.2⟩ else G₂ ⟨p.1, -p.2⟩)
      (fun p => G₁ ⟨p.1, p.2⟩) (Icc 0 1 ×ˢ Icc 0 1) := fun p hp => if_pos hp.2.1
  have hE₂ : EqOn (fun p : ℝ × ℝ => if 0 ≤ p.2 then G₁ ⟨p.1, p.2⟩ else G₂ ⟨p.1, -p.2⟩)
      (fun p => G₂ ⟨p.1, -p.2⟩) (Icc 0 1 ×ˢ Icc (-1) 0) := by
    intro p hp
    by_cases hp2 : 0 ≤ p.2
    · have e : p.2 = 0 := le_antisymm hp.2.2 hp2
      show (if 0 ≤ p.2 then G₁ ⟨p.1, p.2⟩ else G₂ ⟨p.1, -p.2⟩) = G₂ ⟨p.1, -p.2⟩
      rw [if_pos hp2, e, neg_zero, hG₁b p.1 hp.1, hG₂b p.1 hp.1]
    · simp only [if_neg hp2]
  have hcover : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 =
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∪ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0 := by
    rw [← prod_union, union_comm, Icc_union_Icc_eq_Icc (by norm_num) zero_le_one]
  have himg₁ : (fun p : ℝ × ℝ => G₁ ⟨p.1, p.2⟩) '' (Icc 0 1 ×ˢ Icc 0 1) = cell (J₁ ∪ A) := by
    rw [← hG₁im]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hm₁ p hp, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w.re, w.im), ⟨⟨hw.1, hw.2.1⟩, ⟨hw.2.2.1, hw.2.2.2⟩⟩, rfl⟩
  have himg₂ : (fun p : ℝ × ℝ => G₂ ⟨p.1, -p.2⟩) '' (Icc 0 1 ×ˢ Icc (-1) 0) =
      cell (J₂ ∪ A) := by
    rw [← hG₂im]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hm₂ p hp, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(w.re, -w.im), ⟨⟨hw.1, hw.2.1⟩, ⟨by linarith [hw.2.2.2], by linarith [hw.2.2.1]⟩⟩,
        ?_⟩
      simp
  -- a common value of the two halves is taken on the axis
  have hcross : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0,
      G₁ ⟨p.1, p.2⟩ = G₂ ⟨q.1, -q.2⟩ → p = q := by
    intro p hp q hq e
    have hv : G₁ ⟨p.1, p.2⟩ ∈ A := by
      rw [← h.cell_inter_cell, ← hG₁im, ← hG₂im]
      exact ⟨mem_image_of_mem G₁ (hm₁ p hp), e ▸ mem_image_of_mem G₂ (hm₂ q hq)⟩
    rw [← hαA] at hv
    obtain ⟨x, hx, hxv⟩ := hv
    have hx0 : (⟨x, 0⟩ : ℂ) ∈ unitSquare := ⟨hx.1, hx.2, le_rfl, zero_le_one⟩
    have e₁ : (⟨p.1, p.2⟩ : ℂ) = ⟨x, 0⟩ := hG₁i (hm₁ p hp) hx0 (by rw [hG₁b x hx, hxv])
    have e₂ : (⟨q.1, -q.2⟩ : ℂ) = ⟨x, 0⟩ := hG₂i (hm₂ q hq) hx0 (by rw [hG₂b x hx, hxv, e])
    have e₁' := Complex.mk.inj e₁
    have e₂' := Complex.mk.inj e₂
    exact Prod.ext (e₁'.1.trans e₂'.1.symm) (by linarith [e₁'.2, e₂'.2])
  refine ⟨fun p => if 0 ≤ p.2 then G₁ ⟨p.1, p.2⟩ else G₂ ⟨p.1, -p.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcover]
    exact ((hG₁c.comp hι₁.continuousOn hm₁).congr hE₁).union_of_isClosed
      ((hG₂c.comp hι₂.continuousOn hm₂).congr hE₂) (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
  · rw [hcover]
    rintro p (hp | hp) q (hq | hq) e
    · rw [hE₁ hp, hE₁ hq] at e
      have e' := Complex.mk.inj (hG₁i (hm₁ p hp) (hm₁ q hq) e)
      exact Prod.ext e'.1 e'.2
    · rw [hE₁ hp, hE₂ hq] at e
      exact hcross p hp q hq e
    · rw [hE₂ hp, hE₁ hq] at e
      exact (hcross q hq p hp e.symm).symm
    · rw [hE₂ hp, hE₂ hq] at e
      have e' := Complex.mk.inj (hG₂i (hm₂ p hp) (hm₂ q hq) e)
      exact Prod.ext e'.1 (neg_injective e'.2)
  · rw [hcover, image_union, hE₁.image_eq, hE₂.image_eq, himg₁, himg₂, h.cell_union]
  · intro y hy
    by_cases hy0 : 0 ≤ y
    · simp only [if_pos hy0]
      exact ⟨hG₁l y ⟨hy0, hy.2⟩, hG₁r y ⟨hy0, hy.2⟩⟩
    · simp only [if_neg hy0]
      have hy' : -y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.1]⟩
      have e₁ := hG₂l (-y) hy'
      have e₂ := hG₂r (-y) hy'
      simp only [neg_neg] at e₁ e₂
      exact ⟨e₁, e₂⟩
  · intro t ht
    simp only [le_refl, if_true]
    exact hG₁b t ht

end Jordan
