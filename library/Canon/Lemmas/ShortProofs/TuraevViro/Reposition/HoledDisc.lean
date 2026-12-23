/-
Isotopies of arcs in a disc with holes on the axis, drawn in the closed lower half.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.FanIsotopy
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Lens

/-!
# Arcs in a disc with holes on the axis

A space with a planar model onto the unit disc without holes centred on the axis has isotopies
fixed on the boundary which push the axis down.  So two fans from the mark `1` in the closed lower
half, with the same ends, are isotopic, and beside an arc of that half a second arc runs on the
free side, with a region between them.

## Main definitions

* `IsIsotopyFixing F G`: an isotopy which moves no point of `F`.
* `IsHoledDisc κ c r`: the planar model.

## Main results

* `IsHoledDisc.exists_isotopy_fan`: the fans.
* `IsHoledDisc.exists_lens_below`, `IsHoledDisc.exists_lens_between`: the second arc.
-/

open Set Function Metric Topology Jordan
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A continuous family of bijections from the identity which moves no point of `F`. -/
structure IsIsotopyFixing {X : Type*} [TopologicalSpace X] (F : Set X) (G : I → X → X) : Prop where
  /-- It is continuous in both variables. -/
  continuous : Continuous fun q : I × X => G q.1 q.2
  /-- Each stage is bijective. -/
  bijective : ∀ t, Bijective (G t)
  /-- It starts at the identity. -/
  zero : ∀ x, G 0 x = x
  /-- The points of `F` stay. -/
  fixed : ∀ t, ∀ x ∈ F, G t x = x

namespace IsIsotopyFixing

variable {X : Type*} [TopologicalSpace X] {F : Set X} {G H : I → X → X}

/-- One isotopy after another. -/
theorem comp (hG : IsIsotopyFixing F G) (hH : IsIsotopyFixing F H) :
    IsIsotopyFixing F fun t => G t ∘ H t where
  continuous := hG.continuous.comp (continuous_fst.prodMk hH.continuous)
  bijective t := (hG.bijective t).comp (hH.bijective t)
  zero x := by simp only [comp_apply, hH.zero, hG.zero]
  fixed t x hx := by simp only [comp_apply, hH.fixed t x hx, hG.fixed t x hx]

/-- On a compact Hausdorff space the inverses form an isotopy. -/
theorem exists_inv [CompactSpace X] [T2Space X] (hG : IsIsotopyFixing F G) :
    ∃ H, IsIsotopyFixing F H ∧ ∀ t x, H t (G t x) = x := by
  choose H hH using fun t x => (hG.bijective t).2 x
  have hleft : ∀ t x, H t (G t x) = x := fun t x => (hG.bijective t).1 (hH t (G t x))
  let e : I × X ≃ I × X := ⟨fun q => (q.1, G q.1 q.2), fun q => (q.1, H q.1 q.2),
    fun q => by simp [hleft], fun q => by simp [hH]⟩
  have hc : Continuous e := continuous_fst.prodMk hG.continuous
  exact ⟨H, ⟨continuous_snd.comp (Continuous.homeoOfEquivCompactToT2 hc).symm.continuous,
    fun t => ⟨LeftInverse.injective (g := G t) (hH t), fun x => ⟨G t x, hleft t x⟩⟩,
    fun x => (hG.bijective 0).1 ((hH 0 x).trans (hG.zero x).symm),
    fun t x hx => (hG.bijective t).1 ((hH t x).trans (hG.fixed t x hx).symm)⟩, hleft⟩

/-- An isotopy carried by a homeomorphism. -/
theorem conj {Y : Type*} [TopologicalSpace Y] (hG : IsIsotopyFixing F G) (e : X ≃ₜ Y) :
    IsIsotopyFixing (e '' F) fun t y => e (G t (e.symm y)) where
  continuous := e.continuous.comp
    (hG.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  bijective t := e.bijective.comp ((hG.bijective t).comp e.symm.bijective)
  zero y := by simp only [hG.zero, e.apply_symm_apply]
  fixed t := forall_mem_image.2 fun x hx => by simp only [e.symm_apply_apply, hG.fixed t x hx]

end IsIsotopyFixing

variable {X : Type*} [TopologicalSpace X] {k : ℕ} {c r : Fin k → ℝ} {κ : X → ℂ}

/-- The open unit disc without the closed holes. -/
def holedDisc (c r : Fin k → ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ ∀ i, r i < ‖z - c i‖}

/-- `κ` maps the space onto the closed disc without the open holes, one to one. -/
structure IsHoledDisc (κ : X → ℂ) (c r : Fin k → ℝ) : Prop where
  /-- The model is continuous. -/
  continuous : Continuous κ
  /-- It is injective. -/
  injective : Injective κ
  /-- The holes lie in the disc. -/
  inside : ∀ i, 0 < r i ∧ |c i| + r i < 1
  /-- The holes are apart. -/
  apart : ∀ i j, i ≠ j → r i + r j ≤ |c i - c j|
  /-- The image. -/
  range_eq : range κ = {z : ℂ | ‖z‖ ≤ 1 ∧ ∀ i, r i ≤ ‖z - c i‖}

/-- The points of the space on the circles of the disc. -/
def rimPoints (κ : X → ℂ) (c r : Fin k → ℝ) : Set X :=
  {x | κ x ∉ holedDisc c r}

/-- `α` runs from `o` to `x` through the closed lower half, off the circles in between. -/
structure IsLowerArc (κ : X → ℂ) (c r : Fin k → ℝ) (o x : X) (α : ℝ → X) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn α (Icc 0 1)
  /-- It is simple. -/
  injOn : InjOn α (Icc 0 1)
  /-- It starts at `o`. -/
  left : α 0 = o
  /-- It ends at `x`. -/
  right : α 1 = x
  /-- It is off the circles in between, and not above the axis. -/
  inner : ∀ t ∈ Ioo (0 : ℝ) 1, α t ∉ rimPoints κ c r ∧ (κ (α t)).im ≤ 0

omit [TopologicalSpace X] in
/-- The mark `1` lies on the outer circle. -/
theorem mem_rimPoints_of_eq_one {o : X} (ho : κ o = 1) : o ∈ rimPoints κ c r := fun hm => by
  simpa [ho] using hm.1

namespace IsHoledDisc

variable [CompactSpace X] (h : IsHoledDisc κ c r)
include h

omit [CompactSpace X] in
theorem holedDisc_subset_range : holedDisc c r ⊆ range κ := fun z hz => by
  rw [h.range_eq]
  exact ⟨hz.1.le, fun i => (hz.2 i).le⟩

/-- An isotopy of the plane which moves only points of the open region, down in the space. -/
theorem exists_descend {Ψ : I → ℂ ≃ₜ ℂ} (hΨ : Continuous fun p : I × ℂ => Ψ p.1 p.2)
    (h0 : Ψ 0 = Homeomorph.refl ℂ) (hfix : ∀ t, ∀ z ∉ holedDisc c r, Ψ t z = z) :
    ∃ G, IsIsotopyFixing (rimPoints κ c r) G ∧ ∀ t x, κ (G t x) = Ψ t (κ x) := by
  have hmap : ∀ t, ∀ z ∈ range κ, Ψ t z ∈ range κ := fun t z hz => by
    by_cases hR : z ∈ holedDisc c r
    · exact h.holedDisc_subset_range (mapsTo_of_fix_compl (Ψ t) (hfix t) hR)
    · rwa [hfix t z hR]
  choose G hG using fun t x => hmap t (κ x) (mem_range_self x)
  have hemb : IsClosedEmbedding κ := h.continuous.isClosedEmbedding h.injective
  refine ⟨G, ⟨hemb.continuous_iff.2 ?_, fun t => ⟨fun x y e => ?_, fun y => ?_⟩,
    fun x => h.injective (by simp [hG, h0]), fun t x hx => h.injective ?_⟩, hG⟩
  · exact (hΨ.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd))).congr
      fun q => (hG q.1 q.2).symm
  · exact h.injective ((Ψ t).injective (by rw [← hG, ← hG, e]))
  · have hsymm : (Ψ t).symm (κ y) ∈ range κ := by
      by_cases hR : κ y ∈ holedDisc c r
      · exact h.holedDisc_subset_range (mapsTo_of_fix_compl (Ψ t).symm
          (fun z hz => (Ψ t).symm_apply_eq.2 (hfix t z hz).symm) hR)
      · rw [(Ψ t).symm_apply_eq.2 (hfix t _ hR).symm]
        exact mem_range_self y
    obtain ⟨x, hx⟩ := hsymm
    exact ⟨x, h.injective (by rw [hG, hx, Homeomorph.apply_symm_apply])⟩
  · rw [hG, hfix t _ hx]

/-- **The push of the axis**, an isotopy of the space fixed on the circles. -/
theorem exists_push : ∃ G, IsIsotopyFixing (rimPoints κ c r) G ∧
    ∀ x, x ∉ rimPoints κ c r → (κ x).im ≤ 0 → κ (G 1 x) ∈ holedLowerHalf c r := by
  have hopen : IsOpen (holedDisc c r) := by
    have : holedDisc c r = ball 0 1 ∩ ⋂ i, {z : ℂ | r i < ‖z - c i‖} := by
      ext z
      simp [holedDisc]
    rw [this]
    exact isOpen_ball.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  have hne : (holedDisc c r)ᶜ.Nonempty :=
    ⟨2, fun hm => absurd hm.1 (by norm_num)⟩
  obtain ⟨Ψ, hΨ, hΨ0, hfix, hdown⟩ := exists_isotopy_push_down hopen.isClosed_compl hne
  obtain ⟨G, hG, hGκ⟩ := h.exists_descend hΨ hΨ0 hfix
  refine ⟨G, hG, fun x hx him => ?_⟩
  obtain ⟨h1, h2⟩ := hdown (κ x) hx him
  rw [hGκ]
  have h3 : Ψ 1 (κ x) ∈ holedDisc c r := not_notMem.1 h2
  exact ⟨h3.1, h1, h3.2⟩

omit [CompactSpace X] in
theorem mark_mem {x : X} {a : ℝ} (ha : κ x = a) :
    |a| ≤ 1 ∧ holesTop c r a = 0 := by
  have hm : κ x ∈ range κ := mem_range_self x
  rw [h.range_eq, ha] at hm
  refine ⟨by simpa using hm.1, holesTop_of_forall_le (fun i => (h.inside i).1.le) fun i => ?_⟩
  have := hm.2 i
  rwa [← Complex.ofReal_sub, Complex.norm_real] at this

omit [CompactSpace X] in
/-- Pushed down, an arc is a crosscut of the lower half. -/
theorem pushed_arc {G : I → X → X} (hG : IsIsotopyFixing (rimPoints κ c r) G)
    (hdown : ∀ x, x ∉ rimPoints κ c r → (κ x).im ≤ 0 → κ (G 1 x) ∈ holedLowerHalf c r)
    {o x : X} {α : ℝ → X} (hα : IsLowerArc κ c r o x α) (ho : o ∈ rimPoints κ c r)
    (hx : x ∈ rimPoints κ c r) :
    ContinuousOn (fun t => κ (G 1 (α t))) (Icc 0 1) ∧ InjOn (fun t => κ (G 1 (α t))) (Icc 0 1) ∧
      κ (G 1 (α 0)) = κ o ∧ κ (G 1 (α 1)) = κ x ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, κ (G 1 (α t)) ∈ holedLowerHalf c r :=
  ⟨(h.continuous.comp (hG.continuous.comp (Continuous.prodMk_right 1))).comp_continuousOn
      hα.continuousOn,
    fun s hs t ht e => hα.injOn hs ht ((hG.bijective 1).1 (h.injective e)),
    by rw [hα.left, hG.fixed 1 o ho], by rw [hα.right, hG.fixed 1 x hx],
    fun t ht => hdown _ (hα.inner t ht).1 (hα.inner t ht).2⟩

/-- **Two fans in the closed lower half with the same ends are isotopic.** -/
theorem exists_isotopy_fan {n : ℕ} {o : X} {x : Fin n → X} {a : Fin n → ℝ} (ho : κ o = 1)
    (ha : ∀ i, κ (x i) = a i) (hax : ∀ i, x i ∈ rimPoints κ c r) (hxo : ∀ i, x i ≠ o)
    (hxi : Injective x) {α β : Fin n → ℝ → X} (hα : ∀ i, IsLowerArc κ c r o (x i) (α i))
    (hβ : ∀ i, IsLowerArc κ c r o (x i) (β i))
    (hα' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    (hβ' : ∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β i s ≠ β j t) :
    ∃ G, IsIsotopyFixing (rimPoints κ c r) G ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, G 1 (α i s) = β i s := by
  obtain ⟨P, hP, hdown⟩ := h.exists_push
  obtain ⟨J, hJ, hins, -, htop⟩ := exists_isJordanCurve_lowerHalf h.inside h.apart
  have hmark : ∀ {y : X} {b : ℝ}, κ y = b → κ y ∈ J := fun {y b} hb => by
    obtain ⟨h1, h2⟩ := h.mark_mem hb
    convert htop b h1 using 1
    rw [hb, h2]
    rfl
  have hoR : o ∈ rimPoints κ c r := mem_rimPoints_of_eq_one ho
  have fan : ∀ {α : Fin n → ℝ → X}, (∀ i, IsLowerArc κ c r o (x i) (α i)) →
      (∀ i j, i ≠ j → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t) →
      IsFan J (κ o) (fun i => κ (x i)) fun i t => κ (P 1 (α i t)) := fun {α} hα hα' =>
    ⟨fun i => (h.pushed_arc hP hdown (hα i) hoR (hax i)).1,
      fun i => (h.pushed_arc hP hdown (hα i) hoR (hax i)).2.1,
      fun i => (h.pushed_arc hP hdown (hα i) hoR (hax i)).2.2.1,
      fun i => (h.pushed_arc hP hdown (hα i) hoR (hax i)).2.2.2.1,
      fun i t ht => hins.symm ▸ (h.pushed_arc hP hdown (hα i) hoR (hax i)).2.2.2.2 t ht,
      fun i j hij s hs t ht e => hα' i j hij s hs t ht ((hP.bijective 1).1 (h.injective e))⟩
  obtain ⟨Ψ, hΨ, hΨ0, hfix, hΨ1⟩ := ShortProofs.TuraevViroExtended.exists_isotopy_fan hJ
    (hmark (b := 1) (by simpa using ho)) (fun i => hmark (ha i))
    (fun i e => hxo i (h.injective e)) (h.injective.comp hxi) (fan hα hα') (fan hβ hβ')
  obtain ⟨G, hG, hGκ⟩ := h.exists_descend hΨ hΨ0 fun t z hz => hfix t z fun hi => by
    rw [hins] at hi
    exact hz ⟨hi.1, hi.2.2⟩
  let e : X ≃ X := Equiv.ofBijective _ (hP.bijective 1)
  have hT2 : T2Space X :=
    IsEmbedding.t2Space (h.continuous.isClosedEmbedding h.injective).isEmbedding
  let E : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := e)
    (hP.continuous.comp (Continuous.prodMk_right 1))
  have hE : ∀ y ∈ rimPoints κ c r, E.symm y = y := fun y hy =>
    E.symm_apply_eq.2 (hP.fixed 1 y hy).symm
  refine ⟨fun t y => E.symm (G t (E y)), ?_, fun i s hs => ?_⟩
  · have hc := hG.conj E.symm
    have himg : E.symm '' rimPoints κ c r = rimPoints κ c r := by
      rw [image_congr hE, image_id']
    rw [himg] at hc
    exact hc
  · rw [E.symm_apply_eq]
    exact h.injective ((hGκ 1 _).trans (hΨ1 i s hs))

/-- The data of a second arc beside `π`: it runs off the circles and off `π`, and an isotopy fixed
on the circles lowers it and the closed lower half into the open one; the region between the two
arcs is open and connected and its closure adds only points of the two. -/
def IsBeside (κ : X → ℂ) (c r : Fin k → ℝ) (π γ : ℝ → X) (V : Set X) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧ γ 0 = π 0 ∧ γ 1 = π 1 ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ rimPoints κ c r ∧ γ t ∉ π '' Icc 0 1) ∧
    (∃ G, IsIsotopyFixing (rimPoints κ c r) G ∧
      (∀ x, x ∉ rimPoints κ c r → (κ x).im ≤ 0 → (κ (G 1 x)).im < 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (κ (G 1 (γ t))).im < 0) ∧
    IsOpen V ∧ IsConnected V ∧ Disjoint V (rimPoints κ c r ∪ γ '' Icc 0 1 ∪ π '' Icc 0 1) ∧
    closure V ⊆ V ∪ γ '' Icc 0 1 ∪ π '' Icc 0 1

/-- A lens in the plane, pushed back to the space. -/
private theorem exists_isBeside {P : I → X → X} (hP : IsIsotopyFixing (rimPoints κ c r) P)
    (hdown : ∀ x, x ∉ rimPoints κ c r → (κ x).im ≤ 0 → κ (P 1 x) ∈ holedLowerHalf c r)
    {π : ℝ → X} {g : ℝ → ℂ} {W : Set ℂ}
    (hW : IsLens g ((fun t => κ (P 1 (π t))) '' Icc 0 1) W) (hg0 : g 0 = κ (P 1 (π 0)))
    (hg1 : g 1 = κ (P 1 (π 1)))
    (hg : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ holedLowerHalf c r \ (fun t => κ (P 1 (π t))) '' Icc 0 1)
    (hWU : W ⊆ holedLowerHalf c r) :
    ∃ γ V, IsBeside κ c r π γ V ∧ ∀ x ∈ V ∪ γ '' Ioo 0 1, κ (P 1 x) ∈ W ∪ g '' Ioo 0 1 := by
  have hT2 : T2Space X :=
    IsEmbedding.t2Space (h.continuous.isClosedEmbedding h.injective).isEmbedding
  let e : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hP.bijective 1))
    (hP.continuous.comp (Continuous.prodMk_right 1))
  have he : ∀ x, κ (e x) = κ (P 1 x) := fun x => rfl
  have hemb : IsEmbedding fun x => κ (e x) :=
    (h.continuous.isClosedEmbedding h.injective).isEmbedding.comp e.isEmbedding
  have hU : holedLowerHalf c r ⊆ range fun x => κ (e x) := fun z hz => by
    obtain ⟨x, rfl⟩ := h.holedDisc_subset_range (show z ∈ holedDisc c r from ⟨hz.1, hz.2.2⟩)
    exact ⟨e.symm x, congrArg κ (e.apply_symm_apply x)⟩
  have hgI : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ range fun x => κ (e x) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h0'
    · exact ⟨π 0, hg0.symm⟩
    rcases ht.2.eq_or_lt with rfl | h1'
    · exact ⟨π 1, hg1.symm⟩
    exact hU (hg t ⟨h0', h1'⟩).1
  have : Nonempty X := ⟨π 0⟩
  let γ : ℝ → X := fun t => invFunOn (fun x => κ (e x)) univ (g t)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, κ (e (γ t)) = g t := fun t ht => by
    obtain ⟨x, hx⟩ := hgI t ht
    exact invFunOn_eq (f := fun x => κ (e x)) ⟨x, mem_univ x, hx⟩
  have hγc : ContinuousOn γ (Icc 0 1) :=
    hemb.continuousOn_iff.2 (hW.continuousOn.congr fun t ht => hγ t ht)
  have hnot : ∀ x, κ (e x) ∈ holedLowerHalf c r → x ∉ rimPoints κ c r := fun x hx hR => by
    rw [he, hP.fixed 1 x hR] at hx
    exact hR ⟨hx.1, hx.2.2⟩
  let V := (fun x => κ (e x)) ⁻¹' W
  have himg : (fun x => κ (e x)) '' V = W := image_preimage_eq_of_subset (hWU.trans hU)
  refine ⟨γ, V, ⟨hγc, fun s hs t ht e' => hW.injOn hs ht (by rw [← hγ s hs, e', hγ t ht]),
    hemb.injective ((hγ 0 (left_mem_Icc.2 zero_le_one)).trans hg0),
    hemb.injective ((hγ 1 (right_mem_Icc.2 zero_le_one)).trans hg1), fun t ht => ?_,
    ⟨P, hP, fun x hx him => (hdown x hx him).2.1, fun t ht => ?_⟩,
    hW.isOpen.preimage hemb.continuous,
    ⟨?_, hemb.isInducing.isPreconnected_image.1 (himg.symm ▸ hW.isConnected.isPreconnected)⟩,
    ?_, ?_⟩, ?_⟩
  · have hgt := hg t ht
    rw [← hγ t (Ioo_subset_Icc_self ht)] at hgt
    exact ⟨hnot _ hgt.1, fun ⟨s, hs, e'⟩ => hgt.2 ⟨s, hs, congrArg (fun x => κ (e x)) e'⟩⟩
  · rw [← he, hγ t (Ioo_subset_Icc_self ht)]
    exact (hg t ht).1.2.1
  · obtain ⟨z, hz⟩ := hW.isConnected.nonempty
    obtain ⟨x, rfl⟩ := hU (hWU hz)
    exact ⟨x, hz⟩
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx' with (hR | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · exact hnot x (hWU hx) hR
    · exact Set.disjoint_left.1 hW.disjoint hx (Or.inl ⟨t, ht, (hγ t ht).symm⟩)
    · exact Set.disjoint_left.1 hW.disjoint hx (Or.inr ⟨t, ht, rfl⟩)
  · intro x hx
    rcases hW.closure_subset (map_mem_closure hemb.continuous hx fun _ hy => hy) with
      (hx' | ⟨t, ht, e'⟩) | ⟨t, ht, e'⟩
    · exact Or.inl (Or.inl hx')
    · exact Or.inl (Or.inr ⟨t, ht, hemb.injective ((hγ t ht).trans e')⟩)
    · exact Or.inr ⟨t, ht, hemb.injective e'⟩
  · rintro x (hx | ⟨t, ht, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨t, ht, (hγ t (Ioo_subset_Icc_self ht)).symm⟩

omit [CompactSpace X] in
/-- Connected sets off `π` which reach the axis right of its end stay above, pushed. -/
private theorem pushed_set {P : I → X → X} (hP : IsIsotopyFixing (rimPoints κ c r) P)
    (hdown : ∀ x, x ∉ rimPoints κ c r → (κ x).im ≤ 0 → κ (P 1 x) ∈ holedLowerHalf c r)
    {π : ℝ → X} {B : Set X} (hB : IsPreconnected B)
    (hBin : ∀ x ∈ B, x ∉ rimPoints κ c r ∧ (κ x).im ≤ 0) (hBπ : Disjoint B (π '' Icc 0 1))
    {a : ℝ} (hBcl : ∃ y ∈ closure B, y ∈ rimPoints κ c r ∧ ∃ x ∈ Ioo a 1, κ y = (x : ℝ)) :
    IsPreconnected ((fun x => κ (P 1 x)) '' B) ∧
      (fun x => κ (P 1 x)) '' B ⊆ holedLowerHalf c r ∧
      Disjoint ((fun x => κ (P 1 x)) '' B) ((fun t => κ (P 1 (π t))) '' Icc 0 1) ∧
      ∃ x ∈ Ioo a 1, (⟨x, holesTop c r x⟩ : ℂ) ∈ closure ((fun x => κ (P 1 x)) '' B) := by
  have hc : Continuous fun x => κ (P 1 x) :=
    h.continuous.comp (hP.continuous.comp (Continuous.prodMk_right 1))
  refine ⟨hB.image _ hc.continuousOn, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hdown x (hBin x hx).1 (hBin x hx).2
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht, e⟩
    exact Set.disjoint_left.1 hBπ hx ⟨t, ht, (hP.bijective 1).1 (h.injective e)⟩
  · obtain ⟨y, hy, hyR, x, hx, hxy⟩ := hBcl
    refine ⟨x, hx, ?_⟩
    have hm := map_mem_closure hc hy (mapsTo_image (fun x => κ (P 1 x)) B)
    rw [hP.fixed 1 y hyR, hxy] at hm
    rwa [show (⟨x, holesTop c r x⟩ : ℂ) = (x : ℂ) by rw [(h.mark_mem hxy).2]; rfl]

/-- **A second arc below.**  It misses every connected set of the closed lower half off `π` which
reaches the axis right of the end of `π`, and so does the region. -/
theorem exists_lens_below {o x : X} {a : ℝ} (ho : κ o = 1) (hx : κ x = a) (ha : a < 1)
    (hxR : x ∈ rimPoints κ c r) {π : ℝ → X} (hπ : IsLowerArc κ c r o x π) :
    ∃ γ V, IsBeside κ c r π γ V ∧
      ∀ B : Set X, IsPreconnected B → (∀ z ∈ B, z ∉ rimPoints κ c r ∧ (κ z).im ≤ 0) →
        Disjoint B (π '' Icc 0 1) →
        (∃ y ∈ closure B, y ∈ rimPoints κ c r ∧ ∃ b ∈ Ioo a 1, κ y = (b : ℝ)) →
          Disjoint B (V ∪ γ '' Ioo 0 1) := by
  obtain ⟨P, hP, hdown⟩ := h.exists_push
  have hoR : o ∈ rimPoints κ c r := mem_rimPoints_of_eq_one ho
  obtain ⟨hc', hi', h0', h1', hin'⟩ := h.pushed_arc hP hdown hπ hoR hxR
  obtain ⟨g, W, hW, hg0, hg1, hg, hWU, hfree⟩ := exists_isLens_below h.inside h.apart hc' hi'
    (neg_le_of_abs_le (h.mark_mem hx).1) ha
    (h0'.trans (by rw [ho, holesTop_eq_zero h.inside (Or.inl rfl)]; rfl))
    (h1'.trans (by rw [hx, (h.mark_mem hx).2]; rfl)) hin'
  obtain ⟨γ, V, hbeside, hmem⟩ := h.exists_isBeside hP hdown (π := π) hW hg0 hg1 hg hWU
  refine ⟨γ, V, hbeside, fun B hB hBin hBπ hBcl => Set.disjoint_left.2 fun z hz hz' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.pushed_set hP hdown hB hBin hBπ hBcl
  exact Set.disjoint_left.1 (hfree _ h1 h2 h3 h4) ⟨z, hz, rfl⟩ (hmem z hz')

/-- **A second arc between.**  It runs between `π` and an arc to a point further left, and misses
what reaches the axis right of the end of `π`. -/
theorem exists_lens_between {o x y : X} {a b : ℝ} (ho : κ o = 1) (hx : κ x = b) (hy : κ y = a)
    (hab : a < b) (hb : b < 1) (hxR : x ∈ rimPoints κ c r) (hyR : y ∈ rimPoints κ c r)
    {π α : ℝ → X} (hπ : IsLowerArc κ c r o x π) (hα : IsLowerArc κ c r o y α)
    (happ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α s ≠ π t) :
    ∃ γ V, IsBeside κ c r π γ V ∧ Disjoint (V ∪ γ '' Ioo 0 1) (α '' Icc 0 1) ∧
      ∀ B : Set X, IsPreconnected B → (∀ z ∈ B, z ∉ rimPoints κ c r ∧ (κ z).im ≤ 0) →
        Disjoint B (π '' Icc 0 1) →
        (∃ z ∈ closure B, z ∈ rimPoints κ c r ∧ ∃ d ∈ Ioo b 1, κ z = (d : ℝ)) →
          Disjoint B (V ∪ γ '' Ioo 0 1) := by
  obtain ⟨P, hP, hdown⟩ := h.exists_push
  have hoR : o ∈ rimPoints κ c r := mem_rimPoints_of_eq_one ho
  obtain ⟨hc', hi', h0', h1', hin'⟩ := h.pushed_arc hP hdown hπ hoR hxR
  obtain ⟨hcα, hiα, h0α, h1α, hinα⟩ := h.pushed_arc hP hdown hα hoR hyR
  obtain ⟨g, W, hW, hg0, hg1, hg, hWU, hfree⟩ := exists_isLens_between h.inside h.apart hc' hi'
    hcα hiα (neg_le_of_abs_le (h.mark_mem hy).1) hab hb
    (h0'.trans (by rw [ho, holesTop_eq_zero h.inside (Or.inl rfl)]; rfl))
    (h1'.trans (by rw [hx, (h.mark_mem hx).2]; rfl)) (h0α.trans h0'.symm)
    (h1α.trans (by rw [hy, (h.mark_mem hy).2]; rfl)) hin' hinα
    fun s hs t ht e => happ s hs t ht ((hP.bijective 1).1 (h.injective e))
  obtain ⟨γ, V, hbeside, hmem⟩ := h.exists_isBeside hP hdown (π := π) hW hg0 hg1
    (fun t ht => ⟨(hg t ht).1, fun hc => (hg t ht).2 (Or.inl hc)⟩) fun z hz => (hWU hz).1
  refine ⟨γ, V, hbeside, Set.disjoint_left.2 fun z hz hzα => ?_,
    fun B hB hBin hBπ hBcl => Set.disjoint_left.2 fun z hz hz' => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hzα
    rcases hmem _ hz with hW' | ⟨s, hs, e⟩
    · exact (hWU hW').2 ⟨t, ht, rfl⟩
    · exact (hg s hs).2 (Or.inr ⟨t, ht, e.symm⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := h.pushed_set hP hdown hB hBin hBπ hBcl
    exact Set.disjoint_left.1 (hfree _ h1 h2 h3 h4) ⟨z, hz, rfl⟩ (hmem z hz')

end IsHoledDisc

end ShortProofs.TuraevViroExtended
