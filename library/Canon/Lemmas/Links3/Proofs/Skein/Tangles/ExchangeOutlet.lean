import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ExchangeSupport

/-!
# The outlet of an exchange of states

The part of a tangle outside a slot at the boundary edge, and the signed ends of tangles which have
two strands in the slot.

## Main results

* `Published3.Links.Tangles.exists_outlet`: the outlet.
* `Published3.Links.Tangles.statedEnds_strands`: the signed ends.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Canon.Skein.Splitting
open Published2.Links.StatedTangle (turnPos capTurn strandArcs turnArc strandPos slotPoint
  edgeEnds_strandArcs edgeEnds_turnArc)
open Skein (IsHeightChange lowerEnd upperEnd addEnds)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- A slot with the part of a tangle outside it, whose ends avoid the slot and the middle heights of
the edge. -/
theorem exists_outlet (W : Slot o) (β : Canon.Skein.StatedTangle F)
    (hβ : ∀ e ∈ β.statedEnds, e.1 ∉ W.inner ∧ (SameBoundaryEdge (W.surf 0 0) e.1.1 →
      e.1.2 ∉ Ioo (W.center - W.size / 4) (W.center + W.size / 4))) :
    ∃ O : Outlet o, O.toSlot = W ∧ O.rest = {z ∈ β.support | z.proj ∉ W.inner} ∧
      O.restEnds = β.statedEnds :=
  ⟨⟨W, {z ∈ β.support | z.proj ∉ W.inner}, β.statedEnds, fun _ hk => hk.2, fun e he => (hβ e he).1,
    fun k hk hs => by
      obtain ⟨p, rfl⟩ := β.exists_endPoint_of_mem_support hk.1
        (show k.proj.1 ∈ (𝓡∂ 2).boundary F from connectedComponentIn_subset _ _ hs)
      exact (hβ _ ⟨p, rfl⟩).2 hs⟩, rfl, rfl, rfl⟩

variable {ψ : EuclideanHalfSpace 2 → F} {f : ℝ → ℝ} {h : F × ℝ → ℝ} {O : Outlet o} {A B : ℝ → ℝ}
  {α β : Canon.Skein.StatedTangle F} {E : ℤˣ → Set (F × ℝ)} {ε ε' : ℤˣ}

/-- **The signed ends of two strands** which run to the edge. -/
theorem statedEnds_strands (hψ : Injective ψ) (hh : IsExchangeShift ψ f h)
    (hW : IsExchangeSlot ψ O.toSlot A B)
    (hα : ∀ z, z.proj ∈ heightMove h '' exchangeZone ψ f →
      (z ∈ α.support ↔ ∃ y ∈ strandLines, slantFrame ψ y = z))
    (hout : ∀ z, z.proj ∉ heightMove h '' exchangeZone ψ f → (z ∈ α.support ↔ z ∈ β.support))
    (hE : ∀ l, ∀ p ∈ E l, p ∉ exchangeZone ψ f)
    (hαe : α.statedEnds = {e | (∃ z ∈ α.support, z.proj = e.1) ∧ e.1 ∈ heightMove h '' addEnds E
      (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) ε ε' e.2})
    (hβe : β.statedEnds = {e | (∃ z ∈ β.support, z.proj = e.1) ∧ e.1 ∈ heightMove h '' E e.2}) :
    α.statedEnds = β.statedEnds ∪
      Prod.map O.point id '' edgeEnds (strandArcs (1 / 4)) ![ε, ε'] ![1, 1] := by
  have hpt : ∀ b : ℝ, |b| ≤ 1 → O.point (0, b / 4, 1 / 2 - 1 / 4 * (b / 4)) =
      (slantFrame ψ (planeCoords 0 b)).proj := fun b hb => by
    have := hW.frame_eq (y := b / 4) le_rfl
      (by rw [abs_div, abs_of_pos (four_pos (α := ℝ))]; linarith)
    rw [hW.map_zero, mul_div_cancel₀ _ (four_ne_zero (α := ℝ))] at this
    exact congrArg (fun z : FramedPoint F => z.proj) this
  have hends : Prod.map O.point id '' edgeEnds (strandArcs (1 / 4)) ![ε, ε'] ![1, 1] =
      {((slantFrame ψ (planeCoords 0 (-1))).proj, ε),
        ((slantFrame ψ (planeCoords 0 1)).proj, ε')} := by
    rw [edgeEnds_strandArcs, image_image, image_pair, ← hpt (-1) (by norm_num),
      ← hpt 1 (by norm_num)]
    have h1 : slotPoint (1 / 4) strandHighEnd = (0, -1 / 4, 1 / 2 - 1 / 4 * (-1 / 4)) := by
      simp [slotPoint, strandHighEnd]
      norm_num
    have h2 : slotPoint (1 / 4) strandLowEnd = (0, 1 / 4, 1 / 2 - 1 / 4 * (1 / 4)) := by
      simp [slotPoint, strandLowEnd]
      norm_num
    show ({(O.point (slotPoint (1 / 4) strandHighEnd), ε),
      (O.point (slotPoint (1 / 4) strandLowEnd), ε')} : Set ((F × ℝ) × ℤˣ)) = _
    rw [h1, h2]
  rw [hends, hαe, hβe]
  have hb : ∀ b : ℝ, b ^ 2 = 1 → planeCoords 0 b ∈ strandLines ∧
      (planeCoords 0 b).1 0 ≤ 5 / 2 ∧ |(planeCoords 0 b).1 1| ≤ 1 := fun b hb => by
    have : planeCoords 0 b ∈ strandLines := ⟨(planeCoords_zero le_rfl).trans_le (by norm_num),
      by rw [planeCoords_one le_rfl, hb]⟩
    exact ⟨this, lines_le (.inl this)⟩
  have hzone : ∀ b : ℝ, b ^ 2 = 1 → ∀ t ∈ Icc (-3 : ℝ) 3,
      (ψ (planeCoords 0 b), f t) ∈ exchangeZone ψ f := fun b hb1 t ht => by
    obtain ⟨-, h2, h3⟩ := hb b hb1
    refine ⟨(planeCoords 0 b, t), ⟨⟨Fin.forall_fin_two.2 ⟨?_, h3.trans (by norm_num)⟩, ht⟩, h2⟩,
      rfl⟩
    rw [planeCoords_zero le_rfl]
    norm_num
  -- a framed point over an end
  have hfr : ∀ b : ℝ, b ^ 2 = 1 → ∀ t ∈ Icc (-3 : ℝ) 3, ∀ z ∈ α.support,
      z.proj = heightMove h (ψ (planeCoords 0 b), f t) → z = slantFrame ψ (planeCoords 0 b) := by
    intro b hb1 t ht z hz e
    obtain ⟨y, hy, rfl⟩ := (hα z (e ▸ mem_image_of_mem _ (hzone b hb1 t ht))).1 hz
    rw [hψ (congrArg Prod.fst e)]
  have hnot : ∀ {z : FramedPoint F} {l : ℤˣ} {p : F × ℝ}, p ∈ E l → heightMove h p = z.proj →
      z.proj ∉ heightMove h '' exchangeZone ψ f := by
    rintro z l p hp e ⟨q, hq, e'⟩
    exact hE l p hp (hh.injective (e'.trans e.symm) ▸ hq)
  have hst : ∀ b : ℝ, b ^ 2 = 1 → (slantFrame ψ (planeCoords 0 b)).proj =
      heightMove h (ψ (planeCoords 0 b), f ((1 - b) / 2)) := fun b hb1 => by
    obtain ⟨-, h2, h3⟩ := hb b hb1
    rw [← hh.heightMove_exchangeFibre h2 h3, exchangeFibre, exchangeHeight, planeCoords_zero le_rfl,
      planeCoords_one le_rfl, Real.smoothTransition.one_of_one_le (by norm_num)]
    ring_nf
  have hmem : ∀ b : ℝ, b ^ 2 = 1 → slantFrame ψ (planeCoords 0 b) ∈ α.support := fun b hb1 => by
    obtain ⟨h1, h2, h3⟩ := hb b hb1
    exact (hα _ (hh.proj_slantFrame_mem h2 h3)).2 ⟨_, h1, rfl⟩
  ext ⟨x, l⟩
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, p, (hp | ⟨⟨⟨y, t⟩, ⟨h0, h1, h2⟩, rfl⟩, rfl⟩) |
      ⟨⟨⟨y, t⟩, ⟨h0, h1, h2⟩, rfl⟩, rfl⟩, e⟩
    · exact .inl ⟨⟨z, (hout z (hnot hp e)).1 hz, rfl⟩, p, hp, e⟩
    · obtain rfl : y = planeCoords 0 (-1) := by rw [← planeCoords_val y, h0, h1]
      have h3 := abs_le.1 h2
      exact .inr (.inl (by rw [hfr (-1) (by norm_num) t ⟨by linarith, by linarith⟩ z hz e.symm]))
    · obtain rfl : y = planeCoords 0 1 := by rw [← planeCoords_val y, h0, h1]
      have h3 := abs_le.1 h2
      exact .inr (.inr (by rw [hfr 1 (by norm_num) t ⟨by linarith, by linarith⟩ z hz e.symm]; rfl))
  · rintro (⟨⟨z, hz, rfl⟩, p, hp, e⟩ | he | he)
    · exact ⟨⟨z, (hout z (hnot hp e)).2 hz, rfl⟩, p, .inl (.inl hp), e⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨⟨_, hmem (-1) (by norm_num), rfl⟩, _, .inl (.inr ⟨⟨(planeCoords 0 (-1), 1),
        ⟨planeCoords_zero le_rfl, planeCoords_one le_rfl, by norm_num⟩, rfl⟩, rfl⟩), ?_⟩
      rw [hst (-1) (by norm_num), show (1 - -1 : ℝ) / 2 = 1 by norm_num]
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨⟨_, hmem 1 (by norm_num), rfl⟩, _, .inr ⟨⟨(planeCoords 0 1, 0),
        ⟨planeCoords_zero le_rfl, planeCoords_one le_rfl, by norm_num⟩, rfl⟩, rfl⟩, ?_⟩
      rw [hst 1 (by norm_num), show (1 - 1 : ℝ) / 2 = 0 by norm_num]
      rfl

end Published3.Links.Tangles
