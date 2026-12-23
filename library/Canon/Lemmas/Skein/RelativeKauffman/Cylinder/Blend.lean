/-
The relative Kauffman skein module of the cylinder: the blend of a rectangle with the cones over
its ends.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs

/-!
# The blend of a rectangle with the cones over its ends

The rectangle `endBlend χ ε a τ` of the definitions file, for a profile `χ` that vanishes from `X`
on and a depth `ε` with `ε X ≤ 1/2`:

* it is `a` at the stage `τ = 0`, and at every stage on the middle part `ε X ≤ s ≤ 1 - ε X`;
* read from either end, the blend at the stage `τ = 1` is the blend `blendGerm χ ε g` of the end
  germ `g`, which depends on `g` only;
* at the stage `τ = 1` it is coned to the depth `ε`, and a rectangle that is coned to the depth
  `ε X` is not changed at any stage;
* it is smooth in the stage, the time of a family and the two variables of the rectangle;
* the link of the blended rectangles is the old link with the end zones `endZone a (ε X)` removed
  and the blended end zones `blendZone χ ε a (ε X)` added, and both zones depend only on the end
  germs.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- A profile vanishes from a bound `X > 1` on. -/
theorem IsProfile.one_lt {δ X : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) : 1 < X := by
  by_contra hX
  have h1 := h.one 1 le_rfl
  rw [h.zero 1 (not_lt.1 hX)] at h1
  exact zero_ne_one h1

/-- The blend of an end germ `g` with the cone over its end: the point `g (s, t)` is moved the
fraction `χ(s / ε)` of the way to the point at depth `s` on the segment from `g (0, t)` to the
centre. -/
def blendGerm (χ : ℝ → ℝ) (ε : ℝ) (g : ℝ × ℝ → E3) (p : ℝ × ℝ) : E3 :=
  g p + χ (p.1 / ε) • (coneArc (g (0, p.2)) p.1 - g p)

/-- The blend of a germ depends only on the germ at the point and on its end. -/
theorem blendGerm_congr (χ : ℝ → ℝ) (ε : ℝ) {g g' : ℝ × ℝ → E3} {s t : ℝ}
    (h : g (s, t) = g' (s, t)) (h0 : g (0, t) = g' (0, t)) :
    blendGerm χ ε g (s, t) = blendGerm χ ε g' (s, t) := by
  simp only [blendGerm, h, h0]

/-- The blend does not move the end of a germ. -/
theorem blendGerm_zero (χ : ℝ → ℝ) (ε : ℝ) (g : ℝ × ℝ → E3) (t : ℝ) :
    blendGerm χ ε g (0, t) = g (0, t) := by
  simp [blendGerm, coneArc_zero]

/-- Up to the depth `ε` the blend of a germ is the cone over its end. -/
theorem blendGerm_of_le {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (g : ℝ × ℝ → E3) {s : ℝ} (t : ℝ) (hs : s ≤ ε) :
    blendGerm χ ε g (s, t) = coneArc (g (0, t)) s := by
  have h1 : χ (s / ε) = 1 := h.one _ ((div_le_one hε).2 hs)
  simp [blendGerm, h1]

/-- From the depth `ε X` on the blend of a germ is the germ. -/
theorem blendGerm_of_ge {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (g : ℝ × ℝ → E3) {s : ℝ} (t : ℝ) (hs : ε * X ≤ s) :
    blendGerm χ ε g (s, t) = g (s, t) := by
  have h1 : χ (s / ε) = 0 := h.zero _ ((le_div_iff₀ hε).2 (by linarith [mul_comm ε X]))
  simp [blendGerm, h1]

/-- The blend does not move a point at which the germ is the cone over its end. -/
theorem blendGerm_of_eq_coneArc (χ : ℝ → ℝ) (ε : ℝ) {g : ℝ × ℝ → E3} {s t : ℝ}
    (h : g (s, t) = coneArc (g (0, t)) s) : blendGerm χ ε g (s, t) = g (s, t) := by
  simp [blendGerm, ← h]

/-- At the stage `0` the blend is the rectangle. -/
theorem endBlend_zero (χ : ℝ → ℝ) (ε : ℝ) (a : ℝ × ℝ → E3) (p : ℝ × ℝ) :
    endBlend χ ε a 0 p = a p := by
  simp [endBlend]

/-- In the half `s ≤ 1/2` of the rectangle only the end `s = 0` is blended. -/
theorem endBlend_of_le_half {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) (a : ℝ × ℝ → E3) (τ : ℝ) {p : ℝ × ℝ} (hp : p.1 ≤ 1 / 2) :
    endBlend χ ε a τ p = a p + τ • χ (p.1 / ε) • (coneArc (a (0, p.2)) p.1 - a p) := by
  have h1 : χ ((1 - p.1) / ε) = 0 :=
    h.zero _ ((le_div_iff₀ hε).2 (by linarith [mul_comm ε X]))
  simp [endBlend, h1]

/-- In the half `s ≥ 1/2` of the rectangle only the end `s = 1` is blended. -/
theorem endBlend_of_half_le {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) (a : ℝ × ℝ → E3) (τ : ℝ) {p : ℝ × ℝ} (hp : 1 / 2 ≤ p.1) :
    endBlend χ ε a τ p =
      a p + τ • χ ((1 - p.1) / ε) • (coneArc (a (1, p.2)) (1 - p.1) - a p) := by
  have h1 : χ (p.1 / ε) = 0 := h.zero _ ((le_div_iff₀ hε).2 (by linarith [mul_comm ε X]))
  simp [endBlend, h1]

/-- On the middle part `ε X ≤ s ≤ 1 - ε X` the blend is the rectangle, at every stage. -/
theorem endBlend_of_mem_middle {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (a : ℝ × ℝ → E3) (τ : ℝ) {p : ℝ × ℝ} (h1 : ε * X ≤ p.1) (h2 : p.1 ≤ 1 - ε * X) :
    endBlend χ ε a τ p = a p := by
  have e1 : χ (p.1 / ε) = 0 := h.zero _ ((le_div_iff₀ hε).2 (by linarith [mul_comm ε X]))
  have e2 : χ ((1 - p.1) / ε) = 0 :=
    h.zero _ ((le_div_iff₀ hε).2 (by linarith [mul_comm ε X]))
  simp [endBlend, e1, e2]

/-- **The blend read from an end.**  Read from either end, up to the depth `1/2`, the blend at the
stage `1` is the blend of the end germ. -/
theorem endGerm_endBlend {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) {m : ℕ} (a : Fin m → ℝ × ℝ → E3) (j : Fin m) (e : Bool) {s : ℝ}
    (t : ℝ) (hs : s ≤ 1 / 2) :
    endGerm (fun j => endBlend χ ε (a j) 1) j e (s, t) = blendGerm χ ε (endGerm a j e) (s, t) := by
  cases e
  · simp only [endGerm, Bool.false_eq_true, if_false, blendGerm]
    rw [endBlend_of_le_half h hε hεX (a j) 1 (p := (s, t)) hs, one_smul]
  · simp only [endGerm, if_true, blendGerm]
    rw [endBlend_of_half_le h hε hεX (a j) 1 (p := (1 - s, -t)) (by simp only; linarith),
      one_smul]
    simp

/-- The blend does not move the ends of the rectangle, at any stage. -/
theorem endBlend_left {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) (a : ℝ × ℝ → E3) (τ t : ℝ) : endBlend χ ε a τ (0, t) = a (0, t) := by
  rw [endBlend_of_le_half h hε hεX a τ (p := (0, t)) (by norm_num)]
  simp [coneArc_zero]

/-- The blend does not move the ends of the rectangle, at any stage. -/
theorem endBlend_right {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) (a : ℝ × ℝ → E3) (τ t : ℝ) : endBlend χ ε a τ (1, t) = a (1, t) := by
  rw [endBlend_of_half_le h hε hεX a τ (p := (1, t)) (by norm_num)]
  simp [coneArc_zero]

/-- **The blend is coned.**  At the stage `1` the blended rectangles are cones over their ends
to the depth `ε`. -/
theorem isConed_endBlend {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) {m : ℕ} (a : Fin m → ℝ × ℝ → E3) :
    IsConed ε fun j => endBlend χ ε (a j) 1 := by
  have hX := h.one_lt
  have hε2 : ε ≤ 1 / 2 := by nlinarith
  intro j s hs t _
  have hs2 : s ≤ 1 / 2 := hs.2.trans hε2
  constructor
  · have := endGerm_endBlend h hε hεX a j false t hs2
    simp only [endGerm, Bool.false_eq_true, if_false] at this
    show endBlend χ ε (a j) 1 (s, t) = coneArc (endBlend χ ε (a j) 1 (0, t)) s
    rw [this, blendGerm_of_le h hε _ t hs.2, endBlend_left h hε hεX]
    simp [endGerm]
  · have := endGerm_endBlend h hε hεX a j true (-t) hs2
    simp only [endGerm, if_true, neg_neg] at this
    show endBlend χ ε (a j) 1 (1 - s, t) = coneArc (endBlend χ ε (a j) 1 (1, t)) s
    rw [this, blendGerm_of_le h hε _ (-t) hs.2, endBlend_right h hε hεX]
    simp [endGerm]

/-- **The blend fixes coned rectangles.**  A rectangle that is a cone over its ends to the depth
`ε X` is not changed by the blend, at any stage. -/
theorem endBlend_of_isConed {δ X ε ε₁ : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hε₁ : ε * X ≤ ε₁) {m : ℕ} {a : Fin m → ℝ × ℝ → E3} (ha : IsConed ε₁ a) (j : Fin m) (τ : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    endBlend χ ε (a j) τ p = a j p := by
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have e1 : χ (p.1 / ε) • (coneArc (a j (0, p.2)) p.1 - a j p) = 0 := by
    rcases le_total p.1 (ε * X) with hle | hle
    · have := (ha j p.1 ⟨hp0, hle.trans hε₁⟩ p.2 hp2).1
      rw [← this, sub_self, smul_zero]
    · rw [h.zero _ ((le_div_iff₀ hε).2 (by linarith [mul_comm ε X])), zero_smul]
  have e2 : χ ((1 - p.1) / ε) • (coneArc (a j (1, p.2)) (1 - p.1) - a j p) = 0 := by
    rcases le_total (1 - p.1) (ε * X) with hle | hle
    · have := (ha j (1 - p.1) ⟨by linarith, hle.trans hε₁⟩ p.2 hp2).2
      rw [sub_sub_cancel] at this
      rw [← this, sub_self, smul_zero]
    · rw [h.zero _ ((le_div_iff₀ hε).2 (by linarith [mul_comm ε X])), zero_smul]
  simp [endBlend, e1, e2]

/-! ### Smoothness -/

/-- **The blend is smooth** in the time `u` of a family of rectangles and the two variables of the
rectangle, jointly, for a stage `T` that depends smoothly on them. -/
theorem contDiffOn_endBlend {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (ε : ℝ) {a : ℝ → ℝ × ℝ → E3}
    (ha : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => a q.1 q.2) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    {T : ℝ × ℝ × ℝ → ℝ} (hT : ContDiff ℝ ∞ T) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => endBlend χ ε (a q.1) (T q) q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have hend : ∀ c ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => a q.1 (c, q.2.2))
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    intro c hc
    have hψ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, (c, q.2.2))) := by fun_prop
    exact ha.comp hψ.contDiffOn fun q hq => ⟨mem_univ _, hc, hq.2.2⟩
  have hs : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) := by fun_prop
  have hcone : ∀ c ∈ Icc (0 : ℝ) 1, ∀ σ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ σ →
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => coneArc (a q.1 (c, q.2.2)) (σ q))
        (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
    intro c hc σ hσ
    unfold coneArc
    exact contDiffOn_const.add
      ((contDiff_const.sub hσ).contDiffOn.smul ((hend c hc).sub contDiffOn_const))
  unfold endBlend
  exact ha.add (hT.contDiffOn.smul
    (((hχ.comp (hs.div_const ε)).contDiffOn.smul
        ((hcone 0 ⟨le_rfl, zero_le_one⟩ _ hs).sub ha)).add
      ((hχ.comp ((contDiff_const.sub hs).div_const ε)).contDiffOn.smul
        ((hcone 1 ⟨zero_le_one, le_rfl⟩ _ (contDiff_const.sub hs)).sub ha))))

/-! ### The zones -/

/-- The set swept out by rectangles is the union of the images of the rectangle. -/
theorem arcSet_eq_iUnion_image {m : ℕ} (a : Fin m → ℝ × ℝ → E3) :
    arcSet a = ⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  simp only [arcSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, s, t, ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
  · rintro ⟨j, s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
    exact ⟨j, s, t, hs0, hs1, abs_le.2 ht, rfl⟩

/-- The end zones of the rectangles `a` to the depth `θ`: the points of the rectangles at depth
at most `θ` from one of their ends. -/
def endZone {m : ℕ} (a : Fin m → ℝ × ℝ → E3) (θ : ℝ) : Set E3 :=
  {x | ∃ (j : Fin m) (e : Bool), ∃ s ∈ Icc (0 : ℝ) θ, ∃ t ∈ Icc (-1 : ℝ) 1,
    endGerm a j e (s, t) = x}

/-- The blended end zones of the rectangles `a` to the depth `θ`: the points of the blends of the
end germs at depth at most `θ`. -/
def blendZone (χ : ℝ → ℝ) (ε : ℝ) {m : ℕ} (a : Fin m → ℝ × ℝ → E3) (θ : ℝ) : Set E3 :=
  {x | ∃ (j : Fin m) (e : Bool), ∃ s ∈ Icc (0 : ℝ) θ, ∃ t ∈ Icc (-1 : ℝ) 1,
    blendGerm χ ε (endGerm a j e) (s, t) = x}

/-- The end zones to a depth at most `1` are parts of the rectangles. -/
theorem endZone_subset_arcSet {m : ℕ} (a : Fin m → ℝ × ℝ → E3) {θ : ℝ} (hθ : θ ≤ 1) :
    endZone a θ ⊆ arcSet a := by
  rintro x ⟨j, e, s, hs, t, ht, rfl⟩
  cases e
  · exact ⟨j, s, t, hs.1, hs.2.trans hθ, abs_le.2 ht, by simp [endGerm]⟩
  · exact ⟨j, 1 - s, -t, by linarith [hs.2], by linarith [hs.1], by
      rw [abs_neg]
      exact abs_le.2 ht, by simp [endGerm]⟩

/-- Rectangles whose end germs are end germs of other rectangles have their end zones among the
end zones of the others. -/
theorem endZone_subset_of_germs {m m' : ℕ} {a : Fin m → ℝ × ℝ → E3} {a' : Fin m' → ℝ × ℝ → E3}
    {θ η : ℝ} (hθ : θ ≤ η)
    (hg : ∀ j e, ∃ j' e', ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm a j e (s, t) = endGerm a' j' e' (s, t)) :
    endZone a θ ⊆ endZone a' θ := by
  rintro x ⟨j, e, s, hs, t, ht, rfl⟩
  obtain ⟨j', e', h'⟩ := hg j e
  exact ⟨j', e', s, hs, t, ht, (h' s ⟨hs.1, hs.2.trans hθ⟩ t ht).symm⟩

/-- Rectangles whose end germs are end germs of other rectangles have their blended end zones
among the blended end zones of the others. -/
theorem blendZone_subset_of_germs (χ : ℝ → ℝ) (ε : ℝ) {m m' : ℕ} {a : Fin m → ℝ × ℝ → E3}
    {a' : Fin m' → ℝ × ℝ → E3} {θ η : ℝ} (hθ : θ ≤ η)
    (hg : ∀ j e, ∃ j' e', ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm a j e (s, t) = endGerm a' j' e' (s, t)) :
    blendZone χ ε a θ ⊆ blendZone χ ε a' θ := by
  rintro x ⟨j, e, s, hs, t, ht, rfl⟩
  obtain ⟨j', e', h'⟩ := hg j e
  have hη : 0 ≤ η := hs.1.trans (hs.2.trans hθ)
  exact ⟨j', e', s, hs, t, ht, (blendGerm_congr χ ε (h' s ⟨hs.1, hs.2.trans hθ⟩ t ht)
    (h' 0 ⟨le_rfl, hη⟩ t ht)).symm⟩

/-- **The set formula for the rectangles.**  The blended rectangles sweep out the old rectangles
with their end zones to the depth `ε X` removed and the blended end zones added. -/
theorem arcSet_endBlend {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) {m : ℕ} {a : Fin m → ℝ × ℝ → E3}
    (hinj : ∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p = a j' p' → j = j' ∧ p = p') :
    arcSet (fun j => endBlend χ ε (a j) 1) =
      (arcSet a \ endZone a (ε * X)) ∪ blendZone χ ε a (ε * X) := by
  have hfalse : ∀ (j : Fin m) (s t : ℝ), s ≤ 1 / 2 →
      blendGerm χ ε (endGerm a j false) (s, t) = endBlend χ ε (a j) 1 (s, t) := fun j s t hs =>
    (endGerm_endBlend h hε hεX a j false t hs).symm
  have htrue : ∀ (j : Fin m) (s t : ℝ), s ≤ 1 / 2 →
      blendGerm χ ε (endGerm a j true) (s, t) = endBlend χ ε (a j) 1 (1 - s, -t) := fun j s t hs =>
    (endGerm_endBlend h hε hεX a j true t hs).symm
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    rcases le_or_gt s (ε * X) with hle | hgt
    · exact Or.inr ⟨j, false, s, ⟨hs0, hle⟩, t, abs_le.1 ht, hfalse j s t (by linarith)⟩
    rcases le_or_gt (1 - ε * X) s with hle' | hgt'
    · refine Or.inr ⟨j, true, 1 - s, ⟨by linarith, by linarith⟩, -t, ?_, ?_⟩
      · have := abs_le.1 ht
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · rw [htrue j (1 - s) (-t) (by linarith), sub_sub_cancel, neg_neg]
    · have hmid : endBlend χ ε (a j) 1 (s, t) = a j (s, t) :=
        endBlend_of_mem_middle h hε (a j) 1 (p := (s, t)) hgt.le hgt'.le
      refine Or.inl ⟨⟨j, s, t, hs0, hs1, ht, hmid.symm⟩, ?_⟩
      rintro ⟨j', e, s', hs', t', ht', heq⟩
      have hst : (s, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
      rw [show (fun j => endBlend χ ε (a j) 1) j (s, t) = a j (s, t) from hmid] at heq
      cases e
      · have hp' : (s', t') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨⟨hs'.1, by linarith [hs'.2]⟩, ht'⟩
        have := (hinj j' j _ hp' _ hst (by simpa [endGerm] using heq)).2
        have h1 : s' = s := congrArg Prod.fst this
        linarith [hs'.2]
      · have hp' : (1 - s', -t') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
          ⟨⟨by linarith [hs'.2], by linarith [hs'.1]⟩, by linarith [ht'.2], by linarith [ht'.1]⟩
        have := (hinj j' j _ hp' _ hst (by simpa [endGerm] using heq)).2
        have h1 : 1 - s' = s := congrArg Prod.fst this
        linarith [hs'.2]
  · rintro (⟨⟨j, s, t, hs0, hs1, ht, rfl⟩, hx⟩ | ⟨j, e, s, hs, t, ht, rfl⟩)
    · have h1 : ε * X < s := by
        by_contra hle
        exact hx ⟨j, false, s, ⟨hs0, not_lt.1 hle⟩, t, abs_le.1 ht, by simp [endGerm]⟩
      have h2 : s < 1 - ε * X := by
        by_contra hle
        have := abs_le.1 ht
        exact hx ⟨j, true, 1 - s, ⟨by linarith, by linarith [not_lt.1 hle]⟩, -t,
          ⟨by linarith [this.2], by linarith [this.1]⟩, by simp [endGerm]⟩
      exact ⟨j, s, t, hs0, hs1, ht, endBlend_of_mem_middle h hε (a j) 1 (p := (s, t)) h1.le h2.le⟩
    · cases e
      · exact ⟨j, s, t, hs.1, by linarith [hs.2], abs_le.2 ht,
          (hfalse j s t (by linarith [hs.2])).symm⟩
      · refine ⟨j, 1 - s, -t, by linarith [hs.2], by linarith [hs.1], ?_,
          (htrue j s t (by linarith [hs.2])).symm⟩
        rw [abs_neg]
        exact abs_le.2 ht

/-- **The set formula.**  The link of the blended rectangles is the old link with the end zones
to the depth `ε X` removed and the blended end zones added. -/
theorem bandSet_union_arcSet_endBlend {δ X ε : ℝ} {χ : ℝ → ℝ} (h : IsProfile δ X χ) (hε : 0 < ε)
    (hεX : ε * X ≤ 1 / 2) {k n m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) :
    bandSet b ∪ arcSet (fun j => endBlend χ ε (a j) 1) =
      ((bandSet b ∪ arcSet a) \ endZone a (ε * X)) ∪ blendZone χ ε a (ε * X) := by
  obtain ⟨-, -, -, -, hinj, hdisj, -⟩ := hp
  have hb : bandSet b \ endZone a (ε * X) = bandSet b := by
    refine sdiff_eq_left.2 (disjoint_left.2 ?_)
    rintro x ⟨i, s, t, ht, rfl⟩ hx
    obtain ⟨j, s', t', hs0, hs1, ht', heq⟩ :=
      endZone_subset_arcSet a (by linarith : ε * X ≤ 1) hx
    exact hdisj i j s t ht (s', t') ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩ heq.symm
  rw [arcSet_endBlend h hε hεX hinj, union_sdiff_distrib, hb, union_assoc]

end RelKauffmanCylinder

end Skein
