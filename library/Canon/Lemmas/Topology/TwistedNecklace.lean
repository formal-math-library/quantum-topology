/-
A Möbius band made of two rectangles is not an embedded annulus.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Complex.Circle

/-!
# A twisted necklace of two rectangles is not an annulus

Two rectangles `[0, 1] × [-1, 1]` glued along their short sides, the second time with a flip,
form a Möbius band.  `Necklace.not_twisted`: such a union in a Hausdorff space is not the image of
an injective continuous map of the annulus `Circle × [-1, 1]`.

The annulus is drawn in the plane as `1 ≤ ‖w‖ ≤ 3` (`Necklace.planeChart`), which turns the two
rectangles into continuous injective maps into the plane covering exactly that closed annulus
(`Necklace.not_twisted_plane`).  Invariance of domain is used twice.  A point of a rectangle off
the long sides `t = ±1` has a plane neighbourhood in one rectangle or in the two rectangles side
by side, so it goes to the open annulus (`Necklace.norm_mem_Ioo_of_seam`).  A point of a long
side, off the short sides, goes to one of the two boundary circles, because the inverse of the
rectangle maps an open set of the plane onto an open set
(`Necklace.norm_eq_one_or_eq_three_of_edge`).  So the modulus is constant along each long side,
and the three gluings of long sides end to end, which with the flip join all four of them, give
all four long sides the same modulus; but both boundary circles have to be covered by long sides.
-/

open Set Topology

noncomputable section

namespace Necklace

/-- A point of an open set of the plane that lies in the closed annulus `1 ≤ ‖w‖ ≤ 3` lies in the
open annulus. -/
theorem norm_mem_Ioo_of_isOpen {V : Set ℂ} (hV : IsOpen V) (hK : ∀ w ∈ V, 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3)
    {w : ℂ} (hw : w ∈ V) : 1 < ‖w‖ ∧ ‖w‖ < 3 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV w hw
  have h1 := (hK w hw).1
  have h3 := (hK w hw).2
  have hmem : ∀ r : ℝ, |r| ≤ δ / 6 → (1 + r : ℂ) * w ∈ V := by
    intro r hr
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : (1 + r : ℂ) * w - w = (r : ℂ) * w := by ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg r]
  have hnorm : ∀ r : ℝ, 0 ≤ 1 + r → ‖(1 + r : ℂ) * w‖ = (1 + r) * ‖w‖ := by
    intro r hr
    have : (1 + r : ℂ) = ((1 + r : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, this, Complex.norm_real, Real.norm_of_nonneg hr]
  constructor
  · have hr : |-(min (δ / 6) (1 / 2))| ≤ δ / 6 := by
      rw [abs_neg, abs_of_nonneg (le_min (by positivity) (by norm_num))]
      exact min_le_left _ _
    have h := (hK _ (hmem _ hr)).1
    rw [hnorm _ (by have := min_le_right (δ / 6) (1 / 2); linarith)] at h
    have hpos : 0 < min (δ / 6) (1 / 2) := lt_min (by positivity) (by norm_num)
    nlinarith
  · have hr : |δ / 6| ≤ δ / 6 := by rw [abs_of_nonneg (by positivity)]
    have h := (hK _ (hmem _ hr)).2
    rw [hnorm _ (by positivity)] at h
    have hpos : 0 < δ / 6 := by positivity
    nlinarith

/-- **Interior goes to interior.**  A continuous injective map of an open set of `ℝ × ℝ` into the
closed plane annulus `1 ≤ ‖w‖ ≤ 3` takes its values in the open annulus. -/
theorem norm_mem_Ioo_of_injOn {f : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) (hK : ∀ p ∈ U, 1 ≤ ‖f p‖ ∧ ‖f p‖ ≤ 3)
    {p : ℝ × ℝ} (hp : p ∈ U) : 1 < ‖f p‖ ∧ ‖f p‖ < 3 := by
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by simp
  have ho : IsOpen (f '' U) := Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim hU hc hi
  refine norm_mem_Ioo_of_isOpen ho ?_ (mem_image_of_mem f hp)
  rintro _ ⟨q, hq, rfl⟩
  exact hK q hq

/-- **Across a seam.**  Let `f₀`, `f₁` be continuous injective maps of the rectangle
`[0, 1] × [-1, 1]` into the closed plane annulus `1 ≤ ‖w‖ ≤ 3`, glued along the side `u = 1` of
the first and the side `u = 0` of the second, and otherwise meeting only in points of the sides
`u = 0`, `u = 1` of the first.  Then `f₀` maps the points `(u, t)` with `0 < u ≤ 1` and `|t| < 1`
into the open annulus. -/
theorem norm_mem_Ioo_of_seam {f₀ f₁ : ℝ × ℝ → ℂ}
    (hc₀ : ContinuousOn f₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hc₁ : ContinuousOn f₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hi₀ : InjOn f₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hi₁ : InjOn f₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1, f₀ (1, t) = f₁ (0, t))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (-1 : ℝ) 1, f₀ (u, t) = f₁ (u', t') → u = 0 ∨ u = 1)
    (hK₀ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 ≤ ‖f₀ p‖ ∧ ‖f₀ p‖ ≤ 3)
    (hK₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 ≤ ‖f₁ p‖ ∧ ‖f₁ p‖ ≤ 3)
    {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    1 < ‖f₀ (u, t)‖ ∧ ‖f₀ (u, t)‖ < 3 := by
  classical
  -- the two rectangles side by side
  set G : ℝ × ℝ → ℂ := fun p => if p.1 ≤ 1 then f₀ p else f₁ (p.1 - 1, p.2) with hG
  have hG₀ : ∀ p : ℝ × ℝ, p.1 ≤ 1 → G p = f₀ p := fun p hp => if_pos hp
  have hG₁ : ∀ p : ℝ × ℝ, 1 ≤ p.1 → p.2 ∈ Icc (-1 : ℝ) 1 → G p = f₁ (p.1 - 1, p.2) := by
    intro p hp hp2
    rcases hp.eq_or_lt with h | h
    · rw [hG₀ p h.ge, ← h, sub_self, ← hj p.2 hp2, h]
    · exact if_neg (not_le.mpr h)
  have hmem₁ : ∀ p ∈ Icc (1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1,
      ((p.1 - 1, p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, hb⟩
    exact ⟨⟨by simpa using ha1, by simp only; linarith⟩, hb⟩
  have hcG₀ : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    hc₀.congr fun p hp => hG₀ p hp.1.2
  have hcG₁ : ContinuousOn G (Icc (1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1) := by
    refine (hc₁.comp (f := fun p : ℝ × ℝ => (p.1 - 1, p.2)) (by fun_prop) hmem₁).congr ?_
    exact fun p hp => hG₁ p hp.1.1 hp.2
  have hU : IsOpen (Ioo (0 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  have hsub : Ioo (0 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1 ⊆
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∪ Icc (1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, hb⟩
    rcases le_total a 1 with h | h
    · exact Or.inl ⟨⟨ha1.le, h⟩, Ioo_subset_Icc_self hb⟩
    · exact Or.inr ⟨⟨h, ha2.le⟩, Ioo_subset_Icc_self hb⟩
  have hcG : ContinuousOn G (Ioo (0 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1) :=
    (hcG₀.union_of_isClosed hcG₁ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)).mono hsub
  -- a point of the first rectangle and a point beyond the seam have different images
  have hcross : ∀ p ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1,
      p.1 ≤ 1 → 1 < q.1 → G p ≠ G q := by
    rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, hb⟩ ⟨a', b'⟩ ⟨⟨ha1', ha2'⟩, hb'⟩ hp hq h
    simp only at hp hq
    have hb1 := Ioo_subset_Icc_self hb
    have hb1' := Ioo_subset_Icc_self hb'
    have hq' : ((a' - 1, b') : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by simp only; linarith, by simp only; linarith⟩, hb1'⟩
    rw [hG₀ _ hp, hG₁ _ hq.le hb1'] at h
    rcases hne a ⟨ha1.le, hp⟩ b hb1 (a' - 1) hq'.1 b' hb1' h with h0 | h1
    · exact ha1.ne' h0
    · subst h1
      rw [hj b hb1] at h
      have h2 := (Prod.mk.inj (hi₁ (x₁ := (0, b)) ⟨⟨le_rfl, zero_le_one⟩, hb1⟩ hq' h)).1
      linarith
  have hiG : InjOn G (Ioo (0 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1) := by
    intro p hp q hq h
    rcases le_or_gt p.1 1 with hp1 | hp1 <;> rcases le_or_gt q.1 1 with hq1 | hq1
    · rw [hG₀ p hp1, hG₀ q hq1] at h
      exact hi₀ ⟨⟨hp.1.1.le, hp1⟩, Ioo_subset_Icc_self hp.2⟩
        ⟨⟨hq.1.1.le, hq1⟩, Ioo_subset_Icc_self hq.2⟩ h
    · exact absurd h (hcross p hp q hq hp1 hq1)
    · exact absurd h.symm (hcross q hq p hp hq1 hp1)
    · rw [hG₁ p hp1.le (Ioo_subset_Icc_self hp.2), hG₁ q hq1.le (Ioo_subset_Icc_self hq.2)] at h
      have := hi₁ (hmem₁ p ⟨⟨hp1.le, hp.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩)
        (hmem₁ q ⟨⟨hq1.le, hq.1.2.le⟩, Ioo_subset_Icc_self hq.2⟩) h
      obtain ⟨h1, h2⟩ := Prod.mk.inj this
      exact Prod.ext (by linarith) h2
  have hKG : ∀ p ∈ Ioo (0 : ℝ) 2 ×ˢ Ioo (-1 : ℝ) 1, 1 ≤ ‖G p‖ ∧ ‖G p‖ ≤ 3 := by
    intro p hp
    rcases le_or_gt p.1 1 with hp1 | hp1
    · rw [hG₀ p hp1]
      exact hK₀ p ⟨⟨hp.1.1.le, hp1⟩, Ioo_subset_Icc_self hp.2⟩
    · rw [hG₁ p hp1.le (Ioo_subset_Icc_self hp.2)]
      exact hK₁ _ (hmem₁ p ⟨⟨hp1.le, hp.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩)
  have h := norm_mem_Ioo_of_injOn hU hcG hiG hKG (p := (u, t)) ⟨⟨hu.1, by linarith [hu.2]⟩, ht⟩
  rwa [hG₀ _ hu.2] at h

/-- **Boundary goes to boundary.**  Let `f` be a continuous injective map of the rectangle
`[0, 1] × [-1, 1]` into the plane.  A point of the rectangle whose image has an open neighbourhood
inside the image of the rectangle is an interior point of the rectangle. -/
theorem mem_interior_of_isOpen_of_subset_image {f : ℝ × ℝ → ℂ}
    (hc : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hi : InjOn f (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) {V : Set ℂ} (hV : IsOpen V)
    (hVf : V ⊆ f '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hpV : f p ∈ V) :
    p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  -- a continuous left inverse of `f` on the rectangle
  obtain ⟨g, hg⟩ : ∃ g : C(ℂ, ℝ × ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g (f q) = q := by
    have : CompactSpace (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have hfc : Continuous fun q : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 => f q := hc.domRestrict
    have hfi : Function.Injective fun q : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 => f q :=
      fun x y h => Subtype.ext (hi x.2 y.2 h)
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' (hfc.isClosedEmbedding hfi)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ℝ × ℝ))
    exact ⟨g, fun q hq => congrFun hg ⟨q, hq⟩⟩
  have hgi : InjOn g V := by
    intro z hz z' hz' h
    obtain ⟨q, hq, rfl⟩ := hVf hz
    obtain ⟨q', hq', rfl⟩ := hVf hz'
    rw [hg q hq, hg q' hq'] at h
    rw [h]
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by simp
  have ho : IsOpen (g '' V) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim hV g.continuous.continuousOn hgi
  have hsub : g '' V ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hVf hz
    rwa [hg q hq]
  have hmem : p ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    interior_maximal hsub ho ⟨f p, hpV, hg p hp⟩
  rwa [interior_prod_eq, interior_Icc, interior_Icc] at hmem

/-- A continuous function on `[0, 1]` with no other values than `1` and `3` on the open interval
is constant. -/
theorem eq_of_eq_one_or_eq_three {m : ℝ → ℝ} (hm : ContinuousOn m (Icc (0 : ℝ) 1))
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, m u = 1 ∨ m u = 3) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : m u = m v := by
  have hcl : ∀ u ∈ Icc (0 : ℝ) 1, m u = 1 ∨ m u = 3 := by
    have hmaps : MapsTo m (Ioo (0 : ℝ) 1) {1, 3} := fun u hu => h u hu
    have h2 := hmaps.closure_of_continuousOn (by rwa [closure_Ioo zero_ne_one])
    rw [closure_Ioo zero_ne_one, (Set.toFinite _).isClosed.closure_eq] at h2
    exact fun u hu => h2 hu
  by_contra hne
  have h2 : (2 : ℝ) ∈ uIcc (m u) (m v) := by
    rcases hcl u hu with h1 | h1 <;> rcases hcl v hv with h3 | h3 <;> rw [h1, h3] at hne ⊢
    · exact absurd rfl hne
    · exact mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
    · exact mem_uIcc.mpr (Or.inr ⟨by norm_num, by norm_num⟩)
    · exact absurd rfl hne
  obtain ⟨w, hw, hw2⟩ := intermediate_value_uIcc (hm.mono (uIcc_subset_Icc hu hv)) h2
  rcases hcl w (uIcc_subset_Icc hu hv hw) with h1 | h1 <;> linarith

/-- **Free edges go to the boundary circles.**  Let the closed plane annulus `1 ≤ ‖w‖ ≤ 3` be the
union of the images of the rectangle `[0, 1] × [-1, 1]` under two continuous maps `f₀`, `f₁`, the
first of them injective, and let `(u, τ)` with `τ = ±1` be a point of a long side of the rectangle
whose image under `f₀` is not a value of `f₁` on the rectangle.  Then that image has modulus `1`
or `3`. -/
theorem norm_eq_one_or_eq_three_of_edge {f₀ f₁ : ℝ × ℝ → ℂ}
    (hc₀ : ContinuousOn f₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hc₁ : ContinuousOn f₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hi₀ : InjOn f₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hr : f₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ f₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3})
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hne : f₀ (u, τ) ∉ f₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    ‖f₀ (u, τ)‖ = 1 ∨ ‖f₀ (u, τ)‖ = 3 := by
  have hτ' : τ ∈ Icc (-1 : ℝ) 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hK : 1 ≤ ‖f₀ (u, τ)‖ ∧ ‖f₀ (u, τ)‖ ≤ 3 :=
    hr.subset (Or.inl (mem_image_of_mem f₀ (mk_mem_prod hu hτ')))
  by_contra hcon
  rw [not_or] at hcon
  have hV : IsOpen ({w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 3} ∩ (f₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))ᶜ) :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hc₁).isClosed.isOpen_compl
  have hVf : {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 3} ∩ (f₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))ᶜ ⊆
      f₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro w ⟨⟨h1, h3⟩, hw⟩
    exact (hr.superset (show 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3 from ⟨h1.le, h3.le⟩)).resolve_right hw
  have hmem := mem_interior_of_isOpen_of_subset_image hc₀ hi₀ hV hVf (mk_mem_prod hu hτ')
    ⟨⟨lt_of_le_of_ne hK.1 (Ne.symm hcon.1), lt_of_le_of_ne hK.2 hcon.2⟩, hne⟩
  have h2 : τ ∈ Ioo (-1 : ℝ) 1 := hmem.2
  rcases hτ with rfl | rfl
  · exact lt_irrefl _ h2.2
  · exact lt_irrefl _ h2.1

/-- **A twisted necklace of two rectangles is not the plane annulus.**  Two continuous injective
maps `T₀`, `T₁` of the rectangle `[0, 1] × [-1, 1]` into the plane, glued along their short sides
the second time with a flip (`T₀ (1, t) = T₁ (0, t)` and `T₁ (1, t) = T₀ (0, -t)`) and with no
other common points, do not cover exactly the closed annulus `1 ≤ ‖w‖ ≤ 3`. -/
theorem not_twisted_plane (T₀ T₁ : ℝ × ℝ → ℂ)
    (hc₀ : ContinuousOn T₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hc₁ : ContinuousOn T₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hi₀ : InjOn T₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hi₁ : InjOn T₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1, T₀ (1, t) = T₁ (0, t))
    (hj' : ∀ t ∈ Icc (-1 : ℝ) 1, T₁ (1, t) = T₀ (0, -t))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (-1 : ℝ) 1, T₀ (u, t) = T₁ (u', t') → u = 0 ∨ u = 1)
    (hr : T₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ T₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3}) : False := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hK₀ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 ≤ ‖T₀ p‖ ∧ ‖T₀ p‖ ≤ 3 :=
    fun p hp => hr.subset (Or.inl (mem_image_of_mem T₀ hp))
  have hK₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 ≤ ‖T₁ p‖ ∧ ‖T₁ p‖ ≤ 3 :=
    fun p hp => hr.subset (Or.inr (mem_image_of_mem T₁ hp))
  -- common points lie on the short sides of the second rectangle as well
  have hne' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (-1 : ℝ) 1, T₀ (u, t) = T₁ (u', t') → u' = 0 ∨ u' = 1 := by
    intro u hu t ht u' hu' t' ht' h
    rcases hne u hu t ht u' hu' t' ht' h with rfl | rfl
    · have h1 := hj' (-t) (hneg t ht)
      rw [neg_neg] at h1
      exact Or.inr (Prod.mk.inj (hi₁ (x₁ := (1, -t)) ⟨h11, hneg t ht⟩ ⟨hu', ht'⟩
        (h1.trans h))).1.symm
    · exact Or.inl (Prod.mk.inj (hi₁ (x₁ := (0, t)) ⟨h01, ht⟩ ⟨hu', ht'⟩
        ((hj t ht).symm.trans h))).1.symm
  -- the first rectangle turned over
  have hflip : MapsTo (fun p : ℝ × ℝ => (p.1, -p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun p hp => ⟨hp.1, hneg _ hp.2⟩
  have hc₀' : ContinuousOn (fun p : ℝ × ℝ => T₀ (p.1, -p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    hc₀.comp (f := fun p : ℝ × ℝ => (p.1, -p.2)) (by fun_prop) hflip
  have hi₀' : InjOn (fun p : ℝ × ℝ => T₀ (p.1, -p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro p hp q hq h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hi₀ (hflip hp) (hflip hq) h)
    exact Prod.ext h1 (neg_injective h2)
  -- points off the long sides go to the open annulus
  have hint₀ : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, 1 < ‖T₀ (u, t)‖ ∧ ‖T₀ (u, t)‖ < 3 :=
    fun u hu t ht => norm_mem_Ioo_of_seam hc₀ hc₁ hi₀ hi₁ hj hne hK₀ hK₁ hu ht
  have hint₁ : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, 1 < ‖T₁ (u, t)‖ ∧ ‖T₁ (u, t)‖ < 3 :=
    fun u hu t ht => norm_mem_Ioo_of_seam hc₁ hc₀' hi₁ hi₀' hj'
      (fun u hu t ht u' hu' t' ht' h => hne' u' hu' (-t') (hneg t' ht') u hu t ht h.symm)
      hK₁ (fun p hp => hK₀ _ (hflip hp)) hu ht
  have hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      (1 < ‖T₀ (u, t)‖ ∧ ‖T₀ (u, t)‖ < 3) ∧ (1 < ‖T₁ (u, t)‖ ∧ ‖T₁ (u, t)‖ < 3) := by
    intro u hu t ht
    rcases hu.1.eq_or_lt with rfl | hpos
    · constructor
      · have h1 := hj' (-t) (hneg t (Ioo_subset_Icc_self ht))
        rw [neg_neg] at h1
        rw [← h1]
        exact hint₁ 1 ⟨one_pos, le_rfl⟩ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · rw [← hj t (Ioo_subset_Icc_self ht)]
        exact hint₀ 1 ⟨one_pos, le_rfl⟩ t ht
    · exact ⟨hint₀ u ⟨hpos, hu.2⟩ t ht, hint₁ u ⟨hpos, hu.2⟩ t ht⟩
  -- the long sides go to the boundary circles, each to one of them
  have hedge₀ : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖T₀ (u, τ)‖ = ‖T₀ (v, τ)‖ := by
    intro τ hτ u hu v hv
    have hτ' : τ ∈ Icc (-1 : ℝ) 1 := by rcases hτ with rfl | rfl <;> assumption
    refine eq_of_eq_one_or_eq_three (m := fun u => ‖T₀ (u, τ)‖) ?_ ?_ hu hv
    · exact (hc₀.comp (f := fun u : ℝ => (u, τ)) (by fun_prop) fun u hu => ⟨hu, hτ'⟩).norm
    · intro w hw
      refine norm_eq_one_or_eq_three_of_edge hc₀ hc₁ hi₀ hr (Ioo_subset_Icc_self hw) hτ ?_
      rintro ⟨⟨u', t'⟩, hq, h⟩
      rcases hne w (Ioo_subset_Icc_self hw) τ hτ' u' hq.1 t' hq.2 h.symm with h0 | h0
      · exact hw.1.ne' h0
      · exact hw.2.ne h0
  have hedge₁ : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ‖T₁ (u, τ)‖ = ‖T₁ (v, τ)‖ := by
    intro τ hτ u hu v hv
    have hτ' : τ ∈ Icc (-1 : ℝ) 1 := by rcases hτ with rfl | rfl <;> assumption
    refine eq_of_eq_one_or_eq_three (m := fun u => ‖T₁ (u, τ)‖) ?_ ?_ hu hv
    · exact (hc₁.comp (f := fun u : ℝ => (u, τ)) (by fun_prop) fun u hu => ⟨hu, hτ'⟩).norm
    · intro w hw
      refine norm_eq_one_or_eq_three_of_edge hc₁ hc₀ hi₁ (by rwa [union_comm])
        (Ioo_subset_Icc_self hw) hτ ?_
      rintro ⟨⟨u', t'⟩, hq, h⟩
      rcases hne' u' hq.1 t' hq.2 w (Ioo_subset_Icc_self hw) τ hτ' h with h0 | h0
      · exact hw.1.ne' h0
      · exact hw.2.ne h0
  -- the gluing puts all four long sides on the same circle
  have hall : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ u ∈ Icc (0 : ℝ) 1,
      ‖T₀ (u, τ)‖ = ‖T₀ (1, 1)‖ ∧ ‖T₁ (u, τ)‖ = ‖T₀ (1, 1)‖ := by
    have h1 : ∀ u ∈ Icc (0 : ℝ) 1, ‖T₁ (u, 1)‖ = ‖T₀ (1, 1)‖ := fun u hu => by
      rw [hedge₁ 1 (Or.inl rfl) u hu 0 h01, hj 1 hp1]
    have h2 : ∀ u ∈ Icc (0 : ℝ) 1, ‖T₀ (u, -1)‖ = ‖T₀ (1, 1)‖ := fun u hu => by
      rw [hedge₀ (-1) (Or.inr rfl) u hu 0 h01, ← hj' 1 hp1, h1 1 h11]
    have h3 : ∀ u ∈ Icc (0 : ℝ) 1, ‖T₁ (u, -1)‖ = ‖T₀ (1, 1)‖ := fun u hu => by
      rw [hedge₁ (-1) (Or.inr rfl) u hu 0 h01, ← hj (-1) hm1, h2 1 h11]
    rintro τ (rfl | rfl) u hu
    · exact ⟨hedge₀ 1 (Or.inl rfl) u hu 1 h11, h1 u hu⟩
    · exact ⟨h2 u hu, h3 u hu⟩
  -- so both boundary circles have the modulus of the long sides
  have hkey : ∀ w : ℂ, ‖w‖ = 1 ∨ ‖w‖ = 3 → ‖w‖ = ‖T₀ (1, 1)‖ := by
    intro w hw
    have hwK : w ∈ {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3} := by
      rcases hw with h | h <;> exact ⟨by linarith, by linarith⟩
    have hτ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (T₀ (u, t) = w ∨ T₁ (u, t) = w) →
        t = 1 ∨ t = -1 := by
      intro u hu t ht h
      by_contra hcon
      rw [not_or] at hcon
      have ht' : t ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm hcon.2), lt_of_le_of_ne ht.2 hcon.1⟩
      have h4 := hint u hu t ht'
      rcases h with h | h <;> rw [h] at h4 <;> rcases hw with h5 | h5 <;> rw [h5] at h4
      · exact lt_irrefl _ h4.1.1
      · exact lt_irrefl _ h4.1.2
      · exact lt_irrefl _ h4.2.1
      · exact lt_irrefl _ h4.2.2
    rw [← hr] at hwK
    rcases hwK with ⟨⟨u, t⟩, hp, rfl⟩ | ⟨⟨u, t⟩, hp, rfl⟩
    · exact (hall t (hτ u hp.1 t hp.2 (Or.inl rfl)) u hp.1).1
    · exact (hall t (hτ u hp.1 t hp.2 (Or.inr rfl)) u hp.1).2
  have e1 := hkey 1 (Or.inl (by simp))
  have e3 := hkey 3 (Or.inr (by simp))
  rw [← e3] at e1
  simp at e1

/-- The annulus `Circle × [-1, 1]` drawn in the plane: the point `(z, t)` goes to `(2 + t) z`, of
modulus `2 + t`. -/
def planeChart (a : Circle × Icc (-1 : ℝ) 1) : ℂ := ((2 + (a.2 : ℝ) : ℝ) : ℂ) * (a.1 : ℂ)

/-- The plane drawing of the annulus is continuous. -/
theorem continuous_planeChart : Continuous planeChart := by
  unfold planeChart
  fun_prop

/-- The point `(z, t)` of the annulus is drawn at distance `2 + t` from the origin. -/
theorem norm_planeChart (a : Circle × Icc (-1 : ℝ) 1) : ‖planeChart a‖ = 2 + (a.2 : ℝ) := by
  rw [planeChart, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
  linarith [a.2.2.1]

/-- The plane drawing of the annulus is injective. -/
theorem injective_planeChart : Function.Injective planeChart := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  have hn := congrArg norm h
  rw [norm_planeChart, norm_planeChart] at hn
  have ht : t = t' := Subtype.ext (by simpa using hn)
  subst ht
  have h0 : ((2 + (t : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    linarith [t.2.1]
  exact Prod.ext (Circle.ext (mul_left_cancel₀ h0 h)) rfl

/-- The plane drawing of the annulus fills the closed annulus `1 ≤ ‖w‖ ≤ 3`. -/
theorem range_planeChart : range planeChart = {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    change 1 ≤ ‖planeChart a‖ ∧ ‖planeChart a‖ ≤ 3
    rw [norm_planeChart]
    exact ⟨by linarith [a.2.2.1], by linarith [a.2.2.2]⟩
  · rintro ⟨h1, h3⟩
    have hw : (‖w‖ : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      linarith
    have hmem : w / (‖w‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self]
      linarith
    refine ⟨(⟨w / (‖w‖ : ℂ), hmem⟩, ⟨‖w‖ - 2, by constructor <;> linarith⟩), ?_⟩
    change ((2 + (‖w‖ - 2) : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) = w
    rw [add_sub_cancel, mul_div_cancel₀ _ hw]

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- **A twisted necklace of two rectangles is not an annulus.**  Let `ρ₀`, `ρ₁` be continuous
injective maps of the rectangle `[0, 1] × [-1, 1]` into a Hausdorff space, glued along their
short sides, the second time with a flip: `ρ₀ (1, t) = ρ₁ (0, t)` and `ρ₁ (1, t) = ρ₀ (0, -t)`,
and with no other common points.  Then the union of the two rectangles, a Möbius band, is not the
image of an injective continuous map of the annulus `Circle × [-1, 1]`. -/
theorem not_twisted (α : C(Circle × Icc (-1 : ℝ) 1, X)) (hα : Function.Injective α)
    (ρ₀ ρ₁ : ℝ × ℝ → X)
    (hc₀ : ContinuousOn ρ₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hc₁ : ContinuousOn ρ₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hi₀ : InjOn ρ₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hi₁ : InjOn ρ₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hj : ∀ t ∈ Icc (-1 : ℝ) 1, ρ₀ (1, t) = ρ₁ (0, t))
    (hj' : ∀ t ∈ Icc (-1 : ℝ) 1, ρ₁ (1, t) = ρ₀ (0, -t))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ∀ t' ∈ Icc (-1 : ℝ) 1, ρ₀ (u, t) = ρ₁ (u', t') → u = 0 ∨ u = 1)
    (hr : ρ₀ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ ρ₁ '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      range α) : False := by
  have hemb : IsClosedEmbedding α := α.continuous.isClosedEmbedding hα
  have : Nonempty (Circle × Icc (-1 : ℝ) 1) := ⟨(1, ⟨0, by norm_num⟩)⟩
  -- the inverse of `α` followed by the plane drawing of the annulus
  have hτα : ∀ a, planeChart (Function.invFun α (α a)) = planeChart a := fun a => by
    rw [Function.leftInverse_invFun hα a]
  have hτc : ContinuousOn (fun x => planeChart (Function.invFun α x)) (range α) := by
    refine continuous_planeChart.comp_continuousOn ?_
    rw [hemb.isInducing.continuousOn_iff]
    refine continuousOn_id.congr ?_
    rintro _ ⟨a, rfl⟩
    simp [Function.leftInverse_invFun hα a]
  have hτi : InjOn (fun x => planeChart (Function.invFun α x)) (range α) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    simp only [hτα] at h
    rw [injective_planeChart h]
  have hτr : (fun x => planeChart (Function.invFun α x)) '' range α =
      {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3} := by
    rw [← range_comp, ← range_planeChart]
    exact congrArg range (funext hτα)
  have hm₀ : MapsTo ρ₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (range α) :=
    fun p hp => hr.subset (Or.inl (mem_image_of_mem ρ₀ hp))
  have hm₁ : MapsTo ρ₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (range α) :=
    fun p hp => hr.subset (Or.inr (mem_image_of_mem ρ₁ hp))
  refine not_twisted_plane (fun p => planeChart (Function.invFun α (ρ₀ p)))
    (fun p => planeChart (Function.invFun α (ρ₁ p))) (hτc.comp hc₀ hm₀) (hτc.comp hc₁ hm₁)
    (hτi.comp hi₀ hm₀) (hτi.comp hi₁ hm₁) (fun t ht => by rw [hj t ht])
    (fun t ht => by rw [hj' t ht]) ?_ ?_
  · intro u hu t ht u' hu' t' ht' h
    exact hne u hu t ht u' hu' t' ht' (hτi (hm₀ ⟨hu, ht⟩) (hm₁ ⟨hu', ht'⟩) h)
  · rw [← hτr, ← hr, image_union, image_image, image_image]

end Necklace
