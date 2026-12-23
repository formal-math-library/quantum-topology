import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabTransport
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.ThinSlabs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption

/-!
# Slabs of a body and of what is left when it is halved

A body is halved along slabs: the open middle halves of the slabs are taken out, and the faces of
the middle halves join the surface. If slabs cut what is left into balls, then they can be moved
off the faces, and with the middle halves they cut the body into balls.

Route: a face and the band of the rim over it form a disc in the new surface. The face is shrunk
in this disc into a small disc that the rims of thinned slabs miss; the motion of the surface is
extended over the body by a collar and carries the slabs off the face.

## Main results

* `Canon.SlabsInBody.exists_slabs_of_halved`
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology unitInterval

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- The disc of radius two. -/
private abbrev BigDisc : Type := closedBall (0 : E2) 2

/-- A family of self homeomorphisms of the disc of radius two, fixed on its circle, from the
identity to one that takes the unit disc into a given disc inside it. -/
private theorem exists_discShrink {a : E2} {ρ : ℝ} (hρ : 0 < ρ) (haρ : ‖a‖ + ρ ≤ 1) :
    ∃ f : I → BigDisc → BigDisc, Continuous (fun p : I × BigDisc => f p.1 p.2) ∧
      (∀ s, Bijective (f s)) ∧ (∀ v, f 0 v = v) ∧
      (∀ s (v : BigDisc), ‖(v : E2)‖ = 2 → f s v = v) ∧
      ∀ v : BigDisc, ‖(v : E2)‖ ≤ 1 → (f 1 v : E2) ∈ closedBall a ρ := by
  set α := 1 - ρ
  have hα : 0 ≤ α := by linarith [norm_nonneg a]
  -- the level `u` of a point, the factor and the radius at a level
  set k : I → ℝ → ℝ := fun s u => 1 - (s : ℝ) * α * (2 / u - 1)
  set F : I → E2 → E2 := fun s v =>
    ((2 - max 1 ‖v‖) * s) • a + k s (max 1 ‖v‖) • v
  have hu : ∀ v : BigDisc, max 1 ‖(v : E2)‖ ∈ Icc (1 : ℝ) 2 := fun v =>
    ⟨le_max_left _ _, max_le one_le_two (mem_closedBall_zero_iff.1 v.2)⟩
  have hk : ∀ (s : I) {u : ℝ}, 1 ≤ u → 0 < k s u ∧ k s u * u = (1 + s * α) * u - 2 * (s * α) := by
    intro s u h1
    refine ⟨?_, ?_⟩
    · have h2 : 2 / u - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
        linarith
      have h3 : (s : ℝ) * α ≤ α := mul_le_of_le_one_left hα s.2.2
      have h4 : (s : ℝ) * α * (2 / u - 1) ≤ s * α * 1 :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg s.2.1 hα)
      simp only [k]
      linarith
    · simp only [k]
      field_simp
      ring
  have hb : ∀ s : I, ‖(s : ℝ) • a‖ ≤ s * α := fun s => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    exact mul_le_mul_of_nonneg_left (by linarith) s.2.1
  have hmap : ∀ (s : I) (v : BigDisc), F s v ∈ closedBall (0 : E2) 2 := fun s v => by
    obtain ⟨h1, h2⟩ := hu v
    obtain ⟨hk0, hkr⟩ := hk s h1
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [mul_smul, norm_smul_of_nonneg (sub_nonneg.2 h2), norm_smul_of_nonneg hk0.le]
    have h3 := mul_le_mul_of_nonneg_left (hb s) (sub_nonneg.2 h2)
    have h4 := mul_le_mul_of_nonneg_left (le_max_right 1 ‖(v : E2)‖) hk0.le
    nlinarith
  refine ⟨fun s v => ⟨F s v, hmap s v⟩, Continuous.subtype_mk ?_ _, fun s => ⟨fun v w h => ?_,
    fun w => ?_⟩, fun v => ?_, fun s v hv => ?_, fun v hv => ?_⟩
  · have hm : Continuous fun p : I × BigDisc => max 1 ‖(p.2 : E2)‖ := by fun_prop
    have hne : ∀ p : I × BigDisc, max 1 ‖(p.2 : E2)‖ ≠ 0 := fun p =>
      (zero_lt_one.trans_le (le_max_left _ _)).ne'
    exact (((continuous_const.sub hm).mul (by fun_prop)).smul continuous_const).add
      ((continuous_const.sub (((by fun_prop : Continuous fun p : I × BigDisc => (p.1 : ℝ)).mul
        continuous_const).mul ((continuous_const.div hm hne).sub continuous_const))).smul
          (by fun_prop))
  · -- the circles of the levels are nested
    have h' : F s v = F s w := congrArg Subtype.val h
    suffices key : ∀ v w : BigDisc, F s v = F s w → max 1 ‖(v : E2)‖ < max 1 ‖(w : E2)‖ → False by
      rcases lt_trichotomy (max 1 ‖(v : E2)‖) (max 1 ‖(w : E2)‖) with hlt | heq | hlt
      · exact (key v w h' hlt).elim
      · simp only [F, heq] at h'
        exact Subtype.ext (smul_right_injective E2 (hk s (le_max_left _ _)).1.ne'
          (add_left_cancel h'))
      · exact (key w v h'.symm hlt).elim
    intro v w h hlt
    obtain ⟨h1, -⟩ := hu v
    obtain ⟨hk0, hkr⟩ := hk s h1
    set u := max 1 ‖(v : E2)‖ with hudef
    set u' := max 1 ‖(w : E2)‖ with hu'def
    have hw : ‖(w : E2)‖ = u' := by
      rcases max_choice 1 ‖(w : E2)‖ with he | he
      · exact absurd (he ▸ hlt) (not_lt.2 h1)
      · exact he.symm
    obtain ⟨hk0', hkr'⟩ := hk s (h1.trans hlt.le)
    have e : k s u' • (w : E2) = (u' - u) • ((s : ℝ) • a) + k s u • (v : E2) := by
      simp only [F, ← hudef, ← hu'def] at h
      linear_combination (norm := module) (-(1 : ℝ)) • h
    have e' := (congrArg norm e).trans_le (norm_add_le _ _)
    rw [norm_smul_of_nonneg hk0'.le, norm_smul_of_nonneg hk0.le,
      norm_smul_of_nonneg (sub_nonneg.2 hlt.le), hw, hkr'] at e'
    have h3 := mul_le_mul_of_nonneg_left (hb s) (sub_nonneg.2 hlt.le)
    have h4 : k s u * ‖(v : E2)‖ ≤ k s u * u :=
      mul_le_mul_of_nonneg_left (hudef ▸ le_max_right _ _) hk0.le
    nlinarith
  · -- every point is on the circle of some level
    have hw := mem_closedBall_zero_iff.1 w.2
    rcases le_or_gt ‖(w : E2) - (s : ℝ) • a‖ (k s 1) with hle | hgt
    · obtain ⟨hk0, -⟩ := hk s le_rfl
      have hn : ‖(k s 1)⁻¹ • ((w : E2) - (s : ℝ) • a)‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk0, inv_mul_le_iff₀ hk0, mul_one]
        exact hle
      refine ⟨⟨_, mem_closedBall_zero_iff.2 (hn.trans one_le_two)⟩, Subtype.ext ?_⟩
      simp only [F, max_eq_left hn, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]
      norm_num
    · set φ : ℝ → ℝ := fun u => ‖(w : E2) - ((2 - u) * s) • a‖ - ((1 + s * α) * u - 2 * (s * α))
      have h0 : (0 : ℝ) ∈ Icc (φ 2) (φ 1) := by
        have := (hk s le_rfl).2
        constructor
        · simp only [φ, sub_self, zero_mul, zero_smul, sub_zero]
          linarith
        · have e : ((2 - 1 : ℝ) * s) • a = (s : ℝ) • a := by norm_num
          simp only [φ, e]
          linarith
      obtain ⟨u, ⟨hu1, hu2⟩, hφ⟩ := intermediate_value_Icc' one_le_two
        (by fun_prop : Continuous φ).continuousOn h0
      obtain ⟨hk0, hkr⟩ := hk s hu1
      have hn : ‖(k s u)⁻¹ • ((w : E2) - ((2 - u) * s) • a)‖ = u := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk0, inv_mul_eq_iff_eq_mul₀ hk0.ne']
        simp only [φ] at hφ
        linarith
      refine ⟨⟨_, mem_closedBall_zero_iff.2 (hn.trans_le hu2)⟩, Subtype.ext ?_⟩
      simp only [F, hn, max_eq_right hu1, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]
      abel
  · exact Subtype.ext (by simp [F, k])
  · exact Subtype.ext (by simp [F, k, hv])
  · show F 1 v ∈ closedBall a ρ
    have e : F 1 v - a = ρ • (v : E2) := by
      simp only [F, k, α, max_eq_left hv, Icc.coe_one]
      module
    rw [mem_closedBall, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le hv

/-- A disc in a collared closed set is shrunk by a homeomorphism of the space, which fixes the
rest of the set. -/
private theorem exists_shrink_collar {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {A : Set M} (hA : IsClosed A) {c : A × Ico (0 : ℝ) 1 → M} (hc : Topology.IsOpenEmbedding c)
    (hc0 : ∀ x : A, c (x, ⟨0, left_mem_Ico.2 one_pos⟩) = x) {D : BigDisc → A}
    (hD : Topology.IsClosedEmbedding D) (hDo : IsOpen (D '' {v | ‖(v : E2)‖ < 2}))
    {a : E2} {ρ : ℝ} (hρ : 0 < ρ) (haρ : ‖a‖ + ρ ≤ 1) :
    ∃ h : M ≃ₜ M, (∀ x, (h x ∈ A ↔ x ∈ A)) ∧ (∀ x : A, x ∉ range D → h x = x) ∧
      ∀ v : BigDisc, ‖(v : E2)‖ ≤ 1 →
        ∃ v' : BigDisc, (v' : E2) ∈ closedBall a ρ ∧ h (D v) = D v' := by
  classical
  obtain ⟨f, hfc, hfb, hf0, hf2, hf1⟩ := exists_discShrink hρ haρ
  set Φ : I → A → A := fun s x => if hx : x ∈ range D then D (f s hx.choose) else x
  have hΦD : ∀ s v, Φ s (D v) = D (f s v) := fun s v => by
    simp only [Φ, dif_pos (mem_range_self (f := D) v)]
    rw [hD.injective (mem_range_self (f := D) v).choose_spec]
  have hΦo : ∀ s x, x ∉ range D → Φ s x = x := fun s x hx => dif_neg hx
  have hΦ2 : ∀ s x, x ∉ D '' {v | ‖(v : E2)‖ < 2} → Φ s x = x := fun s x hx => by
    by_cases hx' : x ∈ range D
    · obtain ⟨v, rfl⟩ := hx'
      rw [hΦD, hf2 s v ((mem_closedBall_zero_iff.1 v.2).eq_or_lt.resolve_right
        fun hlt => hx ⟨v, hlt, rfl⟩)]
    · exact hΦo s x hx'
  have hΦc : Continuous fun p : I × A => Φ p.1 p.2 := by
    rw [← continuousOn_univ,
      ← (show (univ ×ˢ range D) ∪ (univ ×ˢ (D '' {v | ‖(v : E2)‖ < 2})ᶜ) = (univ : Set (I × A)) from
        eq_univ_of_forall fun p => (em (p.2 ∈ range D)).imp (fun h => ⟨trivial, h⟩)
          fun h => ⟨trivial, fun h' => h (image_subset_range _ _ h')⟩)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hD.isClosed_range)
      (isClosed_univ.prod hDo.isClosed_compl)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((hD.continuous.comp (hfc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (hD.isEmbedding.toHomeomorph.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)))))).congr
        fun p => ?_
      obtain ⟨⟨s, x⟩, hp⟩ := p
      obtain ⟨v, hv⟩ : x ∈ range D := hp.2
      subst hv
      show D (f s (hD.isEmbedding.toHomeomorph.symm ⟨D v, _⟩)) = Φ s (D v)
      rw [show hD.isEmbedding.toHomeomorph.symm ⟨D v, _⟩ = v from
        hD.isEmbedding.toHomeomorph.symm_apply_apply v, hΦD]
    · exact continuousOn_snd.congr fun p hp => hΦ2 p.1 p.2 hp.2
  have hΦb : ∀ s, Bijective (Φ s) := fun s => by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ range D <;> by_cases hy : y ∈ range D
      · obtain ⟨v, rfl⟩ := hx
        obtain ⟨w, rfl⟩ := hy
        rw [hΦD, hΦD] at h
        rw [(hfb s).1 (hD.injective h)]
      · obtain ⟨v, rfl⟩ := hx
        rw [hΦD, hΦo s y hy] at h
        exact absurd ⟨_, h⟩ hy
      · obtain ⟨w, rfl⟩ := hy
        rw [hΦD, hΦo s x hx] at h
        exact absurd ⟨_, h.symm⟩ hx
      · rwa [hΦo s x hx, hΦo s y hy] at h
    · by_cases hy : y ∈ range D
      · obtain ⟨w, rfl⟩ := hy
        obtain ⟨v, rfl⟩ := (hfb s).2 w
        exact ⟨D v, hΦD s v⟩
      · exact ⟨y, hΦo s y hy⟩
  obtain ⟨E, hE1, hE0, -⟩ := exists_levelHomeomorph_collar hA hc hc0
    (fun _ r => Φ (unitInterval.symm r))
    (hΦc.comp ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))
    (fun _ r => hΦb _) fun _ x => by
      by_cases hx : x ∈ range D
      · obtain ⟨v, rfl⟩ := hx
        show Φ (unitInterval.symm 1) (D v) = D v
        rw [unitInterval.symm_one, hΦD, hf0]
      · exact hΦo _ x hx
  have hbij : Bijective fun x => (E (0, x)).2 := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have := E.injective (Prod.ext ((hE1 (0, x)).trans (hE1 (0, y)).symm) h)
      exact (Prod.mk.inj this).2
    · obtain ⟨⟨t, x⟩, hx⟩ := E.surjective (0, y)
      obtain rfl : t = 0 := (hE1 (t, x)).symm.trans (congrArg Prod.fst hx)
      exact ⟨x, congrArg Prod.snd hx⟩
  let h : M ≃ₜ M := (show Continuous (Equiv.ofBijective _ hbij) from continuous_snd.comp
    (E.continuous.comp (Continuous.prodMk_right 0))).homeoOfEquivCompactToT2
  have hh : ∀ x : A, h x = (Φ 1 x : M) := fun x => by
    show (E (0, (x : M))).2 = _
    rw [hE0 0 x]
    show ((Φ (unitInterval.symm 0) x : A) : M) = _
    rw [unitInterval.symm_zero]
  refine ⟨h, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x hx => ?_, fun v hv => ?_⟩
  · obtain ⟨y, hy⟩ := (hΦb 1).2 ⟨h x, hx⟩
    rw [← h.injective ((hh y).trans (congrArg Subtype.val hy))]
    exact y.2
  · rw [show h x = _ from hh ⟨x, hx⟩]
    exact Subtype.coe_prop _
  · rw [hh x, hΦo 1 x hx]
  · exact ⟨f 1 v, hf1 v hv, by rw [hh (D v), hΦD]⟩

variable {X : Type*} [TopologicalSpace X] {k m : ℕ} {U F : Set X} {d : Fin k → Slab → X}

/-- What is left of the body without the open middle halves of the slabs. -/
private abbrev halvedBody (d : Fin k → Slab → X) (U : Set X) : Set X :=
  U \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2}

/-- The surface of what is left. -/
private abbrev halvedSurface (d : Fin k → Slab → X) (F : Set X) : Set X :=
  (F \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2}) ∪ ⋃ i, d i '' {w | |(w.2 : ℝ)| = 1 / 2}

/-- A face of a middle half. -/
private abbrev middleFace (d : Fin k → Slab → X) (p : Fin k × Bool) : Set X :=
  d p.1 '' {w | (faceLevel p.2 : ℝ) * w.2 = 1 / 2}

/-- The middle half of the interval. -/
private def halfLevel (t : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩

variable [T2Space X]

/-- Slabs that cut what is left into balls are moved off one more face. -/
private theorem exists_off_face (hd : SlabsInBody d U F) {e : Fin m → Slab → X}
    (he : SlabsInBody e (halvedBody d U) (halvedSurface d F))
    (hball : ∀ z ∈ slabComplement e (halvedBody d U), Nonempty
      (connectedComponentIn (slabComplement e (halvedBody d U)) z ≃ₜ closedBall (0 : E3) 1))
    (Q : Finset (Fin k × Bool))
    (hoff : ∀ q ∈ Q, ∀ j (w : Slab), ‖(w.1 : E2)‖ = 1 → e j w ∉ middleFace d q)
    {p : Fin k × Bool} (hpQ : p ∉ Q) :
    ∃ e' : Fin m → Slab → X, SlabsInBody e' (halvedBody d U) (halvedSurface d F) ∧
      (∀ z ∈ slabComplement e' (halvedBody d U), Nonempty
        (connectedComponentIn (slabComplement e' (halvedBody d U)) z ≃ₜ closedBall (0 : E3) 1)) ∧
      ∀ q ∈ insert p Q, ∀ j (w : Slab), ‖(w.1 : E2)‖ = 1 → e' j w ∉ middleFace d q := by
  classical
  obtain ⟨i, b⟩ := p
  have : CompactSpace (halvedBody d U) := isCompact_iff_compactSpace.1 he.isCompact
  set A : Set (halvedBody d U) := manifoldBoundary 3 (halvedBody d U)
  have hA : ∀ x : halvedBody d U, x ∈ A ↔ (x : X) ∈ halvedSurface d F := fun x => by
    rw [← he.boundary_eq]
    exact ⟨mem_image_of_mem _, fun ⟨y, hy, e'⟩ => Subtype.ext e' ▸ hy⟩
  -- the disc formed by the face and the band over it
  have hlev : ∀ v : BigDisc, max 1 ‖(v : E2)‖ / 2 ∈ Icc (-1 : ℝ) 1 := fun v => by
    have := mem_closedBall_zero_iff.1 v.2
    constructor <;> [linarith [le_max_left 1 ‖(v : E2)‖]; linarith [max_le one_le_two this]]
  have hpos : ∀ v : BigDisc, (0 : ℝ) < max 1 ‖(v : E2)‖ := fun v =>
    zero_lt_one.trans_le (le_max_left _ _)
  let z : BigDisc → closedBall (0 : E2) 1 := fun v =>
    ⟨(max 1 ‖(v : E2)‖)⁻¹ • (v : E2), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos v), inv_mul_le_iff₀ (hpos v),
        mul_one]
      exact le_max_right _ _)⟩
  let g : BigDisc → Slab := fun v => (z v, sidePoint b (hlev v))
  have hg2 : ∀ v, (faceLevel b : ℝ) * (g v).2 = max 1 ‖(v : E2)‖ / 2 := fun v =>
    faceLevel_mul_cancel b _
  have hgc : Continuous g := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk (by fun_prop) _)
    exact ((by fun_prop : Continuous fun v : BigDisc => max 1 ‖(v : E2)‖).inv₀
      fun v => (hpos v).ne').smul continuous_subtype_val
  have hgabs : ∀ v, |((g v).2 : ℝ)| = max 1 ‖(v : E2)‖ / 2 := fun v => by
    rw [← abs_faceLevel_mul b, hg2, abs_of_pos (half_pos (hpos v))]
  have hgi : Injective g := fun v v' h => by
    have h2 : max 1 ‖(v : E2)‖ = max 1 ‖(v' : E2)‖ := by linarith [hg2 v, hg2 v', h ▸ hg2 v]
    have h1 : (max 1 ‖(v : E2)‖)⁻¹ • (v : E2) = (max 1 ‖(v' : E2)‖)⁻¹ • (v' : E2) :=
      congrArg Subtype.val (congrArg Prod.fst h)
    rw [h2] at h1
    exact Subtype.ext (smul_right_injective E2 (inv_ne_zero (hpos v').ne') h1)
  have hhalf : ∀ (l : Fin k) (w : Slab), d l w ∈ halvedBody d U ↔ 1 / 2 ≤ |(w.2 : ℝ)| := by
    intro l w
    refine ⟨fun h => not_lt.1 fun hlt => h.2 (mem_iUnion.2 ⟨l, w, hlt, rfl⟩), fun h =>
      ⟨hd.range_subset l (mem_range_self w), fun hm => ?_⟩⟩
    obtain ⟨l', w', hw', he'⟩ := mem_iUnion.1 hm
    obtain ⟨rfl, rfl⟩ := slab_apply_eq hd.isEmbedding hd.disjoint he'
    exact absurd hw' (not_lt.2 h)
  have hsurf : ∀ (l : Fin k) (w : Slab), d l w ∈ halvedSurface d F ↔
      (‖(w.1 : E2)‖ = 1 ∧ 1 / 2 ≤ |(w.2 : ℝ)|) ∨ |(w.2 : ℝ)| = 1 / 2 := by
    intro l w
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨(hd.mem_iff l w).1 h.1, (hhalf l w).1 ⟨hd.range_subset l ⟨w, rfl⟩, h.2⟩⟩
      · obtain ⟨l', w', hw', he'⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := slab_apply_eq hd.isEmbedding hd.disjoint he'
        exact Or.inr hw'
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨(hd.mem_iff l w).2 h1, ((hhalf l w).2 h2).2⟩
      · exact Or.inr (mem_iUnion.2 ⟨l, w, h, rfl⟩)
  have hgH : ∀ v, d i (g v) ∈ halvedBody d U := fun v =>
    (hhalf i _).2 (by rw [hgabs]; linarith [le_max_left 1 ‖(v : E2)‖])
  have hgA : ∀ v, (⟨d i (g v), hgH v⟩ : halvedBody d U) ∈ A := fun v => by
    rw [hA, hsurf, hgabs]
    rcases le_total ‖(v : E2)‖ 1 with hv | hv
    · exact Or.inr (by rw [max_eq_left hv])
    · refine Or.inl ⟨?_, by linarith [le_max_left 1 ‖(v : E2)‖]⟩
      show ‖(max 1 ‖(v : E2)‖)⁻¹ • (v : E2)‖ = 1
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos v), max_eq_right hv,
        inv_mul_cancel₀ (by linarith)]
  let D : BigDisc → A := fun v => ⟨⟨d i (g v), hgH v⟩, hgA v⟩
  have hDc : Continuous D :=
    (((hd.isEmbedding i).continuous.comp hgc).subtype_mk _).subtype_mk _
  have : CompactSpace A := isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have hD : Topology.IsClosedEmbedding D := hDc.isClosedEmbedding fun v v' h =>
    hgi ((hd.isEmbedding i).injective (congrArg (fun x : A => ((x : halvedBody d U) : X)) h :))
  -- every point of the surface in the open slab on the side is in the disc
  obtain ⟨O, hO, hOeq⟩ := hd.exists_isOpen_slabInterior i
  set B := d i '' {w | (faceLevel b : ℝ) * w.2 ≤ 0}
  have hB : IsClosed B := (((isClosed_le (f := fun w : Slab => (faceLevel b : ℝ) * w.2)
    (by fun_prop) continuous_const).isCompact).image (hd.isEmbedding i).continuous).isClosed
  have hDo : D '' {v | ‖(v : E2)‖ < 2} = (fun x : A => ((x : halvedBody d U) : X)) ⁻¹' (O \ B) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hm : max 1 ‖(v : E2)‖ < 2 := max_lt one_lt_two hv
      refine ⟨(hOeq.le ⟨g v, ?_, rfl⟩ : _ ∈ O ∩ U).1, fun ⟨w, hw, hwv⟩ => ?_⟩
      · show |((g v).2 : ℝ)| < 1
        rw [hgabs]
        linarith
      · change d i w = d i (g v) at hwv
        rw [(hd.isEmbedding i).injective hwv, mem_ofPred_eq, hg2] at hw
        linarith [hpos v]
    · rintro ⟨hxO, hxB⟩
      obtain ⟨w, hw, hwx⟩ := hOeq.ge ⟨hxO, x.1.2.1⟩
      change d i w = x.1.1 at hwx
      set τ := (faceLevel b : ℝ) * w.2 with hτdef
      have hτ : 0 < τ := not_le.1 fun h => hxB ⟨w, h, hwx⟩
      have hτ' : |(w.2 : ℝ)| = τ := by rw [← abs_faceLevel_mul b, abs_of_pos hτ]
      have hτ1 : τ < 1 := by rwa [← hτ']
      have hτ2 : 1 / 2 ≤ τ := hτ' ▸ (hhalf i w).1 (hwx ▸ x.1.2)
      have hx : (‖(w.1 : E2)‖ = 1 ∧ 1 / 2 ≤ |(w.2 : ℝ)|) ∨ |(w.2 : ℝ)| = 1 / 2 :=
        (hsurf i w).1 (hwx ▸ (hA _).1 x.2)
      have hn : max 1 ‖(2 * τ) • (w.1 : E2)‖ = 2 * τ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 2 * τ)]
        rcases hx with ⟨h, -⟩ | h
        · rw [h, mul_one, max_eq_right (by linarith)]
        · rw [hτ'] at h
          rw [h, max_eq_left] <;> [norm_num; skip]
          have := mem_closedBall_zero_iff.1 w.1.2
          linarith
      have hn' : ‖(2 * τ) • (w.1 : E2)‖ < 2 := by
        linarith [le_max_right 1 ‖(2 * τ) • (w.1 : E2)‖]
      refine ⟨⟨_, mem_closedBall_zero_iff.2 hn'.le⟩, hn',
        Subtype.ext (Subtype.ext (Eq.trans ?_ hwx))⟩
      refine congrArg (d i) (Prod.ext (Subtype.ext ?_) (eq_of_faceLevel_mul_eq b ?_))
      · show (max 1 _)⁻¹ • ((2 * τ) • (w.1 : E2)) = _
        rw [hn, inv_smul_smul₀ (by linarith)]
      · rw [hg2, hn]
        linarith
  have hDopen : IsOpen (D '' {v | ‖(v : E2)‖ < 2}) := by
    rw [hDo]
    exact (hO.sdiff hB).preimage (continuous_subtype_val.comp continuous_subtype_val)
  -- a point of the open face off all middle rims
  set c : Fin m → Set X := fun j => e j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}
  have hcc : IsClosed (⋃ j, c j) := isClosed_iUnion_of_finite fun j => ((IsClosed.isCompact
    ((isClosed_eq (f := fun w : Slab => ‖(w.1 : E2)‖) (by fun_prop) continuous_const).inter
      (isClosed_eq (f := fun w : Slab => (w.2 : ℝ)) (by fun_prop) continuous_const))).image
        (he.isEmbedding j).continuous).isClosed
  have hV : IsOpen (D '' {v | ‖(v : E2)‖ < 1}) := by
    rw [show D '' {v | ‖(v : E2)‖ < 1} =
        D '' {v | ‖(v : E2)‖ < 2} ∩ (D '' {v | 1 ≤ ‖(v : E2)‖})ᶜ from ?_]
    · exact hDopen.inter (hD.isClosedMap _
        (isClosed_le continuous_const continuous_subtype_val.norm)).isOpen_compl
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ofPred_eq] at hv
      exact ⟨⟨v, hv.trans one_lt_two, rfl⟩,
        fun ⟨v', hv', h⟩ => by
          obtain rfl := hD.injective h
          exact absurd (show (1 : ℝ) ≤ _ from hv') (not_le.2 hv)⟩
    · rintro ⟨⟨v, -, rfl⟩, hx⟩
      exact ⟨v, show ‖(v : E2)‖ < 1 from not_le.1 fun h => hx ⟨v, h, rfl⟩, rfl⟩
  obtain ⟨a, ha, hac⟩ : ∃ a : BigDisc, ‖(a : E2)‖ < 1 ∧ (D a).1.1 ∉ ⋃ j, c j := by
    set o : BigDisc := ⟨0, mem_closedBall_self zero_le_two⟩
    by_cases ho : (D o).1.1 ∈ ⋃ j, c j
    swap
    · exact ⟨o, by simp [o], ho⟩
    obtain ⟨j, w, ⟨hw1, hw0⟩, hwo⟩ := mem_iUnion.1 ho
    let t : ℕ → Icc (-1 : ℝ) 1 := fun n => ⟨1 / ((n : ℝ) + 1),
      (by norm_num : (-1 : ℝ) ≤ 0).trans (by positivity),
      (div_le_one (by positivity)).2 (by simp)⟩
    have hmem : ∀ n, e j (w.1, t n) ∈ halvedBody d U := fun n =>
      he.range_subset j (mem_range_self _)
    let y : ℕ → A := fun n =>
      ⟨⟨e j (w.1, t n), hmem n⟩, (hA _).2 ((he.mem_iff j (w.1, t n)).2 hw1)⟩
    have ht : Tendsto y atTop (𝓝 (D o)) := by
      refine tendsto_subtype_rng.2 (tendsto_subtype_rng.2 ?_)
      show Tendsto (fun n => e j (w.1, t n)) atTop (𝓝 (D o).1.1)
      rw [← hwo]
      refine ((he.isEmbedding j).continuous.tendsto w).comp
        (tendsto_const_nhds.prodMk_nhds (tendsto_subtype_rng.2 ?_))
      rw [hw0]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n, v, hv, hvy⟩ :=
      (ht.eventually (hV.mem_nhds ⟨o, by simp [o], rfl⟩)).exists
    refine ⟨v, hv, fun hc => ?_⟩
    rw [hvy] at hc
    obtain ⟨l, w', ⟨-, hw'0⟩, he'⟩ := mem_iUnion.1 hc
    obtain ⟨rfl, rfl⟩ := slab_apply_eq he.isEmbedding he.disjoint he'
    exact absurd hw'0 (one_div_pos.2 (n.cast_add_one_pos)).ne'
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ > 0, ∀ v, dist v a < δ → (D v).1.1 ∉ ⋃ j, c j :=
    Metric.eventually_nhds_iff.1 ((hcc.isOpen_compl.preimage
      (continuous_subtype_val.comp (continuous_subtype_val.comp hDc))).mem_nhds hac)
  set ρ := min (δ / 2) (1 - ‖(a : E2)‖)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (sub_pos.2 ha)
  have haρ : ‖(a : E2)‖ + ρ ≤ 1 := by linarith [min_le_right (δ / 2) (1 - ‖(a : E2)‖)]
  -- thin slabs miss a small disc and the faces that are clear
  set K₀ := (fun v => (D v).1.1) '' {v | dist (v : E2) a ≤ ρ}
  set K := K₀ ∪ ⋃ q ∈ Q, middleFace d q
  have hK : IsCompact K := ((IsClosed.isCompact (isClosed_le (by fun_prop) continuous_const)).image
    (continuous_subtype_val.comp (continuous_subtype_val.comp hDc))).union
      (Q.isCompact_biUnion fun q _ => (isClosed_eq
        (f := fun w : Slab => (faceLevel q.2 : ℝ) * w.2) (by fun_prop)
          continuous_const).isCompact.image (hd.isEmbedding q.1).continuous)
  obtain ⟨e₁, he₁, hball₁, -, hoff₁⟩ := he.exists_thin hball (c := c) (fun _ => rfl) hK fun j =>
    disjoint_left.2 <| by
      rintro x (⟨v, hv, rfl⟩ | hx) hxc
      · refine hδc v ?_ (mem_iUnion.2 ⟨j, hxc⟩)
        rw [Subtype.dist_eq]
        linarith [show dist (v : E2) a ≤ ρ from hv, min_le_left (δ / 2) (1 - ‖(a : E2)‖)]
      · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx
        obtain ⟨w, hw, rfl⟩ := hxc
        exact hoff q hq j w hw.1 hxq
  -- the face shrunk into the small disc
  obtain ⟨C, hC, hC0, -⟩ := he.isManifold.exists_boundaryCollar
  obtain ⟨h, hhA, hhfix, hhD⟩ :=
    exists_shrink_collar isClosed_manifoldBoundary hC hC0 hD hDopen hρ haρ
  let f : X → X := fun x => if hx : x ∈ halvedBody d U then (h.symm ⟨x, hx⟩ : X) else x
  have hfv : ∀ x : halvedBody d U, f x = (h.symm x : X) := fun x => dif_pos x.2
  have hfc : ContinuousOn f (halvedBody d U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.symm.continuous).congr fun x => (hfv x).symm
  have hfi : InjOn f (halvedBody d U) := fun x hx y hy hxy => by
    rw [hfv ⟨x, hx⟩, hfv ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (h.symm.injective (Subtype.ext hxy))
  have hfU : f '' halvedBody d U = halvedBody d U := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
      ⟨h ⟨x, hx⟩, Subtype.coe_prop _, by rw [hfv, h.symm_apply_apply]⟩
    show f x ∈ halvedBody d U
    rw [hfv ⟨x, hx⟩]
    exact Subtype.coe_prop _
  have hfF : f '' halvedSurface d F = halvedSurface d F := by
    refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx => ?_
    · show f x ∈ halvedSurface d F
      rw [hfv ⟨x, he.subset hx⟩, ← hA, ← hhA, h.apply_symm_apply]
      exact (hA ⟨x, _⟩).2 hx
    · exact ⟨h ⟨x, he.subset hx⟩, (hA _).1 ((hhA _).2 ((hA ⟨x, he.subset hx⟩).2 hx)), by
        rw [hfv, h.symm_apply_apply]⟩
  refine ⟨fun j => f ∘ e₁ j, by simpa [hfU, hfF] using he₁.transport hfc hfi, fun y hy => ?_, ?_⟩
  · have := he₁.nonempty_homeomorph_component_transport hfc hfi hball₁ (z := y)
      (by rwa [hfU])
    rwa [hfU] at this
  intro q hq j w hw hmem
  change f (e₁ j w) ∈ middleFace d q at hmem
  set x : halvedBody d U := ⟨e₁ j w, he₁.range_subset j (mem_range_self w)⟩
  rw [show f (e₁ j w) = (h.symm x : X) from hfv x] at hmem
  obtain ⟨u, hu, hux⟩ := hmem
  refine hoff₁ j w hw ?_
  rcases Finset.mem_insert.1 hq with rfl | hqQ
  · -- the point would come from the small disc
    have hu' : (faceLevel b : ℝ) * u.2 = 1 / 2 := hu
    let P : BigDisc := ⟨(u.1 : E2),
      mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 u.1.2).trans one_le_two)⟩
    obtain ⟨v', hv', hhv⟩ := hhD P (mem_closedBall_zero_iff.1 u.1.2)
    have hDu : (D P : halvedBody d U) = h.symm x := by
      refine Subtype.ext (Eq.trans ?_ hux)
      refine congrArg (d i) (Prod.ext (Subtype.ext ?_) (eq_of_faceLevel_mul_eq b ?_))
      · show (max 1 ‖(u.1 : E2)‖)⁻¹ • (u.1 : E2) = _
        rw [max_eq_left (mem_closedBall_zero_iff.1 u.1.2), inv_one, one_smul]
      · rw [hg2, hu', max_eq_left (mem_closedBall_zero_iff.1 u.1.2)]
    rw [hDu, h.apply_symm_apply] at hhv
    exact Or.inl ⟨v', hv', (congrArg Subtype.val hhv).symm⟩
  · -- the other faces do not move
    have hxA : h.symm x ∈ A := by
      rw [hA, ← hux, hsurf]
      exact Or.inr (by rw [← abs_faceLevel_mul q.2, show (faceLevel q.2 : ℝ) * u.2 = 1 / 2 from hu]
                       norm_num)
    have hfix := hhfix ⟨h.symm x, hxA⟩ fun ⟨v, hv⟩ => by
      have hv' : d i (g v) = d q.1 u := (congrArg (fun y : A => y.1.1) hv).trans hux.symm
      obtain ⟨hi, hgu⟩ := slab_apply_eq hd.isEmbedding hd.disjoint hv'
      refine hpQ (show (i, b) ∈ Q from ?_)
      have h1 : (faceLevel q.2 : ℝ) * (g v).2 = 1 / 2 := hgu ▸ hu
      have h2 := hg2 v
      have hb : b = q.2 := by
        rcases q.2.eq_false_or_eq_true with hq2 | hq2 <;> rw [hq2] at h1 ⊢ <;>
          cases b <;> simp [faceLevel] at h1 h2 ⊢ <;> linarith [hpos v]
      rw [hi, hb]
      exact hqQ
    rw [h.apply_symm_apply] at hfix
    exact Or.inr (mem_iUnion₂.2 ⟨q, hqQ, u, hu, hux.trans (congrArg Subtype.val hfix).symm⟩)

namespace SlabsInBody

/-- If slabs cut a body halved along slabs into balls, some slabs cut the body into balls. -/
theorem exists_slabs_of_halved (hd : SlabsInBody d U F) {e : Fin m → Slab → X}
    (he : SlabsInBody e (U \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2})
      ((F \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2}) ∪ ⋃ i, d i '' {w | |(w.2 : ℝ)| = 1 / 2}))
    (hball : ∀ z ∈ slabComplement e (U \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2}),
      Nonempty (connectedComponentIn
        (slabComplement e (U \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2})) z ≃ₜ
          closedBall (0 : E3) 1)) :
    ∃ (n : ℕ) (e' : Fin n → Slab → X), SlabsInBody e' U F ∧
      ∀ z ∈ slabComplement e' U,
        Nonempty (connectedComponentIn (slabComplement e' U) z ≃ₜ closedBall (0 : E3) 1) := by
  classical
  have H : ∀ Q : Finset (Fin k × Bool), ∃ e₁ : Fin m → Slab → X,
      SlabsInBody e₁ (halvedBody d U) (halvedSurface d F) ∧
      (∀ z ∈ slabComplement e₁ (halvedBody d U), Nonempty
        (connectedComponentIn (slabComplement e₁ (halvedBody d U)) z ≃ₜ closedBall (0 : E3) 1)) ∧
      ∀ q ∈ Q, ∀ j (w : Slab), ‖(w.1 : E2)‖ = 1 → e₁ j w ∉ middleFace d q := fun Q => by
    induction Q using Finset.induction_on with
    | empty => exact ⟨e, he, hball, by simp⟩
    | insert p Q hp ih =>
      obtain ⟨e₁, h₁, h₂, h₃⟩ := ih
      exact exists_off_face hd h₁ h₂ Q h₃ hp
  obtain ⟨e₁, he₁, hball₁, hoff⟩ := H Finset.univ
  have hface : ∀ {x : X}, x ∈ ⋃ i, d i '' {w | |(w.2 : ℝ)| = 1 / 2} →
      x ∈ halvedSurface d F ∧ ∃ q, x ∈ middleFace d q := by
    rintro x hx
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
    refine ⟨Or.inr hx, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hw with h | h
    · exact ⟨(i, true), w, by simp [faceLevel, h], rfl⟩
    · exact ⟨(i, false), w, by simp [faceLevel, h], rfl⟩
  have hno : ∀ j (w : Slab), e₁ j w ∉ ⋃ i, d i '' {w | |(w.2 : ℝ)| = 1 / 2} := fun j w h => by
    obtain ⟨h1, q, hq⟩ := hface h
    exact hoff q (Finset.mem_univ q) j w ((he₁.mem_iff j w).1 h1) hq
  set dh : Fin k → Slab → X := fun i => d i ∘ Prod.map id halfLevel
  have hdi : ∀ i, range (dh i) = d i '' {w | |(w.2 : ℝ)| ≤ 1 / 2} := fun i => by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show |(w.2 : ℝ) / 2| ≤ 1 / 2
      rw [abs_div, abs_two]
      linarith [abs_le.2 w.2.2]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w.1, ⟨2 * (w.2 : ℝ), by
        obtain ⟨h1, h2⟩ := abs_le.1 (show |(w.2 : ℝ)| ≤ 1 / 2 from hw)
        constructor <;> linarith⟩),
        congrArg (d i) (Prod.ext rfl (Subtype.ext (by show 2 * (w.2 : ℝ) / 2 = w.2; ring)))⟩
  have hint : ∀ i, slabInterior dh i = d i '' {w | |(w.2 : ℝ)| < 1 / 2} := fun i => by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show |(w.2 : ℝ) / 2| < 1 / 2
      rw [abs_div, abs_two]
      linarith [show |(w.2 : ℝ)| < 1 from hw]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(w.1, ⟨2 * (w.2 : ℝ), by
        obtain ⟨h1, h2⟩ := abs_lt.1 (show |(w.2 : ℝ)| < 1 / 2 from hw)
        constructor <;> linarith⟩), ?_,
        congrArg (d i) (Prod.ext rfl (Subtype.ext (by show 2 * (w.2 : ℝ) / 2 = w.2; ring)))⟩
      show |2 * (w.2 : ℝ)| < 1
      rw [abs_mul, abs_two]
      linarith [show |(w.2 : ℝ)| < 1 / 2 from hw]
  have hdis : ∀ i j, Disjoint (range (dh i)) (range (e₁ j)) := fun i j => by
    refine disjoint_left.2 fun x hxd => ?_
    rintro ⟨w, rfl⟩
    obtain ⟨u, hu, hue⟩ := hdi i ▸ hxd
    refine hno j w (mem_iUnion.2 ⟨i, u, le_antisymm hu (not_lt.1 fun h => ?_), hue⟩)
    exact (he₁.range_subset j (mem_range_self w)).2 (mem_iUnion.2 ⟨i, u, h, hue⟩)
  refine ⟨k + m, Fin.append dh e₁, ⟨hd.isManifold, hd.isCompact, hd.boundary_eq,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [Fin.append_left]
      exact isEmbedding_comp_prodMap (hd.isEmbedding i) (Continuous.subtype_mk (by fun_prop) _)
        fun s t h =>
          Subtype.ext (by linarith [show (s : ℝ) / 2 = t / 2 from congrArg Subtype.val h])
    · rw [Fin.append_right]
      exact he₁.isEmbedding j
  · refine Fin.addCases (fun i => ?_) fun j => ?_
    · rw [Fin.append_left]
      exact (range_comp_subset_range _ _).trans (hd.range_subset i)
    · rw [Fin.append_right]
      exact (he₁.range_subset j).trans sdiff_subset
  · refine Fin.addCases (fun i w => ?_) fun j w => ?_
    · rw [Fin.append_left]
      exact hd.mem_iff i _
    · rw [Fin.append_right, ← he₁.mem_iff j w]
      exact ⟨fun h => Or.inl ⟨h, (he₁.range_subset j (mem_range_self w)).2⟩,
        fun h => (h.resolve_right (hno j w)).1⟩
  · refine Fin.addCases (fun i => Fin.addCases (fun i' hne => ?_) fun j hne => ?_)
      fun j => Fin.addCases (fun i hne => ?_) fun j' hne => ?_
    · simp only [onFun, Fin.append_left]
      exact (hd.disjoint fun h => hne (by rw [h])).mono (range_comp_subset_range _ _)
        (range_comp_subset_range _ _)
    · simp only [onFun, Fin.append_left, Fin.append_right]
      exact hdis i j
    · simp only [onFun, Fin.append_left, Fin.append_right]
      exact (hdis i j).symm
    · simp only [onFun, Fin.append_right]
      exact he₁.disjoint fun h => hne (by rw [h])
  have hcomp : slabComplement (Fin.append dh e₁) U = slabComplement e₁ (halvedBody d U) := by
    simp only [slabComplement, halvedBody, ← hint]
    rw [Set.sdiff_sdiff]
    congr 1
    ext x
    simp only [mem_union, mem_iUnion, slabInterior]
    constructor
    · rintro ⟨l, hl⟩
      induction l using Fin.addCases with
      | left i => exact Or.inl ⟨i, by rwa [Fin.append_left] at hl⟩
      | right j => exact Or.inr ⟨j, by rwa [Fin.append_right] at hl⟩
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd m i, by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd k j, by rwa [Fin.append_right]⟩
  rw [hcomp]
  exact hball₁

end SlabsInBody

end Canon
