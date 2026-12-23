/-
The product of two slope curves of the torus as two flat bands crossing on the square grid.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.GridMoves
import Canon.Lemmas.Skein.TorusFrameCover

/-!
# Stacked slope curves as crossing bands

For an integer frame `(p, q)`, `(r, w)` of determinant `1` the product of the vertical bands over
the two slope curves of the torus is carried, in the coordinates of the frame, to the two flat
bands along the axes which cross at the integer points; the first factor becomes the band which
passes over.

## Main results

* `SkeinStructure.mk_cover_eq_of_family`: a smooth family of bands modulo the deck group gives an
  isotopy of framed oriented links.
* `SkeinStructure.mk_slopeBand_mul_mk_slopeBand`: the curve of slope `(p, q)` above.
* `SkeinStructure.mk_slopeBand_mul_mk_slopeBand_swap`: the curve of slope `(p, q)` below.
-/

open scoped Manifold ContDiff
open Set Function Skein Homfly

noncomputable section

namespace SkeinStructure

section Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth family of families of bands modulo the deck group of a lattice covering joins the
framed oriented links below its two ends. -/
theorem mk_cover_eq_of_family {π : V → M} {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ)
    {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → V}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamilyMod Γ (F u)) :
    OrientedLinkClass.mk (fun i x => π (F 0 i x))
        (hπ.isBandFamily (h 0 (left_mem_Icc.2 zero_le_one))) =
      OrientedLinkClass.mk (fun i x => π (F 1 i x))
        (hπ.isBandFamily (h 1 (right_mem_Icc.2 zero_le_one))) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨fun u i x => π (F u i x), Equiv.refl _, fun _ => 1,
    fun i => hπ.1.comp (hF i).contMDiff, fun u hu => hπ.isBandFamily (h u hu), fun _ => abs_one,
    rfl, fun i s t => by simp⟩)

end Cover

/-- A band along the first axis below a band along the second, both with the signs of the hills
reversed, form a family of bands modulo `ℤ² × 0`. -/
theorem isBandFamilyMod_crossBands_reversed {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2)
    {w₁ r₁ m₁ z₁ w₂ r₂ m₂ z₂ : ℝ} (hw₁ : |w₁| < 1 / 2) (hw₂ : |w₂| < 1 / 2)
    (h₁ : w₁ ≠ 0 ∨ r₁ ≠ 0) (h₂ : w₂ ≠ 0 ∨ r₂ ≠ 0) (hz₁ : z₁ ≤ 0) (hz₂ : z₂ ≤ 0)
    (hgap : m₁ + |r₁| ≤ m₂ - |r₂|)
    (hsep : m₁ + |r₁| < m₂ - |r₂| ∨ (z₁ < 0 ∧ |w₂| < l) ∨ (z₂ < 0 ∧ |w₁| < l)) :
    IsBandFamilyMod gridLattice ![overBand l w₁ r₁ m₁ z₁, underBand l w₂ r₂ m₂ z₂] := by
  have hneg : ∀ {s t s' t' : ℝ}, |t| ≤ 1 → |t'| ≤ 1 →
      overBand l w₁ r₁ m₁ z₁ (s, t) - underBand l w₂ r₂ m₂ z₂ (s', t') ∉ gridLattice := by
    rintro s t s' t' ht ht' ⟨h0, h1, h2⟩
    refine not_overBand_sub_underBand_mem hl hl' (w₁ := w₁) (r₁ := -r₁) (m₁ := -m₁) (z₁ := -z₁)
      (w₂ := w₂) (r₂ := -r₂) (m₂ := -m₂) (z₂ := -z₂) (by linarith) (by linarith)
      (by rw [abs_neg, abs_neg]; linarith) ?_ ht ht' (s := s) (s' := s') ⟨?_, ?_, ?_⟩
    · rw [abs_neg, abs_neg]
      rcases hsep with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl ⟨by linarith, h'⟩)
      · exact Or.inr (Or.inr ⟨by linarith, h'⟩)
    · simpa [overBand, underBand] using h0
    · simpa [overBand, underBand] using h1
    · simp [overBand, underBand] at h2 ⊢
      linarith
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · fin_cases i
    · exact contDiff_overBand hl hl' _ _ _ _
    · exact contDiff_underBand hl hl' _ _ _ _
  · fin_cases i
    · refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ?_⟩ <;> simp [overBand, hillWave_add_one]
    · refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩, ?_⟩ <;> simp [underBand, hillWave_add_one]
  · fin_cases i
    · exact injective_fderiv_overBand hl hl' h₁ _ _ _
    · exact injective_fderiv_underBand hl hl' h₂ _ _ _
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, eq_of_overBand_sub_mem hw₁ h₁ ht ht' h⟩
    · exact absurd h (hneg ht ht')
    · exact absurd (neg_sub (underBand l w₂ r₂ m₂ z₂ (s, t)) _ ▸ gridLattice.neg_mem h)
        (hneg ht' ht)
    · exact ⟨rfl, eq_of_underBand_sub_mem hw₂ h₂ ht ht' h⟩

/-- The two flat bands along the axes, the first under the second, form a family of bands modulo
`ℤ² × 0`. -/
theorem isBandFamilyMod_crossBands_neg {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) :
    IsBandFamilyMod gridLattice ![overBand l (l / 4) 0 0 (-1), underBand l (l / 4) 0 0 (-1)] :=
  isBandFamilyMod_crossBands_reversed hl hl' (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith) (Or.inl (by linarith)) (Or.inl (by linarith))
    (by norm_num) (by norm_num) (by simp)
    (Or.inr (Or.inl ⟨by norm_num, by rw [abs_of_pos (by linarith)]; linarith⟩))

/-- The two flat bands along the axes, the first over the second, form a family of bands modulo
`ℤ² × 0`. -/
theorem isBandFamilyMod_crossBands_pos {l : ℝ} (hl : 0 < l) (hl' : l < 1 / 2) :
    IsBandFamilyMod gridLattice ![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1] :=
  isBandFamilyMod_crossBands hl hl' (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith) (Or.inl (by linarith)) (Or.inl (by linarith))
    zero_le_one zero_le_one (by simp)
    (Or.inr (Or.inl ⟨one_pos, by rw [abs_of_pos (by linarith)]; linarith⟩))

/-- The height of the upper factor of a product while it is straightened to `t ↦ 2 + t`. -/
theorem straightenUp_props {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ t, 0 < deriv (fun t => (1 - u) * Height.up t + u * (2 + t)) t) ∧
      ∀ t, |t| ≤ 1 → 0 < (1 - u) * Height.up t + u * (2 + t) := by
  obtain ⟨h0, h1⟩ := hu
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · have h : HasDerivAt (fun t => (1 - u) * Height.up t + u * (2 + t))
        ((1 - u) * Real.exp t + u * 1) t :=
      ((Height.hasDerivAt_up t).const_mul _).add (((hasDerivAt_id t).const_add 2).const_mul u)
    rw [h.deriv]
    rcases h1.lt_or_eq with h1 | rfl
    · nlinarith [mul_pos (sub_pos.2 h1) (Real.exp_pos t)]
    · norm_num
  · have := (abs_le.1 ht).1
    rcases h1.lt_or_eq with h1 | rfl
    · nlinarith [mul_pos (sub_pos.2 h1) (Height.up_pos t)]
    · linarith

/-- The height of the lower factor of a product while it is straightened to `t ↦ -2 + t`. -/
theorem straightenDown_props {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ t, 0 < deriv (fun t => (1 - u) * Height.down t + u * (-2 + t)) t) ∧
      ∀ t, |t| ≤ 1 → (1 - u) * Height.down t + u * (-2 + t) < 0 := by
  obtain ⟨h0, h1⟩ := hu
  refine ⟨fun t => ?_, fun t ht => ?_⟩
  · have h : HasDerivAt (fun t => (1 - u) * Height.down t + u * (-2 + t))
        ((1 - u) * Real.exp (-t) + u * 1) t :=
      ((Height.hasDerivAt_down t).const_mul _).add (((hasDerivAt_id t).const_add (-2)).const_mul u)
    rw [h.deriv]
    rcases h1.lt_or_eq with h1 | rfl
    · nlinarith [mul_pos (sub_pos.2 h1) (Real.exp_pos (-t))]
    · norm_num
  · have := (abs_le.1 ht).2
    rcases h1.lt_or_eq with h1 | rfl
    · nlinarith [mul_pos (sub_pos.2 h1) (neg_pos.2 (Height.down_neg t))]
    · linarith

/-- Vertical bands at positive heights over one slope curve and at negative heights over another
are disjoint. -/
theorem disjoint_bandSet_slopeBand {p q r w : ℤ} {h h' : ℝ → ℝ}
    (hp : ∀ t, |t| ≤ 1 → 0 < h t) (hn : ∀ t, |t| ≤ 1 → h' t < 0) :
    Disjoint (bandSet fun i x => ((slopeBand p q i x).1, h (slopeBand p q i x).2))
      (bandSet fun i x => ((slopeBand r w i x).1, h' (slopeBand r w i x).2)) := by
  rw [Set.disjoint_left]
  rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
  have e : h' t' = h t := congrArg Prod.snd he
  linarith [hp t ht, hn t' ht']

variable {p q r w : ℤ}

/-- The two vertical bands at the straightened heights `2 + t` and `-2 + t` form a family of
bands. -/
theorem isBandFamily_straightenedStack (hpq : IsCoprime p q) (hrw : IsCoprime r w) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (Fin.append (fun i x => ((slopeBand p q i x).1, 2 + (slopeBand p q i x).2))
        fun i x => ((slopeBand r w i x).1, -2 + (slopeBand r w i x).2)) := by
  refine ((isBandFamily_slopeBand hpq).prodMap_id (h := fun t => 2 + t)
      (contDiff_const.add contDiff_id) fun t => ?_).append
    ((isBandFamily_slopeBand hrw).prodMap_id (h := fun t => -2 + t)
      (contDiff_const.add contDiff_id) fun t => ?_)
      (disjoint_bandSet_slopeBand (fun t ht => ?_) fun t ht => ?_)
  · simp
  · simp
  · show 0 < 2 + t
    linarith [(abs_le.1 ht).1]
  · show -2 + t < 0
    linarith [(abs_le.1 ht).2]

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The product of two vertical slope bands, with the heights straightened. -/
theorem mk_slopeBand_mul_eq_straightened (hpq : IsCoprime p q) (hrw : IsCoprime r w) :
    (FramedSkein.mk _ a z δ (slopeBand p q) (isBandFamily_slopeBand hpq) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) *
        FramedSkein.mk _ a z δ (slopeBand r w) (isBandFamily_slopeBand hrw) =
      FramedSkein.mk _ a z δ _ (isBandFamily_straightenedStack hpq hrw) := by
  refine (FramedSkeinAlgebra.mul_mk _ a z δ _ _ _ _).trans
    (FramedSkein.mk_congr _ a z δ (Quotient.sound (Relation.EqvGen.rel _ _
      ⟨fun u => Fin.append (fun i x => ((slopeBand p q i x).1,
          (1 - u) * Height.up (slopeBand p q i x).2 + u * (2 + (slopeBand p q i x).2)))
        (fun i x => ((slopeBand r w i x).1,
          (1 - u) * Height.down (slopeBand r w i x).2 + u * (-2 + (slopeBand r w i x).2))),
        Equiv.refl _, fun _ => 1, ?_, fun u hu => ?_, fun _ => abs_one, ?_, fun i s t => ?_⟩)))
  · refine contMDiff_append_family (I := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (M := (Circle × Circle) × ℝ)
      (G := fun u i x => ((slopeBand p q i x).1,
        (1 - u) * Height.up (slopeBand p q i x).2 + u * (2 + (slopeBand p q i x).2)))
      (G' := fun u i x => ((slopeBand r w i x).1,
        (1 - u) * Height.down (slopeBand r w i x).2 + u * (-2 + (slopeBand r w i x).2)))
      (fun i => ?_) fun i => ?_
    · refine Height.contMDiff_family_vector
        (H := fun x => (1 - x.1) * Height.up x.2 + x.1 * (2 + x.2)) ?_
        (contMDiff_const_family ((isBandFamily_slopeBand hpq).1 i))
      exact ((contDiff_const.sub contDiff_fst).mul (Height.contDiff_up.comp contDiff_snd)).add
        (contDiff_fst.mul (contDiff_const.add contDiff_snd))
    · refine Height.contMDiff_family_vector
        (H := fun x => (1 - x.1) * Height.down x.2 + x.1 * (-2 + x.2)) ?_
        (contMDiff_const_family ((isBandFamily_slopeBand hrw).1 i))
      exact ((contDiff_const.sub contDiff_fst).mul (Height.contDiff_down.comp contDiff_snd)).add
        (contDiff_fst.mul (contDiff_const.add contDiff_snd))
  · refine ((isBandFamily_slopeBand hpq).prodMap_id
      (h := fun t => (1 - u) * Height.up t + u * (2 + t))
      ?_ (straightenUp_props hu).1).append ((isBandFamily_slopeBand hrw).prodMap_id
        (h := fun t => (1 - u) * Height.down t + u * (-2 + t)) ?_ (straightenDown_props hu).1)
      (disjoint_bandSet_slopeBand (straightenUp_props hu).2 (straightenDown_props hu).2)
    · exact (contDiff_const.mul Height.contDiff_up).add
        (contDiff_const.mul (contDiff_const.add contDiff_id))
    · exact (contDiff_const.mul Height.contDiff_down).add
        (contDiff_const.mul (contDiff_const.add contDiff_id))
  · funext i x
    induction i using Fin.addCases <;> simp
  · induction i using Fin.addCases <;> simp

/-- The vertical band of height `m + t` over the first axis covers the vertical band over the
first curve of the frame. -/
theorem frameCover_overBand_vertical (l m : ℝ) (s t : ℝ) :
    frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (w : ℝ)) (overBand l 0 1 m 0 (s, t)) =
      (Torus.slopeParam p q s, m + t) := by
  rw [← frameCover_line (e₁ := ((p : ℝ), (q : ℝ))) (e₂ := ((r : ℝ), (w : ℝ))) (v₀ := 1) (v₁ := 0)
    (by simp) s (m + t)]
  simp [overBand]

/-- The vertical band of height `m + t` over the second axis covers the vertical band over the
second curve of the frame. -/
theorem frameCover_underBand_vertical (l m : ℝ) (s t : ℝ) :
    frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (w : ℝ)) (underBand l 0 1 m 0 (s, t)) =
      (Torus.slopeParam r w s, m + t) := by
  rw [← frameCover_line (e₁ := ((p : ℝ), (q : ℝ))) (e₂ := ((r : ℝ), (w : ℝ))) (v₀ := 0) (v₁ := 1)
    (by simp) s (m + t)]
  simp [underBand]

/-- Both vectors of an integer frame of determinant `1` are primitive. -/
theorem isCoprime_of_det_eq_one (h : p * w - q * r = 1) : IsCoprime p q ∧ IsCoprime r w :=
  ⟨⟨w, -r, by linarith⟩, ⟨-q, p, by linarith⟩⟩

/-- The product of the slope curves `(p, q)` and `(r, w)` of a positive frame is the pair of flat
bands along the axes of the frame, the first over the second. -/
theorem mk_slopeBand_mul_mk_slopeBand (h : p * w - q * r = 1) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 2) :
    (FramedSkein.mk _ a z δ (slopeBand p q)
          (isBandFamily_slopeBand (isCoprime_of_det_eq_one h).1) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) *
        FramedSkein.mk _ a z δ (slopeBand r w)
          (isBandFamily_slopeBand (isCoprime_of_det_eq_one h).2) =
      FramedSkein.mk _ a z δ
        (fun i x => frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (w : ℝ))
          (![overBand l (l / 4) 0 0 1, underBand l (l / 4) 0 0 1] i x))
        ((isLatticeCover_frameCover_int h).isBandFamily
          (isBandFamilyMod_crossBands_pos hl hl')) := by
  set F : ℝ → Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    ![overBand l (u * (l / 4)) (1 - u) ((1 - u) * 2) u,
      underBand l (u * (l / 4)) (1 - u) ((1 - u) * -2) u] with hF
  have hsm : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => F x.1 i x.2 := by
    intro i
    fin_cases i
    · exact contDiff_overBand_family hl hl' (contDiff_fst.mul contDiff_const)
        (contDiff_const.sub contDiff_fst) ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        contDiff_fst contDiff_snd
    · exact contDiff_underBand_family hl hl' (contDiff_fst.mul contDiff_const)
        (contDiff_const.sub contDiff_fst) ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        contDiff_fst contDiff_snd
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamilyMod gridLattice (F u) := by
    rintro u ⟨h0, h1⟩
    have hw : |u * (l / 4)| < 1 / 2 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    have hr : |1 - u| = 1 - u := abs_of_nonneg (by linarith)
    have hne : u * (l / 4) ≠ 0 ∨ 1 - u ≠ 0 := by
      rcases h1.lt_or_eq with h1 | rfl
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    refine isBandFamilyMod_crossBands hl hl' hw hw hne hne h0 h0 (by rw [hr]; linarith) ?_
    rcases h1.lt_or_eq with h1 | rfl
    · exact Or.inl (by rw [hr]; linarith)
    · exact Or.inr (Or.inl ⟨one_pos, by rw [one_mul, abs_of_pos (by linarith)]; linarith⟩)
  refine (mk_slopeBand_mul_eq_straightened a z δ (isCoprime_of_det_eq_one h).1
    (isCoprime_of_det_eq_one h).2).trans (FramedSkein.mk_congr _ a z δ ?_)
  refine (OrientedLinkClass.mk_eq_of_reindex _ ((isLatticeCover_frameCover_int h).isBandFamily
    (hfam 0 (left_mem_Icc.2 zero_le_one))) (Equiv.refl _) fun i => ?_).trans
    ((mk_cover_eq_of_family (isLatticeCover_frameCover_int h) hsm hfam).trans
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_))
  · funext ⟨s, t⟩
    fin_cases i
    · exact (by simpa [hF, slopeBand, Fin.append, Fin.addCases] using
        (frameCover_overBand_vertical (p := p) (q := q) (r := r) (w := w) l 2 s t).symm)
    · exact (by simpa [hF, slopeBand, Fin.append, Fin.addCases] using
        (frameCover_underBand_vertical (p := p) (q := q) (r := r) (w := w) l (-2) s t).symm)
  · funext x
    fin_cases i <;> simp [hF]

/-- The product of the slope curves in the opposite order is the pair of flat bands along the axes
of the frame, the first under the second. -/
theorem mk_slopeBand_mul_mk_slopeBand_swap (h : p * w - q * r = 1) {l : ℝ} (hl : 0 < l)
    (hl' : l < 1 / 2) :
    (FramedSkein.mk _ a z δ (slopeBand r w)
          (isBandFamily_slopeBand (isCoprime_of_det_eq_one h).2) :
        FramedSkeinAlgebra Surface.torusOrientation a z δ) *
        FramedSkein.mk _ a z δ (slopeBand p q)
          (isBandFamily_slopeBand (isCoprime_of_det_eq_one h).1) =
      FramedSkein.mk _ a z δ
        (fun i x => frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (w : ℝ))
          (![overBand l (l / 4) 0 0 (-1), underBand l (l / 4) 0 0 (-1)] i x))
        ((isLatticeCover_frameCover_int h).isBandFamily
          (isBandFamilyMod_crossBands_neg hl hl')) := by
  set F : ℝ → Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    ![overBand l (u * (l / 4)) (1 - u) ((1 - u) * -2) (-u),
      underBand l (u * (l / 4)) (1 - u) ((1 - u) * 2) (-u)] with hF
  have hsm : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => F x.1 i x.2 := by
    intro i
    fin_cases i
    · exact contDiff_overBand_family hl hl' (contDiff_fst.mul contDiff_const)
        (contDiff_const.sub contDiff_fst) ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        contDiff_fst.neg contDiff_snd
    · exact contDiff_underBand_family hl hl' (contDiff_fst.mul contDiff_const)
        (contDiff_const.sub contDiff_fst) ((contDiff_const.sub contDiff_fst).mul contDiff_const)
        contDiff_fst.neg contDiff_snd
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamilyMod gridLattice (F u) := by
    rintro u ⟨h0, h1⟩
    have hw : |u * (l / 4)| < 1 / 2 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    have hr : |1 - u| = 1 - u := abs_of_nonneg (by linarith)
    have hne : u * (l / 4) ≠ 0 ∨ 1 - u ≠ 0 := by
      rcases h1.lt_or_eq with h1 | rfl
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    refine isBandFamilyMod_crossBands_reversed hl hl' hw hw hne hne (by linarith) (by linarith)
      (by rw [hr]; linarith) ?_
    rcases h1.lt_or_eq with h1 | rfl
    · exact Or.inl (by rw [hr]; linarith)
    · exact Or.inr (Or.inl ⟨by norm_num, by rw [one_mul, abs_of_pos (by linarith)]; linarith⟩)
  refine (mk_slopeBand_mul_eq_straightened a z δ (isCoprime_of_det_eq_one h).2
    (isCoprime_of_det_eq_one h).1).trans (FramedSkein.mk_congr _ a z δ ?_)
  refine (OrientedLinkClass.mk_eq_of_reindex _ ((isLatticeCover_frameCover_int h).isBandFamily
    (hfam 0 (left_mem_Icc.2 zero_le_one))) (Equiv.swap (0 : Fin 2) 1) fun i => ?_).trans
    ((mk_cover_eq_of_family (isLatticeCover_frameCover_int h) hsm hfam).trans
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_))
  · funext ⟨s, t⟩
    fin_cases i
    · exact (by simpa [hF, slopeBand, Fin.append, Fin.addCases] using
        (frameCover_underBand_vertical (p := p) (q := q) (r := r) (w := w) l 2 s t).symm)
    · exact (by simpa [hF, slopeBand, Fin.append, Fin.addCases] using
        (frameCover_overBand_vertical (p := p) (q := q) (r := r) (w := w) l (-2) s t).symm)
  · funext x
    fin_cases i <;> simp [hF]

end SkeinStructure

end
