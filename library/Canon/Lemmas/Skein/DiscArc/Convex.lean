/-
Vertical bands over two arcs of a convex region of the plane with the same ends.
-/
import Canon.Lemmas.Skein.DiscArc.Arc
import Canon.Lemmas.Skein.DiscArc.Frame
import Canon.Lemmas.Skein.DiscArc.Tilt

/-!
# Vertical bands over arcs of a convex region

Let `K` be an open convex region of the plane and `P`, `Q` two points outside `K`.  The planar
bands of `K` from `P` to `Q` (`Skein.DiscArc.IsPlanarBand`) are deformed by planar paths
(`Skein.DiscArc.IsPlanarPath`).  This file shows that any quantity of planar bands which does
not change along planar paths (`Skein.DiscArc.IsPathInvariant`) takes the same value on all the
vertical bands over embedded arcs of `K` from `P` to `Q`, provided some arc of `K` leaves `P`
and reaches `Q` transversally to supporting lines of `K`: for the open disc the straight chord is
such an arc, for a triangle the chord between points of two different sides.

The deformation is the one of the disc: each band is given standard heights, tilted into a thin
band which is horizontal away from the ends, with rulings along short chords of the arc, the
chords are lengthened until they start at the first end or finish at the second end (Hopf's
device), and the arcs are joined by the straight path, whose rulings do not degenerate because
`K` is convex.  With the isotopy class of the tangle of a band as the invariant quantity, this
gives isotopies of vertical arcs in every surface with plane coordinates onto such a region.

## Main definitions and statements

* `Skein.DiscArc.IsPathInvariant K P Q ord cls`: the function `cls` of planar bands depends only
  on the values on the rectangle and is constant along planar paths.
* `Skein.DiscArc.IsArc.inner_start_nonneg`, `Skein.DiscArc.IsArc.inner_finish_nonpos`: an arc
  does not leave its first end, nor reach its second end, against a supporting functional.
* `Skein.DiscArc.isPlanarBand_chordArc`, `Skein.DiscArc.IsArc.isPlanarBand_vertical`: the
  standard vertical bands over a straight chord and over an arc.
* `Skein.DiscArc.IsPathInvariant.exists_eq_of_comparison`: the standard vertical bands over an
  arc and over a comparison arc which is transversal at its ends.
* `Skein.DiscArc.IsPathInvariant.eq_of_vertical`: the theorem.
-/

open scoped ContDiff InnerProductSpace Topology
open Set

noncomputable section

namespace Skein.DiscArc

variable {K : Set (EuclideanSpace ℝ (Fin 2))} {P Q : EuclideanSpace ℝ (Fin 2)} {ord : Prop}
  {C : Type*} {cls : (ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ × ℝ → ℝ) → C}
  {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} {σ δ η : ℝ} {ν₀ ν₁ w₀ w₁ : EuclideanSpace ℝ (Fin 2)}

/-- The function `cls` of the coordinates and the height of a band is *invariant along planar
paths* of `K` from `P` to `Q`: it depends on the two maps only through their values on the
rectangle `[0, 1] × [-1, 1]`, and it takes the same value at the two ends of every planar
path. -/
structure IsPathInvariant (K : Set (EuclideanSpace ℝ (Fin 2))) (P Q : EuclideanSpace ℝ (Fin 2))
    (ord : Prop) (cls : (ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ × ℝ → ℝ) → C) : Prop where
  congr : ∀ {g g' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z z' : ℝ × ℝ → ℝ},
    EqOn g g' bandRect → EqOn z z' bandRect → cls g z = cls g' z'
  path : ∀ {G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {Z : ℝ → ℝ × ℝ → ℝ},
    IsPlanarPath K P Q ord G Z → cls (G 0) (Z 0) = cls (G 1) (Z 1)

/-! ### Directions at the ends -/

/-- An arc of `K` from `P` does not leave `P` against a linear functional which is nonnegative
on `K` and at the other end, measured from `P`. -/
theorem IsArc.inner_start_nonneg (hγ : IsArc K P Q γ) {e : EuclideanSpace ℝ (Fin 2)}
    (he : ∀ x ∈ K, 0 ≤ ⟪e, x - P⟫_ℝ) (heQ : 0 ≤ ⟪e, Q - P⟫_ℝ) :
    0 ≤ ⟪e, derivWithin γ (Icc 0 1) 0⟫_ℝ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hd := ((hγ.contDiffOn.differentiableOn (by simp)) 0 h0).hasDerivWithinAt
  have hf : HasDerivWithinAt (fun t => ⟪e, γ t⟫_ℝ) ⟪e, derivWithin γ (Icc 0 1) 0⟫_ℝ
      (Icc 0 1) 0 := by
    simpa using (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) e).inner ℝ hd
  have hmin : IsMinOn (fun t => ⟪e, γ t⟫_ℝ) (Icc 0 1) 0 := by
    rw [isMinOn_iff]
    intro t ht
    have h : 0 ≤ ⟪e, γ t - P⟫_ℝ := by
      rcases ht.1.eq_or_lt with rfl | h0'
      · rw [hγ.start, sub_self, inner_zero_right]
      rcases ht.2.eq_or_lt with rfl | h1'
      · rw [hγ.finish]
        exact heQ
      · exact he _ (hγ.mem t ⟨h0', h1'⟩)
    rw [inner_sub_right] at h
    simp only [hγ.start]
    linarith
  have hy : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 0 :=
    mem_posTangentConeAt_of_segment_subset (by rw [zero_add, segment_eq_Icc zero_le_one])
  have h := hmin.localize.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt hy
  simpa using h

/-- An arc of `K` to `Q` does not reach `Q` along a linear functional which is nonnegative on
`K` and at the other end, measured from `Q`. -/
theorem IsArc.inner_finish_nonpos (hγ : IsArc K P Q γ) {e : EuclideanSpace ℝ (Fin 2)}
    (he : ∀ x ∈ K, 0 ≤ ⟪e, x - Q⟫_ℝ) (heP : 0 ≤ ⟪e, P - Q⟫_ℝ) :
    ⟪e, derivWithin γ (Icc 0 1) 1⟫_ℝ ≤ 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd := ((hγ.contDiffOn.differentiableOn (by simp)) 1 h1).hasDerivWithinAt
  have hf : HasDerivWithinAt (fun t => ⟪e, γ t⟫_ℝ) ⟪e, derivWithin γ (Icc 0 1) 1⟫_ℝ
      (Icc 0 1) 1 := by
    simpa using (hasDerivWithinAt_const (1 : ℝ) (Icc (0 : ℝ) 1) e).inner ℝ hd
  have hmin : IsMinOn (fun t => ⟪e, γ t⟫_ℝ) (Icc 0 1) 1 := by
    rw [isMinOn_iff]
    intro t ht
    have h : 0 ≤ ⟪e, γ t - Q⟫_ℝ := by
      rcases ht.2.eq_or_lt with rfl | h1'
      · rw [hγ.finish, sub_self, inner_zero_right]
      rcases ht.1.eq_or_lt with rfl | h0'
      · rw [hγ.start]
        exact heP
      · exact he _ (hγ.mem t ⟨h0', h1'⟩)
    rw [inner_sub_right] at h
    simp only [hγ.finish]
    linarith
  have hy : (-1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) 1 :=
    mem_posTangentConeAt_of_segment_subset (by
      rw [add_neg_cancel, segment_symm, segment_eq_Icc zero_le_one])
  have h := hmin.localize.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt hy
  simp only [ContinuousLinearMap.toSpanSingleton_apply, neg_smul, one_smul] at h
  linarith

/-! ### The straight chord -/

/-- The standard vertical band over the straight chord between two distinct points, whose open
chord lies in `K`, is a planar band of `K`. -/
theorem isPlanarBand_chordArc {A B : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (σ : ℝ) (hAB : A ≠ B)
    (hε : 0 < ε) (hmem : ∀ t ∈ Ioo (0 : ℝ) 1, chordArc A B t ∈ K) :
    IsPlanarBand K A B (fun p => chordArc A B p.1) (fun p => σ * p.1 + ε * p.2) := by
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => chordArc A B p.1) :=
    contDiff_const.add (contDiff_fst.smul contDiff_const)
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ => σ * p.1 + ε * p.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  refine ⟨hg.contDiffOn, hz.contDiffOn, fun p hp q hq e1 e2 => ?_, fun p hp v e1 e2 => ?_,
    fun p hp h0 h1 => hmem p.1 ⟨h0, h1⟩, fun s _ => by simp [chordArc],
    fun s _ => by simp [chordArc], fun s _ s' _ h => ?_, fun s _ s' _ h => ?_⟩
  · have h1 : p.1 = q.1 := by
      simp only [chordArc, add_right_inj] at e1
      exact smul_left_injective ℝ (sub_ne_zero.2 hAB.symm) e1
    have h2 : p.2 = q.2 := by
      rw [h1] at e2
      have h3 : ε * p.2 = ε * q.2 := by linarith
      exact mul_left_cancel₀ hε.ne' h3
    exact Prod.ext h1 h2
  · have hu1 := uniqueDiffOn_Icc zero_lt_one p.1 hp.1
    have hu2 := uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) p.2 hp.2
    rw [fderivWithin_bandRect_apply hp
      (hg.differentiable (by simp)).differentiableAt.differentiableWithinAt] at e1
    rw [fderivWithin_bandRect_apply hp
      (hz.differentiable (by simp)).differentiableAt.differentiableWithinAt] at e2
    have d1 : derivWithin (fun t : ℝ => chordArc A B t) (Icc 0 1) p.1 = B - A :=
      derivWithin_chordArc A B hp.1
    have d2 : derivWithin (fun _ : ℝ => chordArc A B p.1) (Icc (-1) 1) p.2 = 0 :=
      (hasDerivWithinAt_const p.2 _ _).derivWithin hu2
    have d3 : derivWithin (fun t : ℝ => σ * t + ε * p.2) (Icc 0 1) p.1 = σ := by
      have h : HasDerivAt (fun t : ℝ => σ * t + ε * p.2) (σ * 1) p.1 :=
        ((hasDerivAt_id p.1).const_mul σ).add_const _
      rw [h.hasDerivWithinAt.derivWithin hu1, mul_one]
    have d4 : derivWithin (fun s : ℝ => σ * p.1 + ε * s) (Icc (-1) 1) p.2 = ε := by
      have h : HasDerivAt (fun s : ℝ => σ * p.1 + ε * s) (ε * 1) p.2 :=
        ((hasDerivAt_id p.2).const_mul ε).const_add _
      rw [h.hasDerivWithinAt.derivWithin hu2, mul_one]
    simp only [d1, d2, d3, d4, smul_zero, add_zero, smul_eq_mul] at e1 e2
    have hv1 : v.1 = 0 := by
      rcases smul_eq_zero.1 e1 with h | h
      · exact h
      · exact absurd (sub_eq_zero.1 h) hAB.symm
    have hv2 : v.2 = 0 := by
      rw [hv1] at e2
      simpa [hε.ne'] using e2
    exact Prod.ext hv1 hv2
  · simpa using mul_lt_mul_of_pos_left h hε
  · simpa using mul_lt_mul_of_pos_left h hε

/-- The standard vertical band over an arc of `K` is a planar band of `K`. -/
theorem IsArc.isPlanarBand_vertical (hγ : IsArc K P Q γ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsPlanarBand K P Q (fun p => γ p.1) (fun p => σ * p.1 + ε * p.2) := by
  have hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.1) bandRect :=
    hγ.contDiffOn.comp contDiff_fst.contDiffOn fun p hp => hp.1
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ => σ * p.1 + ε * p.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  refine ⟨hg, hz.contDiffOn, fun p hp q hq e1 e2 => ?_, fun p hp v e1 e2 => ?_,
    fun p hp h0 h1 => hγ.mem p.1 ⟨h0, h1⟩, fun s _ => hγ.start, fun s _ => hγ.finish,
    fun s _ s' _ h => ?_, fun s _ s' _ h => ?_⟩
  · have h1 : p.1 = q.1 := hγ.injOn hp.1 hq.1 e1
    have h2 : p.2 = q.2 := by
      rw [h1] at e2
      have h3 : ε * p.2 = ε * q.2 := by linarith
      exact mul_left_cancel₀ hε.ne' h3
    exact Prod.ext h1 h2
  · have hu1 := uniqueDiffOn_Icc zero_lt_one p.1 hp.1
    have hu2 := uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) p.2 hp.2
    rw [fderivWithin_bandRect_apply hp ((hg.differentiableOn (by simp)) p hp)] at e1
    rw [fderivWithin_bandRect_apply hp
      (hz.differentiable (by simp)).differentiableAt.differentiableWithinAt] at e2
    have d2 : derivWithin (fun _ : ℝ => γ p.1) (Icc (-1) 1) p.2 = 0 :=
      (hasDerivWithinAt_const p.2 _ _).derivWithin hu2
    have d3 : derivWithin (fun t : ℝ => σ * t + ε * p.2) (Icc 0 1) p.1 = σ := by
      have h : HasDerivAt (fun t : ℝ => σ * t + ε * p.2) (σ * 1) p.1 :=
        ((hasDerivAt_id p.1).const_mul σ).add_const _
      rw [h.hasDerivWithinAt.derivWithin hu1, mul_one]
    have d4 : derivWithin (fun s : ℝ => σ * p.1 + ε * s) (Icc (-1) 1) p.2 = ε := by
      have h : HasDerivAt (fun s : ℝ => σ * p.1 + ε * s) (ε * 1) p.2 :=
        ((hasDerivAt_id p.2).const_mul ε).const_add _
      rw [h.hasDerivWithinAt.derivWithin hu2, mul_one]
    simp only [d2, d3, d4, smul_zero, add_zero, smul_eq_mul] at e1 e2
    have hv1 : v.1 = 0 := by
      rcases smul_eq_zero.1 e1 with h | h
      · exact h
      · exact absurd h (hγ.deriv_ne_zero p.1 hp.1)
    have hv2 : v.2 = 0 := by
      rw [hv1] at e2
      simpa [hε.ne'] using e2
    exact Prod.ext hv1 hv2
  · simpa using mul_lt_mul_of_pos_left h hε
  · simpa using mul_lt_mul_of_pos_left h hε

/-! ### The three deformations -/

/-- **The standard vertical band over an arc and the horizontal band with long chords have the
same class.**  The arc advances along `ν₀` up to the parameter `6 δ` and along `ν₁` from the
parameter `1 - 6 δ` on, the vectors `w₀`, `w₁` are orthogonal to these directions, and the
chords of length `2 η` make an acute angle with the velocity at their middle. -/
theorem IsPathInvariant.exists_eq_frame (hcls : IsPathInvariant K P Q ord cls) (hK : IsOpen K)
    (hσ : σ ≠ 0)
    (hγ : IsArc K P Q γ) (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η)
    (hη' : η ≤ δ / 2)
    (hpos₀ : ∀ t ∈ Icc 0 (6 * δ), 0 < ⟪ν₀, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hpos₁ : ∀ t ∈ Icc (1 - 6 * δ) 1, 0 < ⟪ν₁, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hw₀ : w₀ ≠ 0) (hνw₀ : ⟪ν₀, w₀⟫_ℝ = 0) (hw₁ : w₁ ≠ 0) (hνw₁ : ⟪ν₁, w₁⟫_ℝ = 0)
    (hwin : ∀ t ∈ Icc (4 * δ) (1 - 4 * δ),
      0 ≤ ⟪derivWithin γ (Icc 0 1) t, γ (t + η) - γ (t - η)⟫_ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      cls (fun p => γ p.1) (fun p => σ * p.1 + ε * p.2) =
        cls (ruledFst γ (frameField γ σ δ η w₀ w₁ 1) (tiltCut δ) ε)
          (ruledSnd (tiltCut δ) σ ε) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hchord : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (4 * δ) (1 - 4 * δ),
      γ (pathSnd δ η l t) ≠ γ (pathFst δ η l t) := by
    intro l hl t _ h
    obtain ⟨ha, hab, hb⟩ := path_mem hδ hδ' hη hη' hl t
    exact hab.ne' (hγ.injOn ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h)
  have hNne : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, frameField γ σ δ η w₀ w₁ l t ≠ 0 := fun l hl t =>
    frameField_ne_zero hδ hδ' hη hη' hσ hl hγ.contDiffOn hpos₀ hpos₁ hw₀ hνw₀ hw₁ hνw₁
      (hchord l hl) t
  have hs₀ : ∀ t ∈ Icc 0 (3 * δ), t ∈ Icc 0 (6 * δ) := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have hs₁ : ∀ t ∈ Icc (1 - 3 * δ) 1, t ∈ Icc (1 - 6 * δ) 1 := fun t ht =>
    ⟨by linarith [ht.1], ht.2⟩
  have hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hγ.contDiffOn.comp contDiff_snd.contDiffOn fun q hq => hq.2
  -- the tilt
  obtain ⟨εT, hεT, hT⟩ := exists_isPlanarPath_ruled_tilt (K := K) hK ord
    (N := frameField γ σ δ η w₀ w₁ 0) (ν₀ := ν₀) (ν₁ := ν₁) hδ hδ' hσ hγ.contDiffOn
    (contDiffOn_frameField hδ hδ' hη hη' hγ.contDiffOn h0 σ w₀ w₁) hγ.start hγ.finish hγ.mem
    (fun t ht => by rw [frameField_of_le hδ hδ' ht.2]; exact hνw₀)
    (fun t ht => hpos₀ t (hs₀ t ht))
    (fun t ht => by rw [frameField_of_ge hδ hδ' ht.1]; exact hνw₁)
    (fun t ht => hpos₁ t (hs₁ t ht)) (fun t _ => hNne 0 h0 t)
    (fun t ht κ hκ => frameField_transverse hδ hδ' hη hη' hσ hγ.contDiffOn hγ.injOn
      hγ.deriv_ne_zero hpos₀ hpos₁ hw₀ hνw₀ hw₁ hνw₁ hwin ht hκ)
  -- the path of chords
  obtain ⟨εF, hεF, hF⟩ := exists_isPlanarPath_ruled_exact (K := K) hK ord
    (Γ := fun _ => γ) (N := frameField γ σ δ η w₀ w₁) (ν₀ := ν₀) (ν₁ := ν₁) hδ hδ' hσ hΓ
    (contDiffOn_frameField_family (Γ := fun _ => γ) (lam := id) hδ hδ' hη hη' hΓ contDiff_id
      (fun u hu => hu) σ w₀ w₁)
    (fun _ _ => hγ.start) (fun _ _ => hγ.finish) (fun _ _ => hγ.mem)
    (fun l _ t ht => by rw [frameField_of_le hδ hδ' ht.2]; exact hνw₀)
    (fun _ _ t ht => hpos₀ t (hs₀ t ht))
    (fun l _ t ht => by rw [frameField_of_ge hδ hδ' ht.1]; exact hνw₁)
    (fun _ _ t ht => hpos₁ t (hs₁ t ht)) (fun l hl t _ => hNne l hl t)
  refine ⟨min εT εF, lt_min hεT hεF, fun ε hε => ?_⟩
  have e1 := hcls.path (hT ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩)
  have e2 := hcls.path (hF ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩)
  have c1 : cls (fun p => γ p.1) (fun p => σ * p.1 + ε * p.2) =
      cls (ruledFst γ (frameField γ σ δ η w₀ w₁ 0) (fun t => 0 * tiltCut δ t) ε)
        (ruledSnd (fun t => 0 * tiltCut δ t) σ ε) :=
    hcls.congr (fun p _ => by simp [ruledFst]) (fun p _ => by simp [ruledSnd])
  have c2 : cls
      (ruledFst γ (frameField γ σ δ η w₀ w₁ 0) (fun t => 1 * tiltCut δ t) ε)
      (ruledSnd (fun t => 1 * tiltCut δ t) σ ε) =
      cls (ruledFst γ (frameField γ σ δ η w₀ w₁ 0) (tiltCut δ) ε)
        (ruledSnd (tiltCut δ) σ ε) :=
    hcls.congr (fun p _ => by simp [ruledFst]) (fun p _ => by simp [ruledSnd])
  exact c1.trans (e1.trans (c2.trans e2))

/-- **The horizontal bands with long chords over two arcs have the same class.**  The two
arcs have the same ends, and near each end they advance along a common direction, orthogonal to
`w₀` respectively `w₁`.  The straight path between the arcs, with the frame fields of its
curves, is a planar path: the chords of its curves start at `P` or end at `Q`, and do not
degenerate because `K` is convex and does not contain `P` and `Q`. -/
theorem IsPathInvariant.exists_eq_move (hcls : IsPathInvariant K P Q ord cls) (hK : IsOpen K)
    (hKc : Convex ℝ K) (hP : P ∉ K) (hQ : Q ∉ K) (hPQ : P ≠ Q) (hσ : σ ≠ 0)
    (hγ : IsArc K P Q γ) (hγ' : IsArc K P Q γ')
    (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η) (hη' : η ≤ δ / 2)
    (hpos₀ : ∀ t ∈ Icc 0 (6 * δ), 0 < ⟪ν₀, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hpos₁ : ∀ t ∈ Icc (1 - 6 * δ) 1, 0 < ⟪ν₁, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hpos₀' : ∀ t ∈ Icc 0 (6 * δ), 0 < ⟪ν₀, derivWithin γ' (Icc 0 1) t⟫_ℝ)
    (hpos₁' : ∀ t ∈ Icc (1 - 6 * δ) 1, 0 < ⟪ν₁, derivWithin γ' (Icc 0 1) t⟫_ℝ)
    (hw₀ : w₀ ≠ 0) (hνw₀ : ⟪ν₀, w₀⟫_ℝ = 0) (hw₁ : w₁ ≠ 0) (hνw₁ : ⟪ν₁, w₁⟫_ℝ = 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      cls (ruledFst γ (frameField γ σ δ η w₀ w₁ 1) (tiltCut δ) ε)
          (ruledSnd (tiltCut δ) σ ε) =
        cls (ruledFst γ' (frameField γ' σ δ η w₀ w₁ 1) (tiltCut δ) ε)
          (ruledSnd (tiltCut δ) σ ε) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsnd : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Icc 0 1 ×ˢ Icc 0 1) (Icc 0 1) := fun q hq => hq.2
  have hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (1 - q.1) • γ q.2 + q.1 • γ' q.2)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    ((contDiff_const.sub contDiff_fst).contDiffOn.smul
      (hγ.contDiffOn.comp contDiff_snd.contDiffOn hsnd)).add
      (contDiff_fst.contDiffOn.smul (hγ'.contDiffOn.comp contDiff_snd.contDiffOn hsnd))
  -- the curves of the straight path
  have hΓu : ∀ u : ℝ, ContDiffOn ℝ ∞ (fun t => (1 - u) • γ t + u • γ' t) (Icc 0 1) := fun u =>
    (hγ.contDiffOn.const_smul (1 - u)).add (hγ'.contDiffOn.const_smul u)
  have hder : ∀ u : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun t => (1 - u) • γ t + u • γ' t) (Icc 0 1) t =
        (1 - u) • derivWithin γ (Icc 0 1) t + u • derivWithin γ' (Icc 0 1) t := by
    intro u t ht
    have d1 := ((hγ.contDiffOn.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have d2 := ((hγ'.contDiffOn.differentiableOn (by simp)) t ht).hasDerivWithinAt
    exact ((d1.const_smul (1 - u)).add (d2.const_smul u)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  have hcombo : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := by
    intro u hu a b ha hb
    rcases hu.2.eq_or_lt with rfl | hu1
    · simpa using hb
    · have e1 := mul_pos (sub_pos.2 hu1) ha
      have e2 := mul_nonneg hu.1 hb.le
      linarith
  have hinner : ∀ u ∈ Icc (0 : ℝ) 1, ∀ ν : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ → 0 < ⟪ν, derivWithin γ' (Icc 0 1) t⟫_ℝ →
      0 < ⟪ν, derivWithin (fun t => (1 - u) • γ t + u • γ' t) (Icc 0 1) t⟫_ℝ := by
    intro u hu ν t ht ha hb
    rw [hder u t ht, inner_add_right, inner_smul_right, inner_smul_right]
    exact hcombo u hu _ _ ha hb
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - u) • γ t + u • γ' t ∈ K := fun u hu t ht =>
    hKc (hγ.mem t ht) (hγ'.mem t ht)
      (by linarith [hu.2]) hu.1 (by ring)
  have hstart : ∀ u : ℝ, (1 - u) • γ 0 + u • γ' 0 = P := fun u => by
    rw [hγ.start, hγ'.start, ← add_smul]
    simp
  have hfinish : ∀ u : ℝ, (1 - u) • γ 1 + u • γ' 1 = Q := fun u => by
    rw [hγ.finish, hγ'.finish, ← add_smul]
    simp
  have hneP : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ 0 →
      (1 - u) • γ τ + u • γ' τ ≠ P := by
    intro u hu τ hτ hτ0 h
    rcases hτ.2.eq_or_lt with rfl | hτ1
    · rw [hfinish u] at h
      exact hPQ h.symm
    · exact hP (by
        rw [← h]
        exact hmem u hu τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), hτ1⟩)
  have hneQ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ 1 →
      (1 - u) • γ τ + u • γ' τ ≠ Q := by
    intro u hu τ hτ hτ1 h
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · rw [hstart u] at h
      exact hPQ h
    · exact hQ (by
        rw [← h]
        exact hmem u hu τ ⟨hτ0, lt_of_le_of_ne hτ.2 hτ1⟩)
  have hchord : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (4 * δ) (1 - 4 * δ),
      (1 - u) • γ (pathSnd δ η 1 t) + u • γ' (pathSnd δ η 1 t) ≠
        (1 - u) • γ (pathFst δ η 1 t) + u • γ' (pathFst δ η 1 t) := by
    intro u hu t _
    obtain ⟨e1, e2⟩ := path_one (δ := δ) (η := η) t
    rw [e1, e2]
    have hA := hopfFst_mem hδ' t
    have hB := hopfSnd_mem hδ' t
    rcases hopf_cases hδ hδ' t with ⟨hA0, hB0⟩ | ⟨hB1, hA1⟩
    · rw [hA0, hstart u]
      exact hneP u hu _ ⟨hB0.le, hB.2⟩ hB0.ne'
    · rw [hB1, hfinish u]
      exact (hneQ u hu _ ⟨hA.1, hA1.le⟩ hA1.ne).symm
  obtain ⟨ε₀, hε₀, hM⟩ := exists_isPlanarPath_ruled_exact (K := K) hK ord
    (Γ := fun u t => (1 - u) • γ t + u • γ' t)
    (N := fun u => frameField (fun t => (1 - u) • γ t + u • γ' t) σ δ η w₀ w₁ 1) (ν₀ := ν₀)
    (ν₁ := ν₁) hδ hδ' hσ hΓ
    (contDiffOn_frameField_family (Γ := fun u t => (1 - u) • γ t + u • γ' t) (lam := fun _ => 1)
      hδ hδ' hη hη' hΓ contDiff_const (fun _ _ => h1) σ w₀ w₁)
    (fun u _ => hstart u) (fun u _ => hfinish u) hmem
    (fun u _ t ht => by rw [frameField_of_le hδ hδ' ht.2]; exact hνw₀)
    (fun u hu t ht => hinner u hu ν₀ t ⟨ht.1, by linarith [ht.2]⟩
      (hpos₀ t ⟨ht.1, by linarith [ht.2]⟩) (hpos₀' t ⟨ht.1, by linarith [ht.2]⟩))
    (fun u _ t ht => by rw [frameField_of_ge hδ hδ' ht.1]; exact hνw₁)
    (fun u hu t ht => hinner u hu ν₁ t ⟨by linarith [ht.1], ht.2⟩
      (hpos₁ t ⟨by linarith [ht.1], ht.2⟩) (hpos₁' t ⟨by linarith [ht.1], ht.2⟩))
    (fun u hu t _ => frameField_ne_zero hδ hδ' hη hη' hσ h1 (hΓu u)
      (fun t ht => hinner u hu ν₀ t ⟨ht.1, by linarith [ht.2]⟩ (hpos₀ t ht) (hpos₀' t ht))
      (fun t ht => hinner u hu ν₁ t ⟨by linarith [ht.1], ht.2⟩ (hpos₁ t ht) (hpos₁' t ht))
      hw₀ hνw₀ hw₁ hνw₁ (hchord u hu) t)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have e := hcls.path (hM ε hε)
  have c1 : cls (ruledFst γ (frameField γ σ δ η w₀ w₁ 1) (tiltCut δ) ε)
      (ruledSnd (tiltCut δ) σ ε) =
      cls (ruledFst (fun t => (1 - (0 : ℝ)) • γ t + (0 : ℝ) • γ' t)
        (frameField (fun t => (1 - (0 : ℝ)) • γ t + (0 : ℝ) • γ' t) σ δ η w₀ w₁ 1) (tiltCut δ) ε)
        (ruledSnd (tiltCut δ) σ ε) :=
    hcls.congr (fun p _ => by simp [ruledFst, frameField]) (fun p _ => rfl)
  have c2 : cls (ruledFst (fun t => (1 - (1 : ℝ)) • γ t + (1 : ℝ) • γ' t)
      (frameField (fun t => (1 - (1 : ℝ)) • γ t + (1 : ℝ) • γ' t) σ δ η w₀ w₁ 1) (tiltCut δ) ε)
      (ruledSnd (tiltCut δ) σ ε) =
      cls (ruledFst γ' (frameField γ' σ δ η w₀ w₁ 1) (tiltCut δ) ε)
        (ruledSnd (tiltCut δ) σ ε) :=
    hcls.congr (fun p _ => by simp [ruledFst, frameField]) (fun p _ => rfl)
  exact c1.trans (e.trans c2)

/-- **The standard vertical bands over two arcs which leave their ends along common directions
have the same class.**  The velocities of the two arcs at the first end have a positive
component along `ν₀`, and those at the second end a positive component along `ν₁`. -/
theorem IsPathInvariant.exists_eq_of_inner_pos (hcls : IsPathInvariant K P Q ord cls)
    (hK : IsOpen K) (hKc : Convex ℝ K) (hP : P ∉ K) (hQ : Q ∉ K) (hPQ : P ≠ Q) (hσ : σ ≠ 0)
    (hγ : IsArc K P Q γ) (hγ' : IsArc K P Q γ')
    (h₀ : 0 < ⟪ν₀, derivWithin γ (Icc 0 1) 0⟫_ℝ) (h₀' : 0 < ⟪ν₀, derivWithin γ' (Icc 0 1) 0⟫_ℝ)
    (h₁ : 0 < ⟪ν₁, derivWithin γ (Icc 0 1) 1⟫_ℝ)
    (h₁' : 0 < ⟪ν₁, derivWithin γ' (Icc 0 1) 1⟫_ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      cls (fun p => γ p.1) (fun p => σ * p.1 + ε * p.2) =
        cls (fun p => γ' p.1) (fun p => σ * p.1 + ε * p.2) := by
  have hν₀ : ν₀ ≠ 0 := by
    rintro rfl
    simp at h₀
  have hν₁ : ν₁ ≠ 0 := by
    rintro rfl
    simp at h₁
  obtain ⟨w₀, hw₀, hνw₀⟩ := exists_ne_zero_inner_eq_zero hν₀
  obtain ⟨w₁, hw₁, hνw₁⟩ := exists_ne_zero_inner_eq_zero hν₁
  obtain ⟨r₁, hr₁, ha₁⟩ := exists_pos_inner_pos_start hγ.contDiffOn h₀
  obtain ⟨r₂, hr₂, ha₂⟩ := exists_pos_inner_pos_start hγ'.contDiffOn h₀'
  obtain ⟨r₃, hr₃, ha₃⟩ := exists_pos_inner_pos_finish hγ.contDiffOn h₁
  obtain ⟨r₄, hr₄, ha₄⟩ := exists_pos_inner_pos_finish hγ'.contDiffOn h₁'
  obtain ⟨δ, hδ, hδ', hδ₁, hδ₂, hδ₃, hδ₄⟩ : ∃ δ : ℝ, 0 < δ ∧ 8 * δ < 1 ∧ 6 * δ ≤ r₁ ∧
      6 * δ ≤ r₂ ∧ 6 * δ ≤ r₃ ∧ 6 * δ ≤ r₄ := by
    have e1 := min_le_left (min (min r₁ r₂) (min r₃ r₄)) 1
    have e2 := min_le_right (min (min r₁ r₂) (min r₃ r₄)) 1
    have e3 := min_le_left (min r₁ r₂) (min r₃ r₄)
    have e4 := min_le_right (min r₁ r₂) (min r₃ r₄)
    have e5 := min_le_left r₁ r₂
    have e6 := min_le_right r₁ r₂
    have e7 := min_le_left r₃ r₄
    have e8 := min_le_right r₃ r₄
    have e9 : 0 < min (min (min r₁ r₂) (min r₃ r₄)) 1 :=
      lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)) one_pos
    refine ⟨min (min (min r₁ r₂) (min r₃ r₄)) 1 / 9, by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith
  obtain ⟨η₁, hη₁, hwin⟩ := exists_pos_window hγ.contDiffOn hγ.deriv_ne_zero hδ
  obtain ⟨η₂, hη₂, hwin'⟩ := exists_pos_window hγ'.contDiffOn hγ'.deriv_ne_zero hδ
  have hη : 0 < min (min η₁ η₂) (δ / 2) := lt_min (lt_min hη₁ hη₂) (by positivity)
  have hη' : min (min η₁ η₂) (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hpos₀ : ∀ t ∈ Icc 0 (6 * δ), 0 < ⟪ν₀, derivWithin γ (Icc 0 1) t⟫_ℝ := fun t ht =>
    ha₁ t ⟨ht.1, ht.2.trans hδ₁⟩
  have hpos₀' : ∀ t ∈ Icc 0 (6 * δ), 0 < ⟪ν₀, derivWithin γ' (Icc 0 1) t⟫_ℝ := fun t ht =>
    ha₂ t ⟨ht.1, ht.2.trans hδ₂⟩
  have hpos₁ : ∀ t ∈ Icc (1 - 6 * δ) 1, 0 < ⟪ν₁, derivWithin γ (Icc 0 1) t⟫_ℝ := fun t ht =>
    ha₃ t ⟨by linarith [ht.1], ht.2⟩
  have hpos₁' : ∀ t ∈ Icc (1 - 6 * δ) 1, 0 < ⟪ν₁, derivWithin γ' (Icc 0 1) t⟫_ℝ := fun t ht =>
    ha₄ t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨εa, hεa, hA⟩ := hcls.exists_eq_frame hK hσ hγ hδ hδ' hη
    hη' hpos₀ hpos₁ hw₀ hνw₀ hw₁ hνw₁
    (hwin _ ⟨hη, (min_le_left _ _).trans (min_le_left _ _)⟩)
  obtain ⟨εb, hεb, hB⟩ := hcls.exists_eq_frame hK hσ hγ' hδ hδ'
    hη hη' hpos₀' hpos₁' hw₀ hνw₀ hw₁ hνw₁
    (hwin' _ ⟨hη, (min_le_left _ _).trans (min_le_right _ _)⟩)
  obtain ⟨εm, hεm, hM⟩ := hcls.exists_eq_move hK hKc hP hQ hPQ hσ hγ hγ' hδ
    hδ' hη hη' hpos₀ hpos₁ hpos₀' hpos₁' hw₀ hνw₀ hw₁ hνw₁
  refine ⟨min (min εa εb) εm, lt_min (lt_min hεa hεb) hεm, fun ε hε => ?_⟩
  have hεA : ε ∈ Ioc 0 εa := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hεB : ε ∈ Ioc 0 εb := ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hεM : ε ∈ Ioc 0 εm := ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  exact (hA ε hεA).trans ((hM ε hεM).trans (hB ε hεB).symm)


/-- **The standard vertical bands over an arc and over a comparison arc have the same class.**
The arc does not leave its first end against `e₀` and does not reach its second end along
`e₁`, while the comparison arc leaves its first end along `e₀` and reaches its second end
against `e₁`; so the velocities of the two arcs have positive components along a common
direction at each end. -/
theorem IsPathInvariant.exists_eq_of_comparison (hcls : IsPathInvariant K P Q ord cls)
    (hK : IsOpen K) (hKc : Convex ℝ K) (hP : P ∉ K) (hQ : Q ∉ K) (hσ : σ ≠ 0)
    (hγ : IsArc K P Q γ) {β : ℝ → EuclideanSpace ℝ (Fin 2)} (hβ : IsArc K P Q β)
    {e₀ e₁ : EuclideanSpace ℝ (Fin 2)} (h₀ : 0 ≤ ⟪e₀, derivWithin γ (Icc 0 1) 0⟫_ℝ)
    (hβ₀ : 0 < ⟪e₀, derivWithin β (Icc 0 1) 0⟫_ℝ) (h₁ : ⟪e₁, derivWithin γ (Icc 0 1) 1⟫_ℝ ≤ 0)
    (hβ₁ : ⟪e₁, derivWithin β (Icc 0 1) 1⟫_ℝ < 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      cls (fun p => γ p.1) (fun p => σ * p.1 + ε * p.2) =
        cls (fun p => β p.1) (fun p => σ * p.1 + ε * p.2) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hPQ : P ≠ Q := by
    intro h
    have e := hγ.injOn h0 h1 (by rw [hγ.start, hγ.finish, h])
    norm_num at e
  obtain ⟨ν₀, a₀, b₀⟩ := exists_inner_pos_of_nonneg (e := e₀) (hγ.deriv_ne_zero 0 h0) h₀ hβ₀
  obtain ⟨ν₁, a₁, b₁⟩ := exists_inner_pos_of_nonneg (e := -e₁) (hγ.deriv_ne_zero 1 h1)
    (by rw [inner_neg_left]; linarith) (by rw [inner_neg_left]; linarith)
  exact hcls.exists_eq_of_inner_pos hK hKc hP hQ hPQ hσ hγ hβ a₀ b₀ a₁ b₁

/-! ### The theorem -/

/-- A vertical planar band over an embedded arc has the class of the standard vertical
band over its core. -/
theorem IsPathInvariant.eq_standard (hcls : IsPathInvariant K P Q ord cls)
    {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ} {ε : ℝ}
    (hb : IsPlanarBand K P Q g z)
    (hvert : ∀ p ∈ bandRect, g p = g (p.1, 0)) (hinj : InjOn (fun t => g (t, 0)) (Icc 0 1))
    (hε : 0 < ε) (hσ : 2 * ε < |σ|)
    (hord : ord →
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z (0, s) ≠ z (1, s')) ∧
        0 < σ * (z (1, 0) - z (0, 0))) :
    cls g z =
      cls (fun p => g (p.1, 0)) (fun p => σ * p.1 + ε * p.2) := by
  have e := hcls.path (isPlanarPath_heights hb hvert hinj hε hσ hord)
  have c1 : cls g z =
      cls g (fun p => (1 - (0 : ℝ)) * z p + (0 : ℝ) * (σ * p.1 + ε * p.2)) :=
    hcls.congr (fun p _ => rfl) (fun p _ => by simp)
  have c2 : cls g
      (fun p => (1 - (1 : ℝ)) * z p + (1 : ℝ) * (σ * p.1 + ε * p.2)) =
      cls (fun p => g (p.1, 0)) (fun p => σ * p.1 + ε * p.2) :=
    hcls.congr (fun p hp => hvert p hp) (fun p _ => by simp)
  exact c1.trans (e.trans c2)


/-- **Vertical bands over two arcs of a convex region with the same ends have the same class.**
Let `K` be an open convex region, `P` and `Q` two points outside `K`, and `cls` a function of
planar bands which is invariant along planar paths.  Suppose that `e₀` is nonnegative on `K`
and at `Q`, measured from `P`, that `e₁` is nonnegative on `K` and at `P`, measured from `Q`,
and that some arc `β` of `K` leaves `P` along `e₀` and reaches `Q` against `e₁`.  Then `cls`
takes the same value on any two planar bands from `P` to `Q` which are vertical over embedded
arcs, provided that, when the order of the heights of the two ends matters, no height of the
first end is a height of the second and the two bands have their ends in the same order. -/
theorem IsPathInvariant.eq_of_vertical (hcls : IsPathInvariant K P Q ord cls) (hK : IsOpen K)
    (hKc : Convex ℝ K) (hP : P ∉ K) (hQ : Q ∉ K) {β : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hβ : IsArc K P Q β) {e₀ e₁ : EuclideanSpace ℝ (Fin 2)}
    (he₀ : ∀ x ∈ K, 0 ≤ ⟪e₀, x - P⟫_ℝ) (he₀Q : 0 ≤ ⟪e₀, Q - P⟫_ℝ)
    (he₁ : ∀ x ∈ K, 0 ≤ ⟪e₁, x - Q⟫_ℝ) (he₁P : 0 ≤ ⟪e₁, P - Q⟫_ℝ)
    (hβ₀ : 0 < ⟪e₀, derivWithin β (Icc 0 1) 0⟫_ℝ) (hβ₁ : ⟪e₁, derivWithin β (Icc 0 1) 1⟫_ℝ < 0)
    {g g' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z z' : ℝ × ℝ → ℝ}
    (hb : IsPlanarBand K P Q g z) (hb' : IsPlanarBand K P Q g' z')
    (hvert : ∀ p ∈ bandRect, g p = g (p.1, 0)) (hvert' : ∀ p ∈ bandRect, g' p = g' (p.1, 0))
    (hinj : InjOn (fun t => g (t, 0)) (Icc 0 1)) (hinj' : InjOn (fun t => g' (t, 0)) (Icc 0 1))
    (hne : ord → ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z (0, s) ≠ z (1, s'))
    (hne' : ord → ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z' (0, s) ≠ z' (1, s'))
    (hord : ord → 0 < (z (0, 0) - z (1, 0)) * (z' (0, 0) - z' (1, 0))) :
    cls g z = cls g' z' := by
  have hz0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ := hb.isArc_core hvert hinj
  have hγ' := hb'.isArc_core hvert' hinj'
  -- the slope of the standard heights
  classical
  obtain ⟨σ, hσabs, hsign⟩ : ∃ σ : ℝ, |σ| = 1 ∧ (ord → 0 < σ * (z (1, 0) - z (0, 0))) := by
    by_cases hc : ord ∧ z (1, 0) < z (0, 0)
    · exact ⟨-1, by simp, fun _ => by linarith [hc.2]⟩
    · refine ⟨1, by simp, fun hc' => ?_⟩
      have hne0 := hne hc' 0 hz0 0 hz0
      have hlt : z (0, 0) < z (1, 0) := lt_of_le_of_ne (not_lt.1 fun h => hc ⟨hc', h⟩) hne0
      linarith
  have hσ : σ ≠ 0 := by
    rintro rfl
    simp at hσabs
  have hsign' : ord → 0 < σ * (z' (1, 0) - z' (0, 0)) := by
    intro hc
    have h2 := hsign hc
    have h3 := hord hc
    by_contra hneg
    rw [not_lt] at hneg
    have h4 := mul_pos h2 h3
    have h5 := mul_nonpos_of_nonpos_of_nonneg hneg (mul_self_nonneg (z (1, 0) - z (0, 0)))
    have h6 : σ * (z (1, 0) - z (0, 0)) * ((z (0, 0) - z (1, 0)) * (z' (0, 0) - z' (1, 0))) =
        σ * (z' (1, 0) - z' (0, 0)) * ((z (1, 0) - z (0, 0)) * (z (1, 0) - z (0, 0))) := by
      ring
    linarith
  obtain ⟨εa, hεa, hA⟩ := hcls.exists_eq_of_comparison hK hKc hP hQ hσ hγ hβ
    (hγ.inner_start_nonneg he₀ he₀Q) hβ₀ (hγ.inner_finish_nonpos he₁ he₁P) hβ₁
  obtain ⟨εb, hεb, hB⟩ := hcls.exists_eq_of_comparison hK hKc hP hQ hσ hγ' hβ
    (hγ'.inner_start_nonneg he₀ he₀Q) hβ₀ (hγ'.inner_finish_nonpos he₁ he₁P) hβ₁
  have hε : 0 < min (min εa εb) (1 / 4) := lt_min (lt_min hεa hεb) (by norm_num)
  have hε4 : 2 * min (min εa εb) (1 / 4) < |σ| := by
    rw [hσabs]
    linarith [min_le_right (min εa εb) (1 / 4 : ℝ)]
  have eH := hcls.eq_standard hb hvert hinj hε hε4 fun hc => ⟨hne hc, hsign hc⟩
  have eH' := hcls.eq_standard hb' hvert' hinj' hε hε4 fun hc => ⟨hne' hc, hsign' hc⟩
  have hεA : min (min εa εb) (1 / 4) ∈ Ioc 0 εa :=
    ⟨hε, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hεB : min (min εa εb) (1 / 4) ∈ Ioc 0 εb :=
    ⟨hε, (min_le_left _ _).trans (min_le_right _ _)⟩
  exact eH.trans ((hA _ hεA).trans ((hB _ hεB).symm.trans eH'.symm))

end Skein.DiscArc
