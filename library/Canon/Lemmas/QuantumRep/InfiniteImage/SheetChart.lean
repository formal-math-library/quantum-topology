/-
Sheet coordinates over the region where the standard surface has two sheets.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.SheetAnnuli

/-!
# Sheet coordinates

Over the region of the plane where the profile is positive the map
`(w, s) ↦ (re w, im w, s √(profile g (re w) (im w)))` is a chart of `ℝ³`: the level `s = 1` is
the upper sheet of the standard surface of genus `g`, the level `s = -1` the lower sheet, and
the levels `|s| < 1` fill the handlebody between them.  Framed links drawn in these coordinates
— planar bands carried at levels that may differ from band to band and vary along a band, so
that their shadows in the plane may cross — are framed links of every open subset of `ℝ³` that
contains them, and smooth families of such pictures are isotopies.

## Main definitions and statements

* `Surface.StandardModel.sheetDomain g`, `Surface.StandardModel.sheetChart g`: the region of
  the coordinates and the chart; `Surface.StandardModel.sheetCoord g`: its inverse.
* `Surface.StandardModel.defect_sheetChart`: in these coordinates the function cutting out the
  surface is `(s² - 1) · profile`; the levels `|s| ≤ 1` lie in the closed handlebody.
* `Surface.StandardModel.isBandFamily_sheetChart`,
  `Surface.StandardModel.exists_framedLink_opens_sheetChart`,
  `Surface.StandardModel.bandIsotopic_sheetChart`: band families of the region of the
  coordinates, and smooth families of them, give framed links and isotopies of bands.
* `Surface.StandardModel.levelBand`, `Surface.StandardModel.isBandFamily_levelBand`,
  `Surface.StandardModel.isBandFamily_levelBand_const`: planar bands carried at levels.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein

variable {g n : ℕ}

/-! ### The chart -/

/-- The region of sheet coordinates: the pairs `(w, s)` with `w` in the region of the plane
where the profile is positive. -/
def sheetDomain (g : ℕ) : TopologicalSpace.Opens (ℂ × ℝ) :=
  ⟨{p | p.1 ∈ sheetRegion g}, (sheetRegion g).isOpen.preimage continuous_fst⟩

/-- Membership in the region of sheet coordinates. -/
theorem mem_sheetDomain {p : ℂ × ℝ} : p ∈ sheetDomain g ↔ 0 < profile g p.1.re p.1.im :=
  Iff.rfl

/-- Sheet coordinates: the point at the level `s` over the point `w` of the plane is
`(re w, im w, s √(profile g (re w) (im w)))`. -/
def sheetChart (g : ℕ) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sheet g p.2 p.1

/-- At the level `1` the chart is the upper sheet. -/
theorem sheetChart_one (g : ℕ) (w : ℂ) : sheetChart g (w, 1) = sheet g 1 w :=
  rfl

/-- The chart is smooth on the region of sheet coordinates. -/
theorem contDiffOn_sheetChart (g : ℕ) :
    ContDiffOn ℝ ∞ (sheetChart g) (sheetDomain g : Set (ℂ × ℝ)) := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (Complex.reCLM.contDiff.comp contDiff_fst).contDiffOn
  · exact (Complex.imCLM.contDiff.comp contDiff_fst).contDiffOn
  · exact contDiff_snd.contDiffOn.mul
      (((contDiff_profile_complex g).comp contDiff_fst).contDiffOn.sqrt
        fun p hp => (mem_sheetDomain.1 hp).ne')

/-- The chart as a smooth map from the region of sheet coordinates to `ℝ³`. -/
theorem contMDiff_sheetChart_val (g : ℕ) :
    ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ fun p : sheetDomain g => sheetChart g p :=
  (contDiffOn_sheetChart g).contMDiffOn.comp_contMDiff contMDiff_subtype_val fun p => p.2

/-- The sheet coordinates of a point of `ℝ³`: its projection to the plane and its height
divided by the square root of the profile there. -/
def sheetCoord (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (planeProj q, q 2 / Real.sqrt (profile g (q 0) (q 1)))

/-- The sheet coordinates of the point of the chart at `p` are `p`. -/
theorem sheetCoord_sheetChart {p : ℂ × ℝ} (hp : p ∈ sheetDomain g) :
    sheetCoord g (sheetChart g p) = p := by
  have hpos : 0 < Real.sqrt (profile g p.1.re p.1.im) := Real.sqrt_pos.2 (mem_sheetDomain.1 hp)
  refine Prod.ext (planeProj_sheet g p.2 p.1) ?_
  simp only [sheetCoord, sheetChart, sheet, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact mul_div_cancel_right₀ _ hpos.ne'

/-- The part of `ℝ³` over the region of the sheets is open. -/
theorem isOpen_setOf_profile_pos (g : ℕ) :
    IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < profile g (q 0) (q 1)} := by
  unfold profile
  exact isOpen_lt continuous_const (by fun_prop)

/-- The sheet coordinates are smooth over the region of the sheets. -/
theorem contDiffOn_sheetCoord (g : ℕ) :
    ContDiffOn ℝ ∞ (sheetCoord g) {q : EuclideanSpace ℝ (Fin 3) | 0 < profile g (q 0) (q 1)} := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hP : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => profile g (q 0) (q 1) := by
    unfold profile
    fun_prop
  refine contDiff_planeProj.contDiffOn.prodMk (h2.contDiffOn.div
    (hP.contDiffOn.sqrt fun q hq => ?_) fun q hq => ?_)
  · exact (show 0 < profile g (q 0) (q 1) from hq).ne'
  · exact (Real.sqrt_pos.2 (show 0 < profile g (q 0) (q 1) from hq)).ne'

/-- The chart is injective on the region of sheet coordinates. -/
theorem injOn_sheetChart (g : ℕ) : InjOn (sheetChart g) (sheetDomain g : Set (ℂ × ℝ)) :=
  fun p hp p' hp' h => by
    rw [← sheetCoord_sheetChart hp, h, sheetCoord_sheetChart hp']

/-- The chart is an immersion on the region of sheet coordinates. -/
theorem injective_mfderiv_sheetChart_val (g : ℕ) (p : sheetDomain g) :
    Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun p : sheetDomain g => sheetChart g p) p) := by
  have hmem : sheetChart g p ∈ {q : EuclideanSpace ℝ (Fin 3) | 0 < profile g (q 0) (q 1)} := by
    have h := mem_sheetDomain.1 p.2
    simpa [sheetChart, sheet] using h
  exact injective_mfderiv_of_comp_eq_subtype_val (P := sheetCoord g)
    ((contMDiff_sheetChart_val g).mdifferentiableAt (by simp))
    (((contDiffOn_sheetCoord g).contDiffAt
      ((isOpen_setOf_profile_pos g).mem_nhds hmem)).differentiableAt (by simp)).mdifferentiableAt
    fun y => sheetCoord_sheetChart y.2

/-- In sheet coordinates the function cutting out the standard surface is
`(s² - 1) · profile`. -/
theorem defect_sheetChart {p : ℂ × ℝ} (hp : p ∈ sheetDomain g) :
    defect g (sheetChart g p) = (p.2 ^ 2 - 1) * profile g p.1.re p.1.im := by
  have h := (mem_sheetDomain.1 hp).le
  simp only [defect, sheetChart, sheet, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [mul_pow, Real.sq_sqrt h]
  ring

/-- The levels `|s| ≤ 1` lie in the closed handlebody bounded by the standard surface. -/
theorem defect_sheetChart_nonpos {p : ℂ × ℝ} (hp : p ∈ sheetDomain g) (hs : |p.2| ≤ 1) :
    defect g (sheetChart g p) ≤ 0 := by
  rw [defect_sheetChart hp]
  have h1 : p.2 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hs
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mem_sheetDomain.1 hp).le

/-- The levels `|s| ≤ 1` lie in every subset of `ℝ³` that contains the closed handlebody. -/
theorem sheetChart_mem_of_abs_le_one {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : {q | defect g q ≤ 0} ⊆ U) {p : ℂ × ℝ} (hp : p ∈ sheetDomain g) (hs : |p.2| ≤ 1) :
    sheetChart g p ∈ U :=
  hU (defect_sheetChart_nonpos hp hs)

/-! ### Bands in sheet coordinates -/

/-- A family of bands of the region of sheet coordinates is carried by the chart to a family of
bands of `ℝ³`. -/
theorem isBandFamily_sheetChart {b : Fin n → ℝ × ℝ → ℂ × ℝ} (hb : IsBandFamily 𝓘(ℝ, ℂ × ℝ) b)
    (hΩ : ∀ i p, b i p ∈ sheetDomain g) : IsBandFamily (𝓡 3) fun i p => sheetChart g (b i p) :=
  hb.comp_opens hΩ (contMDiff_sheetChart_val g)
    (fun x y h => Subtype.ext (injOn_sheetChart g x.2 y.2 h))
    (injective_mfderiv_sheetChart_val g) fun _ => BoundarylessManifold.isInteriorPoint

/-- **Framed links in sheet coordinates.**  If the chart carries all values of a family of bands
of the region of sheet coordinates into the open subset `U` of `ℝ³`, the image of the set they
sweep out is a framed link of `U`. -/
theorem exists_framedLink_opens_sheetChart {b : Fin n → ℝ × ℝ → ℂ × ℝ}
    (hb : IsBandFamily 𝓘(ℝ, ℂ × ℝ) b) (hΩ : ∀ i p, b i p ∈ sheetDomain g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ i p, sheetChart g (b i p) ∈ U) :
    ∃ N : FramedLink (𝓡 3) U, Subtype.val '' (N : Set U) = sheetChart g '' bandSet b := by
  obtain ⟨N, hN⟩ := FramedLink.exists_of_forall_mem_opens (U := U)
    (isBandFamily_sheetChart hb hΩ) hU
  exact ⟨N, hN.trans (bandSet_comp (sheetChart g) b)⟩

/-- **Isotopies in sheet coordinates.**  A smooth one-parameter family of families of bands of
the region of sheet coordinates, carried by the chart into the open subset `U` of `ℝ³`, joins
the framed links of `U` drawn by its members at the times `0` and `1` by an isotopy of bands. -/
theorem bandIsotopic_sheetChart {B : ℝ → Fin n → ℝ × ℝ → ℂ × ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, ℂ × ℝ) (B u))
    (hΩ : ∀ u i p, B u i p ∈ sheetDomain g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ u i p, sheetChart g (B u i p) ∈ U) {N₀ N₁ : FramedLink (𝓡 3) U}
    (h0 : Subtype.val '' (N₀ : Set U) = sheetChart g '' bandSet (B 0))
    (h1 : Subtype.val '' (N₁ : Set U) = sheetChart g '' bandSet (B 1)) : N₀.BandIsotopic N₁ := by
  refine FramedLink.bandIsotopic_of_forall_mem_opens
    (F := fun u i p => sheetChart g (B u i p)) (fun i => ?_)
    (fun u hu => isBandFamily_sheetChart (hband u hu) (hΩ u)) hU
    (h0.trans (bandSet_comp (sheetChart g) (B 0)).symm)
    (h1.trans (bandSet_comp (sheetChart g) (B 1)).symm)
  exact ((contDiffOn_sheetChart g).comp_contDiff (hB i) fun p => hΩ p.1 i p.2).contMDiff

/-! ### Planar bands at levels -/

/-- A band of the plane carried at a level which may vary along the band. -/
def levelBand (b : ℝ × ℝ → ℂ) (ℓ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ × ℝ :=
  (b p, ℓ p)

/-- **Bands at levels.**  Smooth maps `b i` of the plane of parameters to the plane, of period
`1` in the first variable and immersive on the strip, carried at smooth levels `ℓ i` of period
`1`, form a family of bands of `ℂ × ℝ` as soon as two points of strips with the same image in
the plane and the same level lie in the same strip, have the same second coordinate and first
coordinates differing by an integer.  The shadows of the bands in the plane may cross where
their levels differ. -/
theorem isBandFamily_levelBand {b : Fin n → ℝ × ℝ → ℂ} {ℓ : Fin n → ℝ × ℝ → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hℓ : ∀ i, ContDiff ℝ ∞ (ℓ i))
    (hbper : ∀ i s t, b i (s + 1, t) = b i (s, t))
    (hℓper : ∀ i s t, ℓ i (s + 1, t) = ℓ i (s, t))
    (himm : ∀ i s t, |t| ≤ 1 → Injective (fderiv ℝ (b i) (s, t)))
    (hinj : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b i (s, t) = b j (s', t') →
      ℓ i (s, t) = ℓ j (s', t') → i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) :
    IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun i => levelBand (b i) (ℓ i) := by
  refine ⟨fun i => ((hb i).prodMk (hℓ i)).contMDiff, fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · exact Prod.ext (hbper i s t) (hℓper i s t)
  · have hbd : DifferentiableAt ℝ (b i) (s, t) := (hb i).differentiable (by simp) _
    have hℓd : DifferentiableAt ℝ (ℓ i) (s, t) := (hℓ i).differentiable (by simp) _
    have hfd : fderiv ℝ (levelBand (b i) (ℓ i)) (s, t) =
        (fderiv ℝ (b i) (s, t)).prod (fderiv ℝ (ℓ i) (s, t)) := hbd.fderiv_prodMk hℓd
    rw [mfderiv_eq_fderiv, hfd]
    intro v w hvw
    exact himm i s t ht (congrArg Prod.fst hvw)
  · exact hinj i j s t s' t' ht ht' (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- **Planar bands at constant levels.**  Bands of the plane, each carried at its own constant
level, form a family of bands of `ℂ × ℝ` when bands at the same level are disjoint. -/
theorem isBandFamily_levelBand_const {b : Fin n → ℝ × ℝ → ℂ} {ℓ : Fin n → ℝ}
    (hb : ∀ i, IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 => b i)
    (hd : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b i (s, t) = b j (s', t') → ℓ i = ℓ j → i = j) :
    IsBandFamily 𝓘(ℝ, ℂ × ℝ) fun i => levelBand (b i) fun _ => ℓ i := by
  refine isBandFamily_levelBand (fun i => contMDiff_iff_contDiff.1 ((hb i).1 0))
    (fun i => contDiff_const) (fun i => (hb i).2.1 0) (fun _ _ _ => rfl) (fun i s t ht => ?_)
    (fun i j s t s' t' ht ht' h hℓ => ?_)
  · have h := (hb i).2.2.1 0 s t ht
    rwa [mfderiv_eq_fderiv] at h
  · obtain rfl := hd i j s t s' t' ht ht' h hℓ
    exact ⟨rfl, ((hb i).2.2.2.1 0 0 s t s' t' ht ht' h).2⟩

/-- The chart carries the set swept out by planar bands at the common constant level `s` to the
image under the sheet of level `s` of the set swept out in the plane. -/
theorem image_sheetChart_bandSet_levelBand (g : ℕ) (b : Fin n → ℝ × ℝ → ℂ) (s : ℝ) :
    sheetChart g '' bandSet (fun i => levelBand (b i) fun _ => s) = sheet g s '' bandSet b := by
  ext q
  constructor
  · rintro ⟨_, ⟨i, σ, t, ht, rfl⟩, rfl⟩
    exact ⟨b i (σ, t), ⟨i, σ, t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, σ, t, ht, rfl⟩, rfl⟩
    exact ⟨levelBand (b i) (fun _ => s) (σ, t), ⟨i, σ, t, ht, rfl⟩, rfl⟩

end Surface.StandardModel
