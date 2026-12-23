/-
Flat annuli on the upper sheet of the standard surface of genus `g`, as framed links.
-/
import Canon.Lemmas.Skein.BandFamilyRegion
import Canon.Lemmas.Skein.PlanarAnnuli
import Canon.Lemmas.Surface.StandardSmooth
import Canon.QuantumRep.OperatorSpace

/-!
# Flat annuli on the upper sheet of the standard surface

Over the open region of the plane where the polynomial `Surface.StandardModel.profile g` is
positive (the open unit disc minus the closed holes), the standard surface of genus `g` has two
sheets `z = ± √(profile g x y)`.  A family of pairwise disjoint annuli of that region, given by a
family of bands of the plane, lifts to the upper sheet, and the lifted annuli are at the same
time

* a framed link of `ℝ³`, swept out by the lifted bands (`Surface.StandardModel.sheetBand`);
* the image of a framed link of every open subset of `ℝ³` that contains the lifted bands;
* the shadow, at height `0`, of a framed link of the thickened standard surface: a flat link,
  framed by the surface.

A smooth one-parameter family of such planar families lifts to an isotopy of bands.  Round
annuli are the first example.

## Main definitions and statements

* `Surface.StandardModel.sheetRegion g`: the open region of the plane `ℂ`.
* `Surface.StandardModel.upperSheet g`: the upper sheet as a map from the region to the standard
  surface; it is smooth and injective.
* `Surface.StandardModel.sheetBand`: the lift of a band of the plane;
  `Surface.StandardModel.isBandFamily_sheetBand`, `Surface.StandardModel.bandSet_sheetBand`.
* `Surface.StandardModel.exists_framedLink_opens_sheet`: the framed link of an open subset;
  `Surface.StandardModel.bandIsotopic_sheet`: lifted families are isotopic there.
* `Surface.StandardModel.exists_framedLink_shadow_sheet`: the flat framed link of the thickened
  surface, and `Surface.StandardModel.image_flat_eq`: its image under a thickening.
* `Surface.StandardModel.AnnuliInRegion`: round annuli of the region, with their clamped bands
  `Surface.StandardModel.AnnuliInRegion.isBandFamily_clampBand`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli

/-- The open region of the plane over which the standard surface of genus `g` has two sheets:
the points where the profile is positive, that is, the open unit disc minus the closed holes. -/
def sheetRegion (g : ℕ) : TopologicalSpace.Opens ℂ :=
  ⟨{w | 0 < profile g w.re w.im}, by
    unfold profile
    exact isOpen_lt continuous_const (by fun_prop)⟩

/-- Membership in the region of the sheets. -/
theorem mem_sheetRegion {g : ℕ} {w : ℂ} : w ∈ sheetRegion g ↔ 0 < profile g w.re w.im :=
  Iff.rfl

/-- The profile is a smooth function on the plane. -/
theorem contDiff_profile_complex (g : ℕ) : ContDiff ℝ ∞ fun w : ℂ => profile g w.re w.im := by
  have hre : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  unfold profile
  fun_prop

/-- The sheets are smooth over the region where the profile is positive. -/
theorem contDiffOn_sheet (g : ℕ) (s : ℝ) :
    ContDiffOn ℝ ∞ (sheet g s) (sheetRegion g : Set ℂ) := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffOn
  · exact Complex.imCLM.contDiff.contDiffOn
  · exact contDiffOn_const.mul
      ((contDiff_profile_complex g).contDiffOn.sqrt fun w hw => (mem_sheetRegion.1 hw).ne')

/-- The upper sheet of the standard surface of genus `g`, as a map from the region of the plane
where the profile is positive to the surface: `w ↦ (re w, im w, √(profile g (re w) (im w)))`. -/
def upperSheet (g : ℕ) (w : sheetRegion g) : Surface.standard g :=
  ⟨sheet g 1 w, sheet_mem_carrier (one_pow 2) (mem_sheetRegion.1 w.2).le⟩

/-- The point of the upper sheet over `w`, in `ℝ³`. -/
@[simp]
theorem coe_upperSheet (g : ℕ) (w : sheetRegion g) :
    (upperSheet g w : EuclideanSpace ℝ (Fin 3)) = sheet g 1 w :=
  rfl

/-- The upper sheet is smooth as a map into `ℝ³`. -/
theorem contMDiff_sheet_val (g : ℕ) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w : sheetRegion g => sheet g 1 w :=
  (contDiffOn_sheet g 1).contMDiffOn.comp_contMDiff contMDiff_subtype_val fun w => w.2

/-- The upper sheet is a smooth map into the standard surface. -/
theorem contMDiff_upperSheet (g : ℕ) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (upperSheet g) :=
  Surface.contMDiff_standard_of_comp_val g (contMDiff_sheet_val g)

/-- The projection of `ℝ³` to the plane of the first two coordinates, as a map to `ℂ`. -/
def planeProj (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨q 0, q 1⟩

/-- The projection to the plane is smooth. -/
theorem contDiff_planeProj : ContDiff ℝ ∞ planeProj := by
  have h : planeProj = fun q : EuclideanSpace ℝ (Fin 3) =>
      Complex.equivRealProdCLM.symm (q 0, q 1) := by
    funext q
    apply Complex.ext <;> simp [planeProj]
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)

/-- The projection to the plane of the point of a sheet over `w` is `w`. -/
@[simp]
theorem planeProj_sheet (g : ℕ) (s : ℝ) (w : ℂ) : planeProj (sheet g s w) = w := by
  apply Complex.ext <;> simp [planeProj, sheet]

/-- The sheets are injective. -/
theorem injective_sheet (g : ℕ) (s : ℝ) : Injective (sheet g s) := fun w w' h => by
  rw [← planeProj_sheet g s w, h, planeProj_sheet]

/-- The upper sheet over the region, as a map into `ℝ³`, is an immersion. -/
theorem injective_mfderiv_sheet_val (g : ℕ) (w : sheetRegion g) :
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w : sheetRegion g => sheet g 1 w) w) :=
  injective_mfderiv_of_comp_eq_subtype_val (P := planeProj)
    ((contMDiff_sheet_val g).mdifferentiableAt (by simp))
    (contDiff_planeProj.contMDiff.mdifferentiableAt (by simp)) fun y => planeProj_sheet g 1 y

/-- The upper sheet is injective. -/
theorem injective_upperSheet (g : ℕ) : Injective (upperSheet g) := fun _ _ h =>
  Subtype.ext (injective_sheet g 1 (congrArg Subtype.val h))

/-! ### Lifting bands of the plane to the upper sheet -/

section Lift

variable {g n : ℕ}

/-- The lift of a band of the plane to the upper sheet of the standard surface of genus `g`. -/
def sheetBand (g : ℕ) (b : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sheet g 1 (b p)

/-- The lifted bands sweep out the lift of the set swept out in the plane. -/
theorem bandSet_sheetBand (g : ℕ) (b : Fin n → ℝ × ℝ → ℂ) :
    bandSet (fun i => sheetBand g (b i)) = sheet g 1 '' bandSet b :=
  bandSet_comp (sheet g 1) b

/-- **Lifted bands are bands of `ℝ³`.**  A family of bands of the plane all of whose values
lie in the region of the sheets lifts to a family of bands of `ℝ³` on the upper sheet. -/
theorem isBandFamily_sheetBand {b : Fin n → ℝ × ℝ → ℂ} (hb : IsBandFamily 𝓘(ℝ, ℂ) b)
    (hΩ : ∀ i p, b i p ∈ sheetRegion g) : IsBandFamily (𝓡 3) fun i => sheetBand g (b i) :=
  hb.comp_opens hΩ (contMDiff_sheet_val g) (fun _ _ hw => Subtype.ext (injective_sheet g 1 hw))
    (injective_mfderiv_sheet_val g) fun _ => BoundarylessManifold.isInteriorPoint

/-- **The lifted bands in an open subset of `ℝ³`.**  If all values of the lifted bands lie in
the open subset `U`, the lifted annuli are the image of a framed link of `U`. -/
theorem exists_framedLink_opens_sheet {b : Fin n → ℝ × ℝ → ℂ} (hb : IsBandFamily 𝓘(ℝ, ℂ) b)
    (hΩ : ∀ i p, b i p ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (hU : ∀ i p, sheet g 1 (b i p) ∈ U) :
    ∃ N : FramedLink (𝓡 3) U, Subtype.val '' (N : Set U) = sheet g 1 '' bandSet b := by
  obtain ⟨N, hN⟩ := FramedLink.exists_of_forall_mem_opens (U := U)
    (isBandFamily_sheetBand hb hΩ) hU
  exact ⟨N, hN.trans (bandSet_sheetBand g b)⟩

/-- **Lifted isotopies.**  A smooth one-parameter family of families of bands of the region,
whose lifts stay in the open subset `U` of `ℝ³`, joins the framed links of `U` that lift its
members at the times `0` and `1` by an isotopy of bands of `U`. -/
theorem bandIsotopic_sheet {B : ℝ → Fin n → ℝ × ℝ → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, ℂ) (B u))
    (hΩ : ∀ u i p, B u i p ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ u i p, sheet g 1 (B u i p) ∈ U) {N₀ N₁ : FramedLink (𝓡 3) U}
    (h0 : Subtype.val '' (N₀ : Set U) = sheet g 1 '' bandSet (B 0))
    (h1 : Subtype.val '' (N₁ : Set U) = sheet g 1 '' bandSet (B 1)) : N₀.BandIsotopic N₁ := by
  refine FramedLink.bandIsotopic_of_forall_mem_opens
    (F := fun u i => sheetBand g (B u i)) (fun i => ?_)
    (fun u hu => isBandFamily_sheetBand (hband u hu) (hΩ u)) hU
    (h0.trans (bandSet_sheetBand g (B 0)).symm) (h1.trans (bandSet_sheetBand g (B 1)).symm)
  exact ((contDiffOn_sheet g 1).comp_contDiff (hB i) fun p => hΩ p.1 i p.2).contMDiff

end Lift

/-! ### The flat copy in the thickened surface -/

/-- The upper sheet at height `0` in the thickened standard surface. -/
def flatSheet (g : ℕ) (w : sheetRegion g) :
    QuantumRep.punctured (∅ : Set (Surface.standard g)) × ℝ :=
  (⟨upperSheet g w, QuantumRep.mem_punctured.2 (by simp)⟩, 0)

/-- The flat copy of the upper sheet is smooth. -/
theorem contMDiff_flatSheet (g : ℕ) :
    ContMDiff 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (flatSheet g) :=
  ((ContMDiff.subtypeVal_comp_iff (QuantumRep.punctured (∅ : Set (Surface.standard g))) _).1
    (contMDiff_upperSheet g)).prodMk contMDiff_const

/-- The flat copy of the upper sheet is injective. -/
theorem injective_flatSheet (g : ℕ) : Injective (flatSheet g) := fun _ _ h =>
  injective_upperSheet g (congrArg (fun q => (q.1 : Surface.standard g)) h)

/-- The flat copy of the upper sheet is an immersion. -/
theorem injective_mfderiv_flatSheet (g : ℕ) (w : sheetRegion g) :
    Injective (mfderiv 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (flatSheet g) w) := by
  have hP : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun q : QuantumRep.punctured (∅ : Set (Surface.standard g)) × ℝ =>
        planeProj ((q.1 : Surface.standard g) : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_planeProj.contMDiff.comp
      ((Surface.contMDiff_standard_val g).comp (contMDiff_subtype_val.comp contMDiff_fst))
  exact injective_mfderiv_of_comp_eq_subtype_val
    ((contMDiff_flatSheet g).mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
    fun y => planeProj_sheet g 1 y

section Flat

variable {g n : ℕ}

/-- The lift of a subset of the closed region where the profile is non-negative lies on the
standard surface. -/
theorem image_sheet_subset_standard {T : Set ℂ} (hT : ∀ w ∈ T, 0 ≤ profile g w.re w.im) :
    sheet g 1 '' T ⊆ Surface.standard g := by
  rintro _ ⟨w, hw, rfl⟩
  exact sheet_mem_carrier (one_pow 2) (hT w hw)

/-- **The lifted annuli as a flat framed link of the thickened surface.**  For a family of bands
of the region of the sheets, some framed link of the thickened standard surface has as its shadow
the lifted annuli at height `0`: it is the link of the core circles of the annuli with the
framing of the surface. -/
theorem exists_framedLink_shadow_sheet {b : Fin n → ℝ × ℝ → ℂ} (hb : IsBandFamily 𝓘(ℝ, ℂ) b)
    (hΩ : ∀ i p, b i p ∈ sheetRegion g) :
    ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (QuantumRep.punctured (∅ : Set (Surface.standard g)) × ℝ),
      QuantumRep.shadow K =
        {q | (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ sheet g 1 '' bandSet b ∧ q.2 = 0} := by
  have hβ := hb.comp_opens hΩ (contMDiff_flatSheet g) (injective_flatSheet g)
    (injective_mfderiv_flatSheet g) fun _ => BoundarylessManifold.isInteriorPoint
  refine ⟨⟨_, n, _, hβ, rfl⟩, ?_⟩
  have hset := bandSet_comp_opens b hΩ (flatSheet g)
  refine (congrArg (fun T => Prod.map Subtype.val id '' T) hset).trans ?_
  ext q
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨⟨w, ⟨i, s, t, ht, rfl⟩, hw⟩, hq⟩
    exact ⟨flatSheet g ⟨b i (s, t), hΩ i (s, t)⟩, ⟨⟨b i (s, t), hΩ i (s, t)⟩,
      ⟨i, s, t, ht, rfl⟩, rfl⟩, Prod.ext (Subtype.ext hw) hq.symm⟩

/-- The image of the flat copy of a subset `T` of the standard surface under a map `j` of the
thickened surface into `ℝ³` which is the inclusion at height `0` is the subset itself. -/
theorem image_flat_eq {j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ∀ p : Surface.standard g, j (p, 0) = p) {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : T ⊆ Surface.standard g) :
    j '' {q | (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ T ∧ q.2 = 0} = T := by
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
    have ht' : t = 0 := ht
    subst ht'
    rw [hj]
    exact hp
  · intro hx
    exact ⟨(⟨x, hT hx⟩, 0), ⟨hx, rfl⟩, hj _⟩

/-- **The flat link and its image.**  For a family of bands of the region of the sheets, an open
subset `U` of `ℝ³` containing the lifted bands and a map `j` of the thickened surface into `ℝ³`
which is the inclusion at height `0`, there are a framed link `K` of the thickened surface with
shadow at height `0` and a framed link `N` of `U` whose image in `ℝ³` is `j(K)`: both are the
lifted annuli. -/
theorem exists_flat_links {b : Fin n → ℝ × ℝ → ℂ} (hb : IsBandFamily 𝓘(ℝ, ℂ) b)
    (hΩ : ∀ i p, b i p ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (hU : ∀ i p, sheet g 1 (b i p) ∈ U)
    {j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ∀ p : Surface.standard g, j (p, 0) = p) :
    ∃ (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (QuantumRep.punctured (∅ : Set (Surface.standard g)) × ℝ)) (N : FramedLink (𝓡 3) U),
      QuantumRep.shadow K ⊆ univ ×ˢ {0} ∧
      Subtype.val '' (N : Set U) = j '' QuantumRep.shadow K ∧
      Subtype.val '' (N : Set U) = sheet g 1 '' bandSet b := by
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_sheet hb hΩ
  obtain ⟨N, hN⟩ := exists_framedLink_opens_sheet hb hΩ hU
  refine ⟨K, N, ?_, ?_, hN⟩
  · rw [hK]
    rintro q ⟨-, hq⟩
    exact ⟨mem_univ _, hq⟩
  · rw [hN, hK, image_flat_eq hj]
    refine image_sheet_subset_standard ?_
    rintro w ⟨i, s, t, -, rfl⟩
    exact (mem_sheetRegion.1 (hΩ i (s, t))).le

end Flat

/-! ### Round annuli of the region -/

section Annuli

variable {n : ℕ}

/-- The abscissa of the point of the unit circle at the angle `s`, counted in full turns. -/
theorem re_curve (s : ℝ) : (CircleBand.curve s).re = Real.cos (2 * Real.pi * s) := by
  rw [CircleBand.curve, show (2 * Real.pi * s * Complex.I : ℂ) =
    ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- The ordinate of the point of the unit circle at the angle `s`, counted in full turns. -/
theorem im_curve (s : ℝ) : (CircleBand.curve s).im = Real.sin (2 * Real.pi * s) := by
  rw [CircleBand.curve, show (2 * Real.pi * s * Complex.I : ℂ) =
    ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- The round annuli of centres `c i` and radii `ρ₁ i < ρ₂ i` are pairwise disjoint annuli of the
region of the plane over which the standard surface of genus `g` has two sheets, with room
around each of them: the profile is positive on the annulus with the same centre and the radii
`(3 ρ₁ i - ρ₂ i) / 2` and `(3 ρ₂ i - ρ₁ i) / 2`, twice as wide. -/
structure AnnuliInRegion (g : ℕ) (c : Fin n → ℂ) (ρ₁ ρ₂ : Fin n → ℝ) : Prop where
  /-- The inner radii are positive. -/
  pos : ∀ i, 0 < ρ₁ i
  /-- The inner radius is less than the outer radius. -/
  lt : ∀ i, ρ₁ i < ρ₂ i
  /-- Different annuli are disjoint. -/
  disjoint : ∀ i j z, ρ₁ i ≤ ‖z - c i‖ → ‖z - c i‖ ≤ ρ₂ i → ρ₁ j ≤ ‖z - c j‖ →
    ‖z - c j‖ ≤ ρ₂ j → i = j
  /-- The profile is positive on the widened annuli. -/
  profile_pos : ∀ i w, (3 * ρ₁ i - ρ₂ i) / 2 ≤ ‖w - c i‖ → ‖w - c i‖ ≤ (3 * ρ₂ i - ρ₁ i) / 2 →
    0 < profile g w.re w.im

/-- The points of the band of a round annulus with `|t| ≤ 2` lie in the annulus twice as
wide. -/
theorem annulusBand_mem_wide {c : ℂ} {ρ₁ ρ₂ : ℝ} (h0 : 0 < ρ₁) (h12 : ρ₁ < ρ₂) (s : ℝ) {t : ℝ}
    (ht : |t| ≤ 2) :
    (3 * ρ₁ - ρ₂) / 2 ≤ ‖annulusBand c ρ₁ ρ₂ (s, t) - c‖ ∧
      ‖annulusBand c ρ₁ ρ₂ (s, t) - c‖ ≤ (3 * ρ₂ - ρ₁) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [norm_annulusBand_sub]
  have hr1 : (3 * ρ₁ - ρ₂) / 2 ≤ radius ρ₁ ρ₂ t := by
    unfold radius
    nlinarith
  have hr2 : radius ρ₁ ρ₂ t ≤ (3 * ρ₂ - ρ₁) / 2 := by
    unfold radius
    nlinarith
  exact ⟨hr1.trans (le_abs_self _), abs_le.2 ⟨by linarith, hr2⟩⟩

/-- The set swept out by the bands of round annuli is the union of the annuli. -/
theorem bandSet_annulusBand {c : Fin n → ℂ} {ρ₁ ρ₂ : Fin n → ℝ} (h0 : ∀ i, 0 < ρ₁ i)
    (h12 : ∀ i, ρ₁ i < ρ₂ i) :
    bandSet (fun i => annulusBand (c i) (ρ₁ i) (ρ₂ i)) =
      {w | ∃ i, ρ₁ i ≤ ‖w - c i‖ ∧ ‖w - c i‖ ≤ ρ₂ i} := by
  ext w
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    have h := (image_annulusBand (c i) (h0 i) (h12 i)).subset
      (mem_image_of_mem _ (⟨mem_univ s, abs_le.1 ht⟩ : (s, t) ∈ (univ : Set ℝ) ×ˢ Icc (-1) 1))
    exact ⟨i, h⟩
  · rintro ⟨i, hi⟩
    obtain ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := (image_annulusBand (c i) (h0 i) (h12 i)).superset hi
    exact ⟨i, s, t, abs_le.2 ht, rfl⟩

variable {g : ℕ} {c : Fin n → ℂ} {ρ₁ ρ₂ : Fin n → ℝ}

/-- All values of the clamped bands of the annuli lie in the region of the sheets. -/
theorem AnnuliInRegion.clampBand_mem (h : AnnuliInRegion g c ρ₁ ρ₂) (i : Fin n) (p : ℝ × ℝ) :
    clampBand (annulusBand (c i) (ρ₁ i) (ρ₂ i)) p ∈ sheetRegion g :=
  Skein.clampBand_mem (T := (sheetRegion g : Set ℂ)) (fun s _ ht =>
    h.profile_pos i _ (annulusBand_mem_wide (h.pos i) (h.lt i) s ht).1
      (annulusBand_mem_wide (h.pos i) (h.lt i) s ht).2) p

/-- The clamped bands of the annuli form a family of bands of the plane. -/
theorem AnnuliInRegion.isBandFamily_clampBand (h : AnnuliInRegion g c ρ₁ ρ₂) :
    IsBandFamily 𝓘(ℝ, ℂ) fun i => clampBand (annulusBand (c i) (ρ₁ i) (ρ₂ i)) :=
  (isBandFamily_annuli h.pos h.lt h.disjoint).clampBand

/-- The clamped bands of the annuli sweep out the union of the annuli. -/
theorem AnnuliInRegion.bandSet_clampBand (h : AnnuliInRegion g c ρ₁ ρ₂) :
    bandSet (fun i => clampBand (annulusBand (c i) (ρ₁ i) (ρ₂ i))) =
      {w | ∃ i, ρ₁ i ≤ ‖w - c i‖ ∧ ‖w - c i‖ ≤ ρ₂ i} :=
  (Skein.bandSet_clampBand _).trans (bandSet_annulusBand h.pos h.lt)

end Annuli

end Surface.StandardModel
