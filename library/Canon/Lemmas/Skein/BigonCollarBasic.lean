/-
The coordinates of the thickened strip and the differential of a band in them.
-/
import Canon.Lemmas.Skein.BigonBox
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.Wall.Ends
import Canon.Lemmas.Skein.Wall.GermSlice
import Canon.Lemmas.Skein.Wall.ThinWall

/-!
# Coordinates of the thickened strip

The thickened strip `([0, 1] × ℝ) × ℝ` of the bigon is a manifold with boundary; its points have
three real coordinates `(x, y, h)`, and maps into it are handled through these coordinates:
smoothness, the boundary, and the injectivity of the differential of a band along its core, which
is the linear independence of the two partial derivatives of the coordinates.

## Main definitions

* `Skein.Bigon.coords`: the three coordinates of a point of the thickened strip.
* `Skein.Bigon.stripPt`: the point with given coordinates, the first one cut off to `[0, 1]`.
* `Skein.Bigon.dT`, `Skein.Bigon.dS`: the partial derivatives, along the core and across it, of
  a family of bands in coordinates.

## Main results

* `Skein.Bigon.injective_mfderivWithin_iff_of_hasDerivWithinAt`: the differential of a band is
  injective at a point exactly when the two partial derivatives of its coordinates are linearly
  independent.
* `Skein.Bigon.continuousOn_dT`: the partial derivative along the core of a smooth family
  depends continuously on the time and the parameter of the core.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-! ### Coordinates of the thickened strip -/

/-- The point of the thickened strip with the coordinates `x`, `y` and the height `h`; the first
coordinate is projected to `[0, 1]`. -/
def stripPt (x y h : ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((projIcc 0 1 zero_le_one x, y), h)

/-- The three coordinates of a point of the thickened strip. -/
def coords (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  ((p.1.1 : ℝ), p.1.2, p.2)

/-- The coordinates of the point with given coordinates. -/
theorem coords_stripPt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (y h : ℝ) :
    coords (stripPt x y h) = (x, y, h) := by
  simp [coords, stripPt, projIcc_of_mem zero_le_one hx]

/-- A point is the point with its coordinates. -/
theorem stripPt_coords (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    stripPt (coords p).1 (coords p).2.1 (coords p).2.2 = p := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  simp [coords, stripPt]

/-- A point of the thickened strip is determined by its coordinates. -/
theorem coords_injective : Function.Injective coords := by
  intro p q h
  rw [← stripPt_coords p, ← stripPt_coords q, h]

/-- The first coordinate of a point of the thickened strip lies in `[0, 1]`. -/
theorem coords_fst_mem (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : (coords p).1 ∈ Icc (0 : ℝ) 1 :=
  p.1.1.2

/-- The coordinates are smooth. -/
theorem contMDiff_coords :
    ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ coords := by
  have h1 : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (p.1.1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp contMDiff_fst)
  have h2 : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => p.1.2 :=
    contMDiff_snd.comp contMDiff_fst
  have h3 : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => p.2 :=
    contMDiff_snd
  exact h1.prodMk_space (h2.prodMk_space h3)

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A map into the thickened strip is smooth on a set where its three coordinate functions are
smooth and the first one has its values in `[0, 1]`. -/
theorem contMDiffOn_stripPt {s : Set P} {fx fy fh : P → ℝ} (hx : ContDiffOn ℝ ∞ fx s)
    (hy : ContDiffOn ℝ ∞ fy s) (hh : ContDiffOn ℝ ∞ fh s) (hmem : ∀ q ∈ s, fx q ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, P) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q => stripPt (fx q) (fy q) (fh q)) s :=
  ((contMDiffOn_projIcc.comp hx.contMDiffOn hmem).prodMk hy.contMDiffOn).prodMk hh.contMDiffOn

/-- The coordinates of a smooth map into the thickened strip are smooth. -/
theorem contDiffOn_coords_comp {s : Set P} {f : P → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, P) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ f s) :
    ContDiffOn ℝ ∞ (fun q => coords (f q)) s :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_coords.comp_contMDiffOn hf)

end Smooth

/-- A point of the thickened strip is a boundary point exactly when its first coordinate is `0`
or `1`. -/
theorem mem_boundary_iff_coords_fst (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) ↔
      (coords p).1 = 0 ∨ (coords p).1 = 1 := by
  rw [KRel.mem_boundary_prod_iff, mem_boundary_strip_iff]
  rfl

/-! ### The differential in coordinates -/

/-- The differential of the coordinates of the thickened strip is injective. -/
theorem injective_mfderiv_coords (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    Function.Injective
      (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) coords p) := by
  set R : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) 1} with hR
  set r : ℝ × ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun q => stripPt q.1 q.2.1 q.2.2 with hr
  have hrs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ r R :=
    contMDiffOn_stripPt contDiff_fst.contDiffOn (contDiff_fst.comp contDiff_snd).contDiffOn
      (contDiff_snd.comp contDiff_snd).contDiffOn fun q hq => hq
  have hc : MDifferentiableWithinAt (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) coords
      univ p := (contMDiff_coords.mdifferentiable (by simp) p).mdifferentiableWithinAt
  have hmem : coords p ∈ R := p.1.1.2
  have hr' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) r R
      (coords p) := (hrs (coords p) hmem).mdifferentiableWithinAt (by simp)
  have h3 := mfderivWithin_comp p hr' hc (fun q _ => q.1.1.2) (uniqueMDiffWithinAt_univ _)
  have h4 : r ∘ coords = id := funext stripPt_coords
  rw [h4, mfderivWithin_id (uniqueMDiffWithinAt_univ _), mfderivWithin_univ] at h3
  have key : ∀ v, mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) r R
      (coords p) (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) coords p v) = v :=
    fun v => (DFunLike.congr_fun h3 v).symm
  intro v w hvw
  rw [← key v, ← key w, hvw]

section Imm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The differential within a set of a map into the thickened strip is injective exactly when
the derivative within the set of its coordinates is. -/
theorem injective_mfderivWithin_iff_coords {f : E' → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {D : Set E'}
    {p : E'}
    (hf : MDifferentiableWithinAt 𝓘(ℝ, E') (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f D p)
    (hD : UniqueMDiffWithinAt 𝓘(ℝ, E') D p) :
    Function.Injective (mfderivWithin 𝓘(ℝ, E') (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f D p) ↔
      Function.Injective (fderivWithin ℝ (fun q => coords (f q)) D p) := by
  have hc : MDifferentiableAt (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) coords (f p) :=
    contMDiff_coords.mdifferentiable (by simp) (f p)
  have h3 : mfderivWithin 𝓘(ℝ, E') 𝓘(ℝ, ℝ × ℝ × ℝ) (coords ∘ f) D p =
      (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) coords (f p)).comp
        (mfderivWithin 𝓘(ℝ, E') (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f D p) :=
    mfderiv_comp_mfderivWithin p hc hf hD
  have h4 : fderivWithin ℝ (fun q => coords (f q)) D p =
      mfderivWithin 𝓘(ℝ, E') 𝓘(ℝ, ℝ × ℝ × ℝ) (coords ∘ f) D p := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [h4, h3]
  constructor
  · intro h
    exact (injective_mfderiv_coords (f p)).comp h
  · intro h v w hvw
    exact h (congrArg
      (mfderiv (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) coords (f p)) hvw)

/-- The coordinates of a map into the thickened strip which is differentiable within a set are
differentiable within the set. -/
theorem differentiableWithinAt_coords_comp {f : E' → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {D : Set E'}
    {p : E'}
    (hf : MDifferentiableWithinAt 𝓘(ℝ, E') (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f D p) :
    DifferentiableWithinAt ℝ (fun q => coords (f q)) D p := by
  have hc : MDifferentiableAt (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) coords (f p) :=
    contMDiff_coords.mdifferentiable (by simp) (f p)
  exact mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hc.comp_mdifferentiableWithinAt p hf)

end Imm

/-- **The differential of a band in coordinates.**  Let `f` be a map of the strip
`[0, 1] × ℝ` into the thickened strip which is differentiable at the point `(t₀, s₀)`, and let
`v` and `w` be the derivatives of its coordinates along the two lines through the point.  The
differential of `f` at the point is injective exactly when `v` and `w` are linearly
independent. -/
theorem injective_mfderivWithin_iff_of_hasDerivWithinAt {f : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {t₀ s₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f
      (Icc (0 : ℝ) 1 ×ˢ univ) (t₀, s₀))
    {v w : ℝ × ℝ × ℝ}
    (hv : HasDerivWithinAt (fun t => coords (f (t, s₀))) v (Icc (0 : ℝ) 1) t₀)
    (hw : HasDerivAt (fun s => coords (f (t₀, s))) w s₀) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) f
        (Icc (0 : ℝ) 1 ×ˢ univ) (t₀, s₀)) ↔
      ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hp : ((t₀, s₀) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨ht₀, mem_univ _⟩
  rw [injective_mfderivWithin_iff_coords hf
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hD _ hp))]
  set g : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => coords (f q) with hg
  set L := fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ univ) (t₀, s₀) with hL
  have hgL : HasFDerivWithinAt g L (Icc (0 : ℝ) 1 ×ˢ univ) (t₀, s₀) :=
    (differentiableWithinAt_coords_comp hf).hasFDerivWithinAt
  have h1 : HasDerivWithinAt (fun t : ℝ => ((t, s₀) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) (Icc (0 : ℝ) 1)
      t₀ := ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₀)).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => ((t₀, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) univ s₀ :=
    ((hasDerivAt_const s₀ t₀).prodMk (hasDerivAt_id s₀)).hasDerivWithinAt
  have hm1 : MapsTo (fun t : ℝ => ((t, s₀) : ℝ × ℝ)) (Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun t ht => ⟨ht, mem_univ _⟩
  have hm2 : MapsTo (fun s : ℝ => ((t₀, s) : ℝ × ℝ)) univ
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun s _ => ⟨ht₀, mem_univ _⟩
  have hv' : HasDerivWithinAt (fun t => g (t, s₀)) (L (1, 0)) (Icc (0 : ℝ) 1) t₀ :=
    HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t : ℝ => ((t, s₀) : ℝ × ℝ)) t₀ hgL h1 hm1
  have hw' : HasDerivAt (fun s => g (t₀, s)) (L (0, 1)) s₀ :=
    (HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((t₀, s) : ℝ × ℝ)) s₀ hgL h2
      hm2).hasDerivAt Filter.univ_mem
  have ev : v = L (1, 0) := (uniqueDiffOn_Icc zero_lt_one t₀ ht₀).eq_deriv _ hv hv'
  have ew : w = L (0, 1) := hw.unique hw'
  have hLab : ∀ a b : ℝ, L (a, b) = a • v + b • w := by
    intro a b
    have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, map_smul, ev, ew]
  constructor
  · intro hinj a b hab
    have h0 : L (a, b) = L (0, 0) := by
      rw [hLab, hab, Prod.mk_zero_zero, map_zero]
    have := hinj h0
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · intro h
    refine (injective_iff_map_eq_zero L).2 fun q hq => ?_
    obtain ⟨a, b⟩ := q
    rw [hLab] at hq
    obtain ⟨ha, hb⟩ := h a b hq
    rw [ha, hb, Prod.mk_zero_zero]

/-! ### The partial derivatives of a family in coordinates -/

section Partial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative along the core, at the time `u` and the parameter `τ` of the core, of a map
`F` of the time and the two variables of the strip. -/
def dT (F : ℝ × ℝ × ℝ → V) (u τ : ℝ) : V :=
  fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, τ, 0) (0, 1, 0)

/-- The derivative across the core, at the time `u` and the parameter `τ` of the core, of a map
`F` of the time and the two variables of the strip. -/
def dS (F : ℝ × ℝ × ℝ → V) (u τ : ℝ) : V :=
  fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (u, τ, 0) (0, 0, 1)

/-- The product of the line of times with the strip has unique derivatives. -/
theorem uniqueDiffOn_timeStrip :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)

variable {F : ℝ × ℝ × ℝ → V}

/-- The derivative of a smooth family depends continuously on the time and the parameter of the
core. -/
theorem continuousOn_fderivWithin_timeStrip
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) :
    ContinuousOn (fun q : ℝ × ℝ =>
      fderivWithin ℝ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) (q.1, q.2, 0))
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  have h1 := hF.continuousOn_fderivWithin uniqueDiffOn_timeStrip (by simp)
  have h2 : Continuous fun q : ℝ × ℝ => ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
  exact h1.comp h2.continuousOn fun q hq => ⟨mem_univ _, hq.2, mem_univ _⟩

/-- The derivative along the core of a smooth family depends continuously on the time and the
parameter of the core. -/
theorem continuousOn_dT (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) :
    ContinuousOn (fun q : ℝ × ℝ => dT F q.1 q.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
  (continuousOn_fderivWithin_timeStrip hF).clm_apply continuousOn_const

/-- The core of a member of a smooth family has the derivative `dT`. -/
theorem hasDerivWithinAt_dT (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) (u : ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => F (u, t, 0)) (dT F u τ) (Icc (0 : ℝ) 1) τ := by
  have hp : ((u, τ, 0) : ℝ × ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    ⟨mem_univ _, hτ, mem_univ _⟩
  have hd := ((hF _ hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h1 : HasDerivWithinAt (fun t : ℝ => ((u, t, 0) : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ))
      (Icc (0 : ℝ) 1) τ :=
    ((hasDerivAt_const τ u).prodMk
      ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (0 : ℝ)))).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => ((u, t, 0) : ℝ × ℝ × ℝ)) (Icc (0 : ℝ) 1)
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    fun t ht => ⟨mem_univ _, ht, mem_univ _⟩
  exact HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun t : ℝ => ((u, t, 0) : ℝ × ℝ × ℝ)) τ hd
    h1 hm

/-- The transversal of a member of a smooth family has the derivative `dS` at the core. -/
theorem hasDerivAt_dS (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) (u : ℝ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => F (u, τ, s)) (dS F u τ) 0 := by
  have hp : ((u, τ, 0) : ℝ × ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    ⟨mem_univ _, hτ, mem_univ _⟩
  have hd := ((hF _ hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h1 : HasDerivWithinAt (fun s : ℝ => ((u, τ, s) : ℝ × ℝ × ℝ)) ((0 : ℝ), (0 : ℝ), (1 : ℝ))
      univ 0 :=
    ((hasDerivAt_const (0 : ℝ) u).prodMk
      ((hasDerivAt_const (0 : ℝ) τ).prodMk (hasDerivAt_id (0 : ℝ)))).hasDerivWithinAt
  have hm : MapsTo (fun s : ℝ => ((u, τ, s) : ℝ × ℝ × ℝ)) univ
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    fun s _ => ⟨mem_univ _, hτ, mem_univ _⟩
  exact (HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((u, τ, s) : ℝ × ℝ × ℝ)) 0
    hd h1 hm).hasDerivAt Filter.univ_mem

end Partial

end Bigon

end Skein
