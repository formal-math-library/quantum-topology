/-
Height changes in a thickened surface `F × ℝ`: the geometric lemmas behind stacking.
-/
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Height changes in `F × ℝ`

The product of two framed links (or tangles) in a thickened surface `F × ℝ` is obtained by pushing
the first one to positive heights, the second one to negative heights, and taking the union.  All
verifications about this product reduce to facts about the self-maps `(x, t) ↦ (x, h t)` of
`F × ℝ`, for smooth functions `h : ℝ → ℝ` with positive derivative, and about smooth one-parameter
families of such functions.  This file collects these facts, for an arbitrary manifold `F` and for
maps `f : X → F × ℝ` out of an arbitrary manifold `X`.

## Main statements

* `Skein.Height.contMDiff_prodMap_id`, `Skein.Height.injective_mfderiv_prodMap_id_comp`: a height
  change is smooth and keeps the differential of a map into `F × ℝ` injective.
* `Skein.Height.contMDiff_family`: a jointly smooth family of height changes applied to a jointly
  smooth family of maps is jointly smooth.
* `Skein.Height.up`, `Skein.Height.down`: the height changes `t ↦ exp t` and `t ↦ -exp (-t)` onto
  the positive and the negative heights.
* `Skein.Height.mix`: the family of height changes that moves `h₀` to `h₁` along a clamped
  straight line; it has positive derivative at every time, not only between `0` and `1`.
* `Skein.Height.assocTop`, `Skein.Height.assocMid`, `Skein.Height.assocBot`: the three families
  that carry `(L₁ L₂) L₃` to `L₁ (L₂ L₃)`, with the separation of their ranges at every time.
* `Skein.Height.disjoint_image_up_down` and the lemmas after it: the set identities used to show
  that stacked pieces do not meet and that local pictures are carried along.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Height

/-! ### Real functions with positive derivative -/

/-- The derivative of a real function, as a linear map, is injective when the derivative is
nonzero. -/
theorem injective_fderiv_of_deriv_ne_zero {h : ℝ → ℝ} {t : ℝ} (hd : deriv h t ≠ 0) :
    Function.Injective (fderiv ℝ h t) := by
  intro v w hvw
  rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul] at hvw
  exact mul_right_cancel₀ hd hvw

/-- A differentiable real function with positive derivative is injective. -/
theorem injective_of_deriv_pos {h : ℝ → ℝ} (hd : ∀ t, 0 < deriv h t) : Function.Injective h :=
  (strictMono_of_deriv_pos hd).injective

/-! ### Pushing a map into `F × ℝ` along a height change -/

section Push

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- Changing heights by a smooth function `h` is a smooth self-map of `F × ℝ`. -/
theorem contMDiff_prodMap_id {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContMDiff (IF.prod 𝓘(ℝ, ℝ)) (IF.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map (id : F → F) h) :=
  contMDiff_id.prodMap hh.contMDiff

/-- Changing heights by a smooth function `h` after a smooth map into `F × ℝ` is smooth. -/
theorem contMDiff_prodMap_id_comp {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {f : X → F × ℝ}
    (hf : ContMDiff J (IF.prod 𝓘(ℝ, ℝ)) ∞ f) :
    ContMDiff J (IF.prod 𝓘(ℝ, ℝ)) ∞ fun p => ((f p).1, h (f p).2) :=
  (contMDiff_prodMap_id hh).comp hf

/-- The differential of a height change `(x, t) ↦ (x, h t)` is injective at every point where the
derivative of `h` does not vanish. -/
theorem injective_mfderiv_prodMap_id {h : ℝ → ℝ} {p : F × ℝ} (hh : DifferentiableAt ℝ h p.2)
    (hd : deriv h p.2 ≠ 0) :
    Function.Injective
      (mfderiv (IF.prod 𝓘(ℝ, ℝ)) (IF.prod 𝓘(ℝ, ℝ)) (Prod.map (id : F → F) h) p) := by
  have h1 : MDifferentiableAt IF IF (id : F → F) p.1 := mdifferentiableAt_id
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h p.2 := hh.mdifferentiableAt
  rw [mfderiv_prodMap h1 h2, mfderiv_id, mfderiv_eq_fderiv]
  exact Function.injective_id.prodMap (injective_fderiv_of_deriv_ne_zero hd)

/-- If a map `f` into `F × ℝ` has injective differential at `p`, so has `f` followed by a height
change `(x, t) ↦ (x, h t)` whose derivative does not vanish at the height of `f p`. -/
theorem injective_mfderiv_prodMap_id_comp {h : ℝ → ℝ} {f : X → F × ℝ} {p : X}
    (hf : MDifferentiableAt J (IF.prod 𝓘(ℝ, ℝ)) f p)
    (hinj : Function.Injective (mfderiv J (IF.prod 𝓘(ℝ, ℝ)) f p))
    (hh : DifferentiableAt ℝ h (f p).2) (hd : deriv h (f p).2 ≠ 0) :
    Function.Injective (mfderiv J (IF.prod 𝓘(ℝ, ℝ)) (fun q => ((f q).1, h (f q).2)) p) := by
  have h1 : MDifferentiableAt (IF.prod 𝓘(ℝ, ℝ)) (IF.prod 𝓘(ℝ, ℝ)) (Prod.map (id : F → F) h)
      (f p) :=
    (mdifferentiableAt_id (I := IF)).prodMap' hh.mdifferentiableAt
  have h2 : (fun q => ((f q).1, h (f q).2)) = Prod.map (id : F → F) h ∘ f := rfl
  rw [h2, mfderiv_comp p h1 hf]
  exact (injective_mfderiv_prodMap_id hh hd).comp hinj

/-- The general form of a smooth family: for a smooth map `G : P → F × ℝ`, a smooth time function
`τ : P → ℝ` and a jointly smooth family of height changes `H`, the map
`q ↦ ((G q).1, H (τ q, (G q).2))` is smooth. -/
theorem contMDiff_family_of_time {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {K : ModelWithCorners ℝ EP HP} {P : Type*}
    [TopologicalSpace P] [ChartedSpace HP P] {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {G : P → F × ℝ} (hG : ContMDiff K (IF.prod 𝓘(ℝ, ℝ)) ∞ G) {τ : P → ℝ}
    (hτ : ContMDiff K 𝓘(ℝ, ℝ) ∞ τ) :
    ContMDiff K (IF.prod 𝓘(ℝ, ℝ)) ∞ fun q => ((G q).1, H (τ q, (G q).2)) := by
  refine ContMDiff.prodMk (contMDiff_fst.comp hG) ?_
  have h1 : ContMDiff K 𝓘(ℝ, ℝ × ℝ) ∞ fun q : P => (τ q, (G q).2) :=
    ContMDiff.prodMk_space hτ (contMDiff_snd.comp hG)
  exact hH.contMDiff.comp h1

/-- A jointly smooth family of height changes `H u`, applied to a jointly smooth family of maps
`G u : X → F × ℝ`, is jointly smooth in the parameter `u` and the point of `X`. -/
theorem contMDiff_family {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {G : ℝ × X → F × ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod J) (IF.prod 𝓘(ℝ, ℝ)) ∞ G) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) (IF.prod 𝓘(ℝ, ℝ)) ∞ fun q => ((G q).1, H (q.1, (G q).2)) :=
  contMDiff_family_of_time hH hG contMDiff_fst

/-- A fixed map into `F × ℝ`, pushed along a jointly smooth family of height changes, is a jointly
smooth family of maps. -/
theorem contMDiff_family_const {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {f : X → F × ℝ}
    (hf : ContMDiff J (IF.prod 𝓘(ℝ, ℝ)) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) (IF.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × X => ((f q.2).1, H (q.1, (f q.2).2)) :=
  contMDiff_family hH (hf.comp contMDiff_snd)

/-- The family lemma when the maps are defined on a normed space `V` and the family is
parametrised by `ℝ × V` as a normed space. -/
theorem contMDiff_family_vector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {G : ℝ × V → F × ℝ}
    (hG : ContMDiff 𝓘(ℝ, ℝ × V) (IF.prod 𝓘(ℝ, ℝ)) ∞ G) :
    ContMDiff 𝓘(ℝ, ℝ × V) (IF.prod 𝓘(ℝ, ℝ)) ∞ fun q => ((G q).1, H (q.1, (G q).2)) :=
  contMDiff_family_of_time hH hG contDiff_fst.contMDiff

/-- A fixed map from a normed space `V` into `F × ℝ`, pushed along a jointly smooth family of
height changes, is a jointly smooth family parametrised by the normed space `ℝ × V`. -/
theorem contMDiff_family_vector_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {f : V → F × ℝ}
    (hf : ContMDiff 𝓘(ℝ, V) (IF.prod 𝓘(ℝ, ℝ)) ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × V) (IF.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × V => ((f q.2).1, H (q.1, (f q.2).2)) :=
  contMDiff_family_vector hH (hf.comp contDiff_snd.contMDiff)

/-- A jointly smooth family of maps from a normed space `V`, followed by a fixed smooth height
change, is a jointly smooth family. -/
theorem contMDiff_prodMap_id_comp_vector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {G : ℝ × V → F × ℝ}
    (hG : ContMDiff 𝓘(ℝ, ℝ × V) (IF.prod 𝓘(ℝ, ℝ)) ∞ G) :
    ContMDiff 𝓘(ℝ, ℝ × V) (IF.prod 𝓘(ℝ, ℝ)) ∞ fun q => ((G q).1, h (G q).2) :=
  (contMDiff_prodMap_id hh).comp hG

/-- A point of `F × ℝ` is an interior point exactly when its first coordinate is an interior point
of `F`. -/
theorem mem_interior_prod_real_iff {p : F × ℝ} :
    p ∈ (IF.prod 𝓘(ℝ, ℝ)).interior (F × ℝ) ↔ p.1 ∈ IF.interior F := by
  rw [ModelWithCorners.interior_prod, Set.mem_prod,
    ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ)) (M := ℝ)]
  simp

/-- A height change preserves the interior of `F × ℝ`: the image of `p` is an interior point
exactly when `p` is. -/
theorem prodMap_id_mem_interior_iff {h : ℝ → ℝ} {p : F × ℝ} :
    Prod.map (id : F → F) h p ∈ (IF.prod 𝓘(ℝ, ℝ)).interior (F × ℝ) ↔
      p ∈ (IF.prod 𝓘(ℝ, ℝ)).interior (F × ℝ) := by
  rw [mem_interior_prod_real_iff, mem_interior_prod_real_iff]
  rfl

/-- A height change preserves the boundary of `F × ℝ`: the image of `p` is a boundary point
exactly when `p` is. -/
theorem prodMap_id_mem_boundary_iff {h : ℝ → ℝ} {p : F × ℝ} :
    Prod.map (id : F → F) h p ∈ (IF.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ↔
      p ∈ (IF.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) := by
  rw [← ModelWithCorners.compl_interior, Set.mem_compl_iff, Set.mem_compl_iff,
    prodMap_id_mem_interior_iff]

/-- A point of `F × ℝ` is a boundary point exactly when its first coordinate is a boundary point
of `F`. -/
theorem mem_boundary_prod_real_iff {p : F × ℝ} :
    p ∈ (IF.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) ↔ p.1 ∈ IF.boundary F := by
  rw [← ModelWithCorners.compl_interior, ← ModelWithCorners.compl_interior, Set.mem_compl_iff,
    Set.mem_compl_iff, mem_interior_prod_real_iff]

/-! ### The same for maps that are smooth on a subset only -/

/-- Changing heights by a smooth function `h` after a map into `F × ℝ` that is smooth on a set
`s` is smooth on `s`. -/
theorem contMDiffOn_prodMap_id_comp {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {f : X → F × ℝ}
    {s : Set X} (hf : ContMDiffOn J (IF.prod 𝓘(ℝ, ℝ)) ∞ f s) :
    ContMDiffOn J (IF.prod 𝓘(ℝ, ℝ)) ∞ (fun p => ((f p).1, h (f p).2)) s :=
  (contMDiff_prodMap_id hh).comp_contMDiffOn hf

/-- If the differential within a set `s` of a map `f` into `F × ℝ` is injective at `p`, so is the
differential within `s` of `f` followed by a height change `(x, t) ↦ (x, h t)` whose derivative
does not vanish at the height of `f p`.  The set `s` is assumed to determine differentials at
`p`, as a closed rectangle does at each of its points. -/
theorem injective_mfderivWithin_prodMap_id_comp {h : ℝ → ℝ} {f : X → F × ℝ} {s : Set X} {p : X}
    (hs : UniqueMDiffWithinAt J s p)
    (hf : MDifferentiableWithinAt J (IF.prod 𝓘(ℝ, ℝ)) f s p)
    (hinj : Function.Injective (mfderivWithin J (IF.prod 𝓘(ℝ, ℝ)) f s p))
    (hh : DifferentiableAt ℝ h (f p).2) (hd : deriv h (f p).2 ≠ 0) :
    Function.Injective
      (mfderivWithin J (IF.prod 𝓘(ℝ, ℝ)) (fun q => ((f q).1, h (f q).2)) s p) := by
  have h1 : MDifferentiableAt (IF.prod 𝓘(ℝ, ℝ)) (IF.prod 𝓘(ℝ, ℝ)) (Prod.map (id : F → F) h)
      (f p) :=
    (mdifferentiableAt_id (I := IF)).prodMap' hh.mdifferentiableAt
  have h2 : (fun q => ((f q).1, h (f q).2)) = Prod.map (id : F → F) h ∘ f := rfl
  rw [h2, mfderiv_comp_mfderivWithin p h1 hf hs]
  exact (injective_mfderiv_prodMap_id hh hd).comp hinj

/-- The general form of a smooth family on a set: for a map `G : P → F × ℝ` and a time function
`τ : P → ℝ`, both smooth on a set `s`, and a jointly smooth family of height changes `H`, the map
`q ↦ ((G q).1, H (τ q, (G q).2))` is smooth on `s`. -/
theorem contMDiffOn_family_of_time {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {K : ModelWithCorners ℝ EP HP} {P : Type*}
    [TopologicalSpace P] [ChartedSpace HP P] {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {G : P → F × ℝ} {s : Set P} (hG : ContMDiffOn K (IF.prod 𝓘(ℝ, ℝ)) ∞ G s) {τ : P → ℝ}
    (hτ : ContMDiffOn K 𝓘(ℝ, ℝ) ∞ τ s) :
    ContMDiffOn K (IF.prod 𝓘(ℝ, ℝ)) ∞ (fun q => ((G q).1, H (τ q, (G q).2))) s := by
  refine ContMDiffOn.prodMk (contMDiff_fst.comp_contMDiffOn hG) ?_
  have h1 : ContMDiffOn K 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : P => (τ q, (G q).2)) s :=
    ContMDiffOn.prodMk_space hτ (contMDiff_snd.comp_contMDiffOn hG)
  exact hH.contMDiff.comp_contMDiffOn h1

/-- A family of maps from a normed space `V`, jointly smooth on a set `s` of parameters and
points, pushed along a jointly smooth family of height changes, is jointly smooth on `s`. -/
theorem contMDiffOn_family_vector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {G : ℝ × V → F × ℝ} {s : Set (ℝ × V)}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × V) (IF.prod 𝓘(ℝ, ℝ)) ∞ G s) :
    ContMDiffOn 𝓘(ℝ, ℝ × V) (IF.prod 𝓘(ℝ, ℝ)) ∞ (fun q => ((G q).1, H (q.1, (G q).2))) s :=
  contMDiffOn_family_of_time hH hG contDiff_fst.contMDiff.contMDiffOn

end Push

/-! ### The two height changes of a product -/

/-- The height change onto the positive heights: `t ↦ exp t`. -/
def up (t : ℝ) : ℝ := Real.exp t

/-- The height change onto the negative heights: `t ↦ -exp (-t)`. -/
def down (t : ℝ) : ℝ := -Real.exp (-t)

/-- `up` takes positive values. -/
theorem up_pos (t : ℝ) : 0 < up t := Real.exp_pos t

/-- `down` takes negative values. -/
theorem down_neg (t : ℝ) : down t < 0 := neg_lt_zero.2 (Real.exp_pos _)

/-- `up` is smooth. -/
theorem contDiff_up : ContDiff ℝ ∞ up := Real.contDiff_exp

/-- `down` is smooth. -/
theorem contDiff_down : ContDiff ℝ ∞ down :=
  (Real.contDiff_exp.comp contDiff_neg).neg

/-- The derivative of `up` at `t` is `exp t`. -/
theorem hasDerivAt_up (t : ℝ) : HasDerivAt up (Real.exp t) t := Real.hasDerivAt_exp t

/-- The derivative of `down` at `t` is `exp (-t)`. -/
theorem hasDerivAt_down (t : ℝ) : HasDerivAt down (Real.exp (-t)) t := by
  have h : HasDerivAt (fun s : ℝ => -Real.exp (-s)) (-(Real.exp (-t) * -1)) t :=
    ((hasDerivAt_neg t).exp).neg
  exact h.congr_deriv (by ring)

/-- `up` has positive derivative. -/
theorem deriv_up_pos (t : ℝ) : 0 < deriv up t := by
  rw [(hasDerivAt_up t).deriv]
  exact Real.exp_pos t

/-- `down` has positive derivative. -/
theorem deriv_down_pos (t : ℝ) : 0 < deriv down t := by
  rw [(hasDerivAt_down t).deriv]
  exact Real.exp_pos _

/-- `up` is strictly increasing. -/
theorem strictMono_up : StrictMono up := strictMono_of_deriv_pos deriv_up_pos

/-- `down` is strictly increasing. -/
theorem strictMono_down : StrictMono down := strictMono_of_deriv_pos deriv_down_pos

/-- `up` is injective. -/
theorem injective_up : Function.Injective up := injective_of_deriv_pos deriv_up_pos

/-- `down` is injective. -/
theorem injective_down : Function.Injective down := injective_of_deriv_pos deriv_down_pos

/-- `up` is differentiable. -/
theorem differentiable_up : Differentiable ℝ up := contDiff_up.differentiable (by simp)

/-- `down` is differentiable. -/
theorem differentiable_down : Differentiable ℝ down := contDiff_down.differentiable (by simp)

/-- `up` and `down` have no common value. -/
theorem up_ne_down (s t : ℝ) : up s ≠ down t := ((down_neg t).trans (up_pos s)).ne'

/-- `up ∘ up` takes values above `1`. -/
theorem one_lt_up_up (t : ℝ) : 1 < up (up t) := Real.one_lt_exp_iff.2 (up_pos t)

/-- `up ∘ down` takes positive values. -/
theorem up_down_pos (t : ℝ) : 0 < up (down t) := up_pos _

/-- `up ∘ down` takes values below `1`. -/
theorem up_down_lt_one (t : ℝ) : up (down t) < 1 := Real.exp_lt_one_iff.2 (down_neg t)

/-- `down ∘ up` takes negative values. -/
theorem down_up_neg (t : ℝ) : down (up t) < 0 := down_neg _

/-- `down ∘ up` takes values above `-1`. -/
theorem neg_one_lt_down_up (t : ℝ) : -1 < down (up t) := by
  have h : Real.exp (-up t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (up_pos t))
  simp only [down]
  linarith

/-- `down ∘ down` takes values below `-1`. -/
theorem down_down_lt_neg_one (t : ℝ) : down (down t) < -1 := by
  have h : 1 < Real.exp (-down t) := Real.one_lt_exp_iff.2 (neg_pos.2 (down_neg t))
  simp only [down] at h ⊢
  linarith

/-- `up ∘ up` has positive derivative. -/
theorem deriv_up_comp_up_pos (t : ℝ) : 0 < deriv (fun s => up (up s)) t := by
  have h : HasDerivAt (fun s => up (up s)) _ t := (hasDerivAt_up (up t)).comp t (hasDerivAt_up t)
  rw [h.deriv]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- `up ∘ down` has positive derivative. -/
theorem deriv_up_comp_down_pos (t : ℝ) : 0 < deriv (fun s => up (down s)) t := by
  have h : HasDerivAt (fun s => up (down s)) _ t := (hasDerivAt_up (down t)).comp t (hasDerivAt_down t)
  rw [h.deriv]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- `down ∘ up` has positive derivative. -/
theorem deriv_down_comp_up_pos (t : ℝ) : 0 < deriv (fun s => down (up s)) t := by
  have h : HasDerivAt (fun s => down (up s)) _ t := (hasDerivAt_down (up t)).comp t (hasDerivAt_up t)
  rw [h.deriv]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- `down ∘ down` has positive derivative. -/
theorem deriv_down_comp_down_pos (t : ℝ) : 0 < deriv (fun s => down (down s)) t := by
  have h : HasDerivAt (fun s => down (down s)) _ t := (hasDerivAt_down (down t)).comp t (hasDerivAt_down t)
  rw [h.deriv]
  exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-! ### Moving one height change to another -/

/-- The family of height changes from `h₀` (at time `u ≤ 0`) to `h₁` (at time `u ≥ 1`) along the
straight line, with the time clamped by `Real.smoothTransition`. -/
def mix (h₀ h₁ : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * h₀ t + Real.smoothTransition u * h₁ t

/-- At time `0` the family `mix h₀ h₁` is `h₀`. -/
theorem mix_zero (h₀ h₁ : ℝ → ℝ) (t : ℝ) : mix h₀ h₁ 0 t = h₀ t := by
  simp [mix, Real.smoothTransition.zero]

/-- At time `1` the family `mix h₀ h₁` is `h₁`. -/
theorem mix_one (h₀ h₁ : ℝ → ℝ) (t : ℝ) : mix h₀ h₁ 1 t = h₁ t := by
  simp [mix, Real.smoothTransition.one]

/-- The family `mix h₀ h₁` is jointly smooth in the time and the height. -/
theorem contDiff_mix {h₀ h₁ : ℝ → ℝ} (h0 : ContDiff ℝ ∞ h₀) (h1 : ContDiff ℝ ∞ h₁) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => mix h₀ h₁ q.1 q.2 := by
  have hχ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  exact ((contDiff_const.sub hχ).mul (h0.comp contDiff_snd)).add (hχ.mul (h1.comp contDiff_snd))

/-- At each time the member `mix h₀ h₁ u` of the family is smooth. -/
theorem contDiff_mix_apply {h₀ h₁ : ℝ → ℝ} (h0 : ContDiff ℝ ∞ h₀) (h1 : ContDiff ℝ ∞ h₁) (u : ℝ) :
    ContDiff ℝ ∞ (mix h₀ h₁ u) :=
  (contDiff_const.mul h0).add (contDiff_const.mul h1)

/-- The derivative in the height variable of a member of the family `mix h₀ h₁` is the same
clamped combination of the derivatives of `h₀` and `h₁`. -/
theorem hasDerivAt_mix {h₀ h₁ : ℝ → ℝ} {d₀ d₁ t : ℝ} (h0 : HasDerivAt h₀ d₀ t)
    (h1 : HasDerivAt h₁ d₁ t) (u : ℝ) :
    HasDerivAt (mix h₀ h₁ u)
      ((1 - Real.smoothTransition u) * d₀ + Real.smoothTransition u * d₁) t :=
  (h0.const_mul _).add (h1.const_mul _)

/-- A clamped convex combination of two positive numbers is positive. -/
theorem mix_weights_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    0 < (1 - Real.smoothTransition u) * a + Real.smoothTransition u * b := by
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    simpa using ha
  · have : 0 ≤ (1 - Real.smoothTransition u) * a := mul_nonneg (by linarith) ha.le
    have : 0 < Real.smoothTransition u * b := mul_pos h hb
    linarith

/-- If `h₀` and `h₁` have positive derivative everywhere, so has every member of the family
`mix h₀ h₁`, at every real time. -/
theorem deriv_mix_pos {h₀ h₁ : ℝ → ℝ} (h0 : Differentiable ℝ h₀) (h1 : Differentiable ℝ h₁)
    (d0 : ∀ t, 0 < deriv h₀ t) (d1 : ∀ t, 0 < deriv h₁ t) (u t : ℝ) :
    0 < deriv (mix h₀ h₁ u) t := by
  rw [(hasDerivAt_mix (h0 t).hasDerivAt (h1 t).hasDerivAt u).deriv]
  exact mix_weights_pos (d0 t) (d1 t) u

/-- Every member of the family `mix h₀ h₁` is strictly increasing when `h₀` and `h₁` have
positive derivative. -/
theorem strictMono_mix {h₀ h₁ : ℝ → ℝ} (h0 : Differentiable ℝ h₀) (h1 : Differentiable ℝ h₁)
    (d0 : ∀ t, 0 < deriv h₀ t) (d1 : ∀ t, 0 < deriv h₁ t) (u : ℝ) :
    StrictMono (mix h₀ h₁ u) :=
  strictMono_of_deriv_pos (deriv_mix_pos h0 h1 d0 d1 u)

/-- Every member of the family `mix h₀ h₁` is injective when `h₀` and `h₁` have positive
derivative. -/
theorem injective_mix {h₀ h₁ : ℝ → ℝ} (h0 : Differentiable ℝ h₀) (h1 : Differentiable ℝ h₁)
    (d0 : ∀ t, 0 < deriv h₀ t) (d1 : ∀ t, 0 < deriv h₁ t) (u : ℝ) :
    Function.Injective (mix h₀ h₁ u) :=
  injective_of_deriv_pos (deriv_mix_pos h0 h1 d0 d1 u)

/-- Lower bound for the family `mix h₀ h₁` from lower bounds for `h₀` and `h₁`. -/
theorem lt_mix {h₀ h₁ : ℝ → ℝ} {a b t : ℝ} (ha : a < h₀ t) (hb : b < h₁ t) (u : ℝ) :
    (1 - Real.smoothTransition u) * a + Real.smoothTransition u * b < mix h₀ h₁ u t := by
  have h := mix_weights_pos (sub_pos.2 ha) (sub_pos.2 hb) u
  simp only [mix]
  linarith

/-- Upper bound for the family `mix h₀ h₁` from upper bounds for `h₀` and `h₁`. -/
theorem mix_lt {h₀ h₁ : ℝ → ℝ} {a b t : ℝ} (ha : h₀ t < a) (hb : h₁ t < b) (u : ℝ) :
    mix h₀ h₁ u t < (1 - Real.smoothTransition u) * a + Real.smoothTransition u * b := by
  have h := mix_weights_pos (sub_pos.2 ha) (sub_pos.2 hb) u
  simp only [mix]
  linarith

/-! ### The unit and associativity families -/

/-- The family of height changes from `up` to the identity: it carries `L · ∅` to `L`. -/
def unitUp (u t : ℝ) : ℝ := mix up id u t

/-- The family of height changes from `down` to the identity: it carries `∅ · L` to `L`. -/
def unitDown (u t : ℝ) : ℝ := mix down id u t

/-- At time `0` the family `unitUp` is `up`. -/
theorem unitUp_zero (t : ℝ) : unitUp 0 t = up t := mix_zero _ _ t

/-- At time `1` the family `unitUp` is the identity. -/
theorem unitUp_one (t : ℝ) : unitUp 1 t = t := mix_one _ _ t

/-- At time `0` the family `unitDown` is `down`. -/
theorem unitDown_zero (t : ℝ) : unitDown 0 t = down t := mix_zero _ _ t

/-- At time `1` the family `unitDown` is the identity. -/
theorem unitDown_one (t : ℝ) : unitDown 1 t = t := mix_one _ _ t

/-- The family `unitUp` is jointly smooth. -/
theorem contDiff_unitUp : ContDiff ℝ ∞ fun q : ℝ × ℝ => unitUp q.1 q.2 :=
  contDiff_mix contDiff_up contDiff_id

/-- The family `unitDown` is jointly smooth. -/
theorem contDiff_unitDown : ContDiff ℝ ∞ fun q : ℝ × ℝ => unitDown q.1 q.2 :=
  contDiff_mix contDiff_down contDiff_id

/-- The identity has positive derivative. -/
theorem deriv_id_pos (t : ℝ) : 0 < deriv (id : ℝ → ℝ) t := by
  rw [deriv_id]
  exact one_pos

/-- Every member of the family `unitUp` has positive derivative. -/
theorem deriv_unitUp_pos (u t : ℝ) : 0 < deriv (unitUp u) t :=
  deriv_mix_pos (contDiff_up.differentiable (by simp)) differentiable_id deriv_up_pos
    deriv_id_pos u t

/-- Every member of the family `unitDown` has positive derivative. -/
theorem deriv_unitDown_pos (u t : ℝ) : 0 < deriv (unitDown u) t :=
  deriv_mix_pos (contDiff_down.differentiable (by simp)) differentiable_id deriv_down_pos
    deriv_id_pos u t

/-- Every member of the family `unitUp` is strictly increasing. -/
theorem strictMono_unitUp (u : ℝ) : StrictMono (unitUp u) :=
  strictMono_of_deriv_pos (deriv_unitUp_pos u)

/-- Every member of the family `unitDown` is strictly increasing. -/
theorem strictMono_unitDown (u : ℝ) : StrictMono (unitDown u) :=
  strictMono_of_deriv_pos (deriv_unitDown_pos u)

/-- Every member of the family `unitUp` is differentiable. -/
theorem differentiable_unitUp (u : ℝ) : Differentiable ℝ (unitUp u) :=
  (contDiff_mix_apply contDiff_up contDiff_id u).differentiable (by simp)

/-- Every member of the family `unitDown` is differentiable. -/
theorem differentiable_unitDown (u : ℝ) : Differentiable ℝ (unitDown u) :=
  (contDiff_mix_apply contDiff_down contDiff_id u).differentiable (by simp)

/-- The family moving the first factor of `(L₁ L₂) L₃` to its place in `L₁ (L₂ L₃)`:
from `up ∘ up` to `up`. -/
def assocTop (u t : ℝ) : ℝ := mix (fun s => up (up s)) up u t

/-- The family moving the second factor of `(L₁ L₂) L₃` to its place in `L₁ (L₂ L₃)`:
from `up ∘ down` to `down ∘ up`. -/
def assocMid (u t : ℝ) : ℝ := mix (fun s => up (down s)) (fun s => down (up s)) u t

/-- The family moving the third factor of `(L₁ L₂) L₃` to its place in `L₁ (L₂ L₃)`:
from `down` to `down ∘ down`. -/
def assocBot (u t : ℝ) : ℝ := mix down (fun s => down (down s)) u t

/-- At time `0` the family `assocTop` is `up ∘ up`. -/
theorem assocTop_zero (t : ℝ) : assocTop 0 t = up (up t) := mix_zero _ _ t

/-- At time `1` the family `assocTop` is `up`. -/
theorem assocTop_one (t : ℝ) : assocTop 1 t = up t := mix_one _ _ t

/-- At time `0` the family `assocMid` is `up ∘ down`. -/
theorem assocMid_zero (t : ℝ) : assocMid 0 t = up (down t) := mix_zero _ _ t

/-- At time `1` the family `assocMid` is `down ∘ up`. -/
theorem assocMid_one (t : ℝ) : assocMid 1 t = down (up t) := mix_one _ _ t

/-- At time `0` the family `assocBot` is `down`. -/
theorem assocBot_zero (t : ℝ) : assocBot 0 t = down t := mix_zero _ _ t

/-- At time `1` the family `assocBot` is `down ∘ down`. -/
theorem assocBot_one (t : ℝ) : assocBot 1 t = down (down t) := mix_one _ _ t

/-- The family `assocTop` is jointly smooth. -/
theorem contDiff_assocTop : ContDiff ℝ ∞ fun q : ℝ × ℝ => assocTop q.1 q.2 :=
  contDiff_mix (contDiff_up.comp contDiff_up) contDiff_up

/-- The family `assocMid` is jointly smooth. -/
theorem contDiff_assocMid : ContDiff ℝ ∞ fun q : ℝ × ℝ => assocMid q.1 q.2 :=
  contDiff_mix (contDiff_up.comp contDiff_down) (contDiff_down.comp contDiff_up)

/-- The family `assocBot` is jointly smooth. -/
theorem contDiff_assocBot : ContDiff ℝ ∞ fun q : ℝ × ℝ => assocBot q.1 q.2 :=
  contDiff_mix contDiff_down (contDiff_down.comp contDiff_down)

/-- Every member of the family `assocTop` has positive derivative. -/
theorem deriv_assocTop_pos (u t : ℝ) : 0 < deriv (assocTop u) t :=
  deriv_mix_pos ((contDiff_up.comp contDiff_up).differentiable (by simp))
    (contDiff_up.differentiable (by simp)) deriv_up_comp_up_pos deriv_up_pos u t

/-- Every member of the family `assocMid` has positive derivative. -/
theorem deriv_assocMid_pos (u t : ℝ) : 0 < deriv (assocMid u) t :=
  deriv_mix_pos ((contDiff_up.comp contDiff_down).differentiable (by simp))
    ((contDiff_down.comp contDiff_up).differentiable (by simp)) deriv_up_comp_down_pos
    deriv_down_comp_up_pos u t

/-- Every member of the family `assocBot` has positive derivative. -/
theorem deriv_assocBot_pos (u t : ℝ) : 0 < deriv (assocBot u) t :=
  deriv_mix_pos (contDiff_down.differentiable (by simp))
    ((contDiff_down.comp contDiff_down).differentiable (by simp)) deriv_down_pos
    deriv_down_comp_down_pos u t

/-- Every member of the family `assocTop` is strictly increasing. -/
theorem strictMono_assocTop (u : ℝ) : StrictMono (assocTop u) :=
  strictMono_of_deriv_pos (deriv_assocTop_pos u)

/-- Every member of the family `assocMid` is strictly increasing. -/
theorem strictMono_assocMid (u : ℝ) : StrictMono (assocMid u) :=
  strictMono_of_deriv_pos (deriv_assocMid_pos u)

/-- Every member of the family `assocBot` is strictly increasing. -/
theorem strictMono_assocBot (u : ℝ) : StrictMono (assocBot u) :=
  strictMono_of_deriv_pos (deriv_assocBot_pos u)

/-- Every member of the family `assocTop` is differentiable. -/
theorem differentiable_assocTop (u : ℝ) : Differentiable ℝ (assocTop u) :=
  (contDiff_mix_apply (contDiff_up.comp contDiff_up) contDiff_up u).differentiable (by simp)

/-- Every member of the family `assocMid` is differentiable. -/
theorem differentiable_assocMid (u : ℝ) : Differentiable ℝ (assocMid u) :=
  (contDiff_mix_apply (contDiff_up.comp contDiff_down) (contDiff_down.comp contDiff_up)
    u).differentiable (by simp)

/-- Every member of the family `assocBot` is differentiable. -/
theorem differentiable_assocBot (u : ℝ) : Differentiable ℝ (assocBot u) :=
  (contDiff_mix_apply contDiff_down (contDiff_down.comp contDiff_down) u).differentiable (by simp)

/-- At every time the first factor stays above the level `1 - χ u`. -/
theorem lt_assocTop (u t : ℝ) : 1 - Real.smoothTransition u < assocTop u t := by
  have h := lt_mix (h₀ := fun s => up (up s)) (h₁ := up) (one_lt_up_up t) (up_pos t) u
  simpa [assocTop] using h

/-- At every time the second factor stays below the level `1 - χ u`. -/
theorem assocMid_lt (u t : ℝ) : assocMid u t < 1 - Real.smoothTransition u := by
  have h := mix_lt (h₀ := fun s => up (down s)) (h₁ := fun s => down (up s)) (up_down_lt_one t)
    (down_up_neg t) u
  simpa [assocMid] using h

/-- At every time the second factor stays above the level `-χ u`. -/
theorem lt_assocMid (u t : ℝ) : -Real.smoothTransition u < assocMid u t := by
  have h := lt_mix (h₀ := fun s => up (down s)) (h₁ := fun s => down (up s)) (up_down_pos t)
    (neg_one_lt_down_up t) u
  simpa [assocMid] using h

/-- At every time the third factor stays below the level `-χ u`. -/
theorem assocBot_lt (u t : ℝ) : assocBot u t < -Real.smoothTransition u := by
  have h := mix_lt (h₀ := down) (h₁ := fun s => down (down s)) (down_neg t)
    (down_down_lt_neg_one t) u
  simpa [assocBot] using h

/-- At every time the first and second factors have no common height. -/
theorem assocTop_ne_assocMid (u s t : ℝ) : assocTop u s ≠ assocMid u t :=
  ((assocMid_lt u t).trans (lt_assocTop u s)).ne'

/-- At every time the second and third factors have no common height. -/
theorem assocMid_ne_assocBot (u s t : ℝ) : assocMid u s ≠ assocBot u t :=
  ((assocBot_lt u t).trans (lt_assocMid u s)).ne'

/-- At every time the first and third factors have no common height. -/
theorem assocTop_ne_assocBot (u s t : ℝ) : assocTop u s ≠ assocBot u t := by
  have h1 := lt_assocTop u s
  have h2 := assocBot_lt u t
  have h3 := Real.smoothTransition.le_one u
  have h4 := Real.smoothTransition.nonneg u
  intro h
  linarith

/-! ### Images under height changes -/

section Sets

variable {F : Type*} {Y : Type*}

/-- Two height changes without a common value send any two sets to disjoint sets. -/
theorem disjoint_image_of_forall_ne {a b : ℝ → ℝ} (hab : ∀ s t, a s ≠ b t) (S T : Set (F × ℝ)) :
    Disjoint (Prod.map (id : F → F) a '' S) (Prod.map (id : F → F) b '' T) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
  exact hab p.2 q.2 (congrArg Prod.snd hq).symm

/-- The two pieces of a product do not meet. -/
theorem disjoint_image_up_down (S T : Set (F × ℝ)) :
    Disjoint (Prod.map (id : F → F) up '' S) (Prod.map (id : F → F) down '' T) :=
  disjoint_image_of_forall_ne up_ne_down S T

/-- The part of a pushed set inside a pushed chart is the pushed part inside the chart. -/
theorem image_inter_range_comp {h : ℝ → ℝ} (hh : Function.Injective h) (S : Set (F × ℝ))
    (φ : Y → F × ℝ) :
    Prod.map (id : F → F) h '' S ∩ Set.range (Prod.map (id : F → F) h ∘ φ) =
      Prod.map (id : F → F) h '' (S ∩ Set.range φ) := by
  rw [Set.range_comp, ← Set.image_inter (Function.injective_id.prodMap hh)]

/-- The part of a pushed set outside a pushed chart is the pushed part outside the chart. -/
theorem image_diff_range_comp {h : ℝ → ℝ} (hh : Function.Injective h) (S : Set (F × ℝ))
    (φ : Y → F × ℝ) :
    Prod.map (id : F → F) h '' S \ Set.range (Prod.map (id : F → F) h ∘ φ) =
      Prod.map (id : F → F) h '' (S \ Set.range φ) := by
  rw [Set.range_comp, ← Set.image_sdiff (Function.injective_id.prodMap hh)]

/-- A chart pushed by one height change misses every set pushed by a height change with no common
value. -/
theorem image_inter_range_comp_of_forall_ne {a b : ℝ → ℝ} (hab : ∀ s t, a s ≠ b t)
    (T : Set (F × ℝ)) (φ : Y → F × ℝ) :
    Prod.map (id : F → F) b '' T ∩ Set.range (Prod.map (id : F → F) a ∘ φ) = ∅ := by
  rw [Set.range_comp]
  exact (disjoint_image_of_forall_ne hab (Set.range φ) T).symm.inter_eq

/-- Inside a chart pushed to positive heights, a product `up '' S ∪ down '' T` is the pushed part
of `S` inside the chart. -/
theorem union_inter_range_up_comp (S T : Set (F × ℝ)) (φ : Y → F × ℝ) :
    (Prod.map (id : F → F) up '' S ∪ Prod.map (id : F → F) down '' T) ∩
        Set.range (Prod.map (id : F → F) up ∘ φ) =
      Prod.map (id : F → F) up '' (S ∩ Set.range φ) := by
  rw [Set.union_inter_distrib_right, image_inter_range_comp injective_up,
    image_inter_range_comp_of_forall_ne up_ne_down, Set.union_empty]

/-- Inside a chart pushed to negative heights, a product `up '' S ∪ down '' T` is the pushed part
of `T` inside the chart. -/
theorem union_inter_range_down_comp (S T : Set (F × ℝ)) (φ : Y → F × ℝ) :
    (Prod.map (id : F → F) up '' S ∪ Prod.map (id : F → F) down '' T) ∩
        Set.range (Prod.map (id : F → F) down ∘ φ) =
      Prod.map (id : F → F) down '' (T ∩ Set.range φ) := by
  rw [Set.union_inter_distrib_right, image_inter_range_comp injective_down,
    image_inter_range_comp_of_forall_ne (fun s t => (up_ne_down t s).symm), Set.empty_union]

/-- Outside a chart pushed to positive heights, a product `up '' S ∪ down '' T` is the pushed
part of `S` outside the chart together with all of the pushed `T`. -/
theorem union_diff_range_up_comp (S T : Set (F × ℝ)) (φ : Y → F × ℝ) :
    (Prod.map (id : F → F) up '' S ∪ Prod.map (id : F → F) down '' T) \
        Set.range (Prod.map (id : F → F) up ∘ φ) =
      Prod.map (id : F → F) up '' (S \ Set.range φ) ∪ Prod.map (id : F → F) down '' T := by
  rw [Set.union_sdiff_distrib, image_diff_range_comp injective_up]
  congr 1
  rw [sdiff_eq_left, Set.disjoint_iff_inter_eq_empty]
  exact image_inter_range_comp_of_forall_ne up_ne_down T φ

/-- The part inside a pushed set `B` of the union of a set pushed by the same height change and a
set pushed by a height change with no common value is the pushed part of the first set inside
`B`. -/
theorem union_inter_image {a b : ℝ → ℝ} (ha : Function.Injective a) (hab : ∀ s t, a s ≠ b t)
    (S T B : Set (F × ℝ)) :
    (Prod.map (id : F → F) a '' S ∪ Prod.map (id : F → F) b '' T) ∩ Prod.map (id : F → F) a '' B =
      Prod.map (id : F → F) a '' (S ∩ B) := by
  rw [Set.union_inter_distrib_right, ← Set.image_inter (Function.injective_id.prodMap ha),
    (disjoint_image_of_forall_ne hab B T).symm.inter_eq, Set.union_empty]

/-- The part outside a pushed set `B` of the union of a set pushed by the same height change and a
set pushed by a height change with no common value is the pushed part of the first set outside
`B` together with all of the second pushed set. -/
theorem union_diff_image {a b : ℝ → ℝ} (ha : Function.Injective a) (hab : ∀ s t, a s ≠ b t)
    (S T B : Set (F × ℝ)) :
    (Prod.map (id : F → F) a '' S ∪ Prod.map (id : F → F) b '' T) \ Prod.map (id : F → F) a '' B =
      Prod.map (id : F → F) a '' (S \ B) ∪ Prod.map (id : F → F) b '' T := by
  rw [Set.union_sdiff_distrib, ← Set.image_sdiff (Function.injective_id.prodMap ha)]
  congr 1
  rw [sdiff_eq_left]
  exact (disjoint_image_of_forall_ne hab B T).symm

/-- Outside a chart pushed to negative heights, a product `up '' S ∪ down '' T` is all of the
pushed `S` together with the pushed part of `T` outside the chart. -/
theorem union_diff_range_down_comp (S T : Set (F × ℝ)) (φ : Y → F × ℝ) :
    (Prod.map (id : F → F) up '' S ∪ Prod.map (id : F → F) down '' T) \
        Set.range (Prod.map (id : F → F) down ∘ φ) =
      Prod.map (id : F → F) up '' S ∪ Prod.map (id : F → F) down '' (T \ Set.range φ) := by
  rw [Set.union_sdiff_distrib, image_diff_range_comp injective_down]
  congr 1
  rw [sdiff_eq_left, Set.disjoint_iff_inter_eq_empty]
  exact image_inter_range_comp_of_forall_ne (fun s t => (up_ne_down t s).symm) S φ

end Sets

end Skein.Height
