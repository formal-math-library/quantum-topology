import Canon.Lemmas.Links3.Proofs.RibbonGraph.Stack
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.PositiveMap
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.Juxtaposition
import Canon.Published3.RibbonGraph.Juxtaposition
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Juxtaposition over the plane and over the square

Framed points and ribbon graphs are officially placed side by side over the open square, squeezed
onto its two halves.  `Canon.SkeinObject.juxtapose` and `Canon.SkeinDiagram.IsJuxtaposed` do the
same over the plane, squeezed onto its two halves.

The plane is the open square in the charts `chart f g`, where `f` and `g` are increasing smooth maps
of the line onto `(0, 1)`.  If `f 0 = 1 / 2`, such a chart takes halves to halves.  It turns the
squeezes of the plane into those of the square when the two parts are seen in the charts
`chart (part right f) g`, which straight lines of charts join to the chart of the whole.  So the two
juxtapositions agree.

## Main results

* `Published3.Links.Juxtaposition.showsPoints_juxtapose`: the juxtapositions of framed points agree.
* `Published3.Links.Juxtaposition.shows_of_isJuxtaposed`: so do those of ribbon graphs.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology
open Canon (CouponColour SkeinDiagram SkeinObject squeezePlane)
open Canon.Skein (RibbonPicture)
open Canon.Skein.PlaneGraphs (halfLine)
open RibbonGraphB (Block Boundary Diagram Figure det3 level outward)

universe u v

namespace Published3.Links.Juxtaposition

open RibbonStack

/-! ### Charts of the plane as the open square -/

/-- An increasing smooth map of the line onto the interval `(0, 1)`. -/
structure IsScale (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  deriv_pos : ∀ x, 0 < deriv f x
  tendsto_atBot : Tendsto f atBot (𝓝 0)
  tendsto_atTop : Tendsto f atTop (𝓝 1)

theorem IsScale.strictMono {f : ℝ → ℝ} (hf : IsScale f) : StrictMono f :=
  strictMono_of_deriv_pos hf.deriv_pos

/-- Such a map takes the values between `0` and `1`. -/
theorem IsScale.range_eq {f : ℝ → ℝ} (hf : IsScale f) : range f = Ioo 0 1 := by
  refine Subset.antisymm (range_subset_iff.2 fun x => ⟨?_, ?_⟩) fun y hy => ?_
  · exact (hf.strictMono.monotone.le_of_tendsto hf.tendsto_atBot (x - 1)).trans_lt
      (hf.strictMono (sub_one_lt x))
  · exact (hf.strictMono (lt_add_one x)).trans_le
      (hf.strictMono.monotone.ge_of_tendsto hf.tendsto_atTop (x + 1))
  · obtain ⟨a, ha⟩ := (hf.tendsto_atBot.eventually_lt_const hy.1).exists
    obtain ⟨b, hb⟩ := (hf.tendsto_atTop.eventually_const_lt hy.2).exists
    exact mem_range_of_exists_le_of_exists_ge hf.contDiff.continuous ⟨a, ha.le⟩ ⟨b, hb.le⟩

/-- The sigmoid function is such a map. -/
theorem isScale_sigmoid : IsScale Real.sigmoid where
  contDiff := contDiff_sigmoid.of_le le_top
  deriv_pos x := by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos x) (sub_pos.2 (Real.sigmoid_lt_one x))
  tendsto_atBot := Real.tendsto_sigmoid_atBot
  tendsto_atTop := Real.tendsto_sigmoid_atTop

/-- The segment between two such maps consists of such maps. -/
theorem IsScale.lineMap {f f' : ℝ → ℝ} (hf : IsScale f) (hf' : IsScale f') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsScale fun x => (1 - t) * f x + t * f' x where
  contDiff := (contDiff_const.mul hf.contDiff).add (contDiff_const.mul hf'.contDiff)
  deriv_pos x := by
    have h := hf.contDiff.differentiable (by simp) x
    have h' := hf'.contDiff.differentiable (by simp) x
    refine lt_of_lt_of_eq ?_
      ((h.hasDerivAt.const_mul (1 - t)).add (h'.hasDerivAt.const_mul t)).deriv.symm
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa using hf.deriv_pos x
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (hf.deriv_pos x).le)
        (mul_pos h0 (hf'.deriv_pos x))
  tendsto_atBot := by
    simpa using (hf.tendsto_atBot.const_mul (1 - t)).add (hf'.tendsto_atBot.const_mul t)
  tendsto_atTop := by
    simpa using (hf.tendsto_atTop.const_mul (1 - t)).add (hf'.tendsto_atTop.const_mul t)

/-- The restriction of `f` to one half of the line, scaled so that its values are between `0`
and `1`. -/
def part (right : Bool) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * f (halfLine right x) - level right

/-- If the value of `f` at `0` is `1 / 2`, the two parts of `f` are again such maps. -/
theorem IsScale.part {f : ℝ → ℝ} (hf : IsScale f) (h0 : f 0 = 1 / 2) (right : Bool) :
    IsScale (part right f) where
  contDiff := (contDiff_const.mul (hf.contDiff.comp
    (Canon.Skein.PlaneGraphs.contDiff_halfLine right))).sub contDiff_const
  deriv_pos x := by
    have h := (hf.contDiff.differentiable (by simp) (halfLine right x)).hasDerivAt
    have h' := ((Canon.Skein.PlaneGraphs.contDiff_halfLine right (n := 1)).differentiable
      (by simp) x).hasDerivAt
    have := (((h.comp x h').const_mul 2).sub_const (level right)).deriv
    refine lt_of_lt_of_eq ?_ this.symm
    exact mul_pos two_pos (mul_pos (hf.deriv_pos _)
      (Canon.Skein.PlaneGraphs.deriv_halfLine_pos right x))
  tendsto_atBot := by
    have h := hf.contDiff.continuous.tendsto 0
    rw [h0] at h
    show Tendsto (fun x => 2 * f (halfLine right x) - level right) _ _
    cases right
    · have h' : Tendsto (halfLine false) atBot atBot :=
        tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
      simpa [level] using (hf.tendsto_atBot.comp h').const_mul 2
    · have h' : Tendsto (halfLine true) atBot (𝓝 0) := Real.tendsto_exp_atBot
      simpa [level] using ((h.comp h').const_mul 2).sub_const 1
  tendsto_atTop := by
    have h := hf.contDiff.continuous.tendsto 0
    rw [h0] at h
    show Tendsto (fun x => 2 * f (halfLine right x) - level right) _ _
    cases right
    · have h' : Tendsto (halfLine false) atTop (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
        rwa [neg_zero] at this
      simpa [level] using (h.comp h').const_mul 2
    · have h' : Tendsto (halfLine true) atTop atTop := Real.tendsto_exp_atTop
      have := ((hf.tendsto_atTop.comp h').const_mul 2).sub_const 1
      norm_num at this
      simpa [level] using this

/-- The chart of the plane as the open square: the first coordinate of the plane, which runs to the
right, becomes the second coordinate of the square. -/
def chart (f g : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (g (-(z 1)), f (z 0))

theorem differentiable_chart {f g : ℝ → ℝ} (hf : IsScale f) (hg : IsScale g) :
    Differentiable ℝ (chart f g) := by
  have h (l : Fin 2) : Differentiable ℝ fun z : EuclideanSpace ℝ (Fin 2) => z l :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).differentiable
  exact ((hg.contDiff.differentiable (by simp)).comp (h 1).neg).prodMk
    ((hf.contDiff.differentiable (by simp)).comp (h 0))

/-- Such a chart is injective. -/
theorem injective_chart {f g : ℝ → ℝ} (hf : IsScale f) (hg : IsScale g) :
    Function.Injective (chart f g) := fun z w h => by
  have h0 : z 0 = w 0 := hf.strictMono.injective (congrArg Prod.snd h)
  have h1 : z 1 = w 1 := neg_injective (hg.strictMono.injective (congrArg Prod.fst h))
  ext i
  fin_cases i
  exacts [h0, h1]

/-- Its values are the points of the open square. -/
theorem range_chart {f g : ℝ → ℝ} (hf : IsScale f) (hg : IsScale g) :
    range (chart f g) = RibbonGraphB.openSquare := by
  refine Eq.trans ?_ (congrArg₂ (· ×ˢ ·) hg.range_eq hf.range_eq)
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨mem_range_self _, mem_range_self _⟩
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨!₂[b, -a], Prod.ext (by simpa [chart] using ha) (by simpa [chart] using hb)⟩

/-- The differential of the chart. -/
theorem fderiv_chart {f g : ℝ → ℝ} (hf : IsScale f) (hg : IsScale g)
    (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (chart f g) z v = (deriv g (-(z 1)) * -(v 1), deriv f (z 0) * v 0) := by
  have h (l : Fin 2) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z l)
      (EuclideanSpace.proj (𝕜 := ℝ) l) z := (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt
  have h' := ((hg.contDiff.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
    (h 1).neg).prodMk ((hf.contDiff.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z (h 0))
  exact congrArg (fun L => L v) h'.fderiv

/-- The retraction of the square onto its half `y < 1 / 2` or `y > 1 / 2`. -/
def half (right : Bool) : Block := bif right then Block.rHalf else Block.lHalf

theorem half_app (right : Bool) (p : ℝ × ℝ) :
    (half right).app p = (p.1, (level right + p.2) / 2) := by
  cases right <;> simp [half, Block.lHalf, Block.rHalf, Block.app_rect, level] <;> ring

theorem half_lin (right : Bool) (p : ℝ × ℝ) : (half right).lin p = (p.1, p.2 / 2) := by
  cases right <;> simp [half, Block.lHalf, Block.rHalf, Block.lin_rect] <;> ring

theorem hasFDerivAt_half (right : Bool) (p : ℝ × ℝ) :
    HasFDerivAt (half right).app ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h : (half right).app = fun p => (p.1, 2⁻¹ * (level right + p.2)) :=
    funext fun p => (half_app right p).trans (Prod.ext rfl (div_eq_inv_mul _ _))
  rw [h]
  exact hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_add _).const_mul _)

/-- In these charts the squeezes of the plane are the retractions of the square. -/
theorem chart_comp_squeezePlane (right : Bool) (f g : ℝ → ℝ) :
    chart f g ∘ squeezePlane right = (half right).app ∘ chart (part right f) g := by
  funext z
  show _ = (half right).app _
  rw [half_app]
  refine Prod.ext rfl ?_
  show f (halfLine right (z 0)) = (level right + (2 * f (halfLine right (z 0)) - level right)) / 2
  ring

/-- In these charts the differentials of the squeezes are those of the retractions. -/
theorem fderiv_chart_squeezePlane {f g : ℝ → ℝ} (hf : IsScale f) (h0 : f 0 = 1 / 2)
    (hg : IsScale g) (right : Bool) (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (chart f g) (squeezePlane right z) (fderiv ℝ (squeezePlane right) z v) =
      (half right).lin (fderiv ℝ (chart (part right f) g) z v) := by
  have h1 := fderiv_comp z (differentiable_chart hf hg _)
    (Canon.hasFDerivAt_squeezePlane right z).differentiableAt
  have h2 := fderiv_comp z (hasFDerivAt_half right _).differentiableAt
    (differentiable_chart (hf.part h0 right) hg z)
  rw [chart_comp_squeezePlane, h2, (hasFDerivAt_half right _).fderiv] at h1
  refine (congrArg (fun L => L v) h1).symm.trans ?_
  rw [half_lin]
  exact Prod.ext rfl (div_eq_inv_mul _ _).symm

/-! ### Framed points side by side -/

variable {V : Type u}

/-- Seen in the chart `φ`, the framed point `p` of the plane with the colour and direction `c` is
the point `a` of the square.  The place, colour and direction are the same.  The direction and the
two framings form a right-handed frame, as for the ribbon over the point, where the framing of `p`
is a vector along the band and that of `a` is a normal. -/
def IsPoint (φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (p : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (c : V × Bool)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) : Prop :=
  a.1 = φ p.proj ∧ a.2.2 = c ∧
    0 < det3 (0, 0, outward c.2) (toSpace (fderiv ℝ φ p.proj p.2, 0)) (toSpace (a.2.1, 0))

/-- Seen in the chart `φ`, the framed points `X` of the plane are the points `A` of the square. -/
def ShowsPoints (φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (X : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) (A : Boundary V) : Prop :=
  Covers (fun i => IsPoint φ (X.point i) (X.colour i, X.upward i)) univ A.pts

variable {f g : ℝ → ℝ}

/-- All framed points of the plane are points of the square. -/
theorem exists_showsPoints (hf : IsScale f) (hg : IsScale g)
    (X : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    ∃ A : Boundary V, ShowsPoints (chart f g) X A := by
  let w i := fderiv ℝ (chart f g) (X.point i).proj (X.point i).2
  have hw i : w i ≠ 0 := fun h => by
    rw [show w i = _ from fderiv_chart hf hg _ _] at h
    have h0 := (mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left (hg.deriv_pos _).ne'
    have h1 := (mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left (hf.deriv_pos _).ne'
    refine X.framing_ne_zero i (PiLp.ext fun l => ?_)
    fin_cases l
    exacts [h1, neg_eq_zero.1 h0]
  have ho (b : Bool) : outward b * outward b = 1 := by cases b <;> simp [outward]
  have hp i : IsPoint (chart f g) (X.point i) (X.colour i, X.upward i) (chart f g (X.point i).proj,
      outward (X.upward i) • (-(w i).2, (w i).1), X.colour i, X.upward i) := by
    refine ⟨rfl, rfl, ?_⟩
    have h : 0 < (w i).1 * (w i).1 + (w i).2 * (w i).2 := by
      refine lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) fun h => ?_
      exact hw i (Prod.ext (mul_self_add_mul_self_eq_zero.1 h.symm).1
        (mul_self_add_mul_self_eq_zero.1 h.symm).2)
    refine h.trans_eq ?_
    rw [← one_mul (_ + _), ← ho (X.upward i)]
    simp only [det3, toSpace, w, Prod.smul_mk, smul_eq_mul]
    ring
  refine ⟨⟨range fun i => (chart f g (X.point i).proj,
    outward (X.upward i) • (-(w i).2, (w i).1), X.colour i, X.upward i), finite_range _, ?_, ?_,
    ?_⟩, fun i _ => ⟨_, mem_range_self i, hp i⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (range_chart hf hg).subset (mem_range_self _)
  · rintro _ ⟨i, rfl⟩ h
    have h' := (smul_eq_zero.1 h).resolve_left fun h => by simpa [h] using ho (X.upward i)
    exact hw i (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [X.injective_proj (injective_chart hf hg h)]
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, mem_univ i, hp i⟩

/-- A point squeezed onto a half of the plane is the point retracted to the half of the square. -/
theorem isPoint_half (hf : IsScale f) (h0 : f 0 = 1 / 2) (hg : IsScale g) {right : Bool}
    {p : TangentBundle (𝓡 2) (EuclideanSpace ℝ (Fin 2))} {c : V × Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (h : IsPoint (chart (part right f) g) p c a) :
    IsPoint (chart f g) (SkeinObject.halfPoint right p) c
      (Boundary.movePt (half right) a) := by
  refine ⟨?_, h.2.1, ?_⟩
  · rw [Boundary.movePt, h.1]
    exact congrFun (chart_comp_squeezePlane right f g).symm p.proj
  · have h1 : (SkeinObject.halfPoint right p).2 = fderiv ℝ (squeezePlane right) p.proj p.2 :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.2)
        mfderiv_eq_fderiv
    have h2 : fderiv ℝ (chart f g) (SkeinObject.halfPoint right p).proj
        (SkeinObject.halfPoint right p).2 = _ :=
      (congrArg _ h1).trans (fderiv_chart_squeezePlane hf h0 hg right p.proj p.2)
    rw [h2, Boundary.movePt, half_lin, half_lin]
    refine lt_of_lt_of_eq (half_pos h.2.2) ?_
    simp only [det3, toSpace]
    ring

/-- **Framed points side by side**: the juxtaposition over the plane is the official one over the
square. -/
theorem showsPoints_juxtapose (hf : IsScale f) (h0 : f 0 = 1 / 2) (hg : IsScale g)
    {X Y : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))} {A B : Boundary V}
    (hX : ShowsPoints (chart (part false f) g) X A) (hY : ShowsPoints (chart (part true f) g) Y B) :
    ShowsPoints (chart f g) (X.juxtapose Y) (SquareRibbon.juxtapose A B) := by
  have hl (i) (a) (h : IsPoint (chart (part false f) g) (X.point i) (X.colour i, X.upward i) a) :
      IsPoint (chart f g) ((X.juxtapose Y).point (Fin.castAdd _ i))
        ((X.juxtapose Y).colour (Fin.castAdd _ i), (X.juxtapose Y).upward (Fin.castAdd _ i))
        (Boundary.movePt Block.lHalf a) := by
    simp only [SkeinObject.juxtapose, Fin.append_left]
    exact isPoint_half hf h0 hg h
  have hr (i) (a) (h : IsPoint (chart (part true f) g) (Y.point i) (Y.colour i, Y.upward i) a) :
      IsPoint (chart f g) ((X.juxtapose Y).point (Fin.natAdd _ i))
        ((X.juxtapose Y).colour (Fin.natAdd _ i), (X.juxtapose Y).upward (Fin.natAdd _ i))
        (Boundary.movePt Block.rHalf a) := by
    simp only [SkeinObject.juxtapose, Fin.append_right]
    exact isPoint_half hf h0 hg h
  constructor
  · rintro i -
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨a, ha, h⟩ := hX.1 i (mem_univ i)
      exact ⟨_, .inl ⟨a, ha, rfl⟩, hl i a h⟩
    · obtain ⟨a, ha, h⟩ := hY.1 i (mem_univ i)
      exact ⟨_, .inr ⟨a, ha, rfl⟩, hr i a h⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain ⟨i, -, h⟩ := hX.2 a ha
      exact ⟨_, mem_univ _, hl i a h⟩
    · obtain ⟨i, -, h⟩ := hY.2 a ha
      exact ⟨_, mem_univ _, hr i a h⟩

/-! ### Ribbon graphs side by side -/

/-- The retraction of the thickened square to a half, on vectors. -/
theorem toSpace_tangentMap_half (right : Bool)
    (d : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ)) :
    toSpace (tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map (half right).app id) d).2 = (half right).linTube (toSpace d.2) := by
  have h := ((hasFDerivAt_half right d.proj.1).hasMFDerivAt.comp d.proj
    (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)) d.proj)).prodMk
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ)) d.proj)
  refine (congrArg (fun L => toSpace (L d.2)) h.mfderiv).trans ?_
  rw [Block.linTube_apply, half_lin]
  exact Prod.ext rfl (Prod.ext (div_eq_inv_mul _ _).symm rfl)

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Retracted to a half, a picture shows the retracted figure. -/
theorem shows_half {P : RibbonPicture V (CouponColour V) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ)}
    {F : Figure V} (h : Shows P F) (right : Bool) :
    Shows (P.map (Prod.map (half right).app id)) (F.map (Block.tube fun _ => half right)) := by
  refine ⟨h.1.image fun d z hz => ?_, h.2.image fun c w hw => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hz
    refine ⟨congrArg (Block.tube fun _ => half right) h1, ?_, h3, ?_⟩
    · exact (Block.fderiv_tube_const _ _ _).trans
        (by rw [h2]; exact (toSpace_tangentMap_half _ _).symm)
    · change 0 < det3 (toSpace (tangentMap _ _ _ d.direction).2)
        (toSpace (tangentMap _ _ _ d.framed).2) (fderiv ℝ (Block.tube _) z.1 z.2.2.1)
      rw [toSpace_tangentMap_half, toSpace_tangentMap_half, Block.fderiv_tube_const]
      refine lt_of_lt_of_eq (half_pos h4) ?_
      simp only [Block.linTube_apply, half_lin, det3]
      ring
  · obtain ⟨⟨ρ, hρ, hρ'⟩, hl⟩ := hw
    exact ⟨⟨ρ, fun q => congrArg (Block.tube fun _ => half right) (hρ q), hρ'⟩, hl⟩

/-- Seen in the charts `φ`, the ribbon graph `T` over the plane is the ribbon graph `F` over the
square. -/
abbrev ShowsGraph (φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    {X Y : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))} {A B : Boundary V}
    (T : SkeinDiagram X Y) (F : Diagram A B) : Prop :=
  Shows (T.picture.map (Prod.map φ id)) F.figure

/-- **Ribbon graphs side by side**: the juxtaposition over the plane is the official one over the
square. -/
theorem shows_of_isJuxtaposed (hf : IsScale f) (h0 : f 0 = 1 / 2) (hg : IsScale g)
    {X Y X' Y' : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))} {A B A' B' : Boundary V}
    {T : SkeinDiagram X Y} {T' : SkeinDiagram X' Y'}
    {U : SkeinDiagram (X.juxtapose X') (Y.juxtapose Y')} {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (SquareRibbon.juxtapose A A') (SquareRibbon.juxtapose B B')}
    (hF : ShowsGraph (chart (part false f) g) T F) (hG : ShowsGraph (chart (part true f) g) T' G)
    (h : T.IsJuxtaposed T' U) (h' : SquareRibbon.IsJuxtaposition F G H) :
    ShowsGraph (chart f g) U H := by
  have hc {f : ℝ → ℝ} (hf : IsScale f) : MDifferentiable ((𝓡 2).prod 𝓘(ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (Prod.map (chart f g) (id : ℝ → ℝ)) :=
    (differentiable_chart hf hg).mdifferentiable.prodMap mdifferentiable_id
  have hs (right : Bool) : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (squeezePlane right) (id : ℝ → ℝ)) :=
    MDifferentiable.prodMap (Differentiable.mdifferentiable fun z =>
      (Canon.hasFDerivAt_squeezePlane right z).differentiableAt) mdifferentiable_id
  have hh (right : Bool) : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))
      (Prod.map (half right).app (id : ℝ → ℝ)) :=
    MDifferentiable.prodMap (Differentiable.mdifferentiable fun p =>
      (hasFDerivAt_half right p).differentiableAt) mdifferentiable_id
  have key (right : Bool) (P : RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ))
      (EuclideanSpace ℝ (Fin 2) × ℝ)) :
      ((P.map (Prod.map (squeezePlane right) id) : RibbonPicture V (CouponColour V)
        ((𝓡 2).prod 𝓘(ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)).map (Prod.map (chart f g) id) :
        RibbonPicture V (CouponColour V) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ)) =
      (P.map (Prod.map (chart (part right f) g) id) : RibbonPicture V (CouponColour V)
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ((ℝ × ℝ) × ℝ)).map (Prod.map (half right).app id) := by
    rw [RibbonPicture.map_map P (hs right) (hc hf),
      RibbonPicture.map_map P (hc (hf.part h0 right)) (hh right), Prod.map_comp_map,
      Prod.map_comp_map, chart_comp_squeezePlane]
  have h1 := shows_half hF false
  have h2 := shows_half hG true
  rw [← key] at h1 h2
  rw [ShowsGraph, show U.picture = _ from h, RibbonPicture.map_union,
    show H.figure = _ from h']
  exact ⟨h1.1.union h2.1, h1.2.union h2.2⟩

end Published3.Links.Juxtaposition
