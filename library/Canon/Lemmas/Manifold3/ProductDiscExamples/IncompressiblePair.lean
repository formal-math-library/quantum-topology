/-
The pants times an interval with their two ends are an incompressible pair.
-/
import Canon.Lemmas.Manifold3.CharacteristicPairExamples
import Canon.Lemmas.Manifold3.ProductDiscExamples.Ends
import Canon.Lemmas.TopManifold.SubsetLocalForm

/-!
# The pair of the pants times an interval and its ends

The rectangle less two diamonds is a surface: near each point of an edge, a corner or a diamond it
is cut out by functions that increase in one direction.  Times the interval it lies in space, with
an open interior, and the complement of that interior is connected and unbounded, so that it is
irreducible and orientable.

## Main results

* `Manifold3.ProductDiscWitness.isTopologicalManifold_rectangleLessDiamonds`.
* `Manifold3.ProductDiscWitness.isIncompressiblePair_pants`.
-/

open Set Metric Topology TopManifold

namespace Manifold3.ProductDiscWitness

/-- The distance of the diamond norm from the point `(a, 3/2)`. -/
noncomputable def diamondDist (a : ℝ) (q : ℝ × ℝ) : ℝ := |q.1 - a| + |q.2 - 3 / 2|

/-- The diamond distance is continuous. -/
theorem continuous_diamondDist (a : ℝ) : Continuous (diamondDist a) := by
  unfold diamondDist; fun_prop

/-- Where a coordinate is at least as far out as at a base point, moving along the base point's
coordinate does not shorten it, and lengthens it unless that coordinate is zero. -/
theorem abs_add_mul {d u t : ℝ} (ht : 0 < t) (h : u ≠ 0 → 0 < d * u) :
    |d| + t * |u| ≤ |d + t * u| := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hd : d < 0 := neg_of_mul_pos_left (h hu.ne) hu.le |>.trans_le le_rfl
    have := mul_neg_of_pos_of_neg ht hu
    rw [abs_of_neg hd, abs_of_neg hu, abs_of_neg (by linarith : d + t * u < 0)]
    linarith
  · simp
  · have hd : 0 < d := pos_of_mul_pos_left (h hu.ne') hu.le
    have := mul_pos ht hu
    rw [abs_of_pos hd, abs_of_pos hu, abs_of_pos (by linarith : 0 < d + t * u)]

/-- Near a point of a diamond the rectangle less the diamonds is a half-plane up to
homeomorphism. -/
theorem hasLocalForm_diamond {q : ℝ × ℝ} (hq : q ∈ rectangleLessDiamonds) {a b : ℝ}
    (hab : a = 3 / 2 ∧ b = 7 / 2 ∨ a = 7 / 2 ∧ b = 3 / 2) (ha : diamondDist a q = 1 / 2) :
    HasLocalForm 2 rectangleLessDiamonds q := by
  set u : ℝ × ℝ := (q.1 - a, q.2 - 3 / 2) with hu
  have hu0 : u ≠ 0 := fun h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [hu, Prod.fst_zero, Prod.snd_zero] at h1 h2
    simp [diamondDist, h1, h2] at ha
  let U : Set (ℝ × ℝ) := {p | (u.1 ≠ 0 → 0 < (p.1 - a) * u.1) ∧
    (u.2 ≠ 0 → 0 < (p.2 - 3 / 2) * u.2) ∧ diamondDist a p < 1}
  have hop : ∀ (r : ℝ) (f : ℝ × ℝ → ℝ), Continuous f →
      IsOpen {p | r ≠ 0 → 0 < f p * r} := fun r f hf => by
    by_cases hr : r = 0
    · simp [hr]
    · simpa [hr] using isOpen_lt continuous_const (hf.mul (continuous_const (y := r)))
  have hU : IsOpen U :=
    (hop _ _ (continuous_fst.sub continuous_const)).inter
      ((hop _ _ (continuous_snd.sub continuous_const)).inter
        (isOpen_lt (continuous_diamondDist a) continuous_const))
  have hqU : q ∈ U := ⟨fun h => mul_self_pos.2 h, fun h => mul_self_pos.2 h, by linarith⟩
  refine Or.inr ⟨hq, exists_halfSpaceChart_of_increasing (S := rectangleLessDiamonds)
    (p := ⟨q, hq⟩) (n := 2) (by simp) hu0 (h := fun p => diamondDist a p - 1 / 2)
    ((continuous_diamondDist a).sub continuous_const) hU hqU ?_ ?_ (sub_eq_zero.2 ha)⟩
  · intro p hp t ht _
    have h1 := abs_add_mul ht hp.1
    have h2 := abs_add_mul ht hp.2.1
    have hpos : 0 < |u.1| + |u.2| := by
      change 0 < diamondDist a q; linarith
    simp only [diamondDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, add_sub_right_comm]
    nlinarith [mul_pos ht hpos]
  · rintro p ⟨-, -, hp⟩
    have hx : |p.1 - a| < 1 := (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hp
    have hy : |p.2 - 3 / 2| < 1 := (le_add_of_nonneg_left (abs_nonneg _)).trans_lt hp
    obtain ⟨x1, x2⟩ := abs_lt.1 hx
    obtain ⟨y1, y2⟩ := abs_lt.1 hy
    show p ∈ rectangleLessDiamonds ↔ 0 ≤ diamondDist a p - 1 / 2
    rw [sub_nonneg]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun h => h.2.2.2.2.1, fun h => ⟨by linarith, by linarith, by linarith, by linarith,
        h, ?_⟩⟩
      linarith [neg_le_abs (p.1 - 7 / 2), abs_nonneg (p.2 - 3 / 2)]
    · refine ⟨fun h => h.2.2.2.2.2, fun h => ⟨by linarith, by linarith, by linarith, by linarith,
        ?_, h⟩⟩
      linarith [le_abs_self (p.1 - 3 / 2), abs_nonneg (p.2 - 3 / 2)]

/-- A side of the rectangle: `σ (x - c) ≥ 0` with `σ = 1, c = 0` or `σ = -1, c = 5`. -/
def IsSide (σ c l : ℝ) : Prop := σ = 1 ∧ c = 0 ∨ σ = -1 ∧ c = l

/-- A coordinate on a side of the rectangle is one of the two ends. -/
theorem exists_isSide {x l : ℝ} (h : x = 0 ∨ x = l) : ∃ σ, IsSide σ x l := by
  rcases h with rfl | rfl
  exacts [⟨1, .inl ⟨rfl, rfl⟩⟩, ⟨-1, .inr ⟨rfl, rfl⟩⟩]

/-- Less than `1` inside a side, a coordinate is off the diamonds. -/
theorem off_diamonds {σ c l x : ℝ} (hs : IsSide σ c l) (hl : 3 ≤ l) (h : σ * (x - c) < 1) :
    x < 1 ∨ l - 1 < x := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [.inl (by linarith), .inr (by linarith)]

/-- Less than `1` inside a side, being in the rectangle is being on the inner side. -/
theorem mem_Icc_iff_side {σ c l x : ℝ} (hs : IsSide σ c l) (hl : 3 ≤ l) (h : σ * (x - c) < 1) :
    (0 ≤ x ∧ x ≤ l) ↔ 0 ≤ σ * (x - c) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨fun ⟨_, _⟩ => by linarith, fun _ => ⟨by linarith, by linarith⟩⟩

/-- Off the strip of the diamonds the rectangle less the diamonds is the rectangle. -/
theorem mem_rectangleLessDiamonds_iff {p : ℝ × ℝ}
    (h : (p.1 < 1 ∨ 4 < p.1) ∨ p.2 < 1 ∨ 2 < p.2) :
    p ∈ rectangleLessDiamonds ↔ (0 ≤ p.1 ∧ p.1 ≤ 5) ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 := by
  refine ⟨fun ⟨a, b, c, d, _⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d, ?_, ?_⟩⟩ <;>
    rcases h with (h | h) | h | h
  all_goals
    linarith [le_abs_self (p.1 - 3 / 2), neg_le_abs (p.1 - 3 / 2), le_abs_self (p.1 - 7 / 2),
      neg_le_abs (p.1 - 7 / 2), le_abs_self (p.2 - 3 / 2), neg_le_abs (p.2 - 3 / 2),
      abs_nonneg (p.1 - 3 / 2), abs_nonneg (p.1 - 7 / 2), abs_nonneg (p.2 - 3 / 2)]

/-- Near each of its points the rectangle less the diamonds is the plane or a half-plane. -/
theorem hasLocalForm_rectangleLessDiamonds (q : ℝ × ℝ) (hq : q ∈ rectangleLessDiamonds) :
    HasLocalForm 2 rectangleLessDiamonds q := by
  obtain ⟨a, b, c, d, e, g⟩ := id hq
  rcases eq_or_lt_of_le (show (1 / 2 : ℝ) ≤ diamondDist (3 / 2) q from e) with he | he
  · exact hasLocalForm_diamond hq (.inl ⟨rfl, rfl⟩) he.symm
  rcases eq_or_lt_of_le (show (1 / 2 : ℝ) ≤ diamondDist (7 / 2) q from g) with hg | hg
  · exact hasLocalForm_diamond hq (.inr ⟨rfl, rfl⟩) hg.symm
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  by_cases hx : q.1 = 0 ∨ q.1 = 5
  · obtain ⟨σ, hσ⟩ := exists_isSide hx
    have hσσ : σ * σ = 1 := by rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    by_cases hy : q.2 = 0 ∨ q.2 = 3
    · obtain ⟨τ, hτ⟩ := exists_isSide hy
      have hττ : τ * τ = 1 := by rcases hτ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      refine Or.inr ⟨hq, exists_halfSpaceChart_of_forall_le (S := rectangleLessDiamonds)
        (p := ⟨q, hq⟩) hfin (v := (σ, τ)) (fun h => by simp_all)
        (f := fun (i : Bool) p => bif i then σ * (p.1 - q.1) else τ * (p.2 - q.2))
        (fun i => by cases i <;> simp only [cond_true, cond_false] <;> fun_prop)
        (U := {p | σ * (p.1 - q.1) < 1} ∩ {p | τ * (p.2 - q.2) < 1})
        ((isOpen_lt (by fun_prop) continuous_const).inter
          (isOpen_lt (by fun_prop) continuous_const))
        ⟨by simp, by simp⟩ ?_ ?_ (i := true) (by simp)⟩
      · intro i p _ t ht _
        cases i <;> simp <;> nlinarith
      · rintro p ⟨hp1, hp2⟩
        rw [mem_rectangleLessDiamonds_iff (.inl (by
            rcases off_diamonds hσ (by norm_num) hp1 with h | h
            exacts [.inl h, .inr (by linarith)])),
          mem_Icc_iff_side hσ (by norm_num) hp1, mem_Icc_iff_side hτ le_rfl hp2, Bool.forall_bool]
        exact and_comm
    · rw [not_or] at hy
      refine Or.inr ⟨hq, exists_halfSpaceChart_of_increasing (S := rectangleLessDiamonds)
        (p := ⟨q, hq⟩) hfin (v := (σ, 0)) (fun h => by simp_all)
        (h := fun p => σ * (p.1 - q.1)) (by fun_prop)
        (U := {p | σ * (p.1 - q.1) < 1} ∩ Prod.snd ⁻¹' Ioo 0 3)
        ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_Ioo.preimage continuous_snd))
        ⟨by simp, lt_of_le_of_ne c (Ne.symm hy.1), lt_of_le_of_ne d hy.2⟩ ?_ ?_ (by simp)⟩
      · intro p _ t ht _
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        nlinarith
      · rintro p ⟨hp1, hp2, hp3⟩
        rw [mem_rectangleLessDiamonds_iff (.inl (by
            rcases off_diamonds hσ (by norm_num) hp1 with h | h
            exacts [.inl h, .inr (by linarith)])),
          mem_Icc_iff_side hσ (by norm_num) hp1]
        exact and_iff_left ⟨hp2.le, hp3.le⟩
  · rw [not_or] at hx
    by_cases hy : q.2 = 0 ∨ q.2 = 3
    · obtain ⟨τ, hτ⟩ := exists_isSide hy
      have hττ : τ * τ = 1 := by rcases hτ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
      refine Or.inr ⟨hq, exists_halfSpaceChart_of_increasing (S := rectangleLessDiamonds)
        (p := ⟨q, hq⟩) hfin (v := (0, τ)) (fun h => by simp_all)
        (h := fun p => τ * (p.2 - q.2)) (by fun_prop)
        (U := Prod.fst ⁻¹' Ioo 0 5 ∩ {p | τ * (p.2 - q.2) < 1})
        ((isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt (by fun_prop) continuous_const))
        ⟨⟨lt_of_le_of_ne a (Ne.symm hx.1), lt_of_le_of_ne b hx.2⟩, by simp⟩ ?_ ?_ (by simp)⟩
      · intro p _ t ht _
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith
      · rintro p ⟨⟨hp1, hp2⟩, hp3⟩
        rw [mem_rectangleLessDiamonds_iff (.inr (by
            rcases off_diamonds hτ le_rfl hp3 with h | h
            exacts [.inl h, .inr (by linarith)])),
          mem_Icc_iff_side hτ le_rfl hp3]
        exact and_iff_right ⟨hp1.le, hp2.le⟩
    · rw [not_or] at hy
      refine Or.inl (Filter.mem_of_superset
        ((((isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)).inter
          ((isOpen_lt continuous_const (continuous_diamondDist (3 / 2))).inter
            (isOpen_lt continuous_const (continuous_diamondDist (7 / 2))))).mem_nhds
          ⟨⟨⟨lt_of_le_of_ne a (Ne.symm hx.1), lt_of_le_of_ne b hx.2⟩,
            lt_of_le_of_ne c (Ne.symm hy.1), lt_of_le_of_ne d hy.2⟩, he, hg⟩) ?_)
      rintro p ⟨⟨⟨p1, p2⟩, p3, p4⟩, p5, p6⟩
      exact ⟨p1.le, p2.le, p3.le, p4.le, le_of_lt p5, le_of_lt p6⟩

/-- The rectangle less the diamonds is a surface. -/
theorem isTopologicalManifold_rectangleLessDiamonds :
    IsTopologicalManifold 2 ↥rectangleLessDiamonds :=
  isTopologicalManifold_of_hasLocalForm (by simp) hasLocalForm_rectangleLessDiamonds

/-- The pants times an interval are a 3-manifold. -/
theorem isTopologicalManifold_pants : IsTopologicalManifold 3 Pants :=
  isTopologicalManifold_rectangleLessDiamonds.prod_one isTopologicalManifold_unitInterval

/-- The boundary points of the pants times an interval: those over the edges, and the ends. -/
theorem mem_boundary_pants_iff (q : Pants) :
    q ∈ TopManifold.boundary 3 Pants ↔
      rectangleLessDiamonds ∉ 𝓝 (q.1 : ℝ × ℝ) ∨ q.2 = 0 ∨ q.2 = 1 := by
  have h := mem_boundary_prod_iff_of_halfSpace_charts (k := 2) (y := q.1) (x := q.2)
    (isTopologicalManifold_rectangleLessDiamonds.exists_halfSpace_chart q.1)
    (exists_halfSpaceChart_unitInterval q.2)
  change q ∈ TopManifold.boundary 3 Pants ↔ _ at h
  rw [h, boundary_unitInterval]
  exact or_congr (Set.ext_iff.1 (manifoldBoundary_of_hasLocalForm (n := 2) (by simp)
    hasLocalForm_rectangleLessDiamonds) q.1) Iff.rfl

/-- The ends lie in the boundary. -/
theorem ends_subset_boundary_pants :
    ends ↥rectangleLessDiamonds ⊆ TopManifold.boundary 3 Pants :=
  fun q hq => (mem_boundary_pants_iff q).2 (Or.inr hq)

/-- The pants are compact. -/
instance compactSpace_rectangleLessDiamonds : CompactSpace ↥rectangleLessDiamonds :=
  isCompact_iff_compactSpace.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 5)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 3))
      |>.of_isClosed_subset isClosed_rectangleLessDiamonds
        fun _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1, hp.2.2.2.1⟩)

/-- The pants are connected. -/
theorem connectedSpace_rectangleLessDiamonds : ConnectedSpace ↥rectangleLessDiamonds := by
  have : Nonempty ↥rectangleLessDiamonds :=
    ⟨⟨(0, 0), by constructor <;> norm_num [abs_of_pos, abs_of_neg]⟩⟩
  have : PreconnectedSpace ↥rectangleLessDiamonds :=
    ⟨by simpa [image_univ] using isPreconnected_pants.image Prod.fst continuous_fst.continuousOn⟩
  exact { toPreconnectedSpace := this, toNonempty := inferInstance }

/-- The pants times an interval in space. -/
noncomputable def pantsInSpace (q : Pants) : ℂ × ℝ :=
  (⟨(q.1 : ℝ × ℝ).1, (q.1 : ℝ × ℝ).2⟩, (q.2 : ℝ))

/-- The map into space is continuous. -/
theorem continuous_pantsInSpace : Continuous pantsInSpace :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- The map into space is injective. -/
theorem injective_pantsInSpace : Function.Injective pantsInSpace := fun _ _ h =>
  Prod.ext (Subtype.ext (Prod.ext (congrArg (fun w : ℂ × ℝ => w.1.re) h)
    (congrArg (fun w : ℂ × ℝ => w.1.im) h))) (Subtype.ext (congrArg Prod.snd h))

/-- The image in space. -/
def pantsSolid : Set (ℂ × ℝ) :=
  (Complex.equivRealProdCLM ⁻¹' rectangleLessDiamonds) ×ˢ Icc 0 1

/-- The range of the map into space. -/
theorem range_pantsInSpace : range pantsInSpace = pantsSolid :=
  Subset.antisymm (range_subset_iff.2 fun q => ⟨q.1.2, q.2.2⟩) fun w hw =>
    ⟨(⟨(w.1.re, w.1.im), hw.1⟩, ⟨w.2, hw.2⟩), rfl⟩

/-- The points off the boundary fill the interior of the image. -/
theorem image_compl_boundary_pants :
    pantsInSpace '' (TopManifold.boundary 3 Pants)ᶜ = interior pantsSolid := by
  rw [pantsSolid, interior_prod_eq, interior_Icc,
    show interior (Complex.equivRealProdCLM ⁻¹' rectangleLessDiamonds) =
      Complex.equivRealProdCLM ⁻¹' interior rectangleLessDiamonds from
      (Complex.equivRealProdCLM.toHomeomorph.preimage_interior _).symm]
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [mem_compl_iff, mem_boundary_pants_iff, not_or, not_not] at hq
    exact ⟨mem_interior_iff_mem_nhds.2 hq.1, unitInterval.pos_iff_ne_zero.2 hq.2.1,
      unitInterval.lt_one_iff_ne_one.2 hq.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(⟨(w.1.re, w.1.im), interior_subset (s := rectangleLessDiamonds) h1⟩,
      ⟨w.2, h2.le, h3.le⟩), ?_, rfl⟩
    simp only [mem_compl_iff, mem_boundary_pants_iff, not_or, not_not]
    exact ⟨mem_interior_iff_mem_nhds.1 h1, fun e => h2.ne' (congrArg Subtype.val e),
      fun e => h3.ne (congrArg Subtype.val e)⟩

/-- The pants times an interval are orientable. -/
theorem nonempty_orientation_pants : Nonempty (TopManifold.Orientation 3 Pants) :=
  CharacteristicPairExamples.nonempty_orientation_of_injective continuous_pantsInSpace
    injective_pantsInSpace (image_compl_boundary_pants ▸ isOpen_interior)

/-- The complement of the image: the spaces below and above, outside the four sides, and the two
open columns over the diamonds, chained through the space below. -/
theorem isPreconnected_compl_pantsSolid : IsPreconnected pantsSolidᶜ := by
  let T : Set (ℂ × ℝ) := {w | w.2 < 0}
  let T' : Set (ℂ × ℝ) := {w | 1 < w.2}
  let L : Set (ℂ × ℝ) := {w | w.1.re < 0}
  let R : Set (ℂ × ℝ) := {w | 5 < w.1.re}
  let B : Set (ℂ × ℝ) := {w | w.1.im < 0}
  let A : Set (ℂ × ℝ) := {w | 3 < w.1.im}
  let D : ℝ → Set (ℂ × ℝ) := fun a => {w | |w.1.re - a| + |w.1.im - 3 / 2| < 1 / 2}
  have hre : IsLinearMap ℝ fun w : ℂ × ℝ => w.1.re := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  have him : IsLinearMap ℝ fun w : ℂ × ℝ => w.1.im := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  have ht : IsLinearMap ℝ fun w : ℂ × ℝ => w.2 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hD : ∀ a, IsPreconnected (D a) := fun a => by
    refine Convex.isPreconnected fun x hx y hy s t hs ht' hst => ?_
    show |_ - a| + |_ - 3 / 2| < 1 / 2
    have hx' : |x.1.re - a| + |x.1.im - 3 / 2| < 1 / 2 := hx
    have hy' : |y.1.re - a| + |y.1.im - 3 / 2| < 1 / 2 := hy
    have e1 : (s • x + t • y).1.re - a = s * (x.1.re - a) + t * (y.1.re - a) := by
      simp only [Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.smul_re, smul_eq_mul]
      linear_combination a * hst
    have e2 : (s • x + t • y).1.im - 3 / 2 = s * (x.1.im - 3 / 2) + t * (y.1.im - 3 / 2) := by
      simp only [Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.smul_im, smul_eq_mul]
      linear_combination (3 / 2 : ℝ) * hst
    rw [e1, e2]
    refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) (abs_add_le _ _)) ?_
    simp only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht']
    rcases hs.lt_or_eq with hs | rfl
    · nlinarith [mul_lt_mul_of_pos_left hx' hs, mul_le_mul_of_nonneg_left hy'.le ht']
    · obtain rfl : t = 1 := by linarith
      linarith
  have h : pantsSolidᶜ = T ∪ L ∪ T' ∪ R ∪ B ∪ A ∪ D (3 / 2) ∪ D (7 / 2) := by
    ext w
    simp only [pantsSolid, rectangleLessDiamonds, T, T', L, R, B, A, D, mem_compl_iff, mem_prod,
      mem_preimage, mem_Icc, mem_union, mem_ofPred_eq, not_and_or, not_le,
      Complex.equivRealProdCLM_apply]
    tauto
  rw [h]
  refine .union ((⟨7 / 2, 3 / 2⟩ : ℂ), -1) ?_ ?_ (.union ((⟨3 / 2, 3 / 2⟩ : ℂ), -1) ?_ ?_
    (.union ((⟨1, 4⟩ : ℂ), -1) ?_ ?_ (.union ((⟨1, -1⟩ : ℂ), -1) ?_ ?_
    (.union ((⟨6, 1⟩ : ℂ), -1) ?_ ?_ (.union ((⟨-1, 1⟩ : ℂ), 2) ?_ ?_
    (.union ((⟨-1, 1⟩ : ℂ), -1) ?_ ?_ (convex_halfSpace_lt ht 0).isPreconnected
      (convex_halfSpace_lt hre 0).isPreconnected)
    (convex_halfSpace_gt ht 1).isPreconnected) (convex_halfSpace_gt hre 5).isPreconnected)
    (convex_halfSpace_lt him 0).isPreconnected) (convex_halfSpace_gt him 3).isPreconnected)
    (hD _)) (hD _)
  all_goals norm_num [T, T', L, R, B, A, D]

/-- The pants times an interval are irreducible. -/
theorem isIrreducible_pants : IsIrreducible Pants := fun c hc => by
  obtain ⟨e⟩ := nonempty_homeomorph_complex_prod_real (E := EuclideanSpace ℝ (Fin 3))
    finrank_euclideanSpace_fin
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hK : IsPreconnected (interior pantsSolid)ᶜ :=
    closure_compl (s := pantsSolid) ▸ isPreconnected_compl_pantsSolid.closure
  have hK' : ¬ IsCompact (interior pantsSolid)ᶜ := fun h => by
    obtain ⟨m, hm⟩ := (h.image continuous_snd).bddBelow
    have hmem : (min m 0 - 1) ∈ Prod.snd '' (interior pantsSolid)ᶜ :=
      ⟨((0 : ℂ), min m 0 - 1), fun hi => by
        have := (interior_subset hi).2.1
        linarith [min_le_right m 0], rfl⟩
    linarith [hm hmem, min_le_left m 0]
  let ι : Pants ≃ₜ pantsSolid :=
    ((continuous_pantsInSpace.isClosedEmbedding
      injective_pantsInSpace).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr range_pantsInSpace)
  exact forall_bicollar_exists_ball_of_homeomorph ι.symm
    (fun _ hc' => forall_bicollar_exists_ball_subset
      (finrank_euclideanSpace_fin.trans finrank_complex_prod_real.symm)
      (fun _ => ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩) hK hK'
      (forall_bicollar_exists_ball_of_homeomorph e
        fun _ hc'' => Schoenflies.exists_ball_of_bicollar hrank hc'') _ hc') c hc

/-- The pants times an interval with their two ends are an incompressible pair. -/
theorem isIncompressiblePair_pants : IsIncompressiblePair (ends ↥rectangleLessDiamonds) :=
  ⟨isTopologicalManifold_pants, inferInstance, nonempty_orientation_pants, isIrreducible_pants,
    isClosed_ends _, ends_subset_boundary_pants,
    CharacteristicPairExamples.isTopologicalManifold_ends
      isTopologicalManifold_rectangleLessDiamonds,
    CharacteristicPairExamples.isPi1Injective_ends _⟩

end Manifold3.ProductDiscWitness
