/-
A regular neighbourhood of a planar wedge of circles and a punctured plane.
-/
import Canon.Lemmas.Calculus.RegularSublevelPush
import Canon.Lemmas.Manifold3.PlanarWedgeFunction
import Canon.Lemmas.Manifold3.PlanarWedgeRetraction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Basic

/-!
# A regular neighbourhood of a planar wedge of circles

The push along the gradient deforms a regular neighbourhood of a planar wedge into a thinner one.
A thin one projects to the plane without the punctures of the retraction of the plane onto the
wedge, and the segment from a point to the image of its projection stays in the neighbourhood.
So the neighbourhood maps to a punctured plane with a left inverse up to homotopy.

## Main results

* `PlanarWedge.exists_leftHomotopyInverse`.
-/

open Set Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace PlanarWedge

variable {g : ℕ}

/-- The position in the plane of the wedge, read in a frame. -/
def planeCoord (p : (EuclideanSpace ℝ (Fin 3))) (u₀ u₁ : ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : ℂ :=
  ⟨planeFrame u₀ u₁ (x - p) 0, planeFrame u₀ u₁ (x - p) 1⟩

/-- The point of the plane with given coordinates in a frame. -/
def planePoint (p : (EuclideanSpace ℝ (Fin 3))) (u₀ u₁ : ℝ) (w : ℂ) : (EuclideanSpace ℝ (Fin 3)) :=
  p + planeFrame u₀ (-u₁) !₂[w.re, w.im, 0]

/-- The coordinates in the plane are continuous. -/
theorem continuous_planeCoord (p : (EuclideanSpace ℝ (Fin 3))) (u₀ u₁ : ℝ) : Continuous
    (planeCoord p u₀ u₁) := by
  have h := (planeFrame u₀ u₁).continuous.comp (continuous_id.sub (continuous_const (y := p)))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).comp h).prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).comp h))

/-- The point with given coordinates depends continuously on them. -/
theorem continuous_planePoint (p : (EuclideanSpace ℝ (Fin 3))) (u₀ u₁ : ℝ) : Continuous
    (planePoint p u₀ u₁) := by
  refine continuous_const.add ((planeFrame u₀ (-u₁)).continuous.comp ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  exacts [Complex.continuous_re, Complex.continuous_im, continuous_const]

/-- The wedge in the coordinates of its frame. -/
theorem mem_wedge_iff {p : (EuclideanSpace ℝ (Fin 3))} {c : Fin g → (EuclideanSpace ℝ (Fin 3))}
    {u₀ u₁ : ℝ} {a : Fin g → ℝ} (hp : p 2 = 0)
    (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (ha0 : ∀ i, a i ≠ 0)
    (ha : ∀ i, c i 0 - p 0 = a i * u₀ ∧ c i 1 - p 1 = a i * u₁) (x : (EuclideanSpace ℝ (Fin 3))) :
    x ∈ insert p (⋃ i, circle p (c i)) ↔
      x 2 = 0 ∧ planeCoord p u₀ u₁ x ∈ tangentWedge fun i => (2 * a i)⁻¹ := by
  set q := planeCoord p u₀ u₁ x
  have hre : q.re = u₀ * (x 0 - p 0) + u₁ * (x 1 - p 1) := rfl
  have him : q.im = -u₁ * (x 0 - p 0) + u₀ * (x 1 - p 1) := rfl
  have hq0 : q = 0 ↔ x 0 = p 0 ∧ x 1 = p 1 := by
    refine ⟨fun h => ?_, fun h => Complex.ext (by rw [hre]; simp [h]) (by rw [him]; simp [h])⟩
    rw [h] at hre him
    simp only [Complex.zero_re, Complex.zero_im] at hre him
    constructor
    · linear_combination -(u₀ * hre) + u₁ * him - (x 0 - p 0) * hu
    · linear_combination -(u₁ * hre) - u₀ * him - (x 1 - p 1) * hu
  have hns : Complex.normSq q = planeSq (x - p) := by
    rw [Complex.normSq_apply, hre, him]
    simp only [planeSq, PiLp.sub_apply]
    linear_combination ((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) * hu
  have hcircle : ∀ i, x ∈ circle p (c i) ↔ x 2 = 0 ∧ Complex.normSq q = 2 * a i * q.re := fun i
      => by
    rw [mem_circle_iff hp, hns, hre]
    obtain ⟨h0, h1⟩ := ha i
    refine and_congr_right fun _ => ?_
    rw [h0, h1]
    constructor <;> intro h <;> linarith
  simp only [mem_insert_iff, mem_iUnion, tangentWedge, mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨hp, Or.inl (hq0.2 ⟨rfl, rfl⟩)⟩
    · obtain ⟨h2, hi⟩ := (hcircle i).1 hi
      refine ⟨h2, ?_⟩
      rcases eq_or_ne q 0 with h | h
      · exact Or.inl h
      refine Or.inr ⟨i, ?_⟩
      have hpos : Complex.normSq q ≠ 0 := by simpa using h
      rw [Complex.inv_re, eq_comm, inv_eq_iff_eq_inv, inv_div, eq_div_iff]
      · linarith
      · intro h0
        rw [h0, mul_zero] at hi
        exact hpos hi
  · rintro ⟨h2, h | ⟨i, hi⟩⟩
    · left
      obtain ⟨h0, h1⟩ := hq0.1 h
      ext j
      fin_cases j <;> simp [h0, h1, h2, hp]
    · right
      refine ⟨i, (hcircle i).2 ⟨h2, ?_⟩⟩
      have hne : (2 * a i)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero (ha0 i))
      rw [Complex.inv_re] at hi
      have hn0 : Complex.normSq q ≠ 0 := fun h => hne (by rw [← hi, h, div_zero])
      have := ha0 i
      field_simp at hi
      linarith

/-- A point of the plane is the point of its coordinates. -/
theorem planePoint_planeCoord {p x : (EuclideanSpace ℝ (Fin 3))} {u₀ u₁ : ℝ} (hp : p 2 = 0) (hu :
    u₀ ^ 2 + u₁ ^ 2 = 1)
    (hx : x 2 = 0) : planePoint p u₀ u₁ (planeCoord p u₀ u₁ x) = x := by
  have h : (!₂[(planeCoord p u₀ u₁ x).re, (planeCoord p u₀ u₁ x).im, 0] :
      (EuclideanSpace ℝ (Fin 3))) =
      planeFrame u₀ u₁ (x - p) := by
    ext j
    fin_cases j <;> simp [planeCoord, planeFrame, hx, hp]
  rw [planePoint, h]
  have := planeFrame_comp (u₀ := u₀) (u₁ := -u₁) (by rw [neg_sq]; exact hu) (x - p)
  rw [neg_neg] at this
  rw [this, add_sub_cancel]

/-- The coordinates of the point with given coordinates. -/
theorem planeCoord_planePoint {p : (EuclideanSpace ℝ (Fin 3))} {u₀ u₁ : ℝ} (hu : u₀ ^ 2 + u₁ ^ 2
    = 1) (w : ℂ) :
    planeCoord p u₀ u₁ (planePoint p u₀ u₁ w) = w := by
  rw [planeCoord, planePoint, add_sub_cancel_left, planeFrame_comp hu]
  exact Complex.ext rfl rfl

/-- A point of a horizontal frame through the plane lies in the plane. -/
theorem planePoint_two {p : (EuclideanSpace ℝ (Fin 3))} {u₀ u₁ : ℝ} (hp : p 2 = 0) (w : ℂ) :
    planePoint p u₀ u₁ w 2 = 0 := by
  simp [planePoint, planeFrame, hp]

/-- **The neighbourhood and the punctured plane.**  A regular neighbourhood of a planar wedge
maps to the plane without finitely many points of the real axis with a left inverse up to
homotopy. -/
theorem exists_leftHomotopyInverse {p : (EuclideanSpace ℝ (Fin 3))} {c : Fin g →
    (EuclideanSpace ℝ (Fin 3))} (hp : p 2 = 0)
    (hc : ∀ i, c i 2 = 0 ∧ c i ≠ p)
    (hcc : ∀ i j, i ≠ j → circle p (c i) ∩ circle p (c j) = {p})
    {ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ} {ε : ℝ} (hε : 0 < ε) (hρ : ContDiff ℝ ∞ ρ) (hnn : ∀ x, 0
        ≤ ρ x)
    (hzero : ∀ x, ρ x = 0 ↔ x ∈ insert p (⋃ i, circle p (c i)))
    (hN : IsCompact {x | ρ x ≤ ε}) (hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0) :
    ∃ (M : Finset ℝ) (f : C(↥{x | ρ x ≤ ε}, ↥{z : ℂ | ∀ m ∈ M, z ≠ (m : ℂ)}))
      (r : C(↥{z : ℂ | ∀ m ∈ M, z ≠ (m : ℂ)}, ↥{x | ρ x ≤ ε})),
      (r.comp f).Homotopic (ContinuousMap.id _) := by
  obtain ⟨u₀, u₁, a, hu, ha0, ha⟩ : ∃ (u₀ u₁ : ℝ) (a : Fin g → ℝ), u₀ ^ 2 + u₁ ^ 2 = 1 ∧
      (∀ i, a i ≠ 0) ∧ ∀ i, c i 0 - p 0 = a i * u₀ ∧ c i 1 - p 1 = a i * u₁ := by
    rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨1, 0, Fin.elim0, by norm_num, fun i => i.elim0, fun i => i.elim0⟩
    · exact exists_axis hg hp hc hcc
  obtain ⟨M, r, hMT, hr, hrT, hrfix⟩ := exists_retraction (fun i => (2 * a i)⁻¹)
    fun i => inv_ne_zero (mul_ne_zero two_ne_zero (ha0 i))
  set Γ := insert p (⋃ i, circle p (c i))
  set P : Set ℂ := {z | ∀ m ∈ M, z ≠ (m : ℂ)}
  have hPo : IsOpen P := by
    have : P = ⋂ m ∈ M, {z : ℂ | z ≠ (m : ℂ)} := by ext z; simp [P]
    rw [this]
    exact isOpen_biInter_finset fun m _ => isOpen_ne
  let J := planePoint p u₀ u₁
  let q := planeCoord p u₀ u₁
  have hmem := mem_wedge_iff (c := c) hp hu ha0 ha
  have hΓP : ∀ x ∈ Γ, q x ∈ P ∧ J (r (q x)) = x := fun x hx => by
    obtain ⟨h2, hT⟩ := (hmem x).1 hx
    refine ⟨fun m hm h => hMT m hm (h ▸ hT), ?_⟩
    rw [hrfix _ hT]
    exact planePoint_planeCoord hp hu h2
  have hJΓ : ∀ w, ρ (J (r w)) = 0 := fun w =>
    (hzero _).2 ((hmem _).2 ⟨planePoint_two hp _, by rw [planeCoord_planePoint hu]; exact hrT w⟩)
  have hJr : ContinuousOn (fun x => J (r (q x))) (q ⁻¹' P) :=
    (continuous_planePoint p u₀ u₁).comp_continuousOn
      (hr.comp (continuous_planeCoord p u₀ u₁).continuousOn (mapsTo_preimage q P))
  -- the points whose segment to the wedge stays in the neighbourhood
  set W : Set (EuclideanSpace ℝ (Fin 3)) := {x | q x ∈ P ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    ρ (AffineMap.lineMap x (J (r (q x))) t) < ε}
  have hW : ∀ x ∈ Γ, W ∈ 𝓝 x := fun x hx => by
    obtain ⟨hxP, hxJ⟩ := hΓP x hx
    have hVo : IsOpen (q ⁻¹' P) := hPo.preimage (continuous_planeCoord p u₀ u₁)
    refine (eventually_and.2 ⟨hVo.mem_nhds hxP,
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_⟩ :
      ∀ᶠ y in 𝓝 x, q y ∈ P ∧ ∀ t ∈ Icc (0 : ℝ) 1, ρ (AffineMap.lineMap y (J (r (q y))) t) < ε)
    have hcont : ContinuousAt (fun z : (EuclideanSpace ℝ (Fin 3)) × ℝ => ρ
        (AffineMap.lineMap z.1 (J (r (q z.1))) z.2))
        (x, t) := by
      refine hρ.continuous.continuousAt.comp ?_
      simp only [AffineMap.lineMap_apply_module]
      refine ((continuousAt_const.sub continuousAt_snd).smul continuousAt_fst).add
        (continuousAt_snd.smul ?_)
      exact ContinuousAt.comp (f := Prod.fst) (g := fun x => J (r (q x)))
        (hJr.continuousAt (hVo.mem_nhds hxP)) continuousAt_fst
    refine hcont.eventually (gt_mem_nhds ?_)
    show ρ (AffineMap.lineMap x (J (r (q x))) t) < ε
    rw [hxJ, AffineMap.lineMap_same_apply, (hzero x).2 hx]
    exact hε
  -- a thinner neighbourhood inside
  obtain ⟨b, hb, hbε, hbW⟩ : ∃ b, 0 < b ∧ b ≤ ε ∧ ∀ x, ρ x ≤ b → x ∈ W := by
    set K := {x | ρ x ≤ ε} \ interior W
    have hK : IsCompact K := hN.diff isOpen_interior
    rcases K.eq_empty_or_nonempty with he | hne
    · refine ⟨ε, hε, le_rfl, fun x hx => ?_⟩
      by_contra hW'
      have : x ∈ K := ⟨hx, fun h => hW' (interior_subset h)⟩
      rw [he] at this
      exact this
    · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hρ.continuous.continuousOn
      have hpos : 0 < ρ y := lt_of_le_of_ne (hnn y) fun h =>
        hy.2 (mem_interior_iff_mem_nhds.2 (hW y ((hzero y).1 h.symm)))
      refine ⟨ρ y / 2, half_pos hpos, by linarith [show ρ y ≤ ε from hy.1], fun x hx => ?_⟩
      by_contra hW'
      have : ρ y ≤ ρ x := hmin (show x ∈ K from
        ⟨show ρ x ≤ ε by linarith [show ρ y ≤ ε from hy.1], fun h => hW' (interior_subset h)⟩)
      linarith
  obtain ⟨D, hD, hD0, hD1, hDmem, hDfix⟩ := RegularSublevel.exists_push hρ hN hreg hb hbε
  let clamp : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun s x => if ρ x ≤
      b then x else D (s, x)
  have hclamp : Continuous fun z : I × ↥{x | ρ x ≤ ε} => clamp z.1 z.2 := by
    have hin : Continuous fun z : I × ↥{x | ρ x ≤ ε} => ((z.1 : ℝ),
        (z.2 : (EuclideanSpace ℝ (Fin 3)))) := by fun_prop
    refine continuous_if_le (hρ.continuous.comp (by fun_prop)) continuous_const
      (by fun_prop : Continuous fun z : I × ↥{x | ρ x ≤ ε} =>
          (z.2 : (EuclideanSpace ℝ (Fin 3)))).continuousOn
      (hD.comp hin.continuousOn fun z hz => ⟨mem_univ _, hb.trans_le hz, z.2.2⟩)
      fun z hz => (hDfix _ _ hz).symm
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ρ x ≤ ε → ρ (clamp s x) ≤ ε := fun s hs x hx => by
    simp only [clamp]
    split_ifs with h
    · exact hx
    · exact ((hDmem s hs x (hb.trans (not_le.1 h)) hx).2).trans (max_le hx hbε)
  have hone : ∀ x, ρ x ≤ ε → ρ (clamp 1 x) ≤ b := fun x hx => by
    simp only [clamp]
    split_ifs with h
    · exact h
    · exact (hD1 x (hb.trans (not_le.1 h)) hx).le
  let H₁ : C(I × ↥{x | ρ x ≤ ε}, ↥{x | ρ x ≤ ε}) :=
    ⟨fun z => ⟨clamp z.1 z.2, hle _ z.1.2 _ z.2.2⟩, hclamp.subtype_mk _⟩
  let D₁ : C(↥{x | ρ x ≤ ε}, ↥{x | ρ x ≤ ε}) := ⟨fun x => H₁ (1, x), by fun_prop⟩
  have hWD : ∀ x : ↥{x | ρ x ≤ ε}, (D₁ x : (EuclideanSpace ℝ (Fin 3))) ∈ W := fun x => hbW _
      (hone _ x.2)
  let f : C(↥{x | ρ x ≤ ε}, ↥P) := ⟨fun x => ⟨q (D₁ x), (hWD x).1⟩,
    ((continuous_planeCoord p u₀ u₁).comp (continuous_subtype_val.comp D₁.continuous)).subtype_mk _⟩
  have hin : ∀ w : ↥P, ρ (J (r w)) ≤ ε := fun w => by rw [hJΓ]; exact hε.le
  let back : C(↥P, ↥{x | ρ x ≤ ε}) := ⟨fun w => ⟨J (r w), hin w⟩,
    ((continuous_planePoint p u₀ u₁).comp
      (hr.comp_continuous continuous_subtype_val fun w => w.2)).subtype_mk hin⟩
  refine ⟨M, f, back, ContinuousMap.Homotopic.trans (g := D₁) ⟨⟨⟨fun z =>
      ⟨AffineMap.lineMap (J (r (q (D₁ z.2)))) (D₁ z.2 : (EuclideanSpace ℝ (Fin 3))) (z.1 : ℝ),
          ?_⟩, ?_⟩, ?_, ?_⟩⟩
    ⟨ContinuousMap.Homotopy.symm ⟨H₁, fun x => ?_, fun x => rfl⟩⟩⟩
  · show ρ _ ≤ ε
    rw [← AffineMap.lineMap_apply_one_sub]
    exact ((hWD z.2).2 _ ⟨by linarith [z.1.2.2], by linarith [z.1.2.1]⟩).le
  · refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hJr.comp_continuous (continuous_subtype_val.comp (D₁.continuous.comp continuous_snd))
        fun z => (hWD z.2).1)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (D₁.continuous.comp continuous_snd)))
  · exact fun x => Subtype.ext (by simp; rfl)
  · exact fun x => Subtype.ext (by simp)
  · refine Subtype.ext ?_
    show clamp ((0 : I) : ℝ) x = x
    simp only [clamp, Set.Icc.coe_zero, hD0, ite_self]

end PlanarWedge
