import Canon.Lemmas.Links3.Proofs.Skein.Tangles.Beside
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CapArcs
import Canon.Lemmas.Surface.HalfPlanesGluing

/-!
# Trivial arcs at the boundary of framed tangles and of tangles of bands

A framed tangle with a cap in a column at the boundary is thickened to a tangle of bands with a
trivial arc at the boundary, and every union of a tangle of bands with a trivial arc arises in
this way, up to isotopy.

## Main results

* `Published3.Links.Tangles.exists_isCapExtension`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ψ : EuclideanHalfSpace 2 → F} {J : Set ℝ}

/-- The room of a cap is closed. -/
theorem isClosed_capRoom [T2Space F] (hψ : Continuous ψ) (hJ : IsClosed J) :
    IsClosed (capRoom ψ J) :=
  ((Skein.TwoPunctures.isCompact_standardHalfDisc.image hψ).isClosed.union
    (Surface.HalfPlanes.isClosed_connectedComponentIn
      ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) _)).prod hJ

/-- The centre of the half-plane. -/
theorem halfPlanePoint_zero : halfPlanePoint 0 = 0 :=
  Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    exacts [max_self _, rfl])

/-- The points of the model of a cap. -/
def capPoint (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 * Real.sin (Real.pi * t), -(1 / 2 * Real.cos (Real.pi * t)),
    1 / 4 * Real.cos (Real.pi * t)]

/-- The first one is the higher end. -/
theorem capPoint_zero : capPoint 0 = capHighEnd := by
  ext i
  fin_cases i <;> simp [capPoint, capHighEnd]; ring

/-- The last one is the lower end. -/
theorem capPoint_one : capPoint 1 = capLowEnd := by
  ext i
  fin_cases i <;> simp [capPoint, capLowEnd]; ring

/-- They run through the model once. -/
theorem image_capPoint : capPoint '' Icc 0 1 = capModel ∩ halfBox := by
  have hπ := Real.pi_pos
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 := abs_le.1 (Real.abs_cos_le_one (Real.pi * t))
    have h2 := Real.sin_le_one (Real.pi * t)
    have h3 := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le ht.1)
      (mul_le_of_le_one_right hπ.le ht.2)
    refine ⟨⟨?_, ?_⟩, ?_, fun i => ?_⟩
    · show (1 / 2 * Real.sin (Real.pi * t)) ^ 2 + (-(1 / 2 * Real.cos (Real.pi * t))) ^ 2 = 1 / 4
      linear_combination 1 / 4 * Real.sin_sq_add_cos_sq (Real.pi * t)
    · show 1 / 4 * Real.cos (Real.pi * t) = -(-(1 / 2 * Real.cos (Real.pi * t))) / 2
      ring
    · show 0 ≤ 1 / 2 * Real.sin (Real.pi * t)
      linarith
    · fin_cases i
      · show |1 / 2 * Real.sin (Real.pi * t)| < 1
        rw [abs_lt]
        constructor <;> linarith
      · show |-(1 / 2 * Real.cos (Real.pi * t))| < 1
        rw [abs_lt]
        constructor <;> linarith
      · show |1 / 4 * Real.cos (Real.pi * t)| < 1
        rw [abs_lt]
        constructor <;> linarith
  · rintro ⟨⟨h1, h2⟩, h0, -⟩
    have h3 : -1 ≤ -(2 * p 1) ∧ -(2 * p 1) ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (p 0)]
    refine ⟨Real.arccos (-(2 * p 1)) / Real.pi, ⟨div_nonneg (Real.arccos_nonneg _) hπ.le,
      (div_le_one hπ).2 (Real.arccos_le_pi _)⟩, ?_⟩
    have h4 : Real.sin (Real.arccos (-(2 * p 1))) = 2 * p 0 := by
      rw [Real.sin_arccos, show 1 - (-(2 * p 1)) ^ 2 = (2 * p 0) ^ 2 by linarith,
        Real.sqrt_sq (by linarith)]
    ext i
    simp only [capPoint, mul_div_cancel₀ _ hπ.ne', h4, Real.cos_arccos h3.1 h3.2]
    fin_cases i
    · show 1 / 2 * (2 * p 0) = p 0
      ring
    · show -(1 / 2 * -(2 * p 1)) = p 1
      ring
    · show 1 / 4 * -(2 * p 1) = p 2
      linarith

variable {o : Manifold.Orientation (𝓡∂ 2) F} {f : ℝ → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A tangle beside a trivial arc does not meet its room. -/
theorem disjoint_capRoom {T : Set (F × ℝ)} (hf : Skein.IsHeightChange f)
    (hd : Disjoint (Prod.map ψ f '' Skein.standardHalfBall) T)
    (hn : Skein.NoEndBetween (𝓡∂ 2) T (ψ 0) (Prod.map ψ f '' Skein.lowerEnd)
      (Prod.map ψ f '' Skein.upperEnd)) :
    Disjoint T (capRoom ψ (Icc (f (-1 / 4)) (f (5 / 4)))) := by
  have hm : StrictMono f := strictMono_of_deriv_pos hf.2
  refine disjoint_left.2 fun p hp hpr => ?_
  obtain ⟨hp1 | hp1, hp2⟩ := hpr
  · obtain ⟨x, hx, e⟩ := hp1
    obtain ⟨h, hh, e'⟩ := intermediate_value_Icc (by norm_num) hf.1.continuous.continuousOn hp2
    exact hd.notMem_of_mem_right hp ⟨(x, h), ⟨hx, by constructor <;> linarith [hh.1, hh.2]⟩,
      Prod.ext e e'⟩
  · refine hn p hp (connectedComponentIn_subset _ _ hp1) (connectedComponentIn_eq hp1).symm
      (Prod.map ψ f (Skein.HalfPlaneBoundary.bpt 1, (-1 / 4 : ℝ))) (mem_image_of_mem _ ?_)
      (Prod.map ψ f (Skein.HalfPlaneBoundary.bpt (-1), (5 / 4 : ℝ))) (mem_image_of_mem _ ?_) hp2
    · exact ⟨Skein.HalfPlaneBoundary.bpt_val_zero 1, Skein.HalfPlaneBoundary.bpt_val_one 1,
        by norm_num [abs_le]⟩
    · exact ⟨Skein.HalfPlaneBoundary.bpt_val_zero (-1), Skein.HalfPlaneBoundary.bpt_val_one (-1),
        by norm_num [abs_le]⟩

/-- The points and the ends of a tangle with a trivial arc. -/
theorem ofParam_append_returnArc {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (hψ : Skein.IsOrientedHalfDisc o ψ)
    (h : IsCapArc J (fun t => t * (1 - t)) (fun t => 2 * t - 1)
      fun p => f (1 + (0 - 1) * p.1 + 1 / 4 * p.2))
    (hp : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hd : Disjoint (Skein.bandSystemSet c a) (capRoom ψ J)) (σ : Fin m → Bool → ℤˣ) (μ ν : ℤˣ) :
    (Skein.StatedTangle.ofParam (h.isTangleParam_append hψ hp hd)
      (Fin.append σ fun _ b => bif b then ν else μ)).1 =
      (Skein.bandSystemSet c a ∪ Prod.map ψ f '' Skein.returnArc,
        Skein.addEnds (Skein.bandEnds a σ) (Prod.map ψ f '' Skein.upperEnd)
          (Prod.map ψ f '' Skein.lowerEnd) μ ν) := by
  refine Prod.ext ?_ (funext fun l => ?_)
  · exact (Skein.TangleStack.bandSystemSet_append _ _ _ _).trans
      (congrArg _ (Skein.bandSystemSet_returnBand ψ f))
  · refine (Skein.TangleStack.bandEnds_append _ _ _ _ l).trans ((congrArg _
      (congrFun (Skein.bandEnds_returnBand ψ f μ ν) l)).trans ?_)
    simp only [Skein.addEnds, empty_union, union_assoc]

section Append

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {b : ℝ × ℝ → F × ℝ}
  (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hg : ∀ j, IsGood (a j))
  (h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F)
    (Fin.append c fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ)) (Fin.append a fun _ : Fin 1 => b))
  (hg' : ∀ j, IsGood (Fin.append a (fun _ : Fin 1 => b) j)) (σ : Fin m → Bool → ℤˣ)

/-- The framed points of the core of a tangle with one more rectangle. -/
theorem support_squashedCore_append (σ' : Fin (m + 1) → Bool → ℤˣ) :
    (squashedCore h' hg' σ').support = (squashedCore h hg σ).support ∪
      (fun t => crossFrame 1 fun s => (Prod.map id (squash 1) ∘ b) (t, s)) '' Icc 0 1 := by
  have hc : ∀ (i : Fin n) t, crossFrame 1 (fun s => (Prod.map id (squash 1) ∘
      Fin.append c (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → F × ℝ)) (Fin.castAdd 0 i)) (t, s)) =
      crossFrame 1 fun s => (Prod.map id (squash 1) ∘ c i) (t, s) := fun i t => by
    rw [Fin.append_left]
  have ha : ∀ (i : Fin m) t, crossFrame 1 (fun s => (Prod.map id (squash 1) ∘
      Fin.append a (fun _ : Fin 1 => b) (Fin.castAdd 1 i)) (t, s)) =
      crossFrame 1 fun s => (Prod.map id (squash 1) ∘ a i) (t, s) := fun i t => by
    rw [Fin.append_left]
  have hb : ∀ (i : Fin 1) t, crossFrame 1 (fun s => (Prod.map id (squash 1) ∘
      Fin.append a (fun _ : Fin 1 => b) (Fin.natAdd m i)) (t, s)) =
      crossFrame 1 fun s => (Prod.map id (squash 1) ∘ b) (t, s) := fun i t => by
    rw [Fin.append_right]
  ext z
  constructor
  · rintro (hz | hz) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    · obtain ⟨t, rfl⟩ := hi
      induction i using Fin.addCases with
      | left i => exact .inl (.inl (mem_iUnion.2 ⟨i, t, (hc i t).symm⟩))
      | right i => exact i.elim0
    · obtain ⟨t, ht, rfl⟩ := hi
      induction i using Fin.addCases with
      | left i => exact .inl (.inr (mem_iUnion.2 ⟨i, t, ht, (ha i t).symm⟩))
      | right i => exact .inr ⟨t, ht, (hb i t).symm⟩
  · rintro ((hz | hz) | ⟨t, ht, rfl⟩)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      exact .inl (mem_iUnion.2 ⟨_, t, hc i t⟩)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz
      exact .inr (mem_iUnion.2 ⟨_, t, ht, ha i t⟩)
    · exact .inr (mem_iUnion.2 ⟨_, t, ht, hb 0 t⟩)

/-- The signed ends of the core of a tangle with one more rectangle. -/
theorem statedEnds_squashedCore_append (τ : Fin 1 → Bool → ℤˣ) :
    (squashedCore h' hg' (Fin.append σ τ)).statedEnds = (squashedCore h hg σ).statedEnds ∪
      range fun d => (Prod.map id (squash 1) (b (endTime d, 0)), τ 0 d) := by
  have ha : ∀ (i : Fin m) d, (Prod.map id (squash 1) (Fin.append a (fun _ : Fin 1 => b)
      (Fin.castAdd 1 i) (endTime d, 0)), Fin.append σ τ (Fin.castAdd 1 i) d) =
      (Prod.map id (squash 1) (a i (endTime d, 0)), σ i d) := fun i d => by
    rw [Fin.append_left, Fin.append_left]
  have hb : ∀ (i : Fin 1) d, (Prod.map id (squash 1) (Fin.append a (fun _ : Fin 1 => b)
      (Fin.natAdd m i) (endTime d, 0)), Fin.append σ τ (Fin.natAdd m i) d) =
      (Prod.map id (squash 1) (b (endTime d, 0)), τ i d) := fun i d => by
    rw [Fin.append_right, Fin.append_right]
  ext q
  constructor
  · rintro ⟨⟨i, d⟩, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨(i, d), (ha i d).symm⟩
    | right i => exact .inr ⟨d, (Subsingleton.elim i 0) ▸ (hb i d).symm⟩
  · rintro (⟨⟨i, d⟩, rfl⟩ | ⟨d, rfl⟩)
    exacts [⟨(Fin.castAdd 1 i, d), ha i d⟩, ⟨(Fin.natAdd m 0, d), hb 0 d⟩]

end Append

/-- Heights in the unit interval are taken back to the line. -/
theorem contDiff_logit {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (h01 : ∀ p, H p ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun p => Real.log (H p / (1 - H p)) :=
  (hH.div (contDiff_const.sub hH) fun p => (sub_pos.2 (h01 p).2).ne').log
    fun p => (div_pos (h01 p).1 (sub_pos.2 (h01 p).2)).ne'

/-- They increase across a band as before. -/
theorem fderiv_logit_pos {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (h01 : ∀ p, H p ∈ Ioo (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : 0 < fderiv ℝ H p (0, 1)) :
    0 < fderiv ℝ (fun p => Real.log (H p / (1 - H p))) p (0, 1) := by
  set Z : ℝ × ℝ → ℝ := fun p => Real.log (H p / (1 - H p)) with hZ
  have h1 := (hasDerivAt_height (contDiff_logit hH h01) p.1 p.2)
  have h2 : HasDerivAt (squash 1) (deriv (squash 1) (Z p)) (Z p) :=
    ((contDiff_squash.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      (Z p)).hasDerivAt
  have h3 := h2.comp p.2 h1
  have e : (squash 1 ∘ fun s => Z (p.1, s)) = fun s => H (p.1, s) :=
    funext fun s => squash_one_log_div (h01 _)
  rw [e] at h3
  rw [← h3.unique (hasDerivAt_height hH p.1 p.2)] at hp
  exact (mul_pos_iff_of_pos_left (deriv_squash_pos 1 _)).1 hp

/-- **A union with a trivial arc comes from a cap.** -/
theorem exists_isCapExtension [T2Space F] {μ ν : ℤˣ}
    {T T' : Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ}
    (h : Skein.StatedTangle.IsTrivialArcUnion o μ ν T T') :
    ∃ β α : Canon.Skein.StatedTangle F, Represents β T ∧ Represents α T' ∧
      IsCapExtension o.toOther μ ν β α := by
  obtain ⟨ψ, f, hψ, hf, hdis, hno, hT', hE'⟩ := h
  have hχ := isPositiveHalfPlaneChart_comp_halfDiscCompress hψ
  obtain ⟨n, m, c, a, σ, hca, hB, he⟩ := T.2
  obtain ⟨A, hA, hAp, hA0, -, hAg⟩ := exists_push_disjoint hca
    (isClosed_capRoom hψ.1.continuous isClosed_Icc) (hB ▸ disjoint_capRoom hf hdis hno)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the heights of the column
  have hsq : StrictMono (squash 1) := strictMono_of_deriv_pos (deriv_squash_pos 1)
  have hl := squash_one_mem (f (-1 / 4))
  have hu := squash_one_mem (f (5 / 4))
  have hlu : squash 1 (f (-1 / 4)) < squash 1 (f (5 / 4)) :=
    hsq (strictMono_of_deriv_pos hf.2 (by norm_num))
  obtain ⟨c₀, ρ, hlo, hup⟩ : ∃ c₀ ρ : ℝ, squash 1 (f (-1 / 4)) = c₀ - ρ ∧
      squash 1 (f (5 / 4)) = c₀ + ρ :=
    ⟨(squash 1 (f (-1 / 4)) + squash 1 (f (5 / 4))) / 2,
      (squash 1 (f (5 / 4)) - squash 1 (f (-1 / 4))) / 2, by ring, by ring⟩
  rw [hlo, hup] at hlu
  rw [hlo] at hl
  rw [hup] at hu
  have hρ : 0 < ρ := by linarith
  -- the heights of the cap
  set H : ℝ × ℝ → ℝ := fun p =>
    c₀ + ρ * (1 / 4 * Real.cos (Real.pi * p.1) + Real.arctan (8 * p.2) / 8) with hH
  have hq : ∀ s : ℝ, |Real.arctan (8 * s) / 8| < 1 / 4 := fun s => by
    have h1 := Real.arctan_lt_pi_div_two (8 * s)
    have h2 := Real.neg_pi_div_two_lt_arctan (8 * s)
    rw [abs_lt]
    constructor <;> linarith [Real.pi_le_four]
  have hHm : ∀ p, c₀ - ρ < H p ∧ H p < c₀ + ρ := fun p => by
    have h1 := abs_le.1 (Real.abs_cos_le_one (Real.pi * p.1))
    have h2 := abs_lt.1 (hq p.2)
    constructor <;> simp only [hH] <;> nlinarith
  have h01 : ∀ p, H p ∈ Ioo (0 : ℝ) 1 := fun p =>
    ⟨hl.1.trans (hHm p).1, (hHm p).2.trans hu.2⟩
  have hHs : ContDiff ℝ ∞ H := by
    have := Real.contDiff_arctan (n := ∞)
    fun_prop
  have hHd : ∀ t s : ℝ, HasDerivAt (fun s => H (t, s)) (ρ * (1 / (1 + (8 * s) ^ 2))) s :=
    fun t s => by
      have h1 : HasDerivAt (fun s : ℝ => 8 * s) 8 s :=
        ((hasDerivAt_id' s).const_mul 8).congr_deriv (mul_one _)
      have h2 := (((h1.arctan.div_const 8).const_add (1 / 4 * Real.cos (Real.pi * t))).const_mul
        ρ).const_add c₀
      exact h2.congr_deriv (by ring)
  set Z : ℝ × ℝ → ℝ := fun p => Real.log (H p / (1 - H p)) with hZ
  have hZH : ∀ p, squash 1 (Z p) = H p := fun p => squash_one_log_div (h01 p)
  have h₁ : IsCapArc (Icc (f (-1 / 4)) (f (5 / 4))) (fun t => 1 / 2 * Real.sin (Real.pi * t))
      (fun t => -(1 / 2 * Real.cos (Real.pi * t))) Z := by
    refine isCapArc_halfCircle one_half_pos (contDiff_logit hHs h01) (fun p _ => ⟨?_, ?_⟩)
      (fun p _ => fderiv_logit_pos hHs h01 (fderiv_height_pos hHs (hHd p.1 p.2) (by positivity)))
      fun s _ s' _ => hsq.lt_iff_lt.1 ?_
    · rw [← hsq.le_iff_le, hlo, hZH]
      exact (hHm p).1.le
    · rw [← hsq.le_iff_le, hup, hZH]
      exact (hHm p).2.le
    · rw [hZH, hZH]
      have h1 := abs_lt.1 (hq s)
      have h2 := abs_lt.1 (hq s')
      simp only [hH, mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
      nlinarith
  set b : ℝ × ℝ → F × ℝ := capBand (ψ ∘ Skein.halfDiscCompress)
    (fun t => 1 / 2 * Real.sin (Real.pi * t)) (fun t => -(1 / 2 * Real.cos (Real.pi * t))) Z with hb
  have hg : ∀ j, IsGood (Fin.append (A 1) (fun _ : Fin 1 => b) j) :=
    fun j => by
      induction j using Fin.addCases with
      | left j => exact (Fin.append_left _ _ _).symm ▸ hAg j
      | right j => exact (Fin.append_right _ _ _).symm ▸ h₁.isGood hχ
  have iso₁ : T.IsotopicB (Skein.StatedTangle.ofParam (hAp 1 i1).1 σ) :=
    ⟨n, m, fun _ => c, A, σ, hA, fun u hu => (hAp u hu).1, by
      rw [hA0]
      exact Prod.ext hB he, rfl⟩
  have iso₂ := (isCapArc_returnArc hf).isotopicB h₁ hψ (convex_Icc _ _) hA
    (fun u hu => (hAp u hu).1) (fun u hu => (hAp u hu).2) σ (fun _ b => bif b then ν else μ) i0 i1
  have e₀ : Skein.StatedTangle.ofParam ((isCapArc_returnArc hf).isTangleParam_append hψ
      (hAp 0 i0).1 (hAp 0 i0).2) (Fin.append σ fun _ b => bif b then ν else μ) = T' := by
    refine Subtype.ext ((ofParam_append_returnArc hψ (isCapArc_returnArc hf) (hAp 0 i0).1
      (hAp 0 i0).2 σ μ ν).trans ?_)
    rw [hA0, ← hB, ← he]
    exact (Prod.ext hT' hE').symm
  rw [e₀] at iso₂
  have key : ∀ z ∈ (squashedCore (hAp 1 i1).1 hAg σ).support, z.proj.2 ∈ Ioo (c₀ - ρ) (c₀ + ρ) →
      z.proj.1 ∉ ψ '' Skein.standardHalfDisc ∪
        connectedComponentIn ((𝓡∂ 2).boundary F) (ψ 0) := fun z hz hh hq => by
    obtain ⟨y, hy, e⟩ := exists_of_mem_support_squashedCore _ _ _ hz
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine (hAp 1 i1).2.notMem_of_mem_left hy ⟨e1.symm ▸ hq, hsq.le_iff_le.1 ?_, hsq.le_iff_le.1 ?_⟩
    · exact hlo.trans_le (hh.1.le.trans_eq e2.symm)
    · exact (e2.trans_le hh.2.le).trans_eq hup.symm
  have hcap : ∀ t, crossFrame 1 (fun s => (Prod.map id (squash 1) ∘ b) (t, s)) =
      (⟨column ((ψ ∘ Skein.halfDiscCompress) ∘ halfPlanePoint) c₀ ρ (capPoint t),
        ((0 : EuclideanSpace ℝ (Fin 2)), ρ)⟩ : FramedPoint F) := fun t => by
    have hf : ∀ s, (Prod.map id (squash 1) ∘ b) (t, s) = ((b (t, 0)).1, H (t, s)) := fun s =>
      Prod.ext rfl (hZH (t, s))
    refine Canon.Skein.framedPoint_ext ((hf 0).trans (Prod.ext rfl ?_)) ?_
    · show c₀ + ρ * (1 / 4 * Real.cos (Real.pi * t) + Real.arctan (8 * 0) / 8) =
        c₀ + ρ * (1 / 4 * Real.cos (Real.pi * t))
      simp
    · refine (vector_crossFrame_of_vertical (d := ρ) (.of_forall hf) ?_ 1).trans ?_
      · simpa using hHd t 0
      · rw [one_mul]
        rfl
  refine ⟨squashedCore (hAp 1 i1).1 hAg σ,
    squashedCore (h₁.isTangleParam_append hψ (hAp 1 i1).1 (hAp 1 i1).2) hg
      (Fin.append σ fun _ b => bif b then ν else μ),
    (represents_squashedCore _ _ _).congr (Quot.sound iso₁).symm,
    (represents_squashedCore _ _ _).congr (Quot.sound iso₂).symm,
    ψ ∘ Skein.halfDiscCompress, c₀, ρ, hχ, ⟨hρ, hl.1.le, hu.2.le, ?_⟩, ?_, ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, ez⟩
    have hp2 := abs_lt.1 (hp.2 2)
    refine key z hz (ez ▸ ?_) (ez ▸ .inl ⟨_, Skein.halfDiscCompress_mem_standardHalfDisc _, rfl⟩)
    show c₀ + ρ * p 2 ∈ Ioo (c₀ - ρ) (c₀ + ρ)
    constructor <;> nlinarith
  · intro z hz he hh
    refine key z hz hh (.inr ?_)
    rw [halfPlanePoint_zero, halfDiscCompress_zero] at he
    exact he
  · rw [support_squashedCore_append (hAp 1 i1).1 hAg _ hg σ, columnPiece, ← image_capPoint,
      image_image]
    exact congrArg _ (image_congr fun t _ => hcap t)
  · rw [statedEnds_squashedCore_append (hAp 1 i1).1 hAg _ hg σ, columnEnds, image_pair,
      Bool.range_eq, ← capPoint_zero, ← capPoint_one]
    have hends : ∀ t, Prod.map id (squash 1) (b (t, 0)) =
        column ((ψ ∘ Skein.halfDiscCompress) ∘ halfPlanePoint) c₀ ρ (capPoint t) := fun t =>
      congrArg Bundle.TotalSpace.proj (hcap t)
    exact congrArg _ (congrArg₂ (fun p q => {(p, μ), (q, ν)}) (hends 0) (hends 1))

end Published3.Links.Tangles
