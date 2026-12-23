/-
A non-separating circle in a compact surface of positive genus.
-/
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeHandle
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.TopManifold.Boundary

/-!
# A non-separating circle in a surface of positive genus

The circle round a hole does not separate the standard surface, for each sheet stays connected
without it and the two sheets meet on the outer seam.  Removing small discs off the circle keeps
this, so every surface of type `(g, n, 0)` with `g ≥ 1` has such a circle in its interior.

## Main results

* `Surface.isConnected_compl_range_holeLoop`
* `Surface.IsOfType.exists_isEmbedding_isConnected_compl`
-/

open Set Function Topology Metric

noncomputable section

namespace Surface

open StandardModel in
/-- The holed disc without the boundary circle of one hole is connected. -/
theorem isConnected_region_diff_hole (g : ℕ) (i : Fin g) :
    IsConnected {w : ℂ | 0 ≤ profile g w.re w.im ∧ 0 < hole g i w.re w.im} := by
  set R := {w : ℂ | 0 ≤ profile g w.re w.im ∧ 0 < hole g i w.re w.im}
  have hsphere : sphere (0 : ℂ) 1 ⊆ R := by
    intro w hw
    have h1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h2 := Complex.sq_norm w
      rw [mem_sphere_zero_iff_norm.1 hw, Complex.normSq_apply] at h2
      linarith
    have h3 : ∀ j, 0 < hole g j w.re w.im := fun j => lt_of_not_ge fun hj => by
      linarith [disc_pos_of_hole_nonpos hj]
    exact ⟨profile_nonneg_iff.2 ⟨by linarith, fun j => (h3 j).le⟩, h3 i⟩
  have hS : IsPathConnected (sphere (0 : ℂ) 1) :=
    isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 zero_le_one
  refine ⟨⟨1, hsphere (by simp)⟩, isPreconnected_of_forall 1 fun w hw => ?_⟩
  obtain ⟨hu, hholes⟩ := profile_nonneg_iff.1 hw.1
  -- the vertical segment from `w` up or down to the circle
  obtain ⟨ε, hε, hεy⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * w.im := by
    rcases le_total 0 w.im with h | h
    · exact ⟨1, one_pow 2, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  set s := Real.sqrt (1 - w.re ^ 2)
  have hx : 0 ≤ 1 - w.re ^ 2 := by nlinarith [sq_nonneg w.im]
  have hs : s ^ 2 = 1 - w.re ^ 2 := Real.sq_sqrt hx
  have hy : (ε * w.im) ^ 2 = w.im ^ 2 := by rw [mul_pow, hε, one_mul]
  have hys : ε * w.im ≤ s := Real.le_sqrt_of_sq_le (by rw [hy]; linarith)
  set L := (fun u : ℝ => (⟨w.re, ε * u⟩ : ℂ)) '' Icc (ε * w.im) s
  have hL : IsPreconnected L := isPreconnected_Icc.image _
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).continuousOn
  have hLR : L ⊆ R := by
    rintro _ ⟨u, hu', rfl⟩
    have h1 : w.im ^ 2 ≤ u ^ 2 := hy ▸ pow_le_pow_left₀ hεy hu'.1 2
    have h2 : u ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (hεy.trans hu'.1) hu'.2 2
    have h3 : (ε * u) ^ 2 = u ^ 2 := by rw [mul_pow, hε, one_mul]
    have h4 : ∀ j, hole g j w.re w.im ≤ hole g j w.re (ε * u) := fun j => by
      unfold hole
      linarith
    exact ⟨profile_nonneg_iff.2 ⟨by linarith, fun j => (hholes j).trans (h4 j)⟩,
      hw.2.trans_le (h4 i)⟩
  have htop : (⟨w.re, ε * s⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply, Real.sqrt_eq_one]
    change w.re * w.re + ε * s * (ε * s) = 1
    linear_combination (ε ^ 2) * hs + (1 - w.re ^ 2) * hε
  refine ⟨sphere (0 : ℂ) 1 ∪ L, union_subset hsphere hLR, .inl (by simp),
    .inr ⟨ε * w.im, left_mem_Icc.2 hys, ?_⟩,
    IsPreconnected.union (⟨w.re, ε * s⟩ : ℂ) htop ⟨s, right_mem_Icc.2 hys, rfl⟩
      hS.isConnected.isPreconnected hL⟩
  refine Complex.ext rfl ?_
  show ε * (ε * w.im) = w.im
  rw [← mul_assoc, ← sq, hε, one_mul]

/-- The circle round a hole is the part of the standard surface over the hole's edge. -/
theorem range_holeLoop (g : ℕ) (i : Fin g) :
    range (holeLoop g i) = {q : standard g | StandardModel.hole g i
      ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1) = 0} := by
  have hr := holeRadius_pos i
  ext q
  simp only [StandardModel.hole, mem_range, mem_ofPred_eq]
  change _ ↔ ((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g i) ^ 2 +
    (q : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - holeRadius g ^ 2 = 0
  constructor
  · rintro ⟨z, rfl⟩
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    show (holeCentre g i + holeRadius g * (z : ℂ).re - holeCentre g i) ^ 2 +
      (holeRadius g * (z : ℂ).im) ^ 2 - holeRadius g ^ 2 = 0
    linear_combination holeRadius g ^ 2 * hz
  · intro h
    set v : ℂ := ⟨((q : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g i) / holeRadius g,
      (q : EuclideanSpace ℝ (Fin 3)) 1 / holeRadius g⟩ with hvdef
    have hv : ‖v‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg v), Complex.sq_norm, Complex.normSq_apply,
        Real.sqrt_eq_one, hvdef]
      field_simp
      linarith
    have hz : (q : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
      have h2 := q.2
      rw [mem_standard_iff, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero] at h2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    refine ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, Subtype.ext ?_⟩
    ext k
    fin_cases k
    · show holeCentre g i + holeRadius g * v.re = (q : EuclideanSpace ℝ (Fin 3)) 0
      rw [hvdef]
      field_simp
      ring
    · show holeRadius g * v.im = (q : EuclideanSpace ℝ (Fin 3)) 1
      rw [hvdef]
      field_simp
    · exact hz.symm

/-- **The circle round a hole does not separate** the standard surface. -/
theorem isConnected_compl_range_holeLoop (g : ℕ) (i : Fin g) :
    IsConnected (range (holeLoop g i))ᶜ := by
  set R := {w : ℂ | 0 ≤ StandardModel.profile g w.re w.im ∧
    0 < StandardModel.hole g i w.re w.im}
  have hR := isConnected_region_diff_hole g i
  have h1 : (1 : ℂ) ∈ R := by
    refine ⟨?_, lt_of_not_ge fun h => ?_⟩
    · rw [StandardModel.profile_eq]
      simp
    · have := StandardModel.disc_pos_of_hole_nonpos h
      simp at this
  have h0 : StandardModel.profile g 1 0 = 0 := by
    rw [StandardModel.profile_eq]
    simp
  have himage : Subtype.val '' ((range (holeLoop g i))ᶜ : Set (standard g)) =
      StandardModel.sheet g 1 '' R ∪ StandardModel.sheet g (-1) '' R := by
    ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_compl_iff, range_holeLoop] at hq
      have hmem : (q : EuclideanSpace ℝ (Fin 3)) ∈ StandardModel.carrier g := q.2
      have hp : StandardModel.profile g ((q : EuclideanSpace ℝ (Fin 3)) 0)
          ((q : EuclideanSpace ℝ (Fin 3)) 1) = (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := hmem.symm
      have hpos := (StandardModel.profile_nonneg_iff.1 (hp ▸ sq_nonneg _)).2 i
      rw [StandardModel.carrier_eq_union] at hmem
      rcases hmem with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
      all_goals
        have hw0 : (q : EuclideanSpace ℝ (Fin 3)) 0 = w.re := by
          rw [← e]; simp [StandardModel.sheet]
        have hw1 : (q : EuclideanSpace ℝ (Fin 3)) 1 = w.im := by
          rw [← e]; simp [StandardModel.sheet]
        have hwR : w ∈ R := ⟨hw, hw0 ▸ hw1 ▸ lt_of_le_of_ne hpos (Ne.symm hq)⟩
      · exact .inl ⟨w, hwR, e⟩
      · exact .inr ⟨w, hwR, e⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      all_goals
        refine ⟨⟨_, StandardModel.sheet_mem_carrier (by norm_num) hw.1⟩, ?_, rfl⟩
        rw [mem_compl_iff, range_holeLoop]
        intro h
        simp only [mem_ofPred_eq, StandardModel.sheet] at h
        exact hw.2.ne' (by simpa using h)
  have hconn : IsConnected (Subtype.val '' ((range (holeLoop g i))ᶜ : Set (standard g))) := by
    rw [himage]
    refine (hR.image _ (StandardModel.continuous_sheet g 1).continuousOn).union
      ⟨StandardModel.sheet g 1 1, mem_image_of_mem _ h1, 1, h1, ?_⟩
      (hR.image _ (StandardModel.continuous_sheet g (-1)).continuousOn)
    simp [StandardModel.sheet, h0]
  exact ⟨hconn.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 hconn.isPreconnected⟩

/-- **A non-separating circle.**  A surface of type `(g, n, 0)` with `g ≥ 1` has an embedded
circle off its boundary with connected complement. -/
theorem IsOfType.exists_isEmbedding_isConnected_compl {T : Type*} [TopologicalSpace T] {g n : ℕ}
    (hT : IsOfType T g n 0) (hg : 1 ≤ g) :
    ∃ c : C(Circle, T), IsEmbedding c ∧ Disjoint (range c) (TopManifold.boundary 2 T) ∧
      IsConnected (range c)ᶜ := by
  set i : Fin g := ⟨0, hg⟩
  set O : Set (standard g) := (range (holeLoop g i))ᶜ
  have hO : IsOpen O := (isCompact_range (holeLoop g i).continuous).isClosed.isOpen_compl
  have hOc : IsConnected O := isConnected_compl_range_holeLoop g i
  obtain ⟨x, hx⟩ := hOc.nonempty
  have hplanar : ∀ q : standard g, IsPlanarAt q := StandardModel.exists_chart g
  obtain ⟨D, hD, hDd, hDO⟩ := exists_discs_range_subset hO hx (hplanar x) n
  have : ConnectedSpace O := isConnected_iff_connectedSpace.1 hOc
  let D' : Fin n → EuclideanSpace ℝ (Fin 2) → O := fun j v => ⟨D j v, hDO j (mem_range_self v)⟩
  have hval : IsOpenEmbedding (Subtype.val : O → standard g) := hO.isOpenEmbedding_subtypeVal
  have hD' : ∀ j, IsOpenEmbedding (D' j) := fun j => (IsOpenEmbedding.of_comp_iff _ hval).1 (hD j)
  have hDd' : Pairwise fun a b => Disjoint (D' a '' closedBall 0 1) (D' b '' closedBall 0 1) := by
    intro a b hab
    rw [← disjoint_image_iff hval.injective, image_image, image_image]
    exact hDd hab
  -- the model
  set X : Set (standard g) := ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set _))ᶜ
  have hX : IsOfType X g n 0 :=
    ⟨D, ∅, hD, hDd, fun j => by simp, rfl, ⟨Homeomorph.refl _⟩⟩
  have hcX : ∀ z, holeLoop g i z ∈ X := fun z => by
    simp only [X, Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, not_exists]
    rintro j ⟨v, -, hv⟩
    exact hDO j (mem_range_self v) ⟨z, hv.symm⟩
  let c : C(Circle, X) := ⟨fun z => ⟨holeLoop g i z, hcX z⟩,
    (holeLoop g i).continuous.subtype_mk _⟩
  have hc : IsEmbedding c := (isEmbedding_holeLoop g i).codRestrict X hcX
  have hcd : Disjoint (range c) (TopManifold.boundary 2 X) := by
    rw [hX.topManifold_boundary_eq_setOf_not_isPlanarAt, disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    obtain ⟨j, v, -, hv⟩ := mem_iUnion.1 ((not_isPlanarAt_compl_discs_iff D _ hplanar
      (fun j => (hD j).continuous) (Finset.finite_toSet _) (c z)).1 hz)
    exact hDO j (mem_range_self v) ⟨z, hv.symm⟩
  have hcc : IsConnected (range c)ᶜ := by
    have h := (isConnected_compl_discs D' hD' hDd').image
      Subtype.val continuous_subtype_val.continuousOn
    have e : Subtype.val '' ((range c)ᶜ : Set X) =
        Subtype.val '' ((⋃ j, D' j '' ball 0 1)ᶜ : Set O) := by
      ext q
      simp only [mem_image, mem_compl_iff, mem_iUnion, mem_range]
      constructor
      · rintro ⟨a, hn, rfl⟩
        refine ⟨⟨a.1, fun ⟨z, hz⟩ => hn ⟨z, Subtype.ext hz⟩⟩, ?_, rfl⟩
        rintro ⟨j, v, hv, hva⟩
        exact a.2 (Or.inl (mem_iUnion.2 ⟨j, v, hv, congrArg Subtype.val hva⟩))
      · rintro ⟨a, hn, rfl⟩
        refine ⟨⟨a.1, ?_⟩, ?_, rfl⟩
        rotate_left
        · rintro ⟨z, hz⟩
          exact a.2 ⟨z, congrArg Subtype.val hz⟩
        simp only [X, Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, not_exists]
        rintro j ⟨v, hv, hva⟩
        exact hn ⟨j, v, hv, Subtype.ext hva⟩
    rw [← e] at h
    exact ⟨h.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 h.isPreconnected⟩
  -- transport
  obtain ⟨f⟩ := nonempty_homeomorph_of_isOfType hX hT
  refine ⟨(f : C(X, T)).comp c, f.isEmbedding.comp hc, ?_, ?_⟩
  · rw [show range ((f : C(X, T)).comp c) = f '' range c by rw [← range_comp]; rfl,
      ← TopManifold.image_boundary f, disjoint_image_iff f.injective]
    exact hcd
  · rw [show range ((f : C(X, T)).comp c) = f '' range c by rw [← range_comp]; rfl,
      ← image_compl_eq f.bijective]
    exact hcc.image f f.continuous.continuousOn

end Surface
