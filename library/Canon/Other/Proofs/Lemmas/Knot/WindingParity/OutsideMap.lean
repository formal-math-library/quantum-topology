import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.WindingParity.EndColour

/-!
# The parity of the winding outside a disc

A map of the plane that keeps its orientation and the far points and carries the shadow of one
link outside a disc forward onto that of another keeps the parities of the windings there: their
difference is the same across each strand outside and is even far out. So it keeps the parities on
the left, and with them the colours of the ends there. In particular the colours of ends outside
a disc depend on the picture outside only.

## Main definitions

* `Canon.Link.OutsideMap`: such a map.

## Main results

* `Canon.Link.OutsideMap.windingOdd_planeMap`: the parity is kept outside;
* `Canon.Link.OutsideMap.endColour_spaceMap`: colours of ends are kept outside;
* `Canon.Link.AgreesOn.endColour_eq`: links that agree outside a disc have them the same.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

/-- The outside of a round disc is open. -/
private lemma isOpen_compl_roundDisc (c : ℝ × ℝ) (r : ℝ) : IsOpen (roundDisc c r)ᶜ :=
  (isClosed_le (by fun_prop) continuous_const).isOpen_compl

/-- The outside of a round disc is connected. -/
lemma isPreconnected_compl_roundDisc (c : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (roundDisc c r)ᶜ := by
  have h : (roundDisc c r)ᶜ =
      (fun x : ℝ × ℝ => (c.1 + x.1 * Real.cos x.2, c.2 + x.1 * Real.sin x.2))
      '' (Ioi r ×ˢ univ) := by
    ext q
    simp only [mem_compl_iff, roundDisc, mem_ofPred_eq, not_le, mem_image, mem_prod, mem_Ioi,
      mem_univ, and_true]
    constructor
    · intro hq
      let z : ℂ := ⟨q.1 - c.1, q.2 - c.2⟩
      refine ⟨(‖z‖, Complex.arg z), ?_, ?_⟩
      · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg z) ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [z]
        linarith
      · simp [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, z]
    · rintro ⟨⟨a, θ⟩, ha, rfl⟩
      simp only at ha ⊢
      have e : (c.1 + a * Real.cos θ - c.1) ^ 2 + (c.2 + a * Real.sin θ - c.2) ^ 2 = a ^ 2 := by
        linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [e]
      exact pow_lt_pow_left₀ ha hr two_ne_zero
  rw [h]
  exact ((convex_Ioi r).prod convex_univ).isPreconnected.image _ (by fun_prop)

/-- Near a point of a link only nearby parameters of its component lie. -/
private lemma eventually_mem_of_curve_eq (K : Link) (j : Fin K.numComponents) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x in 𝓝 (K.curve j t), ∀ l u, K.curve l u = x →
      ∃ k : ℤ, K.curve j (u + k) = x ∧ |u + k - t| < ε := by
  let U : Fin K.numComponents → Set ℝ := fun l => {u | l = j ∧ ∃ k : ℤ, |u + k - t| < ε}
  have hU : ∀ l, IsOpen (U l) := fun l => by
    by_cases h : l = j
    · have : U l = ⋃ k : ℤ, (fun u : ℝ => |u + k - t|) ⁻¹' Iio ε := by
        ext u; simp [U, h]
      rw [this]
      exact isOpen_iUnion fun k => isOpen_Iio.preimage (by fun_prop)
    · rw [show U l = ∅ by ext u; simp [U, h]]
      exact isOpen_empty
  have hK : IsClosed (⋃ l, K.curve l '' (Icc (0 : ℝ) 1 \ U l)) :=
    isClosed_iUnion_of_finite fun l =>
      ((isCompact_Icc.diff (hU l)).image (K.smooth l).continuous).isClosed
  have hnot : K.curve j t ∉ ⋃ l, K.curve l '' (Icc (0 : ℝ) 1 \ U l) := by
    simp only [mem_iUnion, not_exists]
    rintro l ⟨u, ⟨-, hu⟩, he⟩
    obtain ⟨rfl, k, rfl⟩ := K.eq_imp j l t u he.symm
    exact hu ⟨rfl, -k, by simp [hε]⟩
  filter_upwards [hK.isOpen_compl.mem_nhds hnot] with x hx l u hu
  have hfr : Int.fract u ∈ U l := by
    by_contra h
    refine hx (mem_iUnion.2 ⟨l, Int.fract u,
      ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, h⟩, ?_⟩)
    rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, K.curve_add_int, hu]
  obtain ⟨rfl, k, hk⟩ := hfr
  refine ⟨k - ⌊u⌋, ?_, ?_⟩
  · rw [K.curve_add_int, hu]
  · push_cast
    rwa [show u + (k - ⌊u⌋ : ℝ) - t = Int.fract u + k - t by rw [Int.fract]; ring]

namespace Link

/-- A map of space over one of the plane that keeps its orientation and the points far out and
carries the first link outside the open disc forward onto the second. -/
structure OutsideMap (L L' : Link) (c : ℝ × ℝ) (r : ℝ) where
  /-- The map of space. -/
  spaceMap : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)
  /-- The map of the plane. -/
  planeMap : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  spaceMap_shadow : ∀ x, (spaceMap x 0, spaceMap x 1) = planeMap (x 0, x 1)
  spaceMap_mem_image_iff : ∀ {x}, (x 0, x 1) ∉ openRoundDisc c r →
    (spaceMap x ∈ L'.image ↔ x ∈ L.image)
  differentiable_planeMap : Differentiable ℝ fun P => planeMap P
  exists_hasDerivAt_planeMap : ∀ P v n : ℝ × ℝ, 0 < planeCross v n →
    ∃ v' n' : ℝ × ℝ, HasDerivAt (fun h : ℝ => planeMap (P + h • v)) v' 0 ∧
      HasDerivAt (fun h : ℝ => planeMap (P + h • n)) n' 0 ∧ 0 < planeCross v' n'
  exists_hasDerivAt_planeMap_shadow : ∀ {i s j t}, L'.curve j t = spaceMap (L.curve i s) →
    L.shadow i s ∉ openRoundDisc c r → ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun u => planeMap (L.shadow i u)) (k • deriv (L'.shadow j) t) s
  exists_planeMap_eq_self : ∃ R : ℝ, ∀ P : ℝ × ℝ, R < P.1 → planeMap P = P

namespace OutsideMap

variable {L L' : Link} {c : ℝ × ℝ} {r : ℝ} (M : L.OutsideMap L' c r)

/-- Outside the open disc the map carries the first shadow onto the last. -/
lemma exists_shadow_planeMap_iff {q : ℝ × ℝ} (hq : q ∉ openRoundDisc c r) :
    (∃ j t, L'.shadow j t = M.planeMap q) ↔ ∃ i s, L.shadow i s = q := by
  constructor
  · rintro ⟨j, t, h⟩
    set x := M.spaceMap.symm (L'.curve j t)
    have hx : (x 0, x 1) = q := M.planeMap.injective <| by
      rw [← M.spaceMap_shadow, M.spaceMap.apply_symm_apply]
      exact h
    have hmem := (M.spaceMap_mem_image_iff (x := x) ((hx ▸ hq))).1
      (by rw [M.spaceMap.apply_symm_apply]; exact mem_iUnion.2 ⟨j, t, rfl⟩)
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hmem
    exact ⟨i, s, by rw [← hx, ← hs]; rfl⟩
  · rintro ⟨i, s, h⟩
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff (x := L.curve i s)
      ((show L.shadow i s ∉ _ from h ▸ hq))).2 (mem_iUnion.2 ⟨i, s, rfl⟩))
    refine ⟨j, t, ?_⟩
    rw [← h]
    show (L'.curve j t 0, L'.curve j t 1) = _
    rw [ht, M.spaceMap_shadow]
    rfl

lemma isOffShadow_planeMap_iff {q : ℝ × ℝ} (hq : q ∉ openRoundDisc c r) :
    L'.IsOffShadow (M.planeMap q) ↔ L.IsOffShadow q := by
  simpa [Link.IsOffShadow, not_exists] using
    not_congr (M.exists_shadow_planeMap_iff hq)

/-- The image of a point outside that is no crossing is no crossing. -/
lemma not_isDoublePoint_spaceMap {i : Fin L.numComponents} {s : ℝ} {j : Fin L'.numComponents}
    {t : ℝ}
    (hjt : L'.curve j t = M.spaceMap (L.curve i s)) (hout : L.shadow i s ∉ openRoundDisc c r)
    (hs : ¬L.IsDoublePoint (i, s)) : ¬L'.IsDoublePoint (j, t) := by
  rintro ⟨⟨j', t'⟩, -, hne, he⟩
  simp only at hne he
  set x := M.spaceMap.symm (L'.curve j' t') with hxdef
  have hx : (x 0, x 1) = L.shadow i s := M.planeMap.injective <| by
    rw [← M.spaceMap_shadow, hxdef, M.spaceMap.apply_symm_apply]
    show L'.shadow j' t' = M.planeMap (L.curve i s 0, L.curve i s 1)
    rw [he, ← M.spaceMap_shadow, ← hjt]
    rfl
  obtain ⟨i', s', hs'⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff (x := x)
    ((hx ▸ hout))).1 (by rw [M.spaceMap.apply_symm_apply]; exact mem_iUnion.2 ⟨j', t', rfl⟩))
  obtain ⟨rfl, k, rfl⟩ := Link.eq_of_shadow_eq hs (show L.shadow i' s' = L.shadow i s by
    rw [← hx, ← hs']; rfl)
  rw [L.curve_add_int] at hs'
  have h2 : L'.curve j' t' = L'.curve j t := by
    rw [hjt, hs', hxdef, M.spaceMap.apply_symm_apply]
  exact hne (L'.eq_imp _ _ _ _ h2)

/-- At a point outside that is no crossing the map carries the left side to the left side. -/
lemma exists_hasDerivAt_left
    {i : Fin L.numComponents} {s : ℝ} {j : Fin L'.numComponents} {t : ℝ}
    (hjt : L'.curve j t = M.spaceMap (L.curve i s)) (hout : L.shadow i s ∉ openRoundDisc c r)
    (hne : deriv (L.shadow i) s ≠ 0) :
    ∃ e, HasDerivAt (fun h : ℝ => M.planeMap (L.shadow i s +
        h • turnLeft (deriv (L.shadow i) s))) e 0 ∧
      0 < planeCross (deriv (L'.shadow j) t) e := by
  set v := deriv (L.shadow i) s
  obtain ⟨v', e, hv, he, hpos⟩ := M.exists_hasDerivAt_planeMap (L.shadow i s) v
    (turnLeft v) (planeCross_turnLeft_pos hne)
  refine ⟨e, he, ?_⟩
  obtain ⟨k, hk, h₃⟩ := M.exists_hasDerivAt_planeMap_shadow hjt hout
  have hG := M.differentiable_planeMap
  have h₁ : v' = fderiv ℝ (fun P => M.planeMap P) (L.shadow i s) v := by
    refine hv.unique ?_
    have h := (hG (L.shadow i s)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (L.shadow i s)) (by simp)
    simpa [Function.comp_def] using h
  have h₂ : HasDerivAt (fun u => M.planeMap (L.shadow i u)) v' s := by
    rw [h₁]
    exact (hG _).hasFDerivAt.comp_hasDerivAt s
      (((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt)
  rw [h₂.unique h₃] at hpos
  simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hpos ⊢
  nlinarith

/-- Whether the two parities at corresponding points differ. -/
private def parityGap (q : ℝ × ℝ) : Bool :=
  xor (L'.windingOdd (M.planeMap q)) (L.windingOdd q)

/-- The parities differ by `v` near the point, and there are points off the shadow near it. -/
private def HasGap (p : ℝ × ℝ) (v : Bool) : Prop :=
  (∀ᶠ q in 𝓝 p, L.IsOffShadow q → M.parityGap q = v) ∧ ∃ᶠ q in 𝓝 p, L.IsOffShadow q

private lemma HasGap.unique {p : ℝ × ℝ} {v w : Bool} (h : M.HasGap p v)
    (h' : M.HasGap p w) : v = w :=
  let ⟨_, hq, hv, hw⟩ := (h.2.and_eventually (h.1.and h'.1)).exists
  (hv hq).symm.trans (hw hq)

private lemma HasGap.eq_parityGap {p : ℝ × ℝ} {v : Bool} (h : M.HasGap p v)
    (hp : L.IsOffShadow p) : M.parityGap p = v :=
  h.1.self_of_nhds hp

variable (hg : L.IsGeneric) (hg' : L'.IsGeneric) {p : ℝ × ℝ}

private lemma hasGap_of_isOffShadow (hp : p ∉ roundDisc c r) (hoff : L.IsOffShadow p) :
    M.HasGap p (M.parityGap p) := by
  have hp' : p ∉ openRoundDisc c r := fun h => hp (le_of_lt (α := ℝ) h)
  refine ⟨?_, (hoff.eventually.mono fun _ h => h.1).frequently⟩
  filter_upwards [hoff.eventually, M.planeMap.continuous.continuousAt.eventually
    ((M.isOffShadow_planeMap_iff hp').2 hoff).eventually] with q h h' _
  rw [parityGap, parityGap, h.2, h'.2]

include hg hg'

private lemma exists_hasGap_of_simple {i : Fin L.numComponents} {t : ℝ}
    (hs : ¬L.IsDoublePoint (i, t)) (hp : L.shadow i t ∉ roundDisc c r) :
    ∃ v, M.HasGap (L.shadow i t) v := by
  set F := L.normalFrame i t (hg.immersed i t)
  obtain ⟨φ, hφ, hnear⟩ := Link.exists_windingOdd_near hg hs
  have hF0 : φ (t, 0) = L.shadow i t := by
    rw [hφ]; exact F.map_fst_axis t
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (((L.normalFrame i t (hg.immersed i t)).contDiff_map.continuous.tendsto (t, 0)).eventually
      ((isOpen_compl_roundDisc c r).mem_nhds
        (show F.map (t, 0) ∉ roundDisc c r by rwa [← hφ, hF0])))
  obtain ⟨σ, ⟨hsrc, hval⟩, hσ, hσδ⟩ := (hnear.and (Ioo_mem_nhdsGT hδ)).exists
  have hout : ∀ x ∈ F.square σ, φ x ∉ openRoundDisc c r := fun x hx h => by
    refine hball (y := x) ?_ (show F.map x ∈ roundDisc c r by rw [← hφ]; exact le_of_lt (α := ℝ) h)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    simp only [F, Link.normalFrame] at h1 h2 h3 h4
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith
  have hmem0 : (t, (0 : ℝ)) ∈ F.square σ := F.center_mem_square hσ
  have hsq : Convex ℝ (F.square σ) := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hon : ∀ x ∈ F.square σ, L.IsOffShadow (φ x) → x.2 ≠ 0 := fun x hx hoff h0 => by
    refine hoff i x.1 ?_
    rw [hφ, show x = (x.1, (0 : ℝ)) from Prod.ext rfl h0]
    exact (F.map_fst_axis x.1).symm
  -- one parity of the last shadow on each side
  have hside : ∀ P : Set (ℝ × ℝ), Convex ℝ P → (∀ x ∈ P, x.2 ≠ 0) →
      ∀ x ∈ F.square σ ∩ P, ∀ y ∈ F.square σ ∩ P,
        L'.windingOdd (M.planeMap (φ y)) = L'.windingOdd (M.planeMap (φ x)) :=
    fun P hP hP0 x hx y hy => by
      refine Link.windingOdd_eq_of_isPreconnected ((hsq.inter hP).isPreconnected.image
        (fun z => M.planeMap (φ z))
        (M.planeMap.continuous.comp_continuousOn (φ.continuousOn.mono fun z hz => hsrc hz.1)))
        ?_ (mem_image_of_mem (fun z => M.planeMap (φ z)) hx)
        (mem_image_of_mem (fun z => M.planeMap (φ z)) hy)
      rintro _ ⟨z, hz, rfl⟩
      refine (M.isOffShadow_planeMap_iff (hout z hz.1)).2 ?_
      rcases (hP0 z hz.2).lt_or_gt with h | h
      exacts [((hval z hz.1).2 h).1, ((hval z hz.1).1 h).1]
  have hpos := hside {z | 0 < z.2} (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    fun z hz => ne_of_gt hz
  have hneg := hside {z | z.2 < 0} (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
    fun z hz => ne_of_lt hz
  have hup : (t, σ / 2) ∈ F.square σ ∩ {z | 0 < z.2} :=
    ⟨⟨hmem0.1, ⟨by simp [F, Link.normalFrame]; linarith, by simp [F, Link.normalFrame]; linarith⟩⟩,
      by simp only [Set.mem_ofPred_eq]; linarith⟩
  have hdown : (t, -(σ / 2)) ∈ F.square σ ∩ {z | z.2 < 0} :=
    ⟨⟨hmem0.1, ⟨by simp [F, Link.normalFrame]; linarith, by simp [F, Link.normalFrame]; linarith⟩⟩,
      by simp only [Set.mem_ofPred_eq]; linarith⟩
  set w := L'.windingOdd (M.planeMap (φ (t, σ / 2)))
  -- both parities of the last shadow occur near the image
  have hw : L'.windingOdd (M.planeMap (φ (t, -(σ / 2)))) = !w := by
    have hp' : L.shadow i t ∉ openRoundDisc c r := fun h => hp (le_of_lt (α := ℝ) h)
    obtain ⟨j, u, hju⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff
      (x := L.curve i t) (hp')).2 (mem_iUnion.2 ⟨i, t, rfl⟩))
    obtain ⟨e, he, hcr⟩ := M.exists_hasDerivAt_left hju hp' (hg.immersed i t)
    set d : ℝ → ℝ × ℝ := fun h =>
      L.shadow i t + h • turnLeft (deriv (L.shadow i) t) with hd
    have hd0 : M.planeMap (d 0) = L'.shadow j u := by
      simp only [hd, zero_smul, add_zero]
      show M.planeMap (L.curve i t 0, L.curve i t 1) = (L'.curve j u 0, L'.curve j u 1)
      rw [← M.spaceMap_shadow, hju]
    have hs' := M.not_isDoublePoint_spaceMap hju hp' hs
    have hcont : Continuous d := by fun_prop
    have hin : ∀ᶠ h in 𝓝 (0 : ℝ), ∃ x ∈ F.square σ, φ x = d h :=
      hcont.continuousAt.eventually (p := fun q => ∃ x ∈ F.square σ, φ x = q) (by
        have := φ.image_mem_nhds (hsrc hmem0) ((F.isOpen_square σ).mem_nhds hmem0)
        rwa [show φ (t, 0) = d 0 by simp [hd, hF0]] at this)
    have hneg' : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    obtain ⟨h, ⟨⟨h1o, h1⟩, h2o, h2⟩, ⟨x, hx, hxd⟩, y, hy, hyd⟩ :=
      ((Link.eventually_windingOdd_of_crosses hg' hs' (c := fun h => M.planeMap (d h)) he hd0
        hcr).and ((hin.and (hneg'.eventually hin)).filter_mono nhdsWithin_le_nhds)).exists
    have hvalue : ∀ z ∈ F.square σ, L'.IsOffShadow (M.planeMap (φ z)) →
        L'.windingOdd (M.planeMap (φ z)) =
          if 0 < z.2 then w else L'.windingOdd (M.planeMap (φ (t, -(σ / 2)))) := fun z hz hoff => by
      have hz0 := hon z hz ((M.isOffShadow_planeMap_iff (hout z hz)).1 hoff)
      rcases hz0.lt_or_gt with hlt | hgt
      · rw [if_neg hlt.not_gt]; exact hneg _ hdown _ ⟨hz, hlt⟩
      · rw [if_pos hgt]; exact hpos _ hup _ ⟨hz, hgt⟩
    have hX := hvalue x hx (by rwa [hxd])
    have hY := hvalue y hy (by rwa [hyd])
    rw [hxd, h1] at hX
    rw [hyd, h2] at hY
    generalize L'.windingOdd (M.planeMap (φ (t, -(σ / 2)))) = w' at hX hY ⊢
    generalize L'.leftOdd j u = z at hX hY
    have bool : ∀ p q v v' z : Bool, z = (bif p then v else v') → (!z) = (bif q then v else v') →
        v' = !v := by decide
    refine bool (decide (0 < x.2)) (decide (0 < y.2)) w w' z ?_ ?_
    · rw [Bool.cond_decide]; exact hX
    · rw [Bool.cond_decide]; exact hY
  refine ⟨xor w (L.leftOdd i t), ?_, ?_⟩
  · have himg : φ '' F.square σ ∈ 𝓝 (L.shadow i t) :=
      hF0 ▸ φ.image_mem_nhds (hsrc hmem0) ((F.isOpen_square σ).mem_nhds hmem0)
    filter_upwards [himg] with q ⟨x, hx, hxq⟩ hoff
    subst hxq
    rcases (hon x hx hoff).lt_or_gt with hlt | hgt
    · rw [parityGap, hneg _ hdown _ ⟨hx, hlt⟩, hw, ((hval x hx).2 hlt).2]
      generalize L.leftOdd i t = z
      cases w <;> cases z <;> rfl
    · rw [parityGap, hpos _ hup _ ⟨hx, hgt⟩, ((hval x hx).1 hgt).2]
  · refine Tendsto.frequently (l₁ := 𝓝[>] (0 : ℝ)) (f := fun h : ℝ => φ (t, h)) ?_ ?_
    · have hc : ContinuousAt (fun h : ℝ => φ (t, h)) 0 :=
        (φ.continuousAt (hsrc hmem0)).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl
      simpa [hF0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · refine (Filter.eventually_of_mem (Ioo_mem_nhdsGT hσ) fun u hu => ?_).frequently
      refine ((hval (t, u) ⟨hmem0.1, ⟨?_, ?_⟩⟩).1 hu.1).1
      · simp [Link.normalFrame]; linarith [hu.1]
      · simp [Link.normalFrame]; linarith [hu.2]

private lemma exists_hasGap (hp : p ∉ roundDisc c r) : ∃ v, M.HasGap p v := by
  by_cases hoff : L.IsOffShadow p
  · exact ⟨_, M.hasGap_of_isOffShadow hp hoff⟩
  simp only [Link.IsOffShadow, not_forall, not_not] at hoff
  obtain ⟨i, t, rfl⟩ := hoff
  by_cases hs : L.IsDoublePoint (i, t)
  swap
  · exact M.exists_hasGap_of_simple hg hg' hs hp
  obtain ⟨⟨j, u⟩, -, hne, he⟩ := hs
  simp only at hne he
  have hne' : ¬SameParam (i, t) (j, u) := fun ⟨e, k, hk⟩ =>
    hne ⟨e.symm, -k, by simp only at hk ⊢; push_cast; linarith⟩
  let F : PlaneFrame := ⟨L.shadow i, L.shadow j, t, u, L.contDiff_shadow_infty i,
    L.contDiff_shadow_infty j, he.symm, hg.planeCross_ne_zero hne' he.symm⟩
  obtain ⟨φ, hφ, hax⟩ := L.exists_axes F (i := i) rfl (G := fun l => l = j)
    (fun _ h => h ▸ rfl) fun l w hw => by
    rcases hg.sameParam_or (p := (i, t)) (q := (l, w)) (r := (j, u)) hw.symm he.symm with
      ⟨e, k, hk⟩ | h | ⟨e, k, hk⟩
    · exact .inl ⟨e.symm, k, hk⟩
    · exact absurd h hne'
    · obtain rfl : l = j := e
      exact .inr ⟨rfl, -k, by simp only [F] at hk ⊢; push_cast; linarith⟩
  have hF0 : φ (t, u) = L.shadow i t := by rw [hφ]; exact F.map_fst_axis t
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((F.contDiff_map.continuous.tendsto (t, u)).eventually
      ((isOpen_compl_roundDisc c r).mem_nhds
        (show F.map (t, u) ∉ roundDisc c r by rwa [← hφ, hF0])))
  obtain ⟨σ, ⟨hsrc, haxes⟩, hσ, hσδ⟩ := (hax.and (Ioo_mem_nhdsGT hδ)).exists
  have hout : ∀ x ∈ F.square σ, φ x ∉ roundDisc c r := fun x hx h => by
    refine hball (y := x) ?_ (show F.map x ∈ roundDisc c r by rwa [← hφ])
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    simp only [F] at h1 h2 h3 h4
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    constructor <;> constructor <;> linarith
  set S : Set (ℝ × ℝ) := F.square σ \ {(t, u)}
  -- the punctured square is connected
  have hSconn : IsPreconnected S := by
    have hsq : Convex ℝ (F.square σ) := (convex_Ioo _ _).prod (convex_Ioo _ _)
    set A := F.square σ ∩ {x | t < x.1}
    set B := F.square σ ∩ {x | u < x.2}
    set C := F.square σ ∩ {x | x.1 < t}
    set E := F.square σ ∩ {x | x.2 < u}
    have hA : IsPreconnected A :=
      (hsq.inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear t)).isPreconnected
    have hB : IsPreconnected B :=
      (hsq.inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear u)).isPreconnected
    have hC : IsPreconnected C :=
      (hsq.inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear t)).isPreconnected
    have hE : IsPreconnected E :=
      (hsq.inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear u)).isPreconnected
    have hm : ∀ x y : ℝ, |x| < σ → |y| < σ → (t + x, u + y) ∈ F.square σ := fun x y hx hy => by
      rw [abs_lt] at hx hy
      exact ⟨⟨by simp only [F]; linarith, by simp only [F]; linarith⟩,
        ⟨by simp only [F]; linarith, by simp only [F]; linarith⟩⟩
    have hh : |σ / 2| < σ := by rw [abs_of_pos (half_pos hσ)]; linarith
    have hh' : |-(σ / 2)| < σ := by rwa [abs_neg]
    have h1 := IsPreconnected.union (s := A) (t := B) (t + σ / 2, u + σ / 2)
      ⟨hm _ _ hh hh, by simp only [Set.mem_ofPred_eq]; linarith⟩
      ⟨hm _ _ hh hh, by simp only [Set.mem_ofPred_eq]; linarith⟩ hA hB
    have h2 := IsPreconnected.union (s := A ∪ B) (t := C) (t + -(σ / 2), u + σ / 2)
      (.inr ⟨hm _ _ hh' hh, by simp only [Set.mem_ofPred_eq]; linarith⟩)
      ⟨hm _ _ hh' hh, by simp only [Set.mem_ofPred_eq]; linarith⟩ h1 hC
    have h3 := IsPreconnected.union (s := A ∪ B ∪ C) (t := E) (t + -(σ / 2), u + -(σ / 2))
      (.inr ⟨hm _ _ hh' hh', by simp only [Set.mem_ofPred_eq]; linarith⟩)
      ⟨hm _ _ hh' hh', by simp only [Set.mem_ofPred_eq]; linarith⟩ h2 hE
    convert h3 using 1
    refine Set.ext fun x => ⟨fun ⟨hx, hne⟩ => ?_, ?_⟩
    · rcases lt_trichotomy x.1 t with h | h | h
      · exact .inl (.inr ⟨hx, h⟩)
      · rcases lt_trichotomy x.2 u with h' | h' | h'
        · exact .inr ⟨hx, h'⟩
        · exact absurd (Prod.ext h h') hne
        · exact .inl (.inl (.inr ⟨hx, h'⟩))
      · exact .inl (.inl (.inl ⟨hx, h⟩))
    · rintro (((⟨hx, h⟩ | ⟨hx, h⟩) | ⟨hx, h⟩) | ⟨hx, h⟩) <;> refine ⟨hx, ?_⟩ <;> rintro rfl <;>
        simp at h
  -- on it there are no crossings
  have hgood : ∀ x ∈ S, ∃ v, M.HasGap (φ x) v := fun x hx => by
    by_cases hoffx : L.IsOffShadow (φ x)
    · exact ⟨_, M.hasGap_of_isOffShadow (hout x hx.1) hoffx⟩
    simp only [Link.IsOffShadow, not_forall, not_not] at hoffx
    obtain ⟨l, w, hw⟩ := hoffx
    rw [← hw]
    refine M.exists_hasGap_of_simple hg hg' ?_ (hw ▸ hout x hx.1)
    rintro ⟨⟨l', w'⟩, -, hne'', he'⟩
    simp only at hne'' he'
    rcases haxes x hx.1 l w (by rw [hw, hφ]) with ⟨h1, e1, k, hk⟩ | ⟨h1, e1, k, hk⟩ <;>
      rcases haxes x hx.1 l' w' (by rw [he', hw, hφ]) with ⟨h2, e2, m, hm⟩ | ⟨h2, e2, m, hm⟩
    · exact hne'' ⟨e2.trans e1.symm, k - m, by push_cast; linarith⟩
    · exact hx.2 (Prod.ext h2 h1)
    · exact hx.2 (Prod.ext h1 h2)
    · exact hne'' ⟨e2.trans e1.symm, k - m, by push_cast; linarith⟩
  choose g hgap using hgood
  classical
  let G : ℝ × ℝ → Bool := fun x => if h : x ∈ S then g x h else false
  have hSopen : IsOpen S := (F.isOpen_square σ).sdiff isClosed_singleton
  have hG : ContinuousOn G S := fun x hx => by
    have hev : ∀ᶠ y in 𝓝 x, y ∈ S ∧ ∀ᶠ q in 𝓝 (φ y), L.IsOffShadow q →
        M.parityGap q = g x hx :=
      Filter.Eventually.and (hSopen.mem_nhds hx)
        ((φ.continuousAt (hsrc hx.1)).eventually (hgap x hx).1.eventually_nhds)
    refine (continuousAt_const.congr (f := fun _ => g x hx) ?_).continuousWithinAt
    filter_upwards [hev] with y ⟨hy, hy'⟩
    simp only [G, dif_pos hy]
    exact HasGap.unique M ⟨hy', (hgap y hy).2⟩ (hgap y hy)
  have hhalf : |t + σ / 2 - F.fstTime| < σ := by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hσ)]
    linarith
  obtain ⟨x₀, hx₀⟩ : S.Nonempty :=
    ⟨(t + σ / 2, u), F.mem_square_of_pos hhalf, fun h => by simp [hσ.ne'] at h⟩
  have himg : φ '' F.square σ ∈ 𝓝 (L.shadow i t) :=
    hF0 ▸ φ.image_mem_nhds (hsrc (F.center_mem_square hσ))
      ((F.isOpen_square σ).mem_nhds (F.center_mem_square hσ))
  refine ⟨G x₀, ?_, ?_⟩
  · filter_upwards [himg] with q ⟨x, hx, hxq⟩ hoffq
    subst hxq
    have hxS : x ∈ S := ⟨hx, fun h => hoffq i t (by rw [← hF0, Set.mem_singleton_iff.1 h])⟩
    rw [← hSconn.constant hG hxS hx₀]
    simp only [G, dif_pos hxS]
    exact HasGap.eq_parityGap M (hgap x hxS) hoffq
  · refine Tendsto.frequently (l₁ := 𝓝[>] (0 : ℝ)) (f := fun h : ℝ => φ (t + h, u + h)) ?_ ?_
    · have hc : ContinuousAt (fun h : ℝ => φ (t + h, u + h)) 0 :=
        (φ.continuousAt (hsrc (F.center_mem_square hσ))).comp_of_eq
          (by fun_prop) (by simp [F])
      simpa [hF0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · refine (Filter.eventually_of_mem (Ioo_mem_nhdsGT hσ) fun h hh => ?_).frequently
      intro l w hw
      have hmem : (t + h, u + h) ∈ F.square σ :=
        ⟨⟨by simp only [F]; linarith [hh.1], by simp only [F]; linarith [hh.2]⟩,
          ⟨by simp only [F]; linarith [hh.1], by simp only [F]; linarith [hh.2]⟩⟩
      rcases haxes _ hmem l w (by rw [hw, hφ]) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        simp [F, hh.1.ne'] at h1

/-- **The map keeps the parity of the winding outside the disc.** -/
theorem windingOdd_planeMap (hr : 0 ≤ r) (hp : p ∉ roundDisc c r) (hoff : L.IsOffShadow p) :
    L'.windingOdd (M.planeMap p) = L.windingOdd p := by
  choose g hgap using fun q (hq : q ∉ roundDisc c r) => M.exists_hasGap hg hg' hq
  classical
  let G : ℝ × ℝ → Bool := fun q => if h : q ∈ roundDisc c r then false else g q h
  have hopen : IsOpen (roundDisc c r)ᶜ := (isOpen_compl_roundDisc c r)
  have hG : ContinuousOn G (roundDisc c r)ᶜ := fun q hq => by
    refine (continuousAt_const.congr (f := fun _ => g q hq) ?_).continuousWithinAt
    filter_upwards [hopen.mem_nhds hq, (hgap q hq).1.eventually_nhds] with y hy hy'
    simp only [G, dif_neg (show y ∉ roundDisc c r from hy)]
    exact HasGap.unique M ⟨hy', (hgap y hy).2⟩ (hgap y hy)
  -- far out both are even
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ q, (∃ i s, L.shadow i s = q) ∨ (∃ j s, L'.shadow j s = q) →
      |q.1| ≤ B := by
    have hc : IsCompact ((⋃ i, L.shadow i '' Icc 0 1) ∪ ⋃ j, L'.shadow j '' Icc 0 1) :=
      (isCompact_iUnion fun i => isCompact_Icc.image (L.contDiff_shadow_infty i).continuous).union
        (isCompact_iUnion fun j => isCompact_Icc.image (L'.contDiff_shadow_infty j).continuous)
    obtain ⟨B, hB⟩ := (hc.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
    have hfr : ∀ u : ℝ, Int.fract u ∈ Icc (0 : ℝ) 1 := fun u =>
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    have hper : ∀ (K : Link) i u, K.shadow i (Int.fract u) = K.shadow i u := fun K i u => by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, K.shadow_add_int]
    refine ⟨B, fun q hq => ?_⟩
    have hmem : q ∈ (⋃ i, L.shadow i '' Icc 0 1) ∪ ⋃ j, L'.shadow j '' Icc 0 1 := by
      rcases hq with ⟨i, u, rfl⟩ | ⟨j, u, rfl⟩
      exacts [.inl (mem_iUnion.2 ⟨i, _, hfr u, hper L i u⟩),
        .inr (mem_iUnion.2 ⟨j, _, hfr u, hper L' j u⟩)]
    simpa using hB (mem_image_of_mem Prod.fst hmem)
  obtain ⟨R, hR⟩ := M.exists_planeMap_eq_self
  set far : ℝ × ℝ := (|B| + |c.1| + |r| + |R| + 1, 0)
  have hfar : far ∉ roundDisc c r := fun h => by
    have h' : (far.1 - c.1) ^ 2 + (far.2 - c.2) ^ 2 ≤ r ^ 2 := h
    have : |r| < far.1 - c.1 := by
      simp only [far]
      linarith [le_abs_self c.1, abs_nonneg B, abs_nonneg R]
    nlinarith [sq_abs r, abs_nonneg r, sq_nonneg (far.2 - c.2)]
  have hfix : M.planeMap far = far := hR far (by
    simp only [far]
    linarith [le_abs_self R, abs_nonneg B, abs_nonneg c.1, abs_nonneg r])
  have hltB : ∀ q : ℝ × ℝ, |q.1| ≤ B → q.1 < far.1 := fun q hq => by
    simp only [far]
    linarith [le_abs_self q.1, le_abs_self B, abs_nonneg c.1, abs_nonneg r, abs_nonneg R]
  have hofffar : L.IsOffShadow far := fun i s e =>
    lt_irrefl _ (e ▸ hltB _ (hB _ (.inl ⟨i, s, rfl⟩)))
  have h0 : M.parityGap far = false := by
    rw [parityGap, hfix,
      Link.windingOdd_eq_false_of_lt fun j s => hltB _ (hB _ (.inr ⟨j, s, rfl⟩)),
      Link.windingOdd_eq_false_of_lt fun i s => hltB _ (hB _ (.inl ⟨i, s, rfl⟩))]
    rfl
  have h := HasGap.eq_parityGap M (hgap p hp) hoff
  have hconst := (isPreconnected_compl_roundDisc c hr).constant hG hp hfar
  simp only [G, dif_neg hp, dif_neg hfar] at hconst
  rw [hconst, ← HasGap.eq_parityGap M (hgap far hfar) hofffar, h0, parityGap] at h
  simpa using h

/-- **The map keeps the colours of ends outside the disc**, at the ends whose strands stay
outside it a short way off on the side that counts. -/
theorem endColour_spaceMap (hr : 0 ≤ r) {i : Fin L.numComponents} {s : ℝ} {fl : Bool}
    (hout : L.shadow i s ∉ openRoundDisc c r)
    (hside : ∀ᶠ a in 𝓝[>] (0 : ℝ), L.shadow i (if fl then s + a else s - a) ∉ roundDisc c r) :
    L'.endColour (M.spaceMap (L.curve i s), fl) = L.endColour (L.curve i s, fl) := by
  obtain ⟨j, t, hjt⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff
    (x := L.curve i s) (hout)).2 (mem_iUnion.2 ⟨i, s, rfl⟩))
  rw [← hjt]
  obtain ⟨k, hk, hP⟩ := M.exists_hasDerivAt_planeMap_shadow hjt hout
  set w := deriv (L'.shadow j) t with hwdef
  let ℓ : ℝ × ℝ →L[ℝ] ℝ := w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓ : 0 < ℓ w := by
    have hw : w ≠ 0 := hg'.immersed j t
    have := planeCross_turnLeft_pos hw
    simp only [planeCross, turnLeft] at this
    simp only [ℓ, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    linarith
  -- the last shadow advances in the direction of its velocity near the end
  have hd : ∀ u, HasDerivAt (fun u => ℓ (L'.shadow j u)) (ℓ (deriv (L'.shadow j) u)) u := fun u =>
    ℓ.hasFDerivAt.comp_hasDerivAt u
      (((L'.contDiff_shadow_infty j).differentiable (by simp) u).hasDerivAt)
  have hdpos : ∀ᶠ u in 𝓝 t, 0 < ℓ (deriv (L'.shadow j) u) :=
    (ℓ.continuous.comp ((L'.contDiff_shadow_infty j).continuous_deriv (by simp))).continuousAt
      |>.eventually (lt_mem_nhds hℓ)
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 hdpos
  have hmono : StrictMonoOn (fun u => ℓ (L'.shadow j u)) (Ioo (t - δ) (t + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Ioo] at hu
    rw [(hd u).deriv]
    exact hδball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  obtain ⟨ε, hε, hsame⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (Link.eventually_leftOdd_eq_endColour hg' j t fl))
  refine (Link.endColour_eq ?_).symm
  -- the moved point of a short step is a short step the same way
  have hlim : Tendsto (fun a : ℝ => if fl then s + a else s - a) (𝓝[>] 0) (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) h => ?_⟩
    · have hc : Continuous fun a : ℝ => if fl then s + a else s - a := by
        cases fl <;> simp <;> fun_prop
      exact (hc.tendsto' 0 _ (by cases fl <;> simp)).mono_left nhdsWithin_le_nhds
    · cases fl <;> simp [ha.ne'] at h
  obtain ⟨D, hD⟩ := hg.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_visits
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (ℓ.hasFDerivAt.comp_hasDerivAt s hP)).eventually
    (lt_mem_nhds (show 0 < ℓ (k • w) by rw [map_smul, smul_eq_mul]; exact mul_pos hk hℓ))
  have hnear : ∀ᶠ u in 𝓝 s, ∀ l u', L'.curve l u' = M.spaceMap (L.curve i u) →
      ∃ k : ℤ, L'.curve j (u' + k) = M.spaceMap (L.curve i u) ∧ |u' + k - t| < min δ ε := by
    refine (M.spaceMap.continuous.comp (L.smooth i).continuous).continuousAt.eventually
      (p := fun x => ∀ l u', L'.curve l u' = x →
        ∃ k : ℤ, L'.curve j (u' + k) = x ∧ |u' + k - t| < min δ ε) ?_
    rw [Function.comp_apply, ← hjt]
    exact eventually_mem_of_curve_eq L' j t (lt_min hδ hε)
  filter_upwards [hside, hlim.eventually hslope, hlim.eventually
    (hnear.filter_mono nhdsWithin_le_nhds), hlim.eventually (V.eventually_not_isDoublePoint i s),
    eventually_mem_nhdsWithin] with a hout' hsl hnr hsimple (ha : 0 < a)
  set u := if fl then s + a else s - a with hu
  have hout'' : L.shadow i u ∉ openRoundDisc c r := fun h => hout' (le_of_lt (α := ℝ) h)
  obtain ⟨l, u', hlu⟩ := mem_iUnion.1 ((M.spaceMap_mem_image_iff
    (x := L.curve i u) (hout'')).2 (mem_iUnion.2 ⟨i, u, rfl⟩))
  obtain ⟨m, hju, hm⟩ := hnr l u' hlu
  set τ := u' + m - t with hτdef
  rw [show u' + m = t + τ by ring] at hju
  have hsh : ∀ {x y}, L'.curve j x = M.spaceMap (L.curve i y) →
      L'.shadow j x = M.planeMap (L.shadow i y) := fun {x y} h => by
    show (L'.curve j x 0, L'.curve j x 1) = M.planeMap (L.curve i y 0, L.curve i y 1)
    rw [h, M.spaceMap_shadow]
  obtain ⟨hτδ, hτε⟩ := lt_min_iff.1 hm
  rw [abs_lt] at hτδ hτε
  have ht₀ : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have ht₁ : t + τ ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, ← hsh hju, ← hsh hjt] at hsl
  have hsign : 0 < (if fl then τ else -τ) := by
    cases fl
    · simp only [hu, Bool.false_eq_true, if_false, sub_sub_cancel_left] at hsl ⊢
      rw [div_pos_iff] at hsl
      rcases hsl with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · have := (hmono.lt_iff_lt ht₁ ht₀).1 (sub_neg.1 h)
        linarith
    · simp only [hu, if_true, add_sub_cancel_left] at hsl ⊢
      rw [div_pos_iff] at hsl
      rcases hsl with ⟨h, -⟩ | ⟨-, h⟩
      · have := (hmono.lt_iff_lt ht₀ ht₁).1 (sub_pos.1 h)
        linarith
      · linarith
  have hval : L'.leftOdd j (t + τ) = L'.endColour (L'.curve j t, fl) := by
    have h := hsame (y := if fl then τ else -τ) (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      cases fl <;> simp <;> constructor <;> linarith) hsign
    cases fl <;> simpa using h
  -- the parities on the left at the two points agree
  rw [← hval]
  set n := turnLeft (deriv (L.shadow i) u)
  obtain ⟨e, he, hcr⟩ := M.exists_hasDerivAt_left hju hout'' (hg.immersed i u)
  have hL'cross := Link.eventually_windingOdd_of_crosses hg'
    (M.not_isDoublePoint_spaceMap hju hout'' hsimple) he
    (by simp only [zero_smul, add_zero]; exact (hsh hju).symm) hcr
  have hd0 : HasDerivAt (fun h : ℝ => L.shadow i u + h • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (L.shadow i u)
  have hLcross := Link.eventually_windingOdd_of_crosses hg hsimple hd0 (by simp)
    (planeCross_turnLeft_pos (hg.immersed i u))
  have hoff : ∀ᶠ h in 𝓝[>] (0 : ℝ), L.shadow i u + h • n ∉ roundDisc c r :=
    (hd0.continuousAt.eventually ((isOpen_compl_roundDisc c r).mem_nhds
      (show L.shadow i u + (0 : ℝ) • n ∉ roundDisc c r by simpa using hout'))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨h, ⟨h', h₂⟩, h₁, ho⟩ := (hL'cross.and (hLcross.and hoff)).exists
  rw [← h₁.1.2, ← h'.2]
  exact (M.windingOdd_planeMap hg hg' hr ho h₁.1.1).symm

end OutsideMap

/-- Links that agree outside an open disc: the identity carries one onto the other there. -/
def AgreesOn.outsideMap {L L' : Link} {c : ℝ × ℝ} {r : ℝ}
    (h : L.AgreesOn L' (openRoundDisc c r)ᶜ) : L.OutsideMap L' c r where
  spaceMap := Homeomorph.refl _
  planeMap := Homeomorph.refl _
  spaceMap_shadow _ := rfl
  spaceMap_mem_image_iff hx := h.mem_iff _ hx
  differentiable_planeMap := differentiable_id
  exists_hasDerivAt_planeMap P v n hvn :=
    ⟨v, n, by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add P,
      by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add P, hvn⟩
  exists_hasDerivAt_planeMap_shadow {i s j t} hjt hout := by
    obtain ⟨a, ha, hd⟩ := h.exists_pos_smul i s hout j t hjt
    refine ⟨a, ha, ?_⟩
    have := ((L.contDiff_shadow_infty i).differentiable (by simp) s).hasDerivAt
    rwa [show deriv (L.shadow i) s = a • deriv (L'.shadow j) t by
      simp [L.deriv_shadow, L'.deriv_shadow, hd]] at this
  exists_planeMap_eq_self := ⟨0, fun _ _ => rfl⟩

/-- **Colours of ends outside a disc depend on the picture there only.** -/
theorem AgreesOn.endColour_eq {L L' : Link} {c : ℝ × ℝ} {r : ℝ}
    (h : L.AgreesOn L' (openRoundDisc c r)ᶜ) (hg : L.IsGeneric) (hg' : L'.IsGeneric) (hr : 0 ≤ r)
    {i : Fin L.numComponents} {s : ℝ} {fl : Bool} (hout : L.shadow i s ∉ openRoundDisc c r)
    (hside : ∀ᶠ a in 𝓝[>] (0 : ℝ), L.shadow i (if fl then s + a else s - a) ∉ roundDisc c r) :
    L'.endColour (L.curve i s, fl) = L.endColour (L.curve i s, fl) :=
  h.outsideMap.endColour_spaceMap hg hg' hr hout hside

end Link

end Canon

end
