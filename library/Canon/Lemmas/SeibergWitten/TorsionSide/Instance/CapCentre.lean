/-
The centre read off a frame adapted to the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Cap
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Admissible
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CapDegree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Cut

/-!
# Centres from adapted frames

Let a positive frame be, along each end, the coordinate frame turned by a linear angle which
makes `N i 0` and `N i 1` turns along the two circles of the torus.  The cap computes the degrees
against it, so the sum over the ends of `N i 0` times the second circle and `N i 1` times the
first is a centre.

## Main definitions

* `SeibergWitten.TorsionSide.torusLoop`: the two circles of the torus.
* `SeibergWitten.TorsionSide.TorusManifold.capClass`: the class.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.isCentre_capClass`: it is a centre.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold Matrix Module AlgebraicTopology CircleLattice SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The classes of the two circles of the torus. -/
def torusLoop : Fin 2 → integralH1 Torus :=
  ![integralH1.map ⟨fun z => (z, 1), by fun_prop⟩ integralH1.circleGenerator,
    integralH1.map ⟨fun z => (1, z), by fun_prop⟩ integralH1.circleGenerator]

/-- The winding of the generator of the circle is odd. -/
theorem odd_winding_circleGenerator {α : integralH1 Circle ≃+ ℤ} :
    Odd (α integralH1.circleGenerator) := by
  obtain ⟨k, hk⟩ := integralH1.exists_zsmul_circleGenerator (α.symm 1)
  have h : 1 = k * α integralH1.circleGenerator := by
    have h1 := congrArg α hk
    rwa [α.apply_symm_apply, map_zsmul, smul_eq_mul] at h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h.symm with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2] <;> decide

namespace TorusManifold

/-- The class of the windings `N` of turning angles on the ends. -/
def capClass (P : TorusManifold) (N : Fin P.numEnds → Fin 2 → ℤ) : P.H :=
  ∑ i, (N i 0 • P.classMap (integralH1.map (P.torus i) (torusLoop 1)) +
    N i 1 • P.classMap (integralH1.map (P.torus i) (torusLoop 0)))

/-- The periods of the torus stay independent in coordinates which keep the one across. -/
theorem det_symm_single_ne_zero {B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hB : ∀ y, B y 2 = y 2) :
    B.symm (Pi.single 0 1) 0 * B.symm (Pi.single 1 1) 1 -
      B.symm (Pi.single 0 1) 1 * B.symm (Pi.single 1 1) 0 ≠ 0 := by
  have hBs : ∀ y, B.symm y 2 = y 2 := fun y => by
    conv_rhs => rw [← B.apply_symm_apply y, hB]
  set u := B.symm (Pi.single 0 1) with hu
  set v := B.symm (Pi.single 1 1) with hv
  intro h0
  have key : ∀ a c : ℝ, (∀ k : Fin 3, k ≠ 2 → a * u k + c * v k = 0) → a = 0 ∧ c = 0 := by
    intro a c h
    have hz : a • u + c • v = 0 := funext fun k => by
      by_cases hk : k = 2
      · subst hk
        simp [hu, hv, hBs]
      · simpa using h k hk
    simp only [hu, hv, ← map_smul, ← map_add] at hz
    have hz' := B.symm.injective (hz.trans (map_zero _).symm)
    exact ⟨by simpa using congrFun hz' 0, by simpa using congrFun hz' 1⟩
  have h1 := key (v 0) (-u 0) fun k hk => by
    fin_cases k
    · show v 0 * u 0 + -u 0 * v 0 = 0
      ring
    · show v 0 * u 1 + -u 0 * v 1 = 0
      linarith
    · exact absurd rfl hk
  have h2 := key (v 1) (-u 1) fun k hk => by
    fin_cases k
    · show v 1 * u 0 + -u 1 * v 0 = 0
      linarith
    · show v 1 * u 1 + -u 1 * v 1 = 0
      ring
    · exact absurd rfl hk
  exact one_ne_zero (key 1 0 fun k hk => by
    fin_cases k
    · simpa using h1.2
    · simpa using h2.2
    · exact absurd rfl hk).1

/-- The closed half of an end in such coordinates is closed. -/
theorem isClosed_image_endMap (P : TorusManifold) (i : Fin P.numEnds)
    {B : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hB : ∀ y, B y 2 = y 2) :
    IsClosed (P.endMap i B '' {y | 0 ≤ y 2}) := by
  have hBs : ∀ y, B.symm y 2 = y 2 := fun y => by
    conv_rhs => rw [← B.apply_symm_apply y, hB]
  have h : P.endMap i B '' {y | 0 ≤ y 2} = P.torusEnd i '' {p | 0 ≤ p.2} := by
    rw [← P.image_endCollar i 0]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨B y, by simpa [hB] using hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨B.symm y, by simpa [hBs] using hy, by simp [endMap]⟩
  exact h ▸ P.isClosed_image_torusEnd i

/-- **The centre of an adapted frame.** -/
theorem isCentre_capClass (P : TorusManifold) {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {B : Fin P.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hB : ∀ i y, B i y 2 = y 2)
    {φ : Fin P.numEnds → (Fin 3 → ℝ) →L[ℝ] ℝ} (hφ2 : ∀ i, φ i (Pi.single 2 1) = 0)
    {N : Fin P.numEnds → Fin 2 → ℤ}
    (hN₀ : ∀ i, φ i ((B i).symm (Pi.single 0 1)) = N i 0 * (2 * Real.pi))
    (hN₁ : ∀ i, φ i ((B i).symm (Pi.single 1 1)) = N i 1 * (2 * Real.pi))
    (hframe : ∀ i, ∀ y : Fin 3 → ℝ, -(1 / 2) < y 2 → ∀ j,
      (e j (P.endMap i (B i) y) : EuclideanSpace ℝ (Fin 3)) = ∑ k, axisRotation (φ i y) j k •
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (B i)) y (Pi.single k 1) :
          EuclideanSpace ℝ (Fin 3))) :
    P.IsCentre (P.capClass N) := by
  classical
  intro n b d u hu j
  have hBs : ∀ i y, (B i).symm y 2 = y 2 := fun i y => by
    conv_rhs => rw [← (B i).apply_symm_apply y, hB]
  set p₀ := fun i => (B i).symm (Pi.single 0 1) with hp₀
  set p₁ := fun i => (B i).symm (Pi.single 1 1) with hp₁
  have hp₀2 : ∀ i, p₀ i 2 = 0 := fun i => by rw [hp₀]; simp [hBs]
  have hp₁2 : ∀ i, p₁ i 2 = 0 := fun i => by rw [hp₁]; simp [hBs]
  have hdet : ∀ i, p₀ i 0 * p₁ i 1 - p₀ i 1 * p₁ i 0 ≠ 0 := fun i =>
    det_symm_single_ne_zero (hB i)
  set s : Fin P.numEnds → ℤ :=
    fun i => if 0 < p₀ i 0 * p₁ i 1 - p₀ i 1 * p₁ i 0 then 1 else -1 with hs
  set bb : Fin P.numEnds → Fin 2 → Fin 3 → ℝ := fun i => ![(s i : ℝ) • p₀ i, p₁ i] with hbb
  have hbpos : ∀ i, 0 < bb i 0 0 * bb i 1 1 - bb i 0 1 * bb i 1 0 := fun i => by
    rcases (hdet i).lt_or_gt with h | h
    · have hsi : s i = -1 := if_neg (not_lt.2 h.le)
      simp [hbb, hsi]
      linarith
    · have hsi : s i = 1 := if_pos h
      simp [hbb, hsi]
      linarith
  set L : Fin P.numEnds → AddSubgroup (Fin 3 → ℝ) :=
    fun i => torusPeriods.map ((B i).symm : (Fin 3 → ℝ) →+ (Fin 3 → ℝ)) with hLdef
  have hL : ∀ i l, l ∈ L i ↔
      ∃ k : Fin 2 → ℤ, l = (k 0 : ℝ) • bb i 0 + (k 1 : ℝ) • bb i 1 := by
    intro i l
    have hss : (s i : ℝ) * s i = 1 := by
      simp only [hs]
      split <;> norm_num
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨k, rfl⟩ := mem_torusPeriods.1 hm
      refine ⟨![k 0 * s i, k 1], ?_⟩
      show (B i).symm _ = _
      simp [hbb, hp₀, hp₁, smul_smul, mul_assoc, hss]
    · rintro ⟨k, rfl⟩
      refine ⟨(k 0 * s i : ℤ) • Pi.single 0 1 + k 1 • Pi.single 1 1,
        mem_torusPeriods.2 ⟨![k 0 * s i, k 1], by simp [← Int.cast_smul_eq_zsmul ℝ]⟩, ?_⟩
      show (B i).symm _ = _
      simp [hbb, hp₀, hp₁, smul_smul, ← Int.cast_smul_eq_zsmul ℝ]
  have hΦ : ∀ i ℓ, IsTorusCollar (𝓡 3) (P.endMap i (B i)) (L i) ℓ := fun i =>
    P.isTorusCollar_endMap i _ (hB i)
  have hdisj : Pairwise fun i k => Disjoint (range (P.endMap i (B i)))
      (range (P.endMap k (B k))) := fun i k hik =>
    (P.disjoint_torusEnd hik).mono (range_comp_subset_range _ (P.endCollar i) |>.trans
      (P.range_endCollar i).subset) (range_comp_subset_range _ (P.endCollar k) |>.trans
        (P.range_endCollar k).subset)
  have hclosed : ∀ i, IsClosed (P.endMap i (B i) '' {y | 0 ≤ y 2}) := fun i =>
    P.isClosed_image_endMap i (hB i)
  have hφb : ∀ i, φ i (bb i 0) = s i * (N i 0 * (2 * Real.pi)) ∧
      φ i (bb i 1) = N i 1 * (2 * Real.pi) := fun i => by
    simp [hbb, hp₀, hp₁, hN₀, hN₁]
  have hφL : ∀ i, ∀ l ∈ L i, ∃ m : ℤ, φ i l = m * (2 * Real.pi) := fun i l hl => by
    obtain ⟨k, rfl⟩ := (hL i l).1 hl
    refine ⟨k 0 * (s i * N i 0) + k 1 * N i 1, ?_⟩
    rw [map_add, map_smul, map_smul, (hφb i).1, (hφb i).2]
    push_cast
    simp only [smul_eq_mul]
    ring
  obtain ⟨v, hv, hv1, hvin, hvout⟩ := exists_capField hΦ hdisj hclosed hφL
  -- the angle of the coordinate map along the ends
  choose m k g hg hturn hclass using fun i => d.exists_monomial i j
  set F : Fin P.numEnds → (Fin 3 → ℝ) → ℝ := fun i y =>
    m i * B i y 0 + k i * B i y 1 + g i (torusCover (B i y)) with hFdef
  have hFs : ∀ i, ContDiff ℝ ∞ (F i) := fun i =>
    ((contDiff_const.mul ((contDiff_apply ℝ ℝ 0).comp (B i).contDiff)).add
      (contDiff_const.mul ((contDiff_apply ℝ ℝ 1).comp (B i).contDiff))).add
      (contMDiff_iff_contDiff.1
        (((hg i).comp contMDiff_torusCover).comp (B i).contDiff.contMDiff))
  set mm : Fin P.numEnds → Fin 2 → ℝ := fun i => ![(s i : ℝ) * m i, k i] with hmmdef
  have hcover : ∀ (a c : ℤ) (z : Fin 3 → ℝ),
      torusCover (z + ![(a : ℝ), c, 0]) = torusCover z := fun a c z => by
    have hexp : ∀ (l : ℤ) (t : ℝ),
        Circle.exp (2 * Real.pi * (t + l)) = Circle.exp (2 * Real.pi * t) :=
      fun l t => Circle.exp_eq_exp.2 ⟨l, by ring⟩
    simp [torusCover, hexp]
  have hm : ∀ i a y, F i (y + bb i a) = F i y + mm i a := by
    intro i a y
    have h0 : B i (y + bb i 0) = B i y + ![(s i : ℝ), ((0 : ℤ) : ℝ), 0] := by
      rw [map_add, show bb i 0 = (s i : ℝ) • p₀ i from rfl, map_smul, hp₀,
        ContinuousLinearEquiv.apply_symm_apply]
      congr 1
      funext c
      fin_cases c <;> simp
    have h1 : B i (y + bb i 1) = B i y + ![((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ), 0] := by
      rw [map_add, show bb i 1 = p₁ i from rfl, hp₁, ContinuousLinearEquiv.apply_symm_apply]
      congr 1
      funext c
      fin_cases c <;> simp
    fin_cases a
    · show F i (y + bb i 0) = _
      simp only [hFdef, h0, hcover]
      simp [hmmdef]
      ring
    · show F i (y + bb i 1) = _
      simp only [hFdef, h1, hcover]
      simp [hmmdef]
      ring
  -- the field of the cap
  set u' : P.Field := fun x => ∑ l, v x l • e l x with hu'def
  have hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) P.carrier) :=
    ContMDiff.sum_section fun l _ =>
      ((contMDiff_pi_space.1 hv) l).smul_section (contMDiff_totalSpace_of_isLocalFrameOn he l)
  have hv2 : ∀ x, ∑ l, v x l ^ 2 = 1 := fun x => by
    rw [← hv1 x]
    simp [dotProduct, pow_two]
  have hdir : direction he u' = v := funext fun x => direction_sum_smul he (hv2 x)
  have hu'0 : ∀ x, u' x ≠ 0 := fun x h0 => by
    have h := congrFun hdir x
    have hz : direction he u' x = 0 := by
      funext l
      simp [direction, h0]
    rw [hz] at h
    simpa [← h] using hv2 x
  set D := fun i (y : Fin 3 → ℝ) =>
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endCollar i) y :
      (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) with hDdef
  have hej : ∀ i, ∀ z : Fin 3 → ℝ, -(1 / 2) < z 2 → ∀ l,
      (e l (P.endCollar i z) : EuclideanSpace ℝ (Fin 3)) =
        D i z (B i (axisRotation (φ i ((B i).symm z)) l)) := by
    intro i z hz l
    set y := (B i).symm z with hydef
    have hy : B i y = z := (B i).apply_symm_apply z
    have hc := mfderiv_comp y ((contMDiffAt_end (fun ℓ => P.isTorusCollar_endCollar i ℓ)
      (B i y)).mdifferentiableAt (by simp)) ((B i).differentiableAt.mdifferentiableAt)
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at hc
    have h := hframe i y (by rwa [hydef, hBs]) l
    rw [show P.endMap i (B i) y = P.endCollar i z by rw [endMap, hy]] at h
    refine h.trans ?_
    conv_rhs => rw [pi_eq_sum_univ' (axisRotation (φ i y) l)]
    rw [map_sum (B i)]
    refine Eq.trans ?_ (map_sum (D i z) _ _).symm
    refine Finset.sum_congr rfl fun a _ => Eq.trans ?_
      (((congrArg (D i z) (map_smul (B i) _ _))).trans (map_smul (D i z) _ _)).symm
    refine congrArg (axisRotation (φ i y) l a • ·) ?_
    refine (DFunLike.congr_fun hc (Pi.single a 1)).trans ?_
    show D i (B i y) (B i (Pi.single a 1)) = _
    rw [hy]
  obtain ⟨k₀, hk₀⟩ := d.exists_int_degree_sub hu he ho hu' hu'0 (c := 1 / 4)
    (fun i z hz a ha => ⟨B i (axisRotation (φ i ((B i).symm z)) a), by
      rw [hB, axisRotation_eq]
      fin_cases a <;> simp at ha ⊢, hej i z (by linarith) a⟩)
    (fun i => ⟨B i (Pi.single 0 1), by simp [hB], fun z hz => ⟨1, one_pos, by
      set x := P.endCollar i z
      set y := (B i).symm z
      have hy2 : 1 / 4 < y 2 := hz.trans_eq (hBs i z).symm
      have hvx : v x = capVector (φ i y) (y 2) := by
        rw [← hvin i y, show P.endMap i (B i) y = x by simp [endMap, x, y]]
      have h1 : capRadius (y 2) = 1 := by
        simp [capRadius, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * y 2 by linarith)]
      have h2 : capHeight (y 2) = 0 := by
        simpa [capVector] using capVector_two_of_le 0 hy2.le
      show ∑ l, v x l • (e l x : EuclideanSpace ℝ (Fin 3)) = (1 : ℝ) • D i z (B i (Pi.single 0 1))
      have hlt : -(1 / 2) < z 2 := by linarith
      have hvec : ∑ l, v x l • B i (axisRotation (φ i y) l) = B i (Pi.single 0 1) := by
        refine (Finset.sum_congr rfl fun l _ => (map_smul (B i) (v x l) _).symm).trans
          ((map_sum (B i) _ _).symm.trans (congrArg (B i) ?_))
        funext c
        fin_cases c <;> simp [Fin.sum_univ_three, hvx, capVector, h1, h2, axisRotation_eq]
        · linear_combination Real.cos_sq_add_sin_sq (φ i y)
        · ring
      simp only [x, hej i z hlt]
      rw [one_smul]
      exact ((Finset.sum_congr rfl fun l _ => (map_smul (D i z) _ _).symm).trans
        (map_sum (D i z) _ _).symm).trans (congrArg (D i z) hvec)⟩⟩) j
  have hK : IsCompact ((⋃ i, P.torusEnd i '' {p | 0 < p.2})ᶜ ∪
      ⋃ i, P.torusEnd i '' (univ ×ˢ Icc 0 (1 / 4))) :=
    P.isCompact_compl.union (isCompact_iUnion fun i =>
      (isCompact_univ.prod isCompact_Icc).image (P.torusEnd i).continuous)
  have hu'2 : ∀ x ∉ (⋃ i, P.torusEnd i '' {p | 0 < p.2})ᶜ ∪
      ⋃ i, P.torusEnd i '' (univ ×ˢ Icc 0 (1 / 4)), direction he u' x 2 = 0 := by
    intro x hx
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_iUnion] at hx
    obtain ⟨i, p, hp, rfl⟩ := hx.1
    obtain ⟨z, rfl⟩ := surjective_torusCover p
    have hz : 1 / 4 < z 2 := not_le.1 fun hle => hx.2 ⟨i, _, ⟨trivial, le_of_lt hp, hle⟩, rfl⟩
    rw [congrFun hdir, show P.torusEnd i (torusCover z) = P.endMap i (B i) ((B i).symm z) by
      simp [endMap, endCollar], hvin]
    exact capVector_two_of_le _ (by rw [hBs]; exact hz.le)
  have hcap := degree_eq_integral_of_horizontal P.orientation he ho he (d.contMDiff_circleMap j)
    hu' hu'0 hK hu'2
  rw [hdir, integral_sum_mul_areaComponent_cap he hΦ hdisj hclosed hφ2 hφL hframe hbpos hL
    (d.contMDiff_circleMap j) hFs (fun i y => hturn i (B i y)) hm hv hvin hvout] at hcap
  -- the values of the coordinate on the circles
  obtain ⟨γ, hγ⟩ := exists_addEquiv_isWindingHom_circle
  obtain ⟨t, ht⟩ := odd_winding_circleGenerator (α := γ)
  have hp := hγ.comp_continuousMap (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle))
  have hq := hγ.comp_continuousMap (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle))
  have hval : ∀ i, b.coord j (P.classMap (integralH1.map (P.torus i) (torusLoop 0))) =
      m i * (2 * t + 1) ∧
      b.coord j (P.classMap (integralH1.map (P.torus i) (torusLoop 1))) = k i * (2 * t + 1) := by
    intro i
    have hzero : ∀ (f : C(Torus, Circle)) (c : C(Circle, Torus)),
        γ (integralH1.map f (integralH1.map c integralH1.circleGenerator)) =
          γ (integralH1.map (f.comp c) integralH1.circleGenerator) := fun f c => by
      rw [integralH1.map_comp_apply]
    have hl : ∀ c : C(Circle, Torus),
        b.coord j (P.classMap (integralH1.map (P.torus i)
          (integralH1.map c integralH1.circleGenerator))) =
        m i * γ (integralH1.map ((⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)).comp c)
            integralH1.circleGenerator) +
          k i * γ (integralH1.map ((⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)).comp c)
            integralH1.circleGenerator) := fun c => by
      rw [hclass i _ _ hp hq, ← hzero, ← hzero]
      rfl
    constructor
    · refine (hl ⟨fun z => (z, 1), by fun_prop⟩).trans ?_
      rw [show (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)).comp ⟨fun z => (z, 1), by fun_prop⟩ =
          ContinuousMap.id _ from rfl, integralH1.map_id,
        show (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)).comp ⟨fun z => (z, 1), by fun_prop⟩ =
          ContinuousMap.const _ 1 from rfl, integralH1.map_const]
      simp [ht]
    · refine (hl ⟨fun z => (1, z), by fun_prop⟩).trans ?_
      rw [show (⟨Prod.fst, continuous_fst⟩ : C(Torus, Circle)).comp ⟨fun z => (1, z), by fun_prop⟩ =
          ContinuousMap.const _ 1 from rfl, integralH1.map_const,
        show (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)).comp ⟨fun z => (1, z), by fun_prop⟩ =
          ContinuousMap.id _ from rfl, integralH1.map_id]
      simp [ht]
  -- integers
  set r : Fin P.numEnds → ℤ := fun i =>
    (if 0 < p₀ i 0 * p₁ i 1 - p₀ i 1 * p₁ i 0 then -(N i 1 * m i) else -(N i 0 * k i)) -
      t * (N i 0 * k i + N i 1 * m i) with hr
  refine ⟨k₀ + ∑ i, r i, ?_⟩
  have hcoord : (b.coord j (P.capClass N) : ℝ) =
      ∑ i, ((N i 0 : ℝ) * k i + N i 1 * m i) * (2 * t + 1) := by
    simp only [capClass, map_sum, map_add, map_zsmul, (hval _).1, (hval _).2, smul_eq_mul]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i, φ i (bb i 0) * mm i 1 - φ i (bb i 1) * mm i 0 =
      (2 * Real.pi) * (((N i 0 : ℝ) * k i + N i 1 * m i) * (2 * t + 1) + 2 * r i) := fun i => by
    rw [(hφb i).1, (hφb i).2]
    by_cases h : 0 < p₀ i 0 * p₁ i 1 - p₀ i 1 * p₁ i 0
    · have hsi : s i = 1 := if_pos h
      simp only [hr, hmmdef, hsi, if_pos h, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    · have hsi : s i = -1 := if_neg h
      simp only [hr, hmmdef, hsi, if_neg h, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← hcoord, ← Finset.mul_sum] at hcap
  have hd : d.degree u j = IsTuraevClass.degree P.orientation he (d.circleMap j) u' + k₀ := by
    linarith
  rw [hd, hcap]
  push_cast
  field_simp
  ring

end TorusManifold

end SeibergWitten.TorsionSide

end
