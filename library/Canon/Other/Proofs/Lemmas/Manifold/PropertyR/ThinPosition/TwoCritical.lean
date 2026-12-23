import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Embedding
import Canon.Other.Proofs.Lemmas.Knot.OneMaximum
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Exchange.LevelCircle
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.LevelCount

/-!
# Knots with two critical heights

A knot with only two critical points of the height lies, with the ray through some point of the
unit sphere left out, in the product of a plane with a line, where it has one maximum. So it is
an unknot there, and its image is that of a round circle, which may be taken on one level.

## Main results

* `Canon.ThinPosition.isUnknotInSphere_of_ncard_critical_eq_two`
* `Canon.ThinPosition.isUnknotInSphere_of_levelCount_eq_two`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {K : Knot}

/-- A function with a critical point at which its composite with the height of a logarithmic
radius has a non-zero second derivative has one there itself. -/
private lemma deriv_deriv_ne_zero_of_levelHeight {f : ℝ → ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : deriv f t = 0) (h2 : deriv (deriv fun u => levelHeight (f u)) t ≠ 0) :
    deriv (deriv f) t ≠ 0 := by
  intro h
  have hG : ContDiff ℝ ∞ (deriv levelHeight) := (contDiff_infty_iff_deriv.1 contDiff_levelHeight).2
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have e : (deriv fun u => levelHeight (f u)) = fun u => deriv levelHeight (f u) * deriv f u :=
    funext fun u => deriv_comp u (hasDerivAt_levelHeight _).differentiableAt
      (hf.differentiable (by simp) u)
  refine h2 ?_
  rw [e]
  refine ((((hG.differentiable (by simp) _).comp t
    (hf.differentiable (by simp) t)).hasDerivAt.mul
      (hf'.differentiable (by simp) t).hasDerivAt).deriv).trans ?_
  simp [h0, h]

/-- With two critical points the height has one local maximum a turn. -/
private lemma ncard_isLocalMax (hK : HasGenericHeight K) (h : (critical K).ncard = 2) :
    {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (height K) s}.ncard = 1 := by
  have hsub : {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (height K) s} ⊆ critical K :=
    fun s hs => ⟨hs.1, hs.2.deriv_eq_zero⟩
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (contDiff_height K).continuous.continuousOn
  obtain ⟨b, -, hb⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    (contDiff_height K).continuous.continuousOn
  have hper := periodic_height K
  have ha' : ∀ t, height K t ≤ height K (Int.fract a) := fun t => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [e, Int.fract, sub_eq_add_neg, ← Int.cast_neg]
    exact (ha (Ico_subset_Icc_self hy)).trans (by simpa using (hper.int_mul (-⌊a⌋) a).ge)
  have hb' : ∀ t, height K (Int.fract b) ≤ height K t := fun t => by
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [e, Int.fract, sub_eq_add_neg, ← Int.cast_neg]
    exact le_trans (by simpa using (hper.int_mul (-⌊b⌋) b).le) (hb (Ico_subset_Icc_self hy))
  have hamem : Int.fract a ∈ {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (height K) s} :=
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Eventually.of_forall ha'⟩
  have hbmem : Int.fract b ∈ critical K :=
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      IsLocalMin.deriv_eq_zero (Eventually.of_forall hb')⟩
  have hbnot : ¬ IsLocalMax (height K) (Int.fract b) := fun hmax => by
    have hpos := hK.deriv_deriv_pos_of_forall_le hbmem fun t _ => hb' t
    have hconst : height K =ᶠ[𝓝 (Int.fract b)] fun _ => height K (Int.fract b) :=
      hmax.mono fun t ht => le_antisymm ht (hb' t)
    rw [hconst.deriv.deriv_eq] at hpos
    simp at hpos
  have hfin : {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (height K) s}.Finite :=
    (finite_of_ncard_ne_zero (by omega)).subset hsub
  have hlt : {s ∈ Ico (0 : ℝ) 1 | IsLocalMax (height K) s}.ncard < (critical K).ncard :=
    ncard_lt_ncard (hsub.ssubset_of_ne fun e => hbnot (e ▸ hbmem).2)
      (finite_of_ncard_ne_zero (by omega))
  have := (ncard_pos hfin).2 ⟨_, hamem⟩
  omega

/-- A knot with only two critical points of the height is an unknot. -/
theorem isUnknotInSphere_of_ncard_critical_eq_two (hK : HasGenericHeight K)
    (h : (critical K).ncard = 2) : IsUnknotInSphere K.1.sphereImage := by
  obtain ⟨R, hR⟩ := exists_levelChart_of_curves (fun _ : Unit => K.curve) fun _ => K.1.smooth _
  set C := levelChart R
  let P : E3 → ℂ × ℝ := fun x => ((x 0 : ℂ) + x 1 * Complex.I, x 2)
  have hP : ContDiff ℝ ∞ P := by
    have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : E3 => x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact ((Complex.ofRealCLM.contDiff.comp (hx 0)).add
      ((Complex.ofRealCLM.contDiff.comp (hx 1)).mul contDiff_const)).prodMk (hx 2)
  let Q : E3 → E3 := fun x => SlabLink.point (C.symm x).1 (C.symm x).2
  let Ψ : E3 → E3 := fun x => C (P x)
  have hΨ : ContDiff ℝ ∞ Ψ := (contDiff_levelChart R).comp hP
  have hPpt : ∀ p : ℂ × ℝ, P (SlabLink.point p.1 p.2) = p := fun p => by
    simp [P, SlabLink.point, Complex.re_add_im]
  have hQΨ : LeftInverse Q Ψ := fun x => by
    show SlabLink.point (C.symm (C (P x))).1 (C.symm (C (P x))).2 = x
    rw [C.left_inv (show P x ∈ C.source from mem_univ _)]
    ext i
    fin_cases i <;> simp [P, SlabLink.point]
  have hΨQ : ∀ x ∈ C.target, Ψ (Q x) = x := fun x hx => by
    show C (P (SlabLink.point _ _)) = x
    rw [hPpt, C.right_inv hx]
  have hmem : ∀ x, Ψ x ∈ C.target := fun x => C.map_source (mem_univ _)
  have hQ : ∀ x ∈ C.target, ContDiffAt ℝ ∞ Q x := fun x hx => by
    have hs := (contDiffOn_levelChart_symm R).contDiffAt (C.open_target.mem_nhds hx)
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i <;> simp [Q, SlabLink.point]
    · exact Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_fst.comp x hs)
    · exact Complex.imCLM.contDiff.contDiffAt.comp x (contDiffAt_fst.comp x hs)
    · exact contDiffAt_snd.comp x hs
  have hd : ∀ x, Injective (fderiv ℝ Ψ x) := fun x a b hab => by
    have hid := fderiv_comp x ((hQ _ (hmem x)).differentiableAt (by simp))
      (hΨ.differentiable (by simp) x)
    rw [hQΨ.comp_eq_id, fderiv_id] at hid
    exact (congr($hid a)).trans ((congrArg _ hab).trans (congr($hid b)).symm)
  have hcurve : ∀ i t, K.1.curve i t ∈ C.target := fun i t => by
    have e : i = ⟨0, by rw [show K.1.numComponents = 1 from K.2]; exact one_pos⟩ := by
      apply Fin.ext
      have := i.2
      have : K.1.numComponents = 1 := K.2
      simp only
      omega
    subst e
    exact hR () t (hK.curve_ne_zero t)
  -- the knot in the plane times the line
  have hsm : ∀ i, ContDiff ℝ ∞ fun t => Q (K.1.curve i t) := fun i =>
    contDiff_iff_contDiffAt.2 fun t =>
      (hQ _ (hcurve i t)).comp t (K.1.smooth i).contDiffAt
  let L : Link :=
    { numComponents := K.1.numComponents
      curve := fun i t => Q (K.1.curve i t)
      smooth := hsm
      periodic := fun i t => congrArg Q (K.1.periodic i t)
      deriv_ne_zero := fun i t he => by
        refine K.1.deriv_ne_zero i t ?_
        rw [show K.1.curve i = Ψ ∘ fun t => Q (K.1.curve i t) from
          funext fun t => (hΨQ _ (hcurve i t)).symm, fderiv_comp_deriv t
          (hΨ.differentiable (by simp) _) ((hsm i).differentiable (by simp) t), he, map_zero]
      eq_imp := fun i j s t e => K.1.eq_imp i j s t
        ((hΨQ _ (hcurve i s)).symm.trans ((congrArg Ψ e).trans (hΨQ _ (hcurve j t)))) }
  let M : Knot := ⟨L, K.2⟩
  set f := Kontsevich.height ∘ M.curve with hf
  have hfsm : ContDiff ℝ ∞ f := M.1.contDiff_height _
  have hlev : ∀ t, levelHeight (f t) = height K t := fun t => by
    have e := height_chartMap R (C.symm (K.curve t))
    rw [chartMap, C.right_inv (hR () t (hK.curve_ne_zero t))] at e
    rw [height, e]
    rfl
  have hlev' : (fun u => levelHeight (f u)) = height K := funext hlev
  have hone : ∀ i : Fin M.1.numComponents,
      i = ⟨0, by rw [show M.1.numComponents = 1 from M.2]; exact one_pos⟩ := fun i =>
    Fin.ext (by have := i.2; have : M.1.numComponents = 1 := M.2; omega)
  have hM : M.1.IsMorse := fun i s hs => by
    obtain rfl := hone i
    refine deriv_deriv_ne_zero_of_levelHeight hfsm hs ?_
    have hs' : deriv (height K) s = 0 := by
      rw [← hlev']
      exact ((hasDerivAt_levelHeight _).comp s
        (hfsm.differentiable (by simp) s).hasDerivAt).deriv.trans (mul_eq_zero_of_right _ hs)
    exact (congrArg (fun g => deriv (deriv g) s) hlev').trans_ne (hK.simple s hs')
  have hmax : M.numMaxima = 1 := by
    rw [← ncard_isLocalMax hK h, Knot.numMaxima]
    refine congrArg Set.ncard (Set.ext fun s => and_congr_right fun _ => ?_)
    rw [← hlev']
    exact ⟨fun hs => hs.mono fun t ht => strictMono_levelHeight.monotone ht,
      fun hs => hs.mono fun t ht => strictMono_levelHeight.le_iff_le.1 ht⟩
  have hiso := (Knot.isUnknot_of_numMaxima_eq_one hM hmax).embedded hΨ hQΨ.injective hd
  have himg : (L.embedded hΨ hQΨ.injective hd).sphereImage = K.1.sphereImage := by
    simp only [Link.sphereImage, Link.image, Link.embedded]
    refine congrArg _ (iUnion_congr fun i => ?_)
    exact congrArg range (funext fun t => hΨQ _ (hcurve i t))
  have hA := Link.IsIsotopicUnoriented.areAmbientIsotopic_sphereImage hiso
  rw [himg] at hA
  -- the image of the round circle lies on one level
  set U := (Link.unlink 1).embedded hΨ hQΨ.injective hd with hU
  let γ : Circle → SphereThree := fun u =>
    toSphereThree (Ψ (SlabLink.point ((u : ℂ)) 0))
  suffices hγ : U.sphereImage = range γ by
    have hunk : IsUnknotInSphere (range γ) := by
      refine isUnknotInSphere_range_of_height_eq ?_ (fun u v huv => ?_) (r := levelHeight 0)
        ?_ ?_ fun u => ?_
      · refine continuous_toSphereThree.comp (hΨ.continuous.comp ?_)
        exact (SlabLink.contDiff_point contDiff_id contDiff_const).continuous.comp
          continuous_subtype_val
      · exact Subtype.ext (SlabLink.point_eq_iff.1
          (hQΨ.injective (isOpenEmbedding_toSphereThree.injective huv))).1
      · norm_num [levelHeight]
      · norm_num [levelHeight]
      · show (toSphereThree (C (P (SlabLink.point (u : ℂ) 0)))).1 3 = _
        rw [hPpt ((u : ℂ), 0)]
        exact height_chartMap R ((u : ℂ), 0)
    rw [hγ] at hA
    exact AreAmbientIsotopic.trans hunk (AreAmbientIsotopic.symm hA)
  have hcirc : ∀ t : ℝ, (Link.unlink 1).curve (0 : Fin 1) t =
      SlabLink.point (Circle.exp (2 * Real.pi * t) : ℂ) 0 := fun t => by
    ext j
    fin_cases j <;> simp [Link.unlink, Link.unitCircleAt, SlabLink.point, Circle.coe_exp,
      Complex.exp_re, Complex.exp_im]
  refine Set.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
    rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) i 0]
    exact congrArg (fun y => toSphereThree (Ψ y)) (hcirc t).symm
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    refine ⟨_, mem_iUnion.2 ⟨(0 : Fin 1), θ / (2 * Real.pi), rfl⟩, ?_⟩
    show toSphereThree (Ψ ((Link.unlink 1).curve (0 : Fin 1) _)) = _
    rw [hcirc, mul_div_cancel₀ θ Real.two_pi_pos.ne']

/-- If a level between a minimum and the maximum next above it meets a knot in two points, then
the knot is an unknot. -/
theorem isUnknotInSphere_of_levelCount_eq_two (hK : HasGenericHeight K) {s u c : ℝ}
    (hs : s ∈ critical K) (hu : u ∈ critical K) (hs₂ : 0 < deriv (deriv (height K)) s)
    (hu₂ : deriv (deriv (height K)) u < 0) (hsc : height K s < c) (hcu : c < height K u)
    (hgap : ∀ t ∈ critical K, height K t ∉ Ioo (height K s) (height K u))
    (hc : levelCount K c = 2) : IsUnknotInSphere K.1.sphereImage := by
  refine isUnknotInSphere_of_ncard_critical_eq_two hK ?_
  have hcr : ∀ t ∈ critical K, height K t ≠ c := fun t ht e => hgap t ht (e ▸ ⟨hsc, hcu⟩)
  have hne : s ≠ u := fun e => (e ▸ hsc).not_gt hcu
  obtain ⟨a, b, ha, hb, hsb⟩ := hK.exists_levels_beside hs
  obtain ⟨a', b', ha', hb', hub⟩ := hK.exists_levels_beside hu
  have key : ∀ x y : ℝ, (∀ t ∈ critical K, x ≤ height K t → height K t ≤ y → False) →
      x ≤ y → levelCount K x = levelCount K y :=
    fun x y hxy hle => levelCount_eq_of_forall hK.simple hle fun t ht hI => hxy t ht hI.1 hI.2
  have hb2 : levelCount K b = 2 := by
    rcases le_total b c with hbc | hcb
    · rw [key b c (fun t ht h₁ h₂ => hgap t ht ⟨hb.trans_le h₁, h₂.trans_lt hcu⟩) hbc, hc]
    · rw [← key c b (fun t ht h₁ h₂ => ?_) hcb, hc]
      rcases eq_or_ne t s with rfl | hts
      · linarith
      · exact hsb t ht hts ⟨by linarith, h₂⟩
  have ha2 : levelCount K a' = 2 := by
    rcases le_total c a' with hca | hac
    · rw [← key c a' (fun t ht h₁ h₂ => hgap t ht ⟨hsc.trans_le h₁, h₂.trans_lt ha'⟩) hca, hc]
    · rw [key a' c (fun t ht h₁ h₂ => ?_) hac, hc]
      rcases eq_or_ne t u with rfl | htu
      · linarith
      · exact hub t ht htu ⟨h₁, by linarith⟩
  have hbelow : levelCount K a = 0 := by
    have := (hK.levelCount_minimum hs ha hb hsb hs₂).2
    omega
  have habove : levelCount K b' = 0 := by
    have := (hK.levelCount_maximum hu ha' hb' hub hu₂).2
    omega
  have havoid : ∀ {x : ℝ}, levelCount K x = 0 → ∀ t, height K t ≠ x := fun {x} hx t e => by
    have hfin : {t ∈ Ico (0 : ℝ) 1 | height K t = x}.Finite := finite_level hK.simple x
    obtain ⟨y, hy, hty⟩ := (periodic_height K).exists_mem_Ico₀ one_pos t
    exact ((ncard_eq_zero hfin).1 hx).subset ⟨hy, hty.symm.trans e⟩
  have hside : ∀ t, a < height K t ∧ height K t < b' := fun t => by
    have hiv := intermediate_value_univ (f := height K)
    refine ⟨?_, ?_⟩
    · by_contra! hle
      obtain ⟨w, hw⟩ := hiv t s (contDiff_height K).continuous ⟨hle, ha.le⟩
      exact havoid hbelow w hw
    · by_contra! hle
      obtain ⟨w, hw⟩ := hiv u t (contDiff_height K).continuous ⟨hb'.le, hle⟩
      exact havoid habove w hw
  have heq : critical K = {s, u} := Set.Subset.antisymm (fun t ht => ?_)
    (insert_subset hs (singleton_subset_iff.2 hu))
  · rw [heq, ncard_pair hne]
  by_contra hout
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hout
  obtain ⟨hta, htb⟩ := hside t
  rcases le_or_gt (height K t) (height K s) with h₁ | h₁
  · exact hsb t ht hout.1 ⟨hta.le, by linarith⟩
  rcases le_or_gt (height K u) (height K t) with h₂ | h₂
  · exact hub t ht hout.2 ⟨by linarith, htb.le⟩
  exact hgap t ht ⟨h₁, h₂⟩

end Canon.ThinPosition

end
