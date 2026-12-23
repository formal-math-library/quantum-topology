import Canon.Lemmas.Skein.Curl.Mirror
import Canon.Lemmas.Skein.Kauffman.Basic

/-!
# The relation removing a trivial component, from a curl

In the module of the skein and framing relations of an oriented `3`-manifold, the class of a framed
link with a trivial framed knot beside one of its bands is `(a + a⁻¹) x⁻¹ - 1` times the class of
the link.  The relation is a consequence of the two defining relations: put a curl on a flat strip
of a band of the link.  The curl, the curl with the other strand on top, the bump with the loop of
the curl and the detour form a Kauffman quadruple; the two curls are the link with one positive and
one negative twist of the framing, and the bump and the detour are isotopic to the link.

The flat strip is the one on which a positive twist of the framing is made
(`Skein.IsFramingTwist`), so the statement is for the first link of such a twist.

## Main statements

* `Skein.StripSurgery.isKauffmanQuadruple_surgery`: Kauffman quadruples from pictures in a
  smaller ball of `ℝ³`, by surgery along a wide flat strip.
* `Skein.StripSurgery.kauffman_mk_surgeryLink_curlLoop`: in the module of the skein and framing
  relations the surgery along the bump with the round loop of the curl has the class
  `(a + a⁻¹) x⁻¹ - 1` times the class of the surgery along the flat strip.
* `Skein.KauffmanLinkModule.exists_isTrivialUnion_mk_eq`: a framed link on which a twist of the
  framing can be made is isotopic to a framed link `L₁` with a union `L₁'` with a trivial framed
  knot such that `[L₁'] = ((a + a⁻¹) x⁻¹ - 1) [L₁]`, for all rings and units.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace StripSurgery

variable {n m : ℕ} {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {t₀ c e : ℝ}

/-- A band of a standard picture which, in a smaller ball `α` of the standard ball, is a piece of
the strip `S` run through lengthwise, is in the manifold a piece of a band of the surgery along
`S` run through lengthwise. -/
theorem isCrossStrip_surgery (h : IsWide I o b φ i₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsStripOn 1 S ℓ) {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ S (t₁ + c₁ * t, e₁ * s) = α (σ (t, s))) :
    IsCrossStrip (surgery b φ i₀ t₀ c e S ℓ) (fun p => φ (α p)) σ := by
  obtain ⟨t₁, c₁, e₁, hc₁, he₁, hov⟩ := hσ
  refine ⟨Fin.castAdd m i₀, t₀ + c * t₁, c * c₁, e * e₁, mul_ne_zero h.c_ne hc₁, ?_,
    fun t ht s hs => ?_⟩
  · rw [abs_mul, h.abs_e, he₁, one_mul]
  · obtain ⟨hmem, heq⟩ := hov t ht s hs
    have hes : e₁ * s ∈ Icc (-1 : ℝ) 1 := by
      apply abs_le.1
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hs
    have key := surgery_strip_apply h hS.flat (ℓ := ℓ) hmem hes
    change _ = φ (α (σ (t, s)))
    rw [← heq, ← key]
    congr 2 <;> ring

/-- **Kauffman quadruples by surgery.**  Let `Sp`, `Sm`, `S0`, `Si` (with loops) be pairwise
disjoint embedded bands of the standard ball which, in a smaller oriented ball `α`, are the
standard crossing, the crossing with the other strand on top and the two smoothings, agree
outside it, and such that the two bands of each crossing are pieces of the strip `Sp`,
respectively `Sm`, run through lengthwise.  Then the surgeries along them form a Kauffman
quadruple. -/
theorem isKauffmanQuadruple_surgery [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) {mp mm m0 mi : ℕ}
    {Sp Sm S0 Si : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓp : Fin mp → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓm : Fin mm → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ0 : Fin m0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓi : Fin mi → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : IsStripOn 1 Sp ℓp) (hm : IsStripOn 1 Sm ℓm) (h0 : IsStripOn 1 S0 ℓ0)
    (hi : IsStripOn 1 Si ℓi)
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : IsOrientedBall o fun p => φ (α p)) (hsub : α '' standardBall ⊆ standardBall)
    (hover : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sp (t₁ + c₁ * t, e₁ * s) = α (overStrip (t, s)))
    (hunder : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sp (t₁ + c₁ * t, e₁ * s) = α (underStrip (t, s)))
    (hover' : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sm (t₁ + c₁ * t, e₁ * s) = α (oppositeOverStrip (t, s)))
    (hunder' : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sm (t₁ + c₁ * t, e₁ * s) = α (oppositeUnderStrip (t, s)))
    (hpin : stripSet Sp ℓp ∩ α '' standardBall = α '' (crossingTangle ∩ standardBall))
    (hmin : stripSet Sm ℓm ∩ α '' standardBall = α '' (oppositeCrossingTangle ∩ standardBall))
    (h0in : stripSet S0 ℓ0 ∩ α '' standardBall = α '' (zeroSmoothing ∩ standardBall))
    (hiin : stripSet Si ℓi ∩ α '' standardBall = α '' (inftySmoothing ∩ standardBall))
    (hpm : stripSet Sp ℓp \ α '' standardBall = stripSet Sm ℓm \ α '' standardBall)
    (hp0 : stripSet Sp ℓp \ α '' standardBall = stripSet S0 ℓ0 \ α '' standardBall)
    (hpi : stripSet Sp ℓp \ α '' standardBall = stripSet Si ℓi \ α '' standardBall) :
    IsKauffmanQuadruple o (surgeryLink h hp) (surgeryLink h hm) (surgeryLink h h0)
      (surgeryLink h hi) := by
  have hin : ∀ {k : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓ' : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS' : IsStripOn 1 S' ℓ')
      {P : Set (EuclideanSpace ℝ (Fin 3))},
      stripSet S' ℓ' ∩ α '' standardBall = α '' P →
      (surgeryLink h hS' : Set M) ∩ (fun p => φ (α p)) '' standardBall =
        (fun p => φ (α p)) '' P := by
    intro k S' ℓ' hS' P hP
    rw [← image_image φ α, ← image_image φ α, ← hP]
    exact bandSet_surgery_inter h hS' hsub
  have hout : ∀ {k : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓ' : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS' : IsStripOn 1 S' ℓ'),
      (surgeryLink h hS' : Set M) \ (fun p => φ (α p)) '' standardBall =
        (bandSet b \ φ '' standardBall) ∪ φ '' (stripSet S' ℓ' \ α '' standardBall) := by
    intro k S' ℓ' hS'
    rw [← image_image φ α]
    exact bandSet_surgery_diff h hS' hsub
  refine ⟨fun p => φ (α p), hα,
    ⟨n + mp, surgery b φ i₀ t₀ c e Sp ℓp, isBandFamily_surgery h hp, rfl,
      isCrossStrip_surgery h hp hover, isCrossStrip_surgery h hp hunder⟩,
    ⟨n + mm, surgery b φ i₀ t₀ c e Sm ℓm, isBandFamily_surgery h hm, rfl,
      isCrossStrip_surgery h hm hover', isCrossStrip_surgery h hm hunder'⟩,
    hin hp hpin, hin hm hmin, hin h0 h0in, hin hi hiin, ?_, ?_, ?_⟩
  · rw [hout hp, hout hm, hpm]
  · rw [hout hp, hout h0, hp0]
  · rw [hout hp, hout hi, hpi]

/-- The bump misses the open diamond of the loops of the curl. -/
theorem bump_diamond_le : ∀ p ∈ stripSet Curl.bump
    (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
    1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4| :=
  fun _ hp => Curl.le_of_mem_stripSet_bump _ hp

/-- The bump and the round loop of the curl are disjoint embedded bands of the standard cube. -/
theorem isStripOn_bump_curlLoop_one :
    IsStripOn 1 Curl.bump (fun _ : Fin 1 => Curl.curlLoop 1) :=
  Curl.isStripOn_curlLoop (Curl.isStripOn_bump Fin.elim0) bump_diamond_le ⟨zero_le_one, le_rfl⟩

/-- The surgery along the bump with the round loop of the curl is the union of the surgery along
the bump and a trivial framed knot. -/
theorem isTrivialUnion_surgery_bump [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) :
    IsTrivialUnion o (surgeryLink h (Curl.isStripOn_bump Fin.elim0))
      (surgeryLink h isStripOn_bump_curlLoop_one) :=
  isTrivialUnion_surgery h (Curl.isStripOn_bump Fin.elim0) isStripOn_bump_curlLoop_one
    (h.isOrientedBall.comp_euclidean Curl.isOrientedBall_curlLoopChart
      Curl.curlLoopChart_image_subset) Curl.curlLoopChart_image_subset
    (Curl.disjoint_curlLoopChart bump_diamond_le) (Curl.stripSet_curlLoop_one _ _)

/-- **The curl relation.**  In the module of the skein and framing relations of an oriented
`3`-manifold, the surgery along the bump with the round loop of the curl has the class
`(a + a⁻¹) x⁻¹ - 1` times the class of the surgery along the flat strip: the curl, the curl with the
other strand on top, the bump with the loop and the detour form a Kauffman quadruple, the two curls
have the classes `a` and `a⁻¹` times the class of the surgery along the flat strip, and the bump and
the detour have its class. -/
theorem kauffman_mk_surgeryLink_curlLoop [T2Space M] (h : IsWide I o b φ i₀ t₀ c e) (R : Type*)
    [CommRing R] (a x : Rˣ) :
    KauffmanLinkModule.mk o R a x (surgeryLink h isStripOn_bump_curlLoop_one) =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        KauffmanLinkModule.mk o R a x (surgeryLink h (isStripOn_flat Fin.elim0)) := by
  set ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := Fin.elim0 with hℓ
  have hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' →
      KauffmanLinkModule.mk o R a x L = KauffmanLinkModule.mk o R a x L' :=
    fun _ _ hL => KauffmanLinkModule.mk_eq_mk_of_isotopic o R a x hL
  have htw : ∀ L L' : FramedLink I M, IsFramingTwist o L L' →
      KauffmanLinkModule.mk o R a x L' = (a : R) • KauffmanLinkModule.mk o R a x L :=
    fun _ _ hL => KauffmanLinkModule.mk_eq_smul_mk o R a x hL
  have hZ := Curl.isStripOn_bump ℓ
  have hZ0 : IsStripOn 1 Curl.bump (fun _ : Fin 1 => Curl.curlLoop 0) :=
    Curl.isStripOn_curlLoop hZ bump_diamond_le ⟨le_rfl, zero_le_one⟩
  -- the quadruple
  have hq : IsKauffmanQuadruple o (surgeryLink h (Curl.isStripOn_curl ℓ))
      (surgeryLink h (Curl.isStripOn_curlMirror ℓ)) (surgeryLink h hZ0)
      (surgeryLink h (Curl.isStripOn_detour ℓ)) :=
    isKauffmanQuadruple_surgery h (Curl.isStripOn_curl ℓ) (Curl.isStripOn_curlMirror ℓ) hZ0
      (Curl.isStripOn_detour ℓ)
      (h.isOrientedBall.comp_euclidean Curl.isOrientedBall_crossChart
        Curl.crossChart_image_subset) Curl.crossChart_image_subset
      ⟨-(4 / 5), 1 / 80, 1, by norm_num, by norm_num, Curl.curl_over⟩
      ⟨0, 1 / 80, -1, by norm_num, by norm_num, Curl.curl_under⟩
      ⟨0, 1 / 80, -1, by norm_num, by norm_num, Curl.curlMirror_over⟩
      ⟨-(4 / 5), 1 / 80, 1, by norm_num, by norm_num, Curl.curlMirror_under⟩
      (Curl.curl_inter ℓ) (Curl.curlMirror_inter ℓ) Curl.bump_inter (Curl.detour_inter ℓ)
      (Curl.curl_diff_eq_curlMirror_diff ℓ) (Curl.curl_diff_eq_bump_diff ℓ)
      (Curl.curl_diff_eq_detour_diff ℓ)
  have hrel := KauffmanLinkModule.mk_add_mk_eq o R a x hq
  -- the curl is the link with a positive twist
  have hK : KauffmanLinkModule.mk o R a x (surgeryLink h (Curl.isStripOn_curl ℓ)) =
      (a : R) • KauffmanLinkModule.mk o R a x (surgeryLink h (isStripOn_flat ℓ)) := by
    have h1 : ∀ t, 2 ≤ t → twistAngle t = ((1 : ℤ) : ℝ) * (2 * Real.pi) := fun t ht => by
      rw [twistAngle_of_ge (by linarith)]
      push_cast
      ring
    have key := apply_surgeryLink_angleStrip h hiso htw ℓ contDiff_twistAngle
      (fun t ht => twistAngle_of_le (by linarith)) h1
    rw [zpow_one] at key
    rw [← key]
    exact hiso _ _ ((Curl.stripIsotopic_curl ℓ).isotopic h (Curl.isStripOn_curl ℓ) _)
  -- the curl with the other strand on top is the link with a negative twist
  have hKm : KauffmanLinkModule.mk o R a x (surgeryLink h (Curl.isStripOn_curlMirror ℓ)) =
      ((a⁻¹ : Rˣ) : R) • KauffmanLinkModule.mk o R a x (surgeryLink h (isStripOn_flat ℓ)) := by
    have h1 : ∀ t, 2 ≤ t → -twistAngle t = ((-1 : ℤ) : ℝ) * (2 * Real.pi) := fun t ht => by
      rw [twistAngle_of_ge (by linarith)]
      push_cast
      ring
    have key := apply_surgeryLink_angleStrip h hiso htw ℓ contDiff_twistAngle.neg
      (fun t ht => by rw [twistAngle_of_le (by linarith), neg_zero]) h1
    rw [zpow_neg_one] at key
    rw [← key]
    exact hiso _ _ ((Curl.stripIsotopic_curlMirror ℓ).isotopic h (Curl.isStripOn_curlMirror ℓ) _)
  -- the bump with the loop, and the detour
  have hZ01 : KauffmanLinkModule.mk o R a x (surgeryLink h hZ0) =
      KauffmanLinkModule.mk o R a x (surgeryLink h isStripOn_bump_curlLoop_one) :=
    hiso _ _ ((Curl.stripIsotopic_curlLoop hZ bump_diamond_le).isotopic h hZ0 _)
  have hD : KauffmanLinkModule.mk o R a x (surgeryLink h (Curl.isStripOn_detour ℓ)) =
      KauffmanLinkModule.mk o R a x (surgeryLink h (isStripOn_flat ℓ)) :=
    hiso _ _ ((Curl.stripIsotopic_detour ℓ).isotopic h (Curl.isStripOn_detour ℓ)
      (isStripOn_flat ℓ))
  rw [hK, hKm, hZ01, hD] at hrel
  -- solve for the class of the bump with the loop
  have hx : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  have := congrArg (fun v => ((x⁻¹ : Rˣ) : R) • v) hrel
  simp only [smul_smul, hx, one_smul, smul_add] at this
  rw [sub_smul, one_smul, add_mul, add_smul, eq_sub_iff_add_eq, ← this, mul_comm (a : R),
    mul_comm ((a⁻¹ : Rˣ) : R)]

end StripSurgery

namespace KauffmanLinkModule

/-- **A trivial component beside a band.**  Let a positive twist of the framing be possible on
the framed link `L` of an oriented `3`-manifold, that is, let a band of `L` run through a
coordinate cube as the flat strip.  Then `L` is isotopic to a framed link `L₁` which has a union
`L₁'` with a trivial framed knot such that, in the module of the skein and framing relations over
every commutative ring at all units `a`, `x`, the relation `[L₁'] = ((a + a⁻¹) x⁻¹ - 1) [L₁]`
removing the trivial component holds.  The links are the link with a bump on the flat strip, and the
bump with the loop of a curl beside it. -/
theorem exists_isTrivialUnion_mk_eq [T2Space M] (o : Manifold.Orientation I M)
    {L L₂ : FramedLink I M} (hL : IsFramingTwist o L L₂) :
    ∃ L₁ L₁' : FramedLink I M, L₁.IsotopicB L ∧ IsTrivialUnion o L₁ L₁' ∧
      ∀ (R : Type*) [CommRing R] (a x : Rˣ), mk o R a x L₁' =
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x L₁ := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hstrip⟩, hin, -, -⟩ := hL
  obtain ⟨b', i₀, t₀, c, e, hw, hset⟩ := StripSurgery.exists_isWide hb hφ hstrip (hLb ▸ hin)
  have e1 : L = StripSurgery.surgeryLink hw (StripSurgery.isStripOn_flat Fin.elim0) :=
    FramedLink.ext (by rw [StripSurgery.coe_surgeryLink_flat, hset, hLb])
  have hZF : (StripSurgery.surgeryLink hw (Curl.isStripOn_bump Fin.elim0)).IsotopicB L := by
    rw [e1]
    exact (Curl.stripIsotopic_bump Fin.elim0).isotopic hw (Curl.isStripOn_bump Fin.elim0)
      (StripSurgery.isStripOn_flat Fin.elim0)
  refine ⟨_, _, hZF, StripSurgery.isTrivialUnion_surgery_bump hw, fun R _ a x => ?_⟩
  rw [StripSurgery.kauffman_mk_surgeryLink_curlLoop hw R a x, mk_eq_mk_of_isotopic o R a x hZF, e1]

end KauffmanLinkModule

end Skein
