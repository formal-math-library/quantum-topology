/-
The relation removing a trivial component beside a rectangle of a relative framed link.
-/
import Canon.Lemmas.Skein.Curl.Mirror
import Canon.Lemmas.Skein.Relative.ArcTwist
import Canon.Lemmas.Skein.RelativeKauffman.Basic

/-!
# The curl relation in the relative Kauffman skein module

In the relative Kauffman skein module of a region of an oriented three-manifold the relation
`L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` holds when the trivial knot lies beside a rectangle of `L`: put
a curl on a flat piece of the rectangle.  The curl, the curl with the other strand on top, the
bump with the loop of the curl and the detour form a Kauffman quadruple; the two curls are the
link with one twist of the framing and with one twist back, and the bump and the detour are
isotopic to the link.

## Main results

* `Skein.Directed.RelKauffmanSkeinModule.mk_eq_mk_of_eqvGen`: links joined by a chain of isotopies
  of bands have the same class.
* `Skein.ArcSurgery.isRelKauffmanQuadruple_surgery`,
  `Skein.ArcSurgery.isRelFramingTwist_surgery`: Kauffman quadruples and twists of the framing by
  surgery on a rectangle.
* `Skein.ArcSurgery.mk_surgery_bump_curlLoop`: the curl relation.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m m' : ℕ} {ξ : Fin k → ℝ → W}

namespace Directed.RelKauffmanSkeinModule

/-- Relative framed links joined by a chain of isotopies of bands between subsets have the same
class in the relative Kauffman skein module. -/
theorem mk_eq_mk_of_eqvGen (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (a x : Rˣ)
    {L L' : Directed.RelLink I N ξ}
    (h : Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L.1 L'.1) :
    mk o N ξ R a x L = mk o N ξ R a x L' := by
  classical
  let f : Set W → Directed.RelKauffmanSkeinModule o N ξ R a x :=
    fun S => if hS : Directed.IsRelLink I N ξ S then mk o N ξ R a x ⟨S, hS⟩ else 0
  have key : ∀ S S' : Set W, Relation.EqvGen (Directed.RelBandIsotopic I N ξ) S S' →
      f S = f S' := by
    intro S S' hS
    induction hS with
    | refl S => rfl
    | symm S S' _ ih => exact ih.symm
    | trans S S' S'' _ _ ih ih' => exact ih.trans ih'
    | rel S S' hS =>
      obtain ⟨n, m, b, a₁, -, -, hp, e, e'⟩ := id hS
      have h0 : Directed.IsRelLink I N ξ S :=
        ⟨n, m, b 0, a₁ 0, hp 0 ⟨le_rfl, zero_le_one⟩, e⟩
      have h1 : Directed.IsRelLink I N ξ S' :=
        ⟨n, m, b 1, a₁ 1, hp 1 ⟨zero_le_one, le_rfl⟩, e'⟩
      simp only [f, dif_pos h0, dif_pos h1]
      exact mk_eq_mk_of_relIsotopic o N ξ R a x hS
  have hL := key _ _ h
  simpa only [f, dif_pos L.2, dif_pos L'.2] using hL

end Directed.RelKauffmanSkeinModule

namespace ArcSurgery

open StripSurgery

variable {o : Manifold.Orientation I W} {b : Fin n → ℝ × ℝ → W} {a₀ : Fin m → ℝ × ℝ → W}
  {φ : EuclideanSpace ℝ (Fin 3) → W} {j₀ : Fin m} {t₀ c e : ℝ}

/-- The relative framed link of the surgery along a strip and loops of the standard ball. -/
def surgeryRelLink (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsStripOn 1 S ℓ) : Directed.RelLink I N ξ :=
  ⟨surgerySet b a₀ φ j₀ t₀ c e S ℓ, isRelLink_surgerySet h hS⟩

/-- Surgeries along strips and loops joined by a family of germs of strips are joined by a chain
of isotopies of bands. -/
theorem eqvGen_surgerySet (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e)
    {S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ₀ ℓ₁ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hiso : StripIsotopic S₀ ℓ₀ S₁ ℓ₁)
    (h0 : IsStripOn 1 S₀ ℓ₀) (h1 : IsStripOn 1 S₁ ℓ₁) :
    Relation.EqvGen (Directed.RelBandIsotopic I N ξ) (surgerySet b a₀ φ j₀ t₀ c e S₀ ℓ₀)
      (surgerySet b a₀ φ j₀ t₀ c e S₁ ℓ₁) := by
  have p0 := isRelLinkParam_surgery h h0
  have p1 := isRelLinkParam_surgery h h1
  obtain ⟨S, ℓ, hS, hend, hℓ, hgerm, rfl, rfl, rfl, rfl⟩ := hiso
  obtain ⟨δ, hδ, hm⟩ := h.exists_margin
  exact eqvGen_relBandIsotopic_of_germ_family (b := fun u => bands b φ (ℓ u))
    (a := fun u => arcs a₀ φ j₀ t₀ c e (S u)) (contMDiff_bands h hℓ) (contMDiffOn_arcs h hS hend)
    hδ (fun u hu => isRelLinkParamOn_surgery h hm zero_le_one (hgerm u hu)) p0 p1

/-- Surgeries along strips and loops joined by a family of germs of strips have one class in the
relative Kauffman skein module. -/
theorem kauffman_mk_surgery_eq (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e) (R : Type*) [CommRing R]
    (a x : Rˣ) {S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ₀ ℓ₁ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hiso : StripIsotopic S₀ ℓ₀ S₁ ℓ₁)
    (h0 : IsStripOn 1 S₀ ℓ₀) (h1 : IsStripOn 1 S₁ ℓ₁) :
    Directed.RelKauffmanSkeinModule.mk o N ξ R a x (surgeryRelLink h h0) =
      Directed.RelKauffmanSkeinModule.mk o N ξ R a x (surgeryRelLink h h1) :=
  Directed.RelKauffmanSkeinModule.mk_eq_mk_of_eqvGen o R a x (eqvGen_surgerySet h hiso h0 h1)

/-- **Kauffman quadruples by surgery on a rectangle.**  Strips and loops of the standard ball
which are, in a smaller oriented ball `α`, the two crossings and the two smoothings and which
agree outside it give, by surgery, a Kauffman quadruple of relative framed links. -/
theorem isRelKauffmanQuadruple_surgery (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e)
    {mp mm m0 mi : ℕ} {Sp Sm S0 Si : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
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
    Directed.IsRelKauffmanQuadruple o N ξ (surgeryRelLink h hp).1 (surgeryRelLink h hm).1
      (surgeryRelLink h h0).1 (surgeryRelLink h hi).1 := by
  have hin : ∀ {k' : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓ' : Fin k' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS' : IsStripOn 1 S' ℓ')
      {P : Set (EuclideanSpace ℝ (Fin 3))},
      stripSet S' ℓ' ∩ α '' standardBall = α '' P →
      surgerySet b a₀ φ j₀ t₀ c e S' ℓ' ∩ (fun p => φ (α p)) '' standardBall =
        (fun p => φ (α p)) '' P := by
    intro k' S' ℓ' hS' P hP
    rw [← image_image φ α, ← image_image φ α, ← hP]
    exact surgerySet_inter h hS' hsub
  have hout : ∀ {k' : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓ' : Fin k' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS' : IsStripOn 1 S' ℓ'),
      surgerySet b a₀ φ j₀ t₀ c e S' ℓ' \ (fun p => φ (α p)) '' standardBall =
        ((bandSet b ∪ arcSet a₀) \ φ '' standardBall) ∪
          φ '' (stripSet S' ℓ' \ α '' standardBall) := by
    intro k' S' ℓ' hS'
    rw [← image_image φ α]
    exact surgerySet_diff h hS' hsub
  refine ⟨isRelLink_surgerySet h h0, isRelLink_surgerySet h hi, fun p => φ (α p), hα, ?_,
    ⟨n + mp, m, bands b φ ℓp, arcs a₀ φ j₀ t₀ c e Sp, isRelLinkParam_surgery h hp, rfl,
      Or.inr (isArcCrossStrip_surgery h hp.flat hover),
      Or.inr (isArcCrossStrip_surgery h hp.flat hunder)⟩,
    ⟨n + mm, m, bands b φ ℓm, arcs a₀ φ j₀ t₀ c e Sm, isRelLinkParam_surgery h hm, rfl,
      Or.inr (isArcCrossStrip_surgery h hm.flat hover'),
      Or.inr (isArcCrossStrip_surgery h hm.flat hunder')⟩,
    hin hp hpin, hin hm hmin, hin h0 h0in, hin hi hiin, ?_, ?_, ?_⟩
  · rw [← image_image φ α]
    exact (image_mono hsub).trans h.subset
  · exact (hout hp).trans ((congrArg (_ ∪ φ '' ·) hpm).trans (hout hm).symm)
  · exact (hout hp).trans ((congrArg (_ ∪ φ '' ·) hp0).trans (hout h0).symm)
  · exact (hout hp).trans ((congrArg (_ ∪ φ '' ·) hpi).trans (hout hi).symm)

/-- **Twists of the framing by surgery on a rectangle.**  Strips and loops of the standard ball
which are, in a smaller oriented ball `α`, the flat strip and the twisted strip and which agree
outside it give, by surgery, a link and the link with one positive twist of the framing. -/
theorem isRelFramingTwist_surgery (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e) {m'' : ℕ}
    {S S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ' : Fin m'' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsStripOn 1 S ℓ) (hS' : IsStripOn 1 S' ℓ')
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : IsOrientedBall o fun p => φ (α p)) (hsub : α '' standardBall ⊆ standardBall)
    (hflat : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ S (t₁ + c₁ * t, e₁ * s) = α (flatStrip (t, s)))
    (hin : stripSet S ℓ ∩ α '' standardBall = α '' (flatStrip '' stripDomain ∩ standardBall))
    (hin' : stripSet S' ℓ' ∩ α '' standardBall =
      α '' (twistedStrip '' stripDomain ∩ standardBall))
    (hout : stripSet S ℓ \ α '' standardBall = stripSet S' ℓ' \ α '' standardBall) :
    Directed.IsRelFramingTwist o N ξ (surgeryRelLink h hS).1 (surgeryRelLink h hS').1 := by
  refine ⟨isRelLink_surgerySet h hS', fun p => φ (α p), hα, ?_,
    ⟨n + m', m, bands b φ ℓ, arcs a₀ φ j₀ t₀ c e S, isRelLinkParam_surgery h hS, rfl,
      Or.inr (isArcCrossStrip_surgery h hS.flat hflat)⟩, ?_, ?_, ?_⟩
  · rw [← image_image φ α]
    exact (image_mono hsub).trans h.subset
  · rw [← image_image φ α, ← image_image φ α, ← hin]
    exact surgerySet_inter h hS hsub
  · rw [← image_image φ α, ← image_image φ α, ← hin']
    exact surgerySet_inter h hS' hsub
  · rw [← image_image φ α]
    exact (surgerySet_diff h hS hsub).trans
      ((congrArg (_ ∪ φ '' ·) hout).trans (surgerySet_diff h hS' hsub).symm)

/-- The surgery along the model strip with `k` full turns and one more is the surgery along the
model strip with `k` turns with one positive twist of the framing. -/
theorem isRelFramingTwist_turnAngleSucc (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    Directed.IsRelFramingTwist o N ξ (surgeryRelLink h (isStripOn_turnAngle k ℓ)).1
      (surgeryRelLink h (isStripOn_turnAngleSucc k ℓ)).1 := by
  refine isRelFramingTwist_surgery h (isStripOn_turnAngle k ℓ) (isStripOn_turnAngleSucc k ℓ)
    (h.isOrientedBall.comp_euclidean isOrientedBall_turnChart turnChart_image_subset)
    turnChart_image_subset ?_ ?_ ?_ ?_
  · exact ⟨1, 1 / 3, 1, by norm_num, by simp, fun t ht s _ => ⟨⟨by linarith [ht.1],
      by linarith [ht.2]⟩, by rw [one_mul]; exact angleStrip_turnAngle_eq k ht s⟩⟩
  · rw [flatStrip_image_inter]
    exact stripSet_angleStrip_inter_turnChart ℓ (fun t ht s => angleStrip_turnAngle_eq k ht s)
      fun t ht s hs => StripSurgery.flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs)
  · rw [twistedStrip_image_inter]
    exact stripSet_angleStrip_inter_turnChart ℓ
      (fun t ht s => angleStrip_turnAngleSucc_eq k ht s)
      fun t ht s hs => (isStripOn_twistedStrip ℓ).mem t ht s (abs_le.2 hs)
  · refine stripSet_angleStrip_diff_turnChart ℓ fun t ht => ?_
    rcases lt_or_ge t 0 with h0 | h0
    · rw [turnAngleSucc_of_le k (by linarith)]
      exact ⟨rfl, rfl⟩
    · have h2 : 2 < t := by
        by_contra hcon
        exact ht ⟨h0, not_lt.1 hcon⟩
      have e1 := cos_sin_of_turns (θ := turnAngle k) (fun _ ht => turnAngle_of_le k ht)
        (fun _ ht => turnAngle_of_nonneg k (by linarith)) t (h2.le.trans (le_abs_self t))
      have e2 := cos_sin_of_turns (θ := turnAngleSucc k) (k := k + 1)
        (fun t ht => by rw [turnAngleSucc_of_le k (by linarith), turnAngle_of_le k ht])
        (fun _ ht => turnAngleSucc_of_ge k (by linarith)) t (h2.le.trans (le_abs_self t))
      exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩

variable (R : Type*) [CommRing R] (a x : Rˣ)

/-- The curl with the other strand on top has `a⁻¹` times the class of the flat strip. -/
theorem kauffman_mk_surgery_curlMirror (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Directed.RelKauffmanSkeinModule.mk o N ξ R a x
      (surgeryRelLink h (Curl.isStripOn_curlMirror ℓ)) =
      ((a⁻¹ : Rˣ) : R) •
        Directed.RelKauffmanSkeinModule.mk o N ξ R a x (surgeryRelLink h (isStripOn_flat ℓ)) := by
  have hm : ∀ t, 2 ≤ t → -twistAngle t = ((-1 : ℤ) : ℝ) * (2 * Real.pi) := fun t ht => by
    rw [twistAngle_of_ge (by linarith)]
    push_cast
    ring
  have hm0 : ∀ t, t ≤ -2 → -twistAngle t = 0 := fun t ht => by
    rw [twistAngle_of_le (by linarith), neg_zero]
  have h1 : ∀ t, 2 ≤ t → turnAngleSucc (-1) t = ((0 : ℤ) : ℝ) * (2 * Real.pi) := fun t ht => by
    simpa using turnAngleSucc_of_ge (-1) (t := t) (by linarith)
  have h0 : ∀ t, t ≤ -2 → turnAngleSucc (-1) t = 0 := fun t ht => by
    rw [turnAngleSucc_of_le (-1) (by linarith), turnAngle_of_le (-1) ht]
  -- the mirrored curl is the strip with one turn back
  have e1 := (kauffman_mk_surgery_eq h R a x (Curl.stripIsotopic_curlMirror ℓ)
    (Curl.isStripOn_curlMirror ℓ) (isStripOn_angleStrip contDiff_twistAngle.neg hm0 hm ℓ)).trans
    (kauffman_mk_surgery_eq h R a x
      (stripIsotopic_angleStrip contDiff_twistAngle.neg (contDiff_turnAngle (-1)) hm0 hm
        (fun _ ht => turnAngle_of_le (-1) ht)
        (fun _ ht => turnAngle_of_nonneg (-1) (by linarith)) ℓ)
      (isStripOn_angleStrip contDiff_twistAngle.neg hm0 hm ℓ) (isStripOn_turnAngle (-1) ℓ))
  -- one turn more gives the flat strip
  have eflat : angleStrip (fun _ => 0) =
      fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
    funext q
    simp [angleStrip]
  have e2 : Directed.RelKauffmanSkeinModule.mk o N ξ R a x
        (surgeryRelLink h (isStripOn_turnAngleSucc (-1) ℓ)) =
      Directed.RelKauffmanSkeinModule.mk o N ξ R a x (surgeryRelLink h (isStripOn_flat ℓ)) := by
    refine Directed.RelKauffmanSkeinModule.mk_eq_mk_of_eqvGen o R a x
      (eqvGen_surgerySet h ?_ (isStripOn_turnAngleSucc (-1) ℓ) (isStripOn_flat ℓ))
    rw [← eflat]
    exact stripIsotopic_angleStrip (contDiff_turnAngleSucc (-1)) contDiff_const h0 h1
      (fun _ _ => rfl) (fun _ _ => by simp) ℓ
  have e3 := Directed.RelKauffmanSkeinModule.mk_eq_smul_mk o N ξ R a x
    (isRelFramingTwist_turnAngleSucc h ℓ (-1))
  rw [e2] at e3
  rw [e1, e3, smul_smul, Units.inv_mul, one_smul]

/-- The curl has `a` times the class of the flat strip. -/
theorem kauffman_mk_surgery_curl (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e)
    (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Directed.RelKauffmanSkeinModule.mk o N ξ R a x (surgeryRelLink h (Curl.isStripOn_curl ℓ)) =
      (a : R) • Directed.RelKauffmanSkeinModule.mk o N ξ R a x
        (surgeryRelLink h (isStripOn_flat ℓ)) := by
  rw [kauffman_mk_surgery_eq h R a x (Curl.stripIsotopic_curl ℓ) (Curl.isStripOn_curl ℓ)
    (isStripOn_twistedStrip ℓ)]
  refine Directed.RelKauffmanSkeinModule.mk_eq_smul_mk o N ξ R a x
    (isRelFramingTwist_surgery h (isStripOn_flat ℓ) (isStripOn_twistedStrip ℓ) (α := id)
      h.isOrientedBall (image_id standardBall).subset ?_ ?_ ?_ ?_)
  · exact ⟨0, 1, 1, one_ne_zero, abs_one, fun t ht s _ => ⟨by simpa using ht,
      by simp [flatStrip]⟩⟩
  · rw [image_id, image_id, stripSet, iUnion_of_empty, union_empty, flatStrip_image_inter]
    refine Set.inter_eq_left.2 ?_
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact StripSurgery.flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs)
  · rw [image_id, image_id, stripSet, iUnion_of_empty, union_empty, twistedStrip_image_inter]
    refine Set.inter_eq_left.2 ?_
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact (isStripOn_twistedStrip ℓ).mem t ht s (abs_le.2 hs)
  · have hsub : ∀ {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, IsStripOn 1 S ℓ →
        stripSet S ℓ \ id '' standardBall = ∅ := by
      intro S hS
      rw [image_id, sdiff_eq_empty, stripSet, iUnion_of_empty, union_empty]
      rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact hS.mem t ht s (abs_le.2 hs)
    rw [hsub (isStripOn_flat ℓ), hsub (isStripOn_twistedStrip ℓ)]

/-- **The curl relation in the relative Kauffman skein module.**  The surgery along the bump with
the round loop of the curl has the class `(a + a⁻¹) x⁻¹ - 1` times the class of the link. -/
theorem mk_surgery_bump_curlLoop (h : IsArcWide I o N ξ b a₀ φ j₀ t₀ c e)
    (hZ1 : IsStripOn 1 Curl.bump (fun _ : Fin 1 => Curl.curlLoop 1)) :
    Directed.RelKauffmanSkeinModule.mk o N ξ R a x (surgeryRelLink h hZ1) =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        Directed.RelKauffmanSkeinModule.mk o N ξ R a x
          (surgeryRelLink h (isStripOn_flat (Fin.elim0 : Fin 0 → _))) := by
  set ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := Fin.elim0 with hℓ
  have hdia : ∀ p ∈ stripSet Curl.bump ℓ, 1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4| :=
    fun _ hp => Curl.le_of_mem_stripSet_bump _ hp
  have hZ := Curl.isStripOn_bump ℓ
  have hZ0 := Curl.isStripOn_curlLoop hZ hdia ⟨le_rfl, zero_le_one⟩
  have hrel := Directed.RelKauffmanSkeinModule.mk_add_mk_eq o N ξ R a x
    (isRelKauffmanQuadruple_surgery h (Curl.isStripOn_curl ℓ) (Curl.isStripOn_curlMirror ℓ) hZ0
      (Curl.isStripOn_detour ℓ)
      (h.isOrientedBall.comp_euclidean Curl.isOrientedBall_crossChart
        Curl.crossChart_image_subset) Curl.crossChart_image_subset
      ⟨-(4 / 5), 1 / 80, 1, by norm_num, by norm_num, Curl.curl_over⟩
      ⟨0, 1 / 80, -1, by norm_num, by norm_num, Curl.curl_under⟩
      ⟨0, 1 / 80, -1, by norm_num, by norm_num, Curl.curlMirror_over⟩
      ⟨-(4 / 5), 1 / 80, 1, by norm_num, by norm_num, Curl.curlMirror_under⟩
      (Curl.curl_inter ℓ) (Curl.curlMirror_inter ℓ) Curl.bump_inter (Curl.detour_inter ℓ)
      (Curl.curl_diff_eq_curlMirror_diff ℓ) (Curl.curl_diff_eq_bump_diff ℓ)
      (Curl.curl_diff_eq_detour_diff ℓ))
  rw [kauffman_mk_surgery_curl R a x h ℓ, kauffman_mk_surgery_curlMirror R a x h ℓ,
    kauffman_mk_surgery_eq h R a x (Curl.stripIsotopic_curlLoop hZ hdia) hZ0 hZ1,
    kauffman_mk_surgery_eq h R a x (Curl.stripIsotopic_detour ℓ) (Curl.isStripOn_detour ℓ)
      (isStripOn_flat ℓ)] at hrel
  have hx : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  have := congrArg (fun v => ((x⁻¹ : Rˣ) : R) • v) hrel
  simp only [smul_smul, hx, one_smul, smul_add] at this
  rw [sub_smul, one_smul, add_mul, add_smul, eq_sub_iff_add_eq, ← this, mul_comm (a : R),
    mul_comm ((a⁻¹ : Rˣ) : R)]

end ArcSurgery

end Skein
