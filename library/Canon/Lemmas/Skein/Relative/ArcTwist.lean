/-
The framing relation for a rectangle of a relative framed link.
-/
import Canon.Lemmas.Skein.FramingTurns
import Canon.Lemmas.Skein.Relative.ArcSurgery

/-!
# The framing relation for a rectangle

In the relative Kauffman bracket skein module of a region of an oriented three-manifold, one
positive twist of the framing of a component with two ends multiplies the class of a relative
framed link by `-A³`, and `k` full turns of a rectangle about its centre line multiply it by
`(-A³)^k`.

The proofs are those for closed bands (`Canon.Lemmas.Skein.TwistSurgery`,
`Canon.Lemmas.Skein.FramingTwist`, `Canon.Lemmas.Skein.TwistCount`), carried by the surgery in a
window of a rectangle (`Canon.Lemmas.Skein.Relative.ArcSurgery`): the strips of the standard
ball, the curl of `Canon.Lemmas.Skein.Curl.Crossing` and the families of germs of strips are
used as they are.

## Main results

* `Skein.ArcSurgery.isRelSkeinTriple_surgery`, `Skein.ArcSurgery.isRelTrivialUnion_surgery`:
  skein triples and trivial components by surgery.
* `Skein.ArcSurgery.mk_surgerySet_twistedStrip`: the surgery along the twisted strip has the
  class `-A³` times the class of the link.
* `Skein.Directed.RelSkeinModule.mk_eq_neg_pow_three_smul_of_arcTwist`: the framing relation
  `[L'] = -A³ [L]` for a positive twist of the framing on a rectangle.
* `Skein.ArcSurgery.mk_surgerySet_angleStrip`: the surgery along a strip with `k` full turns
  has the class `(-A³)^k` times the class of the link.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m m' : ℕ} {ξ : Fin k → ℝ → W}

/-- The framing relation from a kink, in a relative skein module.  Let the subset `T` have the
class of the first link `P` of a skein triple whose `0`-smoothing has the class of the union of
a trivial framed knot and a relative framed link with the class of `Lf`, and whose
`∞`-smoothing has the class of `Lf`.  Then `[T] = -A³ [Lf]`. -/
theorem Directed.RelSkeinModule.mk_eq_neg_pow_three_smul_of_kink (o : Manifold.Orientation I W)
    (R : Type*) [CommRing R] (A : Rˣ) {T P L0 L0' Li Lf Lf' : Set W}
    (hTP : Directed.RelSkeinModule.mk o N ξ R A T = Directed.RelSkeinModule.mk o N ξ R A P)
    (htri : Directed.IsRelSkeinTriple o N ξ P L0 Li)
    (h0 : Directed.RelSkeinModule.mk o N ξ R A L0 = Directed.RelSkeinModule.mk o N ξ R A L0')
    (htriv : Directed.IsRelTrivialUnion o N ξ Lf' L0')
    (hf : Directed.RelSkeinModule.mk o N ξ R A Lf' = Directed.RelSkeinModule.mk o N ξ R A Lf)
    (hi : Directed.RelSkeinModule.mk o N ξ R A Li = Directed.RelSkeinModule.mk o N ξ R A Lf) :
    Directed.RelSkeinModule.mk o N ξ R A T =
      -((A : R) ^ 3 • Directed.RelSkeinModule.mk o N ξ R A Lf) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [hTP, Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple o N ξ R A htri, h0, hi,
    Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion o N ξ R A htriv, hf]
  simp only [smul_neg, smul_smul]
  rw [neg_add_eq_sub, ← sub_smul, ← neg_smul]
  congr 1
  linear_combination (-((A⁻¹ : Rˣ) : R)) * hA

namespace ArcSurgery

open StripSurgery

variable {o : Manifold.Orientation I W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {φ : EuclideanSpace ℝ (Fin 3) → W} {j₀ : Fin m} {t₀ c e : ℝ}
  {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A piece of the strip `S`, run through lengthwise, which is a band `σ` of a standard picture
in a smaller ball `α`, is a piece cut across the rectangle `j₀` of the surgery. -/
theorem isArcCrossStrip_surgery (h : IsArcWide I o N ξ b a φ j₀ t₀ c e)
    (hend : ∀ t s, 2 ≤ |t| → S (t, s) = !₂[t, s / 4, 0])
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ S (t₁ + c₁ * t, e₁ * s) = α (σ (t, s))) :
    IsArcCrossStrip (arcs a φ j₀ t₀ c e S) (fun p => φ (α p)) σ := by
  obtain ⟨t₁, c₁, e₁, hc₁, he₁, hov⟩ := hσ
  refine ⟨j₀, t₀ + c * t₁, c * c₁, e * e₁, mul_ne_zero h.c_ne hc₁, ?_, fun t ht s hs => ?_⟩
  · rw [abs_mul, h.abs_e, he₁, one_mul]
  · obtain ⟨hmem, heq⟩ := hov t ht s hs
    have hes : e₁ * s ∈ Icc (-1 : ℝ) 1 := by
      apply abs_le.1
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hs
    have key := arcs_strip_apply h hend hmem hes
    obtain ⟨g0, g1, -⟩ := h.strip _ hmem _ hes
    have e1 : t₀ + c * t₁ + c * c₁ * t = t₀ + c * (t₁ + c₁ * t) := by ring
    have e2 : e * e₁ * s = e * (e₁ * s) := by ring
    rw [e1, e2]
    exact ⟨g0, g1, by rw [key, heq]⟩

/-- **Skein triples by surgery.**  Let `Sp`, `S0`, `Si` (with loops) be pairwise disjoint
embedded bands of the standard ball which, in a smaller oriented ball `α`, are the standard
crossing and its two smoothings, agree outside it, and such that the two bands of the crossing
are pieces of the strip `Sp` run through lengthwise.  Then the surgeries along them form a skein
triple of relative framed links. -/
theorem isRelSkeinTriple_surgery (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) {mp m0 mi : ℕ}
    {Sp S0 Si : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓp : Fin mp → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ0 : Fin m0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓi : Fin mi → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : IsStripOn 1 Sp ℓp) (h0 : IsStripOn 1 S0 ℓ0) (hi : IsStripOn 1 Si ℓi)
    {α : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hα : IsOrientedBall o fun p => φ (α p)) (hsub : α '' standardBall ⊆ standardBall)
    (hover : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sp (t₁ + c₁ * t, e₁ * s) = α (overStrip (t, s)))
    (hunder : ∃ t₁ c₁ e₁ : ℝ, c₁ ≠ 0 ∧ |e₁| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * t ∈ Icc (-3 : ℝ) 3 ∧ Sp (t₁ + c₁ * t, e₁ * s) = α (underStrip (t, s)))
    (hpin : stripSet Sp ℓp ∩ α '' standardBall = α '' (crossingTangle ∩ standardBall))
    (h0in : stripSet S0 ℓ0 ∩ α '' standardBall = α '' (zeroSmoothing ∩ standardBall))
    (hiin : stripSet Si ℓi ∩ α '' standardBall = α '' (inftySmoothing ∩ standardBall))
    (hp0 : stripSet Sp ℓp \ α '' standardBall = stripSet S0 ℓ0 \ α '' standardBall)
    (hpi : stripSet Sp ℓp \ α '' standardBall = stripSet Si ℓi \ α '' standardBall) :
    Directed.IsRelSkeinTriple o N ξ (surgerySet b a φ j₀ t₀ c e Sp ℓp)
      (surgerySet b a φ j₀ t₀ c e S0 ℓ0) (surgerySet b a φ j₀ t₀ c e Si ℓi) := by
  have hin : ∀ {k : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓ' : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS' : IsStripOn 1 S' ℓ')
      {P : Set (EuclideanSpace ℝ (Fin 3))},
      stripSet S' ℓ' ∩ α '' standardBall = α '' P →
      surgerySet b a φ j₀ t₀ c e S' ℓ' ∩ (fun p => φ (α p)) '' standardBall =
        (fun p => φ (α p)) '' P := by
    intro k S' ℓ' hS' P hP
    rw [← image_image φ α, ← image_image φ α, ← hP]
    exact surgerySet_inter h hS' hsub
  have hout : ∀ {k : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
      {ℓ' : Fin k → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS' : IsStripOn 1 S' ℓ'),
      surgerySet b a φ j₀ t₀ c e S' ℓ' \ (fun p => φ (α p)) '' standardBall =
        ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪
          φ '' (stripSet S' ℓ' \ α '' standardBall) := by
    intro k S' ℓ' hS'
    rw [← image_image φ α]
    exact surgerySet_diff h hS' hsub
  refine ⟨isRelLink_surgerySet h h0, isRelLink_surgerySet h hi, fun p => φ (α p), hα, ?_,
    ⟨n + mp, m, bands b φ ℓp, arcs a φ j₀ t₀ c e Sp, isRelLinkParam_surgery h hp, rfl,
      Or.inr (isArcCrossStrip_surgery h hp.flat hover),
      Or.inr (isArcCrossStrip_surgery h hp.flat hunder)⟩,
    hin hp hpin, hin h0 h0in, hin hi hiin, ?_, ?_⟩
  · rw [← image_image φ α]
    exact (image_mono hsub).trans h.subset
  · rw [hout hp, hout h0, hp0]
  · rw [hout hp, hout hi, hpi]

/-- **Trivial components by surgery.**  If the strip and loops `S'`, `ℓ'` sweep out the subset
swept out by `S`, `ℓ` together with the standard flat annulus of a smaller oriented ball `β`
missing it, then the surgery along `S'`, `ℓ'` is the union of the surgery along `S`, `ℓ` and a
trivial framed knot. -/
theorem isRelTrivialUnion_surgery (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) {m'' : ℕ}
    {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ' : Fin m'' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : IsStripOn 1 S ℓ) (hS' : IsStripOn 1 S' ℓ')
    {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hβ : IsOrientedBall o fun p => φ (β p)) (hsub : β '' standardBall ⊆ standardBall)
    (hdisj : Disjoint (β '' standardBall) (stripSet S ℓ))
    (hunion : stripSet S' ℓ' = stripSet S ℓ ∪ β '' standardAnnulus) :
    Directed.IsRelTrivialUnion o N ξ (surgerySet b a φ j₀ t₀ c e S ℓ)
      (surgerySet b a φ j₀ t₀ c e S' ℓ') := by
  refine ⟨isRelLink_surgerySet h hS, isRelLink_surgerySet h hS', fun p => φ (β p), hβ, ?_, ?_,
    ?_⟩
  · rw [← image_image φ β]
    exact (image_mono hsub).trans h.subset
  · rw [Set.disjoint_iff_inter_eq_empty, inter_comm, ← image_image φ β]
    have := surgerySet_inter h hS hsub
    rw [inter_comm (stripSet S ℓ), Set.disjoint_iff_inter_eq_empty.1 hdisj, image_empty] at this
    exact this
  · rw [surgerySet_eq h hS, surgerySet_eq h hS', hunion, image_union, ← union_assoc,
      image_image]

/-- **The twist relation from a curl.**  The surgery along the twisted strip has the class
`-A³` times the class of the link: the curl of `Canon.Lemmas.Skein.Curl.Crossing` is joined to
the twisted strip by a family of germs of strips, it is the first link of a skein triple in a
smaller ball, and its two smoothings are joined to the flat strip, the `0`-smoothing with a
trivial component beside it. -/
theorem mk_surgerySet_twistedStrip (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e twistedStrip ℓ) =
      -((A : R) ^ 3 • Directed.RelSkeinModule.mk o N ξ R A (bandSet b ∪ arcSet a)) := by
  have hdia : ∀ p ∈ stripSet Curl.bump ℓ, 1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4| :=
    fun _ hp => Curl.le_of_mem_stripSet_bump _ hp
  have hZ := Curl.isStripOn_bump ℓ
  have hK := Curl.isStripOn_curl ℓ
  have hD := Curl.isStripOn_detour ℓ
  have hZ0 := Curl.isStripOn_curlLoop hZ hdia ⟨le_rfl, zero_le_one⟩
  have hZ1 := Curl.isStripOn_curlLoop hZ hdia ⟨zero_le_one, le_rfl⟩
  rw [← surgerySet_flat h ℓ]
  exact Directed.RelSkeinModule.mk_eq_neg_pow_three_smul_of_kink o R A
    (mk_surgerySet_eq_of_stripIsotopic h R A (Curl.stripIsotopic_curl ℓ).symm
      (isStripOn_twistedStrip ℓ) hK)
    (isRelSkeinTriple_surgery h hK hZ0 hD
      (h.isOrientedBall.comp_euclidean Curl.isOrientedBall_crossChart
        Curl.crossChart_image_subset) Curl.crossChart_image_subset
      ⟨-(4 / 5), 1 / 80, 1, by norm_num, by norm_num, Curl.curl_over⟩
      ⟨0, 1 / 80, -1, by norm_num, by norm_num, Curl.curl_under⟩
      (Curl.curl_inter _) Curl.bump_inter (Curl.detour_inter _)
      (Curl.curl_diff_eq_bump_diff _) (Curl.curl_diff_eq_detour_diff _))
    (mk_surgerySet_eq_of_stripIsotopic h R A (Curl.stripIsotopic_curlLoop hZ hdia) hZ0 hZ1)
    (isRelTrivialUnion_surgery h hZ hZ1
      (h.isOrientedBall.comp_euclidean Curl.isOrientedBall_curlLoopChart
        Curl.curlLoopChart_image_subset) Curl.curlLoopChart_image_subset
      (Curl.disjoint_curlLoopChart hdia) (Curl.stripSet_curlLoop_one _ _))
    (mk_surgerySet_eq_of_stripIsotopic h R A (Curl.stripIsotopic_bump ℓ) hZ (isStripOn_flat ℓ))
    (mk_surgerySet_eq_of_stripIsotopic h R A (Curl.stripIsotopic_detour ℓ) hD
      (isStripOn_flat ℓ))

end ArcSurgery

open ArcSurgery StripSurgery in
/-- **The framing relation for a rectangle.**  Let the relative framed links `L` and `L'`
coincide outside the image of the standard ball under an oriented coordinate ball `φ` in the
interior of the region; inside, let `L` be the image of the flat strip, a piece cut across a
rectangle of `L` for some parametrisation of its bands, and `L'` the image of the twisted
strip.  Then `[L'] = -A³ [L]` in the relative skein module: one positive twist of the framing
of a component with two ends multiplies the class by `-A³`. -/
theorem Directed.RelSkeinModule.mk_eq_neg_pow_three_smul_of_arcTwist (o : Manifold.Orientation I W)
    (R : Type*) [CommRing R] (A : Rˣ) {L L' : Set W} {φ : EuclideanSpace ℝ (Fin 3) → W}
    (hφ : IsOrientedBall o φ) (hφN : φ '' standardBall ⊆ interior N)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I N ξ b a)
    (hL : L = bandSet b ∪ arcSet a) (hstrip : IsArcCrossStrip a φ flatStrip)
    (hin : L ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall))
    (hin' : L' ∩ φ '' standardBall = φ '' (twistedStrip '' stripDomain ∩ standardBall))
    (hout : L \ φ '' standardBall = L' \ φ '' standardBall) :
    Directed.RelSkeinModule.mk o N ξ R A L' =
      -((A : R) ^ 3 • Directed.RelSkeinModule.mk o N ξ R A L) := by
  obtain ⟨j₀, t₀, c, e, hc, he, hs⟩ := hstrip
  have hw : IsArcWide I o N ξ b a φ j₀ t₀ c e :=
    ⟨hp, hφ, hφN, hc, he, hs, by rw [← hL, hin, flatStrip_image_inter]; rfl⟩
  have e2 : L' = surgerySet b a φ j₀ t₀ c e twistedStrip Fin.elim0 := by
    rw [surgerySet_eq hw (isStripOn_twistedStrip _), stripSet, iUnion_of_empty, union_empty,
      ← twistedStrip_image_inter, ← hin', ← hL, hout]
    exact (sdiff_union_inter _ _).symm
  rw [e2, hL]
  exact mk_surgerySet_twistedStrip hw R A _

namespace ArcSurgery

open StripSurgery

variable {o : Manifold.Orientation I W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {φ : EuclideanSpace ℝ (Fin 3) → W} {j₀ : Fin m} {t₀ c e : ℝ}
  {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin m' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **Framing twists by surgery.**  Let `S`, `S'` (with loops) be pairwise disjoint embedded
bands of the standard ball which, in a smaller oriented ball `α`, are the flat strip and the
twisted strip, agree outside it, and such that the flat strip is a piece of the strip `S` run
through lengthwise.  Then the surgery along `S'` has the class `-A³` times the class of the
surgery along `S`. -/
theorem mk_surgerySet_eq_neg_of_twist (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) {m'' : ℕ} {S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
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
    Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e S' ℓ') =
      -((A : R) ^ 3 • Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e S ℓ)) := by
  refine Directed.RelSkeinModule.mk_eq_neg_pow_three_smul_of_arcTwist o R A hα ?_
    (isRelLinkParam_surgery h hS) rfl (isArcCrossStrip_surgery h hS.flat hflat) ?_ ?_ ?_
  · rw [← image_image φ α]
    exact (image_mono hsub).trans h.subset
  · rw [← image_image φ α, ← image_image φ α, ← hin]
    exact surgerySet_inter h hS hsub
  · rw [← image_image φ α, ← image_image φ α, ← hin']
    exact surgerySet_inter h hS' hsub
  · rw [← image_image φ α, surgerySet_diff h hS hsub, surgerySet_diff h hS' hsub, hout]

/-- The surgery along the model strip with `k` full turns and one more has the class `-A³`
times the class of the surgery along the model strip with `k` full turns. -/
theorem mk_surgerySet_turnAngleSucc (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    Directed.RelSkeinModule.mk o N ξ R A
        (surgerySet b a φ j₀ t₀ c e (angleStrip (turnAngleSucc k)) ℓ) =
      -((A : R) ^ 3 • Directed.RelSkeinModule.mk o N ξ R A
        (surgerySet b a φ j₀ t₀ c e (angleStrip (turnAngle k)) ℓ)) := by
  refine mk_surgerySet_eq_neg_of_twist h R A (isStripOn_turnAngle k ℓ)
    (isStripOn_turnAngleSucc k ℓ)
    (h.isOrientedBall.comp_euclidean isOrientedBall_turnChart turnChart_image_subset)
    turnChart_image_subset ?_ ?_ ?_ ?_
  · refine ⟨1, 1 / 3, 1, by norm_num, by simp, fun t ht s _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · linarith [ht.1]
    · linarith [ht.2]
    · rw [one_mul]
      exact angleStrip_turnAngle_eq k ht s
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
      have h1 := cos_sin_of_turns (θ := turnAngle k) (fun _ ht => turnAngle_of_le k ht)
        (fun _ ht => turnAngle_of_nonneg k (by linarith)) t
        (le_trans h2.le (le_abs_self t))
      have h1' := cos_sin_of_turns (θ := turnAngleSucc k) (k := k + 1)
        (fun t ht => by rw [turnAngleSucc_of_le k (by linarith), turnAngle_of_le k ht])
        (fun _ ht => turnAngleSucc_of_ge k (by linarith)) t (le_trans h2.le (le_abs_self t))
      exact ⟨h1.1.trans h1'.1.symm, h1.2.trans h1'.2.symm⟩

/-- The surgery along the model strip with `k` full turns has the class `(-A³)^k` times the
class of the link. -/
theorem mk_surgerySet_turnAngle (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e (angleStrip (turnAngle k)) ℓ) =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
        (bandSet b ∪ arcSet a) := by
  have hstep : ∀ j : ℤ, Directed.RelSkeinModule.mk o N ξ R A
      (surgerySet b a φ j₀ t₀ c e (angleStrip (turnAngle (j + 1))) ℓ) =
      (((-(A ^ 3)) : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
        (surgerySet b a φ j₀ t₀ c e (angleStrip (turnAngle j)) ℓ) := by
    intro j
    rw [Units.val_neg, Units.val_pow_eq_pow_val, neg_smul, ← mk_surgerySet_turnAngleSucc h R A ℓ j]
    exact mk_surgerySet_eq_of_stripIsotopic h R A
      (stripIsotopic_angleStrip (k := j + 1) (contDiff_turnAngle (j + 1))
        (contDiff_turnAngleSucc j) (fun _ ht => turnAngle_of_le (j + 1) ht)
        (fun _ ht => turnAngle_of_nonneg (j + 1) (by linarith))
        (fun t ht => by rw [turnAngleSucc_of_le j (by linarith), turnAngle_of_le j ht])
        (fun _ ht => turnAngleSucc_of_ge j (by linarith)) ℓ)
      (isStripOn_turnAngle (j + 1) ℓ) (isStripOn_turnAngleSucc j ℓ)
  induction k using Int.induction_on with
  | zero =>
    have e0 : angleStrip (turnAngle 0) =
        fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)) := by
      funext q
      simp [angleStrip, turnAngle]
    rw [e0, surgerySet_flat h ℓ]
    simp
  | succ i ih =>
    rw [hstep, ih, zpow_add_one, Units.val_mul, smul_smul, mul_comm]
  | pred i ih =>
    have h1 := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    have h2 : Directed.RelSkeinModule.mk o N ξ R A
        (surgerySet b a φ j₀ t₀ c e (angleStrip (turnAngle (-(i : ℤ) - 1))) ℓ) =
        (((-(A ^ 3))⁻¹ : Rˣ) : R) • (((-(A ^ 3)) : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
          (surgerySet b a φ j₀ t₀ c e (angleStrip (turnAngle (-(i : ℤ) - 1))) ℓ) := by
      rw [smul_smul, Units.inv_mul, one_smul]
    rw [h2, ← h1, smul_smul, zpow_sub_one, Units.val_mul, mul_comm]

/-- **Counting the turns.**  The surgery along a strip which makes `k` full turns about its
axis has the class `(-A³)^k` times the class of the link. -/
theorem mk_surgerySet_angleStrip (h : IsArcWide I o N ξ b a φ j₀ t₀ c e) (R : Type*)
    [CommRing R] (A : Rˣ) (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (h0 : ∀ t, t ≤ -2 → θ t = 0)
    (h1 : ∀ t, 2 ≤ t → θ t = k * (2 * Real.pi)) :
    Directed.RelSkeinModule.mk o N ξ R A (surgerySet b a φ j₀ t₀ c e (angleStrip θ) ℓ) =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
        (bandSet b ∪ arcSet a) := by
  rw [← mk_surgerySet_turnAngle h R A ℓ k]
  exact mk_surgerySet_eq_of_stripIsotopic h R A
    (stripIsotopic_angleStrip hθ (contDiff_turnAngle k) h0 h1
      (fun _ ht => turnAngle_of_le k ht) (fun _ ht => turnAngle_of_nonneg k (by linarith)) ℓ)
    (isStripOn_angleStrip hθ h0 h1 ℓ) (isStripOn_turnAngle k ℓ)

end ArcSurgery

end Skein
