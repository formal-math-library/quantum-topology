import Canon.Skein.Module
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Framed links through a covering

Let `π : V → M` be a smooth map from a normed space to a manifold which is an immersion and whose
fibres are the cosets of an additive subgroup `Γ` of `V`, for instance the universal covering of
a thickened torus.  Explicit bands, isotopies of bands and coordinate balls in `M` can then be
written in the linear coordinates of `V`.  This file provides the transfer.

## Main definitions and results

* `Skein.IsLatticeCover I π Γ`: the hypotheses on `π`.
* `Skein.IsBandFamilyMod Γ b`: the maps `b i : ℝ × ℝ → V` satisfy the conditions of a family of
  bands modulo `Γ`.
* `Skein.IsLatticeCover.isBandFamily`: then `π ∘ b i` is a family of bands in `M`.
* `Skein.IsLatticeCover.bandIsotopic`: a smooth family of such families gives isotopic links.
* `Skein.IsLatticeCover.isOrientedBall`: an affine chart `p ↦ π (c + l • p)` of a small cube.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `π : V → M` from a normed space to a manifold is smooth, has injective differential
at every point, takes values in the interior of `M`, and two points have the same image exactly
when they differ by an element of the additive subgroup `Γ`.  Coverings of a torus, or of a
thickened torus, by their universal covers are of this kind. -/
def IsLatticeCover (I : ModelWithCorners ℝ E H) (π : V → M) (Γ : AddSubgroup V) : Prop :=
  ContMDiff 𝓘(ℝ, V) I ∞ π ∧ (∀ x, Function.Injective (mfderiv 𝓘(ℝ, V) I π x)) ∧
    (∀ x, I.IsInteriorPoint (π x)) ∧ ∀ x y, π x = π y ↔ x - y ∈ Γ

/-- The maps `b i : ℝ × ℝ → V` satisfy the conditions of a family of bands modulo the additive
subgroup `Γ` of `V`: each is smooth; shifting the first variable by `1` changes the value by an
element of `Γ`; the differential is injective on the strip `ℝ × [-1, 1]`; and two points of
strips have values differing by an element of `Γ` only if they lie in the same strip, have the
same second coordinate and first coordinates differing by an integer. -/
def IsBandFamilyMod (Γ : AddSubgroup V) {n : ℕ} (b : Fin n → ℝ × ℝ → V) : Prop :=
  (∀ i, ContDiff ℝ ∞ (b i)) ∧
  (∀ i s t, b i (s + 1, t) - b i (s, t) ∈ Γ) ∧
  (∀ i s t, |t| ≤ 1 → Function.Injective (fderiv ℝ (b i) (s, t))) ∧
  ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b i (s, t) - b j (s', t') ∈ Γ →
    i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k

/-- A family of bands modulo `Γ` in `V` is carried by a map `π` with fibres the cosets of `Γ` to
a family of bands in `M`. -/
theorem IsLatticeCover.isBandFamily {π : V → M} {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamilyMod Γ b) :
    IsBandFamily I fun i p => π (b i p) := by
  obtain ⟨hsm, hder, hint, hfib⟩ := hπ
  obtain ⟨h1, h2, h3, h4⟩ := hb
  refine ⟨fun i => hsm.comp (h1 i).contMDiff, fun i s t => (hfib _ _).2 (h2 i s t),
    fun i s t ht => ?_, fun i j s t s' t' ht ht' h => h4 i j s t s' t' ht ht' ((hfib _ _).1 h),
    fun i s t _ => hint _⟩
  have hb' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (b i) (s, t) :=
    (h1 i).contMDiff.mdifferentiableAt (by simp)
  have hπ' : MDifferentiableAt 𝓘(ℝ, V) I π (b i (s, t)) := hsm.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => π (b i p)) (s, t) =
      (mfderiv 𝓘(ℝ, V) I π (b i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) (b i) (s, t)) :=
    mfderiv_comp (s, t) hπ' hb'
  rw [hcomp]
  refine (hder _).comp ?_
  rw [mfderiv_eq_fderiv]
  exact h3 i s t ht

/-- Two framed links of `M` which are the images of the sets swept out at the times `0` and `1`
by a jointly smooth family of families of bands modulo `Γ` are joined by an isotopy of bands. -/
theorem IsLatticeCover.bandIsotopic {π : V → M} {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ)
    {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → V}
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamilyMod Γ (F u)) {L L' : FramedLink I M}
    (hL : (L : Set M) = π '' bandSet (F 0)) (hL' : (L' : Set M) = π '' bandSet (F 1)) :
    L.BandIsotopic L' :=
  ⟨n, fun u i p => π (F u i p), fun i => hπ.1.comp (hF i).contMDiff,
    fun u hu => hπ.isBandFamily (h u hu), hL.trans (bandSet_comp π _).symm,
    hL'.trans (bandSet_comp π _).symm⟩

/-- The framed link of `M` swept out by the image of a family of bands modulo `Γ`. -/
def IsLatticeCover.link [IsManifold I ∞ M] [T2Space M] {π : V → M} {Γ : AddSubgroup V}
    (hπ : IsLatticeCover I π Γ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamilyMod Γ b) : FramedLink I M where
  carrier := π '' bandSet b
  exists_bands := ⟨n, fun i p => π (b i p), hπ.isBandFamily hb, (bandSet_comp π b).symm⟩

/-- The underlying set of the framed link of a family of bands modulo `Γ`. -/
theorem IsLatticeCover.coe_link [IsManifold I ∞ M] [T2Space M] {π : V → M} {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → V} (hb : IsBandFamilyMod Γ b) :
    (hπ.link hb : Set M) = π '' bandSet b :=
  rfl

/-- The saturation of a subset `S` of `V` under the additive subgroup `Γ`: the set of the points
which some element of `Γ` translates into `S`.  For a map `π` with fibres the cosets of `Γ` it
is the preimage of the image of `S`. -/
def saturation (Γ : AddSubgroup V) (S : Set V) : Set V :=
  {x | ∃ γ ∈ Γ, x + γ ∈ S}

omit [NormedSpace ℝ V] in
/-- A set is contained in its saturation. -/
theorem subset_saturation (Γ : AddSubgroup V) (S : Set V) : S ⊆ saturation Γ S :=
  fun x hx => ⟨0, Γ.zero_mem, by rwa [add_zero]⟩

omit [NormedSpace ℝ V] in
/-- The saturation is monotone. -/
theorem saturation_mono (Γ : AddSubgroup V) {S T : Set V} (h : S ⊆ T) :
    saturation Γ S ⊆ saturation Γ T :=
  fun _ ⟨γ, hγ, hx⟩ => ⟨γ, hγ, h hx⟩

/-- The preimage of the image of a set under a map with fibres the cosets of `Γ` is its
saturation. -/
theorem IsLatticeCover.mem_image_iff {π : V → M} {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ)
    (S : Set V) (x : V) : π x ∈ π '' S ↔ x ∈ saturation Γ S := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y - x, (hπ.2.2.2 y x).1 hxy, ?_⟩
    rwa [add_sub_cancel]
  · rintro ⟨γ, hγ, hx⟩
    refine ⟨x + γ, hx, (hπ.2.2.2 _ _).2 ?_⟩
    rwa [add_sub_cancel_left]

/-- Sets with the same saturation have the same image. -/
theorem IsLatticeCover.image_eq_of_saturation_eq {π : V → M} {Γ : AddSubgroup V}
    (hπ : IsLatticeCover I π Γ) {S T : Set V} (h : saturation Γ S = saturation Γ T) :
    π '' S = π '' T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hπ.mem_image_iff T x).2 (h ▸ subset_saturation Γ S hx)
  · rintro ⟨x, hx, rfl⟩
    exact (hπ.mem_image_iff S x).2 (h ▸ subset_saturation Γ T hx)

/-- The intersection of two images is the image of the part of the second set lying in the
saturation of the first. -/
theorem IsLatticeCover.image_inter_image {π : V → M} {Γ : AddSubgroup V}
    (hπ : IsLatticeCover I π Γ) (S C : Set V) : π '' S ∩ π '' C = π '' (saturation Γ S ∩ C) := by
  ext y
  constructor
  · rintro ⟨hS, x, hx, rfl⟩
    exact ⟨x, ⟨(hπ.mem_image_iff S x).1 hS, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hS, hx⟩, rfl⟩
    exact ⟨(hπ.mem_image_iff S x).2 hS, x, hx, rfl⟩

/-- Two sets whose saturations agree outside the saturation of `C` have the same image outside
the image of `C`. -/
theorem IsLatticeCover.image_diff_image_eq {π : V → M} {Γ : AddSubgroup V}
    (hπ : IsLatticeCover I π Γ) {S T C : Set V}
    (h : saturation Γ S \ saturation Γ C = saturation Γ T \ saturation Γ C) :
    π '' S \ π '' C = π '' T \ π '' C := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hC⟩
    have hx' : x ∈ saturation Γ S \ saturation Γ C :=
      ⟨subset_saturation Γ S hx, fun h' => hC ((hπ.mem_image_iff C x).2 h')⟩
    rw [h] at hx'
    exact ⟨(hπ.mem_image_iff T x).2 hx'.1, hC⟩
  · rintro ⟨⟨x, hx, rfl⟩, hC⟩
    have hx' : x ∈ saturation Γ T \ saturation Γ C :=
      ⟨subset_saturation Γ T hx, fun h' => hC ((hπ.mem_image_iff C x).2 h')⟩
    rw [← h] at hx'
    exact ⟨(hπ.mem_image_iff S x).2 hx'.1, hC⟩

variable [IsManifold I ∞ M]

/-- An affine chart through a covering of a 3-manifold by `ℝ³`: if `π` preserves orientation and
no nonzero element of `Γ` has all coordinates of absolute value at most `6 l`, then
`p ↦ π (c + l • p)` parametrises an oriented coordinate ball. -/
theorem IsLatticeCover.isOrientedBall {π : EuclideanSpace ℝ (Fin 3) → M}
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hπ : IsLatticeCover I π Γ)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (c : EuclideanSpace ℝ (Fin 3)) {l : ℝ} (hl : 0 < l)
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → ∃ k, 6 * l < |γ k|) :
    IsOrientedBall o fun p => π (c + l • p) := by
  have haff : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => c + l • p :=
    contDiff_const.add (contDiff_id.const_smul l)
  refine ⟨hπ.1.comp haff.contMDiff, fun x => ?_, fun p hp q hq hpq => ?_⟩
  · have hder : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => c + l • p)
        (l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
      ((hasFDerivAt_id x).const_smul l).const_add c
    have hdet : 0 < (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) => c + l • p) x).det := by
      rw [hder.fderiv]
      have h3 : (l • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).det = l ^ 3 := by
        rw [ContinuousLinearMap.det]
        simp [LinearMap.det_smul]
      rw [h3]
      positivity
    have h1 := Manifold.Orientation.preservesAt_ofModel_of_det_pos
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdet
    exact Manifold.Orientation.PreservesAt.comp
      (f := fun p : EuclideanSpace ℝ (Fin 3) => c + l • p) (g := π) (x := x) (ho (c + l • x)) h1
      (hπ.1.mdifferentiableAt (by simp)) (haff.contMDiff.mdifferentiableAt (by simp))
  · by_contra hne
    have hmem : (c + l • p) - (c + l • q) ∈ Γ := (hπ.2.2.2 _ _).1 hpq
    have hne' : (c + l • p) - (c + l • q) ≠ 0 := by
      intro h0
      apply hne
      have : l • (p - q) = 0 := by
        rw [smul_sub]
        rw [← h0]
        abel
      rcases smul_eq_zero.1 this with h | h
      · exact absurd h hl.ne'
      · exact sub_eq_zero.1 h
    obtain ⟨k, hk⟩ := hΓ _ hmem hne'
    have hk' : ((c + l • p) - (c + l • q)) k = l * (p k - q k) := by
      simp
      ring
    rw [hk', abs_mul, abs_of_pos hl] at hk
    have hpk := abs_le.1 (hp k)
    have hqk := abs_le.1 (hq k)
    have : |p k - q k| ≤ 6 := abs_le.2 ⟨by linarith [hpk.1, hqk.2], by linarith [hpk.2, hqk.1]⟩
    nlinarith

/-- A skein triple through a covering of a 3-manifold by `ℝ³`, with the affine chart
`p ↦ π (c + l • p)`: the link `L₊` is the image of a family of bands modulo `Γ` of which the two
strips of the standard crossing, seen in the chart, are lengthwise pieces up to translation by
elements of `Γ`; in the chart cube the
saturations of the three sets upstairs are the three standard pictures; and outside the
saturation of the cube the three saturations agree. -/
theorem IsLatticeCover.isSkeinTriple {π : EuclideanSpace ℝ (Fin 3) → M}
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hπ : IsLatticeCover I π Γ)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (c : EuclideanSpace ℝ (Fin 3)) {l : ℝ} (hl : 0 < l)
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → ∃ k, 6 * l < |γ k|)
    {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod Γ b)
    (hover : ∃ (i : Fin n) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
      ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + v * t, e * s) - (c + l • overStrip (t, s)) ∈ Γ)
    (hunder : ∃ (i : Fin n) (t₀ v e : ℝ), v ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
      ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + v * t, e * s) - (c + l • underStrip (t, s)) ∈ Γ)
    {S0 Si : Set (EuclideanSpace ℝ (Fin 3))} {Lp L0 Li : FramedLink I M}
    (hLp : (Lp : Set M) = π '' bandSet b) (hL0 : (L0 : Set M) = π '' S0)
    (hLi : (Li : Set M) = π '' Si)
    (hp : saturation Γ (bandSet b) ∩ (fun p => c + l • p) '' standardBall =
      (fun p => c + l • p) '' (crossingTangle ∩ standardBall))
    (h0 : saturation Γ S0 ∩ (fun p => c + l • p) '' standardBall =
      (fun p => c + l • p) '' (zeroSmoothing ∩ standardBall))
    (hi : saturation Γ Si ∩ (fun p => c + l • p) '' standardBall =
      (fun p => c + l • p) '' (inftySmoothing ∩ standardBall))
    (hd0 : saturation Γ (bandSet b) \ saturation Γ ((fun p => c + l • p) '' standardBall) =
      saturation Γ S0 \ saturation Γ ((fun p => c + l • p) '' standardBall))
    (hdi : saturation Γ (bandSet b) \ saturation Γ ((fun p => c + l • p) '' standardBall) =
      saturation Γ Si \ saturation Γ ((fun p => c + l • p) '' standardBall)) :
    IsSkeinTriple o Lp L0 Li := by
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => π (c + l • p)) '' S = π '' ((fun p => c + l • p) '' S) :=
    fun S => (image_image π (fun p => c + l • p) S).symm
  refine ⟨fun p => π (c + l • p), hπ.isOrientedBall ho c hl hΓ,
    ⟨n, fun i p => π (b i p), hπ.isBandFamily hb, hLp.trans (bandSet_comp π b).symm, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, t₀, v, e, hv, he, h⟩ := hover
    exact ⟨i, t₀, v, e, hv, he, fun t ht s hs => (hπ.2.2.2 _ _).2 (h t ht s hs)⟩
  · obtain ⟨i, t₀, v, e, hv, he, h⟩ := hunder
    exact ⟨i, t₀, v, e, hv, he, fun t ht s hs => (hπ.2.2.2 _ _).2 (h t ht s hs)⟩
  · rw [himg, himg, hLp, hπ.image_inter_image, hp]
  · rw [himg, himg, hL0, hπ.image_inter_image, h0]
  · rw [himg, himg, hLi, hπ.image_inter_image, hi]
  · rw [himg, hLp, hL0]
    exact hπ.image_diff_image_eq hd0
  · rw [himg, hLp, hLi]
    exact hπ.image_diff_image_eq hdi

/-- A trivial union through a covering of a 3-manifold by `ℝ³`, with the affine chart
`p ↦ π (c + l • p)`. -/
theorem IsLatticeCover.isTrivialUnion {π : EuclideanSpace ℝ (Fin 3) → M}
    {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} (hπ : IsLatticeCover I π Γ)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (c : EuclideanSpace ℝ (Fin 3)) {l : ℝ} (hl : 0 < l)
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → ∃ k, 6 * l < |γ k|) {L L' : FramedLink I M}
    (hdisj : Disjoint (π '' ((fun p => c + l • p) '' standardBall)) (L : Set M))
    (hL' : (L' : Set M) = (L : Set M) ∪ π '' ((fun p => c + l • p) '' standardAnnulus)) :
    IsTrivialUnion o L L' := by
  refine ⟨fun p => π (c + l • p), hπ.isOrientedBall ho c hl hΓ, ?_, ?_⟩
  · rw [← image_image π (fun p => c + l • p)]
    exact hdisj
  · rw [← image_image π (fun p => c + l • p)]
    exact hL'

end Skein
