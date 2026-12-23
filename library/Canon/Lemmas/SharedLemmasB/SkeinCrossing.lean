import Canon.Lemmas.SharedLemmasB.SkeinCharts
import Canon.Lemmas.SharedLemmasB.SkeinClasses
import Canon.Lemmas.SharedLemmasB.SkeinMoves
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Ribbons
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmoothingPieces

/-!
# The crossing relation in the two skein modules

A skein triple of smooth framed links, seen through framed links given by tubes with the same
annuli, satisfies the skein relation of `Kauffman.laurentSkeinModule`.  The three framed links are
moved by homeomorphisms isotopic to the identity, so that in a chart of the cube they become the
crossing and its two smoothings of `Kauffman.skeinRelations`, with the ends of the pictures at
cross-sections of the annuli.

## Main statements

* `SharedLemmasB.exists_isFibredTriple`: the pictures of a skein triple.
* `SharedLemmasB.skeinClass_of_isSkeinTriple`: the crossing relation.
-/

open Set Topology LaurentPolynomial unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

open SkeinPictures (cubeChart outerArms IsPictureMove)

section Move

variable {M : Type*} [TopologicalSpace M]

/-- The cube lies in the standard ball. -/
theorem cubeChart_image_subset : cubeChart '' Icc (-1) 1 ⊆ Skein.standardBall := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := SkeinPictures.mem_cubeChart_image.1 hp
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  intro k
  fin_cases k
  · show |p 0| ≤ 3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · show |p 1| ≤ 3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact h3.trans (by norm_num)

/-- A move of a standard picture onto a ribbon of the cube, carried to a Hausdorff space. -/
theorem exists_extension_of_isPictureMove [T2Space M] {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Continuous φ) (hinj : Function.Injective φ) (hopen : IsOpenMap φ)
    {S : Set (EuclideanSpace ℝ (Fin 3))} {R : Set (ℝ × ℝ × ℝ)}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : IsPictureMove S R f)
    {β : C(SkeinCube, M)} (hβ : ∀ p, β p = φ (cubeChart p.1)) :
    ∃ h : C(M, M), (ContinuousMap.id M).HomotopicWith h (fun k => ∃ e : M ≃ₜ M, ⇑e = ⇑k) ∧
      (∀ p ∈ Skein.standardBall, h (φ p) = φ (f p)) ∧
      ∀ L : Set M, L ∩ φ '' Skein.standardBall = φ '' (S ∩ Skein.standardBall) →
        h '' L \ range β = L \ φ '' Skein.standardBall ∪ φ '' (outerArms ∩ Skein.standardBall) ∧
        ∀ q, β q ∈ h '' L ↔ q.1 ∈ R := by
  obtain ⟨h, hh, hout, hin⟩ := hf.isMoveIn.exists_extend
    (Skein.isCompact_centredCube (r := 3) (by norm_num)) hφ.continuousOn hinj.injOn
    (hopen _ isOpen_interior)
  have hβr : range β = φ '' (cubeChart '' Icc (-1) 1) := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p.1, p.2, rfl⟩, (hβ p).symm⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨⟨p, hp⟩, hβ _⟩
  have hfix : ∀ p ∉ Skein.standardBall, f p = p := fun p hp =>
    hf.isMoveIn.apply_of_notMem fun h => hp (interior_subset h)
  have hfK : ∀ p, f p ∈ Skein.standardBall ↔ p ∈ Skein.standardBall := fun p => by
    constructor <;> intro h1 <;> by_contra h2
    · exact h2 (hfix p h2 ▸ h1)
    · exact h2 ((hf.isMoveIn.bijective.1 (hfix _ h2)).symm ▸ h1)
  have hfS : f '' (S ∩ Skein.standardBall) = f '' S ∩ Skein.standardBall := by
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨q, h1, rfl⟩, (hfK q).2 h2⟩
    · rintro ⟨⟨q, h1, rfl⟩, h2⟩
      exact ⟨q, ⟨h1, (hfK q).1 h2⟩, rfl⟩
  refine ⟨h, hh, hin, fun L hL => ?_⟩
  have e : h '' L = L \ φ '' Skein.standardBall ∪ φ '' (f '' S ∩ Skein.standardBall) := by
    conv_lhs => rw [← sdiff_union_inter L (φ '' Skein.standardBall), image_union, hL]
    congr 1
    · exact (image_congr fun x hx => hout x hx.2).trans (image_id' _)
    · rw [← hfS, image_image, image_image]
      exact image_congr fun p hp => hin p hp.2
  have hd : Disjoint (L \ φ '' Skein.standardBall) (range β) := by
    rw [hβr]
    exact disjoint_sdiff_left.mono_right (image_mono cubeChart_image_subset)
  constructor
  · rw [e, union_sdiff_distrib, hd.sdiff_eq_left, hβr, ← image_sdiff hinj, inter_sdiff_right_comm,
      hf.outside]
  · intro q
    rw [e]
    have hq : cubeChart q.1 ∈ Skein.standardBall := cubeChart_image_subset ⟨q.1, q.2, rfl⟩
    constructor
    · rintro (h1 | ⟨p, ⟨h1, -⟩, h2⟩)
      · exact absurd ⟨q, rfl⟩ (Set.disjoint_left.1 hd h1)
      · rw [hβ] at h2
        rw [← hf.inside]
        refine ⟨q.2, ?_⟩
        rw [hinj h2] at h1
        exact h1
    · intro h1
      rw [← hf.inside] at h1
      exact Or.inr ⟨_, ⟨h1.2, hq⟩, (hβ q).symm⟩

/-- The end of a ribbon of the cube as the image of a cross-section of an arm. -/
theorem image_eq_image_endSeg {φ : EuclideanSpace ℝ (Fin 3) → M} {β : C(SkeinCube, M)}
    (hβ : ∀ p, β p = φ (cubeChart p.1)) {h : C(M, M)} {g : ℝ → M} {c y₀ : ℝ} (hc : |c| = 1)
    (hy : |y₀| ≤ 1 / 2)
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, h (g s) = φ (cubeChart (c, y₀ + s / 8, 0))) :
    h '' (g '' Icc (-1) 1) = β '' Kauffman.endSeg c y₀ := by
  have e := val_image_endSeg (e := 1) hc.le hy abs_one (t := 0)
    (G := fun q => (c, y₀ + q.2 / 8, 0)) fun s => by rw [one_mul]
  have e' : β '' Kauffman.endSeg c y₀ =
      (fun x => φ (cubeChart x)) '' (Subtype.val '' Kauffman.endSeg c y₀) := by
    rw [image_image]
    exact image_congr fun p _ => hβ p
  rw [e', e, image_image, image_image]
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(0, s), ⟨rfl, hs⟩, (hg s hs).symm⟩
  · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨s, hs, hg s hs⟩

/-- The cross-sections of the four arms at distance `11 / 4` go to the ends of the ribbons. -/
theorem image_crossSection {φ : EuclideanSpace ℝ (Fin 3) → M} {β : C(SkeinCube, M)}
    (hβ : ∀ p, β p = φ (cubeChart p.1)) {h : C(M, M)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {R : Set (ℝ × ℝ × ℝ)} {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPictureMove S R f) (hh : ∀ p ∈ Skein.standardBall, h (φ p) = φ (f p)) :
    h '' ((fun s => φ (Skein.overStrip (-(11 / 4), s))) '' Icc (-1) 1) = β '' Kauffman.endSW ∧
    h '' ((fun s => φ (Skein.overStrip (11 / 4, s))) '' Icc (-1) 1) = β '' Kauffman.endNE ∧
    h '' ((fun s => φ (Skein.underStrip (11 / 4, s))) '' Icc (-1) 1) = β '' Kauffman.endNW ∧
    h '' ((fun s => φ (Skein.underStrip (-(11 / 4), s))) '' Icc (-1) 1) = β '' Kauffman.endSE := by
  have h1 : |(-1 : ℝ)| = 1 := by norm_num
  have hill : ∀ e : ℝ, |e| = 1 → Skein.hill (e * (11 / 4)) = 0 := fun e he =>
    Skein.hill_of_one_le (by rw [abs_mul, he]; norm_num)
  have hs : ∀ s ∈ Icc (-1 : ℝ) 1, |s / 4| ≤ 1 / 4 := fun s hs => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_le.2 hs]
  have key : ∀ e : ℝ, |e| = 1 → ∀ s ∈ Icc (-1 : ℝ) 1,
      h (φ (Skein.overStrip (e * (11 / 4), s))) = φ !₂[e * 2 + s / 4, s / 4, 0] ∧
      h (φ (Skein.underStrip (e * (11 / 4), s))) = φ !₂[s / 4, e * 2 + s / 4, 0] := by
    intro e he s hs'
    have ht : e * (11 / 4) ∈ Icc (-3 : ℝ) 3 := by
      refine abs_le.1 ?_
      rw [abs_mul, he]
      norm_num
    rw [hh _ (Skein.overStrip_mem_standardBall ⟨ht, hs'⟩),
      hh _ (Skein.underStrip_mem_standardBall ⟨ht, hs'⟩), Skein.overStrip, Skein.underStrip]
    simp only [hill e he, neg_zero]
    exact ⟨congrArg φ (hf.ends e _ he (hs s hs')).1, congrArg φ (hf.ends e _ he (hs s hs')).2⟩
  refine ⟨image_eq_image_endSeg hβ h1 (by norm_num) fun s hs => ?_,
    image_eq_image_endSeg hβ abs_one (by norm_num) fun s hs => ?_,
    image_eq_image_endSeg hβ h1 (by norm_num) fun s hs => ?_,
    image_eq_image_endSeg hβ abs_one (by norm_num) fun s hs => ?_⟩
  · have := (key (-1) h1 s hs).1
    rw [neg_one_mul] at this
    rw [this]
    congr 1
    ext k
    fin_cases k <;> simp [cubeChart] <;> ring
  · have := (key 1 abs_one s hs).1
    rw [one_mul] at this
    rw [this]
    congr 1
    ext k
    fin_cases k <;> simp [cubeChart] <;> ring
  · have := (key 1 abs_one s hs).2
    rw [one_mul] at this
    rw [this]
    congr 1
    ext k
    fin_cases k <;> simp [cubeChart] <;> ring
  · have := (key (-1) h1 s hs).2
    rw [neg_one_mul] at this
    rw [this]
    congr 1
    ext k
    fin_cases k <;> simp [cubeChart] <;> ring

/-- A cross-section of the bands with given values is carried to a cross-section of the annuli of
the moved framed link. -/
theorem exists_arcFibre_of_strip {n : ℕ} {b : Fin n → ℝ × ℝ → M} {T : FramedLink M} {h : C(M, M)}
    (hT : ∀ i s, ∃ k α, T.ribbonMap '' T.arcFibre k α = h '' ((fun t => b i (s, t)) '' Icc (-1) 1))
    {g : ℝ → M} {i : Fin n} {a e : ℝ} (he : |e| = 1)
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, b i (a, e * s) = g s) :
    ∃ k α, T.ribbonMap '' T.arcFibre k α = h '' (g '' Icc (-1) 1) := by
  obtain ⟨k, α, hk⟩ := hT i a
  refine ⟨k, α, hk.trans ?_⟩
  have hes : ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 := fun s hs => by
    refine abs_le.1 ?_
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨e * t, hes t ht, ?_⟩
    rw [← hg _ (hes t ht), ← mul_assoc, hee, one_mul]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨e * s, hes s hs, hg s hs⟩

/-- The cross-section of an arm at distance `11 / 4` is carried to a cross-section of the annuli of
the moved framed link when the parts of the arm off the crossing are lengthwise pieces of bands. -/
theorem exists_arcFibre_of_arm {n : ℕ} {b : Fin n → ℝ × ℝ → M} {T : FramedLink M} {h : C(M, M)}
    (hT : ∀ i s, ∃ k α, T.ribbonMap '' T.arcFibre k α = h '' ((fun t => b i (s, t)) '' Icc (-1) 1))
    {c : ℝ × ℝ → M} (hc : ∀ x₀ x₁ : ℝ, -3 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 3 →
      x₁ < -(5 / 2) ∨ 5 / 2 < x₀ → ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1, b i (a + w * x, e * s) = c (x, s))
    {x : ℝ} (hx : x = 11 / 4 ∨ x = -(11 / 4)) {g : ℝ → M}
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, c (x, s) = g s) :
    ∃ k α, T.ribbonMap '' T.arcFibre k α = h '' (g '' Icc (-1) 1) := by
  obtain ⟨i, a, w, e, -, he, hb⟩ := hc x x (by rcases hx with rfl | rfl <;> norm_num) le_rfl
    (by rcases hx with rfl | rfl <;> norm_num) (by rcases hx with rfl | rfl <;> norm_num)
  exact exists_arcFibre_of_strip hT he fun s hs => (hb x ⟨le_rfl, le_rfl⟩ s hs).trans (hg s hs)

end Move

/-- The place of the cube in the standard ball, as a linear isomorphism. -/
def cubeCoordinates : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := cubeChart
      map_add' := fun p q => by
        ext k
        fin_cases k <;> simp [cubeChart] <;> ring
      map_smul' := fun a p => by
        ext k
        fin_cases k <;> simp [cubeChart] <;> ring
      invFun := fun q => ((q 0 - q 1) / 2, (q 0 + q 1) / 4, q 2 / 2)
      left_inv := fun p => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [cubeChart] <;> ring
      right_inv := fun q => by
        ext k
        fin_cases k <;> simp [cubeChart] <;> ring }

theorem cubeCoordinates_apply (p : ℝ × ℝ × ℝ) : cubeCoordinates p = cubeChart p := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- An injective oriented coordinate ball gives a chart of the cube, which is open on the interior
of the cube. -/
theorem exists_cubeChart {o : Manifold.Orientation J M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsOrientedBall o φ) (hinj : Function.Injective φ) :
    ∃ β : C(SkeinCube, M), (∀ p, β p = φ (cubeChart p.1)) ∧ Function.Injective β ∧
      ∀ W : Set SkeinCube, IsOpen W →
        (∀ p ∈ W, |p.1.1| < 1 ∧ |p.1.2.1| < 1 ∧ |p.1.2.2| < 1) → IsOpen (β '' W) := by
  have hopen : IsOpenMap φ := (Skein.isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1).isOpenMap
  refine ⟨⟨fun p => φ (cubeCoordinates p.1), hφ.1.continuous.comp
    (cubeCoordinates.continuous.comp continuous_subtype_val)⟩, fun _ => rfl,
      hinj.comp (cubeCoordinates.injective.comp Subtype.val_injective), ?_⟩
  rintro W hW h1
  obtain ⟨U, hU, rfl⟩ := hW
  have e : Subtype.val '' (Subtype.val ⁻¹' U : Set SkeinCube) =
      U ∩ {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ |p.2.1| < 1 ∧ |p.2.2| < 1} := by
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, h1 p hp⟩
    · rintro ⟨hp, h2, h3, h4⟩
      exact ⟨⟨p, mem_cube_of_abs h2.le h3.le h4.le⟩, hp, rfl⟩
  have ho : IsOpen {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ |p.2.1| < 1 ∧ |p.2.2| < 1} :=
    (isOpen_lt (continuous_fst.abs) continuous_const).and
      ((isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const).and
        (isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const))
  have e' : (fun p : SkeinCube => φ (cubeCoordinates p.1)) '' (Subtype.val ⁻¹' U) =
      φ '' (cubeCoordinates '' (U ∩ {p | |p.1| < 1 ∧ |p.2.1| < 1 ∧ |p.2.2| < 1})) := by
    rw [← e, image_image, image_image]
  exact e' ▸ hopen _ (cubeCoordinates.toHomeomorph.isOpenMap _ (hU.inter ho))

/-- **The pictures of a skein triple.**  Framed links given by tubes, whose annuli form a smooth
skein triple, are isotopic to framed links which coincide outside a chart of the cube, a part of the
coordinate ball, and are in it the crossing and its two smoothings, with the strands lengthwise on
their annuli. -/
theorem exists_isFibredTriple (hE : Module.finrank ℝ E = 3) {o : Manifold.Orientation J M}
    {Lp L0 Li : Skein.FramedLink J M} (h : Skein.IsSkeinTriple o Lp L0 Li) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Skein.IsOrientedBall o φ ∧ Function.Injective φ ∧
      ∃ β : C(SkeinCube, M), (∀ p, β p = φ (cubeChart p.1)) ∧ ∃ K K₀ K₁ : FramedLink M,
        (∀ T : FramedLink M, T.ribbon = Lp → T.Isotopic K) ∧
        (∀ T : FramedLink M, T.ribbon = L0 → T.Isotopic K₀) ∧
        (∀ T : FramedLink M, T.ribbon = Li → T.Isotopic K₁) ∧
        K₀.ribbon \ range β = K.ribbon \ range β ∧ K₁.ribbon \ range β = K.ribbon \ range β ∧
        β ⁻¹' K.ribbon = Kauffman.crossingRibbon ∧ β ⁻¹' K₀.ribbon = Kauffman.aSmoothingRibbon ∧
        β ⁻¹' K₁.ribbon = Kauffman.bSmoothingRibbon ∧ Kauffman.IsFibredTriple β K K₀ K₁ := by
  have := Lp.t2Space
  obtain ⟨φ₀, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, ht⟩ := Skein.KCF.isSkeinTriple_iff_exists.1 h
  obtain ⟨φ, hφ, hinj, hφφ₀⟩ := ht.ball.exists_injective
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      φ₀ '' (S ∩ Skein.standardBall) = φ '' (S ∩ Skein.standardBall) := fun S =>
    image_congr fun p hp => (hφφ₀ p hp.2).symm
  have hball : φ₀ '' Skein.standardBall = φ '' Skein.standardBall :=
    image_congr fun p hp => (hφφ₀ p hp).symm
  have hopen : IsOpenMap φ := (Skein.isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1).isOpenMap
  obtain ⟨β, hβφ, hβi, hβo⟩ := exists_cubeChart hφ hinj
  -- the three pictures, moved onto the ribbons of the cube
  obtain ⟨f, hf, -, -⟩ := SkeinPictures.exists_isPictureMove_crossing
  obtain ⟨f₀, hf₀⟩ := SkeinPictures.exists_isPictureMove_zero
  obtain ⟨f₁, hf₁⟩ := SkeinPictures.exists_isPictureMove_infty
  obtain ⟨k, hk, hkf, hkL⟩ := exists_extension_of_isPictureMove hφ.1.continuous hinj hopen hf hβφ
  obtain ⟨k₀, hk₀, hkf₀, hkL₀⟩ :=
    exists_extension_of_isPictureMove hφ.1.continuous hinj hopen hf₀ hβφ
  obtain ⟨k₁, hk₁, hkf₁, hkL₁⟩ :=
    exists_extension_of_isPictureMove hφ.1.continuous hinj hopen hf₁ hβφ
  obtain ⟨n₀, b₀, hb₀, hL0, hover₀, hunder₀⟩ := ht.exists_bands_zero
  obtain ⟨n₁, b₁, hb₁, hLi, hover₁, hunder₁⟩ := ht.exists_bands_infty
  obtain ⟨K, hK, hKT, hKf⟩ := exists_movedLink o hE ht.bands hk
  obtain ⟨K₀, hK₀, hKT₀, hKf₀⟩ := exists_movedLink o hE hb₀ hk₀
  obtain ⟨K₁, hK₁, hKT₁, hKf₁⟩ := exists_movedLink o hE hb₁ hk₁
  rw [← ht.coe_eq] at hK
  rw [← hL0] at hK₀
  rw [← hLi] at hK₁
  obtain ⟨ho, hi⟩ := hkL Lp (by rw [← hball, ← himg, ht.inter_crossing])
  obtain ⟨ho₀, hi₀⟩ := hkL₀ L0 (by rw [← hball, ← himg, ht.inter_zero])
  obtain ⟨ho₁, hi₁⟩ := hkL₁ Li (by rw [← hball, ← himg, ht.inter_infty])
  rw [← hK] at ho hi
  rw [← hK₀, ← hball, ← ht.diff_zero, hball] at ho₀
  rw [← hK₀] at hi₀
  rw [← hK₁, ← hball, ← ht.diff_infty, hball] at ho₁
  rw [← hK₁] at hi₁
  have hx : ∀ q : SkeinCube, |q.1.1| ≤ 1 := fun q => abs_le.2 ⟨q.2.1.1, q.2.2.1⟩
  have hR : β ⁻¹' K.ribbon = Kauffman.crossingRibbon := by
    ext q
    exact (hi q).trans ⟨fun h => h.2, fun h => ⟨hx q, h⟩⟩
  have hR₀ : β ⁻¹' K₀.ribbon = Kauffman.aSmoothingRibbon := by
    ext q
    exact (hi₀ q).trans ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, hx q, h.2.2⟩⟩
  have hR₁ : β ⁻¹' K₁.ribbon = Kauffman.bSmoothingRibbon := by
    ext q
    exact (hi₁ q).trans ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx q, h.2⟩⟩
  obtain ⟨hSW, hNE, hNW, hSE⟩ := image_crossSection hβφ hf hkf
  obtain ⟨hSW₀, hNE₀, hNW₀, hSE₀⟩ := image_crossSection hβφ hf₀ hkf₀
  obtain ⟨hSW₁, hNE₁, hNW₁, hSE₁⟩ := image_crossSection hβφ hf₁ hkf₁
  have h3 : (11 / 4 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have h3' : (-(11 / 4) : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have ho' : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      φ₀ (Skein.overStrip (t, s)) = φ (Skein.overStrip (t, s)) := fun t ht s hs =>
    (hφφ₀ _ (Skein.overStrip_mem_standardBall ⟨ht, hs⟩)).symm
  have hu' : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      φ₀ (Skein.underStrip (t, s)) = φ (Skein.underStrip (t, s)) := fun t ht s hs =>
    (hφφ₀ _ (Skein.underStrip_mem_standardBall ⟨ht, hs⟩)).symm
  refine ⟨φ, hφ, hinj, β, hβφ, K, K₀, K₁, fun T hT => hKT T (hT.trans ht.coe_eq),
    fun T hT => hKT₀ T (hT.trans hL0), fun T hT => hKT₁ T (hT.trans hLi), ho₀.trans ho.symm,
    ho₁.trans ho.symm, hR, hR₀, hR₁, fibreClause_crossing K hβi hβo hR ?_ ?_ ?_ ?_,
    fibreClause_aSmoothing K₀ hβi hβo hR₀ ?_ ?_ ?_ ?_,
    fibreClause_bSmoothing K₁ hβi hβo hR₁ ?_ ?_ ?_ ?_⟩
  · rw [← hSW]
    exact exists_arcFibre_of_strip hKf ht.side_over fun s hs =>
      (ht.over _ h3' s hs).trans (ho' _ h3' s hs)
  · rw [← hNE]
    exact exists_arcFibre_of_strip hKf ht.side_over fun s hs =>
      (ht.over _ h3 s hs).trans (ho' _ h3 s hs)
  · rw [← hNW]
    exact exists_arcFibre_of_strip hKf ht.side_under fun s hs =>
      (ht.under _ h3 s hs).trans (hu' _ h3 s hs)
  · rw [← hSE]
    exact exists_arcFibre_of_strip hKf ht.side_under fun s hs =>
      (ht.under _ h3' s hs).trans (hu' _ h3' s hs)
  · exact hSW₀ ▸ exists_arcFibre_of_arm (c := fun x => φ₀ (Skein.overStrip x))
      hKf₀ hover₀ (Or.inr rfl) (ho' _ h3')
  · exact hNE₀ ▸ exists_arcFibre_of_arm (c := fun x => φ₀ (Skein.overStrip x))
      hKf₀ hover₀ (Or.inl rfl) (ho' _ h3)
  · exact hNW₀ ▸ exists_arcFibre_of_arm (c := fun x => φ₀ (Skein.underStrip x))
      hKf₀ hunder₀ (Or.inl rfl) (hu' _ h3)
  · exact hSE₀ ▸ exists_arcFibre_of_arm (c := fun x => φ₀ (Skein.underStrip x))
      hKf₀ hunder₀ (Or.inr rfl) (hu' _ h3')
  · exact hSW₁ ▸ exists_arcFibre_of_arm (c := fun x => φ₀ (Skein.overStrip x))
      hKf₁ hover₁ (Or.inr rfl) (ho' _ h3')
  · exact hNE₁ ▸ exists_arcFibre_of_arm (c := fun x => φ₀ (Skein.overStrip x))
      hKf₁ hover₁ (Or.inl rfl) (ho' _ h3)
  · exact hNW₁ ▸ exists_arcFibre_of_arm (c := fun x => φ₀ (Skein.underStrip x))
      hKf₁ hunder₁ (Or.inl rfl) (hu' _ h3)
  · exact hSE₁ ▸ exists_arcFibre_of_arm (c := fun x => φ₀ (Skein.underStrip x))
      hKf₁ hunder₁ (Or.inr rfl) (hu' _ h3')

/-- **The crossing relation.**  The classes of framed links given by tubes whose annuli form a
smooth skein triple satisfy the skein relation. -/
theorem skeinClass_of_isSkeinTriple [FiniteDimensional ℝ E] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] {o : Manifold.Orientation J M} {o' : ManifoldOrientation J M}
    (ho : ∀ x, o'.toFun x = o.toFun x) {Lp L0 Li : Skein.FramedLink J M}
    (h : Skein.IsSkeinTriple o Lp L0 Li) {T T₀ T₁ : FramedLink M} (hT : T.ribbon = Lp)
    (hT₀ : T₀.ribbon = L0) (hT₁ : T₁.ribbon = Li) :
    Kauffman.skeinClass M o' T = (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • Kauffman.skeinClass M o' T₀ +
      (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • Kauffman.skeinClass M o' T₁ := by
  have := Lp.t2Space
  obtain ⟨φ, hφ, hinj, β, hβ, K, K₀, K₁, h1, h2, h3, h4, h5, hR, hR₀, hR₁, hf⟩ :=
    exists_isFibredTriple Fact.out h
  rw [skeinClass_eq_of_isotopic o' (h1 T hT), skeinClass_eq_of_isotopic o' (h2 T₀ hT₀),
    skeinClass_eq_of_isotopic o' (h3 T₁ hT₁)]
  refine skeinClass_of_isFibredTriple o' (comp_mem_orientedCharts ho hφ.1 hφ.2.1 hinj
    cubeCoordinates ?_ hβ) h4 h5 hR hR₀ hR₁ hf
  rw [Matrix.det_fin_three]
  simp [cubeCoordinates_apply, cubeChart]

end SharedLemmasB
