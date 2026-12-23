/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.MorseWordPieces
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Lemmas.TangleSkeleton.StackExistence
import Canon.Lemmas.TangleSkeleton.VerticalEquivalence

/-!
# The laws of composition of oriented tangles

Two tangles represent the same morphism of oriented tangles exactly when they are isotopic with
free ends as parametrised tangles: their end points are the same, so that these need not move, and
the isotopy can be made to fix the tangle near them. Hence the theorems on products of parametrised
tangles apply to morphisms.

## Main results

* `OrientedTangleHom.isotopicToImage_of_mk_eq`, `OrientedTangleHom.mk_eq_mk_of_isotopicToImage`:
  equality of morphisms as isotopy with free ends.
* `OrientedTangleHom.IsComp.unique`: two composable morphisms have at most one composite.
* `OrientedTangleHom.IsComp.assoc`: composition is associative.
* `OrientedTangleHom.isComp_left_of_vertical`, `OrientedTangleHom.isComp_right_of_vertical`:
  vertical strands are identities.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace TangleB

variable {a c a' c' : ℕ}

/-- Two tangles whose component maps agree on the parameter intervals have the same oriented
image, whatever their boxes. -/
theorem orientedCarrier_eq_of_eqOn {A B : TangleB a c}
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, A.arc i t = B.arc i t)
    (hc : ∀ j t, A.circle j t = B.circle j t) : A.orientedCarrier = B.orientedCarrier := by
  have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (A.arc i) t = deriv (B.arc i) t := fun i t ht =>
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      (((A.arc_contDiff i).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.congr
        (fun s hs => (ha i s hs).symm) (ha i t ht).symm)
      ((B.arc_contDiff i).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
  ext q
  refine or_congr (exists_congr fun i => exists_congr fun t => ?_) ?_
  · refine and_congr_right fun ht => ?_
    rw [ha i t ht, hd i t ht]
  · simp only [mem_ofPred_eq, show A.circle = B.circle from funext₂ hc]

/-- **With the same end points, isotopy with free ends is isotopy with fixed ends.** -/
theorem FreeEndIsotopic.fixedEndIsotopic_of_range_endPoint_eq {S S' : TangleB a c}
    (h : S.FreeEndIsotopic S') (hw : S.width = S'.width) (hh : S.height = S'.height)
    (he : range S.endPoint = range S'.endPoint) : S.FixedEndIsotopic S' := by
  obtain ⟨χ, hχ, -, -, hfix⟩ := h.exists_xShear_fixedEndIsotopic hw hh
  obtain ⟨σ, hσ⟩ := hfix.exists_perm_endPoint
  have hmem : ∀ e : Fin a × Bool, xShearMap χ (S.endPoint e) ∈ range S.endPoint := by
    intro e
    rw [he]
    exact ⟨(σ e.1, e.2), hσ e⟩
  have hid : ∀ e : Fin a × Bool, χ ((S.endPoint e).1, (S.endPoint e).2.2) = (S.endPoint e).1 := by
    intro e
    refine (hχ.isIncrDiffeo (S.endPoint e).2.2).strictMono.apply_eq_of_mapsTo_finite
      (P := {x | ∃ e', (S.endPoint e').2.2 = (S.endPoint e).2.2 ∧ (S.endPoint e').1 = x})
      ((finite_range fun e' => (S.endPoint e').1).subset ?_) ?_ ⟨e, rfl, rfl⟩
    · rintro x ⟨e', -, rfl⟩
      exact ⟨e', rfl⟩
    · rintro x ⟨e', hz, rfl⟩
      obtain ⟨e'', he''⟩ := hmem e'
      refine ⟨e'', ?_, ?_⟩
      · rw [he'']
        exact hz
      · rw [he'', ← hz]
        rfl
  obtain ⟨F, hF, h0, h1, harc⟩ := S.exists_isSmoothFamily_xShear hχ
  have hend : ∀ s i (b : Bool), (F s).arc i (if b then 1 else 0) = S.endPoint (i, b) := by
    intro s i b
    have h2 : χ ((S.arc i (if b then 1 else 0)).1, (S.arc i (if b then 1 else 0)).2.2) =
        (S.arc i (if b then 1 else 0)).1 := hid (i, b)
    rw [harc, h2, sub_self, mul_zero, add_zero]
    rfl
  exact FixedEndIsotopic.trans ⟨F, hF, HasFixedEnds.of_forall
    (fun s i => (hend s i false).trans (hend 0 i false).symm)
    (fun s i => (hend s i true).trans (hend 0 i true).symm), h0, h1⟩ hfix

/-- The tangle `S` is isotopic with free ends to a tangle in the box of `S'` that has the oriented
image of `S'`. The numbers of components of `S` and `S'` need not be given to agree. -/
def IsotopicToImage (S : TangleB a c) (S' : TangleB a' c') : Prop :=
  ∃ R : TangleB a c, S.FreeEndIsotopic R ∧ R.width = S'.width ∧ R.height = S'.height ∧
    R.orientedCarrier = S'.orientedCarrier

/-- For tangles with the same numbers of components this is isotopy with free ends. -/
theorem isotopicToImage_iff {S S' : TangleB a c} : S.IsotopicToImage S' ↔ S.FreeEndIsotopic S' :=
  ⟨fun ⟨_, h, hw, hh, hc⟩ => h.trans
      (isReparam_of_orientedCarrier_eq hw hh hc).fixedEndIsotopic.isotopic.freeEndIsotopic,
    fun h => ⟨S', h, rfl, rfl, rfl⟩⟩

/-- The numbers of components agree. -/
theorem IsotopicToImage.eq_and_eq {S : TangleB a c} {S' : TangleB a' c'}
    (h : S.IsotopicToImage S') : a = a' ∧ c = c' := by
  obtain ⟨R, -, hw, hh, hc⟩ := h
  exact eq_and_eq_of_carrier_eq hw hh (by
    rw [← R.image_fst_orientedCarrier, hc, S'.image_fst_orientedCarrier])

/-- The relation is symmetric. -/
theorem IsotopicToImage.symm {S : TangleB a c} {S' : TangleB a' c'}
    (h : S.IsotopicToImage S') : S'.IsotopicToImage S := by
  obtain ⟨rfl, rfl⟩ := h.eq_and_eq
  exact isotopicToImage_iff.2 (isotopicToImage_iff.1 h).symm

/-- The relation is transitive. -/
theorem IsotopicToImage.trans {a₁ c₁ : ℕ} {S : TangleB a c} {S' : TangleB a' c'}
    {S'' : TangleB a₁ c₁} (h : S.IsotopicToImage S') (h' : S'.IsotopicToImage S'') :
    S.IsotopicToImage S'' := by
  obtain ⟨rfl, rfl⟩ := h.eq_and_eq
  obtain ⟨rfl, rfl⟩ := h'.eq_and_eq
  exact isotopicToImage_iff.2 ((isotopicToImage_iff.1 h).trans (isotopicToImage_iff.1 h'))

/-- Products of isotopic factors with vertical ends are isotopic. -/
theorem IsProduct.isotopicToImage {a₁ c₁ a₂ c₂ a₁' c₁' a₂' c₂' : ℕ} {S₁ : TangleB a₁ c₁}
    {S₁' : TangleB a₁' c₁'} {S₂ : TangleB a₂ c₂} {S₂' : TangleB a₂' c₂'} {T : TangleB a c}
    {T' : TangleB a' c'} (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T')
    (hv₁ : S₁.HasVerticalEnds) (hv₁' : S₁'.HasVerticalEnds) (hv₂ : S₂.HasVerticalEnds)
    (hv₂' : S₂'.HasVerticalEnds) (i₁ : S₁.IsotopicToImage S₁') (i₂ : S₂.IsotopicToImage S₂') :
    T.IsotopicToImage T' := by
  obtain ⟨rfl, rfl⟩ := i₁.eq_and_eq
  obtain ⟨rfl, rfl⟩ := i₂.eq_and_eq
  exact h.exists_freeEndIsotopic h' hv₁ hv₁' hv₂ hv₂' (isotopicToImage_iff.1 i₁)
    (isotopicToImage_iff.1 i₂)


/-- The ambient isotopy between two tangles in one box with vertical ends at the same points that
are isotopic with free ends. -/
theorem IsotopicToImage.exists_isAmbientIsotopyRel {S : TangleB a c} {S' : TangleB a' c'}
    (h : S.IsotopicToImage S') (hw : S.width = S'.width) (hh : S.height = S'.height)
    (hv : S.HasVerticalEnds) (hv' : S'.HasVerticalEnds)
    (he : ∀ x z, z = 0 ∨ z = S.height → ((∃ v, ((x, 0, z), v) ∈ S.orientedCarrier) ↔
      ∃ v, ((x, 0, z), v) ∈ S'.orientedCarrier)) :
    ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ρ : ℝ)
      (hH : IsotopyExtension.IsAmbientIsotopyRel (closedBox S.width S.height) H), 0 < ρ ∧
        (∀ u x, x.2.2 < ρ ∨ S.height - ρ < x.2.2 → H u x = x) ∧
          (S.stageImage H hH 1).orientedCarrier = S'.orientedCarrier := by
  obtain ⟨rfl, rfl⟩ := h.eq_and_eq
  have hfix : S.FixedEndIsotopic S' := by
    refine (isotopicToImage_iff.1 h).fixedEndIsotopic_of_range_endPoint_eq hw hh ?_
    have key : ∀ {T T' : TangleB a c}, T.height = T'.height → (∀ x z, z = 0 ∨ z = T.height →
        (∃ v, ((x, 0, z), v) ∈ T.orientedCarrier) → ∃ v, ((x, 0, z), v) ∈ T'.orientedCarrier) →
          range T.endPoint ⊆ range T'.endPoint := by
      rintro T T' hT hi _ ⟨e, rfl⟩
      obtain ⟨-, -, hy, hz⟩ := T.endPoint_mem_endLines e
      have h1 : T.endPoint e = ((T.endPoint e).1, 0, (T.endPoint e).2.2) :=
        Prod.ext rfl (Prod.ext hy rfl)
      rw [h1]
      exact (T'.exists_endPoint_eq_iff (by rwa [← hT])).2
        (hi _ _ hz ((T.exists_endPoint_eq_iff hz).1 ⟨e, h1⟩))
    exact Subset.antisymm (key hh fun x z hz => (he x z hz).1)
      (key hh.symm fun x z hz => (he x z (by rwa [hh])).2)
  obtain ⟨H, ρ, hρ, hH, off, img⟩ := hfix.exists_isAmbientIsotopyRel_collar hv hv'
  have hB : IsotopyExtension.IsAmbientIsotopyRel (closedBox S.width S.height) H := by
    refine hH.of_fixed_off off ?_
    rw [interior_closedBox]
    rintro p ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨H, ρ, hB, hρ, fun u x hx => off u x ?_, ?_⟩
  · rintro ⟨-, -, a5, a6⟩
    rcases hx with hx | hx <;> linarith
  · rw [orientedCarrier_stageImage]
    exact img

/-- **Vertical collars can be cut off**: a tangle `P` that is `T` between the levels `b` and
`T.height + b`, and runs vertically below and above them, is isotopic to `T`. -/
theorem isotopicToImage_of_collars {P : TangleB a c} {T : TangleB a' c'} {b e : ℝ} (hb : 0 ≤ b)
    (he : 0 ≤ e) (hw : P.width = T.width) (hh : P.height = T.height + b + e)
    (hbot : 0 < b → ∀ q ∈ P.orientedCarrier, q.1.2.2 ≤ b → q.2.1 = 0 ∧ q.2.2.1 = 0)
    (htop : 0 < e → ∀ q ∈ P.orientedCarrier, P.height - e ≤ q.1.2.2 → q.2.1 = 0 ∧ q.2.2.1 = 0)
    (hT : ∀ p v, 0 ≤ p.2.2 → p.2.2 ≤ T.height →
      ((p + (0, 0, b), v) ∈ P.orientedCarrier ↔ (p, v) ∈ T.orientedCarrier)) :
    P.IsotopicToImage T := by
  obtain ⟨A, B, hcut, hS⟩ := exists_isCollarCut hb he (by linarith [T.height_pos]) hbot htop
  obtain ⟨T', hw', hh', harc, hcirc, hiso⟩ := hcut.exists_isotopic
  refine ⟨T', hiso.freeEndIsotopic, hw'.trans hw, by rw [hh', hh]; ring, ?_⟩
  have key : T'.orientedCarrier = (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, -b), q.2)) ''
      ((⋃ i, curveRays (P.arc i) (Icc (A i 1) (B i 1))) ∪
        ⋃ j, curveRays (P.circle j) univ) := by
    rw [orientedCarrier_eq_iUnion, image_union, image_iUnion, image_iUnion]
    refine congrArg₂ _ (iUnion_congr fun i => ?_) (iUnion_congr fun j => ?_)
    · have h1 := sub_pos.2 (hcut.left_lt_right i 1 ⟨zero_le_one, le_rfl⟩)
      rw [funext (harc i), ← image_add_curveRays, curveRays_comp_affine _ h1,
        image_affine_Icc' h1, mul_zero, zero_add, mul_one, sub_add_cancel]
    · rw [funext (hcirc j), ← image_add_curveRays]
  ext ⟨p, v⟩
  rw [key, mem_image_add_iff, hS, show p - (0, 0, -b) = p + (0, 0, b) by simp [sub_eq_add_neg]]
  change _ ∧ b ≤ p.2.2 + b ∧ p.2.2 + b ≤ P.height - e ↔ _
  rw [le_add_iff_nonneg_left, show p.2.2 + b ≤ P.height - e ↔ p.2.2 ≤ T.height by
    rw [hh]; constructor <;> intro h <;> linarith]
  exact ⟨fun ⟨h, h0, h1⟩ => (hT p v h0 h1).1 h, fun h =>
    have hz := T.snd_snd_mem_Icc_of_mem_orientedCarrier h
    ⟨(hT p v hz.1 hz.2).2 h, hz⟩⟩

variable {a₂ c₂ : ℕ} {T : TangleB a c} {S : TangleB a₂ c₂} {P : TangleB a' c'}

/-- **The identity law on the right**: a product of `T` with a tangle below it, all of whose
directions are vertical, is isotopic to `T`. -/
theorem IsProduct.isotopicToImage_of_vertical_right (h : T.IsProduct S P)
    (hS : ∀ q ∈ S.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0) : P.IsotopicToImage T :=
  isotopicToImage_of_collars S.height_pos.le le_rfl h.width_left (by rw [h.height_eq, add_zero])
    (fun _ q hq h1 => hS q ((h.mem_orientedCarrier_iff_of_le h1).1 hq))
    (fun h0 => absurd h0 (lt_irrefl _)) fun _ _ h0 _ => h.add_mem_orientedCarrier_iff h0

/-- **The identity law on the left**: a product of a tangle, all of whose directions are vertical,
with `T` below it is isotopic to `T`. -/
theorem IsProduct.isotopicToImage_of_vertical_left (h : S.IsProduct T P)
    (hS : ∀ q ∈ S.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0) : P.IsotopicToImage T := by
  refine isotopicToImage_of_collars le_rfl S.height_pos.le h.width_right
    (by rw [h.height_eq]; ring) (fun h0 => absurd h0 (lt_irrefl _)) (fun _ q hq h1 => ?_)
    fun p v _ h1 => by
      rw [show p + (0, 0, 0) = p from add_zero p, h.mem_orientedCarrier_iff_of_le h1]
  refine hS (q.1 - (0, 0, T.height), q.2) ((h.add_mem_orientedCarrier_iff ?_).1 (by simpa using hq))
  rw [h.height_eq, add_sub_cancel_left] at h1
  exact sub_nonneg.2 h1

end TangleB

namespace Tangle

variable {X Y : TangleSkeleton}

/-- A tangle that is vertical near its end points has vertical ends as a parametrised tangle. -/
theorem VerticalNearEnds.hasVerticalEnds {T : Tangle X} (hT : T.VerticalNearEnds) :
    T.toTangleB.HasVerticalEnds := by
  obtain ⟨ε, hε, hv⟩ := hT
  intro i
  refine ⟨ε, hε, fun t ht => ?_⟩
  have e : deriv (T.toTangleB.arc i) t = TangleB.tripleOfEuclid (deriv (T.arc i) t) :=
    TangleB.deriv_tripleOfEuclid_comp (T.arc_contDiff i) t
  rw [e, TangleB.tripleOfEuclid_apply]
  exact hv i t ht

/-- A tangle is isotopic with free ends to a rescaled tangle, whatever the boxes of the two. -/
theorem freeEndIsotopic_of_toFun_eq {T S : Tangle X} {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (hg : ContDiff ℝ ∞ g) (hg' : ∀ z, 0 < deriv g z)
    (hS : ∀ p, S.toFun p = rescaleVec f g (T.toFun p)) :
    T.toTangleB.FreeEndIsotopic S.toTangleB := by
  have hx : ∀ p, S.toFun p 0 = f (T.toFun p 0) := fun p =>
    congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) (hS p)
  have hz : ∀ p, S.toFun p 2 = g (T.toFun p 2) := fun p =>
    congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) (hS p)
  have hy : ∀ p, S.toFun p 1 = T.toFun p 1 := fun p => by
    rw [hS p]
    rfl
  obtain ⟨F, hF, hF', hF0, hFw, hFbot, hFtop, hFf⟩ := exists_adjust_coordinate hf hf'
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp T.continuous_toFun) hx
    T.width_pos S.width_pos
    fun p => Or.inr (Or.inr ⟨T.toFun_apply_zero_mem p, S.toFun_apply_zero_mem p⟩)
  obtain ⟨G, hG, hG', hG0, hGh, hGbot, hGtop, hGg⟩ := exists_adjust_coordinate hg hg'
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp T.continuous_toFun) hz
    T.height_pos S.height_pos (T.toFun_level S)
  have iF : TangleB.IsIncrDiffeo F := ⟨hF, hF', hF.continuous.surjective hFtop hFbot⟩
  have iG : TangleB.IsIncrDiffeo G := ⟨hG, hG', hG.continuous.surjective hGtop hGbot⟩
  have r : T.toTangleB.IsRescaling (T.toTangleB.rescale F G iF iG hF0 hG0) :=
    ⟨F, G, TangleB.isRescalingVia_rescale _ iF iG hF0 hG0⟩
  have key : ∀ p, TangleB.tripleOfEuclid (S.toFun p) =
      (F (TangleB.tripleOfEuclid (T.toFun p)).1, (TangleB.tripleOfEuclid (T.toFun p)).2.1,
        G (TangleB.tripleOfEuclid (T.toFun p)).2.2) := fun p =>
    Prod.ext ((hx p).trans (hFf p).symm) (Prod.ext (hy p) ((hz p).trans (hGg p).symm))
  exact r.isotopic.freeEndIsotopic.trans (TangleB.isReparam_of_eqOn hFw hGh
    (fun i t ht => key (.inr (i, ⟨t, ht⟩)))
    (fun j t => key (.inl (j, _)))).fixedEndIsotopic.isotopic.freeEndIsotopic

/-- Equivalent tangles are isotopic with free ends. -/
theorem VerticalEquivalent.freeEndIsotopic {T T' : Tangle X} (h : T.VerticalEquivalent T') :
    T.toTangleB.FreeEndIsotopic T'.toTangleB := by
  obtain ⟨f, g, hf, hf', hg, hg', S, hS, H, h0, h1, hH, hHc, hHa⟩ := h
  refine (freeEndIsotopic_of_toFun_eq hf hf' hg hg' hS).trans
    ⟨S.toTangleB, TangleB.IsRescaling.refl _, fun u => (H u).toTangleB,
      TangleB.IsSmoothFamily.of_forall (fun u => (hH u).1.trans (hH 0).1.symm)
        (fun u => (hH u).2.1.trans (hH 0).2.1.symm)
        (fun i => TangleB.tripleOfEuclid.contDiff.comp (hHa i))
        (fun j => TangleB.tripleOfEuclid.contDiff.comp
          ((hHc j).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))), ?_, ?_⟩
  · simp only [h0]
    exact TangleB.IsReparam.refl _
  · simp only [h1]
    exact TangleB.IsReparam.refl _

/-- Every point of a tangle is a point of its oriented image. -/
theorem exists_mem_orientedImage (T : Tangle X) (p : X.Point) :
    ∃ v, (T.toFun p, v) ∈ T.orientedImage := by
  rcases p with ⟨i, z⟩ | ⟨j, s⟩
  · refine ⟨(unitTangent (fun t => T.circ i (Circle.exp t)) (Complex.arg z)).2,
      Or.inl (mem_iUnion.2 ⟨i, Complex.arg z, Prod.ext ?_ rfl⟩)⟩
    change T.circ i (Circle.exp (Complex.arg z)) = T.circ i z
    rw [Circle.exp_arg]
  · exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, s.1, s.2, rfl⟩)⟩

/-- The directions of a parametrised tangle are the positive multiples of the unit vectors of the
oriented image of the tangle. -/
theorem mem_orientedCarrier_toTangleB_iff (T : Tangle X) (p v : ℝ × ℝ × ℝ) :
    (p, v) ∈ T.toTangleB.orientedCarrier ↔ v ≠ 0 ∧ (TangleB.tripleOfEuclid.symm p,
      ‖TangleB.tripleOfEuclid.symm v‖⁻¹ • TangleB.tripleOfEuclid.symm v) ∈ T.orientedImage := by
  rw [mem_orientedImage_iff]
  constructor
  · intro hq
    have hv : v ≠ 0 := T.toTangleB.snd_ne_zero_of_mem_orientedCarrier hq
    have hw := (map_ne_zero_iff _ TangleB.tripleOfEuclid.symm.injective).2 hv
    exact ⟨hv, norm_smul_inv_norm hw, by
      simpa using T.toTangleB.smul_mem_orientedCarrier hq (inv_pos.2 (norm_pos_iff.2 hw))⟩
  · rintro ⟨hv, -, h⟩
    have hn := norm_pos_iff.2 ((map_ne_zero_iff _ TangleB.tripleOfEuclid.symm.injective).2 hv)
    simpa [smul_smul, hn.ne'] using T.toTangleB.smul_mem_orientedCarrier h hn

/-- The directions of a parametrised tangle are vertical when the unit vectors are. -/
theorem forall_orientedCarrier_vertical {T : Tangle X}
    (h : ∀ q ∈ T.orientedImage, q.2 0 = 0 ∧ q.2 1 = 0) :
    ∀ q ∈ T.toTangleB.orientedCarrier, q.2.1 = 0 ∧ q.2.2.1 = 0 := by
  rintro ⟨p, v⟩ hq
  obtain ⟨hv, hq⟩ := (T.mem_orientedCarrier_toTangleB_iff p v).1 hq
  have hn := inv_ne_zero (norm_ne_zero_iff.2
    ((map_ne_zero_iff _ TangleB.tripleOfEuclid.symm.injective).2 hv))
  have e : v = TangleB.tripleOfEuclid (TangleB.tripleOfEuclid.symm v) := by simp
  rw [e, TangleB.tripleOfEuclid_apply]
  exact (h _ hq).imp (fun h => (mul_eq_zero_iff_left hn).1 h) fun h => (mul_eq_zero_iff_left hn).1 h

/-- Two tangles with one oriented image have one oriented image as parametrised tangles. -/
theorem orientedCarrier_toTangleB_eq {P : Tangle X} {T : Tangle Y}
    (h : T.orientedImage = P.orientedImage) :
    T.toTangleB.orientedCarrier = P.toTangleB.orientedCarrier :=
  Set.ext fun q => by
    rw [← Prod.mk.eta (p := q), mem_orientedCarrier_toTangleB_iff, h,
      mem_orientedCarrier_toTangleB_iff]

/-- Tangles with one oriented image as parametrised tangles have one oriented image. -/
theorem orientedImage_eq_of_toTangleB {P : Tangle X} {T : Tangle Y}
    (h : T.toTangleB.orientedCarrier = P.toTangleB.orientedCarrier) :
    T.orientedImage = P.orientedImage :=
  Set.ext fun q => by rw [mem_orientedImage_iff, h, mem_orientedImage_iff]

/-- A stack of tangles is a product of parametrised tangles, if the directions on the common face
agree. -/
theorem IsStack.isProduct {Z : TangleSkeleton} {G : Tangle X} {F : Tangle Y} {H : Tangle Z}
    (h : G.IsStack F H) (hmid : ∀ x v, ((x, 0, 0), v) ∈ G.toTangleB.orientedCarrier ↔
      ((x, 0, F.height), v) ∈ F.toTangleB.orientedCarrier) :
    G.toTangleB.IsProduct F.toTangleB H.toTangleB := by
  obtain ⟨hG, hF, hh, hi⟩ := h
  refine ⟨hG.trans hF.symm, hF.symm, hh, hmid, ?_⟩
  ext ⟨p, v⟩
  rw [mem_union, TangleB.mem_image_add_iff, mem_orientedCarrier_toTangleB_iff,
    mem_orientedCarrier_toTangleB_iff, mem_orientedCarrier_toTangleB_iff, hi, mem_union,
    ← and_or_left, or_comm]
  have e : TangleB.tripleOfEuclid.symm (p - (0, 0, F.height)) =
      TangleB.tripleOfEuclid.symm p - !₂[0, 0, F.height] := by
    rw [map_sub, ← TangleB.tripleOfEuclid_vec, ContinuousLinearEquiv.symm_apply_apply]
  refine and_congr_right fun _ => or_congr_right ?_
  change _ ↔ (TangleB.tripleOfEuclid.symm (p - (0, 0, F.height)), _) ∈ _
  rw [e]
  exact ⟨fun ⟨r, hr, e⟩ => by rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]; simpa using hr,
    fun h => ⟨_, h, by simp⟩⟩

/-- Tangles with one oriented image and equally many top end points are isotopic with free ends,
whatever their boxes. -/
theorem isotopicToImage_of_orientedImage_eq {P : Tangle X} {T : Tangle Y}
    (h : T.orientedImage = P.orientedImage) (htop : X.top = Y.top) :
    P.toTangleB.IsotopicToImage T.toTangleB := by
  have hx : ∀ p, P.toFun p 0 ∈ Ioo 0 T.width := fun p => by
    obtain ⟨v, hv⟩ := P.exists_mem_orientedImage p
    rw [← h] at hv
    rcases T.exists_of_mem_orientedImage hv with h' | ⟨j, s, hs, e⟩
    · exact h'.1
    · change P.toFun p = _ at e
      rw [e]
      exact T.toFun_apply_zero_mem (.inr (j, ⟨s, hs⟩))
  have hheight : 0 < X.top → P.height = T.height := fun h0 => by
    obtain ⟨q, hq, e⟩ := P.exists_mem_orientedImage_top ⟨0, h0⟩
    obtain ⟨q', hq', e'⟩ := T.exists_mem_orientedImage_top ⟨0, htop ▸ h0⟩
    have h1 := T.apply_two_le_height_of_mem_orientedImage (h ▸ hq)
    have h2 := P.apply_two_le_height_of_mem_orientedImage (h ▸ hq')
    rw [e] at h1
    rw [e'] at h2
    exact le_antisymm h1 h2
  have hz : ∀ p, P.toFun p 2 = 0 ∧ P.toFun p 2 = 0 ∨ P.toFun p 2 = P.height ∧
      P.toFun p 2 = T.height ∨ P.toFun p 2 ∈ Ioo 0 P.height ∧ P.toFun p 2 ∈ Ioo 0 T.height := by
    intro p
    obtain ⟨v, hv⟩ := P.exists_mem_orientedImage p
    rcases P.toFun_level P p with h0 | ⟨h1, -⟩ | ⟨h2, -⟩
    · exact Or.inl h0
    · obtain ⟨k, -⟩ := P.exists_topX_of_mem_orientedImage hv h1
      exact Or.inr (Or.inl ⟨h1, h1.trans (hheight (k.pos))⟩)
    · refine Or.inr (Or.inr ⟨h2, h2.1, ?_⟩)
      refine lt_of_le_of_ne (T.apply_two_le_height_of_mem_orientedImage (h ▸ hv)) fun e => ?_
      obtain ⟨k, -⟩ := T.exists_topX_of_mem_orientedImage (h ▸ hv) e
      exact h2.2.ne (e.trans (hheight (htop ▸ k.pos)).symm)
  obtain ⟨F, hF, hF', hF0, hFw, hFbot, hFtop, hFf⟩ := exists_adjust_coordinate (f := id)
    contDiff_id (fun x => by simp)
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp P.continuous_toFun) (fun _ => rfl)
    P.width_pos T.width_pos fun p => Or.inr (Or.inr ⟨P.toFun_apply_zero_mem p, hx p⟩)
  obtain ⟨G, hG, hG', hG0, hGh, hGbot, hGtop, hGg⟩ := exists_adjust_coordinate (f := id)
    contDiff_id (fun x => by simp)
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp P.continuous_toFun) (fun _ => rfl)
    P.height_pos T.height_pos hz
  have iF : TangleB.IsIncrDiffeo F := ⟨hF, hF', hF.continuous.surjective hFtop hFbot⟩
  have iG : TangleB.IsIncrDiffeo G := ⟨hG, hG', hG.continuous.surjective hGtop hGbot⟩
  have r : P.toTangleB.IsRescaling (P.toTangleB.rescale F G iF iG hF0 hG0) :=
    ⟨F, G, TangleB.isRescalingVia_rescale _ iF iG hF0 hG0⟩
  have key : ∀ p, (F (TangleB.tripleOfEuclid (P.toFun p)).1,
      (TangleB.tripleOfEuclid (P.toFun p)).2.1, G (TangleB.tripleOfEuclid (P.toFun p)).2.2) =
        TangleB.tripleOfEuclid (P.toFun p) := fun p =>
    Prod.ext (hFf p) (Prod.ext rfl (hGg p))
  refine ⟨_, r.isotopic.freeEndIsotopic, hFw, hGh, ?_⟩
  rw [orientedCarrier_toTangleB_eq h]
  exact TangleB.orientedCarrier_eq_of_eqOn (fun i t ht => key (.inr (i, ⟨t, ht⟩)))
    fun j t => key (.inl (j, _))

/-- A curve with non-zero velocity keeps a non-zero velocity under a stage of an ambient
isotopy. -/
theorem deriv_stage_comp_ne_zero {B : Set (ℝ × ℝ × ℝ)} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : IsotopyExtension.IsAmbientIsotopyRel B H) (u : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (ht : deriv γ t ≠ 0) :
    deriv (fun s => TangleB.tripleOfEuclid.symm (H u (TangleB.tripleOfEuclid (γ s)))) t ≠ 0 := by
  have h1 := TangleB.tripleOfEuclid.hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiable (by simp) t).hasDerivAt
  have h2 := ((TangleB.contDiff_stage_of_isAmbientIsotopyRel hH u).differentiable (by simp)
    (TangleB.tripleOfEuclid (γ t))).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := TangleB.tripleOfEuclid.symm.hasFDerivAt.comp_hasDerivAt t h2
  intro h0
  refine ht (TangleB.tripleOfEuclid.injective ?_)
  rw [map_zero]
  refine TangleB.fderiv_stage_injective_of_isAmbientIsotopyRel hH u (TangleB.tripleOfEuclid (γ t)) _
    (TangleB.tripleOfEuclid.symm.injective ?_)
  rw [map_zero]
  exact h3.deriv.symm.trans h0

/-- The image of a tangle under a stage of an ambient isotopy relative to its box. -/
def stage (T : Tangle X) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H) (u : ℝ) :
    Tangle X :=
  have hinj : Function.Injective (H u) := (hH.2.2 u).1.choose_spec.2.1.injective
  { T with
    circ := fun i z => TangleB.tripleOfEuclid.symm (H u (TangleB.tripleOfEuclid (T.circ i z)))
    arc := fun j s => TangleB.tripleOfEuclid.symm (H u (TangleB.tripleOfEuclid (T.arc j s)))
    circ_contDiff := fun i => TangleB.tripleOfEuclid.symm.contDiff.comp
      ((TangleB.contDiff_stage_of_isAmbientIsotopyRel hH u).comp
        (TangleB.tripleOfEuclid.contDiff.comp (T.circ_contDiff i)))
    arc_contDiff := fun j => TangleB.tripleOfEuclid.symm.contDiff.comp
      ((TangleB.contDiff_stage_of_isAmbientIsotopyRel hH u).comp
        (TangleB.tripleOfEuclid.contDiff.comp (T.arc_contDiff j)))
    circ_deriv_ne_zero := fun i t =>
      deriv_stage_comp_ne_zero hH u (T.circ_contDiff i) (T.circ_deriv_ne_zero i t)
    arc_deriv_ne_zero := fun j s hs =>
      deriv_stage_comp_ne_zero hH u (T.arc_contDiff j) (T.arc_deriv_ne_zero j s hs)
    injective := by
      intro p q h
      refine T.injective (TangleB.tripleOfEuclid.injective (hinj
        (TangleB.tripleOfEuclid.symm.injective ?_)))
      rcases p with p | p <;> rcases q with q | q <;> exact h
    arc_end := fun j b => by
      have h : TangleB.tripleOfEuclid (T.arc j (if b then 1 else 0)) ∈
          TangleB.endLines T.width T.height := by
        cases b
        · exact T.toTangleB.arc_zero_mem j
        · exact T.toTangleB.arc_one_mem j
      rw [(hH.2.2 u).2.1 _ (TangleB.endLines_subset_frontier T.height_pos h),
        ContinuousLinearEquiv.symm_apply_apply]
      exact T.arc_end j b
    circ_mem := fun i z => by
      have h := TangleB.mapsTo_openBox_of_injOn hinj.injOn (hH.2.2 u).2.2.1 (hH.2.2 u).2.1
        (x := TangleB.tripleOfEuclid (T.circ i z))
        ⟨(T.circ_mem i z).1.1, (T.circ_mem i z).1.2, (T.circ_mem i z).2.1.1,
          (T.circ_mem i z).2.1.2, (T.circ_mem i z).2.2.1, (T.circ_mem i z).2.2.2⟩
      exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
    arc_mem := fun j s hs => by
      have h := (T.toTangleB.stageImage H hH u).arc_mem_openBox j s hs
      exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩ }

/-- The image of a tangle under a stage, as a parametrised tangle. -/
theorem toTangleB_stage (T : Tangle X) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H) (u : ℝ) :
    (T.stage H hH u).toTangleB = T.toTangleB.stageImage H hH u :=
  TangleB.ext_of rfl rfl (fun _ _ => TangleB.tripleOfEuclid.apply_symm_apply _)
    fun _ _ => TangleB.tripleOfEuclid.apply_symm_apply _

/-- Stages that are the identity near the top and the bottom face keep a tangle vertical near its
end points. -/
theorem VerticalNearEnds.stage {T : Tangle X} (hT : T.VerticalNearEnds)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H) {ρ : ℝ}
    (hρ : 0 < ρ) (off : ∀ u x, x.2.2 < ρ ∨ T.height - ρ < x.2.2 → H u x = x) (u : ℝ) :
    (T.stage H hH u).VerticalNearEnds := by
  obtain ⟨ε, hε, hv⟩ := hT
  have hend : ∀ j (b : Bool), T.arc j (if b then 1 else 0) 2 < ρ ∨
      T.height - ρ < T.arc j (if b then 1 else 0) 2 := by
    intro j b
    rw [T.arc_end j b]
    rcases X.ends (j, b) with k | k
    · exact Or.inr (by simpa using hρ)
    · exact Or.inl (by simpa using hρ)
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j (b : Bool), T.arc j ((if b then 1 else 0) + r) 2 < ρ ∨
      T.height - ρ < T.arc j ((if b then 1 else 0) + r) 2 := by
    refine eventually_all.2 fun j => eventually_all.2 fun b => ?_
    have hc : Continuous fun r => T.arc j ((if b then 1 else 0) + r) 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((T.arc_contDiff j).continuous.comp (continuous_const.add continuous_id))
    refine ((isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc)).mem_nhds ?_
    simpa using hend j b
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε (δ / 2), lt_min hε (by positivity), fun j s hs => ?_⟩
  have key : ∀ b : Bool, |s - (if b then 1 else 0)| < δ →
      deriv ((T.stage H hH u).arc j) s = deriv (T.arc j) s := by
    intro b hb
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      hb] with t ht
    have h := hnear (y := t - if b then 1 else 0) (by simpa [Real.dist_eq] using ht) j b
    rw [add_sub_cancel] at h
    change TangleB.tripleOfEuclid.symm (H u (TangleB.tripleOfEuclid (T.arc j t))) = T.arc j t
    rw [off u _ h, ContinuousLinearEquiv.symm_apply_apply]
  rcases hs with hs | hs
  · rw [key false (by
      simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_right ε (δ / 2)])]
    exact hv j s (Or.inl ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
  · rw [key true (by
      simp only [if_true, abs_sub_comm s 1, abs_of_nonneg (sub_nonneg.2 hs.2)]
      linarith [hs.1, min_le_right ε (δ / 2)])]
    exact hv j s (Or.inr ⟨by linarith [hs.1, min_le_left ε (δ / 2)], hs.2⟩)

/-- The stages of an ambient isotopy that are the identity near the top and the bottom face carry
a tangle to equivalent tangles. -/
theorem VerticalNearEnds.verticalEquivalent_stage {T : Tangle X} (hT : T.VerticalNearEnds)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H) {ρ : ℝ}
    (hρ : 0 < ρ) (off : ∀ u x, x.2.2 < ρ ∨ T.height - ρ < x.2.2 → H u x = x) :
    T.VerticalEquivalent (T.stage H hH 1) := by
  refine ⟨id, id, contDiff_id, fun x => by simp, contDiff_id, fun x => by simp, T,
    fun p => (vec_apply_eq _).symm, fun u => T.stage H hH u, ?_, rfl,
    fun u => ⟨rfl, rfl, rfl, rfl, hT.stage hH hρ off u⟩, fun i => ?_, fun j => ?_⟩
  · refine eq_of_fields_eq rfl rfl ?_ ?_ rfl rfl
    · funext i z
      change TangleB.tripleOfEuclid.symm (H 0 (TangleB.tripleOfEuclid (T.circ i z))) = T.circ i z
      rw [hH.2.1, ContinuousLinearEquiv.symm_apply_apply]
    · funext j s
      change TangleB.tripleOfEuclid.symm (H 0 (TangleB.tripleOfEuclid (T.arc j s))) = T.arc j s
      rw [hH.2.1, ContinuousLinearEquiv.symm_apply_apply]
  · exact TangleB.tripleOfEuclid.symm.contDiff.comp (hH.1.comp (contDiff_fst.prodMk
      (TangleB.tripleOfEuclid.contDiff.comp ((T.circ_contDiff i).comp contDiff_snd))))
  · exact TangleB.tripleOfEuclid.symm.contDiff.comp (hH.1.comp (contDiff_fst.prodMk
      (TangleB.tripleOfEuclid.contDiff.comp ((T.arc_contDiff j).comp contDiff_snd))))

/-- The rescaling of the height of a box. -/
def BoxMap.ofHeight (w : ℝ) {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') : BoxMap w h w h' where
  φ := id
  γ z := h' / h * z
  contDiff_φ := contDiff_id
  contDiff_γ := contDiff_const.mul contDiff_id
  deriv_φ_pos x := by simp
  deriv_γ_pos z := by
    rw [((hasDerivAt_id' z).const_mul (h' / h)).deriv, mul_one]
    exact div_pos hh' hh
  φ_zero := le_rfl
  φ_width := le_rfl
  γ_zero := mul_zero _
  γ_height := div_mul_cancel₀ _ hh.ne'

/-- A tangle that is vertical near its end points is so in a wider box. -/
theorem VerticalNearEnds.widen {T : Tangle X} (hT : T.VerticalNearEnds) (w : ℝ)
    (hw : T.width ≤ w) : (T.widen w hw).VerticalNearEnds :=
  hT

end Tangle

namespace OrientedTangleHom

variable {s t u v : OrientedTangleObj}

/-- The tangles that represent morphisms from `s` to `t`. -/
abbrev Rep (s t : OrientedTangleObj) : Type :=
  {p : Σ X : TangleSkeleton, Tangle X //
    List.ofFn p.1.bottomSign = s.1 ∧ List.ofFn p.1.topSign = t.1 ∧
      p.2.bottomX = (fun k => (k.val : ℝ) + 1) ∧ p.2.topX = (fun k => (k.val : ℝ) + 1) ∧
        p.2.VerticalNearEnds}

/-- The morphism that a tangle represents. -/
def mk (p : Rep s t) : OrientedTangleHom s t := Quot.mk _ p

/-- Tangles that represent one morphism are isotopic with free ends. -/
theorem isotopicToImage_of_mk_eq {p q : Rep s t} (h : mk p = mk q) :
    p.1.2.toTangleB.IsotopicToImage q.1.2.toTangleB := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel p q h =>
    obtain ⟨T, hT, hTq⟩ := h
    have htop : p.1.1.top = q.1.1.top := by
      have := congrArg List.length (p.2.2.1.trans q.2.2.1.symm)
      simpa using this
    exact (Tangle.isotopicToImage_of_orientedImage_eq hT htop).trans
      (TangleB.isotopicToImage_iff.2 hTq.freeEndIsotopic)
  | refl p => exact TangleB.isotopicToImage_iff.2 (TangleB.FreeEndIsotopic.refl _)
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- A rescaled tangle represents the same morphism, if its end points are the same. -/
theorem mk_eq_mk_of_toFun_eq {p q : Rep s t} {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) (hg : ContDiff ℝ ∞ g) (hg' : ∀ z, 0 < deriv g z)
    {T : Tangle q.1.1} (hT : T.orientedImage = p.1.2.orientedImage)
    (h : ∀ x, q.1.2.toFun x = !₂[f (T.toFun x 0), T.toFun x 1, g (T.toFun x 2)]) :
    mk p = mk q :=
  Quot.sound ⟨T, hT, f, g, hf, hf', hg, hg', q.1.2, h, fun _ => q.1.2, rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl, q.2.2.2.2.2⟩, fun i => (q.1.2.circ_contDiff i).comp contDiff_snd,
    fun j => (q.1.2.arc_contDiff j).comp contDiff_snd⟩

/-- Tangles that are isotopic with free ends represent one morphism: as their end points are the
same, these need not move, and the tangles stay vertical near them. -/
theorem mk_eq_mk_of_isotopicToImage {p q : Rep s t}
    (h : p.1.2.toTangleB.IsotopicToImage q.1.2.toTangleB) : mk p = mk q := by
  obtain ⟨⟨X, P⟩, hPb, hPt, hPbX, hPtX, vP⟩ := p
  obtain ⟨⟨Y, Q⟩, hQb, hQt, hQbX, hQtX, vQ⟩ := q
  change P.toTangleB.IsotopicToImage Q.toTangleB at h
  set m := Tangle.BoxMap.ofHeight (max P.width Q.width) P.height_pos Q.height_pos with hm
  set P' := (P.widen _ (le_max_left P.width Q.width)).rescale m rfl rfl with hP'
  have vP' : P'.VerticalNearEnds := (Tangle.VerticalNearEnds.widen vP _ _).rescale m rfl rfl
  have e : mk ⟨⟨X, P⟩, hPb, hPt, hPbX, hPtX, vP⟩ =
      (mk ⟨⟨X, P'⟩, hPb, hPt, hPbX, hPtX, vP'⟩ : OrientedTangleHom s t) :=
    mk_eq_mk_of_toFun_eq m.contDiff_φ m.deriv_φ_pos m.contDiff_γ m.deriv_γ_pos
      (T := P) rfl fun x => Tangle.rescale_toFun (P.widen _ _) m rfl rfl x
  rw [e]
  have hPP' : P'.toTangleB.IsotopicToImage (Q.widen _ (le_max_right P.width Q.width)).toTangleB :=
    (isotopicToImage_of_mk_eq e.symm).trans (h.trans
      (Tangle.isotopicToImage_of_orientedImage_eq (P := Q) rfl rfl))
  obtain ⟨H, ρ, hH, hρ, off, img⟩ := hPP'.exists_isAmbientIsotopyRel rfl rfl vP'.hasVerticalEnds
    (Tangle.VerticalNearEnds.widen vQ _ _).hasVerticalEnds (by
      rintro x z (rfl | rfl)
      · refine exists_congr fun v => ?_
        rw [vP'.mem_carrier_bottom_iff,
          (Tangle.VerticalNearEnds.widen vQ _ _).mem_carrier_bottom_iff]
        exact (exists_getElem_iff_of_ofFn_eq hPb hPbX x v).trans
          (exists_getElem_iff_of_ofFn_eq hQb hQbX x v).symm
      · refine exists_congr fun v => ?_
        refine (vP'.mem_carrier_top_iff x v).trans (Iff.trans ?_
          ((Tangle.VerticalNearEnds.widen vQ _ (le_max_right P.width Q.width)).mem_carrier_top_iff
            x v).symm)
        exact (exists_getElem_iff_of_ofFn_eq hPt hPtX x v).trans
          (exists_getElem_iff_of_ofFn_eq hQt hQtX x v).symm)
  exact (Quot.sound ⟨P'.stage H hH 1, Tangle.orientedImage_eq_of_toTangleB
    ((congrArg TangleB.orientedCarrier (P'.toTangleB_stage H hH 1)).trans img),
      (vP'.verticalEquivalent_stage hH hρ off).symm⟩ : mk _ = mk _).symm

/-- A stack of tangles that represent composable morphisms is a product of parametrised
tangles. -/
theorem isProduct_of_isStack {F : Rep s t} {G : Rep t u} {H : Rep s u}
    (h : G.1.2.IsStack F.1.2 H.1.2) :
    G.1.2.toTangleB.IsProduct F.1.2.toTangleB H.1.2.toTangleB :=
  h.isProduct fun x v => by
    rw [G.2.2.2.2.2.mem_carrier_bottom_iff, F.2.2.2.2.2.mem_carrier_top_iff]
    exact (exists_getElem_iff_of_ofFn_eq G.2.1 G.2.2.2.1 x v).trans
      (exists_getElem_iff_of_ofFn_eq F.2.2.1 F.2.2.2.2.1 x v).symm

/-- **The composite of two morphisms of oriented tangles is unique.** -/
theorem IsComp.unique {f : OrientedTangleHom s t} {g : OrientedTangleHom t u}
    {h h' : OrientedTangleHom s u} (hc : IsComp f g h) (hc' : IsComp f g h') : h = h' := by
  obtain ⟨F, G, H, hF, hG, rfl, hH⟩ := hc
  obtain ⟨F', G', H', hF', hG', rfl, hH'⟩ := hc'
  exact mk_eq_mk_of_isotopicToImage ((isProduct_of_isStack hH).isotopicToImage
    (isProduct_of_isStack hH') G.2.2.2.2.2.hasVerticalEnds G'.2.2.2.2.2.hasVerticalEnds
    F.2.2.2.2.2.hasVerticalEnds F'.2.2.2.2.2.hasVerticalEnds
    (isotopicToImage_of_mk_eq (hG.trans hG'.symm)) (isotopicToImage_of_mk_eq (hF.trans hF'.symm)))


/-- Tangles with one oriented image represent the same morphism. -/
theorem mk_eq_mk_of_orientedImage_eq {p q : Rep s t}
    (h : q.1.2.orientedImage = p.1.2.orientedImage) : mk p = mk q :=
  mk_eq_mk_of_toFun_eq contDiff_id (fun x => by simp) contDiff_id (fun x => by simp) h
    fun _ => (Tangle.vec_apply_eq _).symm

/-- A morphism is represented by the tangles that represent it in wider boxes. -/
theorem mk_widen (p : Rep s t) (w : ℝ) (hw : p.1.2.width ≤ w) :
    mk ⟨⟨p.1.1, p.1.2.widen w hw⟩, p.2⟩ = mk p :=
  mk_eq_mk_of_orientedImage_eq (q := p) rfl

/-- Tangles of one width that represent composable morphisms have a stack that represents a
morphism. -/
theorem exists_rep_isStack (F : Rep s t) (G : Rep t u) (h : G.1.2.width = F.1.2.width) :
    ∃ H : Rep s u, G.1.2.IsStack F.1.2 H.1.2 := by
  obtain ⟨X, H, hb, ht, hbX, htX, vH, hH⟩ := exists_isStack F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2.1
    F.2.2.2.2.2 G.2.1 G.2.2.1 G.2.2.2.1 G.2.2.2.2.1 G.2.2.2.2.2 h
  exact ⟨⟨⟨X, H⟩, hb, ht, hbX, htX, vH⟩, hH⟩

/-- **Composition of morphisms of oriented tangles is associative.** -/
theorem IsComp.assoc {f : OrientedTangleHom s t} {g : OrientedTangleHom t u}
    {k : OrientedTangleHom u v} {a : OrientedTangleHom s u} {b : OrientedTangleHom t v}
    {x y : OrientedTangleHom s v} (ha : IsComp f g a) (hx : IsComp a k x) (hb : IsComp g k b)
    (hy : IsComp f b y) : x = y := by
  obtain ⟨F₀, rfl⟩ := Quot.exists_rep f
  obtain ⟨G₀, rfl⟩ := Quot.exists_rep g
  obtain ⟨K₀, rfl⟩ := Quot.exists_rep k
  obtain ⟨w, hF, hG, hK⟩ : ∃ w, F₀.1.2.width ≤ w ∧ G₀.1.2.width ≤ w ∧ K₀.1.2.width ≤ w :=
    ⟨max F₀.1.2.width (max G₀.1.2.width K₀.1.2.width), by simp, by simp, by simp⟩
  set F : Rep s t := ⟨⟨F₀.1.1, F₀.1.2.widen w hF⟩, F₀.2⟩
  set G : Rep t u := ⟨⟨G₀.1.1, G₀.1.2.widen w hG⟩, G₀.2⟩
  set K : Rep u v := ⟨⟨K₀.1.1, K₀.1.2.widen w hK⟩, K₀.2⟩
  obtain ⟨A, hA⟩ := exists_rep_isStack F G rfl
  obtain ⟨B, hB⟩ := exists_rep_isStack G K rfl
  obtain ⟨X, hX⟩ := exists_rep_isStack A K hA.1
  obtain ⟨Y, hY⟩ := exists_rep_isStack F B hB.1.symm
  obtain rfl : a = mk A := ha.unique ⟨F, G, A, mk_widen _ _ _, mk_widen _ _ _, rfl, hA⟩
  obtain rfl : b = mk B := hb.unique ⟨G, K, B, mk_widen _ _ _, mk_widen _ _ _, rfl, hB⟩
  rw [hx.unique ⟨A, K, X, rfl, mk_widen _ _ _, rfl, hX⟩,
    hy.unique ⟨F, B, Y, mk_widen _ _ _, rfl, rfl, hY⟩]
  refine mk_eq_mk_of_orientedImage_eq ?_
  have e : ∀ q : EuclideanSpace ℝ (Fin 3), q + !₂[0, 0, G.1.2.height] + !₂[0, 0, F.1.2.height] =
      q + !₂[0, 0, A.1.2.height] := fun q => by
    rw [hA.2.2.1, add_assoc]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [hY.2.2.2, hX.2.2.2, hA.2.2.2, hB.2.2.2, image_union, image_image, union_assoc]
  simp only [e]

/-- A tangle all of whose directions are vertical is a left identity. -/
theorem isComp_left_of_vertical (I : Rep s s)
    (hI : ∀ q ∈ I.1.2.orientedImage, q.2 0 = 0 ∧ q.2 1 = 0) (f : OrientedTangleHom s t) :
    IsComp (mk I) f f := by
  obtain ⟨F, rfl⟩ := Quot.exists_rep f
  obtain ⟨H, hH⟩ := exists_rep_isStack
    ⟨⟨_, I.1.2.widen _ (le_max_left I.1.2.width F.1.2.width)⟩, I.2⟩
    ⟨⟨_, F.1.2.widen _ (le_max_right I.1.2.width F.1.2.width)⟩, F.2⟩ rfl
  exact ⟨_, _, H, mk_widen I _ _, mk_widen F _ _, (mk_eq_mk_of_isotopicToImage
    ((isProduct_of_isStack hH).isotopicToImage_of_vertical_right
      (Tangle.forall_orientedCarrier_vertical hI))).trans (mk_widen F _ _), hH⟩

/-- A tangle all of whose directions are vertical is a right identity. -/
theorem isComp_right_of_vertical (I : Rep t t)
    (hI : ∀ q ∈ I.1.2.orientedImage, q.2 0 = 0 ∧ q.2 1 = 0) (f : OrientedTangleHom s t) :
    IsComp f (mk I) f := by
  obtain ⟨F, rfl⟩ := Quot.exists_rep f
  obtain ⟨H, hH⟩ := exists_rep_isStack
    ⟨⟨_, F.1.2.widen _ (le_max_left F.1.2.width I.1.2.width)⟩, F.2⟩
    ⟨⟨_, I.1.2.widen _ (le_max_right F.1.2.width I.1.2.width)⟩, I.2⟩ rfl
  exact ⟨_, _, H, mk_widen F _ _, mk_widen I _ _, (mk_eq_mk_of_isotopicToImage
    ((isProduct_of_isStack hH).isotopicToImage_of_vertical_left
      (Tangle.forall_orientedCarrier_vertical hI))).trans (mk_widen F _ _), hH⟩

end OrientedTangleHom
