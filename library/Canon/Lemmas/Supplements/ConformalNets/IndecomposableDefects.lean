/-
A defect that is no direct sum of two others has factors for its algebras.
-/
import Canon.ConformalNet.FullyDualizable
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.DefectCovariance
import Canon.Lemmas.ConformalNet.MoveCut
import Canon.Lemmas.FurtherNotions.ConformalNets.DefectSummand

/-!
# Indecomposable defects

A defect is irreducible when it is no direct sum of two others. Its algebras on genuinely bicoloured
intervals are then factors: by inner covariance a central element comes from every neighbourhood of
the colour change, and as embeddings are the identity there it belongs to a family of central
elements, one in each algebra, that the maps of all embeddings respect.

## Main results

* `Supplements.exists_defectProjections`: central projections extend to compatible families.
* `Supplements.isFactor_of_indecomposable`: the algebras of an irreducible defect are factors.
* `Supplements.isSemisimple_defect_iff`: semisimple defects are the finite direct sums of
  irreducible ones.
-/

open Set VonNeumannAlgebra ConformalNet FurtherNotions.ConformalNets
open scoped ContDiff

noncomputable section

namespace Supplements

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net} {D : BicolouredNet A B} {I J : BiInterval}

/-- An element that commutes with the images of two oriented homomorphisms commutes with the algebra
that they generate. -/
theorem commute_of_generated {M₁ M₂ M : VonNeumannAlgCat.{0}} {p₁ p₂ : Prop}
    {f₁ : M₁.Elements →ₗ[ℂ] M.Elements} {f₂ : M₂.Elements →ₗ[ℂ] M.Elements}
    (h₁ : IsOrientedHom p₁ f₁) (h₂ : IsOrientedHom p₂ f₂)
    (hgen : M.alg.IsGeneratedBy (range (fun x => (f₁ x).1) ∪ range fun y => (f₂ y).1))
    {w : M.Elements} (hw₁ : ∀ x, Commute w (f₁ x)) (hw₂ : ∀ y, Commute w (f₂ y))
    (u : M.Elements) : Commute w u :=
  mul_eq_mul_of_generated h₁ h₂ hgen (NormalStarAlgHom.id M.alg) (NormalStarAlgHom.id M.alg) w
    hw₁ hw₂ u

/-- A central element of the algebra of a subinterval that reaches no end is central in the algebra
of the interval. -/
theorem commute_map_incl (hD : D.IsDefect) (h₁ : J.lo < I.lo) (h₂ : I.hi < J.hi)
    {z : (D.alg I).Elements} (hz : ∀ x, Commute z x) (y : (D.alg J).Elements) :
    Commute (D.map (BiInterval.Emb.incl h₁.le h₂.le) z) y := by
  let Q : BiInterval := ⟨⟨I.lo, J.hi, I.lo_neg.trans J.hi_pos⟩, I.lo_neg, J.hi_pos, J.positive⟩
  let ιQ : BiInterval.Emb Q J := BiInterval.Emb.incl h₁.le le_rfl
  let ιI : BiInterval.Emb I Q := BiInterval.Emb.incl le_rfl h₂.le
  have hdisj : ∀ a b c : ℝ, Disjoint (interior (Icc a b)) (interior (Icc b c)) := fun a b c => by
    rw [interior_Icc, interior_Icc]
    exact disjoint_left.2 fun t h h' => lt_asymm h.2 h'.1
  have hQ : ∀ q, Commute (D.map ιI z) q := by
    let κ := Q.finalBlack I.hi_pos h₂
    have hκ : κ.toEmb.range = Icc I.hi J.hi := Interval.Emb.range_incl
      (I := Q.toInterval.final h₂) (J := Q.toInterval) (I.lo_neg.trans I.hi_pos).le le_rfl
    have hι : ιI.toEmb.range = Icc I.lo I.hi :=
      Interval.Emb.range_incl (I := I.toInterval) (J := Q.toInterval) le_rfl h₂.le
    refine commute_of_generated (D.map_oriented ιI) (D.black_oriented κ)
      (hD.additivity_black ιI κ ?_) (fun x => (D.map_oriented ιI).commute (hz x)) fun b =>
        hD.locality_black ιI κ ?_ z b
    · rw [hκ, hι]
      exact Icc_union_Icc_eq_Icc (I.lo_neg.trans I.hi_pos).le h₂.le
    · rw [hκ, hι]
      exact hdisj _ _ _
  let ι := J.initialWhite h₁ I.lo_neg
  have hι : ι.toEmb.range = Icc J.lo I.lo := Interval.Emb.range_incl
    (I := J.toInterval.initial h₁) (J := J.toInterval) le_rfl (I.lo_neg.trans J.hi_pos).le
  have hιQ : ιQ.toEmb.range = Icc I.lo J.hi :=
    Interval.Emb.range_incl (I := Q.toInterval) (J := J.toInterval) h₁.le le_rfl
  have hιI : (BiInterval.Emb.incl h₁.le h₂.le : BiInterval.Emb I J).toEmb.range = Icc I.lo I.hi :=
    Interval.Emb.range_incl (I := I.toInterval) (J := J.toInterval) h₁.le h₂.le
  refine commute_of_generated (D.map_oriented ιQ) (D.white_oriented ι)
    (hD.additivity_white ιQ ι ?_) (fun q => ?_) (fun a => hD.locality_white _ ι ?_ z a) y
  · rw [hι, hιQ, union_comm]
    exact Icc_union_Icc_eq_Icc h₁.le (I.lo_neg.trans J.hi_pos).le
  · have h := (D.map_oriented ιQ).commute (hQ q)
    rwa [← D.map_comp] at h
  · rw [hι, hιI]
    exact (hdisj _ _ _).symm

/-- The interval `[-δ, δ]` around the colour change. -/
def smallInterval {δ : ℝ} (h : 0 < δ) (b : Bool) : BiInterval :=
  ⟨⟨-δ, δ, neg_lt_self h⟩, neg_lt_zero.2 h, h, b⟩

/-- A smooth increasing function moves the ends of `J` to `-δ` and `δ`; it is the identity near the
colour change and outside a neighbourhood of `J`. -/
theorem exists_shrinking (J : BiInterval) {δ : ℝ} (h : 0 < δ) (h₁ : J.lo < -δ) (h₂ : δ < J.hi) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧ F J.lo = -δ ∧ F J.hi = δ ∧
      (∀ x, |x| < δ / 2 → F x = x) ∧
        ∃ ε > (0 : ℝ), ∀ x, x ≤ J.lo - 1 + ε ∨ J.hi + 1 - ε ≤ x → F x = x := by
  obtain ⟨F₁, hF₁, hd₁, hp₁, ε₁, hε₁, hf₁⟩ := Interval.Emb.exists_moving_fun
    (a := J.lo - 1) (b := -(δ / 2)) (p := J.lo) (q := -δ) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
  obtain ⟨F₂, hF₂, hd₂, hp₂, ε₂, hε₂, hf₂⟩ := Interval.Emb.exists_moving_fun
    (a := δ / 2) (b := J.hi + 1) (p := J.hi) (q := δ) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩
  refine ⟨F₁ ∘ F₂, hF₁.comp hF₂, fun x => ?_, ?_, ?_, fun x hx => ?_, min (min ε₁ ε₂) 1,
    lt_min (lt_min hε₁ hε₂) one_pos, fun x hx => ?_⟩
  · rw [deriv_comp _ (hF₁.differentiable (by simp) _) (hF₂.differentiable (by simp) _)]
    exact mul_pos (hd₁ _) (hd₂ x)
  · rw [Function.comp_apply, hf₂ _ (.inl (by linarith)), hp₁]
  · rw [Function.comp_apply, hp₂, hf₁ _ (.inr (by linarith))]
  · obtain ⟨h3, h4⟩ := abs_lt.1 hx
    rw [Function.comp_apply, hf₂ _ (.inl (by linarith)), hf₁ _ (.inr (by linarith))]
  · have h3 : min (min ε₁ ε₂) 1 ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have h4 : min (min ε₁ ε₂) 1 ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have h5 : min (min ε₁ ε₂) 1 ≤ 1 := min_le_right _ _
    rcases hx with hx | hx
    · rw [Function.comp_apply, hf₂ _ (.inl (by linarith)), hf₁ _ (.inl (by linarith))]
    · rw [Function.comp_apply, hf₂ _ (.inr (by linarith)), hf₁ _ (.inr (by linarith))]

/-- A central element comes from every small neighbourhood of the colour change. -/
theorem exists_map_incl_eq (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms) (hD : D.IsDefect)
    {δ : ℝ} (h : 0 < δ) (h₁ : J.lo < -δ) (h₂ : δ < J.hi) {z : (D.alg J).Elements}
    (hz : ∀ x, Commute z x) : ∃ w : (D.alg (smallInterval h J.positive)).Elements,
      (∀ x, Commute w x) ∧ D.map (BiInterval.Emb.incl h₁.le h₂.le) w = z := by
  obtain ⟨F, hF, hd, hlo, hhi, hnear, ε, hε, hend⟩ := exists_shrinking J h h₁ h₂
  have hmono : StrictMono F := strictMono_of_deriv_pos hd
  let S := smallInterval h J.positive
  let K : BiInterval := ⟨⟨J.lo - 1, J.hi + 1, by linarith [J.lt]⟩, by linarith [J.lo_neg],
    by linarith [J.hi_pos], J.positive⟩
  have hKlo : F (J.lo - 1) = J.lo - 1 := hend _ (.inl (by linarith))
  have hKhi : F (J.hi + 1) = J.hi + 1 := hend _ (.inr (by linarith))
  have hK : ∀ x ∈ K.toInterval.carrier, F x ∈ K.toInterval.carrier := fun x hx =>
    ⟨hKlo.ge.trans (hmono.monotone hx.1), (hmono.monotone hx.2).trans hKhi.le⟩
  let φ : BiInterval.Emb K K := ⟨.ofFun F hF (fun x _ => (hd x).ne') hK, δ / 2, half_pos h,
    fun x hx => hnear x hx⟩
  let ψ : BiInterval.Emb J S := ⟨.ofFun F hF (fun x _ => (hd x).ne') fun x hx =>
    ⟨hlo.ge.trans (hmono.monotone hx.1), (hmono.monotone hx.2).trans hhi.le⟩, δ / 2, half_pos h,
    fun x hx => hnear x hx⟩
  let ι : BiInterval.Emb S J := BiInterval.Emb.incl h₁.le h₂.le
  let κ : BiInterval.Emb J K := BiInterval.Emb.incl (by linarith : J.lo - 1 ≤ J.lo)
    (by linarith : J.hi ≤ J.hi + 1)
  have hκ : ∀ y, Commute (D.map κ z) y :=
    commute_map_incl hD (sub_one_lt J.lo : K.lo < J.lo) (lt_add_one J.hi : J.hi < K.hi) hz
  obtain ⟨u, hu, hux⟩ := hD.innerCovariance hA hB (f := φ)
    (Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hK x x.2) fun y hy => by
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc K.lt.le hF.continuous.continuousOn
        (⟨hKlo.le.trans hy.1, hy.2.trans hKhi.ge⟩ : y ∈ Icc (F K.lo) (F K.hi))
      exact ⟨⟨x, hx⟩, rfl⟩)
    ⟨ε, hε, fun x hx => Subtype.ext (hend x (hx.imp le_of_lt le_of_lt))⟩
  have hw : D.map ι (D.map ψ z) = z := D.map_injective κ <| by
    rw [← D.map_comp, ← D.map_comp]
    change D.map (φ.comp κ) z = _
    rw [D.map_comp, hux, ← (hκ u).eq, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
  refine ⟨D.map ψ z, fun x => D.map_injective ι ?_, hw⟩
  rw [(D.map_oriented ι).map_mul rfl, (D.map_oriented ι).map_mul rfl, hw]
  exact (hz _).eq

/-- An injective oriented homomorphism keeps and reflects projections. -/
theorem isStarProjection_map_iff {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (hφ : IsOrientedHom p φ) (hi : Function.Injective φ)
    {e : M.Elements} : IsStarProjection (φ e) ↔ IsStarProjection e := by
  have hmul : φ e * φ e = φ (e * e) := by
    by_cases hp : p
    · rw [hφ.map_mul hp]
    · rw [hφ.map_mul_rev hp]
  rw [isStarProjection_iff, isStarProjection_iff, IsIdempotentElem, IsIdempotentElem,
    IsSelfAdjoint, IsSelfAdjoint, hmul, ← hφ.map_star, hi.eq_iff, hi.eq_iff]

/-- **Central projections extend**: each central projection of a defect belongs to a family of
central projections that the maps of all embeddings respect. -/
theorem exists_defectProjections (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms)
    (hD : D.IsDefect) {p : (D.alg I).Elements} (hp : ∀ x, Commute p x) (hp' : IsStarProjection p) :
    ∃ P : DefectProjections D, P.proj I = p := by
  let R := {δ : ℝ // 0 < δ ∧ I.lo < -δ ∧ δ < I.hi}
  choose w hw hwp using fun δ : R => exists_map_incl_eq hA hB hD δ.2.1 δ.2.2.1 δ.2.2.2 hp
  have hq : ∀ (J : BiInterval) (δ' δ : R) (h' : J.lo ≤ -δ' ∧ δ' ≤ J.hi)
      (h : J.lo ≤ -δ ∧ δ ≤ J.hi), (δ' : ℝ) ≤ δ →
        D.map (BiInterval.Emb.incl h'.1 h'.2) (w δ') =
          D.map (BiInterval.Emb.incl h.1 h.2) (w δ) := by
    intro J δ' δ h' h hδ
    let ι : BiInterval.Emb (smallInterval δ'.2.1 I.positive) (smallInterval δ.2.1 I.positive) :=
      BiInterval.Emb.incl (neg_le_neg hδ) hδ
    have hι : D.map ι (w δ') = w δ := D.map_injective (BiInterval.Emb.incl δ.2.2.1.le δ.2.2.2.le) <|
      ((D.map_comp _ _ _).symm.trans (hwp δ')).trans (hwp δ).symm
    rw [← hι, ← D.map_comp]
    rfl
  have hr : ∀ (J : BiInterval) (ε : ℝ), 0 < ε → ∃ δ : R, (J.lo < -δ ∧ δ < J.hi) ∧ δ < ε := by
    intro J ε hε
    obtain ⟨δ, h0, hδ⟩ := exists_between (lt_min (lt_min (lt_min (neg_pos.2 I.lo_neg) I.hi_pos)
      (lt_min (neg_pos.2 J.lo_neg) J.hi_pos)) hε)
    simp only [lt_min_iff] at hδ
    exact ⟨⟨δ, h0, by linarith [hδ.1.1.1], hδ.1.1.2⟩, ⟨by linarith [hδ.1.2.1], hδ.1.2.2⟩, hδ.2⟩
  choose r hr' using fun J => hr J 1 one_pos
  refine ⟨⟨fun J => D.map (BiInterval.Emb.incl (hr' J).1.1.le (hr' J).1.2.le) (w (r J)),
    fun J => commute_map_incl hD (hr' J).1.1 (hr' J).1.2 (hw (r J)), fun J => ?_,
    fun {J K} f => ?_⟩, hwp (r I)⟩
  · rw [isStarProjection_map_iff (D.map_oriented _) (D.map_injective _),
      ← isStarProjection_map_iff (D.map_oriented _) (D.map_injective
        (BiInterval.Emb.incl (r J).2.2.1.le (r J).2.2.2.le)), hwp]
    exact hp'
  · obtain ⟨ε, hε, hf⟩ := f.eq_self_near
    obtain ⟨δ, hδ, hδ'⟩ := hr J (min ε (min (r J) (r K)))
      (lt_min hε (lt_min (r J).2.1 (r K).2.1))
    simp only [lt_min_iff] at hδ'
    rw [← hq J δ (r J) ⟨hδ.1.le, hδ.2.le⟩ ⟨(hr' J).1.1.le, (hr' J).1.2.le⟩ hδ'.2.1.le,
      ← hq K δ (r K) ⟨by linarith [(hr' K).1.1], by linarith [(hr' K).1.2]⟩
        ⟨(hr' K).1.1.le, (hr' K).1.2.le⟩ hδ'.2.2.le, ← D.map_comp]
    exact congrArg (fun g => D.map g (w δ)) (BiInterval.Emb.ext (funext fun x => Subtype.ext
      (hf _ ((abs_le.2 x.2).trans_lt hδ'.1))))

/-- The complementary family of central projections. -/
def complement (P : DefectProjections D) : DefectProjections D where
  proj I := 1 - P.proj I
  commute I x := (Commute.one_left x).sub_left (P.commute I x)
  isStarProjection I := (P.isStarProjection I).one_sub
  map_proj f := by rw [map_sub, (D.map_oriented f).map_one, P.map_proj]

/-- In a family that cuts out the zero functor the projections are zero. -/
theorem proj_eq_zero (P : DefectProjections D) (h : Subsingleton (P.summand.alg I).Elements) :
    P.proj I = 0 := by
  have : Subsingleton (P.summandAlg I).Elements := h
  rw [← one_mul (P.proj I), ← P.extend_projection, Subsingleton.elim (P.projection I 1) 0, map_zero]

/-- **The algebras of an irreducible defect are factors.**  A defect is irreducible when one summand
is zero in every decomposition of it as a direct sum of two defects. -/
theorem isFactor_of_indecomposable (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms)
    (hD : D.IsDefect)
    (h : ∀ (E : Fin 2 → BicolouredNet A B)
      (π : ∀ i I, (D.alg I).Elements →⋆ₐ[ℂ] ((E i).alg I).Elements), (∀ i, (E i).IsDefect) →
      (∀ I, Function.Bijective fun (x : (D.alg I).Elements) i => π i I x) →
      (∀ i I,
        (∀ {J : BiInterval} (f : BiInterval.Emb J I) x, π i I (D.map f x) = (E i).map f (π i J x)) ∧
        (∀ {K : Interval} (g : BiInterval.WhiteEmb K I) x, π i I (D.white g x) = (E i).white g x) ∧
        ∀ {K : Interval} (g : BiInterval.BlackEmb K I) x, π i I (D.black g x) = (E i).black g x) →
      ∃ i, ∀ I, Subsingleton ((E i).alg I).Elements) (I : BiInterval) :
    (D.alg I).alg.IsFactor := by
  refine isFactor_iff_isFactorB.2 fun z hz hz' => ?_
  by_contra hs
  push Not at hs
  obtain ⟨e, he, he', he0, he1⟩ := exists_isStarProjection_ne_zero_ne_one
    (centreAlgebra (D.alg I).alg) ((mem_centreAlgebra _).2 ⟨hz, hz'⟩) hs
  obtain ⟨heM, hec⟩ := (mem_centreAlgebra _).1 he
  obtain ⟨P, hP⟩ := exists_defectProjections hA hB hD (p := ⟨e, heM⟩)
    (fun x => Subtype.ext (mem_commutant_iff.1 hec _ x.2).symm)
    ⟨Subtype.ext he'.isIdempotentElem, Subtype.ext he'.isSelfAdjoint⟩
  have hPP (J : BiInterval) : P.proj J * (complement P).proj J = 0 := by
    rw [complement, mul_sub, mul_one, (P.isStarProjection J).isIdempotentElem, sub_self]
  have ho : ∀ i j, i ≠ j → ∀ J, (![P, complement P] i).proj J * (![P, complement P] j).proj J = 0 :=
    Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => hPP⟩,
      Fin.forall_fin_two.2 ⟨fun _ J => (P.commute J _).eq.symm.trans (hPP J),
        fun h => absurd rfl h⟩⟩
  have hone (J : BiInterval) : ∑ i, (![P, complement P] i).proj J = 1 := by
    rw [Fin.sum_univ_two]
    exact add_sub_cancel (P.proj J) 1
  generalize hQ : ![P, complement P] = Q at ho hone
  obtain ⟨i, hi⟩ := h (fun i => (Q i).summand) (fun i => (Q i).projection)
    (fun i => (Q i).isDefect_summand hA hB hD) (DefectProjections.bijective_projection Q ho hone)
    fun i J => ⟨(Q i).projection_map, (Q i).projection_white, (Q i).projection_black⟩
  have h0 : ∃ i, (Q i).proj I = 0 := ⟨i, proj_eq_zero _ (hi I)⟩
  subst hQ
  rcases Fin.exists_fin_two.1 h0 with h0 | h0
  · exact he0 (congrArg Subtype.val (hP.symm.trans h0))
  · exact he1 (congrArg Subtype.val (hP.symm.trans (sub_eq_zero.1 h0).symm))

/-- A functor on bicoloured intervals that is zero on one of them is zero. -/
theorem subsingleton_alg (h : Subsingleton (D.alg I).Elements) (J : BiInterval) :
    Subsingleton (D.alg J).Elements := by
  obtain ⟨δ, h0, hδ⟩ := exists_between (lt_min (lt_min (neg_pos.2 I.lo_neg) I.hi_pos)
    (lt_min (neg_pos.2 J.lo_neg) J.hi_pos))
  simp only [lt_min_iff] at hδ
  let ι : BiInterval.Emb (smallInterval h0 true) I :=
    BiInterval.Emb.incl (le_neg_of_le_neg hδ.1.1.le) hδ.1.2.le
  let κ : BiInterval.Emb (smallInterval h0 true) J :=
    BiInterval.Emb.incl (le_neg_of_le_neg hδ.2.1.le) hδ.2.2.le
  have h1 : (1 : (D.alg (smallInterval h0 true)).Elements) = 0 :=
    D.map_injective ι (Subsingleton.elim _ _)
  exact subsingleton_of_zero_eq_one (by rw [← (D.map_oriented κ).map_one, h1, map_zero])

/-- **Factors do not decompose**: a defect whose algebras are factors is irreducible. -/
theorem exists_subsingleton (h : (D.alg I).alg.IsFactor) {E : Fin 2 → BicolouredNet A B}
    {π : ∀ i, (D.alg I).Elements →⋆ₐ[ℂ] ((E i).alg I).Elements}
    (hπ : Function.Bijective fun (x : (D.alg I).Elements) i => π i x) :
    ∃ i, ∀ J, Subsingleton ((E i).alg J).Elements := by
  obtain ⟨p, hp⟩ := hπ.2 fun i => if i = 0 then 1 else 0
  have h0 : π 0 p = 1 := congrFun hp 0
  have h1 : π 1 p = 0 := congrFun hp 1
  have hpc : ∀ y, y * p = p * y := fun y => hπ.1 <| funext <| Fin.forall_fin_two.2
    ⟨by simp [h0], by simp [h1]⟩
  obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 h _ p.2
    (mem_commutant_iff.2 fun y hy => congrArg Subtype.val (hpc ⟨y, hy⟩))
  have hc' : p = c • 1 := Subtype.ext hc
  rw [hc', map_smul, map_one] at h0 h1
  by_cases hc0 : c = 0
  · rw [hc0, zero_smul] at h0
    exact ⟨0, subsingleton_alg (subsingleton_of_zero_eq_one h0)⟩
  · exact ⟨1, subsingleton_alg (subsingleton_of_zero_eq_one
      ((smul_eq_zero.1 h1).resolve_left hc0).symm)⟩

/-- **Semisimple defects are the finite direct sums of irreducible ones**, that is of defects in
whose decompositions as a direct sum of two defects one summand is zero. -/
theorem isSemisimple_defect_iff (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms) :
    D.IsSemisimple ↔ D.IsDefect ∧ ∃ (n : ℕ) (E : Fin n → BicolouredNet A B)
      (π : ∀ i I, (D.alg I).Elements →⋆ₐ[ℂ] ((E i).alg I).Elements),
      (∀ i, (E i).IsDefect ∧ ∀ (F : Fin 2 → BicolouredNet A B)
        (ρ : ∀ j I, ((E i).alg I).Elements →⋆ₐ[ℂ] ((F j).alg I).Elements), (∀ j, (F j).IsDefect) →
        (∀ I, Function.Bijective fun (x : ((E i).alg I).Elements) j => ρ j I x) →
        (∀ j I,
          (∀ {J : BiInterval} (f : BiInterval.Emb J I) x,
            ρ j I ((E i).map f x) = (F j).map f (ρ j J x)) ∧
          (∀ {K : Interval} (g : BiInterval.WhiteEmb K I) x,
            ρ j I ((E i).white g x) = (F j).white g x) ∧
          ∀ {K : Interval} (g : BiInterval.BlackEmb K I) x,
            ρ j I ((E i).black g x) = (F j).black g x) →
        ∃ j, ∀ I, Subsingleton ((F j).alg I).Elements) ∧
      (∀ I, Function.Bijective fun (x : (D.alg I).Elements) i => π i I x) ∧ ∀ i I,
        (∀ {J : BiInterval} (f : BiInterval.Emb J I) x, π i I (D.map f x) = (E i).map f (π i J x)) ∧
        (∀ {K : Interval} (g : BiInterval.WhiteEmb K I) x, π i I (D.white g x) = (E i).white g x) ∧
        ∀ {K : Interval} (g : BiInterval.BlackEmb K I) x,
          π i I (D.black g x) = (E i).black g x := by
  constructor
  · rintro ⟨hD, n, E, π, hE, hπ⟩
    exact ⟨hD, n, E, π, fun i => ⟨(hE i).1, fun F ρ _ hρ _ =>
      exists_subsingleton ((hE i).2 BiInterval.standard) (hρ _)⟩, hπ⟩
  · rintro ⟨hD, n, E, π, hE, hπ⟩
    exact ⟨hD, n, E, π, fun i => ⟨(hE i).1, isFactor_of_indecomposable hA hB (hE i).1 (hE i).2⟩, hπ⟩

end Supplements
