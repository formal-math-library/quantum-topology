/-
Two bigons between two families of curves for the complex structure, and their conjugates.
-/
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap
import Canon.Lemmas.HeegaardFloer.Conjugation.Count
import Canon.Lemmas.HeegaardFloer.Conjugation.RegularDiscs
import Canon.Lemmas.HeegaardFloer.Conjugation.TopGenerator
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleHomology

/-!
# Two bigons and nothing else

On the torus the meridian and a sine wave over it have two crossings and two bigons from one to
the other.  For the complex structure each of them has one disc up to translation, which is
regular, and no other class of index one has a disc.  An antiholomorphic map carries this to the
image curves.

## Main definitions

* `StatementNotions.IsBigonPair a b z w φ O`: the discs between `a` and `b` are the `O true` and the
  `O false`, off `z` and only the first of them over `w`.

## Main results

* `StatementNotions.IsBigonPair.count_eq`: what it counts.
* `StatementNotions.IsBigonPair.conj`: the conjugate pair.
* `StatementNotions.exists_isBigonPair_wave`: the meridian and the sine wave.
-/

open scoped Manifold ContDiff ENNReal
open Metric Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open AnalyticDiagram.integralHomology (IsCounted count)
open FarFloer.ContactIndependence (IsIntegralTopGenerator nearlySymmetricFor
  signedNonPositiveDifferential)

noncomputable section

namespace StatementNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- For the complex structure the classes `φ` of discs between the tori of `a` and `b` have one disc
each up to translation, `O`, regular and of index one, off `z` and only the first over `w`; and no
other class of index one has a disc. -/
structure IsBigonPair (a b : Fin d → Set S) (z w : S) {x y : SymmetricProductSpace S d}
    (φ : Bool → WhitneyClass (torus a) (torus b) x y)
    (O : Bool → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop where
  /-- Each class has one disc. -/
  moduli_eq : ∀ s, unparametrizedModuli 𝓘(ℝ, Fin d → ℂ)
    (complexStructurePath (d := d) (SymmetricProductSpace S d)) (torus a) (torus b) x y (φ s) =
      {O s}
  /-- It is regular. -/
  regular : ∀ s, ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ)
    (complexStructurePath (d := d) (SymmetricProductSpace S d)) (torus a) (torus b) x y (φ s),
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 2 < p → p ≠ ⊤ →
        TR.IsRegularDisc p (complexStructurePath (d := d) (SymmetricProductSpace S d)) (torus a)
          (torus b) x y v
  /-- Its index is one. -/
  index : ∀ s μ, HasClassMaslovIndex SymmetricProductSpace.mk a b (φ s) μ ↔ μ = 1
  /-- It is off the first point. -/
  multiplicity : ∀ s n, HasClassMultiplicity SymmetricProductSpace.mk a b z (φ s) n ↔ n = 0
  /-- Only the first is over the second point. -/
  multiplicity' : ∀ s n, HasClassMultiplicity SymmetricProductSpace.mk a b w (φ s) n ↔
    n = bif s then 1 else 0
  /-- Classes of index one lead from `x` to `y`. -/
  eq_of_index : ∀ {x' y'}, x' ∈ torus a ∩ torus b → y' ∈ torus a ∩ torus b →
    ∀ ψ : WhitneyClass (torus a) (torus b) x' y',
      HasClassMaslovIndex SymmetricProductSpace.mk a b ψ 1 → x' = x ∧ y' = y
  /-- Those of index one with a disc are the two. -/
  exists_eq : ∀ ψ : WhitneyClass (torus a) (torus b) x y,
    HasClassMaslovIndex SymmetricProductSpace.mk a b ψ 1 → (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ)
      (complexStructurePath (d := d) (SymmetricProductSpace S d)) (torus a) (torus b) x y
        ψ).Nonempty → ∃ s, ψ = φ s

variable {a b : Fin d → Set S} {z w : S} {x y : SymmetricProductSpace S d}
  {φ : Bool → WhitneyClass (torus a) (torus b) x y}
  {O : Bool → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- A sum with two terms. -/
theorem finsum_eq_add {α M : Type*} [AddCommMonoid M] {F : α → M} {a b : α} (hab : a ≠ b)
    (h : ∀ x, x ≠ a → x ≠ b → F x = 0) : ∑ᶠ x, F x = F a + F b := by
  rw [← finsum_mem_pair hab]
  refine finsum_congr fun x => ?_
  by_cases hx : x ∈ ({a, b} : Set α)
  · simp [hx]
  · rw [mem_insert_iff, mem_singleton_iff, not_or] at hx
    simp [hx.1, hx.2, h x hx.1 hx.2]

namespace IsBigonPair

/-- The two classes differ. -/
theorem ne (h : IsBigonPair a b z w φ O) : φ true ≠ φ false := fun e => by
  have h1 := (h.multiplicity' true 1).2 rfl
  rw [e, h.multiplicity'] at h1
  exact one_ne_zero h1

/-- Nothing is counted but from `x` to `y`. -/
theorem count_eq_zero (h : IsBigonPair a b z w φ O) {x' y'} (hx : x' ∈ torus a ∩ torus b)
    (hy : y' ∈ torus a ∩ torus b) (hne : ¬ (x' = x ∧ y' = y))
    (W : WhitneyClass (torus a) (torus b) x' y' →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ) (n : ℤ) :
    count SymmetricProductSpace.mk a b z (complexStructurePath (d := d) (SymmetricProductSpace S d))
      x' y' W n = 0 := by
  classical
  unfold count
  split_ifs
  · rfl
  exact finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun hc =>
    hne (h.eq_of_index hx hy ψ ((hc.1 1).2 rfl))

/-- **The count of the two bigons.** -/
theorem count_eq (h : IsBigonPair a b z w φ O) (W : WhitneyClass (torus a) (torus b) x y →
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ) (n : ℤ) :
    count SymmetricProductSpace.mk a b z (complexStructurePath (d := d) (SymmetricProductSpace S d))
      x y W n = if n = 0 then W (φ true) (O true) + W (φ false) (O false) else 0 := by
  classical
  have hc : ∀ s n, IsCounted SymmetricProductSpace.mk a b z (φ s) n ↔ n = 0 := fun s n => by
    refine ⟨fun h' => ((h'.2 0).1 ((h.multiplicity s 0).2 rfl)).symm, ?_⟩
    rintro rfl
    exact ⟨h.index s, h.multiplicity s⟩
  unfold count
  by_cases hn : n < 0
  · rw [if_pos hn, if_neg (by omega)]
  rw [if_neg hn]
  refine (finsum_eq_add h.ne fun ψ h1 h2 => ?_).trans ?_
  · refine ite_eq_right_iff.2 fun hψ => ?_
    refine (congrArg (fun S => ∑ᶠ O ∈ S, W ψ O) (not_nonempty_iff_eq_empty.1 fun h' => ?_)).trans
      finsum_mem_empty
    obtain ⟨s, hs⟩ := h.exists_eq ψ ((hψ.1 1).2 rfl) h'
    cases s
    exacts [h2 hs, h1 hs]
  have hs : ∀ s, ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ)
      (complexStructurePath (d := d) (SymmetricProductSpace S d)) (torus a) (torus b) x y (φ s),
        W (φ s) O = W (φ s) (O s) := fun s =>
    (congrArg (fun S => ∑ᶠ O ∈ S, W (φ s) O) (h.moduli_eq s)).trans finsum_mem_singleton
  refine (congrArg₂ (· + ·) (if_congr (hc true n) (hs true) rfl)
    (if_congr (hc false n) (hs false) rfl)).trans ?_
  split_ifs <;> simp

/-- Modulo two the bigons cancel. -/
theorem levelCount_eq_zero (h : IsBigonPair a b z w φ O) {x' y'} (hx : x' ∈ torus a ∩ torus b)
    (hy : y' ∈ torus a ∩ torus b) (n : ℤ) : levelCount SymmetricProductSpace.mk a b z
      (complexStructurePath (d := d) (SymmetricProductSpace S d)) x' y' n = 0 := by
  unfold levelCount diskCount
  split_ifs with hn
  · rfl
  by_cases hxy : x' = x ∧ y' = y
  · obtain ⟨rfl, rfl⟩ := hxy
    have hs : ∀ s, (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ)
        (complexStructurePath (d := d) (SymmetricProductSpace S d)) (torus a) (torus b) x' y'
        (φ s)).ncard = 1 := fun s => (congrArg ncard (h.moduli_eq s)).trans (ncard_singleton _)
    have h0 : ∀ ψ, HasClassMaslovIndex SymmetricProductSpace.mk a b ψ 1 → ψ ≠ φ true →
        ψ ≠ φ false → (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ)
        (complexStructurePath (d := d) (SymmetricProductSpace S d)) (torus a) (torus b) x' y'
        ψ).ncard = 0 := fun ψ hψ h1 h2 => by
      refine (congrArg ncard (not_nonempty_iff_eq_empty.1 fun h' => ?_)).trans (ncard_empty _)
      obtain ⟨s, rfl⟩ := h.exists_eq ψ hψ h'
      cases s
      exacts [h2 rfl, h1 rfl]
    refine (finsum_eq_add h.ne fun ψ h1 h2 => ?_).trans ?_
    · split_ifs with hc
      exacts [congrArg Nat.cast (h0 ψ hc.1 h1 h2), rfl]
    by_cases h0' : n = 0
    · exact (congrArg₂ (· + ·)
        ((if_pos ⟨(h.index _ 1).2 rfl, fun μ => (h.index _ μ).1, fun k =>
          h0' ▸ h.multiplicity _ k⟩).trans (congrArg Nat.cast (hs true)))
        ((if_pos ⟨(h.index _ 1).2 rfl, fun μ => (h.index _ μ).1, fun k =>
          h0' ▸ h.multiplicity _ k⟩).trans (congrArg Nat.cast (hs false)))).trans (by decide)
    · exact (congrArg₂ (· + ·)
        (if_neg fun hc => h0' ((hc.2.2 0).1 ((h.multiplicity _ 0).2 rfl)).symm)
        (if_neg fun hc => h0' ((hc.2.2 0).1 ((h.multiplicity _ 0).2 rfl)).symm)).trans (add_zero 0)
  · refine finsum_eq_zero_of_forall_eq_zero fun ψ => ?_
    split_ifs with hc
    exacts [absurd (h.eq_of_index hx hy ψ hc.1) hxy, rfl]

/-- Modulo two the differential is zero. -/
theorem nonPositiveDifferential_eq_zero (h : IsBigonPair a b z w φ O) :
    nonPositiveDifferential a b z (complexStructurePath (d := d) (SymmetricProductSpace S d)) =
      0 := by
  refine Finsupp.lhom_ext fun p r => ?_
  unfold nonPositiveDifferential levelDifferential
  rw [Finsupp.linearCombination_single]
  simp [h.levelCount_eq_zero]

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o : CoherentOrientation 𝒥 (torus a) (torus b)}

/-- When the signs of the two discs cancel, the differential over the integers is zero. -/
theorem signedNonPositiveDifferential_eq_zero (h : IsBigonPair a b z w φ O)
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (hs : o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
        (complexStructurePath (d := d) (SymmetricProductSpace S d)) (φ true) (O true) +
      o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
        (complexStructurePath (d := d) (SymmetricProductSpace S d)) (φ false) (O false) = 0) :
    signedNonPositiveDifferential a b z o
      (complexStructurePath (d := d) (SymmetricProductSpace S d)) = 0 := by
  have key : ∀ (x' y' : ↥(torus a ∩ torus b)) (n : ℤ), count SymmetricProductSpace.mk a b z
      (complexStructurePath (d := d) (SymmetricProductSpace S d)) x'.1 y'.1
      (fun ψ V => o.diskSign (x := x') (y := y')
        (complexStructurePath (d := d) (SymmetricProductSpace S d)) ψ V) n = 0 := by
    rintro ⟨x', hx'⟩ ⟨y', hy'⟩ n
    by_cases hxy : x' = x ∧ y' = y
    · obtain ⟨rfl, rfl⟩ := hxy
      refine (h.count_eq _ n).trans ?_
      split_ifs
      exacts [hs, rfl]
    · exact h.count_eq_zero hx' hy' hxy _ n
  refine Finsupp.lhom_ext fun p r => ?_
  unfold signedNonPositiveDifferential levelDifferential
  rw [Finsupp.linearCombination_single]
  simp [key]

/-- **The top generator over the integers**: a crossing that is the top generator modulo two, for a
system in which the two discs cancel, where the complex structure is regular. -/
theorem isIntegralTopGenerator (h : IsBigonPair a b z w φ O) {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
    (hJ : Published2.RegularPath.IsRegular a b B V g
      (complexStructurePath (d := d) (SymmetricProductSpace S d)))
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    (hs : o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
        (complexStructurePath (d := d) (SymmetricProductSpace S d)) (φ true) (O true) +
      o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
        (complexStructurePath (d := d) (SymmetricProductSpace S d)) (φ false) (O false) = 0)
    {p : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ))}
    (hp : IsTopGenerator a b z (complexStructurePath (d := d) (SymmetricProductSpace S d))
      (Finsupp.single p 1)) :
    IsIntegralTopGenerator a b z B o (complexStructurePath (d := d) (SymmetricProductSpace S d))
      (Finsupp.single p 1) := by
  have hd := h.nonPositiveDifferential_eq_zero
  have hd' := h.signedNonPositiveDifferential_eq_zero hx hy hs
  obtain ⟨h1, M, e, hM, hhom, -, hne, hgen, hmax⟩ := hp
  have hsupp : ∀ {R : Type} [Semiring R] [Nontrivial R]
      (q q' : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ))),
      q' ∈ (Finsupp.single q (1 : R)).support → q' = q := fun q q' h => by
    rwa [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h
  rw [hd, LinearMap.range_zero] at hgen hmax
  have htop : ∀ (e' : ℤ) (q : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ))), e ≤ e' →
      IsTorsionGenerator a b z q.1 ∧ M q.1 + 2 * (q.2 : ℤ) = e' → q = p := fun e' q he hq => by
    have hh : IsHomogeneousTorsion a b z M e' (Finsupp.single q 1) := fun q' h' =>
      hsupp q q' h' ▸ hq
    rcases he.lt_or_eq with hlt | rfl
    · exact absurd (hmax e' _ hlt hh rfl) (by simp)
    · rcases hgen _ hh rfl with h' | h'
      · exact absurd h' (by simp)
      · exact Finsupp.single_left_injective one_ne_zero (sub_eq_zero.1 h')
  refine ⟨hJ, h1, M, e, hM, fun q hq => hsupp p q hq ▸ hhom p (by simp), by rw [hd']; rfl,
    fun k hk => ?_, fun θ' hθ _ => ⟨θ' p, ?_⟩, fun e' θ' he hθ _ => ?_⟩
  · rw [hd', LinearMap.range_zero, Submodule.mem_bot, Finsupp.smul_single_one,
      Finsupp.single_eq_zero] at hk
    exact hk
  · have h' := Finsupp.support_subset_singleton.1 fun q hq =>
      Finset.mem_singleton.2 (htop e q le_rfl (hθ q hq))
    rw [Finsupp.smul_single_one, ← h', sub_self]
    exact zero_mem _
  · have h' : θ' = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun q hq =>
      he.ne (by rw [← (hhom p (by simp)).2, ← (hθ q hq).2, htop e' q he.le (hθ q hq)]))
    exact h' ▸ zero_mem _

/-- **The conjugate pair.** -/
theorem conj {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S' d)] {h : S ≃ₜ S'}
    {a' b' : Fin d → Set S'} (H : IsConjugateCurves h a b a' b') (P : IsBigonPair a b z w φ O) :
    IsBigonPair a' b' (h z) (h w) (fun s => H.classEquiv x y (φ s))
      fun s => diskEquiv (symHomeomorph h d) '' O s := by
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
      (complexStructurePath (d := d) (SymmetricProductSpace S d)) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
      (complexStructurePath (d := d) (SymmetricProductSpace S' d)) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hi : IntertwinesConjugate (symDiffeomorph H.anti d)
      (complexStructurePath (d := d) (SymmetricProductSpace S d))
      (complexStructurePath (d := d) (SymmetricProductSpace S' d)) :=
    fun _ _ p v => symDeriv_smul_I H.anti p v
  have hmod := fun ψ : WhitneyClass (torus a) (torus b) x y =>
    image_unparametrizedModuli hi hJ hJ' H.image_upper H.image_lower ψ
  refine ⟨fun s => ?_, fun s v hv p _ hp hp' => ?_, fun s μ => ?_, fun s n => ?_, fun s n => ?_,
    fun {x' y'} hx' hy' ψ hψ => ?_, fun ψ hi hψ => ?_⟩
  · refine (hmod (φ s)).symm.trans ?_
    rw [P.moduli_eq, image_singleton]
    rfl
  · obtain ⟨u, rfl⟩ := (diskEquiv (symHomeomorph h d)).surjective v
    have hu := (diskEquiv_mem_moduliSpace_iff hi hJ hJ' H.image_upper H.image_lower (φ s) u).1 hv
    have hc : conjPath H.anti (complexStructurePath (d := d) (SymmetricProductSpace S d)) =
        complexStructurePath (d := d) (SymmetricProductSpace S' d) :=
      funext fun _ => conjField_complexStructure H.anti
    exact hc ▸ isRegularDisc_conjPath H.anti (fun q => H.image_upper ▸
      (symHomeomorph h d).injective.mem_set_image) (fun q => H.image_lower ▸
      (symHomeomorph h d).injective.mem_set_image) (P.regular s u hu hp hp')
  · exact (hasClassMaslovIndex_classEquiv_iff H (φ s) μ).trans (P.index s μ)
  · exact (hasClassMultiplicity_classEquiv_iff H z (φ s) n).trans (P.multiplicity s n)
  · exact (hasClassMultiplicity_classEquiv_iff H w (φ s) n).trans (P.multiplicity' s n)
  · obtain ⟨x', rfl⟩ := (symHomeomorph h d).surjective x'
    obtain ⟨y', rfl⟩ := (symHomeomorph h d).surjective y'
    obtain ⟨ψ, rfl⟩ := (H.classEquiv x' y').surjective ψ
    obtain ⟨rfl, rfl⟩ := P.eq_of_index ((H.symHomeomorph_mem_iff x').2 hx')
      ((H.symHomeomorph_mem_iff y').2 hy') ψ ((hasClassMaslovIndex_classEquiv_iff H ψ 1).1 hψ)
    exact ⟨rfl, rfl⟩
  · obtain ⟨ψ, rfl⟩ := (H.classEquiv x y).surjective ψ
    have hψ' := (hmod ψ).symm ▸ hψ
    obtain ⟨s, rfl⟩ := P.exists_eq ψ ((hasClassMaslovIndex_classEquiv_iff H ψ 1).1 hi)
      (image_nonempty.1 hψ')
    exact ⟨s, rfl⟩

end IsBigonPair

section Wave

open FurtherTheory.OrientationSystems.SphereCircle FloerTheory.SphereCircleVertex
open SineBigon (upperGen lowerGen)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The multiplicities of the two bigons are those of their regions. -/
theorem hasClassMultiplicity_bigon_iff {a b : Fin 1 → Set AngleTorus}
    (ha : a = range ∘ TorusSlopes.flat) (hb : b = range ∘ SineBigon.wave 1) {q : AngleTorus}
    (hq : q ∈ offCurves a b) (s : Bool) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk a b q (bigon ha hb s) n ↔
      n = (bif s then upperRegion else lowerRegion).indicator 1 q := by
  classical
  subst ha hb
  rw [indicator_apply]
  cases s
  · obtain ⟨f, hf, hv⟩ := exists_domain_lower
    refine (hf q hq n).trans (Eq.congr_right ?_)
    show _ = if q ∈ lowerRegion then 1 else 0
    split_ifs with h
    exacts [(hv q hq).1 h, (hv q hq).2 h]
  · obtain ⟨f, hf, hv⟩ := exists_domain_upper
    refine (hf q hq n).trans (Eq.congr_right ?_)
    show _ = if q ∈ upperRegion then 1 else 0
    split_ifs with h
    exacts [(hv q hq).1 h, (hv q hq).2 h]

/-- **The meridian and the sine wave** have the two bigons and no other discs of index one. -/
theorem exists_isBigonPair_wave {a b : Fin 1 → Set AngleTorus} (ha : a = range ∘ TorusSlopes.flat)
    (hb : b = range ∘ SineBigon.wave 1) {z w : AngleTorus} (hz : z ∈ offCurves a b)
    (hzu : z ∉ upperRegion) (hzl : z ∉ lowerRegion) (hw : w ∈ offCurves a b)
    (hwu : w ∈ upperRegion) : ∃ O, IsBigonPair a b z w (bigon ha hb) O := by
  let hp := SphereCircleFinger.inclusion_torusBasepoint_mem
  obtain rfl : a = range ∘ (diagram hp).lower := ha.trans (curves_eq hp).1.symm
  obtain rfl : b = range ∘ (diagram hp).upper := hb.trans (curves_eq hp).2.symm
  have hd : 0 < (diagram hp).genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data (diagram hp) hd
  choose f M hf huniq hf₁ hf₀ using exists_bigonModel ha hb
  have hreg := fun s (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (h2 : 2 < p) (h3 : p ≠ ⊤) =>
    FurtherTheory.FloerCount.exists_unparametrizedModuli_eq_singleton A h2 h3
      (x := source hp) (y := target hp) (hf s) (huniq s) (M s) (hf₁ s) (hf₀ s)
  choose O hO _ using fun s => hreg s 3 ⟨by norm_num⟩ (by norm_num) (by norm_num)
  refine ⟨O, hO, fun s v hv p _ h2 h3 => ?_, fun s μ => isMaslovIndex_bigon ha hb s μ,
    fun s n => ?_, fun s n => ?_, fun hx hy ψ hψ => eq_of_isMaslovIndex ha hb hx hy hψ,
    fun ψ _ hψ => exists_eq_theta hp hψ⟩
  · obtain ⟨-, -, h⟩ := hreg s p ‹_› h2 h3
    exact h v hv
  · rw [hasClassMultiplicity_bigon_iff ha hb hz, indicator_of_notMem (by cases s <;> assumption)]
  · rw [hasClassMultiplicity_bigon_iff ha hb hw]
    cases s
    exacts [Eq.congr_right (indicator_of_notMem (disjoint_left.1 disjoint_regions hwu) _),
      Eq.congr_right (indicator_of_mem hwu _)]

end Wave

end StatementNotions

end
