import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeilProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConeDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Core
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Saturation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenUnions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SmoothSpace
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumDimension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Perverse
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeCones
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PerverseSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# Maps between the steps of two filtrations

Let `X ⟶ M` and `X' ⟶ M` be steps of two filtrations of a complex by perverse pieces. Let the piece
above `X` have larger weights than all pieces of `X'`. Then every map `X ⟶ X'` over `M` is an
isomorphism. Indeed there is a largest open part on which the cone is zero. Outside a smaller part,
its stalks at the points of an open stratum vanish by their degrees and weights.

## Main results

* `WebsterWilliamson.isIso_of_distTriang`
-/

open CategoryTheory Limits Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {d v : ℤ}
  {J : GeometricPoint (braidStack w k) F → Finset (Fin w.length)}
  {m : GeometricPoint (braidStack w k) F → ℕ} (hm : ∀ P, stratumDim k (J P) = m P)
  (hJ : ∀ P a, P.point ∈ (braidStack.openCell w k a).1 F ↔ a ∉ J P)

include hm hJ

/-- The stalks of a perverse complex. -/
theorem HasStalkBounds.of_isPerverse {X : RationalComplex (braidStack w k) F E}
    (h : IsPerverse (X⟦d⟧)) {u : ℤ} (h' : HasWeightLE u X) (hu : u ≤ v)
    (P : GeometricPoint (braidStack w k) F) : HasStalkBounds P (d - m P) v X where
  isZero φ _ hj := isZero_largeCohomology_of_isPerverse h (hm P) (hJ P) φ hj
  isZero_shift φ _ hj := isZero_largeCohomology_of_isPerverse (d := d - 1) (IsPerverse.prop_of_iso
    ((shiftFunctorAdd' (RationalComplex (braidStack w k) F E) 1 (d - 1) d (by omega)).app X) h)
      (hm P) (hJ P) φ (by omega)
  isKilledBy φ hr j := by
    obtain ⟨p, hp, h₁, h₂⟩ := isKilledBy_of_hasWeightLE h' φ hr j
    exact ⟨p, hp, fun α hα ↦ (h₁ α hα).imp fun _ h ↦ ⟨h.1.trans (by omega), h.2⟩, h₂⟩

variable {X X' M A A' C : RationalComplex (braidStack w k) F E} {f : X ⟶ X'} {p : X' ⟶ C}
  {q : C ⟶ X⟦(1 : ℤ)⟧} (hf : Triangle.mk f p q ∈ distTriang _) {g : X ⟶ M} {g₁ : M ⟶ A}
  {g₂ : A ⟶ X⟦(1 : ℤ)⟧} (hg : Triangle.mk g g₁ g₂ ∈ distTriang _) {g' : X' ⟶ M} {g₁' : M ⟶ A'}
  {g₂' : A' ⟶ X'⟦(1 : ℤ)⟧} (hg' : Triangle.mk g' g₁' g₂' ∈ distTriang _) (h : f ≫ g' = g)
  (hX : ∀ P, HasStalkBounds P (d - m P) v X) (hX' : ∀ P, HasStalkBounds P (d - m P) v X')
  (hA : IsPerverse (A⟦d⟧)) (hA' : IsPerverse (A'⟦d⟧)) (hb : HasWeightGE (v + 1) A)
  (hb' : ∀ P, HasDualBounds P (w.length * (n + 2) + n + (J P).card - d) (v + 1) A')

include hg hg' h hX hX' hA hA' hb hb'

section

include hf

set_option maxHeartbeats 1000000 in
/-- If the cone is zero on an open part `U` only, then it is zero at the points outside `U` of
another open part. -/
theorem exists_isZeroAt_of_distTriang {U : OpenPart (braidStack w k)} (hU : U.1 ≠ ⊤)
    (hU' : ∀ P : GeometricPoint (braidStack w k) F, P.point ∈ U.1 F →
      IsZeroAt P ((toLarge _ F E).obj C)) :
    ∃ V : OpenPart (braidStack w k), ¬ V.1 ≤ U.1 ∧ ∀ P : GeometricPoint (braidStack w k) F,
      P.point ∈ V.1 F → P.point ∉ U.1 F → IsZeroAt P ((toLarge _ F E).obj C) := by
  have hx := braidStack.isAtlas_universalPoint w k
  obtain ⟨K, b, r, c, hb₀, hbK, hbU, hc⟩ := braidStack.exists_stratum_isSmoothCoordinate F hU
  have hKU (a) (ha : a ∈ K) (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A)
      (hx : x ∈ b.openPart.1 A) (hx' : x ∈ (braidStack.openCell w k a).1 A) : x ∈ U.1 A :=
    (hbU A x hx).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (.inl ⟨a, ha, rfl⟩)) hx')
  have hK (P : GeometricPoint (braidStack w k) F) (hP : P.point ∈ b.openPart.1 F)
      (hPU : P.point ∉ U.1 F) : J P = K := Finset.ext fun a ↦
    ⟨fun h ↦ by_contra fun h' ↦ (hJ P a).1 (hbK a h' F _ _ hP) h,
      fun h ↦ by_contra fun h' ↦ hPU (hKU a h F _ hP ((hJ P a).2 h'))⟩
  -- at the points outside `U` the cone has stalks in degree `e` only
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = d + K.card - (w.length * (n + 2) + n) := ⟨_, rfl⟩
  have he' (P : GeometricPoint (braidStack w k) F) (hP : P.point ∈ b.openPart.1 F)
      (hPU : P.point ∉ U.1 F) : d - m P = e := by
    have h₁ := neg_eq_of_stratumDim_eq (hm P)
    rw [hK P hP hPU] at h₁
    omega
  have hC (P : GeometricPoint (braidStack w k) F) (hP : P.point ∈ b.openPart.1 F) (s : ℕ)
      (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (hs : s ≠ 0) (j : ℤ) (hj : j ≠ e)
      (x : (largeCohomology φ j).obj ((toLarge (braidStack w k) F E).obj C))
      (hx' : ((largeCohomology φ j).obj ((toLarge _ F E).obj C)).ρ (1, .ofAdd 1) x = x) :
      x = 0 := by
    by_cases hPU : P.point ∈ U.1 F
    · exact hU' P hPU s φ hs j x hx'
    have hmK : stratumDim k K = m P := hK P hP hPU ▸ hm P
    refine eq_zero_of_isZero (isZero_largeCohomology_of_distTriang hf hg hg' h
      (isZero_largeOpen hx hU') (hX P) (hX' P) φ (fun hj ↦ ?_) (fun hj ↦ ?_)
        fun h ↦ hj (h.trans (he' P hP hPU))) x
    · exact isZero_largeSupport_of_isPerverse (d := d + 1) hbK hKU (IsPerverse.prop_of_iso
        ((shiftFunctorAdd' _ (-1) (d + 1) d (by omega)).app A') hA') hmK hP φ (by omega)
    · exact isZero_largeSupport_of_isPerverse hbK hKU hA hmK hP φ hj
  -- near a point outside `U` the stalks in degree `e` vanish by the weights
  obtain ⟨O, x₀, hO, h₁, h₂, h₃, h₄⟩ :=
    braidStack.exists_isOpen_hasEigenvaluesIn hx.1 hb₀ hbU hc hU' hC
  refine braidStack.exists_openPart_isZeroAt
    (hO.inter (PrimeSpectrum.basicOpen (b.value (hx.1.scheme F).point)).2)
      ⟨h₁, mem_openPart_iff.1 h₂⟩ h₃ fun P f hP hPU s φ hs j x hx' ↦ ?_
  have hPb : P.point ∈ b.openPart.1 F :=
    (mapPoint_mem_iff f).1 (isUnit_iff_ne_zero.2 fun h ↦ hP.2 ((b.map_value ..).trans h))
  obtain rfl | hj := eq_or_ne j e
  · have h₅ := isKilledBy_of_distTriang hf (hX P) (hX' P) φ hs
    rw [he' P hPb hPU] at h₅
    have h₆ := h₄ P f hP.1 hPb hPU φ hs (hasEigenvaluesIn_largeDual_of_distTriang hf hg hg' h
      (hb' P) hs (by rw [hK P hPb hPU]; omega) (hasEigenvaluesIn_of_hasWeightGE hb φ hs _))
    exact h₅.map_eq_zero h₆
      (disjoint_isWeilNumber (one_lt_pow₀ Finite.one_lt_card hs) (by push_cast; omega)) (𝟙 _) hx'
  · exact hC P hPb s φ hs j hj x hx'

/-- The cone is zero. -/
theorem isZero_of_distTriang : IsZero C := by
  obtain ⟨U, hU, hU'⟩ := OpenPart.exists_union {V : OpenPart (braidStack w k) |
    ∀ P : GeometricPoint (braidStack w k) F, P.point ∈ V.1 F →
      IsZeroAt P ((toLarge (braidStack w k) F E).obj C)}
  replace hU' (P : GeometricPoint (braidStack w k) F) (hP : P.point ∈ U.1 F) :
      IsZeroAt P ((toLarge (braidStack w k) F E).obj C) := by
    obtain ⟨V, hV, h⟩ := hU' F P.point hP
    exact hV P h
  by_cases hUT : U.1 = ⊤
  · exact isZero_of_isZeroAt (braidStack.isAtlas_universalPoint w k) fun P ↦ hU' P (hUT ▸ trivial)
  obtain ⟨V, hV, h₁⟩ :=
    exists_isZeroAt_of_distTriang hm hJ hf hg hg' h hX hX' hA hA' hb hb' hUT hU'
  exact (hV (hU V fun P hP ↦ (em (P.point ∈ U.1 F)).elim (hU' P) (h₁ P hP))).elim

end

/-- **A map between the steps of two filtrations** is an isomorphism, if the next piece of the
source has larger weights than the target. -/
theorem isIso_of_distTriang : IsIso f := by
  obtain ⟨C, p, q, hf⟩ := distinguished_cocone_triangle f
  exact (Triangle.isZero₃_iff_isIso₁ _ hf).1
    (isZero_of_distTriang hm hJ hf hg hg' h hX hX' hA hA' hb hb')

end WebsterWilliamson
