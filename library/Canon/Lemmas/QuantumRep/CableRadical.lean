/-
Parallel cables modulo the radical at twelfth roots of unity.
-/
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.CableParity
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Skein.ThreadedDiagram

/-!
# Parallel cables modulo the radical at twelfth roots of unity

Let `A ^ 12 = 1` and `δ ^ 2 = 1` for `δ = -A² - A⁻²`, as at the primitive twelfth roots of
unity, where `δ = -1`.  The Kauffman bracket of a framed link of `ℝ³` is then `δ ^ c * κ ^ σ`
for its number of components `c` and its total self-linking number `σ` modulo `4`, and neither
factor changes when the multiplicities of a parallel cable are changed by even numbers.  Hence
in every oriented three-manifold two parallel cables of one family of bands whose multiplicities
have the same parities differ by an element of the radical: they cannot be told apart in any
embedding into `ℝ³`, whatever is put in the complement.

In particular the square of the class of a simple closed curve of a surface, framed vertically,
is the unit of the skein algebra modulo the radical.

## Main results

* `QuantumRep.mk_cable_sub_mk_cable_mem_radical`: cables with multiplicities of the same
  parities are congruent modulo the radical.
* `QuantumRep.curveClass_pow_sub_pow_mem_radical`: powers of the class of a simple closed curve
  with exponents of the same parity are congruent modulo the radical.
* `QuantumRep.curveClass_sq_sub_one_mem_radical`: the square of the class of a simple closed
  curve is congruent to `1`.
* `QuantumRep.mk_mul_mk_sub_one_mem_radical_of_shadow`: the same for a framed link of the
  thickened punctured surface whose shadow is the band of heights `[-1, 1]` over a simple
  closed curve.
* `QuantumRep.mk_mul_mk_sub_one_mem_radical_torus`: in particular over the curve of a coprime
  slope on the torus.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {A : ℂˣ}

/-- **Cables with multiplicities of the same parities are congruent modulo the radical.**  Let
`A ^ 12 = 1` and `(-A² - A⁻²) ^ 2 = 1`.  For a family of bands `b` of an oriented manifold and
multiplicities `k`, `k'` with `k i ≡ k' i` modulo `2` for all `i`, the classes of the parallel
cables of `b` with the multiplicities `k` and `k'` differ by an element of the radical. -/
theorem mk_cable_sub_mk_cable_mem_radical [T2Space M] (hA : A ^ 12 = 1)
    (hδ : (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = 1)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b) {k k' : Fin n → ℕ}
    (hk : ∀ i, k i % 2 = k' i % 2) :
    Skein.SkeinModule.mk o ℂ A (Skein.cable I b k) -
      Skein.SkeinModule.mk o ℂ A (Skein.cable I b k') ∈ radical o A := by
  rw [mem_radical_iff]
  intro j L' hj hinj ho hdisj
  obtain ⟨m, c, hc, hL'c⟩ := L'.exists_bands
  have hL'c : (L' : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet c := hL'c
  have hB := hb.comp_append hj hinj ho hc (hL'c ▸ hdisj)
  -- the underlying set of the image of a cable together with `L'`
  have hcoe : ∀ κ : Fin n → ℕ,
      ((((Skein.cable I b κ).map j).union L' :
        Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      Skein.bandSet (Skein.cableBands (Fin.append (fun i p => j (b i p)) c)
        (Fin.append κ fun _ => 1)) := by
    intro κ
    rw [Skein.FramedLink.coe_map_union hj hinj ho _ hdisj, Skein.coe_cable_eq_bandSet_cableBands hb,
      Skein.bandSet_cableBands_append, Skein.bandSet_cableBands_comp j b]
    have e₁ : (fun i => Fin.append κ (fun _ : Fin m => 1) (Fin.castAdd m i)) = κ :=
      funext fun i => Fin.append_left _ _ i
    have e₂ : (fun i => Fin.append κ (fun _ : Fin m => 1) (Fin.natAdd n i)) = fun _ => 1 :=
      funext fun i => Fin.append_right _ _ i
    rw [e₁, e₂, ← Skein.coe_cable_eq_bandSet_cableBands hc, Skein.coe_cable_one hc, hL'c]
  rw [map_sub, sub_eq_zero, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
    Skein.SkeinModule.unionRight_mk hj hinj ho hdisj]
  refine Skein.SkeinModule.mk_eq_of_cableBands_of_parity hA hδ hB.1 (fun i => ?_) (hcoe k)
    (hcoe k')
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left, hk i]
  | right i => simp only [Fin.append_right]

end Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {A : ℂˣ}

/-- **Powers of a simple closed curve modulo the radical.**  Let `A ^ 12 = 1` and
`(-A² - A⁻²) ^ 2 = 1`, and let `γ` be a simple closed curve of an oriented surface.  Powers of
the class of `γ`, framed vertically, with exponents of the same parity are congruent modulo the
radical of the skein algebra. -/
theorem curveClass_pow_sub_pow_mem_radical [T2Space F] (hA : A ^ 12 = 1)
    (hδ : (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = 1) {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) {k k' : ℕ} (hk : k % 2 = k' % 2) :
    Skein.curveClass o ℂ A (range γ) ^ k - Skein.curveClass o ℂ A (range γ) ^ k' ∈
      radical (Skein.thickenedOrientation o) A := by
  rw [← Skein.mk_cable_verticalBand_eq_pow o ℂ A hγ hγp himm hinj hint k,
    ← Skein.mk_cable_verticalBand_eq_pow o ℂ A hγ hγp himm hinj hint k']
  exact mk_cable_sub_mk_cable_mem_radical hA hδ
    (Skein.isBandFamily_verticalBand_standard hγ hγp himm hinj hint).1 fun _ => hk

/-- **The square of a simple closed curve is the unit modulo the radical.**  Let `A ^ 12 = 1`
and `(-A² - A⁻²) ^ 2 = 1`.  The square of the class of a simple closed curve of an oriented
surface, framed vertically, differs from the unit of the skein algebra by an element of the
radical. -/
theorem curveClass_sq_sub_one_mem_radical [T2Space F] (hA : A ^ 12 = 1)
    (hδ : (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = 1) {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) :
    Skein.curveClass o ℂ A (range γ) ^ 2 - 1 ∈ radical (Skein.thickenedOrientation o) A := by
  have h := curveClass_pow_sub_pow_mem_radical (o := o) hA hδ hγ hγp himm hinj hint
    (k := 2) (k' := 0) rfl
  rwa [pow_zero] at h

end Surface

section Punctured

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ}

/-- **The square of a band over a simple closed curve, in the thickened punctured surface.**
Let `A ^ 12 = 1` and `(-A² - A⁻²) ^ 2 = 1`, let `γ` be a simple closed curve of the surface `S`
which avoids the closure of the set `P` of marked points, and let `K` be a framed link of the
thickened punctured surface whose shadow is the band of heights `[-1, 1]` over `γ`.  Then the
square of the class of `K` in the skein algebra differs from the unit by an element of the
radical. -/
theorem mk_mul_mk_sub_one_mem_radical_of_shadow [T2Space S] (hA : A ^ 12 = 1)
    (hδ : (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = 1) {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) (hP : ∀ t, γ t ∈ punctured P)
    {K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (hK : shadow K = range γ ×ˢ Icc (-1 : ℝ) 1) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A K *
        Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A K -
      1 ∈ radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A := by
  let γ' : ℝ → punctured P := fun t => ⟨γ t, hP t⟩
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ' := (ContMDiff.subtypeVal_comp_iff (punctured P) γ').1 hγ
  have himm' : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ' t ≠ 0 := by
    intro t h0
    apply himm t
    have h1 : MDifferentiableAt I I (Subtype.val : punctured P → S) (γ' t) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) I γ' t := hγ'.mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ) I γ t =
        (mfderiv I I (Subtype.val : punctured P → S) (γ' t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ' t) :=
      mfderiv_comp t h1 h2
    rw [h3, h0]
    exact ContinuousLinearMap.comp_zero _
  have hcoe : (K : Set (punctured P × ℝ)) = range γ' ×ˢ Icc (-1 : ℝ) 1 := by
    have hinj' : Injective (Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) :=
      Subtype.val_injective.prodMap injective_id
    refine hinj'.image_injective ?_
    change shadow K = _
    rw [hK, prodMap_image_prod, image_id, ← range_comp]
    rfl
  have h := curveClass_sq_sub_one_mem_radical (o := o.restrictOpens (punctured P)) hA hδ hγ'
    (fun t => Subtype.ext (hγp t)) himm' (fun t t' e => hinj t t' (congrArg Subtype.val e))
    (fun t => (Skein.isInteriorPoint_opens_iff (γ' t)).2 (hint t))
  rwa [Skein.ThreadedDiagram.curveClass_eq_mk _ ℂ A hcoe, pow_two] at h

/-- **The square of a curve of the torus.**  Let `A ^ 12 = 1` and `(-A² - A⁻²) ^ 2 = 1`, and let
`K` be a framed link of the thickened torus whose shadow is the band of heights `[-1, 1]` over
the curve of a coprime slope `(p, q)`.  Then the square of the class of `K` in the skein algebra
differs from the unit by an element of the radical. -/
theorem mk_mul_mk_sub_one_mem_radical_torus (hA : A ^ 12 = 1)
    (hδ : (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = 1) {p q : ℤ} (h : IsCoprime p q)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    {K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK : shadow K = Skein.torusCurve p q ×ˢ Icc (-1 : ℝ) 1) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured ∅))) ℂ A K *
        Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured ∅))) ℂ A K -
      1 ∈ radical (Skein.thickenedOrientation (o.restrictOpens (punctured ∅))) A := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  refine mk_mul_mk_sub_one_mem_radical_of_shadow hA hδ (Torus.contMDiff_slopeParam p q)
    (Torus.periodic_slopeParam p q) (fun t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun t => BoundarylessManifold.isInteriorPoint)
    (fun t => mem_punctured.2 (by rw [closure_empty]; exact notMem_empty _)) ?_
  rw [hK, Skein.range_slopeParam_eq_torusCurve]

end Punctured

end QuantumRep
