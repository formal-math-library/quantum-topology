/-
Changes of parameter and images of families of bands.
-/
import Canon.Lemmas.Skein.SameBands.Components
import Canon.Lemmas.Skein.IsotopyExtension.Main
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Skein.MarkedReidemeister.Framed

/-!
# Changes of parameter and images of families of bands

Ways of making a family of pairwise disjoint embedded annuli and Möbius bands out of another
one, used to move the bands over a marked diagram along an isotopy of the surface.

* `Skein.exists_contDiff_oddClamp`: an odd smooth bounded function which is the identity on
  `[-1, 1]`.
* `Skein.IsTwistedBandFamily.comp_reparam`: the bands run through by changes of parameter of
  the circles, the width coordinate being clamped outside of the strip.
* `Skein.IsTwistedBandFamily.map_of_injOn`: the image of the bands under a map which is smooth,
  injective and immersive on a set which contains them.
* `Skein.IsTwistedBandFamily.not_periodic_of_antiperiodic`: a band is not both an annulus and a
  Möbius band; `Diagram.MarkedDiagram.sameType_of_imp` compares the types of two families.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

/-- There is an odd smooth function on the line which is the identity on `[-1, 1]` and whose
values lie in the interval `(-1 - η, 1 + η)`. -/
theorem exists_contDiff_oddClamp {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ u, |u| ≤ 1 → κ u = u) ∧ (∀ u, |κ u| < 1 + η) ∧
      ∀ u, κ (-u) = -κ u := by
  obtain ⟨κ, hκ, hκ1, hκb⟩ := exists_contDiff_stripClamp hη
  refine ⟨fun u => (κ u - κ (-u)) / 2, (hκ.sub (hκ.comp contDiff_neg)).div_const 2,
    fun u hu => ?_, fun u => ?_, fun u => ?_⟩
  · show (κ u - κ (-u)) / 2 = u
    rw [hκ1 u hu, hκ1 (-u) (by rwa [abs_neg])]
    ring
  · have h1 := abs_lt.1 (hκb u)
    have h2 := abs_lt.1 (hκb (-u))
    show |(κ u - κ (-u)) / 2| < 1 + η
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · show (κ (-u) - κ (- -u)) / 2 = -((κ u - κ (-u)) / 2)
    rw [neg_neg]
    ring

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Running a map of the strip through by a change of the first variable with non-zero
derivative keeps the differential injective. -/
theorem injective_mfderiv_comp_reparam {f : ℝ × ℝ → M} {θ : ℝ → ℝ} {s u : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hθ' : deriv θ s ≠ 0)
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (θ s, u))) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => f (θ q.1, q.2)) (s, u)) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (θ s, u) := by
    by_contra hnd
    have h0 := mfderiv_zero_of_not_mdifferentiableAt hnd
    have h1 : ((1 : ℝ), (0 : ℝ)) = 0 := h (by rw [h0]; rfl)
    simp at h1
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => θ q.1)
      ((fderiv ℝ θ s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, u) :=
    hθ.hasFDerivAt.comp (s, u) hasFDerivAt_fst
  have hN : HasFDerivAt (fun q : ℝ × ℝ => (θ q.1, q.2))
      (((fderiv ℝ θ s).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, u) := h1.prodMk hasFDerivAt_snd
  have hNm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => (θ q.1, q.2)) (s, u) :=
    hN.differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) (s, u)
    (g := f) (f := fun q : ℝ × ℝ => (θ q.1, q.2)) hf hNm
  have hfun : (fun q : ℝ × ℝ => f (θ q.1, q.2)) = f ∘ fun q : ℝ × ℝ => (θ q.1, q.2) := rfl
  rw [hfun, hcomp, mfderiv_eq_fderiv, hN.fderiv]
  intro v w hvw
  have h2 : (fderiv ℝ θ s v.1, v.2) = (fderiv ℝ θ s w.1, w.2) := h hvw
  rw [Prod.mk.injEq, fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul] at h2
  exact Prod.ext (mul_right_cancel₀ hθ' h2.1) h2.2

variable [T2Space M] [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **Bands run through by changes of parameter.**  A family of annuli and Möbius bands stays
one when each band is run through by a change of parameter of the circle, and the width
coordinate is replaced by an odd smooth function of it which is the identity on `[-1, 1]`. -/
theorem IsTwistedBandFamily.comp_reparam (hb : IsTwistedBandFamily I b) {θ : Fin n → ℝ → ℝ}
    (hθ : ∀ i, Diagram.IsCircleReparam (θ i)) {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hκ1 : ∀ u, |u| ≤ 1 → κ u = u) (hκodd : ∀ u, κ (-u) = -κ u) :
    IsTwistedBandFamily I fun i (q : ℝ × ℝ) => b i (θ i q.1, κ q.2) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => b i (θ i q.1, κ q.2) := fun i =>
    (hb.1 i).comp (contMDiff_iff_contDiff.2
      (((hθ i).1.comp contDiff_fst).prodMk (hκ.comp contDiff_snd)))
  have hsm' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => b i (θ i q.1, q.2) := fun i =>
    (hb.1 i).comp (contMDiff_iff_contDiff.2 (((hθ i).1.comp contDiff_fst).prodMk contDiff_snd))
  refine ⟨hsm, fun i => ?_, fun i s u hu => ?_, ?_, fun i s u hu => ?_⟩
  · rcases hb.2.1 i with h | h
    · refine Or.inl fun s u => ?_
      show b i (θ i (s + 2 * Real.pi), κ u) = b i (θ i s, κ u)
      rw [(hθ i).2.1, h]
    · refine Or.inr fun s u => ?_
      show b i (θ i (s + 2 * Real.pi), κ u) = b i (θ i s, κ (-u))
      rw [(hθ i).2.1, h, hκodd]
  · show Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => b i (θ i q.1, κ q.2)) (s, u))
    rw [mfderiv_eq_of_eqOn_strip ((hsm i).mdifferentiable (by simp))
      ((hsm' i).mdifferentiable (by simp)) (fun s t ht => by rw [hκ1 t ht]) (abs_le.2 hu)]
    exact injective_mfderiv_comp_reparam ((hθ i).1.differentiable (by simp) s)
      ((hθ i).2.2 s).ne' (hb.2.2.1 i _ u hu)
  · rintro ⟨i, s, u⟩ ⟨hs, hu⟩ ⟨j, s', u'⟩ ⟨hs', hu'⟩ hxy
    dsimp only at hs hs' hu hu' hxy
    rw [hκ1 u (abs_le.2 hu), hκ1 u' (abs_le.2 hu')] at hxy
    obtain ⟨rfl, k, hk, hku⟩ := hb.eq_and_exists_int_of_apply_eq (abs_le.2 hu) (abs_le.2 hu') hxy
    rw [← (hθ i).add_int_mul] at hk
    have hss : s' = s + k * (2 * Real.pi) := (hθ i).strictMono.injective hk
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hs.1, hs'.2]
      have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [hs.2, hs'.1]
      have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 hpi.le
      have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 hpi.le
      have h5 : k < 1 := by exact_mod_cast h3
      have h6 : -1 < k := by exact_mod_cast h4
      omega
    subst hk0
    rw [windSign_zero, one_mul] at hku
    rw [Int.cast_zero, zero_mul, add_zero] at hss
    rw [hss, hku]
  · show I.IsInteriorPoint (b i (θ i s, κ u))
    rw [hκ1 u (abs_le.2 hu)]
    exact hb.2.2.2.2 i _ u hu

/-- **The image of a family of bands under a map which is an embedding near the bands.**  Let
`S` be a set which contains the images of the maps of a family of annuli and Möbius bands, and
`Θ` a map which at every point of `S` is smooth with injective differential, is injective on
`S`, and maps `S` into the interior of the manifold.  Then the images of the bands under `Θ`
form a family of annuli and Möbius bands. -/
theorem IsTwistedBandFamily.map_of_injOn (hb : IsTwistedBandFamily I b) {S : Set M}
    (hS : ∀ i q, b i q ∈ S) {Θ : M → M} (hΘ : ∀ x ∈ S, ContMDiffAt I I ∞ Θ x)
    (hinj : InjOn Θ S) (himm : ∀ x ∈ S, Function.Injective (mfderiv I I Θ x))
    (hint : ∀ x ∈ S, I.IsInteriorPoint (Θ x)) :
    IsTwistedBandFamily I fun i q => Θ (b i q) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hb
  refine ⟨fun i q => (hΘ _ (hS i q)).comp q (h1 i q), fun i => ?_, fun i s t ht => ?_, ?_,
    fun i s t _ => hint _ (hS i (s, t))⟩
  · rcases h2 i with h | h
    · exact Or.inl fun s u => congrArg Θ (h s u)
    · exact Or.inr fun s u => congrArg Θ (h s u)
  · have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Θ (b i q)) (s, t) =
        (mfderiv I I Θ (b i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t)) :=
      mfderiv_comp (s, t) ((hΘ _ (hS i (s, t))).mdifferentiableAt (by simp))
        ((h1 i).mdifferentiableAt (by simp))
    rw [hcomp]
    exact (himm _ (hS i (s, t))).comp (h3 i s t ht)
  · intro x hx y hy hxy
    exact h4 hx hy (hinj (hS x.1 x.2) (hS y.1 y.2) hxy)

/-- A band of a family of annuli and Möbius bands is not both an annulus and a Möbius band. -/
theorem IsTwistedBandFamily.not_periodic_of_antiperiodic (hb : IsTwistedBandFamily I b)
    {i : Fin n} (h : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) :
    ¬ ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u) := by
  intro h'
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : b i (0, 1) = b i (0, -1) := by rw [← h 0 1, h' 0 1]
  have h2 := @hb.2.2.2.1 (i, 0, 1) ⟨⟨le_refl 0, hpi⟩, by simp⟩ (i, 0, -1)
    ⟨⟨le_refl 0, hpi⟩, by simp⟩ h1
  simp only [Prod.mk.injEq, true_and] at h2
  norm_num at h2

end Skein

namespace Diagram.MarkedDiagram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n : ℕ} {g g' g'' : Fin n → ℝ × ℝ → M}

omit [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
/-- Having the same types of bands is a symmetric relation. -/
theorem SameType.symm (h : SameType g g') : SameType g' g := fun i => (h i).symm

omit [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] in
/-- Having the same types of bands is a transitive relation. -/
theorem SameType.trans (h : SameType g g') (h' : SameType g' g'') : SameType g g'' := fun i =>
  (h i).trans (h' i)

/-- Two families of annuli and Möbius bands have the same types as soon as the annuli of the
first are annuli in the second, and the Möbius bands of the first are Möbius bands in the
second. -/
theorem sameType_of_imp (hg : Skein.IsTwistedBandFamily I g)
    (hg' : Skein.IsTwistedBandFamily I g')
    (h : ∀ i, (∀ s u, g i (s + 2 * Real.pi, u) = g i (s, u)) →
      ∀ s u, g' i (s + 2 * Real.pi, u) = g' i (s, u))
    (h' : ∀ i, (∀ s u, g i (s + 2 * Real.pi, u) = g i (s, -u)) →
      ∀ s u, g' i (s + 2 * Real.pi, u) = g' i (s, -u)) : SameType g g' := by
  intro i
  refine ⟨h i, fun hper => ?_⟩
  rcases hg.2.1 i with hp | ha
  · exact hp
  · exact absurd hper (hg'.not_periodic_of_antiperiodic (h' i ha))

end Diagram.MarkedDiagram
