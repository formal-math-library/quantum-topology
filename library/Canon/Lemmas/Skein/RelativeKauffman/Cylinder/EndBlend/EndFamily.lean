/-
The family of a rectangle of a family of relative links of the cylinder, read from one of its
ends: a globally smooth extension, and the facts about its end arc used by the blend theorem.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs

/-!
# The end families of a family of relative links of the cylinder

Let `a u j` be the rectangles of a family of relative
links of the cylinder whose framed points lie on the lateral surface `x² + y² = 1`.  The
rectangle `j`, read from its end `e` (`endGerm`), is smooth on the closed rectangle
`[0, 1] × [-1, 1]`, jointly in the time `u`; by Seeley's extension theorem it extends to a
smooth map `F (u, s, t)` of all of `ℝ × ℝ × ℝ`.  For `u ∈ [0, 1]` and `t ∈ [-1, 1]`:

* the end arc `t ↦ F (u, 0, t)` is injective, because the rectangle is embedded;
* the differential of `F (u, ·)` at `(0, t)` is that of the rectangle within `[0, 1] × [-1, 1]`,
  hence injective (for the end `s = 1` the rectangle is composed with the reflection
  `(s, t) ↦ (1 - s, -t)`);
* the covector `ℓ = d (x² + y²)` at the end point vanishes on the velocity of the end arc, which
  is a framed point and so lies on `x² + y² = 1`; it is `-2` on the direction to the centre; and
  it is nonpositive on the inward velocity, because `x² + y² ≤ 1` on the rectangle, with equality
  on the end arc.

## Main results

* `Skein.RelKauffmanCylinder.exists_endFamily_of_contDiffOn`: the statement for any family of
  maps smooth on the rectangles with these four properties.
* `Skein.RelKauffmanCylinder.exists_endFamily`: the end families of a family of relative links.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- A family `f (u, s, t)` of maps into `ℝ³`, smooth on the closed rectangles
`[0, 1] × [-1, 1]` jointly in `u`, whose end arcs `t ↦ f (u, 0, t)` are injective and lie on the
surface `x² + y² = 1`, which is immersed at the points of the end arcs and satisfies
`x² + y² ≤ 1` on the rectangles, for the times `u ∈ [0, 1]`, extends to a smooth map `F` of
`ℝ × ℝ × ℝ` with injective end arcs, injective differential at the points `(0, t)`, and such
that the differential `ℓ` of `x² + y²` at the end point vanishes on the velocity of the end arc,
is negative on the direction to the centre of the cylinder and nonpositive on the inward
velocity. -/
theorem exists_endFamily_of_contDiffOn (f : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      f (u, 0, t) = f (u, 0, t') → t = t')
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ (fun q : ℝ × ℝ => f (u, q))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (0, t)))
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      f (u, 0, t) 0 ^ 2 + f (u, 0, t) 1 ^ 2 = 1)
    (hcyl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      f (u, q) 0 ^ 2 + f (u, q) 1 ^ 2 ≤ 1) :
    ∃ F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ F ∧
      (∀ u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F (u, q) = f (u, q)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
        F (u, 0, t) = F (u, 0, t') → t = t') ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        ℓ (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (0, 1)) = 0 ∧
        ℓ (ctr - F (u, 0, t)) < 0 ∧
        ℓ (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (1, 0)) ≤ 0 := by
  obtain ⟨F, hF, hFf⟩ := SeeleyExtension.exists_contDiff_extension_rect f hf
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hFu : ∀ u : ℝ, Differentiable ℝ (fun q : ℝ × ℝ => F (u, q)) := fun u =>
    (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  refine ⟨F, hF, hFf, ?_, ?_, ?_⟩
  · intro u hu t ht t' ht' heq
    rw [hFf u _ (hmem t ht), hFf u _ (hmem t' ht')] at heq
    exact hinj u hu t ht t' ht' heq
  · intro u hu t ht
    have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (0, t) :=
      (uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc (by norm_num))) _ (hmem t ht)
    have e1 : fderivWithin ℝ (fun q : ℝ × ℝ => F (u, q)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (0, t) = fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) := (hFu u _).fderivWithin hud
    have e2 : fderivWithin ℝ (fun q : ℝ × ℝ => F (u, q)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (0, t) = fderivWithin ℝ (fun q : ℝ × ℝ => f (u, q)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
          (0, t) :=
      fderivWithin_congr (fun q hq => hFf u q hq) (hFf u _ (hmem t ht))
    rw [← e1, e2]
    exact himm u hu t ht
  · intro u hu t ht
    set L := fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) with hLdef
    have hL : HasFDerivAt (fun q : ℝ × ℝ => F (u, q)) L (0, t) := (hFu u _).hasFDerivAt
    let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (2 * F (u, 0, t) 0) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (2 * F (u, 0, t) 1) • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    have hℓ : ∀ v, ℓ v = 2 * F (u, 0, t) 0 * v 0 + 2 * F (u, 0, t) 1 * v 1 := by
      intro v
      simp [ℓ]
    -- a curve through the point, and the function `x² + y²` along it
    have key : ∀ (γ : ℝ → ℝ × ℝ) (x₀ : ℝ) (v : ℝ × ℝ), HasDerivAt γ v x₀ → γ x₀ = (0, t) →
        HasDerivAt (fun x => F (u, γ x) 0 ^ 2 + F (u, γ x) 1 ^ 2) (ℓ (L v)) x₀ := by
      intro γ x₀ v hγ hγ0
      have hL' : HasFDerivAt (fun q : ℝ × ℝ => F (u, q)) L (γ x₀) := by rw [hγ0]; exact hL
      have hc : HasDerivAt (fun x => F (u, γ x)) (L v) x₀ := hL'.comp_hasDerivAt x₀ hγ
      have hck : ∀ k : Fin 3, HasDerivAt (fun x => F (u, γ x) k) (L v k) x₀ := fun k =>
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          x₀ hc
      have h2 := ((hck 0).pow 2).add ((hck 1).pow 2)
      refine h2.congr_deriv ?_
      rw [hℓ, hγ0]
      simp
    have h1 : ℓ (L (0, 1)) = 0 := by
      have hφ := key (fun x => ((0 : ℝ), x)) t (0, 1)
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)) rfl
      have hφ0 : HasDerivWithinAt (fun x => F (u, 0, x) 0 ^ 2 + F (u, 0, x) 1 ^ 2) 0
          (Icc (-1 : ℝ) 1) t := by
        refine (hasDerivWithinAt_const t (Icc (-1 : ℝ) 1) (1 : ℝ)).congr (fun x hx => ?_) ?_
        · rw [hFf u _ (hmem x hx)]
          exact hside u hu x hx
        · rw [hFf u _ (hmem t ht)]
          exact hside u hu t ht
      exact (uniqueDiffOn_Icc (by norm_num) t ht).eq_deriv _ hφ.hasDerivWithinAt hφ0
    have h2 : ℓ (L (1, 0)) ≤ 0 := by
      have hψ := key (fun x => (x, t)) 0 (1, 0)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)) rfl
      have hmax : IsLocalMaxOn (fun x => F (u, x, t) 0 ^ 2 + F (u, x, t) 1 ^ 2)
          (Icc (0 : ℝ) 1) 0 := by
        refine IsMaxOn.localize fun x hx => ?_
        show F (u, x, t) 0 ^ 2 + F (u, x, t) 1 ^ 2 ≤ F (u, 0, t) 0 ^ 2 + F (u, 0, t) 1 ^ 2
        rw [hFf u (x, t) ⟨hx, ht⟩, hFf u _ (hmem t ht), hside u hu t ht]
        exact hcyl u hu (x, t) ⟨hx, ht⟩
      have h3 := hmax.hasFDerivWithinAt_nonpos hψ.hasFDerivAt.hasFDerivWithinAt (y := 1)
        (mem_posTangentConeAt_of_segment_subset (by
          rw [zero_add, segment_eq_Icc zero_le_one]))
      simpa using h3
    refine ⟨ℓ, h1, ?_, h2⟩
    have h3 : F (u, 0, t) 0 ^ 2 + F (u, 0, t) 1 ^ 2 = 1 := by
      rw [hFf u _ (hmem t ht)]
      exact hside u hu t ht
    rw [hℓ]
    simp [ctr]
    nlinarith

/-- The reflection `(s, t) ↦ (1 - s, -t)` of the rectangle `[0, 1] × [-1, 1]`, which exchanges
its two ends. -/
def rectFlip (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1, -p.2)

/-- The reflection maps the rectangle `[0, 1] × [-1, 1]` into itself. -/
theorem rectFlip_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    rectFlip p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  exact ⟨⟨by simp only [rectFlip]; linarith, by simp only [rectFlip]; linarith⟩,
    by simp only [rectFlip]; linarith, by simp only [rectFlip]; linarith⟩

/-- The differential of the reflection of the rectangle is minus the identity. -/
theorem hasFDerivAt_rectFlip (p : ℝ × ℝ) :
    HasFDerivAt rectFlip (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => ((1 : ℝ), (0 : ℝ)) - q)
      (0 - ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_const _ _).sub (hasFDerivAt_id p)
  refine (h.congr_fderiv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  ext <;> simp [rectFlip]

/-- **The family of a rectangle read from one of its ends.**  For a family of
relative links of the cylinder whose framed points lie on the lateral surface, the rectangle `j`
read from its end `e` (`endGerm`) extends to a smooth map `F (u, s, t)` of all of `ℝ × ℝ × ℝ`
such that, for all times `u ∈ [0, 1]` and all `t ∈ [-1, 1]`: the end arc `t ↦ F (u, 0, t)` is
injective, the differential of `F (u, ·)` at `(0, t)` is injective, and some covector (the
differential of `x² + y²` at the end point) vanishes on the velocity of the end arc, is negative
on the direction from the end point to the centre and nonpositive on the inward velocity. -/
theorem exists_endFamily {k n m : ℕ} (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (hξ : IsFramedPoints 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    (b : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (a : ℝ → Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (h : IsRelFamily ξ b a)
    (j : Fin m) (e : Bool) :
    ∃ F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ F ∧
      (∀ u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F (u, q) = endGerm (a u) j e q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
        F (u, 0, t) = F (u, 0, t') → t = t') ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t))) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
        ℓ (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (0, 1)) = 0 ∧
        ℓ (ctr - F (u, 0, t)) < 0 ∧
        ℓ (fderiv ℝ (fun q : ℝ × ℝ => F (u, q)) (0, t) (1, 0)) ≤ 0 := by
  have _ := hξ
  obtain ⟨-, ha, hpar⟩ := h
  have hmem0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hmem1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine exists_endFamily_of_contDiffOn (fun q : ℝ × ℝ × ℝ => endGerm (a q.1) j e q.2)
    ?_ ?_ ?_ ?_ ?_
  · -- smooth on the rectangle
    cases e
    · simpa [endGerm] using ha j
    · have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, 1 - q.2.1, -q.2.2) := by fun_prop
      have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => (q.1, 1 - q.2.1, -q.2.2))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := fun q hq => ⟨mem_univ _, rectFlip_mem hq.2⟩
      have h2 := (ha j).comp hφ.contDiffOn hmaps
      simpa [endGerm, Function.comp_def] using h2
  · -- the end arc is injective
    intro u hu t ht t' ht' heq
    obtain ⟨-, -, -, -, hinj, -⟩ := hpar u hu
    cases e
    · simp only [endGerm, Bool.false_eq_true, if_false] at heq
      have h3 := (hinj j j _ (hmem0 t ht) _ (hmem0 t' ht') heq).2
      exact (Prod.ext_iff.1 h3).2
    · simp only [endGerm, if_true] at heq
      have h3 := (hinj j j (1 - 0, -t) (by simpa using hmem1 _ (hneg t ht)) (1 - 0, -t')
        (by simpa using hmem1 _ (hneg t' ht')) heq).2
      have h4 := (Prod.ext_iff.1 h3).2
      simpa using h4
  · -- immersed at the end
    intro u hu t ht
    obtain ⟨-, -, hsm, himm, -⟩ := hpar u hu
    have hdiff : DifferentiableOn ℝ (a u j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      (contMDiffOn_iff_contDiffOn.1 (hsm j)).differentiableOn (by simp)
    have himm' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
        (fderivWithin ℝ (a u j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
      intro p hp
      have h3 := himm j p hp
      rwa [mfderivWithin_eq_fderivWithin] at h3
    cases e
    · simpa [endGerm] using himm' _ (hmem0 t ht)
    · have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (0, t) :=
        (uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc (by norm_num))) _ (hmem0 t ht)
      have hp' := rectFlip_mem (hmem0 t ht)
      have hA := (hdiff _ hp').hasFDerivWithinAt
      have hcomp := hA.comp (0, t) (hasFDerivAt_rectFlip (0, t)).hasFDerivWithinAt
        (fun q hq => rectFlip_mem hq)
      have e1 : (fun q : ℝ × ℝ => endGerm (a u) j true q) = a u j ∘ rectFlip := by
        funext q
        simp [endGerm, rectFlip]
      show Function.Injective (fderivWithin ℝ (fun q : ℝ × ℝ => endGerm (a u) j true q)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (0, t))
      rw [e1, hcomp.fderivWithin hud]
      intro v w hvw
      have h3 := himm' _ hp' (by simpa using hvw)
      simpa using h3
  · -- the end arc lies on the lateral surface
    intro u hu t ht
    obtain ⟨-, -, -, -, -, -, -, hends, -⟩ := hpar u hu
    obtain ⟨i, i', hi⟩ := hends j
    cases e
    · simp only [endGerm, Bool.false_eq_true, if_false]
      rw [(hi t ht).1]
      exact hside i _ (hneg t ht)
    · simp only [endGerm, if_true]
      rw [show ((1 : ℝ) - 0, -t) = (1, -t) by simp, (hi _ (hneg t ht)).2]
      exact hside i' _ (hneg t ht)
  · -- the rectangle lies in the cylinder
    intro u hu q hq
    obtain ⟨-, -, -, -, -, -, hin, -⟩ := hpar u hu
    cases e
    · simp only [endGerm, Bool.false_eq_true, if_false]
      exact (hin j q hq).1.1
    · simp only [endGerm, if_true]
      exact (hin j _ (rectFlip_mem hq)).1.1

end RelKauffmanCylinder



end Skein
