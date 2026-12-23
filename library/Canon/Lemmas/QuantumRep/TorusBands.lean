/-
Bands over simple closed curves in a thickened surface, as framed links, and the functionals on
the operator space given by embeddings of the thickened surface in space; the torus.
-/
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Skein.TorusSlopeBand

/-!
# Bands over curves of a surface and embeddings in space

The band over a simple closed curve `γ` of a surface `S` is the set `γ × [a, b]` in the thickened
surface `S × ℝ`.  It is the underlying set of a framed link.  If `S` has no boundary and `j` is a
smooth injective orientation-preserving map of `S × ℝ` into `ℝ³`, a linear functional `Λ` on the
skein module of `ℝ³` gives a linear functional on the operator space of `S`, which sends the
class of a framed link `K` to the value of `Λ` on the class of `j(K)`: the skeins of the radical
vanish in every embedding.  On the torus the bands over the curves of coprime slope are permuted
by the diffeomorphisms attached to matrices of `SL(2, ℤ)`.

Nothing here mentions the quantum representation of mapping classes.

## Main definitions

* `QuantumRep.OperatorSpace.embeddingFunctional`: the functional on the operator space given by
  `j` and `Λ`.

## Main results

* `QuantumRep.exists_framedLink_shadow_eq_prod_Icc`: the band over a simple closed curve of the
  surface is a framed link of the thickened surface.
* `QuantumRep.exists_framedLink_coe_eq_image_shadow`: the image in `ℝ³` of a framed link of the
  thickened surface is a framed link.
* `QuantumRep.OperatorSpace.embeddingFunctional_mk`: the values of the functional on classes of
  framed links.
* `QuantumRep.exists_framedLink_shadow_eq_torusCurve_prod_Icc`: the band over a curve of coprime
  slope on the torus.
* `QuantumRep.image_slDiffeo_torusCurve_prod_Icc`: the diffeomorphism of the torus attached to a
  matrix of `SL(2, ℤ)` maps the band over the curve of slope `(p, q)` onto the band over the
  curve whose slope is the image of `(p, q)` under the matrix.
* `QuantumRep.image_twist_torusCurve_prod_Icc`: the Dehn twist maps the band of slope `(0, 1)`
  onto the band of slope `(1, 1)`.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Bands over simple closed curves.**  Let `γ` be a smooth immersed curve of period `1` in
the interior of the surface `S`, injective up to its period, which avoids the closure of the set
`P` of marked points.  Then the band over `γ` between the heights `a < b` is a framed link of
the thickened punctured surface: some framed link has the shadow `γ(ℝ) × [a, b]`. -/
theorem exists_framedLink_shadow_eq_prod_Icc {P : Set S} {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) (hP : ∀ t, γ t ∈ punctured P) {a b : ℝ}
    (hab : a < b) :
    ∃ K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      shadow K = range γ ×ˢ Icc a b := by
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
  obtain ⟨k, β, hβ, hset⟩ := Skein.exists_isBandFamily_iUnion_prod_Icc (I := I)
    (γ := fun _ : Fin 1 => γ') (a := fun _ => a) (b := fun _ => b) (fun _ => hab)
    (fun _ => hγ') (fun _ t => Subtype.ext (hγp t)) (fun _ => himm')
    (fun _ t t' h => hinj t t' (congrArg Subtype.val h))
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ t => (Skein.isInteriorPoint_opens_iff (γ' t)).2 (hint t))
  refine ⟨⟨Skein.bandSet β, k, β, hβ, rfl⟩, ?_⟩
  change Prod.map Subtype.val id '' Skein.bandSet β = _
  rw [← hset, iUnion_const, prodMap_image_prod, image_id, ← range_comp]
  rfl

end Band

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {A : ℂˣ}
  [T2Space S]

/-- A smooth injective orientation-preserving map `j` of the thickened surface `S × ℝ` into `ℝ³`
restricts to such a map of the thickened punctured surface: the composite of `j` with the
inclusion. -/
theorem embedding_comp_punctured (P : Set S) {j : S × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (j ∘ Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) ∧
      Injective (j ∘ Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) ∧
      (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
        (Manifold.Orientation.euclidean 3)
        (j ∘ Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) := by
  have hι : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (o.prod Manifold3.realLine)
      (Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves (punctured P))
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  exact ⟨hj.comp hι, hinj.comp (Subtype.val_injective.prodMap injective_id), fun q =>
    (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp))
      ((hι q).mdifferentiableAt (by simp))⟩

/-- The image of a framed link of the thickened punctured surface under a smooth injective
orientation-preserving map `j` of the thickened surface into `ℝ³` is a framed link of `ℝ³`. -/
theorem exists_framedLink_coe_eq_image_shadow {P : Set S}
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
    (K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    ∃ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow K := by
  obtain ⟨hj', hinj', ho'⟩ := embedding_comp_punctured P hj hinj ho
  refine ⟨K.map (j ∘ Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)), ?_⟩
  rw [Skein.FramedLink.coe_map hj' hinj' ho' K, image_comp]
  rfl

variable [IsEmpty (I.boundary S)] (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
  {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
  (hinj : Injective j)
  (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
  (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)

/-- The linear functional on the operator space of a surface `S` without boundary and without
marked points given by a smooth injective orientation-preserving map `j` of the thickened
surface `S × ℝ` into `ℝ³` and a linear functional `Λ` on the skein module of `ℝ³`: the class of a
framed link `K` goes to the value of `Λ` on the class of `j(K)`. -/
noncomputable def OperatorSpace.embeddingFunctional : OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ] ℂ :=
  (relations (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A c d).liftQ
    (Λ ∘ₗ Skein.SkeinModule.unionRight
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S))))
      (Manifold.Orientation.euclidean 3) ℂ A
      (j ∘ Prod.map (Subtype.val : punctured (∅ : Set S) → S) (id : ℝ → ℝ)) ∅) (by
    rw [relations_eq_radical o A c d]
    intro x hx
    obtain ⟨hj', hinj', ho'⟩ := embedding_comp_punctured (∅ : Set S) hj hinj ho
    rw [LinearMap.mem_ker, LinearMap.comp_apply, mem_radical_iff.mp hx _ ∅ hj' hinj' ho'
      (by rw [Skein.FramedLink.coe_empty]; exact disjoint_empty _), map_zero])

/-- The functional `QuantumRep.OperatorSpace.embeddingFunctional` sends the class of a framed
link `K` to the value of `Λ` on the class of any framed link of `ℝ³` whose underlying set is the
image under `j` of the shadow of `K`. -/
theorem OperatorSpace.embeddingFunctional_mk
    (K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
    {N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow K) :
    OperatorSpace.embeddingFunctional c d hj hinj ho Λ (OperatorSpace.mk o ∅ A c d K) =
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) := by
  obtain ⟨hj', hinj', ho'⟩ := embedding_comp_punctured (∅ : Set S) hj hinj ho
  have hdisj : Disjoint (range (j ∘ Prod.map (Subtype.val : punctured (∅ : Set S) → S) id))
      ((∅ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_empty]
    exact disjoint_empty _
  change Λ (Skein.SkeinModule.unionRight _ _ ℂ A _ ∅ (Skein.SkeinModule.mk _ ℂ A K)) = _
  rw [Skein.SkeinModule.unionRight_mk_of_coe_eq hj' hinj' ho' hdisj (K := N)]
  rw [hN, Skein.FramedLink.coe_empty, union_empty, image_comp]
  rfl

end Closed

/-! ### The torus -/

section Torus

/-- For coprime `p` and `q`, the band over the slope-`(p, q)` curve of the torus between the
heights `a < b` is a framed link of the thickened torus: some framed link has the shadow
`Skein.torusCurve p q × [a, b]`. -/
theorem exists_framedLink_shadow_eq_torusCurve_prod_Icc {p q : ℤ} (h : IsCoprime p q) {a b : ℝ}
    (hab : a < b) :
    ∃ K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (punctured (∅ : Set (Circle × Circle)) × ℝ),
      shadow K = Skein.torusCurve p q ×ˢ Icc a b := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_prod_Icc (I := (𝓡 1).prod (𝓡 1))
    (P := (∅ : Set (Circle × Circle))) (Torus.contMDiff_slopeParam p q)
    (Torus.periodic_slopeParam p q) (fun t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun t => BoundarylessManifold.isInteriorPoint)
    (fun t => mem_punctured.2 (by rw [closure_empty]; exact notMem_empty _)) hab
  exact ⟨K, by rw [hK, Skein.range_slopeParam_eq_torusCurve]⟩

/-- The Dehn twist `(z, w) ↦ (z * w, w)` of the torus maps the band over the curve of slope
`(0, 1)` onto the band over the curve of slope `(1, 1)`, at the same heights. -/
theorem image_twist_torusCurve_prod_Icc
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (a b : ℝ) :
    Prod.map (Torus.slDiffeo o Torus.twistMatrix : Circle × Circle ≃ₜ Circle × Circle) id ''
        (Skein.torusCurve 0 1 ×ˢ Icc a b) = Skein.torusCurve 1 1 ×ˢ Icc a b := by
  rw [prodMap_image_prod, image_id]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨z, ?_⟩
    rw [Torus.slDiffeo_twistMatrix_apply]
    simp
  · rintro ⟨z, rfl⟩
    refine ⟨(z ^ (0 : ℤ), z ^ (1 : ℤ)), ⟨z, rfl⟩, ?_⟩
    rw [Torus.slDiffeo_twistMatrix_apply]
    simp

/-- The diffeomorphism of the torus attached to a matrix of `SL(2, ℤ)` maps the curve of slope
`(p, q)` onto the curve whose slope is the image of `(p, q)` under the matrix. -/
theorem image_slDiffeo_torusCurve
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p q : ℤ) :
    (Torus.slDiffeo o M : Circle × Circle ≃ₜ Circle × Circle) '' Skein.torusCurve p q =
      Skein.torusCurve (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨z, ?_⟩
    rw [Torus.slDiffeo_apply]
    simp only [zpow_add, zpow_mul']
  · rintro ⟨z, rfl⟩
    refine ⟨(z ^ p, z ^ q), ⟨z, rfl⟩, ?_⟩
    rw [Torus.slDiffeo_apply]
    simp only [zpow_add, zpow_mul']

/-- The diffeomorphism of the torus attached to a matrix of `SL(2, ℤ)` maps the band over the
curve of slope `(p, q)` onto the band, at the same heights, over the curve whose slope is the
image of `(p, q)` under the matrix. -/
theorem image_slDiffeo_torusCurve_prod_Icc
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p q : ℤ) (a b : ℝ) :
    Prod.map (Torus.slDiffeo o M : Circle × Circle ≃ₜ Circle × Circle) id ''
        (Skein.torusCurve p q ×ˢ Icc a b) =
      Skein.torusCurve (M.1 0 0 * p + M.1 0 1 * q) (M.1 1 0 * p + M.1 1 1 * q) ×ˢ Icc a b := by
  rw [prodMap_image_prod, image_id, image_slDiffeo_torusCurve]

end Torus

end QuantumRep
