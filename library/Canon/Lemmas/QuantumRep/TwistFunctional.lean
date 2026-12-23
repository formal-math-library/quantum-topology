/-
Detecting mapping classes in the quantum representation by functionals on the skein module of
space; the Dehn twist of the torus.
-/
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.TorusBands
import Canon.Lemmas.Skein.LinkingFunctional
import Canon.Lemmas.Skein.TorusTwistLinking

/-!
# Detecting mapping classes by functionals on the skein module of space

Let `S` be a surface without boundary whose thickening `S × ℝ` is embedded in `ℝ³` by a smooth
injective orientation-preserving map `j`.  A linear functional `Λ` on the skein module of `ℝ³`
which takes different values on the images under `j` of a framed link and of its image under
`f × id` shows that the class of the diffeomorphism `f` is not sent to the identity by the
quantum representation.  For the torus, the band over the curve of slope `(0, 1)` is carried by
the Dehn twist to the band over the curve of slope `(1, 1)`.

## Main results

* `QuantumRep.rep_mk_ne_one_of_functional`: the detection criterion.
* `QuantumRep.rep_torus_twist_ne_one_of_functional`: the criterion for the Dehn twist of the
  torus and the embedding `Skein.TorusChart.thickTorusEmbedding`.
* `QuantumRep.rep_torus_twist_ne_one_of_linkingValue`: at `A ^ 12 = 1`, `A ^ 3 ≠ -1`, a functional
  with the values `Skein.linkingValue` detects the Dehn twist of the torus, whose band of slope
  `(1, 1)` has total self-linking number `1` while the band of slope `(0, 1)` has `0`.
* `QuantumRep.not_forall_exists_eq_smul_mk_empty`: if some mapping class acts non-trivially, the
  operator space is not spanned by the class of the empty link.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : Manifold.Orientation I S} {A : ℂˣ}
  {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}

/-- **Detection by a functional.**  Let `S` be a surface without boundary, `j` a smooth
injective orientation-preserving map of the thickened surface `S × ℝ` into `ℝ³`, and `f` an
orientation-preserving diffeomorphism of `S`.  If a linear functional on the skein module of
`ℝ³` takes different values on the framed links `j(K)` and `j((f × id) K)`, for some framed link
`K` of the thickened surface, then the quantum representation does not send the class of `f` to
the identity. -/
theorem rep_mk_ne_one_of_functional [IsEmpty (I.boundary S)]
    (f : Surface.diffeoGroup o (∅ : Set S)) {j : S × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j)
    (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)
    (K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
    (hΛ : ∀ N N' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow K →
      (N' : Set (EuclideanSpace ℝ (Fin 3))) = j '' (Prod.map (f : S ≃ₜ S) id '' shadow K) →
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) ≠
        Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N')) :
    rep o ∅ A c d (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ≠ 1 := by
  intro h1
  obtain ⟨K', hK'⟩ := exists_shadow_eq_image f.2 K
  have h2 := rep_mk_of_shadow (A := A) (c := c)
    (preservesColours_empty d (QuotientGroup.mk f : Surface.Mod o (∅ : Set S))) f rfl hK'
  rw [h1] at h2
  have h3 : OperatorSpace.mk o ∅ A c d K = OperatorSpace.mk o ∅ A c d K' := h2
  have h4 : Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A K -
      Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A K' ∈
      radical (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A := by
    rw [← relations_eq_radical o A c d]
    exact (Submodule.Quotient.eq _).1 h3
  -- the embedding of the thickened punctured surface
  have hι : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : punctured (∅ : Set S) → S) (id : ℝ → ℝ)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))).Preserves
      (o.prod Manifold3.realLine)
      (Prod.map (Subtype.val : punctured (∅ : Set S) → S) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves (punctured (∅ : Set S)))
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  set j' : punctured (∅ : Set S) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    j ∘ Prod.map (Subtype.val : punctured (∅ : Set S) → S) (id : ℝ → ℝ) with hj'def
  have hj' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j' := hj.comp hι
  have hinj' : Injective j' := hinj.comp (Subtype.val_injective.prodMap injective_id)
  have ho' : (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))).Preserves
      (Manifold.Orientation.euclidean 3) j' := fun q =>
    (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp)) ((hι q).mdifferentiableAt (by simp))
  have hdisj : Disjoint (range j')
      ((∅ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_empty]
    exact disjoint_empty _
  have h5 := mem_radical_iff.mp h4 j' ∅ hj' hinj' ho' hdisj
  rw [map_sub, Skein.SkeinModule.unionRight_mk hj' hinj' ho' hdisj,
    Skein.SkeinModule.unionRight_mk hj' hinj' ho' hdisj, Skein.FramedLink.union_empty,
    Skein.FramedLink.union_empty, sub_eq_zero] at h5
  have hcoe : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      ((L.map j' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = j '' shadow L := by
    intro L
    rw [Skein.FramedLink.coe_map hj' hinj' ho' L, hj'def, image_comp]
    rfl
  refine hΛ (K.map j') (K'.map j') (hcoe K) ?_ (congrArg Λ h5)
  rw [hcoe K', hK']

/-- If some mapping class is not sent to the identity by the quantum representation, then the
operator space is not spanned by the class of the empty link, the identity operator: every
mapping class fixes that class. -/
theorem not_forall_exists_eq_smul_mk_empty {P : Set S} {φ : Surface.Mod o P}
    (hpc : PreservesColours d φ) (hφ : rep o P A c d φ hpc ≠ 1) :
    ¬∀ x : OperatorSpace o P A c d, ∃ a : ℂ, x = a • OperatorSpace.mk o P A c d ∅ := by
  intro h
  have h0 : rep o P A c d φ hpc (OperatorSpace.mk o P A c d ∅) =
      OperatorSpace.mk o P A c d ∅ := by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    refine rep_mk_of_shadow hpc f rfl ?_
    simp [shadow, Skein.FramedLink.coe_empty]
  refine hφ (LinearEquiv.ext fun x => ?_)
  obtain ⟨a, rfl⟩ := h x
  rw [map_smul, h0]
  rfl

end Closed

/-! ### The torus -/

section Torus

/-- **The Dehn twist of the torus, detected by a functional.**  Let `Λ` be a linear functional
on the skein module of `ℝ³` which takes different values on the images, under the embedding
`Skein.TorusChart.thickTorusEmbedding` of the thickened torus, of the bands of height `[-1, 1]`
over the curves of slope `(0, 1)` and `(1, 1)`.  Then the quantum representation does not send
the class of the Dehn twist `(z, w) ↦ (z * w, w)` to the identity. -/
theorem rep_torus_twist_ne_one_of_functional {A : ℂˣ}
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)
    (hΛ : ∀ N N' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (N : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve 0 1 ×ˢ Icc (-1 : ℝ) 1) →
      (N' : Set (EuclideanSpace ℝ (Fin 3))) =
        Skein.TorusChart.thickTorusEmbedding '' (Skein.torusCurve 1 1 ×ˢ Icc (-1 : ℝ) 1) →
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) ≠
        Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N')) :
    rep Surface.torusOrientation ∅ A c d
      (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
        Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ≠ 1 := by
  obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_zero_left.2 isUnit_one : IsCoprime (0 : ℤ) 1) (a := -1) (b := 1) (by norm_num)
  refine rep_mk_ne_one_of_functional (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix)
    Skein.TorusChart.contMDiff_thickTorusEmbedding
    Skein.TorusChart.injective_thickTorusEmbedding
    Skein.TorusChart.preserves_thickTorusEmbedding Λ K fun N N' hN hN' => ?_
  rw [hK] at hN hN'
  rw [image_twist_torusCurve_prod_Icc] at hN'
  exact hΛ N N' hN hN'

/-- **The Dehn twist of the torus acts non-trivially.**  Let `A ^ 12 = 1` and `A ^ 3 ≠ -1`, and
let `Λ` be a linear functional on the skein module of `ℝ³` whose value on the class of a framed
link with `n` components and total self-linking number `σ` modulo `4` is
`(-A² - A⁻²) ^ n * (-A³) ^ σ`.  Then the quantum representation of the torus does not send the
class of the Dehn twist `(z, w) ↦ (z * w, w)` to the identity: the twist adds one to the total
self-linking number of the band over the curve of slope `(0, 1)`. -/
theorem rep_torus_twist_ne_one_of_linkingValue {A : ℂˣ} (hA : A ^ 12 = 1)
    (hA3 : (A : ℂ) ^ 3 ≠ -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)
    (hΛ : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) =
        Skein.linkingValue ℂ A 1 N) :
    rep Surface.torusOrientation ∅ A c d
      (QuotientGroup.mk (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) :
        Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) ≠ 1 := by
  refine rep_torus_twist_ne_one_of_functional c d Λ fun N N' hN hN' => ?_
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hA12 : (A : ℂ) ^ 12 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA, Units.val_one]
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have h4 : (A : ℂ) ^ 4 = -1 := by
      linear_combination (-(A : ℂ) ^ 2) * h0 - ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hAA
    have h12 : (A : ℂ) ^ 12 = -1 := by
      rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, h4]
      norm_num
    rw [hA12] at h12
    norm_num at h12
  have hκ : ((Skein.linkingUnit ℂ A 1 : ℂˣ) : ℂ) = -(A : ℂ) ^ 3 := by
    simp [Skein.linkingUnit]
  rw [hΛ, hΛ, Skein.linkingValue, Skein.linkingValue,
    Skein.numComponents_of_coe_eq_torusCurve (isCoprime_zero_left.2 isUnit_one) hN,
    Skein.numComponents_of_coe_eq_torusCurve isCoprime_one_right hN',
    Skein.selfLinking_of_coe_eq_longitude hN, Skein.selfLinking_of_coe_eq_diagonal hN', hκ,
    ZMod.val_zero, show (1 : ZMod 4).val = 1 from rfl, pow_zero, pow_one, pow_one, mul_one]
  intro h
  have h1 : -(A : ℂ) ^ 3 = 1 := by
    have := mul_left_cancel₀ hδ (h.symm.trans (mul_one _).symm)
    exact this
  exact hA3 (by linear_combination -h1)

/-- Under the hypotheses of `QuantumRep.rep_torus_twist_ne_one_of_linkingValue`, the operator
space of the torus is not spanned by the class of the empty link: its dimension is at least
two. -/
theorem not_forall_exists_eq_smul_mk_empty_torus_of_linkingValue {A : ℂˣ} (hA : A ^ 12 = 1)
    (hA3 : (A : ℂ) ^ 3 ≠ -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ)
    (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)
    (hΛ : ∀ N : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A N) =
        Skein.linkingValue ℂ A 1 N) :
    ¬∀ x : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d,
      ∃ a : ℂ, x = a • OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅ :=
  not_forall_exists_eq_smul_mk_empty (preservesColours_empty d _)
    (rep_torus_twist_ne_one_of_linkingValue hA hA3 c d Λ hΛ)

end Torus

end QuantumRep
