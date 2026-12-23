/-
Transport of the action of a mapping class on skeins along a diffeomorphism of surfaces.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.Criterion
import Canon.Lemmas.QuantumRep.Invariance
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# Transport along a diffeomorphism of surfaces

Let `e : S → S'` be an orientation-preserving diffeomorphism of oriented surfaces without
boundary.  Conjugation by `e` carries the diffeomorphism group of `S'` to that of `S`, the map
`e × id` carries framed links of `S × ℝ` to framed links of `S' × ℝ`, and the induced isomorphism
of skein modules identifies the radicals.  Hence a diffeomorphism of `S'` no positive power of
which acts trivially on the skeins modulo the radical is conjugate to such a diffeomorphism of
`S`.

## Main definitions and statements

* `QuantumRep.conjHomeo e f'`: the self-homeomorphism `e⁻¹ ∘ f' ∘ e`.
* `QuantumRep.thickenedDiffeo e`: the diffeomorphism `e × id` of the thickened surfaces.
* `QuantumRep.exists_actsWithInfiniteOrder_of_diffeomorph`: the transport statement.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

section Conj

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S']

/-- The self-homeomorphism `e⁻¹ ∘ f' ∘ e` of `S`, for a homeomorphism `e : S → S'` and a
self-homeomorphism `f'` of `S'`. -/
def conjHomeo (e : S ≃ₜ S') (f' : S' ≃ₜ S') : S ≃ₜ S :=
  (e.trans f').trans e.symm

/-- The conjugate `e⁻¹ ∘ f' ∘ e` on points. -/
@[simp]
theorem conjHomeo_apply (e : S ≃ₜ S') (f' : S' ≃ₜ S') (x : S) :
    conjHomeo e f' x = e.symm (f' (e x)) :=
  rfl

/-- Conjugation by a homeomorphism is multiplicative. -/
theorem conjHomeo_mul (e : S ≃ₜ S') (f' g' : S' ≃ₜ S') :
    conjHomeo e (f' * g') = conjHomeo e f' * conjHomeo e g' := by
  ext x
  simp [Homeomorph.mul_apply]

/-- The conjugate of the identity is the identity. -/
theorem conjHomeo_one (e : S ≃ₜ S') : conjHomeo e 1 = 1 := by
  ext x
  simp [Homeomorph.one_apply]

/-- Conjugation by a homeomorphism commutes with powers. -/
theorem conjHomeo_pow (e : S ≃ₜ S') (f' : S' ≃ₜ S') (m : ℕ) :
    conjHomeo e (f' ^ m) = conjHomeo e f' ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, conjHomeo_one]
  | succ m ih => rw [pow_succ, pow_succ, conjHomeo_mul, ih]

end Conj

section Diffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I S'}

/-- The conjugate by an orientation-preserving diffeomorphism `e : S → S'` of manifolds without
boundary of a member of the diffeomorphism group of `S'` with marked points `e '' P` is a member
of the diffeomorphism group of `S` with marked points `P`. -/
theorem conjHomeo_mem_diffeoGroup [BoundarylessManifold I S] (e : S ≃ₘ^∞⟮I, I⟯ S')
    (he : o.Preserves o' e) {P : Set S} {f' : S' ≃ₜ S'}
    (hf' : f' ∈ Surface.diffeoGroup o' (e '' P)) :
    conjHomeo e.toHomeomorph f' ∈ Surface.diffeoGroup o P := by
  have hs : ContMDiff I I ∞ f' := Surface.contMDiff_of_mem_diffeoGroup hf'
  have hs' : ContMDiff I I ∞ f'.symm := Surface.contMDiff_symm_of_mem_diffeoGroup hf'
  have hd : MDifferentiable I I e := e.contMDiff.mdifferentiable (by simp)
  have hd' : MDifferentiable I I e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact e.symm.contMDiff.comp (hs.comp e.contMDiff)
  · exact e.symm.contMDiff.comp (hs'.comp e.contMDiff)
  · have h : o.Preserves o (e.symm ∘ (f' ∘ e)) :=
      Manifold.Orientation.Preserves.comp he.diffeomorph_symm
        (Manifold.Orientation.Preserves.comp hf'.1.1.2.2 he (hs.mdifferentiable (by simp)) hd)
        hd' ((hs.mdifferentiable (by simp)).comp hd)
    exact h
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · have h2 : f' '' (e '' P) = e '' P := hf'.2
    change conjHomeo e.toHomeomorph f' '' P = P
    have h3 : (conjHomeo e.toHomeomorph f' : S → S) = e.symm ∘ f' ∘ e := rfl
    rw [h3, Set.image_comp, Set.image_comp, h2, ← Set.image_comp]
    have h4 : (e.symm ∘ e : S → S) = id := funext fun x => e.symm_apply_apply x
    rw [h4, Set.image_id]

/-- A homeomorphism `e : S → S'` carrying the marked points `P` onto `P'` carries the punctured
manifold of `P` onto that of `P'`. -/
theorem mem_punctured_iff_apply_mem_of_image_eq (e : S ≃ₜ S') {P : Set S} {P' : Set S'}
    (hP : e '' P = P') (x : S) : x ∈ punctured P ↔ e x ∈ punctured P' := by
  rw [mem_punctured, mem_punctured, ← hP, ← e.image_closure, not_iff_not]
  exact (e.injective.mem_set_image).symm

/-- The restriction to the punctured manifolds of a diffeomorphism `e : S → S'` that carries the
marked points `P` onto `P'`. -/
def puncturedDiffeo (e : S ≃ₘ^∞⟮I, I⟯ S') {P : Set S} {P' : Set S'} (hP : e '' P = P') :
    punctured P ≃ₘ^∞⟮I, I⟯ punctured P' where
  toEquiv := (e.toHomeomorph.subtype
    (mem_punctured_iff_apply_mem_of_image_eq e.toHomeomorph hP)).toEquiv
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact e.contMDiff.comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact e.symm.contMDiff.comp contMDiff_subtype_val

/-- The restriction to the punctured manifolds of an orientation-preserving diffeomorphism
preserves the restricted orientations. -/
theorem preserves_puncturedDiffeo (e : S ≃ₘ^∞⟮I, I⟯ S') (he : o.Preserves o' e) {P : Set S}
    {P' : Set S'} (hP : e '' P = P') :
    (o.restrictOpens (punctured P)).Preserves (o'.restrictOpens (punctured P'))
      (puncturedDiffeo e hP) :=
  Manifold.Orientation.preserves_restrictOpens_of_comp (j := e) (fun _ => rfl)
    (fun v => (puncturedDiffeo e hP).contMDiff.mdifferentiableAt (by simp))
    (fun x _ => e.contMDiff.mdifferentiableAt (by simp)) fun x _ => he x

/-- The diffeomorphism `e × id` of the thickened punctured manifolds, for a diffeomorphism
`e : S → S'` that carries the marked points `P` onto `P'`. -/
def thickenedDiffeo (e : S ≃ₘ^∞⟮I, I⟯ S') {P : Set S} {P' : Set S'} (hP : e '' P = P') :
    (punctured P × ℝ) ≃ₘ^∞⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (punctured P' × ℝ) :=
  (puncturedDiffeo e hP).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)

/-- The diffeomorphism `e × id` of the thickened punctured manifolds preserves the product
orientations when `e` preserves the orientations of the manifolds. -/
theorem preserves_thickenedDiffeo [FiniteDimensional ℝ E] (e : S ≃ₘ^∞⟮I, I⟯ S')
    (he : o.Preserves o' e) {P : Set S} {P' : Set S'} (hP : e '' P = P') :
    (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (Skein.thickenedOrientation (o'.restrictOpens (punctured P'))) (thickenedDiffeo e hP) :=
  Manifold.Orientation.Preserves.prodMap (preserves_puncturedDiffeo e he hP)
    (Manifold.Orientation.Preserves.id Manifold3.realLine)
    ((puncturedDiffeo e hP).contMDiff.mdifferentiable (by simp)) mdifferentiable_id

omit [IsManifold I ∞ S] [IsManifold I ∞ S'] in
/-- The image under the inverse of `e × id` of a subset of the thickened punctured manifold of
`S'`, read in `S × ℝ`, is the image under `e⁻¹ × id` of the subset read in `S' × ℝ`. -/
theorem image_thickenedDiffeo_symm (e : S ≃ₘ^∞⟮I, I⟯ S') {P : Set S} {P' : Set S'}
    (hP : e '' P = P') (X : Set (punctured P' × ℝ)) :
    Prod.map Subtype.val id '' ((thickenedDiffeo e hP).symm '' X) =
      Prod.map e.symm id '' (Prod.map Subtype.val id '' X) := by
  rw [Set.image_image, Set.image_image]
  rfl

end Diffeo

section Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]
  {S' : Type*} [TopologicalSpace S'] [T2Space S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S']

/-- **Transport along a diffeomorphism.**  Let `e : S → S'` be an orientation-preserving
diffeomorphism of oriented surfaces.  If some diffeomorphism of `S'` has no positive power acting
trivially on the skeins of the thickened surface modulo the radical, then so has some
diffeomorphism of `S`, namely its conjugate by `e`. -/
theorem exists_actsWithInfiniteOrder_of_diffeomorph {o : Manifold.Orientation (𝓡 2) S}
    {o' : Manifold.Orientation (𝓡 2) S'} {A : ℂˣ}
    (e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S') (he : o.Preserves o' e)
    (h : ∃ f' : Surface.diffeoGroup o' (∅ : Set S'), ActsWithInfiniteOrder o' A f') :
    ∃ f : Surface.diffeoGroup o (∅ : Set S), ActsWithInfiniteOrder o A f := by
  obtain ⟨f', hf'⟩ := h
  have hP : e '' (∅ : Set S) = (∅ : Set S') := Set.image_empty e
  have hmem : conjHomeo e.toHomeomorph (f' : S' ≃ₜ S') ∈ Surface.diffeoGroup o (∅ : Set S) := by
    refine conjHomeo_mem_diffeoGroup e he ?_
    rw [hP]
    exact f'.2
  refine ⟨⟨_, hmem⟩, fun m hm => ?_⟩
  obtain ⟨K₁, K₁', hsh, hrad⟩ := hf' m hm
  have hΦo := preserves_thickenedDiffeo e he hP
  have hΦo' := hΦo.diffeomorph_symm
  have hK := Skein.FramedLink.coe_map (thickenedDiffeo e hP).symm.contMDiff
    (thickenedDiffeo e hP).symm.injective hΦo' K₁
  have hK' := Skein.FramedLink.coe_map (thickenedDiffeo e hP).symm.contMDiff
    (thickenedDiffeo e hP).symm.injective hΦo' K₁'
  refine ⟨K₁.map (thickenedDiffeo e hP).symm, K₁'.map (thickenedDiffeo e hP).symm, ?_, ?_⟩
  · have hpow : (((⟨_, hmem⟩ : Surface.diffeoGroup o (∅ : Set S)) ^ m :
        Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) =
        conjHomeo e.toHomeomorph (((f' ^ m : Surface.diffeoGroup o' (∅ : Set S')) : S' ≃ₜ S')) := by
      rw [Subgroup.coe_pow, Subgroup.coe_pow, conjHomeo_pow]
    rw [hpow]
    unfold shadow at hsh ⊢
    rw [hK', hK, image_thickenedDiffeo_symm, image_thickenedDiffeo_symm, hsh]
    simp only [Set.image_image]
    refine Set.image_congr fun q _ => ?_
    refine Prod.ext ?_ rfl
    change e.symm _ = e.symm (((f' ^ m : Surface.diffeoGroup o' (∅ : Set S')) : S' ≃ₜ S')
      (e (e.symm (q.1 : S'))))
    rw [e.apply_symm_apply]
  · intro hmemrad
    apply hrad
    have hle := map_radical_le (A := A) (thickenedDiffeo e hP).toHomeomorph
      (thickenedDiffeo e hP).contMDiff hΦo
      (Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S))))
        (Skein.thickenedOrientation (o'.restrictOpens (punctured (∅ : Set S')))) ℂ A
        (thickenedDiffeo e hP))
      (fun L => ⟨L.map (thickenedDiffeo e hP), Skein.FramedLink.coe_map
        (thickenedDiffeo e hP).contMDiff (thickenedDiffeo e hP).injective hΦo L⟩)
      (fun L L' hL => Skein.SkeinModule.map_mk_of_coe_eq (thickenedDiffeo e hP).contMDiff
        (thickenedDiffeo e hP).injective hΦo hL)
    have hback : ∀ X : Set (punctured (∅ : Set S') × ℝ),
        X = thickenedDiffeo e hP '' ((thickenedDiffeo e hP).symm '' X) := by
      intro X
      rw [Set.image_image]
      simp
    have h2 := hle ⟨_, hmemrad, rfl⟩
    rw [map_sub, Skein.SkeinModule.map_mk_of_coe_eq (thickenedDiffeo e hP).contMDiff
        (thickenedDiffeo e hP).injective hΦo (L' := K₁) (by rw [hK]; exact hback _),
      Skein.SkeinModule.map_mk_of_coe_eq (thickenedDiffeo e hP).contMDiff
        (thickenedDiffeo e hP).injective hΦo (L' := K₁') (by rw [hK']; exact hback _)] at h2
    exact h2

end Transport

end QuantumRep
