/-
The manifold and the Lagrangian manifolds of the tuples near the representations.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.FramedTangents
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.TupleArray

/-!
# The laws of the framed pair

The form is non-degenerate on the whole neighbourhood, which is a complex symplectic
manifold, and the values of words which have a left inverse and kill the relator are complex
Lagrangians of it, with the volume form read through the inverse words.

## Main results

* `FarTopology.SkeinFloer.isSymplecticAt_twistedNeighbourhood`: the manifold.
* `FarTopology.SkeinFloer.isLagrangianAt_wordImage`,
  `FarTopology.SkeinFloer.wordImage_subset_twistedNeighbourhood`: the Lagrangians.
* `FarTopology.SkeinFloer.factoringTuples_eq_wordImage`: the tuples factoring through a map onto
  a free group are the values of words.
* `FarTopology.SkeinFloer.factoringTuples_isLagrangianAt`: with words giving a free basis, they
  are a Lagrangian of the locus.
-/

open Matrix Filter Topology Set
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ}

/-- Left translation of traceless tuples is injective at tuples of determinant one. -/
theorem injective_leftTangent_of_det {x : SurfaceTuple g} (hx : ∀ s, (Matrix.of (x s)).det = 1) :
    Function.Injective (leftTangent x) :=
  Function.LeftInverse.injective (g := leftCoord x) (leftCoord_leftTangent hx)

/-- A left translate of a traceless tuple is tangent. -/
theorem trace_adjugate_mul_leftTangent {x : SurfaceTuple g}
    (hx : ∀ s, (Matrix.of (x s)).det = 1) (η : Fin g ⊕ Fin g → Fin 3 → ℂ) (s : Fin g ⊕ Fin g) :
    ((matrixAt x s).adjugate * Matrix.of (leftTangent x η s)).trace = 0 := by
  rw [leftTangent_apply, matrixAt, ← Matrix.mul_assoc, adjugate_mul, hx s, one_smul,
    Matrix.one_mul, trace_tracelessArray]

/-- Tangent coordinates at a tuple as pairs of coordinates. -/
def pairCoordEquiv (g : ℕ) :
    ((Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)) ≃L[ℂ] (Fin g ⊕ Fin g → Fin 3 → ℂ) :=
  ((blockEquiv g).prodCongr (blockEquiv g)).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (Fin g) (Fin g) fun _ => Fin 3 → ℂ).symm

/-- **The neighbourhood is a complex symplectic manifold.** -/
theorem isSymplecticAt_twistedNeighbourhood {x : SurfaceTuple g} (hx : x ∈ twistedNeighbourhood g) :
    IsSymplecticAt (g * 3) (twistedNeighbourhood g) (twistedSurfaceForm stabilise) x := by
  have hdet := hx.1
  set F := (Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)
  set e := pairCoordEquiv g with he
  let χ : F → SurfaceTuple g := fun p => translate x (e p)
  have hx0 : χ 0 = x := by simp [χ]
  have hd : HasFDerivAt χ ((leftTangent x).comp e.toContinuousLinearMap) 0 :=
    HasFDerivAt.comp (g := translate x) (0 : F)
      ((map_zero e).symm ▸ hasFDerivAt_translate x : HasFDerivAt _ _ (e (0 : F))) e.hasFDerivAt
  have han : AnalyticAt ℂ χ 0 :=
    analyticAt_translate analyticAt_const (e.toContinuousLinearMap.analyticAt _) (by simp)
  have htw : ∀ᶠ p in 𝓝 0, χ p ∈ twistedNeighbourhood g :=
    eventually_mem_twistedNeighbourhood han.continuousAt (hx0.symm ▸ hx)
      (eventually_det_translate (y := fun _ : F => x) (a := fun p => e p) e.continuous.continuousAt
        (map_zero _) (Eventually.of_forall fun _ => hdet))
  have hle : 𝓝[twistedNeighbourhood g] x ≤ map χ (𝓝 0) := by
    set x₁ : Fin g → Fin 2 → Fin 2 → ℂ := fun j => x (Sum.inl j) with hx₁
    set x₂ : Fin g → Fin 2 → Fin 2 → ℂ := fun j => x (Sum.inr j) with hx₂
    obtain ⟨hd₁, hz₁⟩ := differentiableAt_translateCoord (y₀ := x₁) fun j => hdet _
    obtain ⟨hd₂, hz₂⟩ := differentiableAt_translateCoord (y₀ := x₂) fun j => hdet _
    let back : SurfaceTuple g → F := fun z =>
      (translateCoord x₁ fun j => z (Sum.inl j), translateCoord x₂ fun j => z (Sum.inr j))
    have hl : Continuous fun (z : SurfaceTuple g) (j : Fin g) => z (Sum.inl j) := by fun_prop
    have hr : Continuous fun (z : SurfaceTuple g) (j : Fin g) => z (Sum.inr j) := by fun_prop
    have hback : Tendsto back (𝓝[twistedNeighbourhood g] x) (𝓝 0) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have h := ((hd₁.continuousAt.comp_of_eq hl.continuousAt rfl).prodMk
        (hd₂.continuousAt.comp_of_eq hr.continuousAt rfl)).tendsto (x := x)
      have hb : back x = 0 := Prod.ext hz₁ hz₂
      exact hb ▸ h
    have hid : ∀ᶠ z in 𝓝[twistedNeighbourhood g] x, χ (back z) = z := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hl.continuousAt.eventually
          (eventually_translate_translateCoord (y₀ := x₁) fun j => hdet _)),
        nhdsWithin_le_nhds (hr.continuousAt.eventually
          (eventually_translate_translateCoord (y₀ := x₂) fun j => hdet _))] with z hz h₁ h₂
      funext s
      rcases s with j | j
      · exact congrFun (h₁ fun j => hz.1 _) j
      · exact congrFun (h₂ fun j => hz.1 _) j
    intro A hA
    filter_upwards [hback.eventually (Filter.mem_map.1 hA), hid] with z h1 h2
    exact h2 ▸ h1
  obtain ⟨U, hUev, hUo, h0U⟩ := eventually_nhds_iff.1 (han.eventually_analyticAt.and htw)
  let σ : (Fin 0 → ℂ) × F → SurfaceTuple g := fun y => χ y.2
  let V : Set ((Fin 0 → ℂ) × F) := Prod.snd ⁻¹' U
  have hVo : IsOpen V := hUo.preimage continuous_snd
  have hσ : AnalyticOnNhd ℂ σ V := fun y hy => (hUev _ hy).1.comp analyticAt_snd
  have hσV : MapsTo σ V (twistedNeighbourhood g) := fun y hy => (hUev _ hy).2
  have hc : ∀ z ∈ U, ∀ u v,
      pullbackCoeff (twistedSurfaceForm stabilise) χ u v z = fibreForm σ (0, z) u v :=
        fun z hz u v => by
    have h : ∀ u, fderiv ℂ σ (0, z) (0, u) = fderiv ℂ χ z u := fun u => by
      have hs : HasFDerivAt σ ((fderiv ℂ χ z).comp (ContinuousLinearMap.snd ℂ _ _))
          ((0 : Fin 0 → ℂ), z) :=
        HasFDerivAt.comp (g := χ) ((0 : Fin 0 → ℂ), z)
          (hUev z hz).1.differentiableAt.hasFDerivAt hasFDerivAt_snd
      rw [hs.fderiv]
      rfl
    rw [fibreForm_apply, h, h, pullbackCoeff]
  have hB := analyticAt_fibreForm (x := ((0 : Fin 0 → ℂ), (0 : F))) hVo hσ hσV h0U
  have hcoef : ∀ u v, AnalyticAt ℂ (pullbackCoeff (twistedSurfaceForm stabilise) χ u v) 0 :=
      fun u v => by
    refine AnalyticAt.congr ?_ (eventually_of_mem (hUo.mem_nhds h0U) fun z hz => (hc z hz u v).symm)
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp
      (((ContinuousLinearMap.apply ℂ (F →L[ℂ] ℂ) u).analyticAt _).comp
        (hB.comp (x := (0 : F)) (analyticAt_const.prod analyticAt_id)))
  have hder : ∀ u v w, fderiv ℂ (pullbackCoeff (twistedSurfaceForm stabilise) χ v w) 0 u =
      fderiv ℂ (fibreForm σ) (0, 0) (0, u) v w := fun u v w => by
    have h1 := (hB.differentiableAt.hasFDerivAt.comp (0 : F)
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : Fin 0 → ℂ) (0 : F)))
    have h2 := (h1.clm_apply (hasFDerivAt_const v _)).clm_apply (hasFDerivAt_const w _)
    rw [Filter.EventuallyEq.fderiv_eq (f := fun z => fibreForm σ (0, z) v w)
      (eventually_of_mem (hUo.mem_nhds h0U) fun z hz => hc z hz v w)]
    rw [show fderiv ℂ (fun z : F => fibreForm σ (0, z) v w) 0 = _ from h2.fderiv]
    simp
  refine ⟨χ, ⟨han, hx0, ?_, htw, hle⟩, hcoef, fun u v w => ?_, fun u hu => ?_⟩
  · rw [hd.fderiv]
    exact (injective_leftTangent_of_det hdet).comp e.injective
  · rw [hder, hder, hder]
    exact fderiv_fibreForm_cyclic hVo hσ hσV h0U u v w
  · have h0 : leftTangent x (e u) = 0 :=
      twistedSurfaceForm_separatingLeft hx (fun s => (Matrix.trace_mul_comm _ _).trans
        (trace_adjugate_mul_leftTangent hdet _ s)) fun w hw => by
        have h := hu (e.symm (leftCoord x w))
        rw [pullbackCoeff, hd.fderiv, hx0] at h
        simpa [leftTangent_leftCoord hdet (δ := w) fun s =>
          (Matrix.trace_mul_comm _ _).trans (hw s)] using h
    exact e.injective ((injective_leftTangent_of_det hdet)
      (h0.trans (by rw [map_zero, map_zero])))

variable {v : Fin g ⊕ Fin g → FreeGroup (Fin g)} {w : Fin g → FreeGroup (Fin g ⊕ Fin g)}
  (hv : FreeGroup.lift v (Surface.surfaceRelator g) = 1)
  (hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j)

include hv in
/-- **The values of words killing the relator lie in the neighbourhood.** -/
theorem wordImage_subset_twistedNeighbourhood : wordImage v ⊆ twistedNeighbourhood g := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨det_wordMap hy, (commutatorProduct_wordMap hv hy).symm ▸ one_mem_sliceDomain⟩

include hv hw in
/-- **The values of the words are a Lagrangian with a volume form.** -/
theorem isLagrangianAt_wordImage {x : SurfaceTuple g} (hx : x ∈ wordImage v) :
    IsLagrangianAt (g * 3) (wordImage v) (twistedSurfaceForm stabilise) (wordVolume w) x := by
  refine ⟨wordGerm v w x, ⟨analyticAt_wordGerm v w x, wordGerm_zero hw hx, ?_,
    eventually_wordGerm_mem hw hx, nhdsWithin_wordImage_le hw hx⟩, fun a b => ?_, ?_⟩
  · obtain ⟨hdetw, hx'⟩ := det_wordMap_of_mem hw hx
    have hdet : ∀ s, (Matrix.of (x s)).det = 1 := fun s => hx' ▸ det_wordMap hdetw s
    intro a b h
    rw [fderiv_wordGerm hw hx, fderiv_wordGerm hw hx] at h
    have h' := congrArg (wordDifferential w (wordMap v (wordMap w x)))
      (injective_leftTangent_of_det hdet h)
    simp only [wordTangent, ContinuousLinearMap.comp_apply,
      wordDifferential_leftInverse hw hdetw] at h'
    exact (blockEquiv g).injective h'
  · rw [pullbackCoeff, wordGerm_zero hw hx, ← wordFrame_eq_fderiv hw hx]
    exact twistedSurfaceForm_wordFrame hv hw hx a b
  · rw [← wordFrame_eq_fderiv hw hx]
    exact wordVolume_wordFrame_ne_zero hw hx

/-- The tuples factoring through a homomorphism to a group with a free basis are the values of
words. -/
theorem factoringTuples_eq_wordImage {π : Type*} [Group π]
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    (φ : π ≃* FreeGroup (Fin g)) :
    factoringTuples ι = wordImage fun s => φ (ι (PresentedGroup.of s)) := by
  rw [factoringTuples_eq_range,
    show (range fun (ρ : π →* SL(2, ℂ)) => tupleArray fun s => ρ (ι (PresentedGroup.of s))) =
      tupleArray '' range (fun (ρ : π →* SL(2, ℂ)) s => ρ (ι (PresentedGroup.of s))) from
      range_comp tupleArray fun (ρ : π →* SL(2, ℂ)) s => ρ (ι (PresentedGroup.of s)),
    range_rep_eq_range_lift φ]
  ext x
  constructor
  · rintro ⟨-, ⟨y, rfl⟩, rfl⟩
    exact ⟨fun j => Matrix.of.symm (y j).1, fun j => (y j).2, by rw [wordMap_coe]; rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨specialTuple y hy, rfl⟩, (wordMap_eq_tupleArray hy).symm⟩

omit hv hw in
/-- **Tuples factoring through a map onto a free group.**  If the images of the words `w` are a
free basis, the tuples which factor through the map are a Lagrangian of the locus, with the
volume form read through `w`. -/
theorem factoringTuples_isLagrangianAt {π : Type*} [Group π]
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    {w : Fin g → FreeGroup (Fin g ⊕ Fin g)}
    (hb : Function.Bijective (FreeGroup.lift fun j => ι (surfaceClass g (w j)))) :
    factoringTuples ι ⊆ twistedNeighbourhood g ∧ ∀ x ∈ factoringTuples ι,
      IsLagrangianAt (g * 3) (factoringTuples ι) (twistedSurfaceForm stabilise)
        (wordVolume w) x := by
  let φ := (MulEquiv.ofBijective _ hb).symm
  let v : Fin g ⊕ Fin g → FreeGroup (Fin g) := fun s => φ (ι (PresentedGroup.of s))
  have hlift : FreeGroup.lift v = φ.toMonoidHom.comp (ι.comp (surfaceClass g)) :=
    FreeGroup.ext_hom _ _ fun s => by simp [v, surfaceClass, PresentedGroup.of]
  have hv : FreeGroup.lift v (Surface.surfaceRelator g) = 1 := by
    rw [hlift, MonoidHom.comp_apply, MonoidHom.comp_apply, surfaceClass,
      PresentedGroup.one_of_mem (mem_singleton _), map_one, map_one]
  have hw : ∀ j, FreeGroup.lift v (w j) = FreeGroup.of j := fun j => by
    rw [hlift]
    exact (MulEquiv.ofBijective _ hb).symm_apply_eq.2
      (FreeGroup.lift_apply_of (f := fun j => ι (surfaceClass g (w j)))).symm
  rw [factoringTuples_eq_wordImage ι φ]
  exact ⟨wordImage_subset_twistedNeighbourhood hv, fun x hx => isLagrangianAt_wordImage hv hw hx⟩

end FarTopology.SkeinFloer
