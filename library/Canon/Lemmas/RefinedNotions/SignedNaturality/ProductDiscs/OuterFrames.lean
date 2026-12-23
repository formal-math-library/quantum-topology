/-
The frame of the tuples with a crossing of two curves added.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.SectionFrames

/-!
# Frames of the tuples with a point added

Let the tori of a symmetric product be glued from those of another surface and two curves that meet
once, in `c`.  Along the map that adds `c` to the tuples of the carried part there is a complex
frame, made of the derivative of the map and the directions of the added point.  It carries the
tangent spaces of the first tori, with a real line and one turned by the angle of the curves, to
those of the glued tori.

## Main definitions

* `RefinedNotions.SignedNaturality.outerFrame`: the frame.

## Main results

* `RefinedNotions.SignedNaturality.isSectionFrameAt_outerFrame`: it is smooth, complex and invertible.
* `RefinedNotions.SignedNaturality.tangentVectors_fst`,
  `RefinedNotions.SignedNaturality.tangentVectors_snd`: the tangent spaces of the tori.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Stab FarFloer.Signs Supplements.ContactIndependence

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {W : Set S'} {c : S'}

/-- The frame of the tuples with the point `c` added, which moves along the multiples of `v`. -/
def outerFrame (e : OpenPartialHomeomorph S S') (c : S') (v : ℂ) (z : SymmetricProductSpace S d) :
    (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  glueDeriv e (z, c) * blockMap (lastSplitting d) 1 (scalarBlock v)

/-- On the vectors of the tuple it is the derivative of gluing. -/
theorem outerFrame_inl (v : ℂ) (z : SymmetricProductSpace S d) (u : Fin d → ℂ) :
    outerFrame e c v z ((lastSplitting d).inl u) = glueDeriv e (z, c) ((lastSplitting d).inl u) :=
  congrArg (glueDeriv e (z, c)) (blockMap_inl _ _ _ u)

/-- **The frame is smooth, complex and invertible** at the tuples of the carried part. -/
theorem isSectionFrameAt_outerFrame (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) (hW : IsOpen W) (hd : Disjoint e.target W)
    (hc : c ∈ W) {v : ℂ} (hv : v ≠ 0) {z : SymmetricProductSpace S d}
    (hz : ∀ q ∈ points z, q ∈ e.source) :
    IsSectionFrameAt (fun z => gluePoint e (z, c)) (outerFrame e c v) z := by
  have hu : UniqueMDiffOn (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)) (piece d e W) :=
    (isOpen_piece hW).uniqueMDiffOn
  have h1 : ContMDiffOn (𝓘(ℝ, Fin d → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (gluePoint e)
      (piece d e W) := fun q hq => (contMDiffAt_gluePoint he hes hq).contMDiffWithinAt
  have h2 := h1.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu
  have h3 : ContMDiff (𝓘(ℝ, Fin d → ℂ).tangent.prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, ℂ).tangent ∞
      fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) × (Fin 1 → ℂ) =>
        (⟨c, v * a.2 0⟩ : TangentBundle 𝓘(ℝ, ℂ) S') := fun p =>
    Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_const, (ContDiff.contMDiff (𝕜 := ℝ)
      (f := fun w : Fin 1 → ℂ => v * w 0) (by fun_prop)).comp contMDiff_snd p
        |>.congr_of_eventuallyEq (.of_forall fun _ =>
          TangentBundle.trivializationAt_snd_of_proj_eq _ _ rfl)⟩
  have h4 := contMDiff_equivTangentBundleProd_symm.comp (contMDiff_fst.prodMk h3)
  set A : Set (TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) × (Fin 1 → ℂ)) :=
    {a | ∀ q ∈ points a.1.1, q ∈ e.source} with hA
  have hO : IsOpen A := (isOpen_setOf_forall_mem e.open_source).preimage
    ((FiberBundle.continuous_proj (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))).comp continuous_fst)
  have h5 := (h2.comp (h4.contMDiffOn (s := A)) fun a ha =>
    (⟨ha, hc⟩ : (a.1.1, c) ∈ piece d e W)).congr
    (f₁ := fun a : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) × (Fin 1 → ℂ) =>
      (⟨gluePoint e (a.1.1, c), outerFrame e c v a.1.1
        ((lastSplitting d).inl a.1.2 + (lastSplitting d).inr a.2)⟩ :
          TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)))) fun a ha => ?_
  · refine ⟨fun u w => h5.contMDiffAt (hO.mem_nhds hz), ?_, ?_⟩
    · refine ContinuousLinearMap.isUnit_iff_bijective.2 ((bijective_glueDeriv he hes hd
        ⟨hz, hc⟩).comp (bijective_blockMap Function.bijective_id ?_))
      exact ⟨fun u w h => smul_right_injective _ hv h, fun w => ⟨v⁻¹ • w, by simp [smul_smul, hv]⟩⟩
    · exact commute_mulI_iff.2 fun w => (congrArg (glueDeriv e (z, c)) (blockMap_smul_I
        (fun _ => rfl) (fun u => smul_comm v Complex.I u) w)).trans
          (glueDeriv_smul_I he hes ⟨hz, hc⟩ _)
  · have hp : (a.1.1, c) ∈ piece d e W := ⟨ha, hc⟩
    have h6 := mfderivWithin_eq_mfderiv (hu _ hp)
      ((contMDiffAt_gluePoint he hes hp).mdifferentiableAt (by simp))
    have h7 : ∀ (u : Fin d → ℂ) (w : Fin 1 → ℂ), (((lastSplitting d).fst (blockMap (lastSplitting d)
        1 (scalarBlock v) ((lastSplitting d).inl u + (lastSplitting d).inr w)),
        (lastSplitting d).snd (blockMap (lastSplitting d) 1 (scalarBlock v)
          ((lastSplitting d).inl u + (lastSplitting d).inr w)) 0) : (Fin d → ℂ) × ℂ) =
        (u, v * w 0) := fun u w => by
      rw [fst_blockMap, snd_blockMap]
      simp
    exact (Bundle.TotalSpace.mk_inj (F := Fin (d + 1) → ℂ)).2 ((congrArg _ (h7 _ _)).trans
      (DFunLike.congr_fun h6.symm ((a.1.2, v * a.2 0) : (Fin d → ℂ) × ℂ)))

variable {A B : Set S'} {a b : Fin d → Set S} {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))}
  {ξ η : S' → ℂ} {θ : ℝ}

/-- The image of a product of frames under the frame of the tuples with a point added. -/
theorem image_outerFrame (z : SymmetricProductSpace S d) (v : ℂ)
    (G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) :
    (glueDeriv e (z, c)).comp (blockMap (lastSplitting d) G (scalarBlock v * R)) ''
        realVectors (d + 1) =
      outerFrame e c v z '' {u | (lastSplitting d).fst u ∈ G '' realVectors d ∧
        (lastSplitting d).snd u ∈ R '' realVectors 1} := by
  have h2 := blockMap_mul (e := lastSplitting d) (A := 1) (c := scalarBlock v) (A' := G) (c' := R)
  rw [one_mul] at h2
  rw [← SeidelSmith.image_blockMap, ← image_comp, ← h2]
  rfl

/-- **The tangent spaces of the first torus** at the tuples with the crossing added. -/
theorem tangentVectors_fst (h : IsGluedCrossing θ e W A B c a b Tα Tβ ξ η)
    (F : FramedTori (d := d) (torus a) (torus b)) {z : SymmetricProductSpace S d}
    (hz : z ∈ torus a) :
    tangentVectors Tα (gluePoint e (z, c)) = outerFrame e c (η c) z ''
      {u | (lastSplitting d).fst u ∈ tangentVectors (torus a) z ∧
        (lastSplitting d).snd u ∈ TR.endRotation (fun _ => θ) 1 '' realVectors 1} := by
  have hc : c ∈ A ∧ c ∈ B := (Set.mem_inter_iff _ _ _).1 (h.inter_eq ▸ mem_singleton c)
  obtain ⟨ψ, hψ₀, hψ, hψ', hψd, hψA⟩ := h.flat_lower c hc.1
  have h1 := image_glueDeriv_blockMap h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
    h.lower_new h.lower_source h.torus_lower (G := (F.frameα z).restrictScalars ℝ)
    (F.image_α z hz) hz hc.1 hψ₀ hψ hψ' hψd hψA
  have h2 : scalarBlock (ξ c) = scalarBlock (η c) * TR.endRotation (fun _ => θ) 1 :=
    ContinuousLinearMap.ext fun w => by
      rw [h.cross]
      exact (scalarBlock_turned _ _).symm
  rw [← h1, ← F.image_α z hz, h2]
  exact image_outerFrame z _ _ _

/-- **The tangent spaces of the second torus** at the tuples with the crossing added. -/
theorem tangentVectors_snd (h : IsGluedCrossing θ e W A B c a b Tα Tβ ξ η)
    (F : FramedTori (d := d) (torus a) (torus b)) {z : SymmetricProductSpace S d}
    (hz : z ∈ torus b) :
    tangentVectors Tβ (gluePoint e (z, c)) = outerFrame e c (η c) z ''
      {u | (lastSplitting d).fst u ∈ tangentVectors (torus b) z ∧
        (lastSplitting d).snd u ∈ realVectors 1} := by
  have hc : c ∈ A ∧ c ∈ B := (Set.mem_inter_iff _ _ _).1 (h.inter_eq ▸ mem_singleton c)
  obtain ⟨ψ, hψ₀, hψ, hψ', hψd, hψA⟩ := h.flat_upper c hc.2
  have h1 := image_glueDeriv_blockMap h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
    h.upper_new h.upper_source h.torus_upper (G := (F.frameβ z).restrictScalars ℝ)
    (F.image_β z hz) hz hc.2 hψ₀ hψ hψ' hψd hψA
  have h2 := image_outerFrame (e := e) (c := c) z (η c) ((F.frameβ z).restrictScalars ℝ) 1
  rw [mul_one, show (⇑(1 : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ) '' realVectors 1) = realVectors 1 from
    image_id _] at h2
  rw [← h1, ← F.image_β z hz]
  exact h2

end RefinedNotions.SignedNaturality
