/-
Diffeomorphisms act on the pieces of skein lasagna modules by class and bidegree.
-/
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.Lasagna.Decomposition.HasClass
import Canon.Lemmas.Lasagna.Transport.SkeinModule

/-!
# Classes of fillings under diffeomorphisms

An orientation-preserving diffeomorphism `f` carries a filling of class `x` to one of class
`f_* x`, so its isomorphism of skein lasagna modules carries the part of class `x` and bidegree
`p` to the part of class `f_* x` and bidegree `p`.  Modules whose parts differ for every
isomorphism of the second homology groups thus exclude such a diffeomorphism.

* `TopologicalFour.hasClass_push`
* `TopologicalFour.exists_addEquiv_pieces`
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module Function

noncomputable section

namespace TopologicalFour

open Lasagna

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {W W' : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W']
  [T2Space W'] {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}

/-- The induced map on second homology of a diffeomorphism, as an isomorphism. -/
def homologyEquiv (f : W ≃ₘ^∞⟮I, I'⟯ W') :
    (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (singularHomologyB ℤ 2).obj (TopCat.of W') :=
  ((singularHomologyB ℤ 2).mapIso (TopCat.isoOfHomeo f.toHomeomorph)).toLinearEquiv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space W] [T2Space W'] in
/-- The empty link is carried to the empty link. -/
theorem isMappedTo_empty [T2Space W] [T2Space W'] (f : W → W') :
    (OrientedFramedLink.empty I W).IsMappedTo f (OrientedFramedLink.empty I' W') :=
  ⟨Set.image_empty _, Set.image_empty _⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **The image of a filling of class `x` has class `f_* x`.** -/
theorem hasClass_push (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) {ι : Type} [Finite ι]
    {L : ι → SphereLink} {F : Filling o (OrientedFramedLink.empty I W) L}
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hx : F.HasClass x) :
    (F.push f hf (isMappedTo_empty f)).HasClass (homologyEquiv f x) := by
  obtain ⟨S, _, _, _, _, _, oS, j, z, c, hj, hinj, hr, hfr, hz, hc, hcyc, rfl⟩ := hx
  let φ : C(W, W') := ⟨f, f.contMDiff.continuous⟩
  have hballs : ∀ p ∈ ⋃ i, (F.ball i).image,
      φ p ∈ ⋃ i, ((F.push f hf (isMappedTo_empty f)).ball i).image := fun p hp => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    exact Set.mem_iUnion.2 ⟨i, (Ball.image_push f hf (F.ball i)).symm.subset ⟨p, hi, rfl⟩⟩
  change singularChainBoundary W 2 (singularChainPush 2 j z + c) = 0 at hcyc
  set d := singularChainPush 2 j z + c with hd
  have hpush : singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c =
      singularChainPush 2 φ d := by
    rw [hd, map_add, singularChainPush_comp]
  have hcyc' : singularChainBoundary W' 2 (singularChainPush 2 φ d) = 0 := by
    rw [singularChainBoundary_singularChainPush, hcyc, map_zero]
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oS,
    φ.comp j, z, singularChainPush 2 φ c, f.contMDiff.comp hj, f.injective.comp hinj, ?_,
    fun s b hb => ?_, hz, singularChainPush_mem_singularChainsIn 2 φ hballs hc, ?_, ?_⟩
  · change Set.range (f ∘ j) = f '' F.surface.carrier
    rw [← hr, ← Set.range_comp]
  · refine ⟨_, hfr s b hb, ?_⟩
    have hchain : mfderiv (𝓡∂ 2) I' (f ∘ j) s =
        (mfderiv I I' f (j s)).comp (mfderiv (𝓡∂ 2) I j s) :=
      mfderiv_comp s ((f.contMDiff (j s)).mdifferentiableAt (by simp))
        ((hj s).mdifferentiableAt (by simp))
    exact Prod.ext (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' =>
        (⟨f (j s), T (b 0)⟩ : TangentBundle I' W')) hchain).symm
      (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' =>
        (⟨f (j s), T (b 1)⟩ : TangentBundle I' W')) hchain).symm
  · change singularChainBoundary W' 2
      (singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c) = 0
    rw [hpush, hcyc']
  · change homologyEquiv f (cycleClass ℤ _ 2 (complexChain d)) = cycleClass ℤ _ 2
      (complexChain (singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c))
    rw [hpush, complexChain_eq, complexChain_eq]
    exact homologyMap_cycleClass_symm φ d hcyc

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- An orientation-preserving diffeomorphism gives an isomorphism of the second homology groups
under which the parts of given class and bidegree are isomorphic. -/
theorem exists_addEquiv_pieces (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) :
    ∃ φ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃+
        (singularHomologyB ℤ 2).obj (TopCat.of W'),
      ∀ α p, Nonempty
        ((SkeinModule.classPiece o A α ⊓ SkeinModule.gradedPiece A o _ p : Submodule R _) ≃ₗ[R]
          (SkeinModule.classPiece o' A (φ α) ⊓ SkeinModule.gradedPiece A o' _ p :
            Submodule R _)) := by
  have hbd := isMappedTo_empty (I := I) (I' := I') (W := W) (W' := W') f
  obtain ⟨Φ, hΦ, hgr⟩ := SkeinModule.exists_linearEquiv_push (A := A) f hf hbd
  refine ⟨(homologyEquiv f).toAddEquiv, fun α p => ?_⟩
  have hle : ∀ α, (SkeinModule.classPiece o A α).map (Φ : _ →ₗ[R] _) ≤
      SkeinModule.classPiece o' A (homologyEquiv f α) := fun α => by
    rw [SkeinModule.classPiece, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨_, hasClass_push f hf hF, (hΦ F).symm⟩
  have hcl : (SkeinModule.classPiece o A α).map (Φ : _ →ₗ[R] _) =
      SkeinModule.classPiece o' A (homologyEquiv f α) := by
    refine le_antisymm (hle α) ?_
    rw [SkeinModule.classPiece, SkeinModule.classPiece, Submodule.span_le]
    rintro _ ⟨G, hG, rfl⟩
    refine ⟨SkeinModule.mk ((LabelledFilling.pushEquiv f hf hbd).symm G),
      Submodule.subset_span ⟨_, ?_, rfl⟩, (hΦ _).trans
        (congrArg SkeinModule.mk ((LabelledFilling.pushEquiv f hf hbd).apply_symm_apply G))⟩
    obtain ⟨y, hy⟩ := ((LabelledFilling.pushEquiv f hf hbd).symm G).filling.exists_hasClass
    have hy' := hasClass_push f hf hy
    have hG' : (LabelledFilling.push f hf hbd
        ((LabelledFilling.pushEquiv f hf hbd).symm G)).filling.HasClass (homologyEquiv f α) :=
      (congrArg (fun Q => Q.filling.HasClass (homologyEquiv f α))
        ((LabelledFilling.pushEquiv f hf hbd).apply_symm_apply G)).mpr hG
    exact (homologyEquiv f).injective (hy'.unique hG') ▸ hy
  refine ⟨(Φ.submoduleMap _).trans (LinearEquiv.ofEq _ _ ?_)⟩
  exact (Submodule.map_inf Φ.toLinearMap Φ.injective).trans (by rw [hcl, hgr]; rfl)

end TopologicalFour
