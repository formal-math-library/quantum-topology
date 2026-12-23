/-
The skein module of a manifold with boundary is that of its interior.
-/
import Canon.Lemmas.Skein.CoreComplement.Relations
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.ChebyshevFrobenius.InteriorGenerators
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# The skein module and the interior

Framed links, their isotopies and the coordinate balls of the skein relations lie in the interior.
So an open subset which contains the interior has the same Kauffman bracket skein module, and the
skein algebra of a surface is that of the interior of the surface.

## Main results

* `Skein.SkeinModule.bijective_map_subtype_val_of_interior_subset`
* `Skein.SkeinAlgebra.bijective_mapAlgHom_interiorSubset`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- A framed link consists of interior points. -/
theorem FramedLink.coe_subset_interior (L : FramedLink I M) : (L : Set M) ⊆ I.interior M := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set M) = bandSet b := hL
  rw [hL]
  rintro _ ⟨i, s, t, ht, rfl⟩
  exact hb.2.2.2.2 i s t ht

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The image of an oriented coordinate ball consists of interior points. -/
theorem IsOrientedBall.image_subset_interior {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    φ '' S ⊆ I.interior M := by
  rintro _ ⟨x, -, rfl⟩
  exact isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- Framed links of an open subset containing the interior which are isotopic in the manifold are
isotopic in the open subset. -/
theorem FramedLink.IsotopicB.of_interior_subset {U : TopologicalSpace.Opens M}
    (hU : I.interior M ⊆ U) {L L' : FramedLink I M} (h : L.IsotopicB L') :
    ∀ K K' : FramedLink I U, Subtype.val '' (K : Set U) = (L : Set M) →
      Subtype.val '' (K' : Set U) = (L' : Set M) → K.IsotopicB K' := by
  induction h with
  | rel L L' h =>
    intro K K' hK hK'
    obtain ⟨n, B, hB, hband, h0, h1⟩ := h
    exact (FramedLink.bandIsotopic_opens_of_forall_mem hB hband
      (fun u hu i s t ht => hU ((hband u hu).2.2.2.2 i s t ht)) (hK.trans h0)
      (hK'.trans h1)).isotopic
  | refl L =>
    intro K K' hK hK'
    rw [FramedLink.ext (Set.image_injective.2 Subtype.val_injective (hK.trans hK'.symm))]
    exact Relation.EqvGen.refl _
  | symm L L' _ ih => exact fun K K' hK hK' => Relation.EqvGen.symm _ _ (ih K' K hK' hK)
  | trans L L' L'' _ _ ih ih' =>
    intro K K'' hK hK''
    obtain ⟨K', hK'⟩ := L'.exists_opens (L'.coe_subset_interior.trans hU)
    exact Relation.EqvGen.trans _ _ _ (ih K K' hK hK') (ih' K' K'' hK' hK'')

omit [FiniteDimensional ℝ E] in
/-- **An open subset containing the interior has the same skein module.** -/
theorem SkeinModule.bijective_map_subtype_val_of_interior_subset (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (A : Rˣ) (U : TopologicalSpace.Opens M) (hU : I.interior M ⊆ U) :
    Bijective (map (o.restrictOpens U) o R A (Subtype.val : U → M)) := by
  have hj : ContMDiff I I ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hjinj : Injective (Subtype.val : U → M) := Subtype.val_injective
  have ho := o.restrictOpens_preserves U
  choose κ hκ using fun L : FramedLink I M => L.exists_opens (L.coe_subset_interior.trans hU)
  have key : ∀ (L : FramedLink I M) (K : FramedLink I U), Subtype.val '' (K : Set U) = (L : Set M) →
      κ L = K := fun L K h =>
    FramedLink.ext (Set.image_injective.2 hjinj ((hκ L).trans h.symm))
  let f : SkeinModule o R A →ₗ[R] SkeinModule (o.restrictOpens U) R A :=
    lift o R A (fun L => mk (o.restrictOpens U) R A (κ L))
      (fun L L' h => mk_eq_of_isotopic _ _ _ (h.of_interior_subset hU _ _ (hκ L) (hκ L')))
      (fun Lp L0 Li h => by
        obtain ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hT'⟩ := KCF.isSkeinTriple_iff_exists.1 h
        obtain ⟨Kp, K0, Ki, hT, hp, h0, hi⟩ := CoreComplement.exists_isSkeinTriple_opens hT'
          ((hT'.ball.image_subset_interior _).trans hU) (Lp.coe_subset_interior.trans hU)
          (L0.coe_subset_interior.trans hU) (Li.coe_subset_interior.trans hU)
        rw [key Lp Kp hp, key L0 K0 h0, key Li Ki hi]
        exact mk_skeinTriple _ _ _ hT)
      (fun L L' h => by
        obtain ⟨φ, hφ, hd, e⟩ := h
        obtain ⟨K, K', hT, hK, hK'⟩ := CoreComplement.exists_isTrivialUnion_opens hφ hd e
          ((hφ.image_subset_interior _).trans hU) (L.coe_subset_interior.trans hU)
        rw [key L K hK, key L' K' hK']
        exact mk_trivialUnion _ _ _ hT)
  have hf : ∀ L : FramedLink I M, f (mk o R A L) = mk (o.restrictOpens U) R A (κ L) :=
    fun L => lift_mk _ _ _ _ _ _ _ L
  have hleft : f.comp (map (o.restrictOpens U) o R A Subtype.val) = LinearMap.id :=
    hom_ext _ _ _ fun K => by
      rw [LinearMap.comp_apply, map_mk hj hjinj ho, hf,
        key (K.map Subtype.val) K (FramedLink.coe_map hj hjinj ho K).symm]
      rfl
  have hright : (map (o.restrictOpens U) o R A Subtype.val).comp f = LinearMap.id :=
    hom_ext _ _ _ fun L => by
      rw [LinearMap.comp_apply, hf, map_mk_of_coe_eq hj hjinj ho (hκ L).symm]
      rfl
  exact ⟨fun x y hxy => by
      have h1 := congrArg f hxy
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hleft] at h1,
    fun y => ⟨f y, by rw [← LinearMap.comp_apply, hright]; rfl⟩⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- **The skein algebra of a surface is that of its interior.** -/
theorem SkeinAlgebra.bijective_mapAlgHom_interiorSubset (o : Manifold.Orientation I F)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Bijective (SkeinAlgebra.mapAlgHom (R := R) (A := A)
      (contMDiff_subtype_val (U := interiorSubset I F)) Subtype.val_injective
      (o.restrictOpens_preserves _)) := by
  set U := interiorSubset I F
  let W : TopologicalSpace.Opens (F × ℝ) :=
    ⟨Prod.fst ⁻¹' (U : Set F), U.2.preimage continuous_fst⟩
  let oU := thickenedOrientation (o.restrictOpens U)
  let oW := (thickenedOrientation o).restrictOpens W
  let g : W → U × ℝ := fun w => (⟨w.1.1, w.2⟩, w.1.2)
  let g' : U × ℝ → W := fun p => ⟨(p.1.1, p.2), p.1.2⟩
  have hg : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ g :=
    ((ContMDiff.subtypeVal_comp_iff U _).1
      (contMDiff_fst.comp contMDiff_subtype_val)).prodMk (contMDiff_snd.comp contMDiff_subtype_val)
  have hincl := preserves_prodMap_id_of_contMDiff (contMDiff_subtype_val (U := U) (I := I))
    (o.restrictOpens_preserves U)
  have hinclC := contMDiff_prodMap_id (contMDiff_subtype_val (U := U) (I := I) (n := ∞))
  have hg' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ g' :=
    (ContMDiff.subtypeVal_comp_iff W g').1 hinclC
  have hgo' : oU.Preserves oW g' := fun p =>
    preservesAt_restrictOpens_of_comp (hg'.mdifferentiableAt (by simp)) (hincl p)
  have hgo : oW.Preserves oU g := fun w =>
    Manifold.Orientation.PreservesAt.of_comp_left (hincl (g w))
      (show oW.PreservesAt (thickenedOrientation o)
          (Prod.map (Subtype.val : U → F) id ∘ g) w from
        (thickenedOrientation o).restrictOpens_preserves W w)
      (hinclC.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hgg' : LeftInverse g g' := fun _ => rfl
  have hg'g : LeftInverse g' g := fun _ => rfl
  have h1 := SkeinModule.map_comp_map_of_leftInverse (R := R) (A := A) hg hg'g.injective hgo hg'
    hgg'.injective hgo' hgg'
  have h2 := SkeinModule.map_comp_map_of_leftInverse (R := R) (A := A) hg' hgg'.injective hgo' hg
    hg'g.injective hgo hg'g
  have hb : Bijective (SkeinModule.map oU oW R A g') :=
    ⟨LeftInverse.injective (g := SkeinModule.map oW oU R A g) fun x => LinearMap.congr_fun h1 x,
      RightInverse.surjective (g := SkeinModule.map oW oU R A g) fun x => LinearMap.congr_fun h2 x⟩
  have hW := SkeinModule.bijective_map_subtype_val_of_interior_subset (thickenedOrientation o) R A W
    fun p hp => by
      rw [ModelWithCorners.interior_prod] at hp
      exact hp.1
  have e := SkeinModule.map_comp (R := R) (A := A)
    (contMDiff_subtype_val (U := W) (I := I.prod 𝓘(ℝ, ℝ))) Subtype.val_injective
    ((thickenedOrientation o).restrictOpens_preserves W) hg' hgg'.injective hgo'
  show Bijective (SkeinModule.map oU (thickenedOrientation o) R A
    ((Subtype.val : W → F × ℝ) ∘ g'))
  rw [e]
  exact hW.comp hb

end Skein
