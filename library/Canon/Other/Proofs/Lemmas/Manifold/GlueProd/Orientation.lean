import Canon.Other.Proofs.Lemmas.Manifold.GlueProd
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation

/-!
# Orientations of glued collared faces

If the collars of the two faces preserve orientations, so does the collar of the glued face.
-/

open scoped Manifold Topology ContDiff
open Function Set Filter TopologicalSpace Topology Module

noncomputable section

namespace Canon

variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H H' G G' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  [TopologicalSpace G'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {J : ModelWithCorners ℝ F G} {J' : ModelWithCorners ℝ F' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation I' M'}
  {p : ManifoldOrientation J N} {p' : ManifoldOrientation J' N'}

/-- A product of maps preserves product orientations at a point if the factors do there. -/
theorem PreservesOrientationAt.prodMap {f : M → M'} {g : N → N'} {x : M} {y : N}
    (hf : PreservesOrientationAt o o' f x) (hg : PreservesOrientationAt p p' g y)
    (hfd : MDifferentiableAt I I' f x) (hgd : MDifferentiableAt J J' g y) :
    PreservesOrientationAt (o.prod p) (o'.prod p') (Prod.map f g) (x, y) := by
  have h : differential (I.prod J) (I'.prod J') (Prod.map f g) (x, y) =
      (differential I I' f x).prodMap (differential J J' g y) :=
    (hfd.hasMFDerivAt.prodMap hgd.hasMFDerivAt).mfderiv
  show PreservesOrientation (differential (I.prod J) (I'.prod J') (Prod.map f g) (x, y)).toLinearMap
    _ _
  rw [h]
  exact PreservesOrientation.prodMap hf hg

namespace Manifold

/-- Shrinking a collar preserves the orientation of the half line. -/
theorem isOrientationPreserving_shrinkCoord {δ : ℝ} (hδ : 0 < δ) :
    IsOrientationPreserving (ManifoldOrientation.halfSpace 1) (ManifoldOrientation.halfSpace 1)
      (shrinkCoord δ) := fun z ↦ by
  have hκ := isLocalDiffeomorph_shrinkCoord hδ
  have hpc : IsPreconnected (univ : Set (EuclideanHalfSpace 1)) := by
    have h : halfLineMk '' Ici (0 : ℝ) = univ := eq_univ_of_forall fun x ↦
      ⟨halfLineCoord x, halfLineCoord_nonneg x, halfLineMk_coord x⟩
    exact h ▸ isPreconnected_Ici.image _ continuous_halfLineMk.continuousOn
  refine PreservesOrientationAt.of_isPreconnected hpc
    (fun w _ ↦ (hκ w).contMDiffAt.of_le (by simp))
    (fun w _ ↦ bijective_differential (hκ w) (by simp)) (mem_univ 0) ?_ (mem_univ z)
  refine (preservesOrientationAt_id _).congr ?_
  filter_upwards [(isOpen_lt continuous_halfLineCoord continuous_const).mem_nhds
    (show halfLineCoord 0 < δ / 8 by rw [halfLineCoord_zero]; linarith)] with w hw
  exact shrinkCoord_of_le hδ (le_of_lt hw)

namespace CollarGluing.FaceData

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ E₀ H₀}
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀] [IsManifold J₀ ∞ Y₀]
  {A B : Type*} [TopologicalSpace A] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) A]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ A] [TopologicalSpace B]
  [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) B] [IsManifold (J₀.prod (𝓡∂ 1)) ∞ B]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) Y]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ Y]
  {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) N]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ N]
  {G₀ : CollarGluing J₀ Y₀ A B} {G : CollarGluing (J₀.prod (𝓡∂ 1)) Y M N}
  (D : FaceData G₀ G) [CompactSpace Y₀] [CompactSpace A] [CompactSpace B]
  {oC : ManifoldOrientation (J₀.prod (𝓡∂ 1)) (Y₀ × EuclideanHalfSpace 1)}
  {oA : ManifoldOrientation (J₀.prod (𝓡∂ 1)) A} {oB : ManifoldOrientation (J₀.prod (𝓡∂ 1)) B}
  {hc₁ : IsOrientationPreserving oC oA G₀.collar₁}
  {hc₂ : IsOrientationReversing oC oB G₀.collar₂}
  {oM : ManifoldOrientation ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) M}
  {oN : ManifoldOrientation ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) N}
  {oT : ManifoldOrientation ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) G.Space}

/-- The collar of the glued face preserves orientations if the two collars and the inclusions of
the two manifolds do. -/
theorem isOrientationPreserving_collar
    (hA : IsOrientationPreserving (oA.prod (ManifoldOrientation.halfSpace 1)) oM D.face₁)
    (hB : IsOrientationPreserving (oB.prod (ManifoldOrientation.halfSpace 1)) oN D.face₂)
    (hM : ∀ w ∈ G.away₁, PreservesOrientationAt oM oT G.inl w)
    (hN : ∀ w ∈ G.away₂, PreservesOrientationAt oN oT G.inr w) :
    IsOrientationPreserving ((G₀.orientation hc₁ hc₂).prod (ManifoldOrientation.halfSpace 1)) oT
      D.collar := by
  have hF := D.isLocalDiffeomorph_collar
  have hκ := isLocalDiffeomorph_shrinkCoord D.width_pos
  have hκo := isOrientationPreserving_shrinkCoord D.width_pos
  have hs : Dense (G₀.inl '' G₀.away₁ ∪ G₀.inr '' G₀.away₂) := fun z ↦ by
    rcases G₀.exists_away_or_zero z with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩
    · exact subset_closure (.inl ⟨w, hw, rfl⟩)
    · exact subset_closure (.inr ⟨w, hw, rfl⟩)
    · exact closure_mono subset_union_left (G₀.mem_closure_inl_away y)
  refine isOrientationPreserving_of_dense
    (s := (G₀.inl '' G₀.away₁ ∪ G₀.inr '' G₀.away₂) ×ˢ univ) (hs.prod dense_univ)
    (hF.contMDiff.of_le (by simp)) (fun z ↦ bijective_differential (hF z) (by simp)) ?_
  rintro ⟨-, s⟩ ⟨⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, -⟩
  · have hd := ((G₀.isLocalDiffeomorphAt_inl ha).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph s)).mdifferentiableAt (by simp)
    refine PreservesOrientationAt.of_comp_right (f := Prod.map G₀.inl id) (g := D.collar)
      (x := (a, s)) (o := oA.prod (ManifoldOrientation.halfSpace 1))
      ((G₀.preservesOrientationAt_inl ha).prodMap (preservesOrientationAt_id s)
        ((G₀.isLocalDiffeomorphAt_inl ha).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ?_ ((hF _).mdifferentiableAt (by simp)) hd
    have hκd : MDifferentiableAt ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
        (Prod.map id (shrinkCoord D.width)) (a, s) :=
      MDifferentiableAt.prodMap (f := id) (g := shrinkCoord D.width)
        mdifferentiableAt_id ((hκ s).mdifferentiableAt (by simp))
    have hfd : MDifferentiableAt ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
        D.face₁ (Prod.map id (shrinkCoord D.width) (a, s)) :=
      (D.isLocalDiffeomorph_face₁ _).mdifferentiableAt (by simp)
    exact PreservesOrientationAt.comp (f := D.face₁ ∘ Prod.map id (shrinkCoord D.width))
      (g := G.inl) (hM _ (D.face₁_mem_away ha s))
      (PreservesOrientationAt.comp (f := Prod.map id (shrinkCoord D.width)) (g := D.face₁)
        (hA (Prod.map id (shrinkCoord D.width) (a, s)))
        ((preservesOrientationAt_id a).prodMap (hκo s) mdifferentiableAt_id
          ((hκ s).mdifferentiableAt (by simp))) hfd hκd)
      ((G.isLocalDiffeomorphAt_inl (D.face₁_mem_away ha s)).mdifferentiableAt (by simp))
      (hfd.comp _ hκd)
  · have hd := ((G₀.isLocalDiffeomorphAt_inr hb).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph s)).mdifferentiableAt (by simp)
    refine PreservesOrientationAt.of_comp_right (f := Prod.map G₀.inr id) (g := D.collar)
      (x := (b, s)) (o := oB.prod (ManifoldOrientation.halfSpace 1))
      ((G₀.preservesOrientationAt_inr hb).prodMap (preservesOrientationAt_id s)
        ((G₀.isLocalDiffeomorphAt_inr hb).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ?_ ((hF _).mdifferentiableAt (by simp)) hd
    have hκd : MDifferentiableAt ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
        (Prod.map id (shrinkCoord D.width)) (b, s) :=
      MDifferentiableAt.prodMap (f := id) (g := shrinkCoord D.width)
        mdifferentiableAt_id ((hκ s).mdifferentiableAt (by simp))
    have hfd : MDifferentiableAt ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
        D.face₂ (Prod.map id (shrinkCoord D.width) (b, s)) :=
      (D.isLocalDiffeomorph_face₂ _).mdifferentiableAt (by simp)
    exact PreservesOrientationAt.comp (f := D.face₂ ∘ Prod.map id (shrinkCoord D.width))
      (g := G.inr) (hN _ (D.face₂_mem_away hb s))
      (PreservesOrientationAt.comp (f := Prod.map id (shrinkCoord D.width)) (g := D.face₂)
        (hB (Prod.map id (shrinkCoord D.width) (b, s)))
        ((preservesOrientationAt_id b).prodMap (hκo s) mdifferentiableAt_id
          ((hκ s).mdifferentiableAt (by simp))) hfd hκd)
      ((G.isLocalDiffeomorphAt_inr (D.face₂_mem_away hb s)).mdifferentiableAt (by simp))
      (hfd.comp _ hκd)

end CollarGluing.FaceData

end Manifold

end Canon
