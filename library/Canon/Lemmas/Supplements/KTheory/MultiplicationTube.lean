/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TubeProductIff
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SpinorTube

/-!
# The tube of the multiplication

The Pontryagin product of two classes is the image of their exterior product along one tube, the
open embedding that factors the multiplication of the group.

## Main definitions

* `Supplements.multiplicationTube`: the tube.

## Main results

* `Supplements.isTubeImage_of_pushOpen`: push-forwards and Thom homomorphisms give images.
* `Supplements.isTubeImage_of_isTubeProduct`: products of classes are images along the tube.
-/

noncomputable section

open Topology KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
  FurtherNotions.SurfaceComponents FurtherNotions.PontryaginProduct

namespace Supplements

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  SemigroupAction.toSMul MulAction.toSemigroupAction

section split

variable {G X Y Z V W H P : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]

/-- The frames of a pull-back to a product with a space are frames of the pull-back times points of
the space. -/
theorem isBundleMap_splitFrames (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X) :
    IsBundleMap (τ.pullback (compFst (V := V) f)) ((τ.pullback f).prodSpace V) id
      fun q => (⟨(q.1.1.1, q.1.2), q.2⟩, q.1.1.2) where
  continuous_map := (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- The frames of a pull-back to a product with two spaces are frames of the pull-back times pairs
of points. -/
theorem isBundleMap_splitFrames₂ (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G Y X) :
    IsBundleMap (τ.pullback (compFst (V := W) (compFst (V := V) f)))
      ((τ.pullback f).prodSpace (V × W)) (Homeomorph.prodAssoc Y V W)
      fun q => (⟨(q.1.1.1.1, q.1.2), q.2⟩, (q.1.1.1.2, q.1.1.2)) where
  continuous_map := (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- **A push-forward and two Thom homomorphisms** give an image along the tube with the sum of the
two representations. -/
theorem isTubeImage_of_pushOpen [IsTopologicalGroup G] [CompactSpace G] [T2Space Y] [T2Space Z]
    {M N : Type} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M] [T2Space M] [MulAction G M]
    [ContinuousSMul G M] [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [T2Space N]
    [MulAction G N] [ContinuousSMul G N] {q : M → ℝ} {r : N → ℝ} {S : SpinorModule G M q}
    {T : SpinorModule G N r} {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G Y X}
    {b : EquivariantMap G Z X} {j : EquivariantMap G (Y × M) ((Z × M) × N)}
    {hX : ∀ q, (compFst (V := N) (compFst (V := M) b)).1 (j.1 q) = (compFst (V := M) f).1 q}
    {hj : IsOpenEmbedding j.1}
    {j' : EquivariantMap G (Y × M) (Z × (M × N))} (hj' : IsOpenEmbedding j'.1)
    (hjj : ∀ q, j'.1 q = ((j.1 q).1.1, ((j.1 q).1.2, (j.1 q).2)))
    {x : equivariantK0 (τ.pullback f).action} {y : equivariantK0 (τ.pullback b).action} {xM yM z}
    (hx : τ.IsThomImage f S x xM) (hy : τ.IsThomImage b S y yM)
    (hz : τ.IsThomImage (compFst (V := M) b) T yM z)
    (h : τ.pushOpen (compFst (V := M) f) (compFst (V := N) (compFst (V := M) b)) j hX hj xM = z)
    {t : ScalarK G (M × N)}
    (ht : (trivialPairing G M N).IsProduct S.thomClass T.thomClass t) :
    IsTubeImage (τ.pullback f) (τ.pullback b) hj' S.thomClass t x y := by
  have h₁ := isBundleMap_splitFrames (V := M) τ f
  have h₂ := isBundleMap_splitFrames (V := M) τ b
  have h₃ := isBundleMap_splitFrames₂ (V := M) (W := N) τ b
  have hx' := hx.push (μ' := (τ.pullback f).prodPairing M) (τ.pullback f).isBundleMap_id
    (trivialTwisting G M ℂ).isBundleMap_id h₁ IsOpenEmbedding.id IsOpenEmbedding.id
    IsOpenEmbedding.id rfl rfl (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  have hy' := hy.push (μ' := (τ.pullback b).prodPairing M) (τ.pullback b).isBundleMap_id
    (trivialTwisting G M ℂ).isBundleMap_id h₂ IsOpenEmbedding.id IsOpenEmbedding.id
    IsOpenEmbedding.id rfl rfl (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  have hz' := hz.push (μ' := Pairing.stages M N (τ.pullback b)) h₂
    (trivialTwisting G N ℂ).isBundleMap_id h₃ IsOpenEmbedding.id IsOpenEmbedding.id
    (Homeomorph.prodAssoc Z M N).isOpenEmbedding rfl rfl (fun _ _ => rfl)
    EquivariantMap.isHomeomorph_prodAssoc fun _ => rfl
  rw [push_id, push_id] at hx' hy'
  rw [push_id] at hz'
  have h₄ := τ.isBundleMap_frameMap (compFst (V := M) f) (compFst (V := N) (compFst (V := M) b))
    j hX
  have he : (Homeomorph.prodAssoc Z M N ∘ j.1) ∘ id = j'.1 := funext fun q => (hjj q).symm
  have hF := (h₃.comp h₄).comp (τ.isBundleMap_sliceFrame f (V := M))
  rw [he] at hF
  refine ⟨_, hF, _, hx', ?_⟩
  have hp := hy'.assoc (ν := Pairing.stages M N (τ.pullback b)) (μ' := trivialPairing G M N)
    (ν' := (τ.pullback b).prodPairing (M × N))
    ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun T => (congrArg (algebraMap ℂ (H →L[ℂ] H))
      (AlgHom.commutes scalarOf (scalarOf T))).symm⟩ IsHomeomorph.id ht hz'
  rw [← h, pushOpen_eq_push, h₃.push_push _ h₄ hj] at hp
  rw [hF.push_push hj' h₁ IsOpenEmbedding.id]
  convert hp using 1
  exact IsBundleMap.push_congr _ _ _ _ (fun _ => rfl) _

end split

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- The tube of the multiplication, with the matrices and the Lie algebra as one representation. -/
def multiplicationTube (δ : ℝ) : EquivariantMap G (PairSpace G d × MatrixConj G)
    (Suspended G (Conjugation G) d × (MatrixConj G × ThomSpace G d)) :=
  ⟨⟨fun q => (((mulTube δ).1 q).1.1, (((mulTube δ).1 q).1.2, ((mulTube δ).1 q).2)), by fun_prop⟩,
    fun g q => by
      have h := (mulTube (G := G) (d := d) δ).2 g q
      exact Prod.ext (congrArg (fun w => w.1.1) h)
        (Prod.ext (congrArg (fun w => w.1.2) h) (congrArg (fun w => w.2) h))⟩

/-- The tube is an open embedding if `mulTube` is one. -/
theorem isOpenEmbedding_multiplicationTube {δ : ℝ}
    (hδ : IsOpenEmbedding (mulTube (G := G) (d := d) δ).1) :
    IsOpenEmbedding (multiplicationTube (G := G) (d := d) δ).1 :=
  (Homeomorph.prodAssoc _ _ _).isOpenEmbedding.comp hδ

variable [CompactSpace G] {H P : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d} {a b y : τ.TwistedKDegree d}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **Products of classes through a tube** are images of exterior products along the tube of the
multiplication. -/
theorem isTubeImage_of_isTubeProduct {δ : ℝ} (hδ : 0 < δ)
    (hδ' : IsOpenEmbedding (mulTube (G := G) (d := d) δ).1)
    {t : ScalarK G (MatrixConj G × ThomSpace G d)}
    (ht : (trivialPairing G (MatrixConj G) (ThomSpace G d)).IsProduct S.matrices.thomClass
      S.lie.thomClass t) (h : IsTubeProduct τ μ S a b y)
    {ab : equivariantK0 (τ.pullback (pairMul d)).action}
    (hab : (suspendedSquare μ d).IsProduct a.1 b.1 ab) :
    IsTubeImage (τ.pullback (pairMul d)) (τ.suspension d) (isOpenEmbedding_multiplicationTube hδ')
      S.matrices.thomClass t ab y.1 := by
  obtain ⟨π, j, hj, hjX, ab', abB, yB, z, hπ₁, hπ₂, hf, hab', habB, hyB, hz, hpush⟩ := h
  obtain rfl := hab'.unique hab
  exact isTubeImage_of_pushOpen (isOpenEmbedding_multiplicationTube hδ') (fun _ => rfl) habB hyB hz
    ((pushOpen_eq_of_witness (τ := τ) lieProjection_out lieProjection_smul hπ₁ hπ₂ hδ' hj
      (targetMap_mulTube δ) hjX (exists_scale_mulTube hδ) hf habB.augmentation_product).trans hpush)
    ht

end Supplements
