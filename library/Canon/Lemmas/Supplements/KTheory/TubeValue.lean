/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Multiplication
import Canon.Lemmas.KTheory.PushForward.TubeIdentification
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubePush
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubeUnique

/-!
# Values of push-forwards along a tube

For the `K`-orientation of a tube, pull-back followed by push-forward takes a class to its image
along the tube, whichever identification of the twistings is used.  There is an identification as
soon as one class has an image.

## Main results

* `Supplements.pushPull_eq_of_isStableTubeImage`: the value.
* `Supplements.nonempty_identification_of_isStableTubeImage`: the identification.
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle FurtherNotions.SurfaceComponents Topology

namespace Supplements

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G L X Y Z X₀ Y₀ Z₀ V W H₁ H₂ K P₁ P₂ T₀ T₁ Q₂ Q₃ : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [CompactSpace L]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [MulAction L Z] [ContinuousSMul L Z]
  [TopologicalSpace X₀] [T2Space X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace Y₀] [T2Space Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [TopologicalSpace Z₀] [MulAction L Z₀] [ContinuousSMul L Z₀]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction G W]
  [ContinuousSMul G W]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P₁] [MulAction L P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace T₀] [MulAction L T₀] [TopologicalSpace T₁] [MulAction G T₁]
  [TopologicalSpace Q₂] [MulAction L Q₂] [TopologicalSpace Q₃] [MulAction G Q₃]
  {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q) (T : SpinorModule G W r)
  {f : EquivariantMap G X Y} {a b : ℕ} {φ : G →ₜ* L} (h : EquivariantMap G X (Along φ Z))
  {σ : CompactOperatorBundle L Z H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}
  {σ₁ : CompactOperatorBundle L Z₀ K T₀} {τ₁ : CompactOperatorBundle G X₀ K T₁}
  {A : CompactOperatorBundle L (WithTrivialAction L PUnit.{1}) K Q₂}
  {B : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₃}

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **Pull-back followed by push-forward** for the orientation of a tube takes a class to its image
along the tube, if this is so for multiples of the twistings and of the classes. -/
theorem pushPull_eq_of_isStableTubeImage {cX : EquivariantMap G (Suspended G Y b) X₀}
    (hX : IsHomeomorph cX.1) {cY : EquivariantMap G (Suspended G X a) Y₀} (hY : IsHomeomorph cY.1)
    {j : EquivariantMap G (Y₀ × V) (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, ((cX.symm hX).1 (j.1 (cY.1 (x, t), 0)).1).1 = f.1 x) {O : KOrientation f a b}
    (hO : O = .ofTube S T hX hY hj h₀)
    (θ : MoritaEquivalence (((σ.along φ).pullback h).pullback (O.normal.toBase a))
      (τ.pullback O.tubeToBase))
    {cZ : EquivariantMap L (Suspended L Z a) Z₀}
    (ρ : Pairing (σ.suspension a) A σ₁ (cZ.compMap EquivariantMap.fst))
    (ρ' : Pairing (τ.suspension b) B τ₁ (cX.compMap EquivariantMap.fst))
    {p : Q₂} (hp : ∀ g : L, g • p = p) {p' : Q₃} (hp' : ∀ g : G, g • p' = p')
    (hM : ∃ M : θ.left.Space →ₗ[ℂ] K →ₗ[ℂ] K,
      (∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ
        (Set.range fun q : θ.left.Space × K => M q.1 q.2)).topologicalClosure = ⊤)
    {M' : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM' : ∀ v v' w w', inner ℂ (M' v w) (M' v' w') = inner ℂ v v' * inner ℂ w w')
    (hd' : (Submodule.span ℂ (Set.range fun q : K × K => M' q.1 q.2)).topologicalClosure = ⊤)
    (hM₂ : ∃ M : θ.Fibre →ₗ[ℂ] K →ₗ[ℂ] K,
      (∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (Set.range fun q : θ.Fibre × K => M q.1 q.2)).topologicalClosure = ⊤)
    {e : EquivariantMap G Y₀ (Along φ Z₀)} (he : IsProperMap e.1)
    (hc : ∀ y, (e.1 (cY.1 y)).out = cZ.1 ((h.1 y.1).out, WithTrivialAction.mk y.2.out))
    {u u'} (hu : A.IsSplitRepresentationClass (1 : L →* Matrix (Fin 1) (Fin 1) ℂ) u)
    (hu' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u')
    (hα : ∀ {Q A' : Type} [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace A']
      [MulAction G A'] {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q}
      {α' : CompactOperatorBundle G Y₀ K A'},
      Pairing ((σ₁.along φ).pullback e) κ α' EquivariantMap.fst → IsRigid (α'.prodSpace V))
    {x : σ.TwistedKDegree a} {z} (hz : ρ.IsProduct x.1 u z)
    {w : τ.TwistedKDegree b} {y} (hy : ρ'.IsProduct w.1 u' y)
    (himage : IsStableTubeImage ((σ₁.along φ).pullback e) τ₁ hj S.thomClass T.thomClass
      ((σ₁.along φ).pullbackK0 e he (σ₁.alongK0 φ z)) y) :
    O.pushPull h θ x = w := by
  obtain ⟨M, hM, hd⟩ := hM
  obtain ⟨M₂, hM₂, hd₂⟩ := hM₂
  obtain ⟨E, hE, hE'⟩ := ρ'.exists_multiplication hX hu'
  have hy₁ := (hE' (O.pushPull h θ x) _).1 rfl
  have h₁ := isStableTubeImage_pushPull S T h hX hY hj h₀ hO θ ρ ρ' hp hp' hM hd hM' hd' hM₂ hd₂ he
    hc hu hu' x hz hy₁
  exact hE ((Subtype.ext (IsStableTubeImage.unique T hα h₁ himage)).trans
    ((hE' w ⟨y, hy.augmentation_product⟩).2 hy).symm)

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **The twistings of the source and the target of a tube can be identified** if some class has an
image along the tube, for multiples of the twistings. -/
theorem nonempty_identification_of_isStableTubeImage {cX : EquivariantMap G (Suspended G Y b) X₀}
    (hX : IsHomeomorph cX.1) {cY : EquivariantMap G (Suspended G X a) Y₀} (hY : IsHomeomorph cY.1)
    {j : EquivariantMap G (Y₀ × V) (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (h₀ : ∀ x t, ((cX.symm hX).1 (j.1 (cY.1 (x, t), 0)).1).1 = f.1 x) {O : KOrientation f a b}
    (hO : O = .ofTube S T hX hY hj h₀) {cZ : EquivariantMap L (Suspended L Z a) Z₀}
    (ρ : Pairing (σ.suspension a) A σ₁ (cZ.compMap EquivariantMap.fst))
    (ρ' : Pairing (τ.suspension b) B τ₁ (cX.compMap EquivariantMap.fst))
    {p : Q₂} (hp : ∀ g : L, g • p = p) {p' : Q₃} (hp' : ∀ g : G, g • p' = p')
    {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤)
    {e : EquivariantMap G Y₀ (Along φ Z₀)} (he : IsProperMap e.1)
    (hc : ∀ y, (e.1 (cY.1 y)).out = cZ.1 ((h.1 y.1).out, WithTrivialAction.mk y.2.out))
    {u u'} (hu : A.IsSplitRepresentationClass (1 : L →* Matrix (Fin 1) (Fin 1) ℂ) u)
    (hu' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u') {s : ScalarK G V}
    {t : ScalarK G W} {z y}
    (himage : IsStableTubeImage ((σ₁.along φ).pullback e) τ₁ hj s t z y) :
    Nonempty (O.Identification h σ τ) := by
  obtain ⟨Q₀, _, _, σ₀, c₀, A', _, _, α, μ, x', P', _, _, τ', μ', y', -, -, -, F, hF, -⟩ := himage
  let i : EquivariantMap G (Y₀ × V) X₀ := EquivariantMap.fst.compMap j
  have hE : IsBundleMap (α.prodSpace V) (τ'.pullback i) id fun q =>
      ⟨((α.prodSpace V).proj q, (F q).1), (congrArg Prod.fst (hF.proj_map q)).symm⟩ :=
    { continuous_map := ((α.prodSpace V).continuous_proj.prodMk
        (continuous_fst.comp hF.continuous_map)).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun q u => Subtype.ext (Prod.ext ((α.prodSpace V).proj_act q u)
        (congrArg Prod.fst (hF.map_act q u)))
      map_smul := fun g q => Subtype.ext (Prod.ext ((α.prodSpace V).proj_smul g q)
        (congrArg Prod.fst (hF.map_smul g q))) }
  exact KOrientation.nonempty_identification_of_tube S T h hX hY hj h₀ hO ρ ρ' hp hp' hM hd he hc hu
    hu' μ' μ (c₀ := i) (fun _ => rfl) ((α.prodPairing V).mapTarget hE fun _ => rfl)

end Supplements
