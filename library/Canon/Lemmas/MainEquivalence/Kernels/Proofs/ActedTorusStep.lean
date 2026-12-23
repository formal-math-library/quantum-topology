import Canon.Lemmas.MainEquivalence.DegreeParts.EquivariantArrows
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.Multiples
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedSheaves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelPush
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UniversalTorusStep
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.TwistedDetection
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.SupportedGenerators

/-!
# The torus step for sheaves with actions

Groups act on sheaves `M i` and on their direct images `R i` to products with a perfect stack `A`.
If the `R i` have universal arrows to products with a kernel, then the direct image of the sum of
the invariants of the targets receives jointly universal invariant arrows from the `M i`.

## Main results

* `SatakeTheory.MainEquivalence.isIso_nsmul_id_sheafColours`: multiples of identities.
* `SatakeTheory.MainEquivalence.exists_isUniversalInvariant_torusStep`: the torus step.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open Limits (HasBinaryBiproducts HasColimitsOfShape PreservesColimitsOfShape)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Non-zero multiples of the identity** of a sheaf are invertible. -/
theorem isIso_nsmul_id_sheafColours {Y : Prestack k} [Preadditive (sheafColours Y)] {n : ℕ}
    (hn : n ≠ 0) (M : sheafColours Y) : IsIso (n • 𝟙 M) := by
  have : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  let hF : (toSheafColours Y).FullyFaithful := .ofFullyFaithful _
  let p : Preadditive (qcohHo.obj (Opposite.op Y)) := .ofFullyFaithful hF
  have : (toSheafColours Y).Additive := hF.additive_ofFullyFaithful
  have h : IsIso (n • 𝟙 ((toSheafColours Y).objPreimage M)) := @isIso_nsmul_id k _ _ Y p n hn _
  have : IsIso (n • 𝟙 ((toSheafColours Y).obj ((toSheafColours Y).objPreimage M))) := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul]
    infer_instance
  let e := (toSheafColours Y).objObjPreimageIso M
  rw [show n • 𝟙 M = e.inv ≫ (n • 𝟙 _) ≫ e.hom by simp]
  infer_instance

variable {A L T V : Prestack k} {q : V ⟶ T} {K : sheafColours (prod L V)}

section Move

variable {W : Prestack k} {f : W ⟶ V}

variable (f) in
/-- Direct images along two perfect stacks change base. -/
theorem IsDirectImage.pullImage_snd_snd (hA : IsPerfectArtinStack A) (hL : IsPerfectArtinStack L)
    {P : sheafColours V} {S : sheafColours (prod A (prod L V))}
    {ε : (colourPullback (prod.snd A (prod L V) ≫ prod.snd L V)).obj P ⟶ S}
    (hε : IsDirectImage _ ε) : IsDirectImage (prod.snd A (prod L W) ≫ prod.snd L W)
      (MainEquivalence.pullImage (map_map_snd_snd f) ε) := by
  obtain ⟨R, b, hb⟩ := exists_isDirectImage hA (prod L V) S
  obtain ⟨a, ha, rfl⟩ := hb.exists_eq_comp hε
  have h := map_comp_pullImage (prod.map_snd (𝟙 A) (prod.map (𝟙 L) f)) (prod.map_snd (𝟙 L) f)
    (map_map_snd_snd f) a b (𝟙 _)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.id_comp] at h
  rw [h]
  exact (ha.pullImage hL f).comp (hb.pullImage hA (prod.map (𝟙 L) f))

/-- The torus step respects the actions on the targets of universal arrows. -/
theorem ActedSheaf.move_eq_map {H : Type*} [Group H] {s : H → (W ⟶ W)}
    {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} (hf : ∀ σ, s σ ≫ f = f) (M : ActedSheaf hs)
    (R : ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ))
    {a : (colourPullback (prod.snd A W)).obj M.obj ⟶ R.obj}
    (ha : ∀ σ, (colourPullback (prod.snd A W)).map (M.move σ).hom ≫
      pullImage (prod.map_snd (𝟙 A) (s σ)) a = a ≫ (R.move σ).hom)
    {Θ : sheafColours (prod A (prod L T)) ⥤ sheafColours V}
    (ε : Θ ⋙ colourPullback (prod.snd A (prod L V) ≫ prod.snd L V) ⟶ kernelTensorOver q K A)
    {G : sheafColours (prod A (prod L T))}
    {w : (colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R.obj ⟶
      (kernelTensorOver q K A ⋙ colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).obj G}
    (hw : (kernelTensorOver q K A ⋙
      colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f))).IsUniversalArrowTo w)
    {t : M.obj ⟶ (colourPullback f).obj (Θ.obj G)} (ht : (colourPullback f).IsUniversalArrowTo t)
    (htw : (colourPullback (prod.snd A (prod L W) ≫ prod.snd L W)).map t ≫
        pullImage (map_map_snd_snd f) (ε.app G) =
      restrictImage (u := prod.map (𝟙 A) (prod.snd L W)) (p := prod.snd A W)
        (p' := prod.snd A (prod L W) ≫ prod.snd L W) (prod.map_snd _ _) a ≫ w)
    (hε : IsDirectImage (prod.snd A (prod L W) ≫ prod.snd L W)
      (pullImage (map_map_snd_snd f) (ε.app G))) (σ : H) :
    (M.onArrows fun σ => colourPullback_of_comp (hf σ)).move ht σ =
      Θ.map ((onKernelArrows hs q K R hf).move hw σ) := by
  let S (σ) := prod.map (𝟙 A) (prod.map (𝟙 L) (s σ))
  have hv (σ) : colourPullback (prod.map (𝟙 A) (s σ)) ⋙ colourPullback (prod.map (𝟙 A)
      (prod.snd L W)) = colourPullback (prod.map (𝟙 A) (prod.snd L W)) ⋙ colourPullback (S σ) :=
    (colourPullback_of_comp ((prodMap_of_comp A (prod.map_snd _ _)).trans
      (prodMap_of_comp A rfl).symm).symm).trans (colourPullback_comp rfl)
  have hp (σ) : colourPullback (s σ) ⋙ colourPullback (prod.snd A (prod L W) ≫ prod.snd L W) =
      colourPullback (prod.snd A (prod L W) ≫ prod.snd L W) ⋙ colourPullback (S σ) :=
    (colourPullback_of_comp (map_map_snd_snd (s σ)).symm).trans (colourPullback_comp rfl)
  have hu (σ) : colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f)) ⋙ colourPullback (S σ) =
      colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f)) :=
    colourPullback_of_comp (prodMap_of_comp A (prodMap_of_comp L (hf σ)))
  have key := fun {e} => ActedObject.move_eq_map (hQ := fun σ τ => colourPullback_of_comp
      (prodMap_of_comp A (prodMap_of_comp L (hs σ τ)))) M R (colourPullback_of_comp
        (prod.map_snd _ _)) hv hp ha (fun σ => colourPullback_of_comp (hf σ)) hu ε
    ((colourPullback_of_comp (map_map_snd_snd f).symm).trans (colourPullback_comp rfl)) hw ht
    (e₁ := e) (e₂ := (colourPullback_obj_eq (map_map_snd_snd f) _).symm)
  exact key htw (hε M.obj).1 (fun σ => congrArg (kernelTensorOver q K A ⋙ ·) (hu σ)) σ

end Move

variable {I : Type} {H : I → Type u} [∀ i, Group (H i)] [∀ i, Finite (H i)] {W : I → Prestack k}
  {s : ∀ i, H i → (W i ⟶ W i)} (hs : ∀ i σ τ, s i σ ≫ s i τ = s i (σ * τ)) {f : ∀ i, W i ⟶ V}
  (hf : ∀ i σ, s i σ ≫ f i = f i)

/-- **The torus step for sheaves with actions**: jointly universal invariant arrows from `M i` to
the direct image along `A × L` of a sum of invariants times a kernel. -/
theorem exists_isUniversalInvariant_torusStep (hA : IsPerfectArtinStack A)
    (hL : IsPerfectArtinStack L) (K' : sheafColours (prod L V)) [ExactPairing K' K]
    {Φ : sheafColours (prod L T) ⥤ sheafColours V} [Φ.IsEquivalence]
    (hΦ : HasTransform (prod.map (𝟙 L) q) (prod.snd L V) K Φ)
    (hfq : ∀ i, IsUniversallyLeftAdjointable (f i ≫ q)) (M : ∀ i, ActedSheaf (hs i))
    (R : ∀ i, ActedSheaf fun σ τ => prodMap_of_comp A (hs i σ τ))
    {a : ∀ i, (colourPullback (prod.snd A (W i))).obj (M i).obj ⟶ (R i).obj}
    (ha : ∀ i, IsDirectImage _ (a i))
    (has : ∀ i σ, (colourPullback (prod.snd A (W i))).map ((M i).move σ).hom ≫
      pullImage (prod.map_snd (𝟙 A) (s i σ)) (a i) = a i ≫ ((R i).move σ).hom)
    {G : I → sheafColours (prod A (prod L T))}
    {w : ∀ i, (colourPullback (prod.map (𝟙 A) (prod.snd L (W i)))).obj (R i).obj ⟶
      (kernelTensorOver q K A ⋙
        colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i)))).obj (G i)}
    (hw : ∀ i, (kernelTensorOver q K A ⋙
      colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i)))).IsUniversalArrowTo (w i))
    {𝓜 : sheafColours (prod A (prod L T))} {ω : ∀ i, G i ⟶ 𝓜}
    (hω : IsInvariantSum
      (fun i => (ActedSheaf.onKernelArrows (hs i) q K (R i) (hf i)).move (hw i)) ω)
    {P : sheafColours V} {ε : (colourPullback (prod.snd A (prod L V) ≫ prod.snd L V)).obj P ⟶
      (kernelTensorOver q K A).obj 𝓜} (hε : IsDirectImage _ ε) :
    ∃ t : ∀ i, (M i).obj ⟶ (colourPullback (f i)).obj P,
      IsUniversalInvariant (fun i => (M i).onArrows fun σ => colourPullback_of_comp (hf i σ)) t ∧
        ∀ i, (colourPullback (prod.snd A (prod L (W i)) ≫ prod.snd L (W i))).map (t i) ≫
            pullImage (map_map_snd_snd (f i)) ε =
          restrictImage (u := prod.map (𝟙 A) (prod.snd L (W i))) (p := prod.snd A (W i))
              (p' := prod.snd A (prod L (W i)) ≫ prod.snd L (W i)) (prod.map_snd _ _) (a i) ≫
            w i ≫ (kernelTensorOver q K A ⋙
              colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) (f i)))).map (ω i) := by
  obtain ⟨Θ, ⟨ε₀, hε₀⟩, hΘ⟩ := exists_kernelPush q K hA hL
  have hε' (N) : IsDirectImage (prod.snd A (prod L V) ≫ prod.snd L V) (ε₀.app N) := hε₀ N
  choose t ht htw using fun i =>
    isUniversalArrowTo_torusStep hA hL K' hΦ (hfq i) (ha i) (hw i) (hε' (G i))
  let c i := (M i).onArrows fun σ => colourPullback_of_comp (hf i σ)
  have hΘω : IsInvariantSum (fun i σ => (c i).move (ht i) σ) fun i => Θ.map (ω i) := by
    have := quasicategory_dgAlgebra k
    let hm := isCoCartesianFamily_moduleFamilyProj k
    let _ (Y : Prestack k) : Preadditive (sheafColours Y) := RankOne.preadditiveColours hm Y
    have (Y : Prestack k) := RankOne.hasZeroObjectColours hm Y
    have := CoarseFunctor.isIdempotentComplete_colours hm (prod A (prod L T))
    have := CoarseFunctor.hasCoproductsColours hm (prod A (prod L T))
    have (J : Type) : HasColimitsOfShape (Discrete J) (sheafColours (prod A (prod L T))) :=
      Limits.hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
    have : PreservesColimitsOfShape (Discrete I) Θ :=
      Limits.preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) _
    have : HasBinaryBiproducts (sheafColours (prod A (prod L T))) := .of_hasBinaryCoproducts
    have : Θ.Additive := additive_of_preservesCoproducts.{u}
    have h (i σ) : (c i).move (ht i) σ = _ := ActedSheaf.move_eq_map (hf i) (M i) (R i) (has i) ε₀
      (hw i) (ht i) (htw i) ((hε' (G i)).pullImage_snd_snd (f i) hA hL) σ
    simp only [h]
    exact hω.map (fun i => ArrowAction.move_mul _ _) (fun _ hn => isIso_nsmul_id_sheafColours hn) Θ
  obtain ⟨β, hβ⟩ := (hε (Θ.obj 𝓜)).2 (ε₀.app 𝓜)
  obtain ⟨γ, hγ⟩ := (hε' 𝓜 P).2 ε
  dsimp only at hβ hγ
  have : IsIso β := ⟨γ, (hε' 𝓜 _).1 (by simp [hβ, hγ]), (hε _).1 (by simp [hβ, hγ])⟩
  have h : IsInvariantSum (fun i σ => (c i).move (ht i) σ) fun i => Θ.map (ω i) ≫ β := by
    refine ⟨fun i σ => by rw [← Category.assoc, hΘω.1], fun X x hx => ?_⟩
    obtain ⟨φ, hφ, hφ'⟩ := hΘω.2 x hx
    exact ⟨inv β ≫ φ, fun i => by simp [hφ i], fun ψ hψ => (IsIso.eq_inv_comp β).2
      (hφ' _ fun i => (Category.assoc _ _ _).symm.trans (hψ i))⟩
  refine ⟨_, h.isUniversalInvariant c ht, fun i => ?_⟩
  have h' := map_map_comp_pullImage (map_map_snd_snd (f i)) (f := Θ.map (ω i) ≫ β)
    (a := ε₀.app (G i)) (a' := ε) (g := (kernelTensorOver q K A).map (ω i)) (by
      rw [Functor.map_comp, Category.assoc, hβ]
      exact ε₀.naturality (ω i))
  rw [Functor.map_comp, Category.assoc, h', ← Category.assoc, htw i, Category.assoc]
  rfl

end SatakeTheory.MainEquivalence

end
