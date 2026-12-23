/-
The map of a band and morphisms of the colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandMap
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeColours

/-!
# The map of a band is natural in the colours

The map of a band commutes with the operators of the cylinder.  It commutes with the maps of
morphisms of the colours of the discs when the morphisms at the two joined discs carry the first
pairing to the second; for identities off the joined discs this is dinaturality in their colours.

## Main definitions

* `TuraevViro.Excision.colourHom`: morphisms of colours on all 2-cells.

## Main results

* `TuraevViro.Excision.IsBandGluing.bandMap_comp_projector`: the band and the cylinders.
* `TuraevViro.Excision.IsBandGluing.colourMap_comp_bandMap`: **naturality of the band.**
-/

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex
open StringNet (DiscHom discWord discWordMap boundaryWord discLabelIncl contractLeg
  extendedStateSpaceMap extendedStateSpaceMap_discLabelIncl discWordMapTensor)
open ShortProofs.TuraevViroExtended
open scoped TensorProduct

/-- The action of morphisms of colours at equal colours. -/
theorem discWordMap_congr {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {y₁ y₁' y₂ y₂' : Option (Center C)} (e : y₁ = y₂) (e' : y₁' = y₂') (h₁ : DiscHom y₁ y₁')
    (h₂ : DiscHom y₂ y₂') (hh : HEq h₁ h₂) {W W' : C} (hW : W = W') {X : C}
    (ψ : X ⟶ discWord y₂ W') :
    (ψ ≫ discWordMap h₂ W') ≫ eqToHom (by rw [e', hW]) =
      (ψ ≫ eqToHom (by rw [e, hW])) ≫ discWordMap h₁ W := by
  subst e e' hW
  cases hh
  simp

/-- Without colours a morphism of colours acts as the identity. -/
theorem eq_comp_discWordMap_of_none {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {y y' : Option (Center C)} (e : y = none) (e' : y' = none) (h : DiscHom y y') (W : C) {X : C}
    (φ : X ⟶ discWord y' W) (ψ : X ⟶ discWord y W)
    (hh : φ ≫ eqToHom (congrArg (discWord · W) e') = ψ ≫ eqToHom (congrArg (discWord · W) e)) :
    φ = ψ ≫ discWordMap h W := by
  subst e e'
  simp only [eqToHom_refl, Category.comp_id] at hh
  rw [hh]
  exact (Category.comp_id _).symm

variable {n₀ n : ℕ} {ι₀ ι α J : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {word : J → List α} {L : List α}
  {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀}
  {j : ι → ι₀} {emb : α → K.Dart} {cell : J → K.OrdTriangle}
  {ιD : K₀.Dart ⊕ Bool → K.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}

section Hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Y₀ Y₁ : ι₀ → Center C}

/-- Morphisms of the colours of the discs as morphisms of the colours of all 2-cells. -/
def colourHom (U : DiscClosure K₀ P₀ v₀) (g : ∀ d, Y₀ d ⟶ Y₁ d) :
    ∀ f, DiscHom (U.colours Y₀ f) (U.colours Y₁ f)
  | .inl _ => PUnit.unit
  | .inr d => g d

/-- A morphism of colours under other names is the same morphism. -/
theorem discHomCast_heq {x x' y y' : Option (Center C)} (e : x = y) (e' : x' = y')
    (h : DiscHom y y') : HEq (discHomCast e e' h) h := by
  subst e e'
  rfl

/-- A 2-cell kept has the morphism it had. -/
theorem IsBandGluing.colourHom_keep (hT : IsBandGluing Pl U T a b j emb cell ιD keep em)
    (g : ∀ d, Y₀ d ⟶ Y₁ d) (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b})
    (hf : f ≠ ⟨Sum.inr a, hT.ne⟩) :
    HEq (tubeDiscHom (f := Sum.inr a) (colourHom U g) f)
      (colourHom T (fun c => g (j c)) (keep f)) := by
  have hfa : f.1 ≠ Sum.inr a := fun he => hf (Subtype.ext he)
  rw [tubeDiscHom, dif_neg hfa]
  refine (discHomCast_heq _ _ _).trans ?_
  obtain ⟨f | d, hd⟩ := f
  · obtain ⟨t', ht'⟩ := hT.keep_triangle f
    rw [ht']
    rfl
  · rcases hT.disc_cases d with rfl | rfl | ⟨c, rfl⟩
    · exact absurd rfl hfa
    · exact absurd rfl hd
    · rw [hT.keep_disc c]
      rfl

end Hom

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The map of morphisms of colours as a map of state spaces. -/
theorem colourMap_eq (U : DiscClosure K₀ P₀ v₀) {Y₀ Y₁ : ι₀ → Center C}
    (g : ∀ d, Y₀ d ⟶ Y₁ d) :
    U.colourMap k g = extendedStateSpaceMap k U.toMap U.orientation U.base (colourHom U g) := by
  unfold DiscClosure.colourMap extendedStateSpaceMap
  congr! 4 with l

variable {Y₀ Y₁ : ι₀ → Center C} (g : ∀ d, Y₀ d ⟶ Y₁ d)
  {π : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C)} {π' : Y₁ b ⊗ Y₁ a ⟶ 𝟙_ (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsAlgClosed k] [IsSpherical C] in
open Classical in
/-- **The tube is natural in the colours** when the morphisms carry one pairing to the other. -/
theorem tubeInsertion_comp_colourMap (hab : (Sum.inr a : K₀.OrdTriangle ⊕ ι₀) ≠ Sum.inr b)
    (hπ : ((g b).f ⊗ₘ (g a).f) ≫ π'.f = π.f) :
    tubeInsertion k U.orientation hab (U.colours Y₁) rfl rfl π' r.1 ∘ₗ U.colourMap k g =
      extendedStateSpaceMap k (tubeMap U.toMap U.base hab)
          (tubeOrientation U.base U.orientation hab) (tubeBase U.toMap U.base hab)
          (tubeDiscHom (f := Sum.inr a) (colourHom U g)) ∘ₗ
        tubeInsertion k U.orientation hab (U.colours Y₀) rfl rfl π r.1 := by
  rw [colourMap_eq]
  exact tubeInsertion_comp_extendedStateSpaceMap k U.orientation hab (colourHom U g) rfl rfl rfl
    rfl (g a) (g b) rfl rfl π π' hπ r.1

namespace IsBandGluing

variable (hT : IsBandGluing Pl U T a b j emb cell ιD keep em) (hs : Pl.spokes ≠ [])

/-- The merging of the band on pure tensors. -/
theorem mergeEquiv_tprod (Y₀ : ι₀ → Center C) (m : K.OrdEdge → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ cellWord T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) m f) :
    hT.mergeEquiv k hs Y₀ r
        (discLabelIncl k T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) m
          (PiTensorProduct.tprod k ψ)) =
      (Pl.spokes.map fun p => r.1 (m (T.toMap.edge (emb p.1)))).prod •
        discLabelIncl k (tubeMap U.toMap U.base hT.ne)
          (tubeOrientation U.base U.orientation hT.ne) (tubeBase U.toMap U.base hT.ne)
          (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) (fun e => m (em e))
          (PiTensorProduct.tprod k (MergePlan.mergedVertices hT.orientation_eq hT.isBand
            hT.isMerged (T.colours (Y₀ ∘ j)) (if_pos rfl) (hT.colours_keep Y₀)
            (fun e => (m e).out) ψ)) :=
  (MergePlan.exists_mergeEquiv k r (base := T.base) (Y := T.colours (Y₀ ∘ j))
    (base' := tubeBase U.toMap U.base hT.ne)
    (o' := tubeOrientation U.base U.orientation hT.ne)
    (Y' := tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) hT.isBand hs hT.isMerged
    hT.orientation_eq (fun _ _ => rfl) (if_pos rfl) (hT.colours_keep Y₀)).choose_spec.2 m ψ

/-- The tube is the merging of the map of the band. -/
theorem mergeEquiv_bandMap (Y₀ : ι₀ → Center C) (π : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C))
    (x : U.space k Y₀) : hT.mergeEquiv k hs Y₀ r (hT.bandMap k hs Y₀ r π x) =
      tubeInsertion k U.orientation hT.ne (U.colours Y₀) rfl rfl π r.1 x :=
  LinearEquiv.apply_symm_apply _ _

/-- **The band commutes with the operators of the cylinder.** -/
theorem bandMap_comp_projector (Y₀ : ι₀ → Center C) (π : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C)) :
    T.projector k (Y₀ ∘ j) r ∘ₗ hT.bandMap k hs Y₀ r π =
      hT.bandMap k hs Y₀ r π ∘ₗ U.projector k Y₀ r := by
  have : Finite K₀.OrdEdge := Subtype.finite
  refine LinearMap.ext fun x => (hT.mergeEquiv k hs Y₀ r).injective ?_
  refine (LinearMap.congr_fun (hT.mergeEquiv_comp_cylinderOperator k hs Y₀ r) _).trans ?_
  refine (congrArg (cylinderOperator k (tubeMap U.toMap U.base hT.ne)
    (tubeOrientation U.base U.orientation hT.ne) (tubeBase U.toMap U.base hT.ne)
    (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀)) r)
    (hT.mergeEquiv_bandMap k r hs Y₀ π x)).trans ?_
  refine (LinearMap.congr_fun (cylinderOperator_comp_tubeInsertion k U.orientation hT.ne
    (U.colours Y₀) rfl rfl π r) x).trans ?_
  exact (hT.mergeEquiv_bandMap k r hs Y₀ π _).symm

open Classical in
/-- The merging of the band is natural in the colours. -/
theorem mergeEquiv_comp_colourMap :
    (hT.mergeEquiv k hs Y₁ r).toLinearMap ∘ₗ T.colourMap k (fun c => g (j c)) =
      extendedStateSpaceMap k (tubeMap U.toMap U.base hT.ne)
          (tubeOrientation U.base U.orientation hT.ne) (tubeBase U.toMap U.base hT.ne)
          (tubeDiscHom (f := Sum.inr a) (colourHom U g)) ∘ₗ
        (hT.mergeEquiv k hs Y₀ r).toLinearMap := by
  rw [colourMap_eq]
  refine StringNet.discLabelIncl_hom_ext k T.toMap T.orientation T.base _ fun m y => ?_
  induction y using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | smul_tprod s ψ =>
  simp only [map_smul]
  refine congrArg (s • ·) ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [extendedStateSpaceMap_discLabelIncl, discWordMapTensor, PiTensorProduct.map_tprod]
  refine (hT.mergeEquiv_tprod k r hs Y₁ m _).trans ?_
  refine Eq.trans ?_ (congrArg _ (hT.mergeEquiv_tprod k r hs Y₀ m ψ)).symm
  rw [map_smul, extendedStateSpaceMap_discLabelIncl, discWordMapTensor, PiTensorProduct.map_tprod]
  refine congrArg (_ • ·) (congrArg _ (congrArg _ (funext fun f => ?_)))
  rw [Linear.rightComp_apply]
  by_cases hf : f = ⟨Sum.inr a, hT.ne⟩
  · subst hf
    simp only [MergePlan.mergedVertices, dif_pos]
    refine eq_comp_discWordMap_of_none (tubeColours_of_eq (U.colours Y₀) rfl)
      (tubeColours_of_eq (U.colours Y₁) rfl) _ _ _ _ ?_
    rw [Category.assoc, eqToHom_trans, Category.assoc, eqToHom_trans]
    refine congrArg₂ (· ≫ ·) ?_ rfl
    refine congrArg (Pl.vertex _ _) (funext fun i => ?_)
    simp only [MergePlan.bandVertices]
    refine congrArg (· ≫ _) ?_
    exact Category.comp_id _
  · simp only [MergePlan.mergedVertices, dif_neg hf]
    exact discWordMap_congr (hT.colours_keep Y₀ f hf) (hT.colours_keep Y₁ f hf) _ _
      (hT.colourHom_keep g f hf) (hT.isMerged.word_kept hT.orientation_eq _ hf).symm _

open Classical in
/-- **The band is natural in the colours** when the morphisms carry one pairing to the other. -/
theorem colourMap_comp_bandMap (hπ : ((g b).f ⊗ₘ (g a).f) ≫ π'.f = π.f) :
    T.colourMap k (fun c => g (j c)) ∘ₗ hT.bandMap k hs Y₀ r π =
      hT.bandMap k hs Y₁ r π' ∘ₗ U.colourMap k g := by
  refine LinearMap.ext fun x => (hT.mergeEquiv k hs Y₁ r).injective ?_
  refine (LinearMap.congr_fun (hT.mergeEquiv_comp_colourMap k g r hs) _).trans ?_
  refine (congrArg (extendedStateSpaceMap k (tubeMap U.toMap U.base hT.ne)
    (tubeOrientation U.base U.orientation hT.ne) (tubeBase U.toMap U.base hT.ne)
    (tubeDiscHom (f := Sum.inr a) (colourHom U g)))
    (hT.mergeEquiv_bandMap k r hs Y₀ π x)).trans ?_
  refine (LinearMap.congr_fun (tubeInsertion_comp_colourMap k g r hT.ne hπ) x).symm.trans ?_
  exact (hT.mergeEquiv_bandMap k r hs Y₁ π' _).symm

end IsBandGluing

end TuraevViro.Excision
