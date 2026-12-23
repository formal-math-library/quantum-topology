/-
Other coordinates of the tori of the ends of a piece.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing
import Canon.Lemmas.Manifold.CircleExp

/-!
# Reparametrised ends

Diffeomorphisms of the tori change the coordinates of the ends, not the piece: its homology and
its admissible classes are the same, and gluings are carried along.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.reparam`: the piece with the new coordinates.
* `SeibergWitten.TorsionSide.TorusGluing.reparam`: a gluing in the new coordinates.
-/

open scoped Manifold ContDiff
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The diffeomorphisms of the torus. -/
abbrev TorusDiffeomorph : Type :=
  Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus

/-- A diffeomorphism of the torus, times the line. -/
private def thickened (φ : TorusDiffeomorph) : C(Torus × ℝ, Torus × ℝ) :=
  ⟨Prod.map φ id, φ.continuous.prodMap continuous_id⟩

/-- The inverse of a change of coordinates which respects the product respects it. -/
theorem TorusDiffeomorph.symm_map_mul {φ : TorusDiffeomorph}
    (h : ∀ x y, φ (x * y) = φ x * φ y) (x y : Torus) :
    φ.symm (x * y) = φ.symm x * φ.symm y :=
  φ.injective (by simp [h])

namespace TorusManifold

variable (E : TorusManifold) (φ : Fin E.numEnds → TorusDiffeomorph)

private theorem range_comp_thickened (i : Fin E.numEnds) :
    range ((E.torusEnd i).comp (thickened (φ i))) = range (E.torusEnd i) := by
  show range (E.torusEnd i ∘ Prod.map (φ i) id) = _
  exact ((φ i).surjective.prodMap Function.surjective_id).range_comp _

private theorem image_comp_thickened (i : Fin E.numEnds) (S : Set ℝ) :
    (E.torusEnd i).comp (thickened (φ i)) '' {p | p.2 ∈ S} =
      E.torusEnd i '' {p | p.2 ∈ S} := by
  show (E.torusEnd i ∘ Prod.map (φ i) id) '' _ = _
  rw [image_comp]
  congr 1
  ext p
  refine ⟨?_, fun hp => ⟨((φ i).symm p.1, p.2), hp, ?_⟩⟩
  · rintro ⟨p', hp', rfl⟩
    exact hp'
  · exact Prod.ext ((φ i).apply_symm_apply p.1) rfl

/-- The piece with the coordinates of its tori changed. -/
def reparam : TorusManifold where
  carrier := E.carrier
  orientation := E.orientation
  numEnds := E.numEnds
  torusEnd i := (E.torusEnd i).comp (thickened (φ i))
  isOpenEmbedding_torusEnd i := (E.isOpenEmbedding_torusEnd i).comp
    ((φ i).toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  isLocalDiffeomorph_torusEnd i p :=
    IsLocalDiffeomorphAt.comp (𝓡 3) E.carrier
      ((((φ i).isLocalDiffeomorph).prodMap
        (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) p)
      (E.isLocalDiffeomorph_torusEnd i _)
  disjoint_torusEnd i j h := by
    show Disjoint _ _
    rw [range_comp_thickened, range_comp_thickened]
    exact E.disjoint_torusEnd h
  isClosed_image_torusEnd i :=
    (E.image_comp_thickened φ i (Ici 0)).symm ▸ E.isClosed_image_torusEnd i
  isCompact_compl := by
    rw [show (⋃ i, (E.torusEnd i).comp (thickened (φ i)) '' {p | 0 < p.2}) =
      ⋃ i, E.torusEnd i '' {p | 0 < p.2} from
        iUnion_congr fun i => E.image_comp_thickened φ i (Ioi 0)]
    exact E.isCompact_compl

/-- Changing coordinates twice gives the piece with the composite coordinates. -/
theorem reparam_eq_of_eq {E E' : TorusManifold} {sh : Fin E.numEnds → TorusDiffeomorph}
    (h : E' = E.reparam sh) (φ : Fin E.numEnds → TorusDiffeomorph)
    (φ' : Fin E'.numEnds → TorusDiffeomorph)
    (hφ : HEq φ' fun i => (φ i).trans (sh i).symm) : E'.reparam φ' = E.reparam φ := by
  subst h
  obtain rfl := eq_of_heq hφ
  simp only [reparam]
  congr 1
  funext i
  exact ContinuousMap.ext fun x => congrArg (fun q => E.torusEnd i (q, x.2))
    ((sh i).apply_symm_apply (φ i x.1))

/-- The admissible classes do not depend on the coordinates of the tori. -/
theorem isAdmissible_reparam_iff (α : E.H →+ ℤ) :
    (E.reparam φ).IsAdmissible α ↔ E.IsAdmissible α := by
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  let g : C(Torus, Torus) := ⟨φ i, (φ i).continuous⟩
  let g' : C(Torus, Torus) := ⟨(φ i).symm, (φ i).symm.continuous⟩
  constructor
  · rintro ⟨c, hc⟩
    change α (E.classMap (integralH1.map ((E.torus i).comp g) c)) ≠ 0 at hc
    exact ⟨integralH1.map g c, by rwa [← integralH1.map_comp_apply]⟩
  · rintro ⟨c, hc⟩
    refine ⟨integralH1.map g' c, ?_⟩
    show α (E.classMap (integralH1.map ((E.torus i).comp g) (integralH1.map g' c))) ≠ 0
    rw [← integralH1.map_comp_apply, ContinuousMap.comp_assoc,
      show g.comp g' = ContinuousMap.id Torus from
        ContinuousMap.ext fun q => (φ i).apply_symm_apply q, ContinuousMap.comp_id]
    exact hc

end TorusManifold

namespace TorusGluing

variable {E₁ E₂ M : TorusManifold} (f : TorusGluing E₁ E₂ M)
  (φ₁ : Fin E₁.numEnds → TorusDiffeomorph) (φ₂ : Fin E₂.numEnds → TorusDiffeomorph)

/-- The coordinates which a change on the factors induces on the ends of the glued piece. -/
def glueCoordinates (j : Fin M.numEnds) : TorusDiffeomorph :=
  Sum.elim (fun i => φ₁ i.1) (fun i => φ₂ i.1) (f.endEquiv.symm j)

theorem glueCoordinates_inl (i : {i // i ∉ range f.slot₁}) :
    f.glueCoordinates φ₁ φ₂ (f.endEquiv (Sum.inl i)) = φ₁ i.1 := by
  simp [glueCoordinates]

theorem glueCoordinates_inr (i : {i // i ∉ range f.slot₂}) :
    f.glueCoordinates φ₁ φ₂ (f.endEquiv (Sum.inr i)) = φ₂ i.1 := by
  simp [glueCoordinates]

/-- A gluing, in new coordinates of the tori. -/
def reparam :
    TorusGluing (E₁.reparam φ₁) (E₂.reparam φ₂) (M.reparam (f.glueCoordinates φ₁ φ₂)) where
  incl₁ := f.incl₁
  incl₂ := f.incl₂
  isOpenEmbedding_incl₁ := f.isOpenEmbedding_incl₁
  isOpenEmbedding_incl₂ := f.isOpenEmbedding_incl₂
  isLocalDiffeomorph_incl₁ := f.isLocalDiffeomorph_incl₁
  isLocalDiffeomorph_incl₂ := f.isLocalDiffeomorph_incl₂
  preserves_incl₁ := f.preserves_incl₁
  preserves_incl₂ := f.preserves_incl₂
  numSeams := f.numSeams
  slot₁ := f.slot₁
  slot₂ := f.slot₂
  seamMap k := ((φ₁ (f.slot₁ k)).trans (f.seamMap k)).trans (φ₂ (f.slot₂ k)).symm
  incl_seam k q t := by
    refine (f.incl_seam k (φ₁ (f.slot₁ k) q) t).trans (congrArg f.incl₂ ?_)
    exact congrArg (fun q' => E₂.torusEnd (f.slot₂ k) (q', -t))
      ((φ₂ (f.slot₂ k)).apply_symm_apply _).symm
  range_union := f.range_union
  range_inter := f.range_inter.trans (iUnion_congr fun k =>
    congrArg _ (TorusManifold.range_comp_thickened E₁ φ₁ (f.slot₁ k)).symm)
  endEquiv := f.endEquiv
  incl₁_torusEnd i p := by
    refine (f.incl₁_torusEnd i _).trans ?_
    show _ = M.torusEnd _ (f.glueCoordinates φ₁ φ₂ (f.endEquiv (Sum.inl i)) p.1, p.2)
    rw [show f.glueCoordinates φ₁ φ₂ (f.endEquiv (Sum.inl i)) = φ₁ i.1 from
      f.glueCoordinates_inl φ₁ φ₂ i]
    rfl
  incl₂_torusEnd i p := by
    refine (f.incl₂_torusEnd i _).trans ?_
    show _ = M.torusEnd _ (f.glueCoordinates φ₁ φ₂ (f.endEquiv (Sum.inr i)) p.1, p.2)
    rw [show f.glueCoordinates φ₁ φ₂ (f.endEquiv (Sum.inr i)) = φ₂ i.1 from
      f.glueCoordinates_inr φ₁ φ₂ i]
    rfl

end TorusGluing

end SeibergWitten.TorsionSide

end
