import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.LanglandsSatake.Convolution.PartClasses
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# Classes graded by codimension along a map with several parts

The union of a point and a line, mapped to the point, has a part of relative dimension zero and one
of relative dimension one, neither of them empty or everything.  Along a map of this kind the
classes of degree zero graded by codimension live on one part alone: between the inverse images of
the functions the projection onto the part occurs and is not zero, the identity does not occur.

## Main results

* `SatakeTheory.codimensionLocus_point`: over a point the relative dimension is the dimension.
* `SatakeTheory.exists_codimensionLocus_proper`: the union of a point and a line.
* `SatakeTheory.exists_codimensionClasses_proper`: the classes of degree zero on a proper part.
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsSatake

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- An open subscheme smooth of relative dimension `n` lies in the part of dimension `n`. -/
theorem opensRange_le_dimensionLocus {X : Over (Spec (CommRingCat.of k))} (n : ℕ) {U : Scheme.{u}}
    (j : U ⟶ X.left) [IsOpenImmersion j] (h : SmoothOfRelativeDimension n (j ≫ X.hom)) :
    j.opensRange ≤ dimensionLocus X n := by
  refine le_sSup (show SmoothOfRelativeDimension n (j.opensRange.ι ≫ X.hom) from ?_)
  rw [← j.isoOpensRange_inv_comp, Category.assoc]
  simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) j.isoOpensRange.inv (j ≫ X.hom)

/-- The relative dimension over a point is the dimension. -/
theorem codimensionLocus_point {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    (hY : dimensionLocus Y 0 = ⊤) (δ n : ℕ) :
    codimensionLocus f δ n = dimensionLocus X (δ + n) := by
  refine le_antisymm (iSup₂_le fun p hp x hx => ?_) fun x hx =>
    Opens.mem_iSup.2 ⟨(δ + n, 0), Opens.mem_iSup.2 ⟨(zero_add _).symm, hx, hY.ge trivial⟩⟩
  by_cases h0 : p.2 = 0
  · rw [h0, zero_add] at hp
    exact hp ▸ hx.1
  · exact ((pairwise_disjoint_dimensionLocus Y h0).le
      (show f.left x ∈ dimensionLocus Y p.2 ⊓ dimensionLocus Y 0 from ⟨hx.2, hY.ge trivial⟩)).elim

variable (k) in
/-- The union of a point and a line, over the point: the parts of relative dimension `0` and `1`
are neither empty nor everything. -/
theorem exists_codimensionLocus_proper : ∃ (X : Over (Spec (CommRingCat.of k))) (_ : Smooth X.hom)
    (f : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))), ∀ δ ≤ 1,
      codimensionLocus f δ 0 ≠ ⊥ ∧ codimensionLocus f δ 0 ≠ ⊤ := by
  let S := Spec (CommRingCat.of k)
  let A := 𝔸(PUnit.{u + 1}; S)
  let X : Over S := Over.mk (coprod.desc (𝟙 S) (A ↘ S))
  have hA : SmoothOfRelativeDimension 1 (A ↘ S) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} S
  have e₀ : (coprod.inl : S ⟶ S ⨿ A) ≫ X.hom = 𝟙 S := coprod.inl_desc _ _
  have e₁ : (coprod.inr : A ⟶ S ⨿ A) ≫ X.hom = A ↘ S := coprod.inr_desc _ _
  have hX : Smooth X.hom := by
    have : IsZariskiLocalAtSource @Smooth :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth) (Q := RingHom.Smooth)
    refine IsZariskiLocalAtSource.of_openCover (P := @Smooth.{u}) (coprodOpenCover.{u, 0} S A) ?_
    rintro (⟨⟩ | ⟨⟩)
    · exact (show Smooth ((coprod.inl : S ⟶ S ⨿ A) ≫ X.hom) from e₀ ▸ inferInstance)
    · exact (show Smooth ((coprod.inr : A ⟶ S ⨿ A) ≫ X.hom) from
        e₁ ▸ SmoothOfRelativeDimension.smooth 1 _)
  have h₀ : dimensionLocus X 0 ≠ ⊥ := fun h => (h ▸ opensRange_le_dimensionLocus (X := X) 0
    (coprod.inl : S ⟶ S ⨿ A) (e₀ ▸ inferInstance) ⟨Classical.arbitrary S, rfl⟩ :
      (coprod.inl : S ⟶ S ⨿ A) (Classical.arbitrary S) ∈ (⊥ : X.left.Opens))
  have h₁ : dimensionLocus X 1 ≠ ⊥ := fun h => (h ▸ opensRange_le_dimensionLocus (X := X) 1
    (coprod.inr : A ⟶ S ⨿ A) (e₁ ▸ hA) ⟨Classical.arbitrary A, rfl⟩ :
      (coprod.inr : A ⟶ S ⨿ A) (Classical.arbitrary A) ∈ (⊥ : X.left.Opens))
  have hd : dimensionLocus X 0 ⊓ dimensionLocus X 1 = ⊥ :=
    pairwise_disjoint_dimensionLocus X zero_ne_one
  have hS : dimensionLocus (Over.mk (𝟙 S)) 0 = ⊤ := top_le_iff.1 <| by
    have h := opensRange_le_dimensionLocus (X := Over.mk (𝟙 S)) 0 (𝟙 S)
      (inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 S ≫ 𝟙 S)))
    rwa [Scheme.Hom.opensRange_of_isIso] at h
  refine ⟨X, hX, Over.homMk X.hom, fun δ hδ => ?_⟩
  rw [codimensionLocus_point _ hS]
  interval_cases δ
  · exact ⟨h₀, fun h => h₁ (by rwa [show dimensionLocus X 0 = ⊤ from h, top_inf_eq] at hd)⟩
  · exact ⟨h₁, fun h => h₀ (by rwa [show dimensionLocus X 1 = ⊤ from h, inf_top_eq] at hd)⟩

variable {X Y : Over (Spec (CommRingCat.of k))}

/-- The projection of the functions onto a part that is not empty is not zero. -/
theorem clopenProjection_structureModule_ne_zero {W : X.left.Opens} (hW : IsClosed (W : Set X.left))
    (h : W ≠ ⊥) :
    (clopenProjection (differentialOperatorSheaf X) hW).app (structureModule X) ≠ 0 := by
  intro e
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty W).1 h
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  refine one_ne_zero (α := Γ(X.left, W)) (TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
    ⟨(structureModule X).val.presheaf, (structureModule X).isSheaf⟩ W (1 : Γ(X.left, W)) 0
      fun y hy => ?_)
  have h1 := sectionGerm_clopenProjection_of_mem hW (structureModule X) hy hy (1 : Γ(X.left, W))
  rw [e] at h1
  exact h1.symm.trans rfl

/-- The projection of the functions onto a part that is not everything is not the identity. -/
theorem clopenProjection_structureModule_ne_id {W : X.left.Opens} (hW : IsClosed (W : Set X.left))
    (h : W ≠ ⊤) :
    (clopenProjection (differentialOperatorSheaf X) hW).app (structureModule X) ≠ 𝟙 _ := by
  intro e
  obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
    by_contra hn
    push Not at hn
    exact h (eq_top_iff.2 fun x _ => hn x)
  let V : X.left.Opens := ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  refine one_ne_zero (α := Γ(X.left, V)) (TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
    ⟨(structureModule X).val.presheaf, (structureModule X).isSheaf⟩ V (1 : Γ(X.left, V)) 0
      fun y hy => ?_)
  have h1 := sectionGerm_clopenProjection_of_notMem hW (structureModule X) (U := V) hy hy
    (1 : Γ(X.left, V))
  rw [e] at h1
  exact h1.trans (map_zero _).symm

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Classes of degree zero live on one part alone.**  If the part of relative dimension `δ` is
neither empty nor everything, then among the endomorphisms of the inverse image of the functions
the projection onto this part occurs in degree zero, is not zero, and the identity does not. -/
theorem exists_codimensionClasses_proper (f : X ⟶ Y) (δ : ℕ) (h₀ : codimensionLocus f δ 0 ≠ ⊥)
    (h₁ : codimensionLocus f δ 0 ≠ ⊤) :
    let O := (transferBimodule f).sheafTensorOnSheaves.obj (structureModule Y)
    (∃ x ∈ codimensionClasses f δ (structureModule Y) O, x 0 ≠ 0) ∧
      ∀ x ∈ codimensionClasses f δ (structureModule Y) O, x 0 ≠ Ext.mk₀ (𝟙 O) := by
  intro O
  have hW := isClosed_codimensionLocus f δ 0
  let p := clopenProjection (differentialOperatorSheaf X) hW
  let e : O ≅ structureModule X := transferPullbackEvalIso f
  have hn : p.app (structureModule X) = e.inv ≫ p.app O ≫ e.hom := by
    rw [← show e.hom ≫ p.app (structureModule X) = p.app O ≫ e.hom from p.naturality e.hom,
      e.inv_hom_id_assoc]
  have hp : p.app O ≠ 0 := fun h => clopenProjection_structureModule_ne_zero hW h₀ <| by
    refine hn.trans ?_
    rw [h, zero_comp, comp_zero]
  have hp' : p.app O ≠ 𝟙 O := fun h => clopenProjection_structureModule_ne_id hW h₁ <| by
    refine hn.trans ?_
    rw [h, Category.id_comp, e.inv_hom_id]
    rfl
  have hpp : p.app O ≫ p.app O = p.app O := by
    have := congrArg (fun q => q.app O) (clopenProjection_comp (R := differentialOperatorSheaf X)
      hW hW)
    exact this.trans (congrArg (fun q => q.app O) (clopenProjection_congr (inf_idem _) _ _))
  refine ⟨⟨Function.update 0 0 (Ext.mk₀ (p.app O)), mem_codimensionClasses_iff.2 fun n => ?_, ?_⟩,
    fun x hx h => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Function.update_self, Ext.mk₀_comp_mk₀]
      exact congrArg _ hpp
    · rw [Function.update_of_ne hn0.ne', Pi.zero_apply, Ext.comp_zero]
  · rw [Function.update_self]
    exact fun h => hp ((Ext.mk₀_eq_zero_iff _).1 h)
  · have := mem_codimensionClasses_iff.1 hx 0
    rw [h] at this
    exact hp' ((Ext.mk₀_bijective _ _).1 ((Ext.comp_mk₀_id (Ext.mk₀ (p.app O))).symm.trans this))

end SatakeTheory

end
