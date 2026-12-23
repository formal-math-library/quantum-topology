/-
The A∞ category of blob complexes of a ball exists if embeddings change fields by relations.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCategory
import Canon.Lemmas.FurtherProofs.BlobGluing.SideFields
import Canon.Lemmas.StatementNotions.PLBlobAction.Balls
import Canon.Lemmas.StatementNotions.PLCollar.Balls

/-!
# Embeddings of the interval and relations of fields

An embedding of the interval takes a field on a cylinder to its image, continued by product fields.
If `Y` is a ball and this always changes the field by a local relation, then the blob complexes of
the cylinders on `Y` form an A∞ category.

## Main results

* `PLBlob.LocalRelations.nonempty_homotopy_id_of_sub_mem`: chain maps that change fields by
  relations are homotopic to the identity.
* `PLBlob.LocalRelations.nonempty_blobCategory_of_sub_mem`: the category.
-/

open CategoryTheory MonoidalCategory Set

universe w

noncomputable section

namespace PLBlob.LocalRelations

open OneBall SystemOfFields

section Glue

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {X X' W : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field X'.boundary)}
  {D : Set (S.Field W.boundary)} {i : X → W} {i' : X' → W}
  {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} (hm : U.IsGluingMap i i' m)
  {x : S.Field X} {y : S.Field X'} (hx : S.bd x ∈ C) (hy : S.bd y ∈ C')
include hm hx hy

/-- Gluing a field on the right, with its restrictions. -/
theorem IsGluingMap.exists_ofField_right : ∃ w, S.bd w ∈ D ∧ S.Restricts i w x ∧
    S.Restricts i' w y ∧ U.ofField C x ≫ (ρ_ _).inv ≫ _ ◁ U.ofField C' y ≫ m = U.ofField D w := by
  obtain ⟨_, w, hwx, hwy, -, -, hw, -⟩ := hm.exists_chain (zero_add 0)
    (isDiagram_of_bd_mem .ofIsEmpty hx 0) (isDiagram_of_bd_mem .ofIsEmpty hy 0)
  refine ⟨w, hw.1.2, hwx, hwy, ?_⟩
  rw [← hm.ofField hx hy hwx hwy, MonoidalCategory.tensorHom_def, Category.assoc,
    rightUnitor_inv_naturality_assoc, unitors_inv_equal]

/-- Gluing a field on the left, with its restrictions. -/
theorem IsGluingMap.exists_ofField_left : ∃ w, S.bd w ∈ D ∧ S.Restricts i w x ∧
    S.Restricts i' w y ∧ U.ofField C' y ≫ (λ_ _).inv ≫ U.ofField C x ▷ _ ≫ m = U.ofField D w := by
  obtain ⟨_, w, hwx, hwy, -, -, hw, -⟩ := hm.exists_chain (zero_add 0)
    (isDiagram_of_bd_mem .ofIsEmpty hx 0) (isDiagram_of_bd_mem .ofIsEmpty hy 0)
  refine ⟨w, hw.1.2, hwx, hwy, ?_⟩
  rw [← hm.ofField hx hy hwx hwy, MonoidalCategory.tensorHom_def', Category.assoc,
    leftUnitor_inv_naturality_assoc]

end Glue

section Pad

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {Y : Manifold n} {d : S.Field Y.bdry} {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}}
  {a b c : ℝ}

/-- A field, and a product field glued to it above. -/
theorem exists_ofField_padAbove {m : GluingMap (U.cylinderComplex d x y)
      (U.cylinderComplex d y y) (U.cylinderComplex d x y)} {u} (hm : U.IsCylinderGluing d m)
    (hu : U.IsProductMorphism d y u) (hab : a < b) (hbc : b ≤ c)
    {e : S.Field (Y.cylinder (.mk hab))}
    (he : S.bd e ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d) : ∃ w : S.Field (Y.cylinder (.mk (hab.trans_le hbc))),
    S.bd w ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d ∧ U.ofField _ e ≫ GluingMap.padAbove m u hab hbc = U.ofField _ w ∧
    S.Restricts (Y.cylinderIncl (J := .mk hab) (J' := .mk (hab.trans_le hbc))
      (Icc_subset_Icc_right hbc)) w e ∧
    ∀ h : b < c, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) y.1 z ∧ S.Restricts (Y.cylinderIncl
      (J := .mk h) (J' := .mk (hab.trans_le hbc)) (Icc_subset_Icc_left hab.le)) w z := by
  obtain rfl | hbc := hbc.eq_or_lt
  · refine ⟨e, he, ?_, S.restricts_id e, fun h => (lt_irrefl _ h).elim⟩
    rw [GluingMap.padAbove_self]
    exact Category.comp_id _
  · obtain ⟨z, hz, hu⟩ := hu (.mk hbc)
    obtain ⟨w, hw, hwe, hwz, h⟩ := (hm hab hbc).exists_ofField_right he (bd_product_mem hz)
    refine ⟨w, hw, ?_, hwe, fun _ => ⟨z, hz, hwz⟩⟩
    rw [GluingMap.padAbove, dif_pos hbc, hu]
    exact h

/-- A field, and a product field glued to it below. -/
theorem exists_ofField_padBelow {m : GluingMap (U.cylinderComplex d x x)
      (U.cylinderComplex d x y) (U.cylinderComplex d x y)} {u} (hm : U.IsCylinderGluing d m)
    (hu : U.IsProductMorphism d x u) (hab : a ≤ b) (hbc : b < c)
    {e : S.Field (Y.cylinder (.mk hbc))}
    (he : S.bd e ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d) : ∃ w : S.Field (Y.cylinder (.mk (hab.trans_lt hbc))),
    S.bd w ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d ∧ U.ofField _ e ≫ GluingMap.padBelow m u hab hbc = U.ofField _ w ∧
    S.Restricts (Y.cylinderIncl (J := .mk hbc) (J' := .mk (hab.trans_lt hbc))
      (Icc_subset_Icc_left hab)) w e ∧
    ∀ h : a < b, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) x.1 z ∧ S.Restricts (Y.cylinderIncl
      (J := .mk h) (J' := .mk (hab.trans_lt hbc)) (Icc_subset_Icc_right hbc.le)) w z := by
  obtain rfl | hab := hab.eq_or_lt
  · refine ⟨e, he, ?_, S.restricts_id e, fun h => (lt_irrefl _ h).elim⟩
    rw [GluingMap.padBelow_self]
    exact Category.comp_id _
  · obtain ⟨z, hz, hu⟩ := hu (.mk hab)
    obtain ⟨w, hw, hwz, hwe, h⟩ := (hm hab hbc).exists_ofField_left (bd_product_mem hz) he
    refine ⟨w, hw, ?_, hwe, fun _ => ⟨z, hz, hwz⟩⟩
    rw [GluingMap.padBelow, dif_pos hab, hu]
    exact h

end Pad

variable {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)}

/-- On a ball, a chain map that changes fields by relations is homotopic to the identity. -/
theorem nonempty_homotopy_id_of_sub_mem {U : LocalRelations S K} {X : Manifold (n + 1)}
    (hX : X.IsBall) {C : Set (S.Field X.boundary)} {t : U.blobComplex C ⟶ U.blobComplex C}
    (h : ∀ x, S.bd x ∈ C → ∃ w, S.bd w = S.bd x ∧ U.ofField C x ≫ t = U.ofField C w ∧
      Finsupp.single w 1 - Finsupp.single x 1 ∈ U.rel X hX (S.bd w)) :
    Nonempty (Homotopy t (𝟙 _)) := by
  refine nonempty_homotopy_id hX fun x hx => ?_
  obtain ⟨w, hw, ht, h⟩ := h x hx
  obtain ⟨z, hz⟩ := exists_d_eq_sub_of_mem hw (hw ▸ hx) h
  exact ⟨z, hz.trans (congrArg (· - _) (StatementNotions.ChainPairing.unitHom_injective
    ((StatementNotions.ChainPairing.unitHom_comp _ t).symm.trans ht)).symm)⟩

/-- **When a ball has an A∞ category of blob complexes**: if a field is equivalent to every field
that consists of its image under an embedding of the interval and of product fields on the rest. -/
theorem nonempty_blobCategory_of_sub_mem (U : LocalRelations S K) {Y : Manifold n} (hY : Y.IsBall)
    (d : S.Field Y.bdry)
    (h : ∀ (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) {a b : ℝ} (ha : 0 ≤ a)
      (hab : a < b) (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab) (e e' : S.Field (Y.cylinder .unit)),
      S.bd e ∈ S.boundaryConditions .unit (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
        x.1 y.1 d → S.bd e' = S.bd e →
      S.Restricts (Y.cylinderIncl (J := .mk hab) (J' := .unit) (Icc_subset_Icc ha hb) ∘
        Y.cylinderHomeo f) e' e →
      (∀ h : b < 1, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) y.1 z ∧ S.Restricts (Y.cylinderIncl
        (J := .mk h) (J' := .unit) (Icc_subset_Icc_left (ha.trans hab.le))) e' z) →
      (∀ h : 0 < a, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) x.1 z ∧ S.Restricts (Y.cylinderIncl
        (J := .mk h) (J' := .unit) (Icc_subset_Icc_right (hab.le.trans hb))) e' z) →
      Finsupp.single e' 1 - Finsupp.single e 1 ∈ U.rel _ (hY.cylinder .unit) (S.bd e)) :
    Nonempty (U.BlobCategory d) := by
  refine U.nonempty_blobCategory d (fun C =>
    (U.exists_isCoherentAction_of_isBall (hY.cylinder _) C).imp fun _ h => h.2)
    fun x y m m' u u' hm hm' hu hu' a b ha hab hb f => ?_
  have hC : (S.boundaryConditions .unit (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d).Subsingleton :=
    subsingleton_boundaryConditions (fun _ => Y.mem_range_cylinder_incl.1) _ _ _
  refine nonempty_homotopy_id_of_sub_mem (hY.cylinder .unit) fun e he => ?_
  have h₁ := ofField_push (U := U)
    (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f) he (S.restricts_map _ e)
  obtain ⟨e₂, he₂, h₂, hr₂, hz₂⟩ := exists_ofField_padAbove hm hu hab hb
    (S.bd_map (Y.cylinderHomeo f) e ▸ Y.map_mem_boundaryConditions f he)
  obtain ⟨e₃, he₃, h₃, hr₃, hz₃⟩ := exists_ofField_padBelow hm' hu' ha (hab.trans_le hb) he₂
  have hr := S.restricts_comp hr₃ hr₂
  refine ⟨e₃, hC he₃ he, ?_, (hC he₃ he).symm ▸ h x y ha hab hb f e e₃ he (hC he₃ he)
    (S.restricts_comp hr (S.restricts_map _ e)) (fun hb' => ?_) hz₃⟩
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans h₃)
  · obtain ⟨z, hz, hz'⟩ := hz₂ hb'
    have hr' := S.restricts_comp hr₃ hz'
    exact ⟨z, hz, hr'⟩

end PLBlob.LocalRelations

end
