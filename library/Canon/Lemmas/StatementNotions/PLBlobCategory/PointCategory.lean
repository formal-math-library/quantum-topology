/-
The A∞ category of blob complexes of a point.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCategory
import Canon.Lemmas.FurtherProofs.BlobGluing.SideFields
import Canon.Lemmas.StatementNotions.PLBlobAction.Balls
import Canon.Lemmas.StatementNotions.PLBlobCategory.ClosedCollars
import Canon.Lemmas.StatementNotions.PLCollar.Balls

/-!
# The A∞ category of blob complexes of a point

Let `Y` be a point.  To glue product fields to a field on an interval gives an extended isotopic
field, up to a homeomorphism of intervals.  So the blob complexes of intervals form an A∞ category,
for all one-dimensional systems of fields and all local relations over a field.

## Main results

* `PLBlob.LocalRelations.nonempty_blobCategory_of_point`: the category.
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

section Collars

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {Y : Manifold n} (hY : Y.rim = ∅) {d : S.Field Y.bdry}
  {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}} {a b c : ℝ}

theorem cylinderHomeo_id_eq (J : OneBall) : Y.cylinderHomeo (𝟙 J) = .refl _ :=
  PLHomeo.ext (Y.cylinderHomeo_id J)

include hY

/-- Gluing a product field on above gives an extended isotopic field, up to a homeomorphism. -/
theorem exists_isotopic_above {m : GluingMap (U.cylinderComplex d x y) (U.cylinderComplex d y y)
      (U.cylinderComplex d x y)} {u} (hm : U.IsCylinderGluing d m) (hu : U.IsProductMorphism d y u)
    (hab : a < b) (hbc : b ≤ c) {e : S.Field (Y.cylinder (.mk hab))}
    (he : S.bd e ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d) : ∃ (w : S.Field (Y.cylinder (.mk (hab.trans_le hbc))))
      (f : OneBall.mk (hab.trans_le hbc) ⟶ .mk hab),
    S.bd w ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d ∧ U.ofField _ e ≫ GluingMap.padAbove m u hab hbc = U.ofField _ w ∧
        ExtendedIsotopic S e (S.map (Y.cylinderHomeo f) w) := by
  obtain rfl | hbc := hbc.eq_or_lt
  · refine ⟨e, 𝟙 _, he, ?_, ?_⟩
    · rw [GluingMap.padAbove_self]
      exact Category.comp_id _
    · rw [cylinderHomeo_id_eq, S.map_refl]
      exact .refl _
  · obtain ⟨z, hz, hu⟩ := hu (.mk hbc)
    obtain ⟨w, hw, hwe, hwz, h⟩ := (hm hab hbc).exists_ofField_right he (bd_product_mem hz)
    obtain ⟨f⟩ := nonempty_hom (.mk (hab.trans hbc)) (.mk hab)
    refine ⟨w, f, hw, ?_, .rel _ _ (.inr
      (isCollarImage_top hab hbc hY f he.2.1.restricts hwe hz hwz))⟩
    rw [GluingMap.padAbove, dif_pos hbc, hu]
    exact h

/-- Gluing a product field on below gives an extended isotopic field, up to a homeomorphism. -/
theorem exists_isotopic_below {m : GluingMap (U.cylinderComplex d x x) (U.cylinderComplex d x y)
      (U.cylinderComplex d x y)} {u} (hm : U.IsCylinderGluing d m) (hu : U.IsProductMorphism d x u)
    (hab : a ≤ b) (hbc : b < c) {e : S.Field (Y.cylinder (.mk hbc))}
    (he : S.bd e ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d) : ∃ (w : S.Field (Y.cylinder (.mk (hab.trans_lt hbc))))
      (f : OneBall.mk (hab.trans_lt hbc) ⟶ .mk hbc),
    S.bd w ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d ∧ U.ofField _ e ≫ GluingMap.padBelow m u hab hbc = U.ofField _ w ∧
        ExtendedIsotopic S e (S.map (Y.cylinderHomeo f) w) := by
  obtain rfl | hab := hab.eq_or_lt
  · refine ⟨e, 𝟙 _, he, ?_, ?_⟩
    · rw [GluingMap.padBelow_self]
      exact Category.comp_id _
    · rw [cylinderHomeo_id_eq, S.map_refl]
      exact .refl _
  · obtain ⟨z, hz, hu⟩ := hu (.mk hab)
    obtain ⟨w, hw, hwz, hwe, h⟩ := (hm hab hbc).exists_ofField_left (bd_product_mem hz) he
    obtain ⟨f⟩ := nonempty_hom (.mk (hab.trans hbc)) (.mk hbc)
    refine ⟨w, f, hw, ?_, .rel _ _ (.inr
      (isCollarImage_bottom hab hbc hY f he.1.restricts hwe hz hwz))⟩
    rw [GluingMap.padBelow, dif_pos hab, hu]
    exact h

end Collars

/-- Homeomorphisms of balls take extended isotopic fields to fields that differ by a relation. -/
theorem sub_mem_map {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)}
    (U : LocalRelations S K) {X X' : Manifold (n + 1)} (hX : X.IsBall) (hX' : X'.IsBall)
    (e : X.Homeo X') {x y : S.Field X} (h : ExtendedIsotopic S x y) :
    Finsupp.single (S.map e x) 1 - Finsupp.single (S.map e y) 1 ∈
      U.rel X' hX' (S.bd (S.map e x)) := by
  rw [S.bd_map, ← U.map_rel hX hX' e]
  exact ⟨_, U.sub_mem_of_extendedIsotopic hX x y ⟨⟨rfl, (bd_eq_of_extendedIsotopic h).symm⟩, h⟩,
    (map_sub _ _ _).trans (by simp)⟩

/-- On a ball, a chain map that changes fields by relations is homotopic to the identity. -/
theorem nonempty_homotopy_id_of_sub_mem {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)}
    {U : LocalRelations S K} {X : Manifold (n + 1)} (hX : X.IsBall) {C : Set (S.Field X.boundary)}
    {t : U.blobComplex C ⟶ U.blobComplex C} (h : ∀ x, S.bd x ∈ C → ∃ w, S.bd w = S.bd x ∧
      U.ofField C x ≫ t = U.ofField C w ∧
        Finsupp.single w 1 - Finsupp.single x 1 ∈ U.rel X hX (S.bd w)) :
    Nonempty (Homotopy t (𝟙 _)) := by
  refine nonempty_homotopy_id hX fun x hx => ?_
  obtain ⟨w, hw, ht, h⟩ := h x hx
  obtain ⟨z, hz⟩ := exists_d_eq_sub_of_mem hw (hw ▸ hx) h
  exact ⟨z, hz.trans (congrArg (· - _) (StatementNotions.ChainPairing.unitHom_injective
    ((StatementNotions.ChainPairing.unitHom_comp _ t).symm.trans ht)).symm)⟩

variable {K : Type w} [Field K] {S : SystemOfFields 1} (U : LocalRelations S K) {Y : Manifold 0}

/-- **The A∞ category of blob complexes of a point** exists, for all one-dimensional systems of
fields and all local relations over a field. -/
theorem nonempty_blobCategory_of_point (hY : Y.IsBall) (d : S.Field Y.bdry) :
    Nonempty (U.BlobCategory d) := by
  have hY₀ : Y.rim = ∅ := rfl
  refine U.nonempty_blobCategory d (fun C =>
    (U.exists_isCoherentAction_of_isBall (hY.cylinder _) C).imp fun _ h => h.2)
    fun x y m m' u u' hm hm' hu hu' a b ha hab hb f => ?_
  have hC : (S.boundaryConditions .unit (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d).Subsingleton :=
    subsingleton_boundaryConditions (fun _ => Y.mem_range_cylinder_incl.1) _ _ _
  refine nonempty_homotopy_id_of_sub_mem (hY.cylinder .unit) fun e he => ?_
  have h₁ := ofField_push (U := U)
    (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f) he (S.restricts_map _ e)
  obtain ⟨e₂, g, he₂, h₂, hg⟩ := exists_isotopic_above hY₀ hm hu hab hb
    (S.bd_map (Y.cylinderHomeo f) e ▸ Y.map_mem_boundaryConditions f he)
  obtain ⟨e₃, l, he₃, h₃, hl⟩ := exists_isotopic_below hY₀ hm' hu' ha (hab.trans_le hb) he₂
  have := isIso f
  have hmap {J J' J'' : OneBall} (p : J ⟶ J') (q : J' ⟶ J'') (v : S.Field (Y.cylinder J)) :
      S.map (Y.cylinderHomeo q) (S.map (Y.cylinderHomeo p) v) = S.map (Y.cylinderHomeo (p ≫ q)) v :=
    (S.map_trans _ _ v).symm
  have h : ExtendedIsotopic S (S.map (Y.cylinderHomeo (l ≫ g ≫ inv f)) e₃) e₃ := by
    refine .symm _ _ (.rel _ _ (.inl ⟨_, FurtherNotions.AlexanderTrick.isIsotopicToId (hY.cylinder _)
      fun q hq => ?_, S.restricts_map _ e₃⟩))
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨q, -⟩ := Y.mem_range_cylinder_incl.1 hq
    · exact congrFun (Y.cylinderHomeo_comp_start _) y
    · exact congrFun (Y.cylinderHomeo_comp_end _) y
    · exact (hY₀.subset q.2.2.choose_spec.1).elim
  have m₁ := U.sub_mem_map (hY.cylinder _) (hY.cylinder .unit) (Y.cylinderHomeo (inv f)) hg
  have m₂ := U.sub_mem_map (hY.cylinder _) (hY.cylinder .unit) (Y.cylinderHomeo (g ≫ inv f)) hl
  have m₃ := U.sub_mem_map (hY.cylinder _) (hY.cylinder .unit) (.refl _) h
  have hG {J : OneBall} (p : J ⟶ .unit) {v : S.Field (Y.cylinder J)} (hv : S.bd v ∈
      S.boundaryConditions J (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _) x.1 y.1 d) :
      S.bd (S.map (Y.cylinderHomeo p) v) = S.bd e₃ :=
    hC (S.bd_map _ v ▸ Y.map_mem_boundaryConditions p hv) he₃
  rw [hmap, IsIso.hom_inv_id, cylinderHomeo_id_eq, S.map_refl, hmap, hC he he₃] at m₁
  rw [hmap, hG _ he₂] at m₂
  rw [S.map_refl, S.map_refl, hG _ he₃] at m₃
  refine ⟨e₃, hC he₃ he, ?_, ?_⟩
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans h₃)
  · convert neg_mem (add_mem (add_mem m₁ m₂) m₃) using 1
    abel

end PLBlob.LocalRelations

end
