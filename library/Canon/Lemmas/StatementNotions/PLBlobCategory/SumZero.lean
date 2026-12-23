/-
Categories and modules of blob complexes with all fields identified.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCategory
import Canon.Lemmas.FurtherProofs.BlobGluing.SideFields
import Canon.Lemmas.StatementNotions.ChainPairing.Units
import Canon.Lemmas.StatementNotions.PLBlobAction.Balls
import Canon.Lemmas.StatementNotions.PLCollar.Balls

/-!
# Categories and modules of blob complexes with all fields identified

Let all fields with the same boundary value be identified.  Then a chain map from the blob complex
of a ball to itself that takes fields to fields is homotopic to the identity.  So the blob complexes
of the cylinders on a ball form an A∞ `1`-category, and those of balls with collars form modules.

## Main results

* `PLBlob.LocalRelations.TakesFields.nonempty_homotopy_id`
* `PLBlob.LocalRelations.nonempty_blobCategory_sumZero`,
  `PLBlob.LocalRelations.nonempty_rightModule_sumZero`,
  `PLBlob.LocalRelations.nonempty_leftModule_sumZero`
-/

open CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields

variable {n : ℕ} {S : SystemOfFields (n + 1)}

section

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {X X' W : Manifold (n + 1)}
  {C : Set (S.Field X.boundary)} {C' : Set (S.Field X'.boundary)} {D : Set (S.Field W.boundary)}

/-- The chain map `f` takes fields to fields. -/
def TakesFields (f : U.blobComplex C ⟶ U.blobComplex C') : Prop :=
  ∀ x, S.bd x ∈ C → ∃ w, S.bd w ∈ C' ∧ U.ofField C x ≫ f = U.ofField C' w

theorem TakesFields.comp {f : U.blobComplex C ⟶ U.blobComplex C'}
    {g : U.blobComplex C' ⟶ U.blobComplex D} (hf : TakesFields f) (hg : TakesFields g) :
    TakesFields (f ≫ g) := fun x hx => by
  obtain ⟨y, hy, h⟩ := hf x hx
  obtain ⟨z, hz, h'⟩ := hg y hy
  exact ⟨z, hz, by rw [← Category.assoc, h, h']⟩

theorem takesFields_push {h : GluingSequence X W}
    (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ D) : TakesFields (U.push h hC) :=
  fun x hx => by
    obtain ⟨w, hw, hD⟩ := hC x hx
    exact ⟨w, hD, ofField_push hC hx hw⟩

variable {i : X → W} {i' : X' → W} {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D}

theorem IsGluingMap.exists_ofField (hm : U.IsGluingMap i i' m) {x : S.Field X} {y : S.Field X'}
    (hx : S.bd x ∈ C) (hy : S.bd y ∈ C') : ∃ w, S.bd w ∈ D ∧
      (λ_ _).inv ≫ (U.ofField C x ⊗ₘ U.ofField C' y) ≫ m = U.ofField D w := by
  obtain ⟨A, w, hwx, hwy, -, -, hw, -⟩ := hm.exists_chain (zero_add 0)
    (isDiagram_of_bd_mem .ofIsEmpty hx 0) (isDiagram_of_bd_mem .ofIsEmpty hy 0)
  exact ⟨w, hw.1.2, hm.ofField hx hy hwx hwy⟩

/-- Gluing on a field at the right. -/
theorem IsGluingMap.takesFields_right (hm : U.IsGluingMap i i' m) {y : S.Field X'}
    (hy : S.bd y ∈ C') : TakesFields ((ρ_ _).inv ≫ _ ◁ U.ofField C' y ≫ m) := fun x hx => by
  obtain ⟨w, hw, h⟩ := hm.exists_ofField hx hy
  refine ⟨w, hw, ?_⟩
  rw [← h, unitors_inv_equal, MonoidalCategory.tensorHom_def, Category.assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- Gluing on a field at the left. -/
theorem IsGluingMap.takesFields_left (hm : U.IsGluingMap i i' m) {x : S.Field X}
    (hx : S.bd x ∈ C) : TakesFields ((λ_ _).inv ≫ U.ofField C x ▷ _ ≫ m) := fun y hy => by
  obtain ⟨w, hw, h⟩ := hm.exists_ofField hx hy
  refine ⟨w, hw, ?_⟩
  rw [← h, MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]

end

variable {K : Type w} [Field K]

/-- **A chain map that takes fields to fields** is homotopic to the identity, on a ball with a fixed
boundary value and all fields identified. -/
theorem TakesFields.nonempty_homotopy_id {X : Manifold (n + 1)} (hX : X.IsBall)
    {C : Set (S.Field X.boundary)} (hC : C.Subsingleton)
    {f : (sumZero S K).blobComplex C ⟶ (sumZero S K).blobComplex C} (hf : TakesFields f) :
    Nonempty (Homotopy f (𝟙 _)) := by
  refine LocalRelations.nonempty_homotopy_id hX fun x hx => ?_
  obtain ⟨w, hw, h⟩ := hf x hx
  obtain ⟨y, hy⟩ := exists_d_eq_sub (K := K) hX (hC hw hx) hw
  have h' : f.f 0 ((sumZero S K).chain C .ofIsEmpty x 0) =
      (sumZero S K).chain C .ofIsEmpty w 0 := by
    refine StatementNotions.ChainPairing.unitHom_injective ?_
    rw [← StatementNotions.ChainPairing.unitHom_comp]
    exact h
  exact ⟨y, hy.trans (congrArg (· - _) h'.symm)⟩

section Intervals

variable {U : LocalRelations S K} {Y : Manifold n} {d : S.Field Y.bdry}
  {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}} {M : Manifold (n + 1)}
  {p : BoundaryPart M Y} {r : S.Field p.rest} {J J' : OneBall}

theorem takesFields_cylinder (f : J ⟶ J') : TakesFields ((U.cylinderComplex d x y).map f) :=
  takesFields_push (h := .homeo (Y.cylinderHomeo f)) fun w hw => ⟨S.map _ w, S.restricts_map _ w,
    S.bd_map _ w ▸ Y.map_mem_boundaryConditions f hw⟩

theorem takesFields_right (f : J ⟶ J') :
    TakesFields ((BlobCategory.rightComplex U d p r x).map f) :=
  takesFields_push (h := .homeo (p.rightHomeo f)) fun w hw => ⟨S.map _ w, S.restricts_map _ w,
    S.bd_map _ w ▸ p.map_rightHomeo_mem f hw⟩

theorem takesFields_left (f : J ⟶ J') :
    TakesFields ((BlobCategory.leftComplex U d p r x).map f) :=
  takesFields_push (h := .homeo (p.leftHomeo f)) fun w hw => ⟨S.map _ w, S.restricts_map _ w,
    S.bd_map _ w ▸ p.map_leftHomeo_mem f hw⟩

end Intervals

variable {Y : Manifold n} {d : S.Field Y.bdry}

variable (K d) in
/-- **The category of blob complexes** of cylinders on a ball, if all fields are identified. -/
theorem nonempty_blobCategory_sumZero (hY : Y.IsBall) :
    Nonempty ((sumZero S K).BlobCategory d) := by
  refine nonempty_blobCategory _ d (fun C =>
    (exists_isCoherentAction_of_isBall _ (hY.cylinder _) C).imp fun _ h => h.2)
    fun x y m m' u u' hm hm' hu hu' a b ha hab hb f => ?_
  refine TakesFields.nonempty_homotopy_id (hY.cylinder .unit) (subsingleton_boundaryConditions
    (fun q => ((isBoundaryCover_cylinder Y .unit).mem_iff q).1) _ _ _)
    ((takesFields_cylinder f).comp (.comp ?_ ?_))
  · unfold GluingMap.padAbove
    split_ifs with h
    · obtain ⟨e, he, hue⟩ := hu (.mk h)
      exact hue ▸ (hm hab h).takesFields_right (bd_product_mem he)
    · exact takesFields_cylinder _
  · unfold GluingMap.padBelow
    split_ifs with h
    · obtain ⟨e, he, hue⟩ := hu' (.mk h)
      exact hue ▸ (hm' h _).takesFields_left (bd_product_mem he)
    · exact takesFields_cylinder _

variable {M : Manifold (n + 1)} {p : BoundaryPart M Y} (r : S.Field p.rest)
  (A : (sumZero S K).BlobCategory d)

/-- **The right module of blob complexes** if `M` with a collar is a ball. -/
theorem nonempty_rightModule_sumZero (hM : (p.collar .unit 0 (.inl rfl)).IsBall) :
    Nonempty (A.RightModule p r) := by
  obtain ⟨ι, -, -, hι⟩ := p.exists_corner
  refine nonempty_rightModule p r A (fun C =>
    (exists_isCoherentAction_of_isBall _ hM C).imp fun _ h => h.2)
    fun x m u hm hu b hb hb' f => ?_
  refine TakesFields.nonempty_homotopy_id hM (subsingleton_boundaryConditions (fun q =>
    ((isBoundaryCover_right p fun z => (hι (ι z) _).2 ⟨z, rfl, rfl⟩).mem_iff q).1) _ _ _)
    ((takesFields_right f).comp ?_)
  unfold GluingMap.padAbove
  split_ifs with h
  · obtain ⟨e, he, hue⟩ := hu (.mk h)
    exact hue ▸ (hm hb h).takesFields_right (bd_product_mem he)
  · exact takesFields_right _

/-- **The left module of blob complexes** if `M` with a collar is a ball. -/
theorem nonempty_leftModule_sumZero (hM : (p.collar .unit 1 (.inr rfl)).IsBall) :
    Nonempty (A.LeftModule p r) := by
  obtain ⟨ι, -, -, hι⟩ := p.exists_corner
  refine nonempty_leftModule p r A (fun C =>
    (exists_isCoherentAction_of_isBall _ hM C).imp fun _ h => h.2)
    fun x m u hm hu a ha ha' f => ?_
  refine TakesFields.nonempty_homotopy_id hM (subsingleton_boundaryConditions (fun q =>
    ((isBoundaryCover_left p fun z => (hι (ι z) _).2 ⟨z, rfl, rfl⟩).mem_iff q).1) _ _ _)
    ((takesFields_left f).comp ?_)
  unfold GluingMap.padBelow
  split_ifs with h
  · obtain ⟨e, he, hue⟩ := hu (.mk h)
    exact hue ▸ (hm h ha').takesFields_left (bd_product_mem he)
  · exact takesFields_left _

end PLBlob.LocalRelations

end
