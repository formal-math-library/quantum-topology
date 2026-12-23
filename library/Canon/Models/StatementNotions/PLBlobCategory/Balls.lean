/-
Categories and modules of blob complexes on cylinders and collars that are balls.
-/
import Canon.Lemmas.Homology.HomotopyOverField
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCategory
import Canon.Lemmas.FurtherProofs.BlobGluing.HomologyMaps
import Canon.Lemmas.StatementNotions.PLBlobAction.Balls
import Canon.StatementNotions.PLBlobChain.Sanity
import Canon.StatementNotions.PLCollar.Sanity

/-!
# Categories of blob complexes on balls

The blob complex of a ball over a field is a resolution of the fields modulo local relations.  So
the blob complexes of the cylinders on a ball form an A∞ category as soon as a field is equivalent
to its image under an embedding of the interval, continued by product fields.

## Main results

* `PLBlob.nonempty_homeo_mirror`: collars at the left and at the right.
* `PLBlob.LocalRelations.nonempty_homotopy_id_of_isBall`: chain maps that change fields by local
  relations are homotopic to the identity.
* `PLBlob.LocalRelations.nonempty_blobCategory_of_isBall`,
  `PLBlob.LocalRelations.nonempty_rightModule_of_isBall`,
  `PLBlob.LocalRelations.nonempty_leftModule_of_isBall`.
-/

open CategoryTheory MonoidalCategory Set

universe w

noncomputable section

namespace PLBlob

section Mirror

open PLTopology

variable {n : ℕ} {Y : Manifold n} {M : Manifold (n + 1)} (p : BoundaryPart M Y)

/-- A collar at the left is the mirror image of a collar at the right. -/
theorem nonempty_homeo_mirror :
    Nonempty ((p.collar .unit 1 (.inr rfl)).Homeo (p.collar .unit 0 (.inl rfl))) := by
  let F (q : Fin (M.ambientDim + 1) → ℝ) : Fin (M.ambientDim + 1) → ℝ :=
    Fin.cons (1 - q 0) (Fin.tail q)
  have hF q : F (F q) = q := (congrArg (Fin.cons · (Fin.tail q)) (sub_sub_cancel 1 (q 0))).trans
    (Fin.cons_self_tail q)
  have hX {q : Fin (M.ambientDim + 1) → ℝ} {m m' : ℝ} (h : 1 - m = m') {hm hm'}
      (hq : q ∈ (p.collar .unit m hm).carrier) : F q ∈ (p.collar .unit m' hm').carrier :=
    hq.imp (fun hq => ⟨(congrArg (1 - ·) hq.1).trans h, hq.2⟩) fun hq =>
      ⟨⟨sub_nonneg.2 hq.1.2, sub_le_self 1 hq.1.1⟩, hq.2⟩
  let w (q : p.collar .unit 1 (.inr rfl)) : p.collar .unit 0 (.inl rfl) :=
    ⟨F q.1, hX (sub_self 1) q.2⟩
  refine (exists_homeo_of_bijective (w := w) ?_ (Function.bijective_iff_has_inverse.2
    ⟨fun q => ⟨F q.1, hX (sub_zero 1) q.2⟩, fun q => Subtype.ext (hF q.1),
      fun q => Subtype.ext (hF q.1)⟩)).nonempty
  refine (isPL_iff_isPLOn (f' := F) fun _ => rfl).2 fun _ _ => ⟨univ, Filter.univ_mem,
    isPLOn_pi (Fin.cases ?_ fun i => isPLOn_apply i.succ _)⟩
  exact (isPLOn_const 1 univ).sub (isPLOn_apply 0 univ)

end Mirror

namespace LocalRelations

open SystemOfFields SignedTuples StatementNotions.ChainPairing

section Homotopy

variable {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)}

/-- Let `X` be a ball with one boundary value.  A chain map of the blob complex that changes fields
by local relations is homotopic to the identity. -/
theorem nonempty_homotopy_id_of_isBall (hX : X.IsBall) (hC : C.Subsingleton)
    {t : U.blobComplex C ⟶ U.blobComplex C} (h : ∀ x, S.bd x ∈ C → ∃ x',
      U.ofField C x ≫ t = U.ofField C x' ∧ Finsupp.single x' 1 - Finsupp.single x 1 ∈
        U.rel X hX (S.bd x)) : Nonempty (Homotopy t (𝟙 _)) := by
  suffices ∀ q, HomologicalComplex.homologyMap t q = HomologicalComplex.homologyMap (𝟙 _) q by
    obtain ⟨k⟩ := HomologicalComplex.nonempty_homotopy_zero (t - 𝟙 _) fun q => by
      rw [HomologicalComplex.homologyMap_sub, this, sub_self]
    exact ⟨Homotopy.equivSubZero.symm k⟩
  refine fun q => FurtherProofs.BlobGluing.homologyMap_eq fun z hz => ?_
  obtain rfl | ⟨c, rfl⟩ := hC.eq_empty_or_singleton
  · exact ⟨0, by simp [PLBlobComplexSanity.eq_zero_of_empty]⟩
  cases q with
  | succ q =>
    have hex := PLBlobComplexSanity.exactAt_of_isBall U hX {c} q
    rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at hex
    rw [ChainComplex.next_nat_succ] at hz
    obtain ⟨w, rfl⟩ : ∃ w, (U.blobComplex {c}).d (q + 2) (q + 1) w = z := hex z hz
    refine ⟨t.f _ w - w, ?_⟩
    rw [map_sub]
    exact congrArg (· - _) congr($(t.comm (q + 2) (q + 1)) w)
  | zero =>
    let N := LinearMap.range ((U.blobComplex {c}).d 1 0).hom
    refine (Submodule.Quotient.mk_eq_zero N).1 <| LinearMap.congr_fun (chains_hom_ext
      (f := N.mkQ ∘ₗ ((t.f 0).hom - .id)) (g := 0) fun B x v hx => ?_) z
    obtain ⟨x', hx', hr⟩ := h x hx.1.2
    have e := unitHom_injective ((unitHom_comp _ t).symm.trans hx')
    refine (Submodule.Quotient.mk_eq_zero N).2 ?_
    rw [PLBlobComplexSanity.chain_zero]
    show t.f 0 _ - _ ∈ N
    rw [e]
    show _ ∈ LinearMap.range _
    rw [PLBlobComplexSanity.range_d_of_isBall U hX c]
    refine ⟨_, hx.1.2 ▸ hr, ?_⟩
    simp [PLBlobComplexSanity.ofFields]

end Homotopy

section Pad

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {X X' W : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field X'.boundary)}
  {D : Set (S.Field W.boundary)} {i : X → W} {i' : X' → W}
  {m : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} {x : S.Field X} {y : S.Field X'}

theorem IsGluingMap.exists_glue (hm : U.IsGluingMap i i' m) (hx : S.bd x ∈ C) (hy : S.bd y ∈ C') :
    ∃ w, S.bd w ∈ D ∧ S.Restricts i w x ∧ S.Restricts i' w y := by
  obtain ⟨_, w, hwx, hwy, -, -, hw, -⟩ := hm.exists_chain (zero_add 0)
    (isDiagram_of_bd_mem .ofIsEmpty hx 0) (isDiagram_of_bd_mem .ofIsEmpty hy 0)
  exact ⟨w, hw.1.2, hwx, hwy⟩

/-- Gluing a field on the right. -/
theorem IsGluingMap.exists_right (hm : U.IsGluingMap i i' m) (hx : S.bd x ∈ C) (hy : S.bd y ∈ C') :
    ∃ w, S.bd w ∈ D ∧ S.Restricts i w x ∧ S.Restricts i' w y ∧
      U.ofField C x ≫ (ρ_ _).inv ≫ _ ◁ U.ofField C' y ≫ m = U.ofField D w := by
  obtain ⟨w, hw, hwx, hwy⟩ := hm.exists_glue hx hy
  refine ⟨w, hw, hwx, hwy, (hm.ofField hx hy hwx hwy).symm ▸ ?_⟩
  rw [MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc, unitors_inv_equal,
    Category.assoc]

/-- Gluing a field on the left. -/
theorem IsGluingMap.exists_left (hm : U.IsGluingMap i i' m) (hx : S.bd x ∈ C) (hy : S.bd y ∈ C') :
    ∃ w, S.bd w ∈ D ∧ S.Restricts i w x ∧ S.Restricts i' w y ∧
      U.ofField C' y ≫ (λ_ _).inv ≫ U.ofField C x ▷ _ ≫ m = U.ofField D w := by
  obtain ⟨w, hw, hwx, hwy⟩ := hm.exists_glue hx hy
  refine ⟨w, hw, hwx, hwy, (hm.ofField hx hy hwx hwy).symm ▸ ?_⟩
  rw [tensorHom_def', leftUnitor_inv_naturality_assoc, Category.assoc]

end Pad

section Category

open OneBall

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {Y : Manifold n} {d : S.Field Y.bdry} {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}}
  {a b c : ℝ}

/-- Gluing a product field on above. -/
theorem exists_padAbove {m : GluingMap (U.cylinderComplex d x y) (U.cylinderComplex d y y)
      (U.cylinderComplex d x y)} {u} (hm : U.IsCylinderGluing d m) (hu : U.IsProductMorphism d y u)
    (hab : a < b) (hbc : b ≤ c) {e : S.Field (Y.cylinder (.mk hab))}
    (he : S.bd e ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d) : ∃ e' : S.Field (Y.cylinder (.mk (hab.trans_le hbc))),
    S.bd e' ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d ∧ U.ofField _ e ≫ GluingMap.padAbove m u hab hbc = U.ofField _ e' ∧
    S.Restricts (Y.cylinderIncl (J := .mk hab) (J' := .mk (hab.trans_le hbc))
      (Icc_subset_Icc_right hbc)) e' e ∧
    ∀ h : b < c, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) y.1 z ∧ S.Restricts (Y.cylinderIncl
      (J := .mk h) (J' := .mk (hab.trans_le hbc)) (Icc_subset_Icc_left hab.le)) e' z := by
  obtain rfl | hbc := hbc.eq_or_lt
  · refine ⟨e, he, ?_, S.restricts_id e, fun h => (lt_irrefl _ h).elim⟩
    rw [GluingMap.padAbove_self]
    exact Category.comp_id _
  · obtain ⟨z, hz, hu⟩ := hu (.mk hbc)
    obtain ⟨e', he', h, h', hm⟩ := (hm hab hbc).exists_right he (bd_product_mem hz)
    refine ⟨e', he', ?_, h, fun _ => ⟨z, hz, h'⟩⟩
    rw [GluingMap.padAbove, dif_pos hbc, hu]
    exact hm

/-- Gluing a product field on below. -/
theorem exists_padBelow {m : GluingMap (U.cylinderComplex d x x) (U.cylinderComplex d x y)
      (U.cylinderComplex d x y)} {u} (hm : U.IsCylinderGluing d m) (hu : U.IsProductMorphism d x u)
    (hab : a ≤ b) (hbc : b < c) {e : S.Field (Y.cylinder (.mk hbc))}
    (he : S.bd e ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d) : ∃ e' : S.Field (Y.cylinder (.mk (hab.trans_lt hbc))),
    S.bd e' ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d ∧ U.ofField _ e ≫ GluingMap.padBelow m u hab hbc = U.ofField _ e' ∧
    S.Restricts (Y.cylinderIncl (J := .mk hbc) (J' := .mk (hab.trans_lt hbc))
      (Icc_subset_Icc_left hab)) e' e ∧
    ∀ h : a < b, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) x.1 z ∧ S.Restricts (Y.cylinderIncl
      (J := .mk h) (J' := .mk (hab.trans_lt hbc)) (Icc_subset_Icc_right hbc.le)) e' z := by
  obtain rfl | hab := hab.eq_or_lt
  · refine ⟨e, he, ?_, S.restricts_id e, fun h => (lt_irrefl _ h).elim⟩
    rw [GluingMap.padBelow_self]
    exact Category.comp_id _
  · obtain ⟨z, hz, hu⟩ := hu (.mk hab)
    obtain ⟨e', he', h, h', hm⟩ := (hm hab hbc).exists_left (bd_product_mem hz) he
    refine ⟨e', he', ?_, h', fun _ => ⟨z, hz, h⟩⟩
    rw [GluingMap.padBelow, dif_pos hab, hu]
    exact hm

end Category

section Ball

open OneBall

variable {K : Type w} [Field K] {n : ℕ} {S : SystemOfFields (n + 1)} (U : LocalRelations S K)
  {Y : Manifold n} (hY : Y.IsBall) (d : S.Field Y.bdry)

/-- The cylinders on a ball have a category of blob complexes if a field is equivalent to every
field that consists of its image under an embedding and of product fields on the rest. -/
theorem nonempty_blobCategory_of_isBall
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
      Finsupp.single e' 1 - Finsupp.single e 1 ∈
        U.rel _ (PLCollarSanity.isBall_cylinder hY .unit) (S.bd e)) :
    Nonempty (U.BlobCategory d) := by
  refine U.nonempty_blobCategory d (fun C => (U.exists_isCoherentAction_of_isBall
    (PLCollarSanity.isBall_cylinder hY .unit) C).imp fun _ h => h.2)
    fun x y m m' u u' hm hm' hu hu' a b ha hab hb f => ?_
  have hC : (S.boundaryConditions .unit (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x.1 y.1 d).Subsingleton :=
    subsingleton_boundaryConditions (fun _ => Y.mem_range_cylinder_incl.1) _ _ _
  refine nonempty_homotopy_id_of_isBall (PLCollarSanity.isBall_cylinder hY .unit) hC
    fun e he => ?_
  have h₁ := ofField_push (U := U)
    (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f) he (S.restricts_map _ e)
  obtain ⟨e₂, he₂, h₂, hr₂, hz₂⟩ := exists_padAbove hm hu hab hb
    (S.bd_map (Y.cylinderHomeo f) e ▸ Y.map_mem_boundaryConditions f he)
  obtain ⟨e₃, he₃, h₃, hr₃, hz₃⟩ := exists_padBelow hm' hu' ha (hab.trans_le hb) he₂
  refine ⟨e₃, ?_, h x y ha hab hb f e e₃ he (hC he₃ he) ?_ (fun hb' => ?_) hz₃⟩
  · refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans h₃)
  · have hr := S.restricts_comp hr₃ hr₂
    exact S.restricts_comp hr (S.restricts_map _ e)
  · obtain ⟨z, hz, hz'⟩ := hz₂ hb'
    have hr := S.restricts_comp hr₃ hz'
    exact ⟨z, hz, hr⟩

open BlobCategory

variable {U d} {M : Manifold (n + 1)} (p : BoundaryPart M Y) (r : S.Field p.rest)
  (A : U.BlobCategory d)

/-- The same for right modules. -/
theorem nonempty_rightModule_of_isBall (hX : (p.collar .unit 0 (.inl rfl)).IsBall)
    (h : ∀ (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
      (f : OneBall.unit ⟶ .mk hb) (e e' : S.Field (p.collar .unit 0 (.inl rfl))),
      S.bd e ∈ S.boundaryConditions .unit (p.collarRest _ _) (p.collarCylinder _ _ ∘
        Y.cylinderEnd _) (p.collarCylinder _ _ ∘ Y.cylinderSide _) r x.1 d → S.bd e' = S.bd e →
      S.Restricts (p.collarIncl (J := .mk hb) (J' := .unit) (hm := .inl rfl)
        (Icc_subset_Icc_right hb') ∘ p.rightHomeo f) e' e →
      (∀ h : b < 1, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) x.1 z ∧
        S.Restricts (p.collarCylinder _ _ ∘ Y.cylinderIncl (J := .mk h) (J' := .unit)
          (Icc_subset_Icc_left hb.le)) e' z) →
      Finsupp.single e' 1 - Finsupp.single e 1 ∈ U.rel _ hX (S.bd e)) :
    Nonempty (A.RightModule p r) := by
  refine nonempty_rightModule p r A (fun C =>
    (U.exists_isCoherentAction_of_isBall hX C).imp fun _ h => h.2)
    fun x m u hm hu b hb hb' f => ?_
  have hC : (S.boundaryConditions .unit (p.collarRest .unit (.inl rfl)) (p.collarCylinder _ _ ∘
      Y.cylinderEnd _) (p.collarCylinder _ _ ∘ Y.cylinderSide _) r x.1 d).Subsingleton :=
    subsingleton_boundaryConditions (fun _ => p.mem_range_collar_right_incl.1) _ _ _
  refine nonempty_homotopy_id_of_isBall hX hC fun e he => ?_
  have h₁ := ofField_push (U := U)
    (exists_splits_homeo _ fun _ => p.map_rightHomeo_mem f) he (S.restricts_map _ e)
  have he₁ := S.bd_map (p.rightHomeo f) e ▸ p.map_rightHomeo_mem f he
  obtain rfl | hb₁ := hb'.eq_or_lt
  · refine ⟨_, ?_, h x hb hb' f e _ he (hC he₁ he) (S.restricts_map (p.rightHomeo f) e)
      fun h => (lt_irrefl _ h).elim⟩
    rw [GluingMap.padAbove_self]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans h₁
  · obtain ⟨z, hz, hu⟩ := hu (.mk hb₁)
    obtain ⟨e', he', hr, hr', hm⟩ := (hm hb hb₁).exists_right he₁ (bd_product_mem hz)
    refine ⟨e', ?_, h x hb hb' f e e' he (hC he' he) (S.restricts_comp hr (S.restricts_map _ e))
      fun _ => ⟨z, hz, hr'⟩⟩
    rw [GluingMap.padAbove, dif_pos hb₁, hu]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans hm)

/-- The same for left modules. -/
theorem nonempty_leftModule_of_isBall (hX : (p.collar .unit 1 (.inr rfl)).IsBall)
    (h : ∀ (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
      (f : OneBall.unit ⟶ .mk ha') (e e' : S.Field (p.collar .unit 1 (.inr rfl))),
      S.bd e ∈ S.boundaryConditions .unit (p.collarRest _ _) (p.collarCylinder _ _ ∘
        Y.cylinderStart _) (p.collarCylinder _ _ ∘ Y.cylinderSide _) r x.1 d → S.bd e' = S.bd e →
      S.Restricts (p.collarIncl (J := .mk ha') (J' := .unit) (hm := .inr rfl)
        (Icc_subset_Icc_left ha) ∘ p.leftHomeo f) e' e →
      (∀ h : 0 < a, ∃ z, S.Restricts (Y.cylinderProj (.mk h)) x.1 z ∧
        S.Restricts (p.collarCylinder _ _ ∘ Y.cylinderIncl (J := .mk h) (J' := .unit)
          (Icc_subset_Icc_right ha'.le)) e' z) →
      Finsupp.single e' 1 - Finsupp.single e 1 ∈ U.rel _ hX (S.bd e)) :
    Nonempty (A.LeftModule p r) := by
  refine nonempty_leftModule p r A (fun C =>
    (U.exists_isCoherentAction_of_isBall hX C).imp fun _ h => h.2)
    fun x m u hm hu a ha ha' f => ?_
  have hC : (S.boundaryConditions .unit (p.collarRest .unit (.inr rfl)) (p.collarCylinder _ _ ∘
      Y.cylinderStart _) (p.collarCylinder _ _ ∘ Y.cylinderSide _) r x.1 d).Subsingleton :=
    subsingleton_boundaryConditions (fun _ => p.mem_range_collar_left_incl.1) _ _ _
  refine nonempty_homotopy_id_of_isBall hX hC fun e he => ?_
  have h₁ := ofField_push (U := U)
    (exists_splits_homeo _ fun _ => p.map_leftHomeo_mem f) he (S.restricts_map _ e)
  have he₁ := S.bd_map (p.leftHomeo f) e ▸ p.map_leftHomeo_mem f he
  obtain rfl | ha₁ := ha.eq_or_lt
  · refine ⟨_, ?_, h x ha ha' f e _ he (hC he₁ he) (S.restricts_map (p.leftHomeo f) e)
      fun h => (lt_irrefl _ h).elim⟩
    rw [GluingMap.padBelow_self]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans h₁
  · obtain ⟨z, hz, hu⟩ := hu (.mk ha₁)
    obtain ⟨e', he', hr, hr', hm⟩ := (hm ha₁ ha').exists_left (bd_product_mem hz) he₁
    refine ⟨e', ?_, h x ha ha' f e e' he (hC he' he) (S.restricts_comp hr' (S.restricts_map _ e))
      fun _ => ⟨z, hz, hr⟩⟩
    rw [GluingMap.padBelow, dif_pos ha₁, hu]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans hm)

end Ball

end LocalRelations

end PLBlob

end
