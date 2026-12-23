import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.CocontinuousExtension
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearAdjoint

/-!
# Pure tensors of continuous linear functors

The continuous linear functors `ℬᵒᵖ ⥤ C` receive a bifunctor from `C` and `D` which is linear and
cocontinuous in each variable, and the pure tensors of two small dense subcategories are dense.
-/

open CategoryTheory Limits Opposite

namespace Canon.ContinuousLinear

universe w u₁ u₂

variable (k : Type w) [CommRing k]
  {C : Type u₁} [Category.{w} C] [Preadditive C] [Linear k C] [HasColimitsOfSize.{w, w} C]
  [IsLocallyPresentable.{w} C]
  {D : Type u₂} [Category.{w} D] [Preadditive D] [Linear k D] [HasColimitsOfSize.{w, w} D]
  {ℬ : Type w} [SmallCategory ℬ] (j : ℬ ⥤ D) [j.Full] [j.Faithful] [j.IsDense]

/-- The category of continuous linear functors. -/
abbrev Product (C : Type u₁) [Category.{w} C] [Preadditive C] [Linear k C]
    [HasColimitsOfSize.{w, w} C] := (property k j (C := C)).FullSubcategory

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- The continuous linear functors are reflective. -/
theorem isRightAdjoint_ι (hj : ∀ b, IsCardinalPresentable (j.obj b) κ) :
    (property k j (C := C)).ι.IsRightAdjoint := by
  obtain ⟨W, _, κ', _, _, he, hW⟩ := exists_isLocal k (C := C) j hj
  have := W.isRightAdjoint_ι_isLocal κ' hW
  rw [he]
  exact this

/-- The continuous linear functors form a locally presentable category. -/
theorem isLocallyPresentable (hj : ∀ b, IsCardinalPresentable (j.obj b) κ) :
    IsLocallyPresentable.{w} (Product k j C) := by
  obtain ⟨W, _, κ', _, _, he, hW⟩ := exists_isLocal k (C := C) j hj
  have h := W.isLocallyPresentable_isLocal κ' hW
  change IsLocallyPresentable.{w} (property k j (C := C)).FullSubcategory
  rw [he]
  exact ⟨κ', inferInstance, h⟩

variable [(property k j (C := C)).ι.IsRightAdjoint]

/-- The reflection onto continuous linear functors. -/
noncomputable abbrev reflect : (ℬᵒᵖ ⥤ C) ⥤ Product k j C :=
  (property k j (C := C)).ι.leftAdjoint

/-- The adjunction of the reflection and the inclusion. -/
noncomputable abbrev reflectAdjunction : reflect k j (C := C) ⊣ (property k j (C := C)).ι :=
  Adjunction.ofIsRightAdjoint _

/-- The pure tensor of an object of `C` and an object of `D`. -/
noncomputable def pureTensor : C ⥤ D ⥤ Product k j C :=
  copower ⋙ (Functor.whiskeringLeft D _ _).obj (nerve j) ⋙
    (Functor.whiskeringRight D _ _).obj (reflect k j (C := C))

omit [IsLocallyPresentable.{w} C] [j.Faithful] in
/-- For a fixed object of `C`, pure tensors form a left adjoint. -/
theorem isLeftAdjoint_pureTensor_obj (c : C) : ((pureTensor k j (C := C)).obj c).IsLeftAdjoint := by
  let G := (property k j (C := C)).ι ⋙ homPresheaf c
  have h (F : Product k j C) :
      IsIso ((Functor.whiskerLeft G (realizationAdjunction j).unit).app F) := F.property.1 c
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft G (realizationAdjunction j).unit)
  exact ⟨G ⋙ realization j, ⟨((copowerAdjunction c).comp
      (reflectAdjunction k j (C := C))).restrictFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (nerve j)) (Functor.FullyFaithful.id _)
    (Iso.refl _)
    (G.leftUnitor ≪≫ G.rightUnitor.symm ≪≫
      asIso (Functor.whiskerLeft G (realizationAdjunction j).unit) ≪≫
      (Functor.associator _ _ _).symm)⟩⟩

omit [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{w, w} D] [j.IsDense] [j.Faithful]
  [(property k j (C := C)).ι.IsRightAdjoint] in
/-- A scalar multiple of the identity of `d` acts as the scalar on maps from a copower of the
presheaf of `d` to a functor on which scalars act as scalars. -/
theorem copower_map_smul_comp {c : C} {d : D} {F : ℬᵒᵖ ⥤ C} (r : k)
    (hF : ∀ b, F.map (scalar k j r b).op = r • 𝟙 (F.obj (op b)))
    (u : (copower.obj c).obj ((nerve j).obj d) ⟶ F) :
    (copower.obj c).map ((nerve j).map (r • 𝟙 d)) ≫ u = r • u := by
  refine NatTrans.ext (funext fun b ↦ Sigma.hom_ext _ _ fun g ↦ ?_)
  have h₁ : Sigma.ι (fun _ : ((nerve j).obj d).obj b ↦ c) g ≫
      ((copower.obj c).map ((nerve j).map (r • 𝟙 d))).app b =
        Sigma.ι (fun _ : ((nerve j).obj d).obj b ↦ c) (ULift.up (g.down ≫ (r • 𝟙 d))) :=
    (Sigma.ι_comp_map' (g := fun _ : ((nerve j).obj d).obj b ↦ c) _ _ g).trans (Category.id_comp _)
  have h₂ : Sigma.ι (fun _ : ((nerve j).obj d).obj b ↦ c) g ≫
      ((copower.obj c).obj ((nerve j).obj d)).map (scalar k j r b.unop).op =
        Sigma.ι (fun _ : ((nerve j).obj d).obj b ↦ c) (ULift.up (g.down ≫ (r • 𝟙 d))) :=
    (Sigma.ι_comp_map' (g := fun _ : ((nerve j).obj d).obj b ↦ c) _ _ g).trans
      ((Category.id_comp _).trans (congrArg _ (ULift.ext _ _ (by simp [scalar]; rfl))))
  change Sigma.ι (fun _ : ((nerve j).obj d).obj b ↦ c) g ≫ _ ≫ u.app b = _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.app b) (h₁.trans h₂.symm)).trans ?_)
  rw [Category.assoc, u.naturality]
  exact (congrArg (fun x ↦ Sigma.ι _ g ≫ u.app b ≫ x) (hF b.unop)).trans (by simp)

omit [IsLocallyPresentable.{w} C] [j.Faithful] in
/-- Pure tensors are linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_pureTensor : IsCocontinuousBilinear k (pureTensor k j (C := C)) where
  cocontinuousLinear_left c := by
    have := isLeftAdjoint_pureTensor_obj k j c
    have : PreservesColimitsOfSize.{w, w} ((pureTensor k j (C := C)).obj c) :=
      (Adjunction.ofIsLeftAdjoint _).leftAdjoint_preservesColimits
    have := additive_of_preservesColimits ((pureTensor k j (C := C)).obj c)
    refine ⟨inferInstance, linear_of_map_smul_id _ fun r d ↦ ?_, inferInstance⟩
    refine ((reflectAdjunction k j (C := C)).homEquiv _ _).injective ?_
    refine (Adjunction.homEquiv_apply _ _ _ _).trans
      (Eq.trans ?_ (Adjunction.homEquiv_apply _ _ _ _).symm)
    refine ((reflectAdjunction k j (C := C)).unit.naturality
      ((copower.obj c).map ((nerve j).map (r • 𝟙 d)))).symm.trans ?_
    refine (copower_map_smul_comp k j r
        (fun b ↦ ((pureTensor k j (C := C)).obj c |>.obj d).property.2 r b)
      _).trans ?_
    exact ((Linear.comp_smul _ _ _ _ r _).trans (congrArg (r • ·) (Category.comp_id _))).symm
  cocontinuousLinear_right d := by
    let F : C ⥤ ℬᵒᵖ ⥤ C := (copower (ℬ := ℬ)).flip.obj ((nerve j).obj d)
    have := preservesColimits_copower (C := C) ((nerve j).obj d)
    have : PreservesColimitsOfSize.{w, w} (reflect k j (C := C)) :=
      (reflectAdjunction k j (C := C)).leftAdjoint_preservesColimits
    have := additive_of_preservesColimits F
    have : F.Linear k := linear_of_map_smul_id _ fun r c ↦ NatTrans.ext (funext fun b ↦
      Sigma.hom_ext _ _ fun g ↦ by simp [F, sigmaConst])
    have := (reflectAdjunction k j (C := C)).left_adjoint_additive
    have := linear_leftAdjoint (k := k) (reflectAdjunction k j (C := C))
    exact ⟨inferInstanceAs (F ⋙ reflect k j (C := C)).Additive,
      inferInstanceAs ((F ⋙ reflect k j (C := C)).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{w, w} (F ⋙ reflect k j (C := C)))⟩

/-- The universal element of a pure tensor with an object of `ℬ`. -/
noncomputable def point (c : C) (b : ℬ) :
    c ⟶ (((pureTensor k j (C := C)).obj c).obj (j.obj b)).obj.obj (op b) :=
  value j ((reflectAdjunction k j (C := C)).unit.app
      ((copower.obj c).obj ((nerve j).obj (j.obj b))))

/-- Maps out of a pure tensor with an object of `ℬ` are maps to the value there. -/
noncomputable def pointEquiv (c : C) (b : ℬ) (F : Product k j C) :
    (((pureTensor k j (C := C)).obj c).obj (j.obj b) ⟶ F) ≃ (c ⟶ F.obj.obj (op b)) :=
  ((reflectAdjunction k j (C := C)).homEquiv _ F).trans
    (Equiv.ofBijective _ (value_bijective j c b F.obj))

omit [IsLocallyPresentable.{w} C] [j.IsDense] in
theorem pointEquiv_apply {c : C} {b : ℬ} {F : Product k j C}
    (φ : ((pureTensor k j (C := C)).obj c).obj (j.obj b) ⟶ F) :
    pointEquiv k j c b F φ = point k j c b ≫ φ.hom.app (op b) :=
  (Category.assoc _ _ _).symm

omit [IsLocallyPresentable.{w} C] [j.Faithful] [j.IsDense] in
/-- The universal element is natural in the object of `C`. -/
theorem point_naturality_left {c c' : C} (f : c ⟶ c') (b : ℬ) :
    point k j c b ≫ (((pureTensor k j (C := C)).map f).app (j.obj b)).hom.app (op b) =
      f ≫ point k j c' b := by
  let u := (reflectAdjunction k j (C := C)).unit
  have h : ((copower (ℬ := ℬ)).map f).app ((nerve j).obj (j.obj b)) ≫ u.app _ =
      u.app _ ≫ (((pureTensor k j (C := C)).map f).app (j.obj b)).hom :=
    u.naturality _
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (congr($(h.symm).app (op b)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  exact Sigma.ι_comp_map' (g := fun _ : ((nerve j).obj (j.obj b)).obj (op b) ↦ c') id (fun _ ↦ f) _

omit [IsLocallyPresentable.{w} C] [j.IsDense] in
/-- The universal element is natural in the object of `ℬ`. -/
theorem point_naturality_right (c : C) {b b' : ℬ} (h : b ⟶ b') :
    point k j c b ≫ (((pureTensor k j (C := C)).obj c).map (j.map h)).hom.app (op b) =
      point k j c b' ≫ (((pureTensor k j (C := C)).obj c).obj (j.obj b')).obj.map h.op := by
  let u := (reflectAdjunction k j (C := C)).unit
  have e : (copower.obj c).map ((nerve j).map (j.map h)) ≫ u.app _ =
      u.app _ ≫ (((pureTensor k j (C := C)).obj c).map (j.map h)).hom :=
    u.naturality _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congr($(e.symm).app (op b)))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ?_).trans
    ((ι_app j (u.app ((copower.obj c).obj ((nerve j).obj (j.obj b')))) (j.map h)).trans ?_)
  · exact (Sigma.ι_comp_map' (g := fun _ : ((nerve j).obj (j.obj b')).obj (op b) ↦ c) _ _ _).trans
      ((Category.id_comp _).trans (congrArg _ (ULift.ext _ _ (Category.id_comp _))))
  · exact congrArg (fun x : b ⟶ b' ↦ point k j c b' ≫
        (((pureTensor k j (C := C)).obj c).obj (j.obj b')).obj.map x.op) (j.preimage_map h)

variable {𝒜 : Type w} [SmallCategory 𝒜] (i : 𝒜 ⥤ C) [i.IsDense]

/-- The pure tensors of small dense subcategories. -/
noncomputable def generators : 𝒜 × ℬ ⥤ Product k j C :=
  i.prod j ⋙ Functor.uncurry.obj (pureTensor k j (C := C))

omit [IsLocallyPresentable.{w} C] [i.IsDense] [j.IsDense] in
/-- Maps out of a generator agree as soon as they agree at its universal element. -/
theorem generators_hom_ext {a : 𝒜} {b : ℬ} {F : Product k j C}
    {φ ψ : (generators k j i).obj (a, b) ⟶ F}
    (e : point k j (i.obj a) b ≫ φ.hom.app (op b) = point k j (i.obj a) b ≫ ψ.hom.app (op b)) :
    φ = ψ :=
  (pointEquiv k j (i.obj a) b F).injective
    ((pointEquiv_apply k j φ).trans (e.trans (pointEquiv_apply k j ψ).symm))

omit [IsLocallyPresentable.{w} C] [i.IsDense] [j.IsDense] [j.Faithful] in
/-- The universal element after a map of generators in the first variable. -/
theorem point_comp_map_left {a a' : 𝒜} (f : a ⟶ a') (b : ℬ) :
    point k j (i.obj a) b ≫ ((generators k j i).map (Prod.mkHom f (𝟙 b))).hom.app (op b) =
      i.map f ≫ point k j (i.obj a') b := by
  rw [← point_naturality_left k j (i.map f) b]
  simp [generators]

omit [IsLocallyPresentable.{w} C] [i.IsDense] [j.IsDense] in
/-- The universal element after a map of generators in the second variable. -/
theorem point_comp_map_right (a : 𝒜) {b b' : ℬ} (h : b ⟶ b') :
    point k j (i.obj a) b ≫ ((generators k j i).map (Prod.mkHom (𝟙 a) h)).hom.app (op b) =
      point k j (i.obj a) b' ≫ ((generators k j i).obj (a, b')).obj.map h.op := by
  refine Eq.trans ?_ (point_naturality_right k j (i.obj a) h)
  simp [generators]

omit [IsLocallyPresentable.{w} C] [i.IsDense] [j.IsDense] in
/-- Maps of generators in the first variable over `F`. -/
theorem map_left_comp {F : Product k j C} {a a' : 𝒜} (f : a ⟶ a') (b : ℬ)
    (g : i.obj a' ⟶ F.obj.obj (op b)) :
    (generators k j i).map (Prod.mkHom f (𝟙 b)) ≫ (pointEquiv k j (i.obj a') b F).symm g =
      (pointEquiv k j (i.obj a) b F).symm (i.map f ≫ g) := by
  refine generators_hom_ext k j i ?_
  have hx (a : 𝒜) (g : i.obj a ⟶ F.obj.obj (op b)) :=
    (pointEquiv_apply k j _).symm.trans ((pointEquiv k j (i.obj a) b F).apply_symm_apply g)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (point_comp_map_left k j i f b)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hx a' g)).trans (hx a _).symm)

omit [IsLocallyPresentable.{w} C] [i.IsDense] [j.IsDense] in
/-- Maps of generators in the second variable over `F`. -/
theorem map_right_comp {F : Product k j C} (a : 𝒜) {b b' : ℬ} (h : b ⟶ b')
    (g : i.obj a ⟶ F.obj.obj (op b')) :
    (generators k j i).map (Prod.mkHom (𝟙 a) h) ≫ (pointEquiv k j (i.obj a) b' F).symm g =
      (pointEquiv k j (i.obj a) b F).symm (g ≫ F.obj.map h.op) := by
  refine generators_hom_ext k j i ?_
  have hx (b : ℬ) (g : i.obj a ⟶ F.obj.obj (op b)) :=
    (pointEquiv_apply k j _).symm.trans ((pointEquiv k j (i.obj a) b F).apply_symm_apply g)
  let φ := (pointEquiv k j (i.obj a) b' F).symm g
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.hom.app (op b))
    (point_comp_map_right k j i a h)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (φ.hom.naturality h.op)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ F.obj.map h.op) (hx b' g)).trans (hx b _).symm)

omit [IsLocallyPresentable.{w} C] [j.IsDense] in
/-- The pure tensors of small dense subcategories are dense. -/
theorem isDense_generators : (generators k j i).IsDense where
  isDenseAt F := by
    refine ⟨?_⟩
    let K := generators k j i
    let x (a : 𝒜) (b : ℬ) (g : i.obj a ⟶ F.obj.obj (op b)) : CostructuredArrow K F :=
      CostructuredArrow.mk (Y := ((a, b) : 𝒜 × ℬ)) ((pointEquiv k j (i.obj a) b F).symm g)
    let val (s : Cocone (CostructuredArrow.proj K F ⋙ K)) (a : 𝒜) (b : ℬ)
        (g : i.obj a ⟶ F.obj.obj (op b)) : i.obj a ⟶ s.pt.obj.obj (op b) :=
      point k j (i.obj a) b ≫ (s.ι.app (x a b g)).hom.app (op b)
    have hl (s : Cocone (CostructuredArrow.proj K F ⋙ K)) {a a' : 𝒜} (f : a ⟶ a') (b : ℬ)
        (g : i.obj a' ⟶ F.obj.obj (op b)) : i.map f ≫ val s a' b g = val s a b (i.map f ≫ g) := by
      let m : x a b (i.map f ≫ g) ⟶ x a' b g :=
        CostructuredArrow.homMk (Prod.mkHom f (𝟙 b)) (map_left_comp k j i f b g)
      have e := congr(($(s.w m)).hom.app (op b))
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (point_comp_map_left k j i f b)).symm.trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e)
    have hr (s : Cocone (CostructuredArrow.proj K F ⋙ K)) (a : 𝒜) {b b' : ℬ} (h : b ⟶ b')
        (g : i.obj a ⟶ F.obj.obj (op b')) :
        val s a b (g ≫ F.obj.map h.op) = val s a b' g ≫ s.pt.obj.map h.op := by
      let m : x a b (g ≫ F.obj.map h.op) ⟶ x a b' g :=
        CostructuredArrow.homMk (Prod.mkHom (𝟙 a) h) (map_right_comp k j i a h g)
      have e := congr(($(s.w m)).hom.app (op b))
      refine (congrArg (_ ≫ ·) e.symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (point_comp_map_right k j i a h)).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) ((s.ι.app (x a b' g)).hom.naturality h.op)).trans
        (Category.assoc _ _ _).symm
    let c (s : Cocone (CostructuredArrow.proj K F ⋙ K)) (b : ℬ) :
        Cocone (CostructuredArrow.proj i (F.obj.obj (op b)) ⋙ i) :=
      { pt := s.pt.obj.obj (op b)
        ι :=
          { app := fun g ↦ val s g.left b g.hom
            naturality := fun g g' f ↦ ((hl s f.left b g'.hom).trans
              (congrArg (val s g.left b) (CostructuredArrow.w f))).trans
                  (Category.comp_id _).symm } }
    let desc₀ (s : Cocone (CostructuredArrow.proj K F ⋙ K)) (b : ℬ) :
        F.obj.obj (op b) ⟶ s.pt.obj.obj (op b) :=
      (i.denseAt (F.obj.obj (op b))).desc (c s b)
    have hd (s : Cocone (CostructuredArrow.proj K F ⋙ K)) {a : 𝒜} {b : ℬ}
        (g : i.obj a ⟶ F.obj.obj (op b)) : g ≫ desc₀ s b = val s a b g :=
      (congrArg (· ≫ _) (Category.id_comp g)).symm.trans
        ((i.denseAt (F.obj.obj (op b))).fac (c s b) (CostructuredArrow.mk g))
    let desc (s : Cocone (CostructuredArrow.proj K F ⋙ K)) : F ⟶ s.pt :=
      ObjectProperty.homMk
        { app := fun b ↦ desc₀ s b.unop
          naturality := fun b' b h ↦ (i.denseAt (F.obj.obj b')).hom_ext fun g ↦ by
            change (𝟙 _ ≫ g.hom) ≫ F.obj.map h ≫ desc₀ s b.unop =
              (𝟙 _ ≫ g.hom) ≫ desc₀ s b'.unop ≫ s.pt.obj.map h
            refine (congrArg (· ≫ _) (Category.id_comp g.hom)).trans
              (Eq.trans ?_ (congrArg (· ≫ _) (Category.id_comp g.hom)).symm)
            rw [← Category.assoc, ← Category.assoc, hd, hd]
            exact hr s g.left h.unop g.hom }
    exact
      { desc := desc
        fac := fun s X ↦ by
          obtain ⟨⟨a, b⟩, φ, rfl⟩ := X.mk_surjective
          obtain ⟨g, rfl⟩ := (pointEquiv k j (i.obj a) b F).symm.surjective φ
          refine generators_hom_ext k j i ?_
          refine Eq.trans ?_ (hd s g)
          refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ desc₀ s b) ?_)
          refine (congrArg (fun z ↦ _ ≫ z) (Category.id_comp _)).trans ?_
          exact (pointEquiv_apply k j _).symm.trans
            ((pointEquiv k j (i.obj a) b F).apply_symm_apply g)
        uniq := fun s m hm ↦ ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun b ↦
          (i.denseAt (F.obj.obj b)).hom_ext fun g ↦ by
            refine Eq.trans ?_ ((congrArg (· ≫ _) (Category.id_comp g.hom)).trans (hd s g.hom)).symm
            refine (congrArg (· ≫ _) (Category.id_comp g.hom)).trans ?_
            refine Eq.trans ?_ (congrArg (point k j _ _ ≫ ·)
              (congr(($(hm (x g.left b.unop g.hom))).hom.app (op b.unop))))
            refine Eq.trans ?_ (Category.assoc _ _ _)
            refine congrArg (· ≫ m.hom.app b) ?_
            refine Eq.trans ?_ (congrArg (fun z ↦ _ ≫ z) (Category.id_comp _)).symm
            exact ((pointEquiv_apply k j _).symm.trans
              ((pointEquiv k j (i.obj g.left) b.unop F).apply_symm_apply g.hom)).symm }

end Canon.ContinuousLinear
