import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.CategoryTheory.Monoidal.Fusion.PointedBraided.MetricGroup
import Canon.Models.GradedVec.Braided

open CategoryTheory Limits MonoidalCategory TensorProduct GradedObject.Monoidal

namespace CategoryTheory.GradedVec.Comparison

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

variable {k : Type} [Field k] {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  {β : Bichar k A}

/-- A degree of `GrFGModuleCat k (Multiplicative A)`, read in `A` (the identity). -/
abbrev deg (g : Additive (Multiplicative A)) : A := Multiplicative.toAdd (Additive.toMul g)

/-- A degree of `A`, read in `GrFGModuleCat k (Multiplicative A)` (the identity). -/
abbrev gdeg (a : A) : Additive (Multiplicative A) := Additive.ofMul (Multiplicative.ofAdd a)

omit [Fintype A] [DecidableEq A] in
/-- A relation `a + b = g` of degrees, read in `A`. -/
theorem deg_add_eq {a b g : Additive (Multiplicative A)} (h : a + b = g) :
    deg a + deg b = deg g := h

omit [Fintype A] [DecidableEq A] in
/-- The degrees `a` and `g - a`, read in `GrFGModuleCat k (Multiplicative A)`. -/
theorem gdeg_add_sub (g : Additive (Multiplicative A)) (a : A) :
    gdeg a + gdeg (deg g - a) = g := add_sub_cancel a (deg g)

/-- The identity-on-objects functor from the model to the catalogued carrier. -/
abbrev toGroupGraded : GrVec k A β ⥤ GrFGModuleCat k (Multiplicative A) where
  obj X g := fib X (deg g)
  map f g := f (deg g)

/-- The identity-on-objects functor from the catalogued carrier to the model. -/
abbrev ofGroupGraded : GrFGModuleCat k (Multiplicative A) ⥤ GrVec k A β where
  obj X a := X (gdeg a)
  map f a := f (gdeg a)

omit [Fintype A] [DecidableEq A] in
/-- `ofGroupGraded` is a left inverse of `toGroupGraded` on the nose. -/
theorem toGroupGraded_comp_ofGroupGraded :
    toGroupGraded (β := β) ⋙ ofGroupGraded = 𝟭 (GrVec k A β) := rfl

omit [Fintype A] [DecidableEq A] in
/-- `ofGroupGraded` is a right inverse of `toGroupGraded` on the nose. -/
theorem ofGroupGraded_comp_toGroupGraded :
    ofGroupGraded ⋙ toGroupGraded (β := β) = 𝟭 (GrFGModuleCat k (Multiplicative A)) := rfl

/-- `GrVec k A β ≌ GrFGModuleCat k (Multiplicative A)`, an isomorphism of categories. -/
def equivalence : GrVec k A β ≌ GrFGModuleCat k (Multiplicative A) where
  functor := toGroupGraded
  inverse := ofGroupGraded
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- `toGroupGraded` is additive (the identity on morphisms). -/
instance : (toGroupGraded (β := β)).Additive where
  map_add := rfl

/-- `toGroupGraded` is `k`-linear (the identity on morphisms). -/
instance : Functor.Linear k (toGroupGraded (β := β)) where
  map_smul _ _ := rfl

/-- The summand inclusion `X a ⊗ Y b → (X ⊗ Y)_g` of the model, for `a + b = g`. -/
noncomputable def inclFib (X Y : A → FGModuleCat.{0} k) {a b g : A} (h : a + b = g) :
    X a ⊗[k] Y b →ₗ[k] tensorFib X Y g :=
  LinearMap.single k (fun c => X c ⊗[k] Y (g - c)) a ∘ₗ
    TensorProduct.map LinearMap.id (tr Y (eq_sub_of_add_eq' h))

/-- The summand inclusion `X a ⊗ Y b ⟶ (X ⊗ Y)_g` of the model, as a morphism. -/
noncomputable def inclHom (X Y : GrVec k A β) {a b g : Additive (Multiplicative A)}
    (h : a + b = g) :
    toGroupGraded.obj X a ⊗ toGroupGraded.obj Y b ⟶ toGroupGraded.obj (X ⊗ Y) g :=
  FGModuleCat.ofHom (inclFib (fib X) (fib Y) (deg_add_eq h))

/-- The projection `(X ⊗ Y)_g ⟶ X a ⊗ Y (g - a)` of the model, as a morphism. -/
noncomputable def projHom (X Y : GrVec k A β) (g : Additive (Multiplicative A)) (a : A) :
    toGroupGraded.obj (X ⊗ Y) g ⟶
      toGroupGraded.obj X (gdeg a) ⊗ toGroupGraded.obj Y (gdeg (deg g - a)) :=
  FGModuleCat.ofHom (LinearMap.proj (φ := fun c => X c ⊗[k] Y (deg g - c)) a)

/-- The comparison `∐_{a+b=g} X a ⊗ Y b → Π a, X a ⊗ Y (g - a)` on the fibre `g`. -/
noncomputable def μFib (X Y : GrVec k A β) (g : Additive (Multiplicative A)) :
    (toGroupGraded.obj X ⊗ toGroupGraded.obj Y) g ⟶ toGroupGraded.obj (X ⊗ Y) g :=
  tensorObjDesc fun _ _ h => inclHom X Y h

/-- The inverse comparison on the fibre `g`: `Σ_a` projection to `a`, then the summand `a`. -/
noncomputable def μInvFib (X Y : GrVec k A β) (g : Additive (Multiplicative A)) :
    toGroupGraded.obj (X ⊗ Y) g ⟶ (toGroupGraded.obj X ⊗ toGroupGraded.obj Y) g :=
  ∑ a : A, projHom X Y g a ≫
    ιTensorObj (toGroupGraded.obj X) (toGroupGraded.obj Y) (gdeg a) (gdeg (deg g - a)) g
      (gdeg_add_sub g a)

/-- `μ` on the summand `(a, b)` is the inclusion of the model. -/
@[reassoc]
theorem ι_μFib (X Y : GrVec k A β) {a b g : Additive (Multiplicative A)} (h : a + b = g) :
    ιTensorObj (toGroupGraded.obj X) (toGroupGraded.obj Y) a b g h ≫ μFib X Y g =
      inclHom X Y h :=
  ι_tensorObjDesc _ _ _ _

/-- `μ` on an element of the summand `(a, b)`. -/
theorem ι_μFib_apply (X Y : GrVec k A β) {a b g : Additive (Multiplicative A)} (h : a + b = g)
    (t : fib X (deg a) ⊗[k] fib Y (deg b)) :
    (μFib X Y g).hom.hom
      ((ιTensorObj (toGroupGraded.obj X) (toGroupGraded.obj Y) a b g h).hom.hom t) =
      (inclHom X Y h).hom.hom t :=
  congrArg (fun f => f.hom.hom t) (ι_μFib X Y h)

/-- The linear map of a finite sum of morphisms of `FGModuleCat k`. -/
theorem hom_hom_sum {ι : Type} {V W : FGModuleCat.{0} k} (s : Finset ι) (f : ι → (V ⟶ W)) :
    (∑ i ∈ s, f i).hom.hom = ∑ i ∈ s, (f i).hom.hom :=
  map_sum ({ toFun := fun f => f.hom.hom, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    (V ⟶ W) →+ (V →ₗ[k] W)) f s

omit [DecidableEq A] in
/-- A transport of the right factor is absorbed by the summand inclusion. -/
theorem whiskerLeft_eqToHom_ι (P Q : GrFGModuleCat k (Multiplicative A))
    {a b b' g : Additive (Multiplicative A)} (h' : b = b') (hb : a + b = g) (hb' : a + b' = g) :
    P a ◁ eqToHom (congrArg Q h') ≫ ιTensorObj P Q a b' g hb' = ιTensorObj P Q a b g hb := by
  subst h'
  simp

/-- The inclusion of the model on `x ⊗ y`: `x ⊗ y` in the component `a`. -/
theorem inclHom_apply (X Y : GrVec k A β) {a b g : Additive (Multiplicative A)}
    (h : a + b = g) (x : fib X (deg a)) (y : fib Y (deg b)) :
    (inclHom X Y h).hom.hom (x ⊗ₜ y) =
      Pi.single (M := fun c => X c ⊗[k] Y (deg g - c)) (deg a)
        (x ⊗ₜ tr (fib Y) (eq_sub_of_add_eq' (deg_add_eq h)) y) := by
  change (inclFib (fib X) (fib Y) (deg_add_eq h)) (x ⊗ₜ y) = _
  rw [inclFib, LinearMap.comp_apply, map_tmul]
  rfl

/-- The projection of the model reads off the component `a`. -/
theorem projHom_apply (X Y : GrVec k A β) (g : Additive (Multiplicative A)) (a : A)
    (v : ∀ c, fib X c ⊗[k] fib Y (deg g - c)) :
    (projHom X Y g a).hom.hom v = v a := rfl

/-- The inclusion of the summand `(a, g - a)` is `Pi.single a`. -/
theorem inclHom_gdeg_apply (X Y : GrVec k A β) (g : Additive (Multiplicative A)) (a : A)
    (t : fib X a ⊗[k] fib Y (deg g - a)) :
    (inclHom X Y (gdeg_add_sub g a)).hom.hom t =
      Pi.single (M := fun c => X c ⊗[k] Y (deg g - c)) a t := by
  change (inclFib (fib X) (fib Y) (deg_add_eq (gdeg_add_sub g a))) t = _
  rw [inclFib, LinearMap.comp_apply, tr_self, TensorProduct.map_id, LinearMap.id_apply]
  rfl

/-- The inclusion of the summand `(a, b)` followed by the projection to `a`. -/
theorem inclHom_projHom_same (X Y : GrVec k A β) {a b g : Additive (Multiplicative A)}
    (h : a + b = g) :
    inclHom X Y h ≫ projHom X Y g (deg a) = toGroupGraded.obj X a ◁
      eqToHom (congrArg (toGroupGraded.obj Y) (eq_sub_of_add_eq' (deg_add_eq h))) := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  change (projHom X Y g (deg a)).hom.hom ((inclHom X Y h).hom.hom (x ⊗ₜ y)) = _
  rw [inclHom_apply, projHom_apply, Pi.single_eq_same]
  rfl

/-- The inclusion of the summand `(a, b)` followed by the projection to `c ≠ a` is zero. -/
theorem inclHom_projHom_ne (X Y : GrVec k A β) {a b g : Additive (Multiplicative A)}
    (h : a + b = g) {c : A} (hc : c ≠ deg a) :
    inclHom X Y h ≫ projHom X Y g c = 0 := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  change (projHom X Y g c).hom.hom ((inclHom X Y h).hom.hom (x ⊗ₜ y)) = 0
  rw [inclHom_apply, projHom_apply, Pi.single_eq_of_ne hc]

/-- `μInvFib` is a left inverse of `μFib`. -/
theorem μFib_μInvFib (X Y : GrVec k A β) (g : Additive (Multiplicative A)) :
    μFib X Y g ≫ μInvFib X Y g = 𝟙 _ := by
  refine tensorObj_ext _ _ fun a b h => ?_
  rw [← Category.assoc, ι_μFib, μInvFib, Preadditive.comp_sum,
    Finset.sum_eq_single (deg a), ← Category.assoc, inclHom_projHom_same]
  · exact (whiskerLeft_eqToHom_ι (a := a) _ _
      (show b = gdeg (deg g - deg a) from eq_sub_of_add_eq' (deg_add_eq h)) h _).trans
      (Category.comp_id _).symm
  · intro c _ hc
    rw [← Category.assoc, inclHom_projHom_ne X Y h hc, zero_comp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `μInvFib` is a right inverse of `μFib`. -/
theorem μInvFib_μFib (X Y : GrVec k A β) (g : Additive (Multiplicative A)) :
    μInvFib X Y g ≫ μFib X Y g = 𝟙 _ := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  rw [μInvFib, Preadditive.sum_comp]
  simp only [Category.assoc]
  rw [Finset.sum_congr rfl fun d _ =>
    congrArg (projHom X Y g d ≫ ·) (ι_μFib X Y (gdeg_add_sub g d)), hom_hom_sum,
    LinearMap.sum_apply]
  change ∑ a : A, (inclHom X Y (gdeg_add_sub g a)).hom.hom ((projHom X Y g a).hom.hom v) = v
  exact (Finset.sum_congr rfl fun d _ => inclHom_gdeg_apply X Y g d (v d)).trans
    (Finset.univ_sum_single v)

/-- The associator of the model on summand inclusions, with all transports explicit. -/
theorem assocFib_incl (X Y Z : A → FGModuleCat.{0} k) {g a b c ab bc : A}
    (hab : a + b = ab) (hbc : b + c = bc) (h1 : ab + c = g) (h2 : a + bc = g)
    (p1 : b = ab - a) (p2 : c = g - ab) (p3 : bc = g - a) (p4 : c = bc - b)
    (x : X a) (y : Y b) (z : Z c) :
    assocFib X Y Z g (Pi.single ab (Pi.single a (x ⊗ₜ tr Y p1 y) ⊗ₜ tr Z p2 z)) =
      Pi.single a (x ⊗ₜ tr (tensorFib Y Z) p3 (Pi.single b (y ⊗ₜ tr Z p4 z))) := by
  subst hab hbc h1
  rw [CoherenceAux.assocFib_single, CoherenceAux.tr_tensorFib, CoherenceAux.single_tr]
  simp only [tr_tr]

/-- The comparison `F X ⊗ F Y ≅ F (X ⊗ Y)`, degreewise `μFib`. -/
noncomputable def μIso (X Y : GrVec k A β) :
    toGroupGraded.obj X ⊗ toGroupGraded.obj Y ≅ toGroupGraded.obj (X ⊗ Y) :=
  GradedObject.isoMk _ _ fun g =>
    { hom := μFib X Y g
      inv := μInvFib X Y g
      hom_inv_id := μFib_μInvFib X Y g
      inv_hom_id := μInvFib_μFib X Y g }

/-- Naturality of `μ` in the left variable. -/
theorem μIso_hom_natural_left {X Y : GrVec k A β} (f : X ⟶ Y) (X' : GrVec k A β) :
    toGroupGraded.map f ▷ toGroupGraded.obj X' ≫ (μIso Y X').hom =
      (μIso X X').hom ≫ toGroupGraded.map (f ▷ X') := by
  refine GradedObject.hom_ext _ _ fun g => tensorObj_ext _ _ fun a b h => ?_
  change ιTensorObj _ _ a b g h ≫ GradedObject.Monoidal.tensorHom _ (𝟙 _) g ≫ μFib Y X' g =
    ιTensorObj _ _ a b g h ≫ μFib X X' g ≫ _
  rw [ι_tensorHom_assoc, ι_μFib, ← Category.assoc, ι_μFib]
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  change (inclHom Y X' h).hom.hom ((f (deg a)).hom.hom x ⊗ₜ y) =
    tensorHomFib f (fun a => 𝟙 (fib X' a)) (deg g) ((inclHom X X' h).hom.hom (x ⊗ₜ y))
  rw [inclHom_apply, inclHom_apply]
  exact (CoherenceAux.tensorHomFib_single (X := fib X) (X' := fib Y) (Y := fib X')
    (Y' := fib X') f (fun a => 𝟙 _) (deg g) (deg a) x _).symm

/-- Naturality of `μ` in the right variable. -/
theorem μIso_hom_natural_right {X Y : GrVec k A β} (X' : GrVec k A β) (f : X ⟶ Y) :
    toGroupGraded.obj X' ◁ toGroupGraded.map f ≫ (μIso X' Y).hom =
      (μIso X' X).hom ≫ toGroupGraded.map (X' ◁ f) := by
  refine GradedObject.hom_ext _ _ fun g => tensorObj_ext _ _ fun a b h => ?_
  change ιTensorObj _ _ a b g h ≫ GradedObject.Monoidal.tensorHom (𝟙 _) _ g ≫ μFib X' Y g =
    ιTensorObj _ _ a b g h ≫ μFib X' X g ≫ _
  rw [ι_tensorHom_assoc, ι_μFib, ← Category.assoc, ι_μFib]
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
  change (inclHom X' Y h).hom.hom (x ⊗ₜ (f (deg b)).hom.hom y) =
    tensorHomFib (fun a => 𝟙 (fib X' a)) f (deg g) ((inclHom X' X h).hom.hom (x ⊗ₜ y))
  rw [inclHom_apply, inclHom_apply]
  refine (congrArg (Pi.single (deg a)) (congrArg (x ⊗ₜ ·) ?_)).trans
    (CoherenceAux.tensorHomFib_single (X := fib X') (X' := fib X') (Y := fib X)
    (Y' := fib Y) (fun a => 𝟙 _) f (deg g) (deg a) x _).symm
  exact (MonoidalAux.tr_nat (X := fib X) (Y := fib Y) f _ y).symm

/-- Associativity of `μ` against the two associators. -/
theorem associativity (X Y Z : GrVec k A β) :
    (μIso X Y).hom ▷ toGroupGraded.obj Z ≫ (μIso (X ⊗ Y) Z).hom ≫
        toGroupGraded.map (α_ X Y Z).hom =
      (α_ (toGroupGraded.obj X) (toGroupGraded.obj Y) (toGroupGraded.obj Z)).hom ≫
        toGroupGraded.obj X ◁ (μIso Y Z).hom ≫ (μIso X (Y ⊗ Z)).hom := by
  refine GradedObject.hom_ext _ _ fun g => tensorObj₃'_ext _ _ fun a b c h => ?_
  change ιTensorObj₃' _ _ _ a b c g h ≫ GradedObject.Monoidal.tensorHom _ (𝟙 _) g ≫
      μFib (X ⊗ Y) Z g ≫ _ =
    ιTensorObj₃' _ _ _ a b c g h ≫ (GradedObject.Monoidal.associator _ _ _).hom g ≫
      GradedObject.Monoidal.tensorHom (𝟙 _) _ g ≫ μFib X (Y ⊗ Z) g
  rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃_eq _ _ _ a b c g h (b + c) rfl,
    ιTensorObj₃'_eq _ _ _ a b c g h (a + b) rfl]
  rw [Category.assoc, Category.assoc, ι_tensorHom_assoc, ι_tensorHom_assoc, ι_μFib_assoc,
    ι_μFib]
  refine FGModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
  change assocFib (fib X) (fib Y) (fib Z) (deg g) ((inclHom (X ⊗ Y) Z h).hom.hom
      ((μFib X Y (a + b)).hom.hom ((ιTensorObj (toGroupGraded.obj X) (toGroupGraded.obj Y) a b
        (a + b) rfl).hom.hom (x ⊗ₜ y)) ⊗ₜ z)) =
    (inclHom X (Y ⊗ Z) ((add_assoc a b c).symm.trans h)).hom.hom
      (x ⊗ₜ (μFib Y Z (b + c)).hom.hom
        ((ιTensorObj (toGroupGraded.obj Y) (toGroupGraded.obj Z) b c (b + c) rfl).hom.hom
          (y ⊗ₜ z)))
  rw [ι_μFib_apply, ι_μFib_apply, inclHom_apply, inclHom_apply, inclHom_apply, inclHom_apply]
  exact assocFib_incl (fib X) (fib Y) (fib Z) rfl rfl (deg_add_eq h)
    ((add_assoc (deg a) (deg b) (deg c)).symm.trans (deg_add_eq h)) _ _ _ _ x y z

/-- The decidable equality on degrees built into the unit of `GrFGModuleCat`. -/
noncomputable abbrev unitDecEq : DecidableEq (Additive (Multiplicative A)) :=
  @instDecidableEqAdditive (Multiplicative A) fun a b => Classical.propDecidable (a = b)

/-- `k ≅ k^{PLift P}` for a true proposition `P`. -/
noncomputable def lineIso {P : Prop} (h : P) :
    𝟙_ (FGModuleCat.{0} k) ≅ FGModuleCat.of k (PLift P → k) :=
  haveI : Unique (PLift P) := ⟨⟨⟨h⟩⟩, fun _ => rfl⟩
  (LinearEquiv.funUnique (PLift P) k k).symm.toFGModuleCatIso

/-- `k^{PLift P}` is a zero object of `FGModuleCat` for a false proposition `P`. -/
theorem isZero_line {P : Prop} (h : ¬P) :
    IsZero (FGModuleCat.of k (PLift P → k) : FGModuleCat.{0} k) := by
  have : IsEmpty (PLift P) := ⟨fun ⟨h'⟩ => h h'⟩
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun f => FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩⟩⟩
  · rw [Subsingleton.elim x 0, map_zero, map_zero]
  · exact Subsingleton.elim _ _

/-- The unit comparison `𝟙_g ≅ (Z0 g → k)` on the fibre `g`. -/
noncomputable def εFib (g : Additive (Multiplicative A)) :
    (𝟙_ (GrFGModuleCat k (Multiplicative A))) g ≅
      toGroupGraded.obj (𝟙_ (GrVec k A β)) g :=
  letI := unitDecEq (A := A)
  if h : g = 0 then
    GradedObject.singleObjApplyIsoOfEq (C := FGModuleCat.{0} k) 0 (𝟙_ _) g h ≪≫ lineIso h
  else
    (GradedObject.isInitialSingleObjApply (C := FGModuleCat.{0} k) 0 (𝟙_ _) g h).isZero.iso
      (isZero_line h)

/-- The unit comparison in degree `0`. -/
theorem εFib_of_eq {g : Additive (Multiplicative A)} (h : g = 0) :
    εFib (k := k) (β := β) g = (letI := unitDecEq (A := A)
      GradedObject.singleObjApplyIsoOfEq (C := FGModuleCat.{0} k) 0 (𝟙_ _) g h ≪≫
        lineIso h) :=
  dif_pos h

/-- The unit comparison `𝟙 ≅ F 𝟙`. -/
noncomputable def εIso :
    𝟙_ (GrFGModuleCat k (Multiplicative A)) ≅ toGroupGraded.obj (𝟙_ (GrVec k A β)) :=
  GradedObject.isoMk _ _ fun g => εFib g

/-- The unit comparison in degree `0`, after `𝟙_ ≅ tensorUnit 0`, is `k ≅ k^{Z0 0}`. -/
theorem tensorUnit₀_inv_εIso_hom : letI := unitDecEq (A := A)
    (GradedObject.Monoidal.tensorUnit₀ (C := FGModuleCat.{0} k)).inv ≫
      (εIso (k := k) (β := β)).hom 0 = (lineIso (rfl : (0 : A) = 0)).hom := by
  change _ ≫ (εFib 0).hom = _
  rw [εFib_of_eq rfl, Iso.trans_hom]
  exact Iso.inv_hom_id_assoc _ _

omit [Fintype A] in
/-- The left unitor of the model on `1 ⊗ x` in the component `0`. -/
theorem leftUnitorFib_incl (X : A → FGModuleCat.{0} k) (g : A) (p : g = g - 0) (x : X g) :
    leftUnitorFib X g (Pi.single 0 ((fun _ => (1 : k)) ⊗ₜ tr X p x)) = x := by
  rw [CoherenceAux.leftUnitorFib_single, dif_pos rfl, one_smul, tr_tr]
  rfl

omit [Fintype A] [DecidableEq A] in
/-- Transport in the unit of the model, evaluated at a point. -/
theorem tr_unitFib_apply {a b : A} (p : a = b) (f : Z0 a → k) (i : Z0 b) :
    tr (fun c => (unitFib c : FGModuleCat.{0} k)) p f i = f ⟨p.trans i.down⟩ := by
  subst p; rfl

omit [Fintype A] in
/-- The right unitor of the model on `x ⊗ 1` in the component `g`. -/
theorem rightUnitorFib_incl (X : A → FGModuleCat.{0} k) (g : A) (p : 0 = g - g) (x : X g) :
    rightUnitorFib X g (Pi.single g (x ⊗ₜ tr (fun a => unitFib a) p (fun _ => (1 : k)))) =
      x := by
  rw [CoherenceAux.rightUnitorFib_single, dif_pos rfl, tr_unitFib_apply, one_smul]
  rfl

/-- Left unitality of `(ε, μ)`, against the inverse left unitor. -/
theorem left_unitality_inv (X : GrVec k A β) :
    (λ_ (toGroupGraded.obj X)).inv ≫ εIso.hom ▷ toGroupGraded.obj X ≫
      (μIso (𝟙_ (GrVec k A β)) X).hom ≫ toGroupGraded.map (λ_ X).hom = 𝟙 _ := by
  let := unitDecEq (A := A)
  refine GradedObject.hom_ext _ _ fun g => ?_
  change (λ_ (fib X (deg g))).inv ≫
      (GradedObject.Monoidal.tensorUnit₀ (C := FGModuleCat.{0} k)).inv ▷ fib X (deg g) ≫
      ιTensorObj (𝟙_ (GrFGModuleCat k (Multiplicative A))) (toGroupGraded.obj X) 0 g g
        (zero_add g) ≫ GradedObject.Monoidal.tensorHom εIso.hom (𝟙 _) g ≫
      μFib (𝟙_ (GrVec k A β)) X g ≫ (λ_ X).hom (deg g) = 𝟙 _
  rw [ι_tensorHom_assoc, ι_μFib_assoc]
  refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have e : ((εIso (k := k) (β := β)).hom 0).hom.hom
      ((GradedObject.Monoidal.tensorUnit₀ (C := FGModuleCat.{0} k)).inv.hom.hom 1) =
      (lineIso (rfl : (0 : A) = 0)).hom.hom 1 :=
    congrArg (fun f => f.hom.hom (1 : k)) (tensorUnit₀_inv_εIso_hom (k := k) (β := β))
  change leftUnitorFib (fib X) (deg g) ((inclHom (𝟙_ (GrVec k A β)) X (zero_add g)).hom.hom
    ((εIso.hom 0).hom.hom
      ((GradedObject.Monoidal.tensorUnit₀ (C := FGModuleCat.{0} k)).inv.hom.hom 1) ⊗ₜ x)) = x
  rw [e, inclHom_apply]
  exact leftUnitorFib_incl (fib X) (deg g) _ x

/-- Right unitality of `(ε, μ)`, against the inverse right unitor. -/
theorem right_unitality_inv (X : GrVec k A β) :
    (ρ_ (toGroupGraded.obj X)).inv ≫ toGroupGraded.obj X ◁ εIso.hom ≫
      (μIso X (𝟙_ (GrVec k A β))).hom ≫ toGroupGraded.map (ρ_ X).hom = 𝟙 _ := by
  let := unitDecEq (A := A)
  refine GradedObject.hom_ext _ _ fun g => ?_
  change (ρ_ (fib X (deg g))).inv ≫
      fib X (deg g) ◁ (GradedObject.Monoidal.tensorUnit₀ (C := FGModuleCat.{0} k)).inv ≫
      ιTensorObj (toGroupGraded.obj X) (𝟙_ (GrFGModuleCat k (Multiplicative A))) g 0 g
        (add_zero g) ≫ GradedObject.Monoidal.tensorHom (𝟙 _) εIso.hom g ≫
      μFib X (𝟙_ (GrVec k A β)) g ≫ (ρ_ X).hom (deg g) = 𝟙 _
  rw [ι_tensorHom_assoc, ι_μFib_assoc]
  refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have e : ((εIso (k := k) (β := β)).hom 0).hom.hom
      ((GradedObject.Monoidal.tensorUnit₀ (C := FGModuleCat.{0} k)).inv.hom.hom 1) =
      (lineIso (rfl : (0 : A) = 0)).hom.hom 1 :=
    congrArg (fun f => f.hom.hom (1 : k)) (tensorUnit₀_inv_εIso_hom (k := k) (β := β))
  change rightUnitorFib (fib X) (deg g) ((inclHom X (𝟙_ (GrVec k A β)) (add_zero g)).hom.hom
    (x ⊗ₜ (εIso.hom 0).hom.hom
      ((GradedObject.Monoidal.tensorUnit₀ (C := FGModuleCat.{0} k)).inv.hom.hom 1))) = x
  rw [e, inclHom_apply]
  exact rightUnitorFib_incl (fib X) (deg g) _ x

/-- `toGroupGraded` is monoidal: `μ` is `μIso`, `ε` is `εIso`. -/
noncomputable def coreMonoidal : (toGroupGraded (β := β)).CoreMonoidal where
  εIso := εIso
  μIso := μIso
  μIso_hom_natural_left := μIso_hom_natural_left
  μIso_hom_natural_right := μIso_hom_natural_right
  associativity := associativity
  left_unitality X := (((Iso.inv_comp_eq _).1 (left_unitality_inv X)).trans
    (Category.comp_id _)).symm
  right_unitality X := (((Iso.inv_comp_eq _).1 (right_unitality_inv X)).trans
    (Category.comp_id _)).symm

/-- The monoidal structure of `toGroupGraded`. -/
noncomputable instance : (toGroupGraded (β := β)).Monoidal := coreMonoidal.toMonoidal

/-- The line `δ_x` of the model on the fibre `g`, against `GrFGModuleCat.simple`. -/
noncomputable def simpleFib (x : A) (g : Additive (Multiplicative A)) :
    (toGroupGraded (β := β)).obj (simpleObj x) g ≅
      GrFGModuleCat.simple k (Multiplicative.ofAdd x) g :=
  if h : deg g = x then
    (lineIso h).symm ≪≫ (GradedObject.singleObjApplyIsoOfEq (C := FGModuleCat.{0} k)
      (Additive.ofMul (Multiplicative.ofAdd x)) (𝟙_ _) g h).symm
  else
    (isZero_line h).iso (GradedObject.isInitialSingleObjApply (C := FGModuleCat.{0} k)
      (Additive.ofMul (Multiplicative.ofAdd x)) (𝟙_ _) g h).isZero

/-- `toGroupGraded` sends the line `δ_x` to `GrFGModuleCat.simple (ofAdd x)`. -/
noncomputable def simpleIso (x : A) :
    (toGroupGraded (β := β)).obj (simpleObj x) ≅
      GrFGModuleCat.simple k (Multiplicative.ofAdd x) :=
  GradedObject.isoMk _ _ (simpleFib x)

/-- The monoidal structure of the functor of `equivalence`. -/
noncomputable instance : (equivalence (β := β)).functor.Monoidal := coreMonoidal.toMonoidal

/-- The monoidal structure of the inverse of `equivalence` (Mathlib's `inverseMonoidal`). -/
noncomputable instance : (equivalence (β := β)).inverse.Monoidal :=
  (equivalence (β := β)).inverseMonoidal

/-- The `μ` of the inverse functor (Mathlib's `inverseMonoidal`) is `μIso⁻¹`. -/
theorem inverse_μ (V W : GrFGModuleCat k (Multiplicative A)) :
    Functor.LaxMonoidal.μ (equivalence (β := β)).inverse V W =
      ofGroupGraded.map ((μIso (ofGroupGraded.obj V) (ofGroupGraded.obj W)).inv) := by
  change @Functor.LaxMonoidal.μ _ _ _ _ _ _ _
    (equivalence (β := β)).toAdjunction.rightAdjointLaxMonoidal V W = _
  rw [Adjunction.rightAdjointLaxMonoidal_μ, Adjunction.homEquiv_unit]
  change 𝟙 _ ≫ ofGroupGraded.map ((μIso (ofGroupGraded.obj V) (ofGroupGraded.obj W)).inv) ≫
    ofGroupGraded.map (𝟙 V ⊗ₘ 𝟙 W) = _
  have e : (𝟙 V ⊗ₘ 𝟙 W) = 𝟙 (V ⊗ W) := MonoidalCategory.id_tensorHom_id V W
  exact (Category.id_comp _).trans ((congrArg (_ ≫ ofGroupGraded.map ·) e).trans
    (Category.comp_id _))

/-- The braiding of the model, carried to `GrFGModuleCat` through `μIso`. -/
noncomputable def braidingIsoD (V W : GrFGModuleCat k (Multiplicative A)) : V ⊗ W ≅ W ⊗ V :=
  μIso (β := β) (ofGroupGraded.obj V) (ofGroupGraded.obj W) ≪≫
    toGroupGraded.mapIso (β_ (ofGroupGraded.obj V) (ofGroupGraded.obj W)) ≪≫
    (μIso (ofGroupGraded.obj W) (ofGroupGraded.obj V)).symm

/-- The inverse functor carries `braidingIsoD` to the braiding of the model. -/
theorem inverse_braidingIsoD (V W : GrFGModuleCat k (Multiplicative A)) :
    Functor.LaxMonoidal.μ (equivalence (β := β)).inverse V W ≫
      (equivalence (β := β)).inverse.map (braidingIsoD (β := β) V W).hom =
    (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (equivalence (β := β)).inverse W V := by
  rw [inverse_μ, inverse_μ]
  have e : (μIso (β := β) (ofGroupGraded.obj V) (ofGroupGraded.obj W)).inv ≫
      (braidingIsoD (β := β) V W).hom =
      toGroupGraded.map (β_ (ofGroupGraded.obj V) (ofGroupGraded.obj W)).hom ≫
        (μIso (ofGroupGraded.obj W) (ofGroupGraded.obj V)).inv :=
    Iso.inv_hom_id_assoc _ _
  exact (ofGroupGraded.map_comp _ _).symm.trans ((congrArg ofGroupGraded.map e).trans
    (ofGroupGraded.map_comp _ _))

/-- The braiding of `GrFGModuleCat k (Multiplicative A)` carried from `GrVec k A β`. -/
@[instance_reducible]
noncomputable def braidedCategory (β : Bichar k A) :
    BraidedCategory (GrFGModuleCat k (Multiplicative A)) :=
  BraidedCategory.ofFaithful (equivalence (β := β)).inverse (braidingIsoD (β := β))
    inverse_braidingIsoD

/-- The braiding of the model on `x ⊗ y`, `x` in degree `a`, `y` in degree `a'`. -/
theorem braidFib_incl (b : A → A → k) (X Y : A → FGModuleCat.{0} k) {a a' g : A}
    (h : a + a' = g) (x : X a) (y : Y a') :
    braidFib b X Y g (Pi.single a (x ⊗ₜ tr Y (eq_sub_of_add_eq' h) y)) =
      b a a' • Pi.single a' (y ⊗ₜ tr X (eq_sub_of_add_eq' ((add_comm a' a).trans h)) x) := by
  subst h
  refine (BraidingAux.braidFib_m2 b x (tr Y _ y)).trans ?_
  rw [BraidingAux.m2_congr _ _ (add_sub_cancel_left a a')]
  congr 1
  · rw [add_sub_cancel_left]
  · simp only [tr_tr]
    rfl

/-- The inclusion of the model followed by `μ⁻¹` is the summand inclusion. -/
theorem inclHom_μInvFib (X Y : GrVec k A β) {a b g : Additive (Multiplicative A)}
    (h : a + b = g) :
    inclHom X Y h ≫ μInvFib X Y g =
      ιTensorObj (toGroupGraded.obj X) (toGroupGraded.obj Y) a b g h := by
  rw [← ι_μFib, Category.assoc, μFib_μInvFib]
  exact Category.comp_id _

/-- The carried braiding on the summand `(a, b)`: `β(a, b) • flip`. -/
theorem ι_braidingIsoD (X Y : GrVec k A β) (a b c : Additive (Multiplicative A)) (h : a + b = c) :
    ιTensorObj (toGroupGraded.obj X) (toGroupGraded.obj Y) a b c h ≫
      (braidingIsoD (β := β) (toGroupGraded.obj X) (toGroupGraded.obj Y)).hom c =
    β.toFun (deg a) (deg b) • ((β_ (fib X (deg a)) (fib Y (deg b))).hom ≫
      ιTensorObj (toGroupGraded.obj Y) (toGroupGraded.obj X) b a c ((add_comm b a).trans h)) := by
  have key : inclHom X Y h ≫ (toGroupGraded.map (β_ X Y).hom) c =
      β.toFun (deg a) (deg b) • ((β_ (fib X (deg a)) (fib Y (deg b))).hom ≫
        inclHom Y X ((add_comm b a).trans h)) := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    change braidFib β.toFun (fib X) (fib Y) (deg c) ((inclHom X Y h).hom.hom (x ⊗ₜ y)) =
      β.toFun (deg a) (deg b) • (inclHom Y X ((add_comm b a).trans h)).hom.hom (y ⊗ₜ x)
    rw [inclHom_apply, inclHom_apply]
    exact braidFib_incl β.toFun (fib X) (fib Y) (deg_add_eq h) x y
  change ιTensorObj _ _ a b c h ≫ μFib X Y c ≫ (toGroupGraded.map (β_ X Y).hom) c ≫
    μInvFib Y X c = _
  rw [ι_μFib_assoc, ← Category.assoc, key, Linear.smul_comp, Category.assoc, inclHom_μInvFib]

/-- The bicharacter of the model given by a bicharacter `A → Â` with values in `kˣ`. -/
def _root_.CategoryTheory.GradedVec.Bichar.ofAddChar (χ : AddChar A (AddChar A kˣ)) :
    Bichar k A where
  toFun x y := ((χ x y : kˣ) : k)
  map_add_left x x' y := by rw [AddChar.map_add_eq_mul, AddChar.mul_apply, Units.val_mul]
  map_add_right x y y' := by rw [AddChar.map_add_eq_mul, Units.val_mul]
  map_zero_left y := by rw [AddChar.map_zero_eq_one, AddChar.one_apply, Units.val_one]
  map_zero_right x := by rw [AddChar.map_zero_eq_one, Units.val_one]

/-- The braiding of the model for `χ`, carried to `GrFGModuleCat`, is a bicharacter braiding:
`c(δ_a, δ_b) = χ(a, b) · flip`. -/
noncomputable def bicharacterBraiding (χ : AddChar A (AddChar A kˣ)) :
    GroupGradedVec.BicharacterBraiding k A χ where
  braided := braidedCategory (Bichar.ofAddChar χ)
  ι_braiding V W a b c h :=
    ι_braidingIsoD (β := Bichar.ofAddChar χ) (ofGroupGraded.obj V) (ofGroupGraded.obj W) a b c h

end CategoryTheory.GradedVec.Comparison
