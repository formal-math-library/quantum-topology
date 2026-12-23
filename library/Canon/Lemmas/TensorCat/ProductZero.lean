/-
Deligne tensor products of bimodule categories, functors and transformations that are zero.
-/
import Mathlib
import Canon.Lemmas.TensorCat.ActionExact
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.FiniteModules.TensorHom
import Canon.TensorCat.TC.Subcategory

/-!
# Deligne tensor products that are zero

A Deligne tensor product is zero exactly when one of its two factors is. This is proved for the
products `f ⊠ g` of morphisms of finite linear abelian categories
(`TensorCat.IsDeligneTensorProduct.map_eq_zero_iff`), and for the monoidal product of the
3-category of finite tensor categories:

* `TensorCat.FinBimodCat.ExternalProduct.forall_isZero_iff`: for finite bimodule categories;
* `TensorCat.SubThreeCat.IsProductTransformation.eq_zero_iff`: for bimodule transformations, and,
  with identity transformations, for bimodule functors.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v

section HomTensor

open MonoidalCategory Opposite

variable {k : Type w} [Field k] {K : Type v} [Field K]
variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C]
variable {D : Type (v + 1)} [Category.{v} D] [Preadditive D]

/-- Restriction of the scalars of a linear category. -/
private noncomputable abbrev linearOfRingHom (e : K →+* k) (C : Type (v + 1)) [Category.{v} C]
    [Preadditive C] [Linear k C] : Linear K C where
  homModule X Y := Module.compHom (X ⟶ Y) e
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (e r) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (e r) g

/-- The opposite of a linear category, with restricted scalars. -/
private noncomputable abbrev linearOp (k : Type w) [Field k] (K : Type v) [Field K] [Algebra k K]
    (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear K C] : Linear k Cᵒᵖ where
  homModule X Y :=
    { smul := fun c φ => (algebraMap k K c • φ.unop).op
      one_smul := fun φ => by
        change (algebraMap k K 1 • φ.unop).op = φ
        rw [map_one, one_smul]
        rfl
      mul_smul := fun a b φ => by
        change (algebraMap k K (a * b) • φ.unop).op =
          (algebraMap k K a • (algebraMap k K b • φ.unop)).op
        rw [map_mul, mul_smul]
      smul_zero := fun a => by
        change (algebraMap k K a • (0 : unop Y ⟶ unop X)).op = 0
        rw [smul_zero]
        rfl
      smul_add := fun a φ ψ => by
        change (algebraMap k K a • (φ.unop + ψ.unop)).op =
          (algebraMap k K a • φ.unop + algebraMap k K a • ψ.unop).op
        rw [smul_add]
      add_smul := fun a b φ => by
        change (algebraMap k K (a + b) • φ.unop).op =
          (algebraMap k K a • φ.unop + algebraMap k K b • φ.unop).op
        rw [map_add, add_smul]
      zero_smul := fun φ => by
        change (algebraMap k K 0 • φ.unop).op = 0
        rw [map_zero, zero_smul]
        rfl }
  smul_comp X Y Z r φ ψ := by
    change (ψ.unop ≫ (algebraMap k K r • φ.unop)).op =
      (algebraMap k K r • (ψ.unop ≫ φ.unop)).op
    rw [Linear.comp_smul]
  comp_smul X Y Z φ r ψ := by
    change ((algebraMap k K r • ψ.unop) ≫ φ.unop).op =
      (algebraMap k K r • (ψ.unop ≫ φ.unop)).op
    rw [Linear.smul_comp]

private noncomputable abbrev linearOpModule (k : Type w) [Field k] (K : Type v) [Field K]
    [Algebra k K] : Linear k (ModuleCat.{v} K)ᵒᵖ :=
  linearOp k K (ModuleCat.{v} K)

attribute [local instance] linearOpModule

private theorem isRightExactLinear_map_zero [Linear k C] [Linear k D] {G : C ⥤ D}
    (hG : IsRightExactLinear k G) (x y : C) : G.map (0 : x ⟶ y) = 0 := by
  obtain ⟨_, _⟩ := hG
  first
    | exact G.map_zero _ _
    | (have h := G.map_smul (0 : k) (0 : x ⟶ y)
       rwa [zero_smul, zero_smul] at h)

private theorem isRightExactLinear_rightOp [Algebra k K] [Linear k C] (G : Cᵒᵖ ⥤ ModuleCat.{v} K)
    [G.Additive] [PreservesFiniteLimits G]
    (h : ∀ (x y : C) (c : k) (f : x ⟶ y), G.map (c • f).op = algebraMap k K c • G.map f.op) :
    IsRightExactLinear k G.rightOp := by
  have : PreservesFiniteColimits G.rightOp := preservesFiniteColimits_rightOp G
  have : G.rightOp.Additive := inferInstance
  have : Functor.Linear k G.rightOp := ⟨fun f c => congrArg Quiver.Hom.op (h _ _ c f)⟩
  refine ⟨?_, ?_, ?_⟩ <;> infer_instance

private theorem preservesFiniteLimits_tensorLeft (X : ModuleCat.{v} K) :
    PreservesFiniteLimits (tensorLeft X) := by
  have h : (∀ S : ShortComplex (ModuleCat.{v} K), S.Exact → (S.map (tensorLeft X)).Exact) ↔
      (PreservesFiniteLimits (tensorLeft X) ∧ PreservesFiniteColimits (tensorLeft X)) :=
    (tensorLeft X).exact_tfae.out 1 3
  refine (h.1 fun S hS => ?_).1
  apply Module.Flat.lTensor_shortComplex_exact
  exact hS

private theorem preservesFiniteLimits_tensorRight (X : ModuleCat.{v} K) :
    PreservesFiniteLimits (tensorRight X) := by
  have h : (∀ S : ShortComplex (ModuleCat.{v} K), S.Exact → (S.map (tensorRight X)).Exact) ↔
      (PreservesFiniteLimits (tensorRight X) ∧ PreservesFiniteColimits (tensorRight X)) :=
    (tensorRight X).exact_tfae.out 1 3
  refine (h.1 fun S hS => ?_).1
  apply Module.Flat.rTensor_shortComplex_exact
  exact hS

private theorem preservesFiniteLimits_linearYoneda [Linear K C] (x : C) :
    PreservesFiniteLimits ((linearYoneda K C).obj x) := by
  have : PreservesLimits
      ((linearYoneda K C).obj x ⋙ forget₂ (ModuleCat.{v} K) AddCommGrpCat.{v}) :=
    inferInstanceAs (PreservesLimits (preadditiveYoneda.obj x))
  have : ReflectsLimits (forget₂ (ModuleCat.{v} K) AddCommGrpCat.{v}) := by
    first
      | infer_instance
      | exact reflectsLimits_of_reflectsIsomorphisms
  have : PreservesLimits ((linearYoneda K C).obj x) :=
    preservesLimits_of_reflects_of_preserves _ (forget₂ (ModuleCat.{v} K) AddCommGrpCat.{v})
  infer_instance

private theorem linearYoneda_map_smul [Algebra k K] [Linear k C] [Linear K C]
    (hC : ∀ (x y : C) (c : k) (f : x ⟶ y), algebraMap k K c • f = c • f) (z x y : C) (c : k)
    (f : x ⟶ y) : ((linearYoneda K C).obj z).map (c • f).op =
      algebraMap k K c • ((linearYoneda K C).obj z).map f.op :=
  ModuleCat.hom_ext (LinearMap.ext fun (h : y ⟶ z) => by
    change (c • f) ≫ h = algebraMap k K c • (f ≫ h)
    rw [Linear.smul_comp, hC])

/-- The tensor product of two contravariant functors to vector spaces. -/
private noncomputable def homTensor (A : Cᵒᵖ ⥤ ModuleCat.{v} K) (B : Dᵒᵖ ⥤ ModuleCat.{v} K) :
    C ⥤ D ⥤ (ModuleCat.{v} K)ᵒᵖ where
  obj m := (B ⋙ tensorLeft (A.obj (op m))).rightOp
  map f :=
    { app := fun n => (A.map f.op ▷ B.obj (op n)).op
      naturality := fun _ _ g =>
        congrArg Quiver.Hom.op (whisker_exchange (A.map f.op) (B.map g.op)).symm }
  map_id m := NatTrans.ext (funext fun n => Quiver.Hom.unop_inj (by
    change A.map (𝟙 (op m)) ▷ B.obj (op n) = 𝟙 _
    rw [A.map_id, id_whiskerRight]))
  map_comp f g := NatTrans.ext (funext fun n => Quiver.Hom.unop_inj (by
    change A.map (g.op ≫ f.op) ▷ B.obj (op n) =
      A.map g.op ▷ B.obj (op n) ≫ A.map f.op ▷ B.obj (op n)
    rw [A.map_comp, comp_whiskerRight]))

private theorem homTensor_obj [Algebra k K] [Linear k D] (A : Cᵒᵖ ⥤ ModuleCat.{v} K)
    (B : Dᵒᵖ ⥤ ModuleCat.{v} K) [B.Additive] [PreservesFiniteLimits B]
    (hB : ∀ (x y : D) (c : k) (f : x ⟶ y), B.map (c • f).op = algebraMap k K c • B.map f.op)
    (m : C) : IsRightExactLinear k ((homTensor A B).obj m) := by
  have := preservesFiniteLimits_tensorLeft (A.obj (op m))
  have : PreservesFiniteLimits (B ⋙ tensorLeft (A.obj (op m))) := comp_preservesFiniteLimits _ _
  exact isRightExactLinear_rightOp (B ⋙ tensorLeft (A.obj (op m))) fun x y c f =>
    (congrArg (fun t => A.obj (op m) ◁ t) (hB x y c f)).trans
      (MonoidalLinear.whiskerLeft_smul _ _ _)

private theorem homTensor_flip_obj [Algebra k K] [Linear k C] (A : Cᵒᵖ ⥤ ModuleCat.{v} K)
    (B : Dᵒᵖ ⥤ ModuleCat.{v} K) [A.Additive] [PreservesFiniteLimits A]
    (hA : ∀ (x y : C) (c : k) (f : x ⟶ y), A.map (c • f).op = algebraMap k K c • A.map f.op)
    (n : D) : IsRightExactLinear k ((homTensor A B).flip.obj n) := by
  have := preservesFiniteLimits_tensorRight (B.obj (op n))
  have : PreservesFiniteLimits (A ⋙ tensorRight (B.obj (op n))) := comp_preservesFiniteLimits _ _
  exact isRightExactLinear_rightOp (A ⋙ tensorRight (B.obj (op n))) fun x y c f =>
    (congrArg (fun t => t ▷ B.obj (op n)) (hA x y c f)).trans
      (MonoidalLinear.smul_whiskerRight _ _ _)

end HomTensor

section Morphisms

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Transformations of right exact linear functors out of a Deligne tensor product agree if they
agree at the products of objects. -/
private theorem IsDeligneTensorProduct.natTrans_ext {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) {L : Type (v + 1)} [Category.{v} L] [i : Preadditive L]
    [Linear k L] (hL : ∃ a : Abelian L, a.toPreadditive = i) {G G' : P ⥤ L}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G') {θ θ' : G ⟶ G'}
    (h : ∀ (m : M) (n : N), θ.app ((T.obj m).obj n) = θ'.app ((T.obj m).obj n)) : θ = θ' := by
  obtain ⟨a, rfl⟩ := hL
  obtain ⟨h₁, _, h₂⟩ := hT
  have := h₂ L
  let X : ObjectProperty.FullSubcategory (C := P ⥤ L) (IsRightExactLinear k) := ⟨G, hG⟩
  let Y : ObjectProperty.FullSubcategory (C := P ⥤ L) (IsRightExactLinear k) := ⟨G', hG'⟩
  let b : X ⟶ Y := ObjectProperty.homMk θ
  let b' : X ⟶ Y := ObjectProperty.homMk θ'
  have h3 : (postcompBilinear k L T h₁).map b = (postcompBilinear k L T h₁).map b' :=
    ObjectProperty.hom_ext _ (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => h m n)))
  exact congrArg (fun t : X ⟶ Y => t.hom) ((postcompBilinear k L T h₁).map_injective h3)

/-- A Deligne tensor product has only zero objects if all products of objects are zero. -/
private theorem IsDeligneTensorProduct.isZero_of_isZero_obj {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) (h : ∀ (m : M) (n : N), IsZero ((T.obj m).obj n)) (p : P) :
    IsZero p := by
  have hP : IsRightExactLinear k (𝟭 P) := by refine ⟨?_, ?_, ?_⟩ <;> infer_instance
  have hT' := hT
  obtain ⟨_, hL, _⟩ := hT'
  have h1 : 𝟙 (𝟭 P) = 0 := hT.natTrans_ext hL hP hP fun m n => (h m n).eq_of_src _ _
  rw [IsZero.iff_id_eq_zero]
  exact congrArg (fun t => t.app p) h1

/-- If the Deligne tensor product of two morphisms is zero, then so is their image under each
bilinear functor that is right exact in both variables. -/
private theorem IsDeligneTensorProduct.bilinear_map_eq_zero {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) {L : Type (v + 1)} [Category.{v} L] [Abelian L]
    [Linear k L] (F : M ⥤ N ⥤ L) (h₁ : ∀ m, IsRightExactLinear k (F.obj m))
    (h₂ : ∀ n, IsRightExactLinear k (F.flip.obj n)) {m m' : M} {n n' : N} (f : m ⟶ m')
    (g : n ⟶ n') (h : (T.map f).app n ≫ (T.obj m').map g = 0) :
    (F.map f).app n ≫ (F.obj m').map g = 0 := by
  obtain ⟨h3, _, h4⟩ := hT
  have := h4 L
  obtain ⟨G, ⟨i⟩⟩ : ∃ G, Nonempty ((postcompBilinear k L T h3).obj G ≅ ⟨F, by
      first
        | exact ⟨h₁, h₂⟩
        | exact ⟨h₂, h₁⟩
        | exact And.intro h₁ h₂
        | exact And.intro h₂ h₁
        | (constructor <;> intro x <;> first | exact h₁ x | exact h₂ x)⟩) :=
    ⟨_, ⟨(postcompBilinear k L T h3).objObjPreimageIso _⟩⟩
  obtain ⟨t, n1, n2, s, hs⟩ : ∃ t : ∀ (a : M) (b : N),
      G.obj.obj ((T.obj a).obj b) ⟶ (F.obj a).obj b,
      G.obj.map ((T.map f).app n) ≫ t m' n = t m n ≫ (F.map f).app n ∧
      G.obj.map ((T.obj m').map g) ≫ t m' n' = t m' n ≫ (F.obj m').map g ∧
      ∃ s : (F.obj m).obj n ⟶ G.obj.obj ((T.obj m).obj n), s ≫ t m n = 𝟙 _ :=
    ⟨fun a b => (i.hom.hom.app a).app b,
      congrArg (fun u => u.app n) (i.hom.hom.naturality f),
      (i.hom.hom.app m').naturality g,
      (i.inv.hom.app m).app n,
      congrArg (fun u => (u.hom.app m).app n) i.inv_hom_id⟩
  have e4 : t m n ≫ (F.map f).app n ≫ (F.obj m').map g = 0 := by
    rw [← Category.assoc, ← n1, Category.assoc, ← n2, ← Category.assoc, ← Functor.map_comp, h,
      isRightExactLinear_map_zero G.property, zero_comp]
  calc (F.map f).app n ≫ (F.obj m').map g
      = (s ≫ t m n) ≫ (F.map f).app n ≫ (F.obj m').map g := by rw [hs, Category.id_comp]
    _ = 0 := by rw [Category.assoc, e4, comp_zero]

section

open MonoidalCategory Opposite

attribute [local instance] linearOpModule

private theorem IsDeligneTensorProduct.eq_zero_or_eq_zero (K : Type v) [Field K] [Algebra k K]
    [Linear K M] [Linear K N]
    (hM : ∀ (x y : M) (c : k) (f : x ⟶ y), algebraMap k K c • f = c • f)
    (hN : ∀ (x y : N) (c : k) (f : x ⟶ y), algebraMap k K c • f = c • f)
    {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) {m m' : M} {n n' : N} (f : m ⟶ m')
    (g : n ⟶ n') (h : (T.map f).app n ≫ (T.obj m').map g = 0) : f = 0 ∨ g = 0 := by
  have := preservesFiniteLimits_linearYoneda (K := K) m'
  have := preservesFiniteLimits_linearYoneda (K := K) n'
  have h1 := hT.bilinear_map_eq_zero
    (homTensor ((linearYoneda K M).obj m') ((linearYoneda K N).obj n'))
    (homTensor_obj _ _ (linearYoneda_map_smul hN n'))
    (homTensor_flip_obj _ _ (linearYoneda_map_smul hM m')) f g h
  have h3 : (((linearYoneda K M).obj m').obj (op m') ◁ ((linearYoneda K N).obj n').map g.op) ≫
      (((linearYoneda K M).obj m').map f.op ▷ ((linearYoneda K N).obj n').obj (op n)) = 0 :=
    congrArg Quiver.Hom.unop h1
  let z : TensorProduct K (m' ⟶ m') (n' ⟶ n') := 𝟙 m' ⊗ₜ[K] 𝟙 n'
  have h4 : (f ≫ 𝟙 m') ⊗ₜ[K] (g ≫ 𝟙 n') = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h3) z
  rw [Category.comp_id, Category.comp_id] at h4
  refine or_iff_not_imp_right.2 fun hg => ?_
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (n ⟶ n'), φ g ≠ 0 := by
    by_contra! h'
    exact hg ((Module.forall_dual_apply_eq_zero_iff K g).1 h')
  have h' := congrArg (fun z => TensorProduct.rid K (m ⟶ m') (LinearMap.lTensor _ φ z)) h4
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h'
  exact (smul_eq_zero.1 h').resolve_left hφ

end

/-- The Deligne tensor product of two morphisms is zero exactly when one of them is. -/
theorem IsDeligneTensorProduct.map_eq_zero_iff {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (T.map f).app n ≫ (T.obj m').map g = 0 ↔ f = 0 ∨ g = 0 := by
  refine ⟨fun h => or_iff_not_imp_right.2 fun hg => ?_, ?_⟩
  · have hinj : Function.Injective (fun c : k => c • g) := fun c d hcd => by
      have h0 : (c - d) • g = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hcd
      exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hg)
    obtain ⟨K, ⟨E⟩⟩ : ∃ K : Type v, Nonempty (K ≃ k) :=
      ⟨_, ⟨(Equiv.ofInjective _ hinj).symm⟩⟩
    obtain ⟨_, ⟨e⟩⟩ : ∃ _ : Field K, Nonempty (K ≃+* k) := ⟨E.field, ⟨E.ringEquiv⟩⟩
    letI : Algebra k K := e.symm.toRingHom.toAlgebra
    letI : Linear K M := linearOfRingHom e.toRingHom M
    letI : Linear K N := linearOfRingHom e.toRingHom N
    refine (IsDeligneTensorProduct.eq_zero_or_eq_zero K (fun x y c f => ?_) (fun x y c f => ?_)
      hT f g h).resolve_right hg
    · change e (e.symm c) • f = c • f
      rw [e.apply_symm_apply]
    · change e (e.symm c) • f = c • f
      rw [e.apply_symm_apply]
  · obtain ⟨⟨a, b⟩, _, _⟩ := hT
    rintro (rfl | rfl)
    · have h0 : (T.map (0 : m ⟶ m')).app n = 0 := by
        first
          | exact isRightExactLinear_map_zero (G := T.flip.obj n) (b n) m m'
          | exact isRightExactLinear_map_zero (G := T.flip.obj n) (a n) m m'
      rw [h0, zero_comp]
    · have h0 : (T.obj m').map (0 : n ⟶ n') = 0 := by
        first
          | exact isRightExactLinear_map_zero (a m') n n'
          | exact isRightExactLinear_map_zero (b m') n n'
      rw [h0, comp_zero]

/-- The Deligne tensor product of two objects is zero exactly when one of them is. -/
theorem IsDeligneTensorProduct.isZero_obj_iff {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (m : M) (n : N) : IsZero ((T.obj m).obj n) ↔ IsZero m ∨ IsZero n := by
  have h := hT.map_eq_zero_iff (𝟙 m) (𝟙 n)
  rw [T.map_id, NatTrans.id_app, (T.obj m).map_id, Category.comp_id] at h
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, h]

end Morphisms

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, w, w + 1} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P P' : FinBimodCat k A B}

/-- The Deligne tensor product of two finite bimodule categories has only zero objects exactly
when one of the two has. -/
theorem FinBimodCat.ExternalProduct.forall_isZero_iff (E : ExternalProduct M N TA TB P) :
    (∀ p : P.carrier, IsZero p) ↔
      (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n := by
  refine ⟨fun h => or_iff_not_imp_right.2 fun hN m => ?_, fun h => ?_⟩
  · obtain ⟨n, hn⟩ := not_forall.1 hN
    exact ((E.isDeligneTensorProduct.isZero_obj_iff m n).1 (h _)).resolve_right hn
  · exact E.isDeligneTensorProduct.isZero_of_isZero_obj fun m n =>
      (E.isDeligneTensorProduct.isZero_obj_iff m n).2 (h.imp (fun h => h m) fun h => h n)

/-- The Deligne tensor product of two bimodule transformations is zero exactly when one of them
is. -/
theorem SubThreeCat.IsProductTransformation.eq_zero_iff
    {E : FinBimodCat.ExternalProduct M N TA TB P}
    {E' : FinBimodCat.ExternalProduct M' N' TA TB P'} {F F' : M ⟶ M'} {G G' : N ⟶ N'}
    {H H' : P ⟶ P'} {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F' G' H'}
    {α : F ⟶ F'} {β : G ⟶ G'} {γ : H ⟶ H'} (h : IsProductTransformation E E' e e' α β γ) :
    (∀ p, γ.1.app p = 0) ↔ (∀ m, α.1.app m = 0) ∨ ∀ n, β.1.app n = 0 := by
  have key : ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((E.functor.obj m).obj n) = 0 ↔ α.1.app m = 0 ∨ β.1.app n = 0 := fun m n => by
    rw [← E'.isDeligneTensorProduct.map_eq_zero_iff (α.1.app m) (β.1.app n)]
    constructor
    · intro h0
      have h1 := h.2.2 m n
      rw [h0, zero_comp] at h1
      exact (cancel_epi (e m n).hom).1 (h1.symm.trans comp_zero.symm)
    · intro h0
      have h1 := h.2.2 m n
      rw [h0, comp_zero] at h1
      exact (cancel_mono (e' m n).hom).1 (h1.trans zero_comp.symm)
  refine ⟨fun h0 => or_iff_not_imp_right.2 fun hβ m => ?_, fun h0 => ?_⟩
  · obtain ⟨n, hn⟩ := not_forall.1 hβ
    exact ((key m n).1 (h0 _)).resolve_right hn
  · have h1 : γ.1 = 0 := E.isDeligneTensorProduct.natTrans_ext P'.isFiniteAbelian.abelian
      H.isRightExactLinear H'.isRightExactLinear fun m n =>
        (key m n).2 (h0.imp (fun h => h m) fun h => h n)
    exact fun p => congrArg (fun t => t.app p) h1

end TensorCat
