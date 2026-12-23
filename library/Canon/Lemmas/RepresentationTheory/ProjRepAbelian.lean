import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# Projective representations form an abelian category

The category `ProjRep k L ψ` of finite-dimensional `ψ`-projective representations of a group `L`
over a field `k` has kernels, cokernels, a zero object and binary biproducts, all computed on the
underlying vector spaces, and the functor to `k`-modules that forgets the action preserves them
and reflects isomorphisms. Hence the category is abelian.
-/

open CategoryTheory Limits

namespace RepresentationTheory.ProjRep

universe w u₁ u

variable {k : Type w} [Field k] {L : Type u₁} [Group L] {ψ : L × L → kˣ}

/-- An invertible operator is injective. -/
theorem gl_injective {V : Type u} [AddCommGroup V] [Module k V]
    (T : LinearMap.GeneralLinearGroup k V) : Function.Injective (T : V →ₗ[k] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k V T).injective

/-- An invertible operator is surjective. -/
theorem gl_surjective {V : Type u} [AddCommGroup V] [Module k V]
    (T : LinearMap.GeneralLinearGroup k V) : Function.Surjective (T : V →ₗ[k] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k V T).surjective

/-- The restriction of an invertible operator to an invariant subspace of a finite-dimensional
space, which is invertible. -/
noncomputable def glRestrict {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : LinearMap.GeneralLinearGroup k V) (p : Submodule k V)
    (hp : ∀ v ∈ p, (T : V →ₗ[k] V) v ∈ p) : LinearMap.GeneralLinearGroup k p :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofInjectiveEndo ((T : V →ₗ[k] V).restrict hp) (fun _ _ h =>
      Subtype.ext (gl_injective T (congrArg Subtype.val h))))

/-- The restriction of an invertible operator to an invariant subspace acts as the operator. -/
@[simp] theorem glRestrict_apply {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : LinearMap.GeneralLinearGroup k V) (p : Submodule k V)
    (hp : ∀ v ∈ p, (T : V →ₗ[k] V) v ∈ p) (x : p) :
    ((glRestrict T p hp : p →ₗ[k] p) x : V) = (T : V →ₗ[k] V) x := rfl

/-- The operator induced by an invertible operator on the quotient by an invariant subspace of a
finite-dimensional space, which is invertible. -/
noncomputable def glQuot {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : LinearMap.GeneralLinearGroup k V) (p : Submodule k V)
    (hp : p ≤ p.comap (T : V →ₗ[k] V)) : LinearMap.GeneralLinearGroup k (V ⧸ p) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.ofInjectiveEndo (p.mapQ p (T : V →ₗ[k] V) hp)
      (LinearMap.injective_iff_surjective.mpr (fun y => by
        obtain ⟨v, rfl⟩ := p.mkQ_surjective y
        obtain ⟨u, rfl⟩ := gl_surjective T v
        exact ⟨p.mkQ u, rfl⟩)))

/-- The operator induced on the quotient takes the class of `v` to the class of the image of `v`. -/
@[simp] theorem glQuot_apply {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : LinearMap.GeneralLinearGroup k V) (p : Submodule k V)
    (hp : p ≤ p.comap (T : V →ₗ[k] V)) (v : V) :
    (glQuot T p hp : (V ⧸ p) →ₗ[k] (V ⧸ p)) (p.mkQ v) = p.mkQ ((T : V →ₗ[k] V) v) := rfl

variable {X Y : ProjRep.{w, u₁, u} k L ψ}

/-- The linear map of a composite of morphisms is the composite of the linear maps. -/
@[simp] theorem comp_toLinearMap {Z : ProjRep.{w, u₁, u} k L ψ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

/-- The linear map of the zero morphism is zero. -/
@[simp] theorem zero_toLinearMap : (0 : X ⟶ Y).toLinearMap = 0 := rfl

/-- The linear map of an identity morphism is the identity. -/
@[simp] theorem id_toLinearMap : (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id := rfl

/-- The kernel of a morphism of projective representations is stable under the action of the
group. -/
theorem ker_stable (f : X ⟶ Y) (g : L) :
    ∀ v ∈ LinearMap.ker f.toLinearMap, (X.ρ.toFun g : X.V →ₗ[k] X.V) v ∈
      LinearMap.ker f.toLinearMap := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [f.comm, hv, map_zero]

/-- The kernel of a morphism of projective representations, with the restricted action. -/
noncomputable def kerObj (f : X ⟶ Y) : ProjRep.{w, u₁, u} k L ψ where
  V := LinearMap.ker f.toLinearMap
  ρ := { toFun := fun g => glRestrict (X.ρ.toFun g) _ (ker_stable f g)
         map_mul := fun g h => by
           ext x
           have := LinearMap.congr_fun (X.ρ.map_mul g h) (x : X.V)
           simpa using this }

/-- The inclusion of the kernel. -/
noncomputable def kerι (f : X ⟶ Y) : kerObj f ⟶ X :=
  ⟨(LinearMap.ker f.toLinearMap).subtype, fun _ _ => rfl⟩

/-- The inclusion of the kernel followed by the morphism is zero. -/
theorem kerι_comp (f : X ⟶ Y) : kerι f ≫ f = 0 :=
  Hom.ext (LinearMap.ext fun x => x.2)

/-- The kernel of the underlying linear map is a kernel in the category. -/
theorem nonempty_isLimit_kerι (f : X ⟶ Y) :
    Nonempty (IsLimit (KernelFork.ofι (kerι f) (kerι_comp f))) := ⟨
  KernelFork.IsLimit.ofι _ _
    (fun {W} e he => ⟨e.toLinearMap.codRestrict _ (fun w => by
        have := congrArg (fun z : W ⟶ Y => z.toLinearMap w) he
        simpa using this),
      fun g v => Subtype.ext (e.comm g v)⟩)
    (fun e he => rfl)
    (fun {W} e he m hm => by
      apply Hom.ext
      ext w
      have := congrArg (fun z : W ⟶ X => z.toLinearMap w) hm
      apply Subtype.ext
      exact this)⟩

/-- The range of a morphism of projective representations is stable under the action of the
group. -/
theorem range_stable (f : X ⟶ Y) (g : L) :
    LinearMap.range f.toLinearMap ≤
      (LinearMap.range f.toLinearMap).comap (Y.ρ.toFun g : Y.V →ₗ[k] Y.V) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(X.ρ.toFun g : X.V →ₗ[k] X.V) x, f.comm g x⟩

/-- The cokernel of a morphism of projective representations, with the induced action. -/
noncomputable def cokerObj (f : X ⟶ Y) : ProjRep.{w, u₁, u} k L ψ where
  V := Y.V ⧸ LinearMap.range f.toLinearMap
  ρ := { toFun := fun g => glQuot (Y.ρ.toFun g) _ (range_stable f g)
         map_mul := fun g h => by
           ext x
           have := LinearMap.congr_fun (Y.ρ.map_mul g h) x
           simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
             Module.End.mul_apply, glQuot_apply]
           exact congrArg _ this }

/-- The projection onto the cokernel. -/
noncomputable def cokerπ (f : X ⟶ Y) : Y ⟶ cokerObj f :=
  ⟨(LinearMap.range f.toLinearMap).mkQ, fun _ _ => rfl⟩

/-- A morphism followed by the projection onto its cokernel is zero. -/
theorem comp_cokerπ (f : X ⟶ Y) : f ≫ cokerπ f = 0 :=
  Hom.ext (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)

/-- The cokernel of the underlying linear map is a cokernel in the category. -/
theorem nonempty_isColimit_cokerπ (f : X ⟶ Y) :
    Nonempty (IsColimit (CokernelCofork.ofπ (cokerπ f) (comp_cokerπ f))) := ⟨
  CokernelCofork.IsColimit.ofπ _ _
    (fun {W} e he => ⟨(LinearMap.range f.toLinearMap).liftQ e.toLinearMap (by
        rintro _ ⟨x, rfl⟩
        have := congrArg (fun z : X ⟶ W => z.toLinearMap x) he
        simpa using this),
      fun g v => by
        obtain ⟨y, rfl⟩ := (LinearMap.range f.toLinearMap).mkQ_surjective v
        exact e.comm g y⟩)
    (fun e he => rfl)
    (fun {W} e he m hm => by
      apply Hom.ext
      apply Submodule.linearMap_qext
      exact congrArg Hom.toLinearMap hm)⟩

instance instHasKernels : HasKernels (ProjRep.{w, u₁, u} k L ψ) :=
  ⟨fun f => ⟨⟨⟨_, (nonempty_isLimit_kerι f).some⟩⟩⟩⟩

instance instHasCokernels : HasCokernels (ProjRep.{w, u₁, u} k L ψ) :=
  ⟨fun f => ⟨⟨⟨_, (nonempty_isColimit_cokerπ f).some⟩⟩⟩⟩

instance instHasZeroObject : HasZeroObject (ProjRep.{w, u₁, u} k L ψ) :=
  let O : ProjRep.{w, u₁, u} k L ψ :=
    { V := PUnit.{u + 1}
      ρ := { toFun := fun _ => 1
             map_mul := fun _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _ } }
  have h : IsZero O :=
    { unique_to := fun Y => ⟨{ default := 0, uniq := fun f => Hom.ext (LinearMap.ext fun x => by
        change f.toLinearMap x = 0
        rw [show x = 0 from Subsingleton.elim (α := PUnit.{u + 1}) x 0, map_zero]) }⟩
      unique_from := fun Y => ⟨{ default := 0, uniq := fun f => Hom.ext (LinearMap.ext fun _ =>
        Subsingleton.elim (α := PUnit.{u + 1}) _ _) }⟩ }
  h.hasZeroObject

/-- The direct sum of two projective representations. -/
noncomputable def prodObj (X Y : ProjRep.{w, u₁, u} k L ψ) : ProjRep.{w, u₁, u} k L ψ where
  V := X.V × Y.V
  ρ := { toFun := fun g => LinearMap.GeneralLinearGroup.ofLinearEquiv
           (LinearEquiv.prodCongr
             (LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (X.ρ.toFun g))
             (LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (Y.ρ.toFun g)))
         map_mul := fun g h => LinearMap.ext fun v => Prod.ext
           (LinearMap.congr_fun (X.ρ.map_mul g h) v.1)
           (LinearMap.congr_fun (Y.ρ.map_mul g h) v.2) }

instance instHasBinaryBiproducts : HasBinaryBiproducts (ProjRep.{w, u₁, u} k L ψ) :=
  ⟨fun X Y =>
    let b : BinaryBicone X Y :=
      { pt := prodObj X Y
        fst := ⟨LinearMap.fst k X.V Y.V, fun _ _ => rfl⟩
        snd := ⟨LinearMap.snd k X.V Y.V, fun _ _ => rfl⟩
        inl := ⟨LinearMap.inl k X.V Y.V, fun g _ =>
          Prod.ext rfl (map_zero (Y.ρ.toFun g : Y.V →ₗ[k] Y.V)).symm⟩
        inr := ⟨LinearMap.inr k X.V Y.V, fun g _ =>
          Prod.ext (map_zero (X.ρ.toFun g : X.V →ₗ[k] X.V)).symm rfl⟩
        inl_fst := Hom.ext (LinearMap.ext fun _ => rfl)
        inl_snd := Hom.ext (LinearMap.ext fun _ => rfl)
        inr_fst := Hom.ext (LinearMap.ext fun _ => rfl)
        inr_snd := Hom.ext (LinearMap.ext fun _ => rfl) }
    HasBinaryBiproduct.mk ⟨b, isBinaryBilimitOfTotal _
      (Hom.ext (LinearMap.ext fun v => Prod.ext (add_zero v.1) (zero_add v.2)))⟩⟩

instance instHasFiniteProducts : HasFiniteProducts (ProjRep.{w, u₁, u} k L ψ) :=
  hasFiniteProducts_of_has_binary_and_terminal

instance instAbelian : Abelian (ProjRep.{w, u₁, u} k L ψ) :=
  let F : ProjRep.{w, u₁, u} k L ψ ⥤ ModuleCat.{u} k :=
    { obj := fun X => ModuleCat.of k X.V
      map := fun f => ModuleCat.ofHom f.toLinearMap }
  haveI : F.PreservesZeroMorphisms := { map_zero := fun _ _ => rfl }
  haveI : ∀ {X Y : ProjRep.{w, u₁, u} k L ψ} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) F := fun f =>
    preservesLimit_of_preserves_limit_cone (nonempty_isLimit_kerι f).some
      ((KernelFork.isLimitMapConeEquiv _ F).symm (ModuleCat.kernelIsLimit (F.map f)))
  haveI : ∀ {X Y : ProjRep.{w, u₁, u} k L ψ} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) F := fun f =>
    preservesColimit_of_preserves_colimit_cocone (nonempty_isColimit_cokerπ f).some
      ((CokernelCofork.isColimitMapCoconeEquiv _ F).symm
        (ModuleCat.cokernelIsColimit (F.map f)))
  haveI : F.ReflectsIsomorphisms :=
    { reflects := fun {X Y} f hf => by
        have hb : Function.Bijective f.toLinearMap :=
          ConcreteCategory.bijective_of_isIso (F.map f)
        let E := LinearEquiv.ofBijective f.toLinearMap hb
        refine ⟨⟨⟨E.symm.toLinearMap, fun g y => E.injective ?_⟩,
          Hom.ext (LinearMap.ext fun x => by simp [E]),
          Hom.ext (LinearMap.ext fun y => by simp [E])⟩⟩
        simp [E, f.comm] }
  haveI : ∀ {X Y : ProjRep.{w, u₁, u} k L ψ} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := fun f => by
    have : IsIso (F.map (Abelian.coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso F f).hom]
      infer_instance
    exact isIso_of_reflects_iso _ F
  Abelian.ofCoimageImageComparisonIsIso

end RepresentationTheory.ProjRep
