import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Actions of finitely generated modules by extension of scalars

A monoidal functor `C ⥤ D` makes `D` a category with an action of `C`. For a homomorphism
`R → S` of commutative algebras over a field `k`, extension of scalars lets finitely generated
`R`-modules act on finitely generated `S`-modules.
-/

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxMonoidal (μ ε)
open Functor.OplaxMonoidal (δ η)

namespace Canon.ModuleActions

section Restrict

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- The action of `C` on `D` through a monoidal functor. -/
@[instance_reducible]
def restrictAction (F : C ⥤ D) [F.Monoidal] : MonoidalLeftAction C D :=
  letI := endofunctorMonoidalCategory D
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop D D)

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The action through a linear monoidal functor is bilinear on morphisms. -/
theorem restrictAction_bilinear (F : C ⥤ D) [F.Monoidal] [F.Additive] [Functor.Linear k F] :
    letI := restrictAction F
    (∀ {c c' : C} (f g : c ⟶ c') (d : D), (f + g) ⊵ₗ d = f ⊵ₗ d + g ⊵ₗ d) ∧
      (∀ (r : k) {c c' : C} (f : c ⟶ c') (d : D), (r • f) ⊵ₗ d = r • f ⊵ₗ d) ∧
      (∀ (c : C) {d d' : D} (f g : d ⟶ d'), c ⊴ₗ (f + g) = c ⊴ₗ f + c ⊴ₗ g) ∧
      (∀ (r : k) (c : C) {d d' : D} (f : d ⟶ d'), c ⊴ₗ (r • f) = r • c ⊴ₗ f) :=
  let := restrictAction F
  ⟨fun f g d => by
      change F.map (f + g) ▷ d = F.map f ▷ d + F.map g ▷ d
      rw [F.map_add, MonoidalPreadditive.add_whiskerRight],
    fun r _ _ f d => by
      change F.map (r • f) ▷ d = r • (F.map f ▷ d)
      rw [Functor.Linear.map_smul, MonoidalLinear.smul_whiskerRight],
    fun _ _ _ f g => MonoidalPreadditive.whiskerLeft_add f g,
    fun r c _ _ f => MonoidalLinear.whiskerLeft_smul (F.obj c) r f⟩

end Restrict

end Canon.ModuleActions

namespace Canon.ModuleActions

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Extension of scalars of finitely generated modules. -/
noncomputable def baseChange : FGModuleCat.{u} R ⥤ FGModuleCat.{u} S :=
  (ModuleCat.isFG S).lift ((ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars.{u, u, u} f) fun M => by
    let := f.toAlgebra
    have : Module.Finite R M.obj := M.property
    exact Module.Finite.base_change R S M.obj

noncomputable instance : (baseChange f).Monoidal :=
  let G := (ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars.{u, u, u} f
  Functor.CoreMonoidal.toMonoidal
    { εIso := (ModuleCat.isFG S).isoMk (Functor.Monoidal.εIso G)
      μIso := fun X Y => (ModuleCat.isFG S).isoMk (Functor.Monoidal.μIso G X Y)
      μIso_hom_natural_left := fun g Z =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.μ_natural_left G g Z)
      μIso_hom_natural_right := fun Z g =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.μ_natural_right G Z g)
      associativity := fun X Y Z =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.associativity G X Y Z)
      left_unitality := fun X =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.left_unitality G X)
      right_unitality := fun X =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.right_unitality G X) }

instance : (baseChange f).Additive where
  map_add :=
    haveI : (ModuleCat.extendScalars.{u, u, u} f).Additive :=
      (ModuleCat.extendRestrictScalarsAdj.{u} f).left_adjoint_additive
    ObjectProperty.hom_ext _ ((ModuleCat.extendScalars.{u, u, u} f).map_add)

instance preservesFiniteColimits_baseChange [IsNoetherianRing R] :
    PreservesFiniteColimits (baseChange f) :=
  ⟨fun J _ _ => by
    have : PreservesColimitsOfShape J (baseChange f ⋙ (ModuleCat.isFG S).ι) := by
      have : PreservesColimitsOfShape J (ModuleCat.isFG R).ι :=
        inferInstanceAs (PreservesColimitsOfShape J
          (forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)))
      have h : PreservesColimitsOfSize.{0, 0} (ModuleCat.extendScalars.{u, u, u} f) :=
        (ModuleCat.extendRestrictScalarsAdj.{u} f).leftAdjoint_preservesColimits
      have : PreservesColimitsOfShape J (ModuleCat.extendScalars.{u, u, u} f) :=
        h.preservesColimitsOfShape
      exact inferInstanceAs
        (PreservesColimitsOfShape J ((ModuleCat.isFG R).ι ⋙ ModuleCat.extendScalars.{u, u, u} f))
    exact preservesColimitsOfShape_of_reflects_of_preserves (baseChange f)
      (ModuleCat.isFG S).ι⟩

instance preservesFiniteColimits_tensorRight (V : FGModuleCat.{u} S) :
    PreservesFiniteColimits (tensorRight V) :=
  ⟨fun J _ _ => by
    have : PreservesColimitsOfShape J (tensorRight V ⋙ (ModuleCat.isFG S).ι) := by
      have : PreservesColimitsOfShape J (ModuleCat.isFG S).ι :=
        inferInstanceAs (PreservesColimitsOfShape J
          (forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)))
      have : PreservesColimitsOfShape J (tensorRight V.obj) :=
        preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V.obj)
      exact inferInstanceAs
        (PreservesColimitsOfShape J ((ModuleCat.isFG S).ι ⋙ tensorRight V.obj))
    exact preservesColimitsOfShape_of_reflects_of_preserves (tensorRight V)
      (ModuleCat.isFG S).ι⟩

omit f in
open TensorProduct in
theorem one_tmul_mul_eq_zero [Algebra R S] {a : R} (h : algebraMap R S a = 0) (c : R) :
    (1 : S) ⊗ₜ[R] (c * a) = 0 := by
  rw [mul_comm, ← smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, h, zero_mul,
    TensorProduct.zero_tmul]

end BaseChange

section Algebra

open scoped ModuleCat

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B]

theorem baseChange_linear (g : A →ₐ[k] B) : Functor.Linear k (baseChange g.toRingHom) where
  map_smul {X Y} l r := by
    let := g.toRingHom.toAlgebra
    refine ObjectProperty.hom_ext _ (ModuleCat.ExtendScalars.hom_ext fun x => ?_)
    change (1 : B) ⊗ₜ[A] ((algebraMap k A r) • (l.hom x : Y.obj)) =
      (algebraMap k B r) • ((1 : B) ⊗ₜ[A] (l.hom x : Y.obj))
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    change (g (algebraMap k A r) * 1) ⊗ₜ[A] _ = (algebraMap k B r * 1) ⊗ₜ[A] _
    rw [g.commutes]

section Length

variable [Module.Finite k A]

theorem finite_module (X : FGModuleCat.{u} A) : Module.Finite k X.obj :=
  haveI : Module.Finite A X.obj := X.property
  Module.Finite.trans A X.obj

theorem injective_of_mono {X Y : FGModuleCat.{u} A} (φ : X ⟶ Y) [Mono φ] :
    Function.Injective φ.hom.hom := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  let g : FGModuleCat.of A A ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton A X.obj m)
  have hg : g ≫ φ = 0 := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    change φ.hom.hom ((1 : A) • m) = 0
    rw [one_smul, hm]
  have h0 : g = 0 := by rwa [← cancel_mono φ, zero_comp]
  have h1 : (1 : A) • m = 0 := congrArg (fun t : FGModuleCat.of A A ⟶ X => t.hom.hom (1 : A)) h0
  rwa [one_smul] at h1

theorem finrank_lt_of_mono {X Y : FGModuleCat.{u} A} (φ : X ⟶ Y) [Mono φ] (h : ¬ IsIso φ) :
    Module.finrank k X.obj < Module.finrank k Y.obj := by
  have := finite_module (k := k) X
  have := finite_module (k := k) Y
  let ψ : X.obj →ₗ[k] Y.obj := φ.hom.hom.restrictScalars k
  have hinj : Function.Injective ψ := injective_of_mono φ
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun he => h ?_
  have hsurj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  have : IsIso ((ModuleCat.isFG A).ι.map φ) :=
    (LinearEquiv.ofBijective φ.hom.hom ⟨hinj, hsurj⟩).toModuleIso.isIso_hom
  exact isIso_of_fully_faithful (ModuleCat.isFG A).ι φ

theorem isLocallyFinite_fgModuleCat [IsNoetherianRing A] : IsLocallyFinite k
    (FGModuleCat.{u} A) where
  finiteDimensional_hom X Y := by
    have := finite_module (k := k) X
    have := finite_module (k := k) Y
    exact FiniteDimensional.of_injective
      ({ toFun := fun φ => φ.hom.hom.restrictScalars k
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : (X ⟶ Y) →ₗ[k] (X.obj →ₗ[k] Y.obj))
      fun φ φ' h => ObjectProperty.hom_ext _
        (ModuleCat.hom_ext (LinearMap.ext fun x => (LinearMap.congr_fun h x :)))
  hasFiniteLength X := by
    let d : Subobject X → ℕ := fun T => Module.finrank k (T : FGModuleCat.{u} A).obj
    have hd : StrictMono d := fun T T' h =>
      finrank_lt_of_mono (T.ofLE T' h.le) fun _ =>
        h.ne (Subobject.eq_of_comm (asIso (T.ofLE T' h.le)) (Subobject.ofLE_arrow h.le))
    refine ⟨⟨hd.wellFoundedLT⟩, ⟨StrictAnti.wellFoundedGT
      (f := fun T : Subobject X => d ⊤ - d T) fun T T' h => ?_⟩⟩
    exact Nat.sub_lt_sub_left ((hd h).trans_le (hd.monotone le_top)) (hd h)

end Length

theorem monoidalLinear_fgModuleCat : MonoidalLinear k (FGModuleCat.{u} A) where
  whiskerLeft_smul X Y Z r f := ObjectProperty.hom_ext _ (ModuleCat.MonoidalCategory.tensor_ext
    fun (x : X.obj) (y : Y.obj) => by
      change x ⊗ₜ[A] ((algebraMap k A r) • (f.hom.hom y : Z.obj)) =
        (algebraMap k A r) • (x ⊗ₜ[A] (f.hom.hom y : Z.obj))
      rw [TensorProduct.tmul_smul])
  smul_whiskerRight r Y Z f X := ObjectProperty.hom_ext _ (ModuleCat.MonoidalCategory.tensor_ext
    fun (y : Y.obj) (x : X.obj) => by
      change ((algebraMap k A r) • (f.hom.hom y : Z.obj)) ⊗ₜ[A] x =
        (algebraMap k A r) • ((f.hom.hom y : Z.obj) ⊗ₜ[A] x)
      rw [TensorProduct.smul_tmul'])

end Algebra

end Canon.ModuleActions

namespace Canon.ModuleActions

section Semisimple

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [IsSemisimpleCategory C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- An additive functor out of a semisimple category is left exact. -/
theorem preservesFiniteLimits_of_isSemisimple (G : C ⥤ D) [G.Additive] :
    PreservesFiniteLimits G :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono G).2 fun S hS => by
    have := hS.mono_f
    obtain ⟨r, hr⟩ := exists_retract_of_mono S.f
    have := ((ShortComplex.Splitting.ofExactOfRetraction S hS.exact r.r (hr ▸ r.retract)
      hS.epi_g).map G).shortExact
    exact ⟨this.exact, this.mono_f⟩

end Semisimple

section DualNumber

variable (k : Type u) [Field k]

/-- The dual numbers have no idempotent killed by `ε` other than zero. -/
theorem eq_zero_of_eps_mul {e : DualNumber k} (h : DualNumber.eps * e = 0) (h' : e * e = e) :
    e = 0 := by
  have h1 : e.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd h
  have h2 : e.fst * e.snd + e.fst * e.snd = e.snd := by
    simpa [mul_comm] using congrArg TrivSqZeroExt.snd h'
  rw [h1, zero_mul, add_zero] at h2
  exact TrivSqZeroExt.ext h1 h2.symm

theorem eps_ne_zero : (DualNumber.eps : DualNumber k) ≠ 0 := fun h =>
  one_ne_zero (α := k) (by simpa using congrArg TrivSqZeroExt.snd h)

/-- An element killed by `ε` is a multiple of `ε`. -/
theorem eq_smul_eps {y : DualNumber k} (h : y * DualNumber.eps = 0) :
    y = algebraMap k (DualNumber k) y.snd * DualNumber.eps := by
  have h0 : y.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd h
  ext <;> simp [h0, TrivSqZeroExt.algebraMap_eq_inl]

theorem finite_dualNumber : Module.Finite k (DualNumber k) :=
  Module.Finite.of_surjective
    ((Algebra.linearMap k (DualNumber k)).coprod (TrivSqZeroExt.inrHom k k))
    fun x => ⟨(x.fst, x.snd), by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]⟩

theorem isNoetherianRing_dualNumber : IsNoetherianRing (DualNumber k) :=
  haveI := finite_dualNumber k
  isNoetherian_of_tower k inferInstance

/-- Finitely generated modules over the dual numbers act on vector spaces through their reductions
modulo `ε`. -/
@[instance_reducible]
noncomputable def reductionAction :
    MonoidalLeftAction (FGModuleCat.{u} (DualNumber k)) (FGModuleCat.{u} k) :=
  restrictAction (baseChange (TrivSqZeroExt.fstHom k k k).toRingHom)

/-- Vector spaces act on finitely generated modules over the dual numbers. -/
@[instance_reducible]
noncomputable def scalarAction :
    MonoidalLeftAction (FGModuleCat.{u} k) (FGModuleCat.{u} (DualNumber k)) :=
  restrictAction (baseChange (Algebra.ofId k (DualNumber k)).toRingHom)

open scoped ModuleCat

/-- Reduction modulo `ε` is right exact in the acting object. -/
theorem preservesFiniteColimits_reductionAction (m : FGModuleCat.{u} k) :
    letI := reductionAction k
    PreservesFiniteColimits (actionRight (FGModuleCat.{u} (DualNumber k)) m) := by
  let := reductionAction k
  have := isNoetherianRing_dualNumber k
  let F := baseChange (TrivSqZeroExt.fstHom k k k).toRingHom
  have : PreservesFiniteColimits (F ⋙ tensorRight m) := comp_preservesFiniteColimits F _
  exact preservesFiniteColimits_of_natIso
    (NatIso.ofComponents (fun c => Iso.refl _) :
      F ⋙ tensorRight m ≅ actionRight (FGModuleCat.{u} (DualNumber k)) m)

/-- Reduction modulo `ε` is not left exact in the acting object. -/
theorem not_preservesFiniteLimits_reductionAction :
    letI := reductionAction k
    ¬ PreservesFiniteLimits
      (actionRight (FGModuleCat.{u} (DualNumber k)) (𝟙_ (FGModuleCat.{u} k))) := by
  let := reductionAction k
  have := isNoetherianRing_dualNumber k
  intro h
  let φ : DualNumber k →ₐ[k] k := TrivSqZeroExt.fstHom k k k
  let F := baseChange φ.toRingHom
  let G := actionRight (FGModuleCat.{u} (DualNumber k)) (𝟙_ (FGModuleCat.{u} k))
  have : G.Additive :=
    ⟨fun {X Y f g} => by
      change F.map (f + g) ▷ _ = F.map f ▷ _ + F.map g ▷ _
      rw [F.map_add, MonoidalPreadditive.add_whiskerRight]
      rfl⟩
  let f : FGModuleCat.of (DualNumber k) (DualNumber k) ⟶
      FGModuleCat.of (DualNumber k) (DualNumber k) :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton _ _ DualNumber.eps)
  have key : ∀ {W : FGModuleCat.{u} (DualNumber k)}
      (g : W ⟶ FGModuleCat.of (DualNumber k) (DualNumber k)),
      (∀ x, ∃ c : DualNumber k, (g.hom.hom x : DualNumber k) = c * DualNumber.eps) →
        F.map g = 0 := by
    intro W g hg
    let := φ.toRingHom.toAlgebra
    refine ObjectProperty.hom_ext _ (ModuleCat.ExtendScalars.hom_ext fun x => ?_)
    obtain ⟨c, hc⟩ := hg x
    change (1 : k) ⊗ₜ[DualNumber k] (g.hom.hom x : DualNumber k) = 0
    rw [hc]
    exact one_tmul_mul_eq_zero (TrivSqZeroExt.fst_inr k (1 : k)) c
  have hι : F.map (kernel.ι f) = 0 := key _ fun x =>
    ⟨_, eq_smul_eps k (congrArg (fun t : kernel f ⟶ _ => t.hom.hom x) (kernel.condition f))⟩
  have hf : F.map f = 0 := key _ fun x => ⟨x, rfl⟩
  have hGf : G.map f = 0 := by
    change F.map f ▷ _ = 0
    rw [hf, MonoidalPreadditive.zero_whiskerRight]
  have hGι : G.map (kernel.ι f) = 0 := by
    change F.map (kernel.ι f) ▷ _ = 0
    rw [hι, MonoidalPreadditive.zero_whiskerRight]
  have h0 : kernel.ι (G.map f) = 0 := by
    rw [← cancel_epi (kernelComparison f G), kernelComparison_comp_ι, hGι, comp_zero]
  have hz : IsZero (G.obj (FGModuleCat.of (DualNumber k) (DualNumber k))) := by
    rw [IsZero.iff_id_eq_zero, ← kernel.lift_ι (G.map f) (𝟙 _) (by rw [hGf, comp_zero]), h0,
      comp_zero]
  have hu : IsZero (𝟙_ (FGModuleCat.{u} k)) :=
    hz.of_iso ((ρ_ (F.obj (𝟙_ _))).trans (Functor.Monoidal.εIso F).symm).symm
  have h1 := congrArg (fun t : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k) =>
    t.hom.hom (1 : k)) (hu.eq_of_src (𝟙 _) 0)
  exact one_ne_zero (α := k) h1

/-- Vector spaces act exactly on modules over the dual numbers. -/
theorem preservesFiniteColimits_scalarAction (m : FGModuleCat.{u} (DualNumber k)) :
    letI := scalarAction k
    PreservesFiniteColimits (actionRight (FGModuleCat.{u} k) m) := by
  let := scalarAction k
  let F := baseChange (Algebra.ofId k (DualNumber k)).toRingHom
  have : PreservesFiniteColimits (F ⋙ tensorRight m) := comp_preservesFiniteColimits F _
  exact preservesFiniteColimits_of_natIso
    (NatIso.ofComponents (fun c => Iso.refl _) :
      F ⋙ tensorRight m ≅ actionRight (FGModuleCat.{u} k) m)

/-- Not every finitely generated module over the dual numbers is projective. -/
theorem not_forall_projective :
    ¬ ∀ m : FGModuleCat.{u} (DualNumber k), Projective m := by
  intro hp
  have := isNoetherianRing_dualNumber k
  let A := FGModuleCat.of (DualNumber k) (DualNumber k)
  let f : A ⟶ A := FGModuleCat.ofHom (LinearMap.toSpanSingleton _ _ DualNumber.eps)
  have := hp (cokernel f)
  let p : A ⟶ A := cokernel.π f ≫ Projective.factorThru (𝟙 (cokernel f)) (cokernel.π f)
  have hπ : p ≫ cokernel.π f = cokernel.π f := by simp [p]
  have hfp : f ≫ p = 0 := by simp [p]
  let e : DualNumber k := p.hom.hom (1 : DualNumber k)
  have he : ∀ x : DualNumber k, (p.hom.hom x : DualNumber k) = x * e := fun x => by
    have := p.hom.hom.map_smul x (1 : DualNumber k)
    rwa [smul_eq_mul, mul_one] at this
  have he1 : DualNumber.eps * e = 0 := by
    have := congrArg (fun t : A ⟶ A => t.hom.hom (1 : DualNumber k)) hfp
    change p.hom.hom ((1 : DualNumber k) • DualNumber.eps) = 0 at this
    rwa [one_smul, he] at this
  have he2 : e * e = e := by
    have h1 : p ≫ p = p := by
      change p ≫ cokernel.π f ≫ _ = p
      rw [reassoc_of% hπ]
    exact (he e).symm.trans (congrArg (fun t : A ⟶ A => t.hom.hom (1 : DualNumber k)) h1)
  have he0 : e = 0 := eq_zero_of_eps_mul k he1 he2
  have hp0 : p = 0 := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => by
    change (p.hom.hom x : DualNumber k) = 0
    rw [he, he0, mul_zero]))
  have hπ0 : cokernel.π f = 0 := by rw [← hπ, hp0, zero_comp]
  have : Epi f := Preadditive.epi_of_cokernel_zero hπ0
  have hff : f ≫ f = 0 := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring (by
    change ((1 : DualNumber k) • (DualNumber.eps : DualNumber k)) •
        (DualNumber.eps : DualNumber k) =
      (0 : DualNumber k)
    rw [smul_eq_mul, smul_eq_mul, one_mul, DualNumber.eps_mul_eps])))
  have hf0 : f = 0 := by rwa [← cancel_epi f, comp_zero]
  have := congrArg (fun t : A ⟶ A => t.hom.hom (1 : DualNumber k)) hf0
  change (1 : DualNumber k) • DualNumber.eps = (0 : DualNumber k) at this
  rw [one_smul] at this
  exact eps_ne_zero k this

end DualNumber

end Canon.ModuleActions
