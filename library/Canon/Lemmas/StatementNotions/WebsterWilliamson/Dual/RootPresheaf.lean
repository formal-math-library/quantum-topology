import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Presheaves of systems of roots

For a map `θ : M ⟶ G` of presheaves of modules, the sections of `M` with a system of successive
`ℓ`-th roots of their images in `G` form a presheaf.  It depends exactly on `M`, up to coverings.

## Main definitions

* `WebsterWilliamson.rootPresheaf ℓ θ`
* `WebsterWilliamson.rootPresheafπ`: the map to `M`.
* `WebsterWilliamson.rootPresheafMap`: the map that a map over `G` defines.
* `WebsterWilliamson.rootPresheafι`: the sections that `θ` kills, with the system of zeros.

## Main results

* `WebsterWilliamson.injective_nsmul_rootPresheaf`
* `WebsterWilliamson.imageSieve_rootPresheafMap_mem`
* `WebsterWilliamson.imageSieve_rootPresheafι_mem`
* `WebsterWilliamson.isLocallySurjective_rootPresheafπ`
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

variable {A : Type} [CommRing A] (ℓ : ℕ)

/-- The elements of `M` with a system of successive roots of their images in `G`. -/
def rootSystems {G M : Type} [AddCommGroup G] [AddCommGroup M] [Module A G] [Module A M]
    (θ : M →ₗ[A] G) : Submodule A ((ℕ → G) × M) where
  carrier := {x | (∀ n, ℓ • x.1 (n + 1) = x.1 n) ∧ x.1 0 = θ x.2}
  add_mem' hx hy := ⟨fun n ↦ (smul_add _ _ _).trans (congrArg₂ _ (hx.1 n) (hy.1 n)),
    (congrArg₂ _ hx.2 hy.2).trans (map_add θ _ _).symm⟩
  zero_mem' := ⟨fun _ ↦ smul_zero _, (map_zero θ).symm⟩
  smul_mem' c _ hx := ⟨fun n ↦ (smul_comm ..).trans (congrArg (c • ·) (hx.1 n)),
    (congrArg (c • ·) hx.2).trans (map_smul θ _ _).symm⟩

variable {C : Type 1} [Category.{0} C] {G M M' M'' : Cᵒᵖ ⥤ ModuleCat.{0} A}

/-- The sections of `M` with a system of successive roots of their images in `G`. -/
def rootPresheaf (θ : M ⟶ G) : Cᵒᵖ ⥤ ModuleCat.{0} A where
  obj X := .of A (rootSystems ℓ (θ.app X).hom)
  map f := ModuleCat.ofHom (LinearMap.restrict
    (((G.map f).hom.compLeft ℕ).prodMap (M.map f).hom) fun _ hx ↦
      ⟨fun n ↦ (map_nsmul (G.map f).hom ℓ _).symm.trans (congrArg (G.map f) (hx.1 n)),
        (congrArg (G.map f) hx.2).trans (NatTrans.naturality_apply θ f _).symm⟩)
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| Prod.ext
    (funext fun n ↦ ConcreteCategory.congr_hom (G.map_id X) (x.1.1 n))
    (ConcreteCategory.congr_hom (M.map_id X) x.1.2)
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| Prod.ext
    (funext fun n ↦ ConcreteCategory.congr_hom (G.map_comp f g) (x.1.1 n))
    (ConcreteCategory.congr_hom (M.map_comp f g) x.1.2)

theorem injective_nsmul_rootPresheaf (θ : M ⟶ G) (X : Cᵒᵖ)
    (h : ∀ m : M.obj X, ℓ • m = 0 → θ.app X m = 0 → m = 0) :
    Function.Injective fun x : (rootPresheaf ℓ θ).obj X ↦ ℓ • x := by
  refine (injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom _ ℓ)).2 fun x hx ↦ ?_
  have h₁ : ∀ n, x.1.1 n = 0 := fun n ↦ (x.2.1 n).symm.trans
    (congrFun (congrArg (fun y : rootSystems ℓ (θ.app X).hom ↦ y.1.1) hx) (n + 1))
  exact Subtype.ext (Prod.ext (funext h₁) (h _
    (congrArg (fun y : rootSystems ℓ (θ.app X).hom ↦ y.1.2) hx) (x.2.2.symm.trans (h₁ 0))))

/-- The section of `M`. -/
def rootPresheafπ (θ : M ⟶ G) : rootPresheaf ℓ θ ⟶ M where
  app X := ModuleCat.ofHom (LinearMap.snd A _ (M.obj X) ∘ₗ Submodule.subtype _)

section Map

variable {θ' : M' ⟶ G} {θ : M ⟶ G} (f : M' ⟶ M) (h : f ≫ θ = θ')

/-- The map of the presheaves of systems of roots. -/
def rootPresheafMap : rootPresheaf ℓ θ' ⟶ rootPresheaf ℓ θ where
  app X := ModuleCat.ofHom (LinearMap.restrict (LinearMap.id.prodMap (f.app X).hom) fun _ hx ↦
    ⟨hx.1, hx.2.trans congr(($h).app X _).symm⟩)
  naturality _ _ i := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| Prod.ext rfl
    (ConcreteCategory.congr_hom (f.naturality i) x.1.2)

variable {ℓ} (J : GrothendieckTopology C) {g : M ⟶ M''} (hfg : f ≫ g = 0)
  (hex : ∀ X (m : M.obj X), g.app X m = 0 → Presheaf.imageSieve f m ∈ J X.unop)

omit J in
/-- Where `f` takes the section of `M`, it takes the section with its system of roots. -/
theorem imageSieve_le_rootPresheafMap (X : Cᵒᵖ) (x : (rootPresheaf ℓ θ).obj X) :
    Presheaf.imageSieve f x.1.2 ≤ Presheaf.imageSieve (rootPresheafMap ℓ f h) x :=
  fun _ i ⟨m, hm⟩ ↦ ⟨⟨(((rootPresheaf ℓ θ).map i.op x).1.1, m),
    ((rootPresheaf ℓ θ).map i.op x).2.1, ((rootPresheaf ℓ θ).map i.op x).2.2.trans
      ((congrArg (θ.app _) hm.symm).trans (ConcreteCategory.congr_hom congr(($h).app _) m))⟩,
    Subtype.ext (Prod.ext rfl hm)⟩

include hfg in
theorem rootPresheafMap_comp : rootPresheafMap ℓ f h ≫ rootPresheafπ ℓ θ ≫ g = 0 :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    ConcreteCategory.congr_hom congr(($hfg).app _) x.1.2

include hex in
theorem imageSieve_rootPresheafMap_mem (X : Cᵒᵖ) (x : (rootPresheaf ℓ θ).obj X)
    (hx : (rootPresheafπ ℓ θ ≫ g).app X x = 0) :
    Presheaf.imageSieve (rootPresheafMap ℓ f h) x ∈ J X.unop :=
  J.superset_covering (imageSieve_le_rootPresheafMap f h X x) (hex X x.1.2 hx)

instance [Presheaf.IsLocallyInjective J f] :
    Presheaf.IsLocallyInjective J (rootPresheafMap ℓ f h) where
  equalizerSieve_mem x y hxy := J.superset_covering
    (fun _ i hi ↦ Subtype.ext (Prod.ext
      (congrArg (fun z : (ℕ → G.obj _) ↦ fun n ↦ G.map i.op (z n)) congr(($hxy).1.1)) hi))
    (Presheaf.equalizerSieve_mem J f x.1.2 y.1.2 congr(($hxy).1.2))

instance [Presheaf.IsLocallySurjective J f] :
    Presheaf.IsLocallySurjective J (rootPresheafMap ℓ f h) where
  imageSieve_mem x := J.superset_covering (imageSieve_le_rootPresheafMap f h _ x)
    (Presheaf.imageSieve_mem J f x.1.2)

theorem isLocallySurjective_rootPresheafπ (hG : ∀ X (y : G.obj X), ∃ z, ℓ • z = y)
    [Presheaf.IsLocallySurjective J g] :
    Presheaf.IsLocallySurjective J (rootPresheafπ ℓ θ ≫ g) where
  imageSieve_mem y := J.superset_covering (S := Presheaf.imageSieve g y) (fun _ i ⟨m, hm⟩ ↦ by
    choose r hr using hG (op _)
    exact ⟨⟨(fun n ↦ r^[n] (θ.app _ m), m), fun n ↦ (congrArg (ℓ • ·)
      (Function.iterate_succ_apply' r n _)).trans (hr _), rfl⟩, hm⟩)
    (Presheaf.imageSieve_mem J g y)

end Map

section Kernel

variable {θ : M ⟶ G} (f : M' ⟶ M) (h : f ≫ θ = 0)

/-- The sections whose image in `G` is zero, with the system of zeros. -/
def rootPresheafι : M' ⟶ rootPresheaf ℓ θ where
  app X := ModuleCat.ofHom (LinearMap.codRestrict _ (LinearMap.inr A (ℕ → G.obj X) _ ∘ₗ
    (f.app X).hom) fun _ ↦ ⟨fun _ ↦ smul_zero _, congr(($h).app X _).symm⟩)
  naturality _ _ i := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| Prod.ext
    (funext fun _ ↦ (map_zero (G.map i).hom).symm) (ConcreteCategory.congr_hom (f.naturality i) x)

variable {ℓ} (J : GrothendieckTopology C) {g : M ⟶ M''} {θ'' : M'' ⟶ G} (hg : g ≫ θ'' = θ)
  (hfg : f ≫ g = 0)
  (hex : ∀ X (m : M.obj X), g.app X m = 0 → Presheaf.imageSieve f m ∈ J X.unop)

include hfg in
theorem rootPresheafι_comp : rootPresheafι ℓ f h ≫ rootPresheafMap ℓ g hg = 0 :=
  NatTrans.ext <| funext fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
    Prod.ext rfl (ConcreteCategory.congr_hom congr(($hfg).app _) x)

include hex in
theorem imageSieve_rootPresheafι_mem (X : Cᵒᵖ) (x : (rootPresheaf ℓ θ).obj X)
    (hx : (rootPresheafMap ℓ g hg).app X x = 0) :
    Presheaf.imageSieve (rootPresheafι ℓ f h) x ∈ J X.unop :=
  J.superset_covering (S := Presheaf.imageSieve f x.1.2)
    (fun _ i ⟨m, hm⟩ ↦ ⟨m, Subtype.ext (Prod.ext (funext fun n ↦
      (map_zero (G.map i.op).hom).symm.trans
        (congrArg (G.map i.op) (congrFun congr(($hx).1.1) n).symm)) hm)⟩)
    (hex X x.1.2 congr(($hx).1.2))

instance [Presheaf.IsLocallyInjective J f] :
    Presheaf.IsLocallyInjective J (rootPresheafι ℓ f h) where
  equalizerSieve_mem x y hxy := Presheaf.equalizerSieve_mem J f x y congr(($hxy).1.2)

end Kernel

end WebsterWilliamson
