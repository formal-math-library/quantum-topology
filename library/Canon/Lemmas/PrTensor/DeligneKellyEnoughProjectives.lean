/-
Compact projective generators of a Deligne–Kelly tensor product.
-/
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.RelativeProductGenerators
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Generators of Deligne–Kelly tensor products

Let `T : M × N → P` exhibit `P` as a Deligne–Kelly product.

* `PrTensorLemmas.isCompactProjective_deligneKelly_obj`: `c ⊠ d` is compact projective when
  `c` and `d` are: its Hom functor is the cocontinuous functor that `Hom(c, -) ⊗ Hom(d, -)`
  gives.
* `PrTensorLemmas.hasEnoughCompactProjectives_deligneKelly`: the objects `m ⊠ n` of compact
  projective generators generate `P`, so a Deligne–Kelly product of two categories with
  enough compact projectives has enough compact projectives.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite PrTensor

open scoped TensorProduct

variable (k : Type u) [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {T : M ⥤ N ⥤ P}

/-- The morphism `c ⊠ d ⟶ m ⊠ n` of a pair of morphisms, as a linear map out of the tensor
product of the two spaces of morphisms. -/
noncomputable def pairEvaluation (hT : IsCocontinuousBilinear k T) (c : M) (d : N) (m : M)
    (n : N) :
    (ModuleCat.of k (c ⟶ m) ⊗ ModuleCat.of k (d ⟶ n) : ModuleCat.{u} k) ⟶
      ModuleCat.of k ((T.obj c).obj d ⟶ (T.obj m).obj n) :=
  ModuleCat.ofHom <| TensorProduct.lift <| LinearMap.mk₂ k
    (fun (f : c ⟶ m) (g : d ⟶ n) => (T.map f).app d ≫ (T.obj m).map g)
    (fun f f' g => by
      have := (hT.2 d).1
      change (T.flip.obj d).map (f + f') ≫ _ = _
      rw [Functor.map_add, Preadditive.add_comp]
      rfl)
    (fun r f g => by
      obtain ⟨_, _, _⟩ := hT.2 d
      change (T.flip.obj d).map (r • f) ≫ _ = _
      rw [Functor.map_smul, Linear.smul_comp]
      rfl)
    (fun f g g' => by
      have := (hT.1 m).1
      rw [Functor.map_add, Preadditive.comp_add])
    (fun r f g => by
      obtain ⟨_, _, _⟩ := hT.1 m
      rw [Functor.map_smul, Linear.comp_smul])

/-- In a Deligne–Kelly product the object `c ⊠ d` of compact projective objects `c` and `d`
is compact projective. -/
theorem isCompactProjective_deligneKelly_obj (hT : IsDeligneKellyProduct k T) {c : M}
    (hc : IsCompactProjective k c) {d : N} (hd : IsCompactProjective k d) :
    IsCompactProjective k ((T.obj c).obj d) := by
  have hVect := isLocallyPresentable_moduleCat k
  have hP := hT.isLocallyPresentable
  have := hasColimits_of_isLocallyPresentable hP
  have hTc := hT.isCocontinuousBilinear
  let Φ : M ⥤ N ⥤ ModuleCat.{u} k :=
    (linearCoyoneda k M).obj (op c) ⋙ curriedTensor (ModuleCat.{u} k) ⋙
      (Functor.whiskeringLeft N (ModuleCat.{u} k) (ModuleCat.{u} k)).obj
        ((linearCoyoneda k N).obj (op d))
  have hV := (PrTensor.isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  have hΦ : IsCocontinuousBilinear k Φ :=
    ⟨fun m => (isCocontinuousLinear_linearCoyoneda k hd).comp k (hV.1 _),
      fun n => (isCocontinuousLinear_linearCoyoneda k hc).comp k
        (hV.2 (ModuleCat.of k (d ⟶ n)))⟩
  have hE := hT.isEquivalence (ModuleCat.{u} k)
  let X : (cocontinuousBilinear k M N (ModuleCat.{u} k)).FullSubcategory := ⟨Φ, hΦ⟩
  let F := postcompBilinear k (ModuleCat.{u} k) T hT.isCocontinuousBilinear
  let H := F.objPreimage X
  let e' := (ObjectProperty.ι _).mapIso (F.objObjPreimageIso X)
  let eh (m : M) (n : N) : H.obj.obj ((T.obj m).obj n) ⟶
      (ModuleCat.of k (c ⟶ m) ⊗ ModuleCat.of k (d ⟶ n) : ModuleCat.{u} k) :=
    (e'.hom.app m).app n
  let w := (T.obj c).obj d
  obtain ⟨C, adjC, hC⟩ := exists_copowerAdjunction k w
  obtain ⟨γ, hγ⟩ := hT.exists_natTrans_app (H := H.obj ⋙ C) (H' := 𝟭 P)
    (H.property.comp k hC) (isCocontinuousLinear_id k)
    (fun m n => (adjC.homEquiv _ _).symm (eh m n ≫ pairEvaluation k hTc c d m n))
    (fun {m m' n n'} f g => by
      refine (adjC.homEquiv_naturality_left_symm _ _).symm.trans
        (Eq.trans ?_ (adjC.homEquiv_naturality_right_symm _ _))
      congr 1
      ext x
      change (pairEvaluation k hTc c d m' n').hom ((eh m' n').hom
        ((H.obj.map ((T.map f).app n ≫ (T.obj m').map g)).hom x)) =
          (pairEvaluation k hTc c d m n).hom ((eh m n).hom x) ≫ (T.map f).app n ≫ (T.obj m').map g
      have h1 : ∀ y, (eh m' n').hom ((H.obj.map ((T.obj m').map g)).hom y) =
          ((Φ.obj m').map g).hom ((eh m' n).hom y) := fun y =>
        congrArg (fun t => t.hom y) ((e'.hom.app m').naturality g)
      have h2 : ∀ y, (eh m' n).hom ((H.obj.map ((T.map f).app n)).hom y) =
          ((Φ.map f).app n).hom ((eh m n).hom y) := fun y =>
        congrArg (fun t => (t.app n).hom y) (e'.hom.naturality f)
      rw [Functor.map_comp]
      change (pairEvaluation k hTc c d m' n').hom ((eh m' n').hom
        ((H.obj.map ((T.obj m').map g)).hom ((H.obj.map ((T.map f).app n)).hom x))) = _
      rw [h1, h2]
      have hnat : (Φ.map f).app n ≫ (Φ.obj m').map g ≫ pairEvaluation k hTc c d m' n' =
          pairEvaluation k hTc c d m n ≫ ((linearCoyoneda k P).obj (op w)).map
            ((T.map f).app n ≫ (T.obj m').map g) := by
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intro (v : c ⟶ m) (v' : d ⟶ n)
        change (T.map (v ≫ f)).app d ≫ (T.obj m').map (v' ≫ g) =
          ((T.map v).app d ≫ (T.obj m).map v') ≫ (T.map f).app n ≫ (T.obj m').map g
        simp
      exact congrArg (fun t => t.hom ((eh m n).hom x)) hnat)
  let ψ : H.obj ⟶ (linearCoyoneda k P).obj (op w) :=
    { app := fun x => adjC.homEquiv _ _ (γ.app x)
      naturality := fun x y f => by
        rw [← adjC.homEquiv_naturality_left, ← adjC.homEquiv_naturality_right]
        exact congrArg _ (γ.naturality f) }
  have hψ : ∀ m n, ψ.app ((T.obj m).obj n) = eh m n ≫ pairEvaluation k hTc c d m n :=
    fun m n => by
      change adjC.homEquiv _ _ (γ.app _) = _
      rw [hγ]
      exact Equiv.apply_symm_apply _ _
  let x₀ : H.obj.obj w := ((e'.inv.app c).app d).hom (𝟙 c ⊗ₜ[k] 𝟙 d)
  have hx₀ : (eh c d).hom x₀ = (𝟙 c ⊗ₜ[k] 𝟙 d) :=
    congrArg (fun t => ((t.app c).app d).hom (𝟙 c ⊗ₜ[k] 𝟙 d)) e'.inv_hom_id
  obtain ⟨χ, hχ⟩ := exists_elementTransformation k H.obj H.property x₀
  refine isCompactProjective_of_element k H.obj H.property x₀ ψ ?_ χ hχ ?_
  · rw [hψ]
    change (pairEvaluation k hTc c d c d).hom ((eh c d).hom x₀) = 𝟙 w
    rw [hx₀]
    change (T.map (𝟙 c)).app d ≫ (T.obj c).map (𝟙 d) = _
    simp
    rfl
  · refine hT.natTrans_ext H.property H.property fun m n => ?_
    rw [NatTrans.comp_app, NatTrans.id_app, hψ]
    have : IsIso (eh m n) := ((e'.app m).app n).isIso_hom
    have key : pairEvaluation k hTc c d m n ≫ χ.app ((T.obj m).obj n) ≫ eh m n = 𝟙 _ := by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro (v : c ⟶ m) (v' : d ⟶ n)
      change (eh m n).hom ((χ.app _).hom ((T.map v).app d ≫ (T.obj m).map v')) = v ⊗ₜ[k] v'
      refine (congrArg (eh m n).hom (hχ _ _)).trans ?_
      rw [Functor.map_comp]
      change (eh m n).hom ((H.obj.map ((T.obj m).map v')).hom
        ((H.obj.map ((T.map v).app d)).hom x₀)) = _
      have h1 : ∀ y, (eh m n).hom ((H.obj.map ((T.obj m).map v')).hom y) =
          ((Φ.obj m).map v').hom ((eh m d).hom y) := fun y =>
        congrArg (fun t => t.hom y) ((e'.hom.app m).naturality v')
      have h2 : ∀ y, (eh m d).hom ((H.obj.map ((T.map v).app d)).hom y) =
          ((Φ.map v).app d).hom ((eh c d).hom y) := fun y =>
        congrArg (fun t => (t.app d).hom y) (e'.hom.naturality v)
      rw [h1, h2, hx₀]
      change (𝟙 c ≫ v) ⊗ₜ[k] (𝟙 d ≫ v') = _
      rw [Category.id_comp, Category.id_comp]
    ext x
    apply (ConcreteCategory.bijective_of_isIso (eh m n)).1
    exact congrArg (fun t => t.hom ((eh m n).hom x)) key

/-- The objects `G i ⊠ H j` of two generating families of compact projective objects
generate a Deligne–Kelly product under small colimits. -/
theorem colimitsClosure_deligneKelly_eq_top (hT : IsDeligneKellyProduct k T) {ι κ : Type u}
    (G : ι → M) (H : κ → N) (hGcp : ∀ i, IsCompactProjective k (G i))
    (hHcp : ∀ j, IsCompactProjective k (H j))
    (hG : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (hH : (ObjectProperty.ofObj H).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤) :
    (ObjectProperty.ofObj fun p : ι × κ => (T.obj (G p.1)).obj (H p.2)).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  obtain ⟨hT₁, hT₂⟩ := hT.isCocontinuousBilinear
  have := hT.isLocallyPresentable
  have := hasColimits_of_isLocallyPresentable hT.isLocallyPresentable
  let g := fun p : ι × κ => (T.obj (G p.1)).obj (H p.2)
  let R := (ObjectProperty.ofObj g).colimitsClosure (fun J : Cat.{u, u} => (J : Type u))
  have := hasColimits_colimitsClosure g
  have := preservesColimits_colimitsClosure_ι g
  have := isLocallyPresentable_colimitsClosure k g fun p =>
    isCompactProjective_deligneKelly_obj k hT (hGcp p.1) (hHcp p.2)
  have hmem : ∀ m n, R ((T.obj m).obj n) := colimitsClosure_bifunctor T
    (fun m => (hT₁ m).2.2) (fun n => (hT₂ n).2.2) G H hG hH
  let T₀ : M ⥤ N ⥤ R.FullSubcategory :=
    { obj := fun m => R.lift (T.obj m) (hmem m)
      map := fun f =>
        { app := fun n => ObjectProperty.homMk ((T.map f).app n)
          naturality := fun n n' g => by
            apply ObjectProperty.hom_ext
            exact (T.map f).naturality g }
      map_id := fun m => by
        ext n
        exact congrArg (fun t => t.app n) (T.map_id m)
      map_comp := fun f f' => by
        ext n
        exact congrArg (fun t => t.app n) (T.map_comp f f') }
  have hT₀ : IsCocontinuousBilinear k T₀ :=
    ⟨fun m => isCocontinuousLinear_of_comp_ι k _ (T₀.obj m) (hT₁ m),
      fun n => isCocontinuousLinear_of_comp_ι k _ (T₀.flip.obj n) (hT₂ n)⟩
  have hE := hT.isEquivalence R.FullSubcategory
  let X : (cocontinuousBilinear k M N R.FullSubcategory).FullSubcategory := ⟨T₀, hT₀⟩
  let F := postcompBilinear k R.FullSubcategory T hT.isCocontinuousBilinear
  let H₀ := F.objPreimage X
  let e' := (ObjectProperty.ι _).mapIso (F.objObjPreimageIso X)
  have hι : IsCocontinuousLinear k R.ι :=
    ⟨inferInstance, ⟨fun _ _ => rfl⟩, preservesColimits_colimitsClosure_ι g⟩
  obtain ⟨i⟩ := hT.nonempty_iso (H := H₀.obj ⋙ R.ι) (H' := 𝟭 P)
    (H₀.property.comp k hι) (isCocontinuousLinear_id k)
    (fun m n => R.ι.mapIso ((e'.app m).app n))
    (fun {m m' n n'} f g => by
      have h1 : (H₀.obj.map ((T.obj m').map g)).hom ≫ ((e'.hom.app m').app n').hom =
          ((e'.hom.app m').app n).hom ≫ (T.obj m').map g :=
        congrArg (fun t => t.hom) ((e'.hom.app m').naturality g)
      have h2 : (H₀.obj.map ((T.map f).app n)).hom ≫ ((e'.hom.app m').app n).hom =
          ((e'.hom.app m).app n).hom ≫ (T.map f).app n :=
        congrArg (fun t => (t.app n).hom) (e'.hom.naturality f)
      change (H₀.obj.map ((T.map f).app n ≫ (T.obj m').map g)).hom ≫
        ((e'.hom.app m').app n').hom = ((e'.hom.app m).app n).hom ≫ _ ≫ _
      rw [Functor.map_comp]
      change ((H₀.obj.map ((T.map f).app n)).hom ≫ (H₀.obj.map ((T.obj m').map g)).hom) ≫ _ = _
      exact (Category.assoc _ _ _).trans ((congrArg _ h1).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans (Category.assoc _ _ _)))))
  refine top_unique fun x _ => ?_
  exact ObjectProperty.prop_of_iso R (i.app x) (H₀.obj.obj x).property

/-- A Deligne–Kelly product of two categories with enough compact projectives has enough
compact projectives. -/
theorem hasEnoughCompactProjectives_deligneKelly (hT : IsDeligneKellyProduct k T)
    (hMe : HasEnoughCompactProjectives k M) (hNe : HasEnoughCompactProjectives k N) :
    HasEnoughCompactProjectives k P := by
  obtain ⟨-, ι, G, hG, hgenM⟩ := hMe
  obtain ⟨-, κ, H, hH, hgenN⟩ := hNe
  exact ⟨hasColimits_of_isLocallyPresentable hT.isLocallyPresentable, ι × κ, _,
    fun p => isCompactProjective_deligneKelly_obj k hT (hG p.1) (hH p.2),
    colimitsClosure_deligneKelly_eq_top k hT G H hG hH hgenM hgenN⟩

end PrTensorLemmas
