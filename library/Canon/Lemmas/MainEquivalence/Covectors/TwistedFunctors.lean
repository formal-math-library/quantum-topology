import Canon.Lemmas.MainEquivalence.Contraction.HomologyElements
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.HomCongr

/-!
# Modules represented by an object and functors that keep its maps

Let a functor `H` to modules over a ring `D` be represented by an object `P` with `H P` free of rank
one, and let `T` be a functor such that the maps from `P` to `T M` are those from `P` to `M`. Then
`H (T M)` and `H M` are the same group, and the two actions differ by an endomorphism of `D`. There
is such a map of `P` when `T` keeps the values of a functor that `P` corepresents.

## Main results

* `CategoryTheory.exists_universal_of_isEquivalence`: functors corepresented by an object.
* `CategoryTheory.exists_bijective_comp_map_of_iso`: functors that keep their values.
* `CategoryTheory.exists_restrictScalars_iso_of_universal`: the actions on modules.
* `DerivedCategory.exists_representing`: the free module represents cohomology.
-/

universe w v' v u

namespace CategoryTheory

section Corepresented

variable {K S S' C E : Type*} [Category* K] [Category* S] [Category* S'] [Category* C] [Category* E]

/-- **An object that corepresents a functor**, transported along two equivalences with the maps of a
diagram. -/
theorem exists_universal_of_isEquivalence {ρ : S ⥤ S'} [ρ.IsEquivalence] {κ : C ⥤ S'}
    [κ.IsEquivalence] {W : S' ⥤ E} {V : S ⥤ E} (ν : ρ ⋙ W ≅ V) {V' : C ⥤ E} (μ : κ ⋙ W ≅ V')
    {G : K ⥤ S} {G' : K ⥤ C} (Ω : G' ⋙ κ ≅ G ⋙ ρ) {P : K} {U : E} {u : U ⟶ V.obj (G.obj P)}
    (hu : ∀ M, Function.Bijective fun g : G.obj P ⟶ M => u ≫ V.map g) :
    ∃ u' : U ⟶ V'.obj (G'.obj P),
      (∀ M, Function.Bijective fun g : G'.obj P ⟶ M => u' ≫ V'.map g) ∧
      ∀ (φ : P ⟶ P) (a : U ⟶ U), a ≫ u = u ≫ V.map (G.map φ) →
        a ≫ u' = u' ≫ V'.map (G'.map φ) := by
  let ω : κ.obj (G'.obj P) ≅ ρ.obj (G.obj P) := Ω.app P
  refine ⟨u ≫ ν.inv.app _ ≫ W.map ω.inv ≫ μ.hom.app _, fun M => ?_, fun φ a ha => ?_⟩
  · let b := ρ.objPreimage (κ.obj M)
    let i : ρ.obj b ≅ κ.obj M := ρ.objObjPreimageIso _
    let e₁ : (G'.obj P ⟶ M) ≃ (G.obj P ⟶ b) :=
      (Functor.FullyFaithful.ofFullyFaithful κ).homEquiv.trans
        ((ω.homCongr i.symm).trans (Functor.FullyFaithful.ofFullyFaithful ρ).homEquiv.symm)
    let e₂ : (U ⟶ V.obj b) ≃ (U ⟶ V'.obj M) := (Iso.refl U).homCongr
      (ν.symm.app b ≪≫ W.mapIso i ≪≫ μ.app M)
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      (e₂.bijective.comp ((hu b).comp e₁.bijective))
    have h : ρ.map (e₁ g) = ω.inv ≫ κ.map g ≫ i.inv := by simp [e₁]
    have h' := ν.inv.naturality (e₁ g)
    have h'' := μ.hom.naturality g
    dsimp at h' h''
    simp [e₂, reassoc_of% h', h, ← h'']
  · have h₁ := congrArg W.map (Ω.inv.naturality φ)
    have h' := ν.inv.naturality (G.map φ)
    have h'' := μ.hom.naturality (G'.map φ)
    dsimp at h' h'' h₁
    rw [W.map_comp, W.map_comp] at h₁
    rw [reassoc_of% ha, reassoc_of% h']
    simp only [Category.assoc, ← h'', ω, Iso.app_inv]
    rw [reassoc_of% h₁]

/-- **A functor that keeps the values of a corepresented functor** keeps the maps out of the
object. -/
theorem exists_bijective_comp_map_of_iso {V : C ⥤ E} {T : C ⥤ C} (τ : V ≅ T ⋙ V) {P : C} {U : E}
    {u : U ⟶ V.obj P} (hu : ∀ M, Function.Bijective fun g : P ⟶ M => u ≫ V.map g) :
    ∃ θ : P ⟶ T.obj P, (∀ M, Function.Bijective fun g : P ⟶ M => θ ≫ T.map g) ∧
      ∀ (f : P ⟶ P) (a : U ⟶ U), a ≫ u = u ≫ V.map f → f ≫ θ = θ ≫ T.map f := by
  obtain ⟨θ, hθ⟩ := (hu _).2 (u ≫ τ.hom.app P)
  dsimp only at hθ
  have h {M : C} (g : P ⟶ M) : u ≫ V.map (θ ≫ T.map g) = (u ≫ V.map g) ≫ τ.hom.app M := by
    rw [V.map_comp, reassoc_of% hθ, Category.assoc]
    exact congrArg (u ≫ ·) (τ.hom.naturality g).symm
  refine ⟨θ, fun M => ((hu _).of_comp_iff' _).1 ?_, fun f a ha => (hu _).1 ?_⟩
  · refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      (((Iso.refl U).homCongr (τ.app M)).bijective.comp (hu M))
    exact (Category.id_comp _).trans (h g).symm
  · refine Eq.trans ?_ (h f).symm
    dsimp only
    rw [V.map_comp, ← reassoc_of% ha, hθ, ← ha, Category.assoc]

end Corepresented

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type w} [Ring D]
  {H : C ⥤ ModuleCat.{v'} D} [H.Additive] {T : C ⥤ C} [T.Additive] {P : C} {x : H.obj P}
  {θ : P ⟶ T.obj P}

/-- **Two representations of the same groups** by one object, with actions that differ by an
endomorphism of the ring. -/
theorem exists_restrictScalars_iso_of_universal
    (hx : ∀ M, Function.Bijective fun g : P ⟶ M => (H.map g).hom x)
    (hP : Function.Bijective fun a : D => a • x)
    (hθ : ∀ M, Function.Bijective fun g : P ⟶ M => θ ≫ T.map g) :
    ∃ σ : D →+* D, (∀ (a : D) (f : P ⟶ P), (H.map f).hom x = a • x → f ≫ θ = θ ≫ T.map f →
      σ a = a) ∧ Nonempty (T ⋙ H ≅ H ⋙ ModuleCat.restrictScalars σ) := by
  let α (M : C) : (P ⟶ M) ≃+ H.obj M := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun g => (H.map g).hom x) fun g h => by simp) (hx M)
  let β (M : C) : (P ⟶ M) ≃+ (P ⟶ T.obj M) := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun g => θ ≫ T.map g) fun g h => by simp) (hθ M)
  let e (M : C) : H.obj (T.obj M) ≃+ H.obj M := (α _).symm.trans ((β M).symm.trans (α M))
  have he (M : C) (g : P ⟶ M) : e M ((H.map (θ ≫ T.map g)).hom x) = (H.map g).hom x := by
    have h1 : (α _).symm ((H.map (θ ≫ T.map g)).hom x) = θ ≫ T.map g :=
      (α _).symm_apply_apply _
    have h2 : (β M).symm (θ ≫ T.map g) = g := (β M).symm_apply_apply g
    exact congrArg (α M) ((congrArg (β M).symm h1).trans h2)
  have hs (M : C) (y : H.obj (T.obj M)) : ∃ g : P ⟶ M, (H.map (θ ≫ T.map g)).hom x = y := by
    obtain ⟨h, rfl⟩ := (hx _).2 y
    obtain ⟨g, rfl⟩ := (hθ M).2 h
    exact ⟨g, rfl⟩
  have hn (M N : C) (f : M ⟶ N) (y : H.obj (T.obj M)) :
      e N ((H.map (T.map f)).hom y) = (H.map f).hom (e M y) := by
    obtain ⟨g, rfl⟩ := hs M y
    have h1 : (H.map (T.map f)).hom ((H.map (θ ≫ T.map g)).hom x) =
        (H.map (θ ≫ T.map (g ≫ f))).hom x := by simp
    rw [h1, he, he]
    simp
  let y : H.obj (T.obj P) := (H.map θ).hom x
  have hy : e P y = x := by
    have h := he P (𝟙 P)
    simpa using h
  choose σ hσ using fun a : D => hP.2 (e P (a • y))
  dsimp only at hσ
  have key (M : C) (a : D) (z : H.obj (T.obj M)) : e M (a • z) = σ a • e M z := by
    obtain ⟨g, rfl⟩ := hs M z
    have h1 : (H.map (θ ≫ T.map g)).hom x = (H.map (T.map g)).hom y := by simp [y]
    rw [he, h1, ← map_smul, hn, ← hσ, map_smul]
  let σ' : D →+* D :=
    { toFun := σ
      map_one' := hP.1 (by simp [hσ, hy])
      map_mul' := fun a b => hP.1 (by simp only [hσ, mul_smul, key P a])
      map_zero' := hP.1 (by simp [hσ])
      map_add' := fun a b => hP.1 (by simp [hσ, add_smul]) }
  refine ⟨σ', fun a f hf hfθ => ?_, ⟨NatIso.ofComponents (fun M => (AddEquiv.toLinearEquiv
    (M₂ := (ModuleCat.restrictScalars σ').obj (H.obj M)) (e M) (key M)).toModuleIso)
      fun {M N} f => ?_⟩⟩
  · have h1 : a • y = (H.map (θ ≫ T.map f)).hom x := by
      rw [← hfθ, ← map_smul, ← hf]
      simp
    exact hP.1 ((hσ a).trans ((congrArg (e P) h1).trans ((he P f).trans hf)))
  · ext z
    exact hn M N f z

end CategoryTheory

namespace DerivedCategory

open CategoryTheory

variable {D : Type u} [Ring D] [HasDerivedCategory.{u} (ModuleCat.{u} D)] {C : Type*} [Category* C]

/-- **The free module represents cohomology** after every equivalence. -/
theorem exists_representing (E : DerivedCategory (ModuleCat.{u} D) ⥤ C) [E.IsEquivalence] :
    ∃ x : (E.inv ⋙ homologyFunctor (ModuleCat.{u} D) 0).obj (E.obj (freeObject D)),
      (∀ M, Function.Bijective fun g : E.obj (freeObject D) ⟶ M =>
        ((E.inv ⋙ homologyFunctor (ModuleCat.{u} D) 0).map g).hom x) ∧
      Function.Bijective (fun a : D => a • x) ∧
      ∀ a : D, ((E.inv ⋙ homologyFunctor (ModuleCat.{u} D) 0).map
        (E.map (scalarArrow a))).hom x = a • x := by
  let η : freeObject D ≅ E.inv.obj (E.obj (freeObject D)) := E.asEquivalence.unitIso.app _
  have h {M : C} (g : E.obj (freeObject D) ⟶ M) :
      ((E.inv ⋙ homologyFunctor (ModuleCat.{u} D) 0).map g).hom (homologyElement _ η.hom) =
        homologyElement _ (η.hom ≫ E.inv.map g) := by
    change ((homologyFunctor (ModuleCat.{u} D) 0).map (E.inv.map g)).hom
      (((singleHomologyIso (ModuleCat.of D D)).inv ≫ (homologyFunctor _ 0).map η.hom).hom (1 : D)) =
        ((singleHomologyIso (ModuleCat.of D D)).inv ≫ (homologyFunctor _ 0).map
          (η.hom ≫ E.inv.map g)).hom (1 : D)
    rw [Functor.map_comp, ← Category.assoc]
    rfl
  refine ⟨homologyElement _ η.hom, fun M => ?_, ?_, fun a => ?_⟩
  · refine (congrArg Function.Bijective (funext fun g => h g)).mpr ?_
    exact (homologyElement _).bijective.comp
      (E.asEquivalence.toAdjunction.homEquiv (freeObject D) M).bijective
  · refine (congrArg Function.Bijective (funext fun a => homologyElement_scalarArrow a η.hom)).mp ?_
    exact (homologyElement _).bijective.comp (η.homToEquiv.bijective.comp
      ⟨injective_scalarArrow, surjective_scalarArrow⟩)
  · rw [h, ← homologyElement_scalarArrow]
    exact congrArg _ (E.asEquivalence.unitIso.hom.naturality (scalarArrow a)).symm

end DerivedCategory
