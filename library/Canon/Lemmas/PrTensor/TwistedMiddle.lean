/-
The identity centered bimodule of the representations of a commutative group, with its middle
associator twisted by two involutions of the group.
-/
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.PrTensor.Centered

/-!
# A twisted middle associator

For a commutative group `G` with two elements `g`, `h` of square `1`, and a field `k` in which `2`
is invertible, the associator `(c ⊗ m) ⊗ d ≅ c ⊗ (m ⊗ d)` of the representations of `G`, composed
with the operator `½(1 + g ⊗ 1 ⊗ 1 + 1 ⊗ 1 ⊗ h - g ⊗ 1 ⊗ h)`, is again a middle associator for the
two actions of the representations on themselves.  The representations with the trivial action do
not see the twist, so the half-braidings of `PrTensorLemmas.repVectCentralAlg k G` are a centered
structure for the twisted bimodule category as well.

* `PrTensorLemmas.twistedAssoc hg hh`: the twisted associator.
* `PrTensorLemmas.twistedBimoduleCategory hg hh`: the twisted bimodule category.
* `PrTensorLemmas.regularWithMiddle C b hl hr`: the identity centered bimodule category of a central
  algebra `C` with another middle associator, which must be the associator when the first or the
  last object is a value of the central functor.
-/

open TensorProduct

universe u

namespace PrTensorLemmas

section Linear

variable {k : Type*} [Field k]
variable {M N P M' N' P' Q : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']
  [AddCommGroup P'] [Module k P'] [AddCommGroup Q] [Module k Q]

/-- The associator of a tensor product of three vector spaces, the first with an endomorphism `γ`
and the last with an endomorphism `η`, composed with `½(1 + γ ⊗ 1 ⊗ 1 + 1 ⊗ 1 ⊗ η - γ ⊗ 1 ⊗ η)`. -/
noncomputable def twistedAssocₗ (γ : M →ₗ[k] M) (η : P →ₗ[k] P) :
    (M ⊗[k] N) ⊗[k] P →ₗ[k] M ⊗[k] (N ⊗[k] P) :=
  (2 : k)⁻¹ • (LinearMap.id + TensorProduct.map γ LinearMap.id +
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id η) -
      TensorProduct.map γ (TensorProduct.map LinearMap.id η)) ∘ₗ
    (TensorProduct.assoc k M N P).toLinearMap

/-- The inverse of the twisted associator. -/
noncomputable def twistedAssocInvₗ (γ : M →ₗ[k] M) (η : P →ₗ[k] P) :
    M ⊗[k] (N ⊗[k] P) →ₗ[k] (M ⊗[k] N) ⊗[k] P :=
  (TensorProduct.assoc k M N P).symm.toLinearMap ∘ₗ
    ((2 : k)⁻¹ • (LinearMap.id + TensorProduct.map γ LinearMap.id +
      TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id η) -
      TensorProduct.map γ (TensorProduct.map LinearMap.id η)))

/-- The twisted associator on pure tensors. -/
theorem twistedAssocₗ_tmul (γ : M →ₗ[k] M) (η : P →ₗ[k] P) (x : M) (y : N) (z : P) :
    twistedAssocₗ γ η ((x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      (2 : k)⁻¹ • (x ⊗ₜ[k] (y ⊗ₜ[k] z) + γ x ⊗ₜ[k] (y ⊗ₜ[k] z) + x ⊗ₜ[k] (y ⊗ₜ[k] η z) -
        γ x ⊗ₜ[k] (y ⊗ₜ[k] η z)) := by
  simp [twistedAssocₗ]

/-- The inverse of the twisted associator on pure tensors. -/
theorem twistedAssocInvₗ_tmul (γ : M →ₗ[k] M) (η : P →ₗ[k] P) (x : M) (y : N) (z : P) :
    twistedAssocInvₗ γ η (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      (2 : k)⁻¹ • ((x ⊗ₜ[k] y) ⊗ₜ[k] z + (γ x ⊗ₜ[k] y) ⊗ₜ[k] z + (x ⊗ₜ[k] y) ⊗ₜ[k] η z -
        (γ x ⊗ₜ[k] y) ⊗ₜ[k] η z) := by
  simp [twistedAssocInvₗ]

/-- For involutions `γ` and `η` the two twisted associators are inverse to each other. -/
theorem twistedAssocInvₗ_comp_twistedAssocₗ [NeZero (2 : k)] {γ : M →ₗ[k] M} {η : P →ₗ[k] P}
    (hγ : γ ∘ₗ γ = LinearMap.id) (hη : η ∘ₗ η = LinearMap.id) :
    twistedAssocInvₗ γ η ∘ₗ twistedAssocₗ (N := N) γ η = LinearMap.id := by
  have hγ' : ∀ m, γ (γ m) = m := fun m => congrArg (fun φ => φ m) hγ
  have hη' : ∀ n, η (η n) = n := fun n => congrArg (fun φ => φ n) hη
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [LinearMap.comp_apply, twistedAssocₗ_tmul, twistedAssocInvₗ_tmul, map_smul, map_add,
    map_sub, hγ', hη', LinearMap.id_apply]
  match_scalars <;> field_simp <;> ring

/-- For involutions `γ` and `η` the two twisted associators are inverse to each other. -/
theorem twistedAssocₗ_comp_twistedAssocInvₗ [NeZero (2 : k)] {γ : M →ₗ[k] M} {η : P →ₗ[k] P}
    (hγ : γ ∘ₗ γ = LinearMap.id) (hη : η ∘ₗ η = LinearMap.id) :
    twistedAssocₗ (N := N) γ η ∘ₗ twistedAssocInvₗ γ η = LinearMap.id := by
  have hγ' : ∀ m, γ (γ m) = m := fun m => congrArg (fun φ => φ m) hγ
  have hη' : ∀ n, η (η n) = n := fun n => congrArg (fun φ => φ n) hη
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext_threefold' fun x y z => ?_
  simp only [LinearMap.comp_apply, twistedAssocₗ_tmul, twistedAssocInvₗ_tmul, map_smul, map_add,
    map_sub, hγ', hη', LinearMap.id_apply]
  match_scalars <;> field_simp <;> ring

/-- The twisted associator is natural in linear maps commuting with the endomorphisms. -/
theorem twistedAssocₗ_naturality {γ : M →ₗ[k] M} {γ' : M' →ₗ[k] M'} {η : P →ₗ[k] P}
    {η' : P' →ₗ[k] P'} (f : M →ₗ[k] M') (f' : N →ₗ[k] N') (f'' : P →ₗ[k] P')
    (hf : f ∘ₗ γ = γ' ∘ₗ f) (hf'' : f'' ∘ₗ η = η' ∘ₗ f'') :
    twistedAssocₗ γ' η' ∘ₗ TensorProduct.map (TensorProduct.map f f') f'' =
      TensorProduct.map f (TensorProduct.map f' f'') ∘ₗ twistedAssocₗ γ η := by
  have h₁ : ∀ m, f (γ m) = γ' (f m) := fun m => congrArg (fun φ => φ m) hf
  have h₂ : ∀ m, f'' (η m) = η' (f'' m) := fun m => congrArg (fun φ => φ m) hf''
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [LinearMap.comp_apply, twistedAssocₗ_tmul, map_smul, map_add, map_sub,
    TensorProduct.map_tmul, h₁, h₂]

/-- The pentagon with two factors on the left, `η` being an involution. -/
theorem twistedAssocₗ_pentagon_left [NeZero (2 : k)] (γ : M →ₗ[k] M) (γ' : N →ₗ[k] N)
    {η : P →ₗ[k] P} (hη : η ∘ₗ η = LinearMap.id) :
    (twistedAssocₗ γ' η).lTensor M ∘ₗ twistedAssocₗ γ η ∘ₗ
        (TensorProduct.assoc k M N Q).toLinearMap.rTensor P =
      (TensorProduct.assoc k M N (Q ⊗[k] P)).toLinearMap ∘ₗ
        twistedAssocₗ (TensorProduct.map γ γ') η := by
  have hη' : ∀ n, η (η n) = n := fun n => congrArg (fun φ => φ n) hη
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext_fourfold fun x y z w => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    twistedAssocₗ_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
    map_smul, map_add, map_sub, hη', tmul_smul, tmul_add, tmul_sub]
  match_scalars <;> field_simp <;> ring

/-- The pentagon with two factors on the right, `γ` being an involution. -/
theorem twistedAssocₗ_pentagon_right [NeZero (2 : k)] {γ : M →ₗ[k] M} (η : P →ₗ[k] P)
    (η' : Q →ₗ[k] Q) (hγ : γ ∘ₗ γ = LinearMap.id) :
    (TensorProduct.assoc k N P Q).symm.toLinearMap.lTensor M ∘ₗ
        twistedAssocₗ γ (TensorProduct.map η η') =
      twistedAssocₗ γ η' ∘ₗ (twistedAssocₗ γ η).rTensor Q ∘ₗ
        (TensorProduct.assoc k (M ⊗[k] N) P Q).symm.toLinearMap := by
  have hγ' : ∀ m, γ (γ m) = m := fun m => congrArg (fun φ => φ m) hγ
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext_fourfold' fun x y z w => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    twistedAssocₗ_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
    map_smul, map_add, map_sub, hγ', ← smul_tmul', add_tmul, sub_tmul]
  match_scalars <;> field_simp <;> ring

/-- With the identity on the first factor the twisted associator is the associator. -/
theorem twistedAssocₗ_id_left [NeZero (2 : k)] (η : P →ₗ[k] P) :
    twistedAssocₗ (LinearMap.id : M →ₗ[k] M) η = (TensorProduct.assoc k M N P).toLinearMap := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [twistedAssocₗ_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  match_scalars <;> field_simp <;> ring

/-- With the identity on the last factor the twisted associator is the associator. -/
theorem twistedAssocₗ_id_right [NeZero (2 : k)] (γ : M →ₗ[k] M) :
    twistedAssocₗ γ (LinearMap.id : P →ₗ[k] P) = (TensorProduct.assoc k M N P).toLinearMap := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [twistedAssocₗ_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  match_scalars <;> field_simp <;> ring

end Linear

section Central

open CategoryTheory MonoidalCategory PrTensor

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The identity centered bimodule category of a central algebra `C` with another middle associator
`b`, which is the associator as soon as the first or the last object is a value of the central
functor. -/
def regularWithMiddle (C : CentralAlg A B)
    (b : TensorCat.BimoduleCategory C.carrier C.carrier C.carrier)
    (hl : ∀ (p : A.carrier × B.bop.carrier) (m d : C.carrier),
      b.middleAssocIso (C.functor.obj p).1 m d = α_ (C.functor.obj p).1 m d)
    (hr : ∀ (c m : C.carrier) (p : A.carrier × B.bop.carrier),
      b.middleAssocIso c m (C.functor.obj p).1 = α_ c m (C.functor.obj p).1) :
    CenteredBimod C C where
  toBimodCatB := { BimodCatB.regular C.toTensCat with bimodule := b }
  centering := (CenteredBimod.regular C).centering
  centering_naturality := (CenteredBimod.regular C).centering_naturality
  centering_left p (c : C.carrier) (m : C.carrier) :=
    ((CenteredBimod.regular C).centering_left p c m).trans
      (congrArg (fun t => (α_ (C.functor.obj p).1 c m).inv ≫ (((C.functor.obj p).2.β c).hom ▷ m) ≫
        (α_ c (C.functor.obj p).1 m).hom ≫ (c ◁ ((C.functor.obj p).2.β m).hom) ≫ t)
        (congrArg Iso.inv (hr c m p)).symm)
  centering_right p (m : C.carrier) (d : C.carrier) :=
    ((CenteredBimod.regular C).centering_right p m d).trans
      (congrArg (· ≫ (((C.functor.obj p).2.β m).hom ▷ d) ≫ (α_ m (C.functor.obj p).1 d).hom ≫
        (m ◁ ((C.functor.obj p).2.β d).hom) ≫ (α_ m d (C.functor.obj p).1).inv)
        (congrArg Iso.inv (hl p m d)).symm)
  centering_tensor p q (m : C.carrier) :=
    ((CenteredBimod.regular C).centering_tensor p q m).trans
      (congrArg (fun t => ((Functor.OplaxMonoidal.δ C.functor p q).f ▷ m) ≫
        (α_ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
          ((C.functor.obj p).1 ◁ ((C.functor.obj q).2.β m).hom) ≫ t ≫
            (((C.functor.obj p).2.β m).hom ▷ (C.functor.obj q).1) ≫
              (α_ m (C.functor.obj p).1 (C.functor.obj q).1).hom ≫
                (m ◁ (Functor.LaxMonoidal.μ C.functor p q).f))
        (congrArg Iso.inv (hl p m (C.functor.obj q).1)).symm)

end Central

section Action

open CategoryTheory MonoidalCategory PrTensor

variable {k : Type u} [Field k] {G : Type} [CommMonoid G]

/-- The twisted associator of the representations of a commutative monoid `G` with two elements
`g`, `h` of square `1`. -/
noncomputable def twistedAssoc [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1)
    (X Y Z : Action (ModuleCat.{u} k) G) : (X ⊗ Y) ⊗ Z ≅ X ⊗ Y ⊗ Z :=
  Action.mkIso
    { hom := ModuleCat.ofHom (twistedAssocₗ (X.ρ g).hom (Z.ρ h).hom)
      inv := ModuleCat.ofHom (twistedAssocInvₗ (X.ρ g).hom (Z.ρ h).hom)
      hom_inv_id := ModuleCat.hom_ext
        (twistedAssocInvₗ_comp_twistedAssocₗ (ρ_comp_ρ_self X hg) (ρ_comp_ρ_self Z hh))
      inv_hom_id := ModuleCat.hom_ext
        (twistedAssocₗ_comp_twistedAssocInvₗ (ρ_comp_ρ_self X hg) (ρ_comp_ρ_self Z hh)) }
    (fun a => ModuleCat.hom_ext
      (twistedAssocₗ_naturality (X.ρ a).hom (Y.ρ a).hom (Z.ρ a).hom (ρ_comp_ρ_comm X a g)
        (ρ_comp_ρ_comm Z a h)))

/-- The twisted associator is the associator when `g` acts on the first factor by the identity. -/
theorem twistedAssoc_of_left [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1)
    (X Y Z : Action (ModuleCat.{u} k) G) (hX : X.ρ g = 𝟙 _) :
    twistedAssoc hg hh X Y Z = α_ X Y Z := by
  have hX' : (X.ρ g).hom = LinearMap.id := congrArg ModuleCat.Hom.hom hX
  ext : 2
  rw [Action.associator_hom_hom]
  refine ModuleCat.hom_ext ((?_ : twistedAssocₗ (X.ρ g).hom (Z.ρ h).hom = _))
  rw [hX']
  exact twistedAssocₗ_id_left (Z.ρ h).hom

/-- The twisted associator is the associator when `h` acts on the last factor by the identity. -/
theorem twistedAssoc_of_right [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1)
    (X Y Z : Action (ModuleCat.{u} k) G) (hZ : Z.ρ h = 𝟙 _) :
    twistedAssoc hg hh X Y Z = α_ X Y Z := by
  have hZ' : (Z.ρ h).hom = LinearMap.id := congrArg ModuleCat.Hom.hom hZ
  ext : 2
  rw [Action.associator_hom_hom]
  refine ModuleCat.hom_ext ((?_ : twistedAssocₗ (X.ρ g).hom (Z.ρ h).hom = _))
  rw [hZ']
  exact twistedAssocₗ_id_right (X.ρ g).hom

/-- The representations of `G`, with their actions on themselves by the tensor product, and with
the twisted associator as middle associator. -/
@[instance_reducible]
noncomputable def twistedBimoduleCategory [NeZero (2 : k)] {g h : G} (hg : g * g = 1)
    (hh : h * h = 1) : TensorCat.BimoduleCategory (Action (ModuleCat.{u} k) G)
      (Action (ModuleCat.{u} k) G) (Action (ModuleCat.{u} k) G) where
  middleAssocIso := twistedAssoc hg hh
  middleAssocIso_hom_naturality f f' f'' := Action.Hom.ext <| ModuleCat.hom_ext <|
    twistedAssocₗ_naturality f.hom.hom f'.hom.hom f''.hom.hom
      (congrArg ModuleCat.Hom.hom (f.comm g)) (congrArg ModuleCat.Hom.hom (f''.comm h))
  pentagon_left c c' m d := by
    change (α_ c c' m).hom ▷ d ≫ (twistedAssoc hg hh c (c' ⊗ m) d).hom ≫
        c ◁ (twistedAssoc hg hh c' m d).hom =
      (twistedAssoc hg hh (c ⊗ c') m d).hom ≫ (α_ c c' (m ⊗ d)).hom
    ext : 1
    simp only [Action.comp_hom, Action.associator_hom_hom, Action.whiskerLeft_hom,
      Action.whiskerRight_hom]
    exact ModuleCat.hom_ext (twistedAssocₗ_pentagon_left (c.ρ g).hom (c'.ρ g).hom
      (ρ_comp_ρ_self d hh))
  pentagon_right c m d d' := by
    change (twistedAssoc hg hh c m (d ⊗ d')).hom ≫ c ◁ (α_ m d d').inv =
      (α_ (c ⊗ m) d d').inv ≫ (twistedAssoc hg hh c m d).hom ▷ d' ≫
        (twistedAssoc hg hh c (m ⊗ d) d').hom
    ext : 1
    simp only [Action.comp_hom, Action.associator_inv_hom, Action.whiskerLeft_hom,
      Action.whiskerRight_hom]
    exact ModuleCat.hom_ext (twistedAssocₗ_pentagon_right (d.ρ h).hom (d'.ρ h).hom
      (ρ_comp_ρ_self c hg))
  triangle_left m d := by
    change (twistedAssoc hg hh (𝟙_ _) m d).hom ≫ (λ_ (m ⊗ d)).hom = (λ_ m).hom ▷ d
    rw [twistedAssoc_of_left hg hh (𝟙_ _) m d rfl]
    simp
  triangle_right c m := by
    change (twistedAssoc hg hh c m (𝟙_ _)).hom ≫ c ◁ (ρ_ m).hom = (ρ_ (c ⊗ m)).hom
    rw [twistedAssoc_of_right hg hh c m (𝟙_ _) rfl]
    simp

/-- If the twisted associator of `X`, `Y`, `Z` is the associator, then so is that of `X'`, `Y`, `Z'`
for objects `X'` and `Z'` isomorphic to `X` and `Z`. -/
theorem twistedAssoc_eq_of_iso [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1)
    {X X' Y Z Z' : Action (ModuleCat.{u} k) G} (i : X ≅ X') (j : Z ≅ Z')
    (H : twistedAssoc hg hh X Y Z = α_ X Y Z) : twistedAssoc hg hh X' Y Z' = α_ X' Y Z' := by
  have h1 : ((i.hom ⊗ₘ 𝟙 Y) ⊗ₘ j.hom) ≫ (twistedAssoc hg hh X' Y Z').hom =
      (twistedAssoc hg hh X Y Z).hom ≫ (i.hom ⊗ₘ 𝟙 Y ⊗ₘ j.hom) :=
    (twistedBimoduleCategory hg hh).middleAssocIso_hom_naturality i.hom (𝟙 Y) j.hom
  rw [H, ← associator_naturality] at h1
  exact Iso.ext ((cancel_epi _).1 h1)

/-- On a character `χ` with `χ g = χ h = -1` the twisted associator is `-1` times the associator, so
it is another isomorphism. -/
theorem twistedAssoc_charRep_ne [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1)
    (χ : G →* k) (hχ : χ g = -1) (hχ' : χ h = -1) :
    twistedAssoc hg hh (charRep χ) (charRep χ) (charRep χ) ≠ α_ _ _ _ := by
  intro H
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  have h0 := congrArg (fun e : (charRep χ ⊗ charRep χ) ⊗ charRep χ ≅
    charRep χ ⊗ charRep χ ⊗ charRep χ => e.hom.hom) H
  rw [Action.associator_hom_hom] at h0
  have h1 : twistedAssocₗ ((charRep χ).ρ g).hom ((charRep χ).ρ h).hom =
      (TensorProduct.assoc k k k k).toLinearMap := congrArg ModuleCat.Hom.hom h0
  have h3 := LinearMap.congr_fun h1 (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] (1 : k))
  have e1 : ((charRep χ).ρ g).hom (1 : k) = -1 := by rw [charRep_ρ_apply, hχ, mul_one]
  have e2 : ((charRep χ).ρ h).hom (1 : k) = -1 := by rw [charRep_ρ_apply, hχ', mul_one]
  rw [twistedAssocₗ_tmul, e1, e2] at h3
  have h4 := congrArg (fun t => TensorProduct.lid k k (TensorProduct.lid k (k ⊗[k] k) t)) h3
  simp at h4
  exact h2 (by linear_combination -h4 - inv_mul_cancel₀ h2)

/-- The values of the central functor of `repVectCentralAlg k G` carry the trivial action. -/
theorem repVectCentralAlg_functor_ρ
    (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier) (a : G) :
    ((repVectCentralAlg k G).functor.obj p).1.ρ a = 𝟙 _ := by
  change ((trivialFunctor k G).obj p.1 ⊗ (trivialFunctor k G).obj p.2).ρ a = 𝟙 _
  rw [Action.tensor_ρ]
  exact MonoidalCategory.id_tensorHom_id _ _

end Action

end PrTensorLemmas
