import Canon.StringNet.Cylinder
import Canon.TuraevViro.Extended.Projector
import Canon.Lemmas.StringNet.EdgeMoveCylinder
import Canon.Lemmas.StringNet.ExtendedCylinder
import Canon.Lemmas.StringNet.ExtendedCylinderVecG
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pivotal

/-!
# Values of the cylinder operator of an extended surface

The cylinder operator of an extended surface (`TuraevViro.cylinderOperator`) on the
sphere with one vertex, one edge and two faces, each face an ordinary 2-cell or an embedded
disc coloured by the unit object with a half-braiding, and for the graded vector spaces of a
finite group with the half-braidings of characters.

## Main statements

* `StringNet.cylinderOperator_comp_self_of_unit`: for discs coloured by the unit object
  of the Drinfeld centre the cylinder operator is a projector.
* `StringNet.cylinderOperator_loopSphere_of_crossScalar`: the operator on the sphere
  with one vertex, from the scalars of the crossings.
* `StringNet.cylinderOperator_loopSphere_vecG_disc_eq`,
  `StringNet.cylinderOperator_loopSphere_vecG_two_discs_eq`: graded vector spaces, one
  or two embedded discs coloured by characters.
-/

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB
open scoped TensorProduct

universe w v u t

section Unit

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The cylinder operator is a projector, for a spherical fusion category in characteristic
zero and embedded discs coloured by the unit object of the Drinfeld centre. -/
theorem cylinderOperator_comp_self_of_unit (Y : F → Option (Center C))
    (hY : ∀ f, Y f = none ∨ Y f = some (𝟙_ (Center C)))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}) :
    TuraevViro.cylinderOperator k M o base Y r ∘ₗ TuraevViro.cylinderOperator k M o base Y r =
      TuraevViro.cylinderOperator k M o base Y r := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_comp_cylinderOperator_unit k M o base Y hY r
  have hA : weightedCylinderSum k M o base.1 r.1 ∘ₗ weightedCylinderSum k M o base.1 r.1 =
      weightedCylinderSum k M o base.1 r.1 :=
    weightedCylinderSum_comp_weightedCylinderSum k M o base.1 base.2 r.1
      fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  refine LinearMap.ext fun x => Φ.injective ?_
  have h1 := fun z => LinearMap.congr_fun hΦ z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [LinearMap.comp_apply, h1, h1,
    ← LinearMap.comp_apply (weightedCylinderSum k M o base.1 r.1), hA]

end Unit

section LoopSphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- On the sphere with one vertex, one edge and two faces, let each face `f` be an ordinary
2-cell, with `c f i = 1` for all classes `i`, or an embedded disc coloured by the unit object
with a half-braiding `β` whose inverse at the dual of the chosen simple object of every class
`i` is `c f i` times the unit isomorphisms. The cylinder operator is the multiplication by the
sum over the classes `i` of `c 0 i * c 1 i` times the square of the dimension of `i`, divided
by the sum of the squares of the dimensions: the loop around the vertex crosses the legs of the
discs and bounds a disc on the other side. -/
theorem cylinderOperator_loopSphere_of_crossScalar (Y : Fin 2 → Option (Center C))
    (c : Fin 2 → SimpleClass C → k)
    (hY : ∀ f, (Y f = none ∧ ∀ i, c f i = 1) ∨
      ∃ β : HalfBraiding (𝟙_ C), Y f = some ⟨𝟙_ C, β⟩ ∧ ∀ i : SimpleClass C,
        (β.β ((i.out)ᘁ)).inv = c f i • ((ρ_ ((i.out)ᘁ)).hom ≫ (λ_ ((i.out)ᘁ)).inv))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}) :
    TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase Y r =
      ((∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ *
        ∑ᶠ i : SimpleClass C, c 0 i * c 1 i * scalarDim k i.out ^ 2) • LinearMap.id := by
  have hex : ∀ f, ∃ bf : Option (HalfBraiding (𝟙_ C)), Y f = unitDisc bf ∧
      ∀ i : SimpleClass C, IsCrossScalar k bf ((i.out)ᘁ) (c f i) := fun f => by
    rcases hY f with ⟨h, hc⟩ | ⟨β, h, hc⟩
    · exact ⟨none, h, hc⟩
    · exact ⟨some β, h, hc⟩
  choose b hb hc' using hex
  obtain rfl : Y = fun f => unitDisc (b f) := funext hb
  exact cylinderOperator_loopSphere_unitDisc k b c hc' r

end LoopSphere

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- Graded vector spaces of a finite group `G`, on the sphere with one vertex, one edge and two
faces: let each face `f` be an ordinary 2-cell, with `χ f` the trivial character, or an
embedded disc coloured by the unit object with a half-braiding that is `χ f g` times the unit
isomorphisms at the one-dimensional object of degree `g`, for a character `χ f` of `G`. The
cylinder operator is the multiplication by the mean of `χ 0 * χ 1` over the group. -/
theorem cylinderOperator_loopSphere_vecG_mean (χ : Fin 2 → G →* kˣ)
    (Y : Fin 2 → Option (Center (VecG k ω)))
    (hY : ∀ f, (Y f = none ∧ χ f = 1) ∨
      ∃ β : HalfBraiding (𝟙_ (VecG k ω)), Y f = some ⟨𝟙_ (VecG k ω), β⟩ ∧ ∀ g : G,
        (β.β (single k ω g)).hom =
          ((χ f g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase Y r =
      ((Nat.card G : k)⁻¹ * ∑ᶠ g : G, ((χ 0 g : kˣ) : k) * ((χ 1 g : kˣ) : k)) •
        LinearMap.id := by
  have h := cylinderOperator_loopSphere_of_crossScalar k Y
    (fun f i => ((χ f (classDeg k ω i) : kˣ) : k)) (fun f => by
      rcases hY f with ⟨h, hχ⟩ | ⟨β, h, hβ⟩
      · exact Or.inl ⟨h, fun i => by rw [hχ, MonoidHom.one_apply, Units.val_one]⟩
      · refine Or.inr ⟨β, h, fun i => ?_⟩
        have h1 := isCrossScalar_of_single (fun g => χ f g) β hβ i
        rwa [map_inv, inv_inv] at h1) r
  rw [h, finsum_scalarDim_sq]
  congr 2
  simp only [scalarDim_simpleClass_out, one_pow, mul_one]
  exact finsum_classDeg fun g => ((χ 0 g : kˣ) : k) * ((χ 1 g : kˣ) : k)

/-- **The sphere with one embedded disc.**  For graded vector spaces of a finite group `G`, on
the sphere with one vertex whose first face is an embedded disc coloured by the unit object
with the half-braiding of a character `χ` of `G`, the cylinder operator is the identity if `χ`
is trivial and zero otherwise. -/
theorem cylinderOperator_loopSphere_vecG_disc_eq (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ = 1 → TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
      ![some ⟨𝟙_ (VecG k ω), β⟩, none] r = LinearMap.id) ∧
    (χ ≠ 1 → TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
      ![some ⟨𝟙_ (VecG k ω), β⟩, none] r = 0) := by
  have h := cylinderOperator_loopSphere_vecG_mean ω ![χ, 1]
    ![some ⟨𝟙_ (VecG k ω), β⟩, none] (fun f => by
      fin_cases f
      · exact Or.inr ⟨β, rfl, hβ⟩
      · exact Or.inl ⟨rfl, rfl⟩) r
  have hm := mean_character_mul (k := k) χ 1
  rw [show χ * 1 = χ from mul_one χ] at hm
  change _ = ((Nat.card G : k)⁻¹ * ∑ᶠ g : G, ((χ g : kˣ) : k) *
    (((1 : G →* kˣ) g : kˣ) : k)) • LinearMap.id at h
  refine ⟨fun hχ => ?_, fun hχ => ?_⟩
  · exact h.trans ((congrArg (· • LinearMap.id) (hm.1 hχ)).trans (one_smul _ _))
  · exact h.trans ((congrArg (· • LinearMap.id) (hm.2 hχ)).trans (zero_smul _ _))

/-- **The sphere with two embedded discs.**  For graded vector spaces of a finite group `G`, on
the sphere with one vertex whose two faces are embedded discs coloured by the unit object with
the half-braidings of characters `χ₀` and `χ₁` of `G`, the cylinder operator is the identity if
`χ₀ * χ₁` is trivial and zero otherwise. -/
theorem cylinderOperator_loopSphere_vecG_two_discs_eq (χ₀ χ₁ : G →* kˣ)
    (β₀ β₁ : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₀ : ∀ g : G, (β₀.β (single k ω g)).hom =
      ((χ₀ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (hβ₁ : ∀ g : G, (β₁.β (single k ω g)).hom =
      ((χ₁ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ₀ * χ₁ = 1 → TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
      ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] r = LinearMap.id) ∧
    (χ₀ * χ₁ ≠ 1 → TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
      ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] r = 0) := by
  have h := cylinderOperator_loopSphere_vecG_mean ω ![χ₀, χ₁]
    ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] (fun f => by
      fin_cases f
      · exact Or.inr ⟨β₀, rfl, hβ₀⟩
      · exact Or.inr ⟨β₁, rfl, hβ₁⟩) r
  have hm := mean_character_mul (k := k) χ₀ χ₁
  change _ = ((Nat.card G : k)⁻¹ * ∑ᶠ g : G, ((χ₀ g : kˣ) : k) * ((χ₁ g : kˣ) : k)) •
    LinearMap.id at h
  refine ⟨fun hχ => ?_, fun hχ => ?_⟩
  · exact h.trans ((congrArg (· • LinearMap.id) (hm.1 hχ)).trans (one_smul _ _))
  · exact h.trans ((congrArg (· • LinearMap.id) (hm.2 hχ)).trans (zero_smul _ _))

/-- **A disc that admits no state.**  For graded vector spaces of a finite group `G` and a
character `χ` of `G` that is not trivial, the unit object has a half-braiding that is `χ g`
times the unit isomorphisms at the one-dimensional object of degree `g`, and on the sphere with
one vertex whose first face is an embedded disc of this colour the cylinder operator is not
the identity: it is zero on a state space that is not zero. -/
theorem exists_halfBraiding_cylinderOperator_loopSphere_ne_id (χ : G →* kˣ) (hχ : χ ≠ 1)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    ∃ β : HalfBraiding (𝟙_ (VecG k ω)),
      (∀ g : G, (β.β (single k ω g)).hom =
        ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv)) ∧
      TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
        ![some ⟨𝟙_ (VecG k ω), β⟩, none] r ≠ LinearMap.id := by
  obtain ⟨β, hβ⟩ := exists_halfBraiding_unit (ω := ω) χ
  refine ⟨β, hβ, fun h => ?_⟩
  have h0 := (cylinderOperator_loopSphere_vecG_disc_eq ω χ β hβ r).2 hχ
  have hY : (fun f => unitDisc ((![some β, none] : Fin 2 → Option (HalfBraiding
      (𝟙_ (VecG k ω)))) f)) = ![some ⟨𝟙_ (VecG k ω), β⟩, none] :=
    funext fun f => by fin_cases f <;> rfl
  have key : ∀ Y : Fin 2 → Option (Center (VecG k ω)),
      (fun f => unitDisc ((![some β, none] : Fin 2 → Option (HalfBraiding
        (𝟙_ (VecG k ω)))) f)) = Y →
      ∃ v : extendedStateSpace k (VecG k ω) loopSphere loopSphereOrientation loopSphereBase Y,
        v ≠ 0 := by
    rintro _ rfl
    exact exists_ne_zero_extendedStateSpace_unitDisc k loopSphere loopSphereOrientation
      loopSphereBase _
  obtain ⟨v, hv⟩ := key _ hY
  exact hv ((LinearMap.congr_fun h v).symm.trans (LinearMap.congr_fun h0 v))

end VecG

end StringNet
