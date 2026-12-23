/-
The cylinder operator of the sphere with one disc coloured by graded vector spaces.
-/
import Canon.Lemmas.StringNet.ExtendedColourMap
import Canon.Lemmas.StringNet.ExtendedCylinderRange

/-!
# The sphere with one disc coloured by graded vector spaces

On the sphere with one vertex the naturality of the cylinder operator in the colours of the discs
gives the operator for a disc coloured by a tensor product, in the Drinfeld centre of the graded
vector spaces of a finite group, of two characters, bounds the operator for a disc whose colour has
a character as a retract, and shows that the operator for the direct sum of the trivial character
and a nontrivial one is the projection onto the first summand.

## Main statements

* `StringNet.cylinderOperator_loopSphere_vecG_disc_tensor_eq`: the sphere with one
  embedded disc coloured by the tensor product of two characters.
* `StringNet.range_cylinderOperator_loopSphere_vecG_disc_ne_of_retract`: the sphere
  with one embedded disc whose colour has a character as a retract.
* `StringNet.exists_cylinderOperator_loopSphere_vecG_disc_comp_self`: for the direct
  sum of the trivial character and a nontrivial one the operator on the sphere is a projector
  whose range is a line, neither zero nor the whole state space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section VecG

open TensorCat.VecG CombinatorialMapB PivotalCategoryB Limits

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- The two colourings of the sphere with one vertex whose first face is an embedded disc, for
two isomorphic colours of the disc. -/
private theorem loopSphere_disc_iso {y y' : Center (VecG k ω)} (e : y ≅ y') (f : Fin 2) :
    ((![some y, none] : Fin 2 → Option (Center (VecG k ω))) f = none ∧
        (![some y', none] : Fin 2 → Option (Center (VecG k ω))) f = none) ∨
      ∃ z z' : Center (VecG k ω), (![some y, none] : Fin 2 → Option (Center (VecG k ω))) f =
        some z ∧ (![some y', none] : Fin 2 → Option (Center (VecG k ω))) f = some z' ∧
          Nonempty (z ≅ z') := by
  fin_cases f
  · exact Or.inr ⟨y, y', rfl, rfl, ⟨e⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- **The sphere with one embedded disc, for a colour over any object.**  For graded vector
spaces of a finite group `G`, on the sphere with one vertex whose first face is an embedded
disc coloured by an object `y` of the Drinfeld centre that is isomorphic to the unit object
with the half-braiding of a character `χ` of `G`, the cylinder operator is the identity if `χ`
is trivial and zero otherwise. -/
theorem cylinderOperator_loopSphere_vecG_disc_of_iso (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (y : Center (VecG k ω)) (e : y ≅ ⟨𝟙_ (VecG k ω), β⟩)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ = 1 → TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
      ![some y, none] r = LinearMap.id) ∧
    (χ ≠ 1 → TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
      ![some y, none] r = 0) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_comp_cylinderOperator_of_nonempty_iso k loopSphere
    loopSphereOrientation loopSphereBase ![some y, none] ![some ⟨𝟙_ (VecG k ω), β⟩, none]
    (loopSphere_disc_iso ω e) r
  have h := cylinderOperator_loopSphere_vecG_disc_eq ω χ β hβ r
  refine ⟨fun hχ => ?_, fun hχ => ?_⟩
  · rw [h.1 hχ, LinearMap.id_comp] at hΦ
    exact LinearMap.ext fun x => Φ.injective (LinearMap.congr_fun hΦ x)
  · rw [h.2 hχ, LinearMap.zero_comp] at hΦ
    exact LinearMap.ext fun x =>
      Φ.injective ((LinearMap.congr_fun hΦ x).trans (map_zero Φ).symm)

/-- For graded vector spaces of a finite group `G`, on the sphere with one vertex whose first
face is an embedded disc coloured by an object of the Drinfeld centre that is isomorphic to the
unit object with the half-braiding of a character `χ` of `G`, the range of the cylinder
operator is the whole state space, a line, if `χ` is trivial, and zero otherwise. -/
theorem range_cylinderOperator_loopSphere_vecG_disc_of_iso (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (y : Center (VecG k ω)) (e : y ≅ ⟨𝟙_ (VecG k ω), β⟩)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ = 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
        loopSphereBase ![some y, none] r) = ⊤ ∧
      Module.finrank k (LinearMap.range (TuraevViro.cylinderOperator k loopSphere
        loopSphereOrientation loopSphereBase ![some y, none] r)) = 1) ∧
    (χ ≠ 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
      loopSphereBase ![some y, none] r) = ⊥) := by
  have h := cylinderOperator_loopSphere_vecG_disc_of_iso ω χ β hβ y e r
  refine ⟨fun hχ => ⟨?_, ?_⟩, fun hχ => ?_⟩
  · rw [h.1 hχ, LinearMap.range_id]
  · obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_map_range_cylinderOperator_of_nonempty_iso k
      loopSphere loopSphereOrientation loopSphereBase ![some y, none]
      ![some ⟨𝟙_ (VecG k ω), β⟩, none] (loopSphere_disc_iso ω e) r
    rw [← Φ.finrank_map_eq, hΦ]
    exact (finrank_range_cylinderOperator_loopSphere_vecG_disc ω χ β hβ r).1 hχ
  · rw [h.2 hχ, LinearMap.range_zero]

/-- **A disc coloured by a tensor product.**  For graded vector spaces of a finite group `G`,
on the sphere with one vertex whose first face is an embedded disc coloured by the tensor
product, in the Drinfeld centre, of the unit object with the half-braiding of a character `χ₀`
and the unit object with the half-braiding of a character `χ₁`, the cylinder operator is the
identity if `χ₀ * χ₁` is trivial and zero otherwise. -/
theorem cylinderOperator_loopSphere_vecG_disc_tensor_eq (χ₀ χ₁ : G →* kˣ)
    (β₀ β₁ : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₀ : ∀ g : G, (β₀.β (single k ω g)).hom =
      ((χ₀ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (hβ₁ : ∀ g : G, (β₁.β (single k ω g)).hom =
      ((χ₁ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ₀ * χ₁ = 1 → TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
      ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r = LinearMap.id) ∧
    (χ₀ * χ₁ ≠ 1 → TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
      ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r = 0) :=
  cylinderOperator_loopSphere_vecG_disc_of_iso ω (χ₀ * χ₁) (β₀.tensorUnit β₁)
    (fun g => (HalfBraiding.tensorUnit_hom k (hβ₀ g) (hβ₁ g)).trans
      (by rw [MonoidHom.mul_apply, Units.val_mul]))
    _ (Center.tensorUnitIso β₀ β₁) r

/-- For graded vector spaces of a finite group `G`, on the sphere with one vertex whose first
face is an embedded disc coloured by the tensor product, in the Drinfeld centre, of the unit
object with the half-braidings of two characters `χ₀` and `χ₁`, the range of the cylinder
operator is the whole state space, a line, if `χ₀ * χ₁` is trivial, and zero otherwise. -/
theorem range_cylinderOperator_loopSphere_vecG_disc_tensor (χ₀ χ₁ : G →* kˣ)
    (β₀ β₁ : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₀ : ∀ g : G, (β₀.β (single k ω g)).hom =
      ((χ₀ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (hβ₁ : ∀ g : G, (β₁.β (single k ω g)).hom =
      ((χ₁ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ₀ * χ₁ = 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere
        loopSphereOrientation loopSphereBase
        ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r) = ⊤ ∧
      Module.finrank k (LinearMap.range (TuraevViro.cylinderOperator k loopSphere
        loopSphereOrientation loopSphereBase
        ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r)) = 1) ∧
    (χ₀ * χ₁ ≠ 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere
      loopSphereOrientation loopSphereBase
      ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r) = ⊥) :=
  range_cylinderOperator_loopSphere_vecG_disc_of_iso ω (χ₀ * χ₁) (β₀.tensorUnit β₁)
    (fun g => (HalfBraiding.tensorUnit_hom k (hβ₀ g) (hβ₁ g)).trans
      (by rw [MonoidHom.mul_apply, Units.val_mul]))
    _ (Center.tensorUnitIso β₀ β₁) r

/-- **A colour with a character as a direct summand.**  For graded vector spaces of a finite
group `G`, let the first face of the sphere with one vertex be an embedded disc coloured by an
object `y` of the Drinfeld centre of which the unit object with the half-braiding of a
character `χ` of `G` is a retract. Then the range of the cylinder operator is not zero if `χ`
is trivial, and not the whole state space if `χ` is not trivial. -/
theorem range_cylinderOperator_loopSphere_vecG_disc_ne_of_retract (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (y : Center (VecG k ω)) (ψ : Quiver.Hom (V := Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β⟩ y)
    (π : y ⟶ ⟨𝟙_ (VecG k ω), β⟩) (h : ψ ≫ π = 𝟙 _)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ = 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
      loopSphereBase ![some y, none] r) ≠ ⊥) ∧
    (χ ≠ 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
      loopSphereBase ![some y, none] r) ≠ ⊤) := by
  have hid := extendedStateSpaceMap_comp_eq_id k loopSphere loopSphereOrientation
    loopSphereBase (discHomFirst ψ) (discHomFirst π) (discWordMap_discHomFirst_comp ψ π h)
  have hnat := extendedStateSpaceMap_comp_cylinderOperator k loopSphere
    loopSphereOrientation loopSphereBase (discHomFirst π) r
  have hv := cylinderOperator_loopSphere_vecG_disc_eq ω χ β hβ r
  have hdim := finrank_extendedStateSpace_loopSphere_of_unit k
    (![some ⟨𝟙_ (VecG k ω), β⟩, none] : Fin 2 → Option (Center (VecG k ω))) fun f => by
      fin_cases f
      · exact Or.inr ⟨β, rfl⟩
      · exact Or.inl rfl
  have hne : (LinearMap.id : extendedStateSpace k (VecG k ω) loopSphere loopSphereOrientation
      loopSphereBase ![some ⟨𝟙_ (VecG k ω), β⟩, none] →ₗ[k] _) ≠ 0 := fun h0 => by
    have hbot : (⊤ : Submodule k (extendedStateSpace k (VecG k ω) loopSphere
        loopSphereOrientation loopSphereBase ![some ⟨𝟙_ (VecG k ω), β⟩, none])) = ⊥ := by
      rw [← LinearMap.range_id, h0, LinearMap.range_zero]
    rw [← finrank_top, hbot, finrank_bot] at hdim
    exact zero_ne_one hdim
  refine ⟨fun hχ h0 => hne ?_, fun hχ h1 => hne ?_⟩
  · rw [LinearMap.range_eq_bot] at h0
    rw [h0, LinearMap.comp_zero, hv.1 hχ, LinearMap.id_comp] at hnat
    rw [← hid, ← hnat, LinearMap.zero_comp]
  · rw [hv.2 hχ, LinearMap.zero_comp] at hnat
    have hπ : extendedStateSpaceMap k loopSphere loopSphereOrientation loopSphereBase
        (discHomFirst π) = 0 := LinearMap.ext fun x => by
      obtain ⟨z, rfl⟩ : x ∈ LinearMap.range (TuraevViro.cylinderOperator k loopSphere
        loopSphereOrientation loopSphereBase ![some y, none] r) := h1 ▸ Submodule.mem_top
      exact LinearMap.congr_fun hnat z
    rw [← hid, hπ, LinearMap.zero_comp]

/-- **The sphere with one embedded disc coloured by a direct sum of two characters.**  For
graded vector spaces of a finite group `G`, let the first face of the sphere with one vertex be
an embedded disc coloured by an object `y` of the Drinfeld centre that is a direct sum of the
unit object with the half-braidings of the trivial character and of a character that is not
trivial. Then the cylinder operator is the projection onto the summand of the trivial
character: the map induced by the projection followed by the map induced by the inclusion. -/
theorem cylinderOperator_loopSphere_vecG_disc_of_total (χ : G →* kˣ) (hχ : χ ≠ 1)
    (β₁ β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₁ : ∀ g : G, (β₁.β (single k ω g)).hom =
      (((1 : G →* kˣ) g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (y : Center (VecG k ω)) (ψ₀ : Quiver.Hom (V := Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β₁⟩ y)
    (π₀ : y ⟶ ⟨𝟙_ (VecG k ω), β₁⟩)
    (ψ₁ : Quiver.Hom (V := Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β⟩ y)
    (π₁ : y ⟶ ⟨𝟙_ (VecG k ω), β⟩) (ht : π₀.f ≫ ψ₀.f + π₁.f ≫ ψ₁.f = 𝟙 y.1)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
        ![some y, none] r =
      extendedStateSpaceMap k loopSphere loopSphereOrientation loopSphereBase
          (discHomFirst ψ₀) ∘ₗ
        extendedStateSpaceMap k loopSphere loopSphereOrientation loopSphereBase
          (discHomFirst π₀) := by
  have h := cylinderOperator_eq_add k loopSphere loopSphereOrientation loopSphereBase
    (discHomFirst ψ₀) (discHomFirst π₀) (discHomFirst ψ₁) (discHomFirst π₁) 0
    (fun W => by
      show π₀.f ▷ W ≫ ψ₀.f ▷ W + π₁.f ▷ W ≫ ψ₁.f ▷ W = 𝟙 _
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← MonoidalPreadditive.add_whiskerRight, ht,
        id_whiskerRight])
    (fun f hf W => by
      fin_cases f
      · exact absurd rfl hf
      · exact Category.comp_id _)
    (fun f hf W => by
      fin_cases f
      · exact absurd rfl hf
      · exact Category.comp_id _) r
  rw [h, (cylinderOperator_loopSphere_vecG_disc_eq ω 1 β₁ hβ₁ r).1 rfl,
    (cylinderOperator_loopSphere_vecG_disc_eq ω χ β hβ r).2 hχ, LinearMap.id_comp,
    LinearMap.zero_comp, LinearMap.comp_zero, add_zero]

/-- For graded vector spaces of a finite group `G`, on the sphere with one vertex whose first
face is an embedded disc coloured by a direct sum of the unit object with the half-braidings of
the trivial character and of a character that is not trivial, the range of the cylinder
operator is a line. -/
theorem finrank_range_cylinderOperator_loopSphere_vecG_disc_of_total (χ : G →* kˣ)
    (hχ : χ ≠ 1) (β₁ β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₁ : ∀ g : G, (β₁.β (single k ω g)).hom =
      (((1 : G →* kˣ) g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (y : Center (VecG k ω)) (ψ₀ : Quiver.Hom (V := Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β₁⟩ y)
    (π₀ : y ⟶ ⟨𝟙_ (VecG k ω), β₁⟩)
    (ψ₁ : Quiver.Hom (V := Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β⟩ y)
    (π₁ : y ⟶ ⟨𝟙_ (VecG k ω), β⟩) (h₀ : ψ₀ ≫ π₀ = 𝟙 _)
    (ht : π₀.f ≫ ψ₀.f + π₁.f ≫ ψ₁.f = 𝟙 y.1)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    Module.finrank k (LinearMap.range (TuraevViro.cylinderOperator k loopSphere
      loopSphereOrientation loopSphereBase ![some y, none] r)) = 1 := by
  have hid := extendedStateSpaceMap_comp_eq_id k loopSphere loopSphereOrientation
    loopSphereBase (discHomFirst ψ₀) (discHomFirst π₀) (discWordMap_discHomFirst_comp ψ₀ π₀ h₀)
  have hsurj : Function.Surjective (extendedStateSpaceMap k loopSphere loopSphereOrientation
      loopSphereBase (discHomFirst π₀)) := fun x =>
    ⟨extendedStateSpaceMap k loopSphere loopSphereOrientation loopSphereBase (discHomFirst ψ₀) x,
      LinearMap.congr_fun hid x⟩
  have hinj : Function.Injective (extendedStateSpaceMap k loopSphere loopSphereOrientation
      loopSphereBase (discHomFirst ψ₀)) := fun x x' hx => by
    have := congrArg (extendedStateSpaceMap k loopSphere loopSphereOrientation loopSphereBase
      (discHomFirst π₀)) hx
    exact (LinearMap.congr_fun hid x).symm.trans (this.trans (LinearMap.congr_fun hid x'))
  rw [cylinderOperator_loopSphere_vecG_disc_of_total ω χ hχ β₁ β hβ₁ hβ y ψ₀ π₀ ψ₁ π₁
    ht r, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj),
    LinearMap.finrank_range_of_inj hinj]
  exact finrank_extendedStateSpace_loopSphere_of_unit k _ fun f => by
    fin_cases f
    · exact Or.inr ⟨β₁, rfl⟩
    · exact Or.inl rfl

/-- **A colour over a direct sum with a proper projector.**  For graded vector spaces of a
finite group `G` with a character `χ` that is not trivial, there is an object of the Drinfeld
centre over a direct sum of two copies of the unit object, the direct sum of the unit object
with the half-braidings of the trivial character and of `χ`, such that on the sphere with one
vertex whose first face is an embedded disc of this colour the cylinder operator is a
projector whose range is a line, neither zero nor the whole state space. -/
theorem exists_cylinderOperator_loopSphere_vecG_disc_comp_self (χ : G →* kˣ)
    (hχ : χ ≠ 1)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    ∃ (c : BinaryBicone (𝟙_ (VecG k ω)) (𝟙_ (VecG k ω))) (y : Center (VecG k ω)),
      Nonempty c.IsBilimit ∧ y.1 = c.pt ∧
      TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
          ![some y, none] r ∘ₗ
        TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
          ![some y, none] r =
        TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
          ![some y, none] r ∧
      LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
        loopSphereBase ![some y, none] r) ≠ ⊥ ∧
      LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
        loopSphereBase ![some y, none] r) ≠ ⊤ ∧
      Module.finrank k (LinearMap.range (TuraevViro.cylinderOperator k loopSphere
        loopSphereOrientation loopSphereBase ![some y, none] r)) = 1 := by
  obtain ⟨β₁, hβ₁⟩ := exists_halfBraiding_unit (ω := ω) (1 : G →* kˣ)
  obtain ⟨β, hβ⟩ := exists_halfBraiding_unit (ω := ω) χ
  have hbi : HasBinaryBiproduct (𝟙_ (VecG k ω)) (𝟙_ (VecG k ω)) := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := VecG k ω)
    exact ha ▸ inferInstance
  obtain ⟨y, ψ₀, π₀, ψ₁, π₁, hy, h₀, h₁, ht⟩ := Center.exists_retracts
    (⟨𝟙_ (VecG k ω), β₁⟩ : Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β⟩
    (BinaryBiproduct.bicone (𝟙_ (VecG k ω)) (𝟙_ (VecG k ω))) biprod.total
  have hA := cylinderOperator_loopSphere_vecG_disc_of_total ω χ hχ β₁ β hβ₁ hβ y ψ₀
    π₀ ψ₁ π₁ ht r
  have hid := extendedStateSpaceMap_comp_eq_id k loopSphere loopSphereOrientation
    loopSphereBase (discHomFirst ψ₀) (discHomFirst π₀) (discWordMap_discHomFirst_comp ψ₀ π₀ h₀)
  refine ⟨_, y, ⟨BinaryBiproduct.isBilimit _ _⟩, hy, ?_,
    (range_cylinderOperator_loopSphere_vecG_disc_ne_of_retract ω 1 β₁ hβ₁ y ψ₀ π₀ h₀
      r).1 rfl,
    (range_cylinderOperator_loopSphere_vecG_disc_ne_of_retract ω χ β hβ y ψ₁ π₁ h₁
      r).2 hχ,
    finrank_range_cylinderOperator_loopSphere_vecG_disc_of_total ω χ hχ β₁ β hβ₁ hβ y
      ψ₀ π₀ ψ₁ π₁ h₀ ht r⟩
  rw [hA]
  exact LinearMap.ext fun x => congrArg
    (extendedStateSpaceMap k loopSphere loopSphereOrientation loopSphereBase (discHomFirst ψ₀))
    (LinearMap.congr_fun hid
      (extendedStateSpaceMap k loopSphere loopSphereOrientation loopSphereBase
        (discHomFirst π₀) x))

end VecG

end StringNet
