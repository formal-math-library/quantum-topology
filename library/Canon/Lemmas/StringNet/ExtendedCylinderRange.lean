import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.ExtendedCylinderSphere

/-!
# The range of the cylinder operator of an extended surface

The range of the cylinder operator of an extended surface
(`TuraevViro.cylinderOperator`): for discs coloured by the unit object of the Drinfeld
centre it corresponds to the range of the state-sum operator of the cylinder over the surface
without discs and consists of the vectors fixed by the operator; on the sphere with one vertex
and embedded discs coloured by characters of a finite group it is the whole state space, a
line, or zero.

## Main statements

* `StringNet.exists_linearEquiv_map_range_cylinderOperator_unit`: discs coloured by the
  unit object of the Drinfeld centre can be removed.
* `StringNet.mem_range_cylinderOperator_iff_of_unit`: the range is the space of fixed
  vectors.
* `StringNet.range_cylinderOperator_loopSphere_vecG_disc`,
  `StringNet.range_cylinderOperator_loopSphere_vecG_two_discs`: graded vector spaces,
  one or two embedded discs coloured by characters.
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

/-- For embedded discs coloured by the unit object of the Drinfeld centre, the removal of the
discs carries the range of the cylinder operator onto the range of the state-sum operator of
the cylinder over the surface without discs. -/
theorem exists_linearEquiv_map_range_cylinderOperator_unit
    (Y : F → Option (Center C)) (hY : ∀ f, Y f = none ∨ Y f = some (𝟙_ (Center C)))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}) :
    ∃ Φ : extendedStateSpace k C M o base Y ≃ₗ[k] stateSpace k C M o base,
      (LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)).map Φ.toLinearMap =
        LinearMap.range (weightedCylinderSum k M o base.1 r.1) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_comp_cylinderOperator_unit k M o base Y hY r
  refine ⟨Φ, ?_⟩
  rw [← LinearMap.range_comp, hΦ, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

/-- For a spherical fusion category in characteristic zero and embedded discs coloured by the
unit object of the Drinfeld centre, the range of the cylinder operator is the space of the
vectors that the operator fixes. -/
theorem mem_range_cylinderOperator_iff_of_unit (Y : F → Option (Center C))
    (hY : ∀ f, Y f = none ∨ Y f = some (𝟙_ (Center C)))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out})
    (x : extendedStateSpace k C M o base Y) :
    x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r) ↔
      TuraevViro.cylinderOperator k M o base Y r x = x := by
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨z, rfl⟩
  exact LinearMap.congr_fun (cylinderOperator_comp_self_of_unit k M o base Y hY r) z

/-- **The choice of the square roots is harmless.**  For two choices `r` and `r'` of square
roots of the dimensions, an automorphism of the state space of an extended surface that
multiplies the summand of every labelling by a sign carries the range of the cylinder operator
for `r` onto the range of the cylinder operator for `r'`. -/
theorem exists_linearEquiv_map_range_cylinderOperator_roots
    (Y : F → Option (Center C))
    (r r' : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}) :
    ∃ S : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y,
      (∀ (l : E → SimpleClass C)
        (y : ⨂[k] f : F, (𝟙_ C ⟶
          discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))),
        S (discLabelIncl k M o base Y l y) = discLabelIncl k M o base Y l y ∨
          S (discLabelIncl k M o base Y l y) = -discLabelIncl k M o base Y l y) ∧
      (LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)).map S.toLinearMap =
        LinearMap.range (TuraevViro.cylinderOperator k M o base Y r') := by
  obtain ⟨S, hS, h⟩ := exists_linearEquiv_comp_cylinderOperator_roots k M o base Y r r'
  refine ⟨S, hS, ?_⟩
  rw [← LinearMap.range_comp, h, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

end Unit

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- The state space of the sphere with one vertex, one edge and two faces, each face an
ordinary 2-cell or an embedded disc coloured by the unit object with a half-braiding, is a
line. -/
theorem finrank_extendedStateSpace_loopSphere_of_unit (Y : Fin 2 → Option (Center C))
    (hY : ∀ f, Y f = none ∨ ∃ β : HalfBraiding (𝟙_ C), Y f = some ⟨𝟙_ C, β⟩) :
    Module.finrank k
      (extendedStateSpace k C loopSphere loopSphereOrientation loopSphereBase Y) = 1 := by
  obtain ⟨Φ⟩ := nonempty_linearEquiv_extendedStateSpace_of_unit k loopSphere
    loopSphereOrientation loopSphereBase Y hY
  exact Φ.finrank_eq.trans (finrank_stateSpace_loopSphere k)

end Sphere

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- For graded vector spaces of a finite group `G`, on the sphere with one vertex whose first
face is an embedded disc coloured by the unit object with the half-braiding of a character `χ`
of `G`, the range of the cylinder operator is the whole state space if `χ` is trivial and zero
otherwise. -/
theorem range_cylinderOperator_loopSphere_vecG_disc (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ = 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
      loopSphereBase ![some ⟨𝟙_ (VecG k ω), β⟩, none] r) = ⊤) ∧
    (χ ≠ 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
      loopSphereBase ![some ⟨𝟙_ (VecG k ω), β⟩, none] r) = ⊥) := by
  have h := cylinderOperator_loopSphere_vecG_disc_eq ω χ β hβ r
  exact ⟨fun hχ => (congrArg LinearMap.range (h.1 hχ)).trans LinearMap.range_id,
    fun hχ => (congrArg LinearMap.range (h.2 hχ)).trans LinearMap.range_zero⟩

/-- For graded vector spaces of a finite group `G`, on the sphere with one vertex whose two
faces are embedded discs coloured by the unit object with the half-braidings of characters `χ₀`
and `χ₁` of `G`, the range of the cylinder operator is the whole state space if `χ₀ * χ₁` is
trivial and zero otherwise. -/
theorem range_cylinderOperator_loopSphere_vecG_two_discs (χ₀ χ₁ : G →* kˣ)
    (β₀ β₁ : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₀ : ∀ g : G, (β₀.β (single k ω g)).hom =
      ((χ₀ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (hβ₁ : ∀ g : G, (β₁.β (single k ω g)).hom =
      ((χ₁ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ₀ * χ₁ = 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
      loopSphereBase ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] r) = ⊤) ∧
    (χ₀ * χ₁ ≠ 1 → LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
      loopSphereBase ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] r) = ⊥) := by
  have h := cylinderOperator_loopSphere_vecG_two_discs_eq ω χ₀ χ₁ β₀ β₁ hβ₀ hβ₁ r
  exact ⟨fun hχ => (congrArg LinearMap.range (h.1 hχ)).trans LinearMap.range_id,
    fun hχ => (congrArg LinearMap.range (h.2 hχ)).trans LinearMap.range_zero⟩

/-- For graded vector spaces of a finite group `G`, on the sphere with one vertex whose first
face is an embedded disc coloured by the unit object with the half-braiding of a character `χ`
of `G`, the range of the cylinder operator has dimension `1` if `χ` is trivial and `0`
otherwise. -/
theorem finrank_range_cylinderOperator_loopSphere_vecG_disc (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ g : G, (β.β (single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv))
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    (χ = 1 → Module.finrank k (LinearMap.range (TuraevViro.cylinderOperator k loopSphere
      loopSphereOrientation loopSphereBase ![some ⟨𝟙_ (VecG k ω), β⟩, none] r)) = 1) ∧
    (χ ≠ 1 → Module.finrank k (LinearMap.range (TuraevViro.cylinderOperator k loopSphere
      loopSphereOrientation loopSphereBase ![some ⟨𝟙_ (VecG k ω), β⟩, none] r)) = 0) := by
  have h := range_cylinderOperator_loopSphere_vecG_disc ω χ β hβ r
  refine ⟨fun hχ => ?_, fun hχ => ?_⟩
  · rw [h.1 hχ, finrank_top]
    exact finrank_extendedStateSpace_loopSphere_of_unit k _ fun f => by
      fin_cases f
      · exact Or.inr ⟨β, rfl⟩
      · exact Or.inl rfl
  · rw [h.2 hχ, finrank_bot]

/-- For graded vector spaces of a finite group `G` and a character `χ` of `G` that is not
trivial, the unit object has a half-braiding that is `χ g` times the unit isomorphisms at the
one-dimensional object of degree `g`, and on the sphere with one vertex whose first face is an
embedded disc of this colour the range of the cylinder operator is not the whole state
space. -/
theorem exists_halfBraiding_range_cylinderOperator_loopSphere_ne_top (χ : G →* kˣ)
    (hχ : χ ≠ 1)
    (r : {r : SimpleClass (VecG k ω) → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = dim i.out}) :
    ∃ β : HalfBraiding (𝟙_ (VecG k ω)),
      (∀ g : G, (β.β (single k ω g)).hom =
        ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv)) ∧
      LinearMap.range (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation loopSphereBase
        ![some ⟨𝟙_ (VecG k ω), β⟩, none] r) ≠ ⊤ := by
  obtain ⟨β, hβ⟩ := exists_halfBraiding_unit (ω := ω) χ
  refine ⟨β, hβ, fun h => ?_⟩
  have h0 := (finrank_range_cylinderOperator_loopSphere_vecG_disc ω χ β hβ r).2 hχ
  rw [h, finrank_top, finrank_extendedStateSpace_loopSphere_of_unit k _ fun f => by
    fin_cases f
    · exact Or.inr ⟨β, rfl⟩
    · exact Or.inl rfl] at h0
  exact one_ne_zero h0

end VecG

end StringNet
