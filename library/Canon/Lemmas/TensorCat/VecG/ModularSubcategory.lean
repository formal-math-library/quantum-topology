/-
Graded vector spaces in the matrix model: the modular subcategories for the braiding of an
abelian 3-cocycle.
-/
import Canon.TensorCat.ModularSubcategory
import Canon.Lemmas.TensorCat.CentralizerModular
import Canon.Lemmas.TensorCat.VecG.SubgroupModular

/-!
# Modular subcategories of `Vec_G^(ω,c)`

For a finite abelian group `G` and an abelian 3-cocycle `ζ = (ω, c)` the fusion subcategories
of `VecG k (toCocycle ζ)` that contain the duals of their objects (the classes of objects with
`TensorCat.IsThickMonoidal` that are closed under duals) are the classes
`TensorCat.VecG.supportedOn H` of the objects whose basis vectors have their degrees in a
subgroup `H`, and such a class is a modular subcategory exactly when the pairing
`c g h * c h g` is non-degenerate on `H`.

* `TensorCat.VecG.eq_supportedOn_degSubgroup`: every fusion subcategory closed under duals is
  `supportedOn` of a subgroup.
* `TensorCat.VecG.isModularSubcategory_supportedOn_iff`: the criterion for `supportedOn H`.
* `TensorCat.VecG.isModularSubcategory_twist_iff`: the modular subcategories.
* `TensorCat.VecG.forall_isModularSubcategory_iff`: every modular subcategory is trivial or
  the whole category exactly when every subgroup on which the pairing is non-degenerate is
  trivial or the whole group.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

section Support

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ω : mulCocycles₃ G kˣ}

/-- Isomorphic objects have their degrees in the same subgroups. -/
theorem supportedOn_of_iso (H : Subgroup G) {X Y : VecG k ω} (e : X ≅ Y)
    (hX : supportedOn H X) : supportedOn H Y :=
  IsThickMonoidal.prop_of_iso _ e hX

/-- No subgroup other than the whole group supports every object. -/
theorem supportedOn_forall_iff (H : Subgroup G) :
    (∀ X : VecG k ω, supportedOn H X) ↔ H = ⊤ :=
  ⟨fun h => (Subgroup.eq_top_iff' H).2 fun g => (supportedOn_single_iff H g).1 (h _),
    fun h _ _ => h ▸ Subgroup.mem_top _⟩

/-- The simple objects with degrees in `H` are all isomorphic to the unit object exactly
when `H` is the trivial subgroup. -/
theorem supportedOn_simple_iso_unit_iff (H : Subgroup G) :
    (∀ X : VecG k ω, supportedOn H X → Simple X → Nonempty (X ≅ 𝟙_ (VecG k ω))) ↔ H = ⊥ := by
  constructor
  · intro h
    refine (Subgroup.eq_bot_iff_forall H).2 fun g hg => ?_
    obtain ⟨e⟩ := h (single k ω g) ((supportedOn_single_iff H g).2 hg) inferInstance
    exact single_iso_iff.mp ⟨e⟩
  · rintro rfl X hX hS
    obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
    have h1 : X.deg i = 1 := Subgroup.mem_bot.1 (hX i)
    exact ⟨(asIso (incl X i)).symm ≪≫ eqToIso (congrArg (single k ω) h1)⟩

/-- There is a simple object that is not isomorphic to the unit object exactly when the group
has more than one element. -/
theorem exists_simple_not_iso_unit_iff :
    (∃ X : VecG k ω, Simple X ∧ IsEmpty (X ≅ 𝟙_ (VecG k ω))) ↔ Nontrivial G := by
  constructor
  · rintro ⟨X, hX, hne⟩
    obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
    exact ⟨X.deg i, 1, fun h1 =>
      hne.false ((asIso (incl X i)).symm ≪≫ eqToIso (congrArg (single k ω) h1))⟩
  · intro hG
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact ⟨single k ω g, inferInstance, ⟨fun e => hg (single_iso_iff.mp ⟨e⟩)⟩⟩

variable (P : ObjectProperty (VecG k ω)) [IsThickMonoidal P]

/-- The degrees of the one-dimensional objects of a fusion subcategory that contains the
duals of its objects form a subgroup. -/
def degSubgroup (h : ∀ X : VecG k ω, P X → P Xᘁ) : Subgroup G where
  carrier := {g | P (single k ω g)}
  mul_mem' {a b} ha hb :=
    IsThickMonoidal.prop_of_iso P (singleTensorIso a b) (P.prop_tensor ha hb)
  one_mem' := P.prop_unit
  inv_mem' ha := h _ ha

theorem mem_degSubgroup_iff (h : ∀ X : VecG k ω, P X → P Xᘁ) (g : G) :
    g ∈ degSubgroup P h ↔ P (single k ω g) := Iff.rfl

/-- A fusion subcategory that contains the duals of its objects consists of the objects with
degrees in the subgroup of the degrees of its one-dimensional objects. -/
theorem eq_supportedOn_degSubgroup (h : ∀ X : VecG k ω, P X → P Xᘁ) :
    P = supportedOn (degSubgroup P h) := by
  funext X
  refine propext ⟨fun hX i => ?_, fun hX => ?_⟩
  · exact P.prop_of_retract ⟨incl X i, proj X i, incl_proj X i⟩ hX
  · exact IsThickMonoidal.prop_of_bicone P (decompBicone X) (decompIsBilimit X) hX

end Support

section Modular

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Finite G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- The objects with degrees in a subgroup `H` form a modular subcategory of `Vec_G^(ω,c)`
exactly when no element of `H` other than `1` has trivial double braiding scalar
`c g h * c h g` with every element `h` of `H`. -/
theorem isModularSubcategory_supportedOn_iff (H : Subgroup G) :
    IsModularSubcategory k (twist ζ) (supportedOn H) ↔
      ∀ g ∈ H, (∀ h ∈ H, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  rw [isModularSubcategory_iff_isThickMonoidal]
  exact ⟨fun ⟨_, h, hm⟩ => (isModular_restrictTwist_supportedOn_iff ζ H h).1 hm, fun hH =>
    ⟨inferInstance, supportedOn_rightDual H,
      (isModular_restrictTwist_supportedOn_iff ζ H (supportedOn_rightDual H)).2 hH⟩⟩

/-- The modular subcategories of `Vec_G^(ω,c)` are the classes of objects with degrees in a
subgroup on which the double braiding pairing `c g h * c h g` is non-degenerate. -/
theorem isModularSubcategory_twist_iff (P : ObjectProperty (VecG k (toCocycle ζ))) :
    IsModularSubcategory k (twist ζ) P ↔
      ∃ H : Subgroup G, P = supportedOn H ∧
        ∀ g ∈ H, (∀ h ∈ H, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  constructor
  · intro hP
    obtain ⟨_, hdual, -⟩ := (isModularSubcategory_iff_isThickMonoidal k _ P).1 hP
    have hPH := eq_supportedOn_degSubgroup P hdual
    refine ⟨degSubgroup P hdual, hPH, ?_⟩
    rw [hPH] at hP
    exact (isModularSubcategory_supportedOn_iff ζ _).1 hP
  · rintro ⟨H, rfl, hH⟩
    exact (isModularSubcategory_supportedOn_iff ζ H).2 hH

/-- Every modular subcategory of `Vec_G^(ω,c)` is trivial, in that its simple objects are
isomorphic to the unit object, or contains every object, exactly when every subgroup on which
the double braiding pairing `c g h * c h g` is non-degenerate is trivial or the whole group. -/
theorem forall_isModularSubcategory_iff :
    (∀ P : ObjectProperty (VecG k (toCocycle ζ)), IsModularSubcategory k (twist ζ) P →
        (∀ X, P X → Simple X → Nonempty (X ≅ 𝟙_ (VecG k (toCocycle ζ)))) ∨ ∀ X, P X) ↔
      ∀ H : Subgroup G, (∀ g ∈ H, (∀ h ∈ H, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) →
        H = ⊥ ∨ H = ⊤ := by
  constructor
  · intro h H hH
    have h' := h (supportedOn H) ((isModularSubcategory_supportedOn_iff ζ H).2 hH)
    rwa [supportedOn_simple_iso_unit_iff, supportedOn_forall_iff] at h'
  · intro h P hP
    obtain ⟨H, rfl, hH⟩ := (isModularSubcategory_twist_iff ζ P).1 hP
    rw [supportedOn_simple_iso_unit_iff, supportedOn_forall_iff]
    exact h H hH

end Modular

end VecG

end TensorCat
