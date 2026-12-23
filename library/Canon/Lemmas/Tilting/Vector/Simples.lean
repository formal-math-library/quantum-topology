/-
The simple objects of the category of a quantum group by their highest weights.
-/
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.Walls.Alcove
import Canon.Lemmas.Tilting.Modular.UnitObject
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Tilting.QuantumGroupHighestWeight

/-!
# The simple objects of the category of a quantum group

* `QuantumGroup.CartanDatum.IsSimple.mem_alcove_of_add_mem`: dominant weights whose sum lies in the
  Weyl alcove lie there.
* `QuantumGroup.CartanDatum.IsSimple.zero_mem_alcove_of_mem`: a Weyl alcove with a weight contains
  the weight `0`.
* `Tilting.quantumGroupCategory.exists_simple_family`: at a root of unity whose Weyl alcove is not
  empty the category of the quantum group is a fusion category, and its simple objects are the
  classes of a family of indecomposable tilting modules with the weights of the alcove as highest
  weights, the unit object being that of the weight `0`.
-/

universe v

namespace QuantumGroup.CartanDatum

variable {I : Type v} [Fintype I] {C : CartanDatum I}

/-- If a sum of two dominant weights lies in the Weyl alcove, so does the first of them. -/
theorem IsSimple.mem_alcove_of_add_mem (hC : C.IsSimple) {ℓ : ℕ} {x y : I → ℤ}
    (hx : C.IsDominant x) (hy : C.IsDominant y) (h : x + y ∈ C.alcove ℓ) : x ∈ C.alcove ℓ := by
  classical
  rw [alcove_eq_alcoveOf] at h ⊢
  obtain ⟨hfin, hind, -, hlt⟩ := h
  refine ⟨hfin, hind, hx, lt_of_le_of_lt ?_ hlt⟩
  have hβ := (hC.isWallAt_alcoveRoot ℓ).1
  rw [C.corootPairing_add_of_mem_roots hβ.1, C.corootPairing_add_of_mem_roots hβ.1,
    C.corootPairing_add_of_mem_roots hβ.1]
  have h1 : 0 ≤ C.corootPairing (C.alcoveRoot ℓ) y :=
    Int.ediv_nonneg (mul_nonneg zero_le_two (C.form_nonneg hβ.2 hy))
      (C.rootNorm_pos_of_mem_roots hβ.1).le
  omega

/-- A Weyl alcove with a weight contains the weight `0`. -/
theorem IsSimple.zero_mem_alcove_of_mem (hC : C.IsSimple) {ℓ : ℕ} {x : I → ℤ}
    (hx : x ∈ C.alcove ℓ) : (0 : I → ℤ) ∈ C.alcove ℓ :=
  hC.mem_alcove_of_add_mem (fun _ => le_rfl) (C.isDominant_of_mem_alcove hx)
    ((zero_add x).symm ▸ hx)

/-- The conditions on the level under which the Weyl alcove contains the weight `0`. -/
theorem IsSimple.coxeterNumber_le_of_zero_mem_alcove (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) :
    (¬ C.lacingNumber ∣ ℓ → C.coxeterNumber ≤ ℓ) ∧
      (C.lacingNumber ∣ ℓ → C.dualCoxeterNumber ≤ ℓ / C.lacingNumber) := by
  have hℓ := C.pos_of_mem_alcove h0
  rw [alcove] at h0
  constructor
  · intro hd
    rw [if_neg hd] at h0
    have h := h0.2.2.2
    rw [zero_add] at h
    rw [coxeterNumber]
    omega
  · intro hd
    rw [if_pos hd] at h0
    have h := h0.2.2.2
    rw [zero_add] at h
    have := Nat.div_pos (Nat.le_of_dvd hℓ hd) hC.2.1.lacingNumber_pos
    rw [dualCoxeterNumber]
    omega

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsSimple) (ζ : ℂˣ)
include hC

/-- The class of an indecomposable tilting module of highest weight `0` is the unit object. -/
theorem quantumGroupCategory.nonempty_unit_iso
    {T : (quantumGroupCategory.tilting C ζ).FullSubcategory}
    (hT : IsIndecomposableTilting C ζ 0 T.obj) :
    Nonempty (𝟙_ (quantumGroupCategory C ζ) ≅ (quantumGroupCategory.functor C ζ).obj T) := by
  obtain ⟨s, rfl⟩ := exists_zpow_index_eq C hC.1 ζ
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have := isMonoidal_isTilting_of_isFiniteType C (s ^ C.index) hC.1
  obtain ⟨φ⟩ := nonempty_iso_unit_of_isIndecomposableTilting_zero C s hC.1 ⟨T.obj, hT.1⟩ hT
  exact ⟨((quantumGroupCategory.functor C (s ^ C.index)).mapIso
    ((quantumGroupCategory.tilting C (s ^ C.index)).isoMk
      ((isTilting C (s ^ C.index)).ι.mapIso φ))).symm⟩

omit [DecidableEq I] in
/-- Two objects of the same highest weight are isomorphic. -/
theorem quantumGroupCategory.HasHighestWeight.nonempty_iso {x : I → ℤ}
    {S S' : quantumGroupCategory C ζ} (h : quantumGroupCategory.HasHighestWeight C ζ x S)
    (h' : quantumGroupCategory.HasHighestWeight C ζ x S') : Nonempty (S ≅ S') := by
  obtain ⟨Z, hZ, ⟨e⟩⟩ := h
  obtain ⟨Z', hZ', ⟨e'⟩⟩ := h'
  obtain ⟨i⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 hZ hZ'
  exact ⟨e ≪≫ (quantumGroupCategory.functor C ζ).mapIso
    ((quantumGroupCategory.tilting C ζ).isoMk i) ≪≫ e'.symm⟩

/-- **The simple objects by their highest weights.**  If the Weyl alcove at the order of `ζ ^ 2` is
not empty, the category of the quantum group is a fusion category.  There is a family of
indecomposable tilting modules whose highest weights are the weights of the alcove and whose classes
are the simple objects, each taken once, with the unit object at the weight `0`. -/
theorem quantumGroupCategory.exists_simple_family {x₀ : I → ℤ}
    (hx₀ : x₀ ∈ C.alcove (orderOf (ζ ^ 2))) :
    TensorCat.IsFusion ℂ (quantumGroupCategory C ζ) ∧
      ∃ T : (I → ℤ) → (quantumGroupCategory.tilting C ζ).FullSubcategory,
        (∀ x ∈ C.alcove (orderOf (ζ ^ 2)), IsIndecomposableTilting C ζ x (T x).obj ∧
          Simple ((quantumGroupCategory.functor C ζ).obj (T x))) ∧
        (∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∀ y ∈ C.alcove (orderOf (ζ ^ 2)),
          Nonempty ((quantumGroupCategory.functor C ζ).obj (T x) ≅
            (quantumGroupCategory.functor C ζ).obj (T y)) → x = y) ∧
        (∀ Z : quantumGroupCategory C ζ, Simple Z → ∃ x ∈ C.alcove (orderOf (ζ ^ 2)),
          Nonempty (Z ≅ (quantumGroupCategory.functor C ζ).obj (T x))) ∧
        Nonempty (𝟙_ (quantumGroupCategory C ζ) ≅
          (quantumGroupCategory.functor C ζ).obj (T 0)) := by
  have h0 := hC.zero_mem_alcove_of_mem hx₀
  obtain ⟨h1, h2⟩ := hC.coxeterNumber_le_of_zero_mem_alcove h0
  obtain ⟨hF, hS, hI, hE⟩ := quantumGroupCategory.isFusion C ζ hC h1 h2
  have hT : ∀ x : I → ℤ, ∃ T : (quantumGroupCategory.tilting C ζ).FullSubcategory,
      x ∈ C.alcove (orderOf (ζ ^ 2)) → IsIndecomposableTilting C ζ x T.obj := fun x => by
    by_cases hx : x ∈ C.alcove (orderOf (ζ ^ 2))
    · obtain ⟨T, hT⟩ := (hS x hx).1
      exact ⟨T, fun _ => hT⟩
    · exact ⟨𝟙_ _, fun h => absurd h hx⟩
  choose T hT using hT
  refine ⟨hF, T, fun x hx => ⟨hT x hx, (hS x hx).2 _ (hT x hx)⟩,
    fun x hx y hy h => hI x hx y hy _ _ (hT x hx) (hT y hy) h, fun Z hZ => ?_,
    quantumGroupCategory.nonempty_unit_iso hC ζ (hT 0 h0)⟩
  obtain ⟨x, hx, T', hT', ⟨e⟩⟩ := hE Z hZ
  obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 hT' (hT x hx)
  exact ⟨x, hx, ⟨e ≪≫ (quantumGroupCategory.functor C ζ).mapIso
    ((quantumGroupCategory.tilting C ζ).isoMk e')⟩⟩

end Tilting
