/-
Anchors of the twist action of the zigzag algebra.
-/
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.Zigzag.Faithful.Chase
import Canon.Lemmas.Zigzag.Faithful.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Anchors of the twists

An object `X` has an anchor at `v` of level `κ` when `e_v H^b X` is non-zero in internal degree
`a` for some `a + b = κ`. The homology sequence of a twist shows that the twist at `v` raises the
levels at `v` by one, that the twist at `i` creates levels at `v ≠ i` only from those at `v` and
`i`, and that a composite of twists at two neighbours moves them to the second. The sum of the
simple modules is an object with level `0` at every vertex and no other level.

## Main definitions

* `ZigzagAlgebra.HasLevel`: the anchors of an object.
* `ZigzagAlgebra.simpleSum`: the sum of the simple modules in degree `0`.
-/

universe u

open CategoryTheory

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

/-- `e_v H^b X` is non-zero in internal degree `a`, for some `a + b = κ`. -/
def HasLevel (v : Fin m) (κ : ℤ) (X : DerivedCategory (ModuleCat k m)) : Prop :=
  ∃ a b : ℤ, a + b = κ ∧ ∃ x : ((DerivedCategory.homologyFunctor _ b).obj X).obj,
    x ∈ ((DerivedCategory.homologyFunctor _ b).obj X).obj.deg a ∧
      (e v : ZigzagAlgebra k m) • x = x ∧ x ≠ 0

/-- An isomorphism carries non-zero homogeneous elements of `e_v` to such elements. -/
theorem exists_mem_deg_of_iso {M N : ModuleCat k m} (f : M ≅ N) {v : Fin m} {a : ℤ}
    (h : ∃ x : M.obj, x ∈ M.obj.deg a ∧ (e v : ZigzagAlgebra k m) • x = x ∧ x ≠ 0) :
    ∃ x : N.obj, x ∈ N.obj.deg a ∧ (e v : ZigzagAlgebra k m) • x = x ∧ x ≠ 0 := by
  obtain ⟨x, hx, hv, h0⟩ := h
  refine ⟨f.hom.hom.1 x, f.hom.hom.2 a x hx, by rw [← map_smul, hv], fun h => h0 ?_⟩
  exact (congrArg (fun j : M ⟶ M => j.hom.1 x) f.hom_inv_id).symm.trans
    ((congrArg f.inv.hom.1 h).trans (map_zero _))

/-- Levels only depend on the isomorphism class. -/
theorem HasLevel.of_iso {v : Fin m} {κ : ℤ} {X Y : DerivedCategory (ModuleCat k m)}
    (h : HasLevel v κ X) (φ : X ≅ Y) : HasLevel v κ Y := by
  obtain ⟨a, b, hab, hx⟩ := h
  exact ⟨a, b, hab,
    exists_mem_deg_of_iso ((DerivedCategory.homologyFunctor (ModuleCat k m) b).mapIso φ) hx⟩

variable (X : DerivedCategory (ModuleCat k m))

/-- The twist at `i` raises the levels at `i` by one. -/
theorem hasLevel_twist_self (i : Fin m) (κ : ℤ) :
    HasLevel i (κ + 1) ((twistDerived i).obj X) ↔ HasLevel i κ X := by
  constructor
  · rintro ⟨a, b, hab, x, hx, hv, h0⟩
    obtain ⟨r, δ, h1, h2, h3⟩ := exists_twist_homology_sequence i X b (b + 1) rfl
    exact ⟨a - 2, b + 1, by omega,
      exists_loop_of_sequence h1 h2 (fun w => (h3 _).2 ⟨w, rfl⟩) hx hv h0⟩
  · rintro ⟨a, b, hab, y, hy, hv, h0⟩
    obtain ⟨r, δ, h1, h2, h3⟩ := exists_twist_homology_sequence i X (b - 1) b (by omega)
    exact ⟨a + 2, b - 1, by omega, exists_of_loop_sequence (fun z => (h3 z).1) hy hv h0⟩

/-- The twist at `i` creates levels at `v ≠ i` only from levels at `v` and `i`. -/
theorem hasLevel_of_twist {v i : Fin m} (hne : v ≠ i) {κ : ℤ}
    (h : HasLevel v κ ((twistDerived i).obj X)) : HasLevel v κ X ∨ HasLevel i κ X := by
  obtain ⟨a, b, hab, x, hx, hv, h0⟩ := h
  obtain ⟨r, δ, -, h2, -⟩ := exists_twist_homology_sequence i X b (b + 1) rfl
  rcases exists_of_sequence_of_ne hne h2 hx hv h0 with h | h
  · exact Or.inl ⟨a, b, hab, h⟩
  · exact Or.inr ⟨a - 1, b + 1, by omega, h⟩

/-- Levels at `v ≠ i` persist under the twist at `i`, possibly moving to `i`. -/
theorem hasLevel_twist_of_hasLevel {v i : Fin m} (hne : v ≠ i) {κ : ℤ} (h : HasLevel v κ X) :
    HasLevel v κ ((twistDerived i).obj X) ∨ HasLevel i κ ((twistDerived i).obj X) := by
  obtain ⟨a, b, hab, x, hx, hv, h0⟩ := h
  obtain ⟨r, δ, h1, -, -⟩ := exists_twist_homology_sequence i X b (b + 1) rfl
  by_cases hr : r.hom.1 x = 0
  · have := (hasLevel_twist_self X i (κ - 1)).2
      ⟨a - 1, b, by omega, exists_arrow_of_apply_eq_zero hne h1 hx hv h0 hr⟩
    rw [sub_add_cancel] at this
    exact Or.inr this
  · exact Or.inl ⟨a, b, hab, r.hom.1 x, r.hom.2 a x hx, by rw [← map_smul, hv], hr⟩

/-- Two twists at neighbours move a level at the second vertex to the first. -/
theorem hasLevel_of_twist_twist {v i : Fin m} (hne : i ≠ v)
    (hadj : (v : ℕ) + 1 = i ∨ (i : ℕ) + 1 = v) {κ : ℤ}
    (h : HasLevel v κ ((twistDerived i).obj ((twistDerived v).obj X))) : HasLevel i κ X := by
  obtain ⟨a, b, hab, x, hx, hv, h0⟩ := h
  obtain ⟨r, δ, h1, h2, h3⟩ :=
    exists_twist_homology_sequence i ((twistDerived v).obj X) b (b + 1) rfl
  obtain ⟨r', δ', h1', h2', h3'⟩ := exists_twist_homology_sequence v X b (b + 1) rfl
  obtain ⟨r'', δ'', -, h2'', -⟩ := exists_twist_homology_sequence v X (b + 1) (b + 1 + 1) rfl
  by_contra hno
  exact h0 (eq_zero_of_sequence_sequence hne hadj h1 h2 (fun w => (h3 _).2 ⟨w, rfl⟩) h1' h2' h3'
    h2'' (fun t ht htv => by_contra fun ht0 => hno ⟨a - 1, b + 1, by omega, t, ht, htv, ht0⟩)
    hx hv)

/-- The coordinates on the idempotents, as a ring homomorphism. -/
def idemRingHom : ZigzagAlgebra k m →+* (Fin m → k) where
  toFun a := a.idem
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The algebra acts on the sum of the simple modules through the idempotents. -/
@[implicit_reducible]
def simpleAction : Module (ZigzagAlgebra k m) (Fin m → k) :=
  Module.compHom _ (idemRingHom (k := k) (m := m))

attribute [local instance] simpleAction

variable (k m) in
/-- The sum of the simple modules, in degree `0`. -/
def simpleSum : ModuleCat k m :=
  ⟨{ carrier := Fin m → k
     deg := GradedModule.concentratedAt (Fin m → k) 0
     isInternal := GradedModule.isInternal_concentratedAt 0
     smul_mem := fun {i j a x} ha hx => by
      change a.idem * x ∈ _
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · subst hi hj
          exact GradedModule.mem_concentratedAt_self 0 _
        · rw [(GradedModule.mem_concentratedAt_of_ne hj).1 hx, mul_zero]
          exact zero_mem _
      · rw [(ha : a ∈ grading k m i).1 hi, zero_mul]
        exact zero_mem _ },
    Module.Finite.of_surjective
      (LinearMap.toSpanSingleton (ZigzagAlgebra k m) (Fin m → k) 1)
      fun x => ⟨⟨x, 0, 0⟩, mul_one x⟩⟩

variable (k m) in
/-- The object of level `0` at every vertex. -/
def simpleObject : DerivedCategory (ModuleCat k m) :=
  (DerivedCategory.singleFunctor _ 0).obj (simpleSum k m)

/-- The object of simple modules is bounded. -/
theorem bounded_simpleObject :
    DerivedCategory.TStructure.t.bounded (simpleObject k m) :=
  ⟨⟨0, inferInstanceAs (((DerivedCategory.singleFunctor (ModuleCat k m) 0).obj
      (simpleSum k m)).IsGE 0)⟩, ⟨0, inferInstanceAs
      (((DerivedCategory.singleFunctor (ModuleCat k m) 0).obj (simpleSum k m)).IsLE 0)⟩⟩

/-- The object of simple modules has exactly the level `0`, at every vertex. -/
theorem hasLevel_simpleObject_iff (v : Fin m) (κ : ℤ) :
    HasLevel v κ (simpleObject k m) ↔ κ = 0 := by
  let f : (DerivedCategory.homologyFunctor _ 0).obj (simpleObject k m) ≅ simpleSum k m :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat k m) 0).app (simpleSum k m)
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases eq_or_ne b 0 with rfl | hb
    · obtain ⟨x, hx, -, h0⟩ := exists_mem_deg_of_iso f h
      by_contra hκ
      exact h0 ((GradedModule.mem_concentratedAt_of_ne (by omega)).1 hx)
    · obtain ⟨x, -, -, h0⟩ := h
      have hz : Limits.IsZero ((DerivedCategory.homologyFunctor _ b).obj (simpleObject k m)) := by
        rcases lt_or_gt_of_ne hb with hb | hb
        · exact DerivedCategory.isZero_of_isGE
            ((DerivedCategory.singleFunctor (ModuleCat k m) 0).obj (simpleSum k m)) 0 b hb
        · exact DerivedCategory.isZero_of_isLE
            ((DerivedCategory.singleFunctor (ModuleCat k m) 0).obj (simpleSum k m)) 0 b hb
      exact (h0 (congrArg (fun j : _ ⟶ (DerivedCategory.homologyFunctor _ b).obj
        (simpleObject k m) => j.hom.1 x) (hz.eq_of_src (𝟙 _) 0))).elim
  · rintro rfl
    refine ⟨0, 0, rfl, exists_mem_deg_of_iso f.symm ⟨(Pi.single v 1 : Fin m → k),
      GradedModule.mem_concentratedAt_self 0 _, ?_, ?_⟩⟩
    · have h : (Pi.single v 1 : Fin m → k) * Pi.single v 1 = Pi.single v 1 := by
        rw [← Pi.single_mul, mul_one]
      exact h
    · exact Pi.single_eq_zero_iff.not.2 one_ne_zero

end ZigzagAlgebra
