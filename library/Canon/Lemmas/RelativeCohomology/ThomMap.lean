/-
The map `x ↦ π^* x ∪ u` modulo 2 on the unit class, and the trivial bundles of rank `0` and `1`.
-/
import Canon.AlgebraicTopology.ThomIsomorphism
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.RelativeCohomology.ClopenCover
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.LineDegrees
import Canon.Lemmas.RelativeCohomology.RelativeCupProduct
import Canon.Lemmas.RelativeCohomology.ThomClassExamples
import Canon.Lemmas.RelativeCohomology.TwoPoints

/-!
# The map `x ↦ π^* x ∪ u` modulo 2 on the unit class

Modulo 2 the square `Sq⁰` with target degree `0 + q` is the identity of the classes of degree
`q`, read in degree `0 + q`; in this form the unit class is a left unit of the relative cup
product in every degree.  For a real vector bundle and a class `u` of `H^n(E, E₀)` it follows
that the map `φ x = π^* x ∪ u` sends the unit class to `Sq⁰ u`, and that it is injective in
degree `0` when `u` is a fundamental cohomology class: the restriction of `φ x` to a fibre pair
is the restriction of `u` or zero, after the value of `x` at the point.

* `AlgebraicTopology.triadCupProduct_unitClass_left_eq`: `1 ∪ b = Sq⁰ b`.
* `AlgebraicTopology.steenrodSq_zero_injective`: `Sq⁰` is injective.
* `Bundle.modTwoCupMap_zero_unitClass`: `φ 1 = Sq⁰ u`.
* `AlgebraicTopology.relativeCohomology.map_mk_of_const`: classes of degree `0` along a constant
  map.
* `Bundle.injective_modTwoCupMap_zero`: injectivity in degree `0`, over every base.
* `Bundle.existsUnique_isModTwoFundamentalClass_trivialLine`: the trivial line bundle over a
  path-connected base has exactly one fundamental cohomology class.
* `Bundle.not_exists_isModTwoFundamentalClass_trivialLine_of_ne`: the trivial line bundle has no
  fundamental cohomology class in a degree other than `1`.
* `Bundle.existsUnique_isModTwoFundamentalClass_twoLines`: the trivial line bundle over two
  points has exactly one fundamental cohomology class.
* `Bundle.existsUnique_isModTwoFundamentalClass_of_subsingleton`: a bundle of rank `0` with a
  path-connected total space has exactly one fundamental cohomology class, the unit class.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The cup product of the constant cochain `1` with a cochain `ψ` modulo 2 is the cup-`q` square
of `ψ`, a cochain of degree `0 + q`: both are `ψ`, read on the simplices of dimension `0 + q`. -/
theorem cochainCup_one_left_eq_cochainCupI (q : ℕ) (ψ : singularCochain X (ZMod 2) q) :
    cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 q
        (functionCochain (ZMod 2) fun _ : X => (1 : ZMod 2)) ψ =
      cochainCupI q q q (0 + q) ψ ψ := by
  have key : ∀ (m : ℕ) (h : m = q), cochainCupI q q q m ψ ψ = fun s =>
      ψ (cast (congrArg (fun k => (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) h) s) := by
    intro m h
    subst h
    exact cochainCupI_top_self m ψ
  funext s
  rw [key (0 + q) (Nat.zero_add q)]
  exact (cochainCup_const_left (LinearMap.mul (ZMod 2) (ZMod 2)) q 1 ψ s).trans (one_mul _)

/-- **The unit class is a left unit** for the relative cup product modulo 2, in every degree: the
product of the unit class with a class `b` of `(X, T)` of degree `q` is `Sq⁰ b`, the class `b`
read in degree `0 + q`, as a class of `(X, S ∪ T)` for the empty subset `S`. -/
theorem triadCupProduct_unitClass_left_eq {S T : Set X} (hS0 : S = ∅)
    (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {q : ℕ}
    (b : relativeCohomology (ZMod 2) X (ZMod 2) T q) :
    triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) hS hT
        (relativeCohomology.unitClass (ZMod 2) hS0) b =
      relativeCohomology.map (ZMod 2) (ZMod 2) (0 + q) (ContinuousMap.id X)
        (mapsTo_id_union_of_eq_empty_left hS0 T) (steenrodSq 0 T (Nat.add_comm q 0) b) := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hcup := cochainCup_one_left_eq_cochainCupI q ψ.1
  have hmem : cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 0 q
      (functionCochain (ZMod 2) fun _ : X => (1 : ZMod 2)) ψ.1 ∈
      relativeCochains (ZMod 2) X (ZMod 2) (S ∪ T) (0 + q) := by
    rw [hcup, hS0, Set.empty_union]
    exact (cochainCupI_self_mem_relativeCocycles q (0 + q) ψ.2).1
  rw [relativeCohomology.unitClass, triadCupProduct_mk_of_mem _ hS hT _ ψ hmem, steenrodSq_mk,
    relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change _ = singularCochainMap (ZMod 2) (ZMod 2) (0 + q) (ContinuousMap.id X)
    (cochainCupI (q - 0) q q (0 + q) ψ.1 ψ.1)
  rw [singularCochainMap_id, LinearMap.id_apply]
  exact hcup

/-- The square `Sq⁰` is injective. -/
theorem steenrodSq_zero_injective (S : Set X) {n m : ℕ} (h : n + 0 = m) :
    Function.Injective (steenrodSq 0 S h) := by
  obtain rfl : n = m := h
  rw [steenrodSq_zero]
  exact Function.injective_id

/-- **Classes of degree `0` along a constant map.**  The pull-back of the class of a relative
`0`-cocycle `ξ` along a map with the one value `a`, to a pair with an empty subspace, is the
multiple of the unit class by the value of `ξ` at the point `a`. -/
theorem relativeCohomology.map_mk_of_const (R : Type*) [CommRing R] {Y : Type u}
    [TopologicalSpace Y] {S : Set Y} (hS : S = ∅) {T : Set X} (f : C(Y, X)) (a : X)
    (hfa : ∀ y, f y = a) (hf : Set.MapsTo f S T) (ξ : relativeCocycles R X R T 0) :
    relativeCohomology.map R R 0 f hf (Submodule.Quotient.mk ξ) =
      (ξ : singularCochain X R 0) (SingularSimplex.vertexAt a) •
        relativeCohomology.unitClass R hS := by
  rw [relativeCohomology.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun v => ?_))
  obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt v
  have hv : (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋0⦌) (SingularSimplex.vertexAt y) =
      SingularSimplex.vertexAt a := by
    refine SingularSimplex.ext_toMap fun z => ?_
    change f (SingularSimplex.toMap (SingularSimplex.vertexAt y) z) = _
    rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap, SingularSimplex.vertexAt,
      SingularSimplex.toMap_ofMap]
    exact hfa _
  change singularCochainMap R R 0 f (ξ : singularCochain X R 0) (SingularSimplex.vertexAt y) =
    (ξ : singularCochain X R 0) (SingularSimplex.vertexAt a) •
      functionCochain R (fun _ : Y => (1 : R)) (SingularSimplex.vertexAt y)
  rw [singularCochainMap_apply, hv, functionCochain_vertexAt, smul_eq_mul, mul_one]

end AlgebraicTopology

namespace Bundle

open AlgebraicTopology AlgebraicTopology.relativeCohomology

section General

variable {B : Type u} [TopologicalSpace B] (n : ℕ) (F : Type v) (E : B → Type u)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Over a nonempty base the zero class is not a fundamental cohomology class. -/
theorem not_isModTwoFundamentalClass_zero [Nonempty B] : ¬ IsModTwoFundamentalClass n F E 0 :=
  fun h => h (Classical.arbitrary B) (map_zero _)

/-- **The image of the unit.**  The map `x ↦ π^* x ∪ u` sends the unit class of `H^0(B)` to
`Sq⁰ u`, the class `u` read in degree `0 + n`. -/
theorem modTwoCupMap_zero_unitClass
    (u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n) :
    modTwoCupMap F E u 0 (unitClass (ZMod 2) rfl) =
      steenrodSq 0 (deletedSpace F E) (Nat.add_comm n 0) u := by
  change map (ZMod 2) (ZMod 2) (0 + n) (ContinuousMap.id _)
    (mapsTo_id_union_right ∅ (deletedSpace F E))
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) 0 (projection F E) (Set.mapsTo_empty _ _) (unitClass (ZMod 2) rfl))
      u) = _
  rw [map_unitClass (ZMod 2) _ _ rfl rfl, triadCupProduct_unitClass_left_eq rfl]
  have h := map_map (ZMod 2) (ZMod 2) (0 + n) (ContinuousMap.id (TotalSpace F E))
    (ContinuousMap.id (TotalSpace F E))
    (mapsTo_id_union_of_eq_empty_left rfl (deletedSpace F E))
    (mapsTo_id_union_right ∅ (deletedSpace F E))
    (steenrodSq 0 (deletedSpace F E) (Nat.add_comm n 0) u)
    (fun _ hx => hx)
  exact h.trans (LinearMap.congr_fun (relativeCohomology.map_id (ZMod 2) (ZMod 2)
    (deletedSpace F E) (0 + n) (fun _ hx => hx)) _)

/-- **The restriction of `π^* x ∪ u` to a fibre**, for a class `x` of degree `0` whose cocycle
has the value `1` at the point `b`: it is `Sq⁰` of the restriction of `u` to the fibre pair over
`b`. -/
theorem map_fiberInclusion_modTwoCupMap_zero_mk
    (u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n) (b : B)
    (ξ : relativeCocycles (ZMod 2) B (ZMod 2) ∅ 0)
    (hξ : (ξ : singularCochain B (ZMod 2) 0) (SingularSimplex.vertexAt b) = 1) :
    map (ZMod 2) (ZMod 2) (0 + n) (fiberInclusion F E b) (mapsTo_fiberInclusion F E b)
        (modTwoCupMap F E u 0 (Submodule.Quotient.mk ξ)) =
      steenrodSq 0 ({0}ᶜ : Set (E b)) (Nat.add_comm n 0)
        (map (ZMod 2) (ZMod 2) n (fiberInclusion F E b) (mapsTo_fiberInclusion F E b)
          u) := by
  change map (ZMod 2) (ZMod 2) (0 + n) (fiberInclusion F E b) (mapsTo_fiberInclusion F E b)
    (map (ZMod 2) (ZMod 2) (0 + n) (ContinuousMap.id _)
      (mapsTo_id_union_right ∅ (deletedSpace F E))
      (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
        (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
        (map (ZMod 2) (ZMod 2) 0 (projection F E) (Set.mapsTo_empty _ _)
          (Submodule.Quotient.mk ξ))
        u)) = _
  have h1 := map_map (ZMod 2) (ZMod 2) (0 + n) (ContinuousMap.id (TotalSpace F E))
    (fiberInclusion F E b) (mapsTo_id_union_right ∅ (deletedSpace F E))
    (mapsTo_fiberInclusion F E b)
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) 0 (projection F E) (Set.mapsTo_empty _ _)
        (Submodule.Quotient.mk ξ))
      u)
    (fun _ hx => Or.inr hx)
  have h2 := map_map (ZMod 2) (ZMod 2) (0 + n) (fiberInclusion F E b)
    (ContinuousMap.id (E b))
    ((Set.mapsTo_empty _ _ : Set.MapsTo (fiberInclusion F E b) ∅ ∅).union_union
      (mapsTo_fiberInclusion F E b))
    (mapsTo_id_union_right ∅ ({0}ᶜ : Set (E b)))
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
      (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) 0 (projection F E) (Set.mapsTo_empty _ _)
        (Submodule.Quotient.mk ξ))
      u)
    (fun _ hx => Or.inr hx)
  rw [h1]
  refine h2.symm.trans ?_
  rw [map_triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2))
    (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
    (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
    (fiberInclusion F E b) (Set.mapsTo_empty _ _) (mapsTo_fiberInclusion F E b),
    map_map (ZMod 2) (ZMod 2) 0 (projection F E) (fiberInclusion F E b) (Set.mapsTo_empty _ _)
      (Set.mapsTo_empty _ _) _ (Set.mapsTo_empty _ _),
    map_mk_of_const (ZMod 2) rfl ((projection F E).comp (fiberInclusion F E b)) b
      (fun _ => rfl) _ ξ, hξ, one_smul, triadCupProduct_unitClass_left_eq rfl]
  have h3 := map_map (ZMod 2) (ZMod 2) (0 + n) (ContinuousMap.id (E b)) (ContinuousMap.id (E b))
    (mapsTo_id_union_of_eq_empty_left rfl ({0}ᶜ : Set (E b)))
    (mapsTo_id_union_right ∅ ({0}ᶜ : Set (E b)))
    (steenrodSq 0 ({0}ᶜ : Set (E b)) (Nat.add_comm n 0)
      (map (ZMod 2) (ZMod 2) n (fiberInclusion F E b) (mapsTo_fiberInclusion F E b)
        u))
    (fun _ hx => hx)
  exact h3.trans (LinearMap.congr_fun (relativeCohomology.map_id (ZMod 2) (ZMod 2)
    ({0}ᶜ : Set (E b)) (0 + n) (fun _ hx => hx)) _)

/-- **Injectivity in degree `0`.**  For a fundamental cohomology class `u` modulo 2 the map
`φ x = π^* x ∪ u` is injective on `H^0(B)`, over every base: a class `x` with `φ x = 0` has a
cocycle with the value `0` at every point `b`, since otherwise the restriction of `φ x` to the
fibre pair over `b` would be that of `u`, which is not zero. -/
theorem injective_modTwoCupMap_zero
    {u : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) n}
    (hu : IsModTwoFundamentalClass n F E u) : Function.Injective (modTwoCupMap F E u 0) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [relativeCohomology.mk_eq_zero_iff, mem_relativeCoboundaries_zero_iff]
  funext v
  obtain ⟨b, rfl⟩ := SingularSimplex.exists_vertexAt v
  by_contra hne
  have hone : (ξ : singularCochain B (ZMod 2) 0) (SingularSimplex.vertexAt b) = 1 :=
    ((by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) _).resolve_left hne
  have key := map_fiberInclusion_modTwoCupMap_zero_mk n F E u b ξ hone
  rw [hx, map_zero] at key
  exact hu b (steenrodSq_zero_injective _ _ (key.symm.trans (map_zero _).symm))

end General

section TrivialLine

variable (B : Type) [TopologicalSpace B]

/-- For the trivial line bundle, the step class of the fibre coordinate is a fundamental
cohomology class modulo 2: on every fibre pair it restricts to the step class of `ℝ^1`. -/
theorem isModTwoFundamentalClass_trivialLineClass :
    IsModTwoFundamentalClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
      (trivialLineClass B (ZMod 2)) :=
  fun b => by
    rw [map_fiberInclusion_trivialLineClass]
    exact stepClass_apply_zero_ne_zero (ZMod 2)

/-- For the trivial line bundle over a path-connected base, the step class of the fibre
coordinate is the only fundamental cohomology class modulo 2. -/
theorem isModTwoFundamentalClass_trivialLine_iff [PathConnectedSpace B]
    (v : relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (ZMod 2)
      (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) 1) :
    IsModTwoFundamentalClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) v ↔
      v = trivialLineClass B (ZMod 2) := by
  constructor
  · intro hv
    obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_trivialLineClass B (ZMod 2) v
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · have : Nonempty B := PathConnectedSpace.nonempty
      rw [zero_smul] at hv
      exact absurd hv (not_isModTwoFundamentalClass_zero 1 _ _)
    · exact one_smul _ _
  · rintro rfl
    exact isModTwoFundamentalClass_trivialLineClass B

/-- The trivial line bundle over a path-connected base has exactly one fundamental cohomology
class modulo 2. -/
theorem existsUnique_isModTwoFundamentalClass_trivialLine [PathConnectedSpace B] :
    ∃! u, IsModTwoFundamentalClass 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) u :=
  ⟨_, isModTwoFundamentalClass_trivialLineClass B,
    fun v hv => (isModTwoFundamentalClass_trivialLine_iff B v).1 hv⟩

/-- **The number `n` has to be the rank, for a line.**  The trivial line bundle over a nonempty
base has no fundamental cohomology class in a degree `n ≠ 1`: the cohomology of the fibre pair
`(ℝ^1, ℝ^1 ∖ 0)` vanishes in that degree. -/
theorem not_exists_isModTwoFundamentalClass_trivialLine_of_ne [Nonempty B] {n : ℕ}
    (hn : n ≠ 1) : ¬ ∃ u, IsModTwoFundamentalClass n (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) u := by
  rintro ⟨u, hu⟩
  have hsub : Subsingleton (relativeCohomology (ZMod 2) (Trivial B (Fin 1 → ℝ)
      (Classical.arbitrary B)) (ZMod 2) ({0}ᶜ : Set (Fin 1 → ℝ)) n) :=
    relativeCohomology.subsingleton_euclidean_one_of_ne (ZMod 2) hn
  exact hu (Classical.arbitrary B) (Subsingleton.elim _ _)

end TrivialLine

section TwoLines

/-- **Two lines.**  Over a base of two points, the step class of the fibre coordinate is the only
fundamental cohomology class of the trivial line bundle: a class of `H^1(E, E₀)` is determined by
its restrictions to the two lines, and a class of a line that is not zero is the step class. -/
theorem isModTwoFundamentalClass_twoLines_iff
    (v : relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) (ZMod 2)
      (deletedSpace (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ))) 1) :
    IsModTwoFundamentalClass 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) v ↔
      v = trivialLineClass Bool (ZMod 2) := by
  constructor
  · intro hv
    refine eq_of_forall_map_fiberInclusion_eq (ZMod 2) (ZMod 2) (Fin 1 → ℝ)
      (Trivial Bool (Fin 1 → ℝ)) 1 fun b => ?_
    rw [map_fiberInclusion_trivialLineClass, stepClass_apply_zero_eq_neg_euclideanGenerator_one,
      ZModModule.neg_eq_self]
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_euclideanGenerator_one (ZMod 2)
      (map (ZMod 2) (ZMod 2) 1 (fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) b)
        (mapsTo_fiberInclusion (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) b) v)
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · rw [zero_smul] at hr
      exact absurd hr (hv b)
    · rw [hr, one_smul]
  · rintro rfl
    exact isModTwoFundamentalClass_trivialLineClass Bool

/-- The trivial line bundle over a base of two points has exactly one fundamental cohomology
class. -/
theorem existsUnique_isModTwoFundamentalClass_twoLines :
    ∃! u, IsModTwoFundamentalClass 1 (Fin 1 → ℝ) (Trivial Bool (Fin 1 → ℝ)) u :=
  ⟨trivialLineClass Bool (ZMod 2), isModTwoFundamentalClass_trivialLineClass Bool,
    fun v hv => (isModTwoFundamentalClass_twoLines_iff v).1 hv⟩

end TwoLines

section RankZero

/-- In a space of one point with a zero, the complement of zero is empty. -/
theorem compl_zero_eq_empty_of_subsingleton {V : Type*} [Zero V] [Subsingleton V] :
    ({0}ᶜ : Set V) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => hx (Subsingleton.elim _ _)

/-- The deleted space of a bundle whose fibres have one point is empty. -/
theorem deletedSpace_eq_empty_of_subsingleton {B : Type u} (F : Type v) (E : B → Type u)
    [∀ b, Zero (E b)] [∀ b, Subsingleton (E b)] : deletedSpace F E = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hp => hp (Subsingleton.elim _ _)

variable {B : Type u} [TopologicalSpace B] (F : Type v) (E : B → Type u)
  [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [∀ b, Subsingleton (E b)]

/-- **Rank zero.**  For a vector bundle whose fibres have one point and whose total space is
path-connected, the unit class is the only fundamental cohomology class modulo 2. -/
theorem isModTwoFundamentalClass_iff_of_subsingleton [PathConnectedSpace (TotalSpace F E)]
    (v : relativeCohomology (ZMod 2) (TotalSpace F E) (ZMod 2) (deletedSpace F E) 0) :
    IsModTwoFundamentalClass 0 F E v ↔
      v = unitClass (ZMod 2) (deletedSpace_eq_empty_of_subsingleton F E) := by
  have hT : Nonempty (TotalSpace F E) := PathConnectedSpace.nonempty
  have hB : Nonempty B := hT.map TotalSpace.proj
  have hmap : ∀ b : B, map (ZMod 2) (ZMod 2) 0 (fiberInclusion F E b)
      (mapsTo_fiberInclusion F E b)
      (unitClass (ZMod 2) (deletedSpace_eq_empty_of_subsingleton F E)) =
      unitClass (ZMod 2) (compl_zero_eq_empty_of_subsingleton (V := E b)) := fun b =>
    map_unitClass (ZMod 2) _ _ compl_zero_eq_empty_of_subsingleton
      (deletedSpace_eq_empty_of_subsingleton F E)
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_unitClass (ZMod 2)
    (deletedSpace_eq_empty_of_subsingleton F E) v
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · rw [zero_smul]
    constructor
    · intro hv
      exact absurd hv (not_isModTwoFundamentalClass_zero 0 _ _)
    · intro h0
      have h1 := (smul_unitClass_eq_zero_iff (ZMod 2)
        (deletedSpace_eq_empty_of_subsingleton F E) (1 : ZMod 2)).1
        (by rw [one_smul]; exact h0.symm)
      exact absurd h1 one_ne_zero
  · rw [one_smul]
    refine ⟨fun _ => rfl, fun _ b => ?_⟩
    have hE : Nonempty (E b) := ⟨0⟩
    rw [hmap, ← one_smul (ZMod 2) (unitClass (ZMod 2) compl_zero_eq_empty_of_subsingleton)]
    exact fun h0 => one_ne_zero ((smul_unitClass_eq_zero_iff (ZMod 2) _ 1).1 h0)

/-- A vector bundle whose fibres have one point and whose total space is path-connected has
exactly one fundamental cohomology class modulo 2. -/
theorem existsUnique_isModTwoFundamentalClass_of_subsingleton
    [PathConnectedSpace (TotalSpace F E)] : ∃! u, IsModTwoFundamentalClass 0 F E u :=
  ⟨_, (isModTwoFundamentalClass_iff_of_subsingleton F E _).2 rfl,
    fun v hv => (isModTwoFundamentalClass_iff_of_subsingleton F E v).1 hv⟩

/-- **A wrong rank.**  A vector bundle whose fibres have one point, over a nonempty base, has no
fundamental cohomology class modulo 2 of degree `n ≠ 0`: the cohomology of a point vanishes in
positive degrees. -/
theorem not_exists_isModTwoFundamentalClass_of_subsingleton [Nonempty B] {n : ℕ} (hn : n ≠ 0) :
    ¬ ∃ u, IsModTwoFundamentalClass n F E u := by
  rintro ⟨u, hu⟩
  have b : B := Classical.arbitrary B
  have hsub : Subsingleton (relativeCohomology (ZMod 2) (E b) (ZMod 2) ({0}ᶜ : Set (E b)) n) := by
    rw [compl_zero_eq_empty_of_subsingleton]
    exact relativeCohomology.subsingleton_empty_of_subsingleton (ZMod 2) (ZMod 2) hn
  exact hu b (Subsingleton.elim _ _)

/-- The trivial bundle of rank `0` over a path-connected base has exactly one fundamental
cohomology class modulo 2. -/
theorem existsUnique_isModTwoFundamentalClass_trivial_fin_zero (B : Type) [TopologicalSpace B]
    [PathConnectedSpace B] :
    ∃! u, IsModTwoFundamentalClass 0 (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ)) u := by
  have := pathConnectedSpace_totalSpace_trivial_fin_zero B
  exact existsUnique_isModTwoFundamentalClass_of_subsingleton (Fin 0 → ℝ) (Trivial B (Fin 0 → ℝ))

end RankZero

end Bundle
