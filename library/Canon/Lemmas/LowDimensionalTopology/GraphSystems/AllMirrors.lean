/-
Marked vertices that list all their mirrors.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers

/-!
# Vertices with all their mirrors

A marked vertex has all its mirrors when every odd involution of its group is conjugate to a
listed mirror or into an annular end.  Its mirrors have places when a reflection centralised by
the group of a closed surface is a listed one, the genus being two or more, or has a toral end
as its centraliser.  In the infinite dihedral group the reflections fall in two classes.

## Main definitions

* `LowDimensionalTopology.GraphSystems.HasAllMirrors`, `LowDimensionalTopology.GraphSystems.HasMirrorPlaces`.

## Main results

* `LowDimensionalTopology.GraphSystems.isEmpty_surface_equiv_of_zpowers`,
  `LowDimensionalTopology.GraphSystems.commute_surfaceGroup_one`.
* `LowDimensionalTopology.GraphSystems.exists_isConj_sr`.
-/

open DihedralGroup

namespace LowDimensionalTopology.GraphSystems

universe u

variable {G G' : Type u} [Group G] [Group G']

/-- **Every odd involution is conjugate to a listed mirror or into an annular end.** -/
def HasAllMirrors (X : MarkedVertex G) : Prop :=
  ∀ x, x * x = 1 → X.parity x ≠ 1 → (∃ j ∈ X.mirrors, IsConj x (X.mirror j)) ∨
    ∃ e ∈ X.ends, (X.mark e).isRight ∧ ∃ k ∈ (X.mark e).range, IsConj x k

/-- **The reflections centralised by surfaces have places**: the genus is at least two and the
reflection is listed, or a conjugate of a toral end is the centraliser and the end is centralised
by its normaliser. -/
def HasMirrorPlaces (X : MarkedVertex G) : Prop :=
  ∀ x, x * x = 1 → X.parity x ≠ 1 → ∀ g : ℕ, 0 < g →
    Nonempty (↥(Subgroup.centralizer {x} ⊓ X.parity.ker) ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord g}) →
    (2 ≤ g ∧ ∃ j ∈ X.mirrors, IsConj x (X.mirror j)) ∨
      ∃ (e : ℕ) (ι : TorusEnd →* G) (y : G),
        e ∈ X.ends ∧ X.mark e = .inl ι ∧ Function.Injective ι ∧
        (∀ z, y⁻¹ * z * y ∈ ι.range ↔ Commute z x ∧ X.parity z = 1) ∧
        ∀ q, (∀ z ∈ ι.range, q * z * q⁻¹ ∈ ι.range) → ∀ z ∈ ι.range, q * z * q⁻¹ = z

/-- The group of a surface of positive genus is not cyclic. -/
theorem isEmpty_surface_equiv_of_zpowers {H : Type*} [Group H] {t : H}
    (ht : ∀ x, x ∈ Subgroup.zpowers t) {g : ℕ} (hg : 0 < g) :
    IsEmpty (H ≃* PresentedGroup {Port.SurfaceWord.orientableWord g}) := by
  refine ⟨fun ψ => ?_⟩
  let a : Fin g × Fin 2 → Multiplicative (Fin 2 → ℤ) := fun p =>
    Multiplicative.ofAdd (Pi.single p.2 1)
  have ha : ∀ r ∈ ({Port.SurfaceWord.orientableWord g} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift a r = 1 := by
    rintro r rfl
    rw [Port.SurfaceWord.orientableWord, map_list_prod]
    refine List.prod_eq_one fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  set F := (PresentedGroup.toGroup ha).comp ψ.toMonoidHom with hF
  have key : ∀ k : Fin 2, ∃ p : ℤ, F t ^ p = Multiplicative.ofAdd (Pi.single k (1 : ℤ)) := by
    intro k
    obtain ⟨p, hp⟩ := Subgroup.mem_zpowers_iff.1
      (ht (ψ.symm (PresentedGroup.of (⟨0, hg⟩, k))))
    refine ⟨p, ?_⟩
    rw [← map_zpow, hp, hF, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ψ.apply_symm_apply,
      PresentedGroup.toGroup.of]
  obtain ⟨p, hp⟩ := key 0
  obtain ⟨q, hq⟩ := key 1
  have h0 := congrFun (congrArg Multiplicative.toAdd hp) 0
  have h1 := congrFun (congrArg Multiplicative.toAdd hp) 1
  have h2 := congrFun (congrArg Multiplicative.toAdd hq) 1
  simp [toAdd_zpow] at h0 h1 h2
  rcases h1 with h | h
  · simp [h] at h0
  · simp [h] at h2

/-- The group of the torus is commutative. -/
theorem commute_surfaceGroup_one (u v : PresentedGroup {Port.SurfaceWord.orientableWord 1}) :
    Commute u v := by
  let a : Fin 2 → PresentedGroup {Port.SurfaceWord.orientableWord 1} := fun i =>
    PresentedGroup.of ((0 : Fin 1), i)
  have hab : Commute (a 0) (a 1) := by
    refine (commutatorElement_eq_one_iff_commute (g₁ := a 0) (g₂ := a 1)).1 ?_
    refine Eq.trans ?_ (PresentedGroup.one_of_mem (Set.mem_singleton _))
    simp only [a, PresentedGroup.of]
    rw [← map_commutatorElement]
    exact congrArg _ (by simp [Port.SurfaceWord.orientableWord, commutatorElement_def])
  have hall : ∀ i j, Commute (a i) (a j) := by
    intro i j
    fin_cases i <;> fin_cases j
    exacts [Commute.refl _, hab, hab.symm, Commute.refl _]
  have hgen : ∀ w, (∀ i, Commute (a i) w) → ∀ z, Commute z w := by
    intro w hw z
    have hz : z ∈ Subgroup.closure (Set.range PresentedGroup.of) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hz using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨i, k⟩, rfl⟩ := hx
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hw k
    | one => exact Commute.one_left w
    | mul x y _ _ hx hy => exact hx.mul_left hy
    | inv x _ hx => exact hx.inv_left
  exact hgen v (fun i => (hgen (a i) (fun j => hall j i) v).symm) u

/-- **A reflection of the infinite dihedral group is conjugate to one of the first two.** -/
theorem exists_isConj_sr (i : ZMod 0) :
    ∃ k : ℕ, k < 2 ∧ IsConj (sr i : DihedralGroup 0) (sr (k : ZMod 0)) := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective i
  refine ⟨(m % 2).toNat, by omega, isConj_iff.2 ⟨r (Int.cast (m / 2)), ?_⟩⟩
  rw [inv_r, r_mul_sr, sr_mul_r, sub_eq_add_neg, add_assoc, ← Int.cast_neg, ← Int.cast_add,
    ← Int.cast_add, ← Int.cast_natCast (R := ZMod 0) (m % 2).toNat]
  exact congrArg sr (congrArg _ (by omega))

end LowDimensionalTopology.GraphSystems
