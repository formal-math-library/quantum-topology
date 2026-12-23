import Canon.Lemmas.PointedCenter.BraidImage
import Canon.Lemmas.PointedCenter.FiniteFamily
import Mathlib.CategoryTheory.Retract

/-!
# Finite braid group images from finitely many invertible retracts

Let `D` be a linear monoidal category over an algebraically closed field whose unit object has
only scalar endomorphisms, and let `E j` be finitely many objects, each with finitely many
idempotent endomorphisms, such that the unit object is a retract of some `E j` and the identity
of each `E i ⊗ E j` is a finite sum of morphisms factoring through objects `E l`. The classes of
the objects with a tensor inverse that are retracts of some `E j` then form a finite subgroup of
the group of units of the monoid of isomorphism classes of `D`
(`PointedCenter.retractUnits`), and the group family of the objects with a tensor inverse
restricts to this subgroup.

Consequently, for every object `Z` of the Drinfeld centre of `D` whose identity is a finite sum
of morphisms factoring through such objects, the braid groups act on the tensor powers of `Z`
through finite groups (`PointedCenter.finite_range_rep_center_of_retracts`).
-/

open CategoryTheory MonoidalCategory

namespace PointedCenter

universe w v u

/-- A finite submonoid of a group is closed under inverses. -/
theorem inv_mem_of_finite_submonoid {G : Type*} [Group G] (M : Submonoid G)
    (hM : (M : Set G).Finite) {a : G} (ha : a ∈ M) : a⁻¹ ∈ M := by
  have hle : Submonoid.powers a ≤ M := Submonoid.powers_le.2 ha
  have hfin : IsOfFinOrder a := finite_powers.1 (hM.subset hle)
  exact hle (hfin.mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers a)))

section Retract

variable {D : Type u} [Category.{v} D]

/-- Two retracts of an object that cut out the same idempotent are isomorphic. -/
def isoOfRetracts {X X' Y : D} (h : Retract X Y) (h' : Retract X' Y)
    (e : h.r ≫ h.i = h'.r ≫ h'.i) : X ≅ X' where
  hom := h.i ≫ h'.r
  inv := h'.i ≫ h.r
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc h'.r, ← e, Category.assoc, h.retract, Category.comp_id,
      h.retract]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc h.r, e, Category.assoc, h'.retract, Category.comp_id,
      h'.retract]

variable [MonoidalCategory D] {J : Type*} (E : J → D)

/-- The classes of the objects with a tensor inverse that are retracts of a member of a family
of objects. -/
def retractUnits : Set (Skeleton D)ˣ :=
  {a | ∃ j, Nonempty (Retract (unitObj a) (E j))}

/-- If the family is finite and each of its members has finitely many idempotent endomorphisms,
there are finitely many classes of objects with a tensor inverse that are retracts of a member
of the family. -/
theorem retractUnits_finite [Finite J] (hidem : ∀ j, {e : E j ⟶ E j | e ≫ e = e}.Finite) :
    (retractUnits E).Finite := by
  have h : retractUnits E = ⋃ j, {a | Nonempty (Retract (unitObj a) (E j))} := by
    ext a
    simp [retractUnits]
  rw [h]
  refine Set.finite_iUnion fun j => ?_
  have := (hidem j).to_subtype
  let f : {a : (Skeleton D)ˣ | Nonempty (Retract (unitObj a) (E j))} →
      {e : E j ⟶ E j | e ≫ e = e} := fun a =>
    ⟨a.2.some.r ≫ a.2.some.i, by
      show (a.2.some.r ≫ a.2.some.i) ≫ a.2.some.r ≫ a.2.some.i = _
      rw [Category.assoc, ← Category.assoc a.2.some.i, a.2.some.retract, Category.id_comp]⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective f fun a b hab => ?_)
  exact Subtype.ext (unit_ext (isoOfRetracts a.2.some b.2.some (congrArg Subtype.val hab)))

/-- The class of the unit object is among the retracts if the unit object is a retract of a
member of the family. -/
theorem one_mem_retractUnits (hone : ∃ j, Nonempty (Retract (𝟙_ D) (E j))) :
    1 ∈ retractUnits E := by
  obtain ⟨j, ⟨h⟩⟩ := hone
  exact ⟨j, ⟨(Retract.ofIso unitObjOneIso.symm).trans h⟩⟩

end Retract

section Linear

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {J : Type*} (E : J → D)

/-- If the identity of each tensor product of two members of the family is a finite sum of
morphisms factoring through members of the family, the classes of the invertible retracts are
closed under products. -/
theorem mul_mem_retractUnits (hunit : ∀ f : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, f = c • 𝟙 (𝟙_ D))
    (h1 : 𝟙 (𝟙_ D) ≠ 0)
    (hmul : ∀ i j, ∃ (T : Type) (_ : Fintype T) (l : T → J) (a : ∀ t, E i ⊗ E j ⟶ E (l t))
      (b : ∀ t, E (l t) ⟶ E i ⊗ E j), ∑ t, a t ≫ b t = 𝟙 (E i ⊗ E j))
    {a b : (Skeleton D)ˣ} (ha : a ∈ retractUnits E) (hb : b ∈ retractUnits E) :
    a * b ∈ retractUnits E := by
  obtain ⟨i, ⟨ha⟩⟩ := ha
  obtain ⟨j, ⟨hb⟩⟩ := hb
  obtain ⟨T, _, l, f, g, hfg⟩ := hmul i j
  let P := unitsFamily k D hunit h1
  let ι : unitObj (a * b) ⟶ E i ⊗ E j := (unitObjMulIso a b).inv ≫ (ha.i ⊗ₘ hb.i)
  let ρ : E i ⊗ E j ⟶ unitObj (a * b) := (ha.r ⊗ₘ hb.r) ≫ (unitObjMulIso a b).hom
  have hιρ : ι ≫ ρ = 𝟙 (unitObj (a * b)) := by
    simp only [ι, ρ, Category.assoc]
    rw [← Category.assoc (ha.i ⊗ₘ hb.i), tensorHom_comp_tensorHom, ha.retract, hb.retract,
      tensorHom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  have hsum : ∑ t, (ι ≫ f t) ≫ g t ≫ ρ = 𝟙 (unitObj (a * b)) := by
    calc ∑ t, (ι ≫ f t) ≫ g t ≫ ρ = ι ≫ (∑ t, f t ≫ g t) ≫ ρ := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = 𝟙 (unitObj (a * b)) := by rw [hfg, Category.id_comp, hιρ]
  have hc : ∀ t, ∃ c : k, (ι ≫ f t) ≫ g t ≫ ρ = c • 𝟙 (unitObj (a * b)) := fun t =>
    P.exists_smul (a * b) _
  choose c hc using hc
  obtain ⟨t, ht⟩ : ∃ t, c t ≠ 0 := by
    by_contra hcon
    apply P.id_ne_zero (a * b)
    show 𝟙 (unitObj (a * b)) = 0
    rw [← hsum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hc t, not_not.1 fun h => hcon ⟨t, h⟩, zero_smul]
  exact ⟨l t, ⟨⟨ι ≫ f t, (c t)⁻¹ • (g t ≫ ρ), by
    rw [Linear.comp_smul, hc t, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩⟩⟩

end Linear

/-- Let `D` be a linear monoidal category over an algebraically closed field whose unit object
has only scalar endomorphisms, and `E j`, `j : J`, finitely many objects such that: each `E j`
has finitely many idempotent endomorphisms; the unit object is a retract of some `E j`; and the
identity of each `E i ⊗ E j` is a finite sum of morphisms factoring through objects `E l`.  Let
`Z` be an object of the Drinfeld centre of `D` such that the identity of its underlying object
is a finite sum of morphisms factoring through objects `S i` that have a two-sided tensor
inverse and are retracts of objects `E j`.  Then the braid groups act on the tensor powers of
`Z` through finite groups. -/
theorem finite_range_rep_center_of_retracts {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    [MonoidalPreadditive D] [MonoidalLinear k D]
    (hunit : ∀ f : 𝟙_ D ⟶ 𝟙_ D, ∃ c : k, f = c • 𝟙 (𝟙_ D)) (h1 : 𝟙 (𝟙_ D) ≠ 0)
    {J : Type} [Finite J] (E : J → D)
    (hidem : ∀ j, {e : E j ⟶ E j | e ≫ e = e}.Finite)
    (hone : ∃ j, Nonempty (Retract (𝟙_ D) (E j)))
    (hmul : ∀ i j, ∃ (T : Type) (_ : Fintype T) (l : T → J) (a : ∀ t, E i ⊗ E j ⟶ E (l t))
      (b : ∀ t, E (l t) ⟶ E i ⊗ E j), ∑ t, a t ≫ b t = 𝟙 (E i ⊗ E j))
    (Z : Center D)
    (hZ : ∃ (ι : Type) (_ : Fintype ι) (S : ι → D) (r : ∀ i, Z.1 ⟶ S i) (p : ∀ i, S i ⟶ Z.1),
      (∀ i, (∃ S' : D, Nonempty (S i ⊗ S' ≅ 𝟙_ D) ∧ Nonempty (S' ⊗ S i ≅ 𝟙_ D)) ∧
        ∃ j, Nonempty (Retract (S i) (E j))) ∧ ∑ i, r i ≫ p i = 𝟙 Z.1)
    (n : ℕ) : (Set.range (BraidRep.rep Z n)).Finite := by
  let M : Submonoid (Skeleton D)ˣ :=
    { carrier := retractUnits E
      mul_mem' := mul_mem_retractUnits E hunit h1 hmul
      one_mem' := one_mem_retractUnits E hone }
  have hM : (M : Set (Skeleton D)ˣ).Finite := retractUnits_finite E hidem
  let H : Subgroup (Skeleton D)ˣ :=
    { M with inv_mem' := fun ha => inv_mem_of_finite_submonoid M hM ha }
  have : Finite H := hM.to_subtype
  obtain ⟨ι, _, S, r, p, hS, hsum⟩ := hZ
  have hdata : ∀ i, ∃ a : H, Nonempty (unitObj a.1 ≅ S i) := fun i => by
    obtain ⟨⟨S', ⟨e⟩, ⟨e'⟩⟩, j, ⟨hj⟩⟩ := hS i
    exact ⟨⟨unitOfIso e e', j, ⟨(Retract.ofIso (unitObjIso e e')).trans hj⟩⟩,
      ⟨unitObjIso e e'⟩⟩
  choose a φ using hdata
  refine finite_range_rep_center ((unitsFamily k D hunit h1).comap H.subtype) Z
    ⟨ι, inferInstance, fun i => ⟨a i, (φ i).some.hom ≫ p i⟩, fun i => r i ≫ (φ i).some.inv,
      fun i => Set.mem_univ _, ?_⟩ n
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (r i ≫ (φ i).some.inv) ≫ (φ i).some.hom ≫ p i = r i ≫ p i
  rw [Category.assoc, Iso.inv_hom_id_assoc]

end PointedCenter
