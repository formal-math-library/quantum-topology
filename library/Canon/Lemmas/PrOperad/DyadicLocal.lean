/-
A locally presentable linear category that is not locally finitely presentable.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Canon.Lemmas.PrOperad.ModuleCat

/-!
# Abelian groups without dyadic elements

Let `dyadic` be the colimit of the tower `ℤ ⟶ ℤ ⟶ ℤ ⟶ ⋯` of multiplications by `2`, the group
of the rational numbers whose denominator is a power of `2`.  The abelian groups `M` such that
every morphism from `dyadic` to `M` is zero form a full subcategory of the category of abelian
groups, an orthogonality class.

* `PrTensor.DyadicLocal.isLocallyPresentable_isLocal`: this category is locally presentable.
* `PrTensor.DyadicLocal.not_isLocallyFinitelyPresentable_isLocal`: it is not locally finitely
  presentable: in it, the colimit of the tower of multiplications by `2` on `ℤ` is zero, so
  every morphism from a compact object to `ℤ` is zero, while `ℤ` is not.
-/

open CategoryTheory CategoryTheory.Limits

namespace PrTensor

namespace DyadicLocal

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The cardinal `ℵ₁` is regular. -/
theorem fact_isRegular_aleph_one : Fact (Cardinal.aleph.{0} 1).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

attribute [local instance] fact_isRegular_aleph_one

/-- The tower `ℤ ⟶ ℤ ⟶ ℤ ⟶ ⋯` of abelian groups in which every map is the multiplication by
`2`. -/
noncomputable def tower : ℕ ⥤ ModuleCat.{0} ℤ where
  obj _ := ModuleCat.of ℤ ℤ
  map {n m} _ := ModuleCat.ofHom (((2 : ℤ) ^ (m - n)) • LinearMap.id)
  map_id n := by
    rw [Nat.sub_self, pow_zero, one_smul]
    rfl
  map_comp {a b c} f g := by
    rw [← ModuleCat.ofHom_comp]
    refine congrArg ModuleCat.ofHom (LinearMap.ext fun x => ?_)
    have h : c - a = (b - a) + (c - b) := by
      have := leOfHom f
      have := leOfHom g
      omega
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
      Function.comp_apply, smul_eq_mul, h, pow_add]
    ring

/-- The transition map of the tower from the stage `n` to the stage `m` is the multiplication
by `2 ^ (m - n)`. -/
theorem tower_map_apply {n m : ℕ} (f : n ⟶ m) (x : ℤ) :
    (tower.map f).hom x = 2 ^ (m - n) * x :=
  rfl

/-- The colimit of the tower: the abelian group of the rational numbers whose denominator is a
power of `2`. -/
noncomputable abbrev dyadic : ModuleCat.{0} ℤ :=
  colimit tower

/-- The class of morphisms that consists of the zero endomorphism of `dyadic`. -/
abbrev zeroDyadic : MorphismProperty (ModuleCat.{0} ℤ) :=
  MorphismProperty.ofHoms fun _ : Unit => (0 : dyadic ⟶ dyadic)

/-- An abelian group is local with respect to the zero endomorphism of `dyadic` if and only
if every morphism from `dyadic` to it is zero. -/
theorem isLocal_iff (Z : ModuleCat.{0} ℤ) :
    zeroDyadic.isLocal Z ↔ ∀ g : dyadic ⟶ Z, g = 0 := by
  constructor
  · intro hZ g
    exact (hZ (0 : dyadic ⟶ dyadic) ⟨()⟩).1 (by simp)
  · rintro h X Y f ⟨⟨⟩⟩
    exact ⟨fun g₁ g₂ _ => (h g₁).trans (h g₂).symm, fun g => ⟨0, ((h g).trans (by simp)).symm⟩⟩

/-- An integer that is divisible by every power of `2` is zero. -/
theorem eq_zero_of_forall_two_pow_dvd (z : ℤ) (h : ∀ m : ℕ, (2 : ℤ) ^ m ∣ z) : z = 0 := by
  by_contra hz
  have h1 := Int.natAbs_dvd_natAbs.2 (h z.natAbs)
  have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hz) h1
  rw [Int.natAbs_pow] at h2
  exact absurd h2 (not_le.2 (Nat.lt_two_pow_self))

/-- Every morphism from a stage of the tower to an abelian group that is local is zero when
it belongs to a cocone. -/
theorem cocone_ι_app_eq_zero (s : Cocone tower) (hs : zeroDyadic.isLocal s.pt) (n : ℕ) :
    s.ι.app n = 0 := by
  have h := (isLocal_iff s.pt).1 hs (colimit.desc tower s)
  have h' := colimit.ι_desc s n
  rw [show colimit.desc tower s = 0 from h, comp_zero] at h'
  exact h'.symm

/-- The group of integers is local: a morphism from `dyadic` to it sends the generator of each
stage to an integer that is divisible by every power of `2`. -/
theorem isLocal_int : zeroDyadic.isLocal (ModuleCat.of ℤ ℤ) := by
  rw [isLocal_iff]
  intro g
  refine colimit.hom_ext fun n => ?_
  rw [comp_zero]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  refine eq_zero_of_forall_two_pow_dvd _ fun m => ?_
  have hw : tower.map (homOfLE (Nat.le_add_right n m)) ≫ colimit.ι tower (n + m) ≫ g =
      colimit.ι tower n ≫ g := by
    rw [← Category.assoc, colimit.w]
  let φ : ℤ →ₗ[ℤ] ℤ := (colimit.ι tower (n + m) ≫ g).hom
  let ψ : ℤ →ₗ[ℤ] ℤ := (colimit.ι tower n ≫ g).hom
  have h1 : ψ 1 = φ ((2 : ℤ) ^ (n + m - n) * 1) :=
    (congrArg (fun θ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => θ.hom (1 : ℤ)) hw).symm
  rw [Nat.add_sub_cancel_left, mul_one] at h1
  have h2 : φ ((2 : ℤ) ^ m) = (2 : ℤ) ^ m * φ 1 := by
    have h3 := map_smul φ ((2 : ℤ) ^ m) (1 : ℤ)
    rw [smul_eq_mul, mul_one, smul_eq_mul] at h3
    exact h3
  exact ⟨φ 1, h1.trans h2⟩

/-- The zero group is local. -/
theorem isLocal_zero : zeroDyadic.isLocal (ModuleCat.of ℤ PUnit) := by
  rw [isLocal_iff]
  intro g
  exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_tgt _ _

/-- The abelian group `dyadic` is `ℵ₁`-presentable: it is the colimit of a countable diagram
of finitely presentable groups. -/
theorem isCardinalPresentable_dyadic :
    IsCardinalPresentable dyadic (Cardinal.aleph.{0} 1) := by
  have h (n : ℕ) : IsCardinalPresentable (tower.obj n) (Cardinal.aleph.{0} 1) := by
    have : IsCardinalPresentable (ModuleCat.of ℤ ℤ) Cardinal.aleph0.{0} :=
      isFinitelyPresentable_moduleCat_self ℤ
    exact isCardinalPresentable_of_le (ModuleCat.of ℤ ℤ) (Cardinal.aleph0_le_aleph 1)
  have hK : HasCardinalLT (Arrow ℕ) (Cardinal.aleph.{0} 1) := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hinj : Function.Injective fun a : Arrow ℕ => (a.left, a.right) := by
      rintro ⟨a, b, f⟩ ⟨a', b', f'⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain rfl : f = f' := Subsingleton.elim _ _
      rfl
    have : Countable (Arrow ℕ) := hinj.countable
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 Cardinal.aleph0_lt_aleph_one
  exact isCardinalPresentable_of_isColimit (colimit.cocone tower) (colimit.isColimit tower)
    (Cardinal.aleph.{0} 1) hK

/-- The category of the abelian groups to which `dyadic` has no nonzero morphism is locally
presentable. -/
theorem isLocallyPresentable_isLocal :
    IsLocallyPresentable.{0} zeroDyadic.isLocal.FullSubcategory := by
  have h₀ : IsCardinalLocallyPresentable (ModuleCat.{0} ℤ) Cardinal.aleph0.{0} :=
    isLocallyFinitelyPresentable_moduleCat ℤ
  have h₁ : IsCardinalLocallyPresentable (ModuleCat.{0} ℤ) (Cardinal.aleph.{0} 1) :=
    IsCardinalLocallyPresentable.of_le _ (Cardinal.aleph0_le_aleph 1)
  refine ⟨Cardinal.aleph.{0} 1, inferInstance,
    MorphismProperty.isLocallyPresentable_isLocal zeroDyadic (Cardinal.aleph.{0} 1) ?_⟩
  rintro X Y f ⟨⟨⟩⟩
  exact ⟨isCardinalPresentable_dyadic, isCardinalPresentable_dyadic⟩

/-- The tower of multiplications by `2` on the group of integers, in the category of the
abelian groups to which `dyadic` has no nonzero morphism. -/
noncomputable def localTower : ℕ ⥤ zeroDyadic.isLocal.FullSubcategory :=
  ObjectProperty.lift zeroDyadic.isLocal tower fun _ => isLocal_int

/-- The cocone on the tower `localTower` whose point is the zero group. -/
noncomputable def localTowerCocone : Cocone localTower where
  pt := ⟨ModuleCat.of ℤ PUnit, isLocal_zero⟩
  ι := { app := fun _ => 0 }

/-- In the category of the abelian groups to which `dyadic` has no nonzero morphism, the
colimit of the tower of multiplications by `2` on the group of integers is zero. -/
noncomputable def isColimitLocalTowerCocone : IsColimit localTowerCocone where
  desc _ := 0
  fac s n := by
    rw [comp_zero]
    have h := cocone_ι_app_eq_zero (zeroDyadic.isLocal.ι.mapCocone s) s.pt.property n
    exact (ObjectProperty.hom_ext _ h).symm
  uniq s m _ := ObjectProperty.hom_ext _
    ((ModuleCat.isZero_of_subsingleton (ModuleCat.of ℤ PUnit)).eq_of_src _ _)

/-- The category of the abelian groups to which `dyadic` has no nonzero morphism is not
locally finitely presentable: a morphism from a compact object to the group of integers would
vanish after multiplication by a power of `2`, since the colimit of the tower is zero, so it
would be zero; and the compact objects would not detect that the group of integers is not
zero. -/
theorem not_isLocallyFinitelyPresentable_isLocal :
    ¬ IsLocallyFinitelyPresentable.{0} zeroDyadic.isLocal.FullSubcategory := by
  intro h
  obtain ⟨P, _, hP, hP'⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator
      zeroDyadic.isLocal.FullSubcategory Cardinal.aleph0.{0}).1 h
  have hne : 𝟙 (localTower.obj 0) ≠ 0 := fun h0 => by
    have h1 : (1 : ℤ) = 0 := congrArg
      (fun f : localTower.obj 0 ⟶ localTower.obj 0 => (f.hom.hom (1 : ℤ) : ℤ)) h0
    exact one_ne_zero h1
  refine hne (hP.isSeparating _ _ fun G hG g => ?_)
  have : IsFinitelyPresentable.{0} G := hP' G hG
  obtain ⟨m, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    isColimitLocalTowerCocone (i := 0) (j := 0) g 0
    ((comp_zero : g ≫ (0 : localTower.obj 0 ⟶ localTowerCocone.pt) = 0).trans
      (zero_comp : (0 : G ⟶ localTower.obj 0) ≫ localTowerCocone.ι.app 0 = 0).symm)
  rw [zero_comp] at huv
  have hg : g = 0 := by
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    have h1 : (2 : ℤ) ^ (m - 0) * (show ℤ from g.hom.hom x) = 0 :=
      congrArg (fun f : G ⟶ localTower.obj m => (show ℤ from f.hom.hom x)) huv
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ two_ne_zero)
  rw [hg, zero_comp, zero_comp]

end DyadicLocal

end PrTensor
