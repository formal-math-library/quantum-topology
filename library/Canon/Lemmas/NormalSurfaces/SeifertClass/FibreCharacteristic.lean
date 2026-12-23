/-
The fibre subgroup is characteristic off the exceptions of uniqueness up to isotopy.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseNormalCyclic
import Canon.Lemmas.NormalSurfaces.SeifertClass.EuclideanFibre
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreSubgroup
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Mathlib.GroupTheory.Index

/-!
# The fibre subgroup is characteristic

The Euclidean bases whose groups have normal cyclic subgroups give manifolds with several
fibrations only for Euler number zero. So over an infinite orbifold group, off the bases with
few cone points and off these symbols of Euler number zero, every cyclic normal subgroup of the
Seifert group lies in the subgroup of the fibre. An isomorphism from such a group to the group of
another symbol of this kind keeps the fibre up to sign, its base is infinite too, and the bases
have one type and one set of multiplicities.

## Main results

* `NormalSurfaces.SeifertClass.mem_zpowers_fibre_of_symbol`: the normal cyclic subgroups.
* `NormalSurfaces.SeifertClass.exists_baseEquiv_of_symbol`: isomorphisms keep fibre and base.
-/

namespace NormalSurfaces.SeifertClass

open Manifold3 Finset Subgroup

/-- The symbols with enough cone points for exact cone orders, off the Euclidean symbols of Euler
number zero. -/
structure IsFibreRigid (I : SeifertSymbol) : Prop where
  /-- The symbol is normalised. -/
  normalised : I.IsNormalised
  /-- A non-orientable base has a crosscap. -/
  crosscap : I.orientableBase = false → I.genus ≠ 0
  /-- Over the sphere there are three cone points or more. -/
  three_le : I.orientableBase = true → I.genus = 0 → 3 ≤ Multiset.card I.pairs
  /-- Three cone points have at most one of order two. -/
  count_two : I.orientableBase = true → I.genus = 0 → Multiset.card I.pairs = 3 →
    Multiset.count 2 (I.pairs.map Prod.fst) < 2
  /-- Over the projective plane there are two cone points or more. -/
  two_le : I.orientableBase = false → I.genus = 1 → 2 ≤ Multiset.card I.pairs
  /-- The Euclidean bases with translations come with Euler number other than zero. -/
  euler : I.IsExceptional ∨ (I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0) →
    (I.b : ℚ) + (I.pairs.map fun x => (x.2 : ℚ) / x.1).sum ≠ 0

variable {I : SeifertSymbol} {r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The cones have exact orders. -/
theorem IsFibreRigid.orderOf_cone (hR : IsFibreRigid I)
    (hp : I.pairs = univ.val.map fun i => (α i, β i)) (i : Fin r) :
    orderOf (PresentedGroup.of (cone i) : OrbifoldGroup I.orientableBase I.genus α) = α i :=
  orderOf_orbifold_cone (two_le_of_pairs hR.normalised hp) hR.crosscap
    (fun ho hg => by simpa [hp] using hR.three_le ho hg) i

/-- The fibre has infinite order. -/
theorem IsFibreRigid.not_isOfFinOrder (hR : IsFibreRigid I)
    (hp : I.pairs = univ.val.map fun i => (α i, β i)) (b : ℤ)
    [Infinite (OrbifoldGroup I.orientableBase I.genus α)] :
    ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup I.orientableBase I.genus α β b) :=
  not_isOfFinOrder_fibre (fun i => by have := two_le_of_pairs hR.normalised hp i; omega)
    (hR.orderOf_cone hp)

/-- Pairs of order two of a normalised symbol are `(2, 1)`. -/
theorem eq_two_one_of_pairs (hI : I.IsNormalised) (hp : I.pairs = univ.val.map fun i => (α i, β i))
    (h2 : ∀ x ∈ I.pairs, x.1 = 2) : α = (fun _ => 2) ∧ β = (fun _ => 1) := by
  have hmem : ∀ i, (α i, β i) ∈ I.pairs := fun i =>
    hp ▸ Multiset.mem_map_of_mem _ (mem_univ_val i)
  refine ⟨funext fun i => h2 _ (hmem i), funext fun i => ?_⟩
  obtain ⟨h0, h1, -⟩ := hI _ (hmem i)
  have := h2 _ (hmem i)
  simp only at h0 h1 this
  omega

/-- **The cyclic normal subgroups lie in the subgroup of the fibre.** -/
theorem mem_zpowers_fibre_of_symbol (hR : IsFibreRigid I)
    (hp : I.pairs = univ.val.map fun i => (α i, β i))
    [Infinite (OrbifoldGroup I.orientableBase I.genus α)]
    {t : SeifertGroup I.orientableBase I.genus α β I.b} (ht : (zpowers t).Normal) :
    t ∈ zpowers (PresentedGroup.of none) := by
  obtain ⟨hI, hg, h3, hc2, h2, he⟩ := hR
  by_cases hT : I.orientableBase = true ∧ I.genus = 1 ∧ I.pairs = 0
  · obtain ⟨b, ε, g, p⟩ := I
    obtain ⟨rfl, rfl, rfl⟩ := hT
    obtain rfl : r = 0 := by simpa using (congrArg Multiset.card hp).symm
    exact mem_zpowers_fibre_torus (fun hb => he (Or.inr ⟨rfl, rfl, rfl⟩) (by simpa using hb)) ht
  by_cases hX : I.IsExceptional
  · have he' := he (Or.inl hX)
    obtain ⟨b, ε, g, p⟩ := I
    simp only [SeifertSymbol.IsExceptional] at hX
    rcases hX with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, h'⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, h'⟩ |
      ⟨rfl, rfl, h, h'⟩ | ⟨rfl, rfl, h⟩
    · exact absurd (h3 rfl rfl) (by simp only; omega)
    · exact absurd (hc2 rfl rfl h) (by simp only; omega)
    · exact absurd (h2 rfl rfl) (by simp only; omega)
    · obtain rfl : r = 4 := by simpa [h] using (congrArg Multiset.card hp).symm
      obtain ⟨rfl, rfl⟩ := eq_two_one_of_pairs hI hp h'
      refine mem_zpowers_fibre_pillow (fun hb => he' ?_) ht
      rw [hp]
      have : (b : ℚ) + 2 = 0 := by exact_mod_cast hb
      simp [Fin.univ_succ]
      linarith
    · obtain rfl : r = 2 := by simpa [h] using (congrArg Multiset.card hp).symm
      obtain ⟨rfl, rfl⟩ := eq_two_one_of_pairs hI hp h'
      refine mem_zpowers_fibre_projective (fun hb => he' ?_) ht
      rw [hp]
      have : (b : ℚ) + 1 = 0 := by exact_mod_cast hb
      simp [Fin.univ_succ]
      linarith
    · obtain rfl : r = 0 := by simpa [h] using (congrArg Multiset.card hp).symm
      refine mem_zpowers_fibre_klein (fun hb => he' ?_) ht
      simp only at hb
      simp [hb, Multiset.card_eq_zero.1 h]
  exact mem_zpowers_of_normal toOrbifold_surjective ker_toOrbifold
    (fun t => eq_one_of_normal_zpowers_of_not_isExceptional hI hX hg hT hp
      (orderOf_orbifold_cone_of_symbol hI hX hg hp) (t := t)) ht

/-- **Isomorphisms keep the fibre and the base.** If one base group is infinite, so is the
other. -/
theorem exists_baseEquiv_of_symbol {I' : SeifertSymbol} {r' : ℕ} {α' : Fin r' → ℕ}
    {β' : Fin r' → ℤ} (hR : IsFibreRigid I) (hR' : IsFibreRigid I')
    (hp : I.pairs = univ.val.map fun i => (α i, β i))
    (hp' : I'.pairs = univ.val.map fun j => (α' j, β' j))
    [Infinite (OrbifoldGroup I.orientableBase I.genus α)]
    (φ : SeifertGroup I.orientableBase I.genus α β I.b ≃*
      SeifertGroup I'.orientableBase I'.genus α' β' I'.b) :
    Infinite (OrbifoldGroup I'.orientableBase I'.genus α') ∧
      (φ (PresentedGroup.of none) = PresentedGroup.of none ∨
        φ (PresentedGroup.of none) = (PresentedGroup.of none)⁻¹) ∧
      I.orientableBase = I'.orientableBase ∧ I.genus = I'.genus ∧
      I.pairs.map Prod.fst = I'.pairs.map Prod.fst := by
  set h : SeifertGroup I.orientableBase I.genus α β I.b := PresentedGroup.of none with hh
  set h' : SeifertGroup I'.orientableBase I'.genus α' β' I'.b := PresentedGroup.of none with hh'
  have hback : φ.symm h' ∈ zpowers h := by
    refine mem_zpowers_fibre_of_symbol hR hp ?_
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
    exact normal_zpowers_fibre.map _ φ.symm.surjective
  have hinf : Infinite (OrbifoldGroup I'.orientableBase I'.genus α') := by
    refine not_finite_iff_infinite.1 fun _ => ?_
    have h1 : (zpowers h').index ≠ 0 := by
      rw [hh', ← ker_toOrbifold, Subgroup.index_ker,
        MonoidHom.range_eq_top.2 toOrbifold_surjective]
      exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
    have h2 : ((zpowers h').map φ.symm.toMonoidHom).index ≠ 0 := by
      rwa [Subgroup.index_map_of_bijective φ.symm.bijective]
    have h3 : (zpowers h).index ≠ 0 := fun e => h2 (by
      refine Nat.eq_zero_of_zero_dvd ?_
      rw [← e]
      refine Subgroup.index_dvd_of_le ?_
      rw [MonoidHom.map_zpowers, zpowers_le]
      exact hback)
    rw [hh, ← ker_toOrbifold, Subgroup.index_ker,
      MonoidHom.range_eq_top.2 toOrbifold_surjective] at h3
    have := (Nat.card_ne_zero.1 h3).2
    have : Finite (OrbifoldGroup I.orientableBase I.genus α) :=
      Finite.of_equiv _ Subgroup.topEquiv.toEquiv
    exact not_finite (OrbifoldGroup I.orientableBase I.genus α)
  have hforth : φ h ∈ zpowers h' := by
    refine mem_zpowers_fibre_of_symbol hR' hp' ?_
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
    exact normal_zpowers_fibre.map _ φ.surjective
  have hmap : (zpowers h).map φ.toMonoidHom = zpowers h' := by
    refine le_antisymm ?_ ?_
    · rw [MonoidHom.map_zpowers, zpowers_le]; exact hforth
    · rw [zpowers_le, Subgroup.mem_map_equiv]; exact hback
  obtain ⟨eQ, -⟩ := exists_baseEquiv_of_map toOrbifold_surjective ker_toOrbifold
    toOrbifold_surjective ker_toOrbifold φ hmap
  have hsign : φ h = h' ∨ φ h = h'⁻¹ := by
    rw [MonoidHom.map_zpowers] at hmap
    rcases (zpowers_eq_zpowers_iff (hR'.not_isOfFinOrder hp' _)).1 hmap.symm with e | e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hT := isConeTorsion_orbifoldGroup (two_le_of_pairs hR.normalised hp) (hR.orderOf_cone hp)
  have hT' := isConeTorsion_orbifoldGroup (two_le_of_pairs hR'.normalised hp')
    (hR'.orderOf_cone hp')
  obtain ⟨_, hB⟩ := exists_isBaseGroup (fun h0 => Nat.pos_of_ne_zero (hR.crosscap h0)) hT
  obtain ⟨_, hB'⟩ := exists_isBaseGroup (fun h0 => Nat.pos_of_ne_zero (hR'.crosscap h0)) hT'
  obtain ⟨he, hgen⟩ := hB.eq_of_mulEquiv hB' eQ
  obtain ⟨σ, -, -, -, -, hσ, -⟩ := hT.exists_coneEquiv hT' eQ
  refine ⟨hinf, hsign, he, hgen, ?_⟩
  rw [hp, hp', Multiset.map_map, Multiset.map_map,
    ← Multiset.map_univ_val_equiv σ, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => (hσ i).symm

end NormalSurfaces.SeifertClass
