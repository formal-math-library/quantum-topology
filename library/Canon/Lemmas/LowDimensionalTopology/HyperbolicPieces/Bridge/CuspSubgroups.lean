/-
Maximal commutative subgroups that are not cyclic are the cusp groups of a lattice.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CuspMargins
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspChart
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Cusp subgroups

Let a group be a torsion-free lattice with translations at the cusps.  A commutative subgroup
that is not cyclic fixes one boundary point, so when it is maximal commutative it is the
stabiliser of that point.  Two of them with a common element other than the identity are equal,
and every cusp of a system of cusps gives a free abelian group of rank two.

## Main results

* `LowDimensionalTopology.exists_cuspPoint_of_commute`: the common fixed point.
* `LowDimensionalTopology.exists_eq_comap_cuspStab`: maximal commutative subgroups are cusp groups.
* `LowDimensionalTopology.eq_of_mem_inter`: two cusp groups meet trivially or are equal.
* `LowDimensionalTopology.nonempty_mulEquiv_cuspGroup`: a cusp group is free abelian of rank two.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

variable {G : Type*} [Group G] {r : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- A commutative subgroup of a torsion-free lattice that is not cyclic fixes one boundary point
only. -/
theorem exists_cuspPoint_of_commute (hr : Function.Injective r)
    (hΓ : IsTorsionFreeLattice r.range) (P : Subgroup G) (hcomm : ∀ g ∈ P, ∀ h ∈ P, Commute g h)
    (hcyc : ¬ IsCyclic P) :
    ∃ a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2, ∀ g ∈ P, g ≠ 1 → fixedBoundary (r g) = {cuspPoint a}
        := by
  obtain ⟨g₀, hg₀, hg₀1⟩ : ∃ g ∈ P, g ≠ 1 := by
    by_contra! h
    have : Subsingleton P := ⟨fun x y => Subtype.ext ((h x x.2).trans (h y y.2).symm)⟩
    exact hcyc inferInstance
  have hne : ∀ {g : G}, g ≠ 1 → r g ≠ 1 := fun hg h => hg (hr (h.trans (map_one r).symm))
  have hsame : ∀ g ∈ P, g ≠ 1 → fixedBoundary (r g) = fixedBoundary (r g₀) := fun g hg hg1 =>
    fixedBoundary_eq_of_commute hΓ.free hΓ.finite_le ⟨g, rfl⟩ ⟨g₀, rfl⟩ (hne hg1) (hne hg₀1)
      ((hcomm g hg g₀ hg₀).map r)
  rcases fixedBoundary_subsingleton_or_pair hΓ.free hΓ.finite_le (g := r g₀) ⟨g₀, rfl⟩
      (hne hg₀1) with
    hs | ⟨ξ, η, hne', he⟩
  · obtain ⟨ξ, hξ⟩ := fixedBoundary_nonempty hΓ.free hΓ.finite_le (g := r g₀) ⟨g₀, rfl⟩ (hne hg₀1)
    obtain ⟨a, rfl⟩ := exists_cuspPoint_eq ξ
    exact ⟨a, fun g hg hg1 => (hsame g hg hg1).trans (hs.eq_singleton_of_mem hξ)⟩
  · obtain ⟨p, -, hpow⟩ := exists_forall_mem_zpowers hΓ.free hΓ.finite_le hne'
    refine absurd ?_ hcyc
    have hle : ∀ g ∈ P, r g ∈ Subgroup.zpowers p := fun g hg => by
      rcases eq_or_ne g 1 with rfl | hg1
      · simp
      · refine hpow _ ⟨g, rfl⟩ ?_ ?_ <;> rw [hsame g hg hg1, he]
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ rfl
    exact isCyclic_of_injective ((r.comp P.subtype).codRestrict (Subgroup.zpowers p)
      fun g => hle g.1 g.2) fun g g' h => Subtype.ext (hr (congrArg Subtype.val h))

variable (htrans : ∀ a, ∀ g ∈ cuspStab r.range a, (∀ x, (a (g x)).height = (a x).height) →
  ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x))

include htrans in
/-- Elements of the stabiliser of a parabolic point are translations in its chart. -/
theorem exists_translation_of_parabolic (hΓ : IsTorsionFreeLattice r.range)
    {a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    {τ : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2} (hτ : τ ∈ cuspStab r.range a) (hτ1 : τ ≠ 1)
    (hτs : (fixedBoundary τ).Subsingleton) {g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    (hg : g ∈ cuspStab r.range a) :
    ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x) := by
  obtain ⟨L, b, hL⟩ := height_apply_of_mem_cuspStab (fun g hg h hh hg1 hh1 ξ h1 h2 =>
    fixedBoundary_eq_of_mem hΓ.free hΓ.finite_le hg hh hg1 hh1 h1 h2) hτ hτ1 hτs hg
  exact htrans a g hg fun x => by rw [hL, height_similarity, one_mul]

include htrans in
/-- A maximal commutative subgroup that is not cyclic is a cusp group. -/
theorem exists_eq_comap_cuspStab (hr : Function.Injective r) (hΓ : IsTorsionFreeLattice r.range)
    (P : Subgroup G) (hcomm : ∀ g ∈ P, ∀ h ∈ P, Commute g h) (hcyc : ¬ IsCyclic P)
    (hmax : ∀ h, (∀ y ∈ P, Commute h y) → h ∈ P) :
    ∃ a : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2, (cuspStab r.range a).comap r = P ∧
      ∀ g ∈ P, g ≠ 1 → fixedBoundary (r g) = {cuspPoint a} := by
  obtain ⟨a, ha⟩ := exists_cuspPoint_of_commute hr hΓ P hcomm hcyc
  have hmem : ∀ g ∈ P, r g ∈ cuspStab r.range a := fun g hg => by
    rcases eq_or_ne g 1 with rfl | hg1
    · simp
    · exact ⟨⟨g, rfl⟩, by rw [ha g hg hg1]; rfl⟩
  refine ⟨a, le_antisymm (fun h hh => hmax h fun y hy => ?_) hmem, ha⟩
  rcases eq_or_ne y 1 with rfl | hy1
  · exact Commute.one_right h
  have hy' : r y ≠ 1 := fun e => hy1 (hr (e.trans (map_one r).symm))
  have hs : (fixedBoundary (r y)).Subsingleton := ha y hy hy1 ▸ Set.subsingleton_singleton
  obtain ⟨v, hv⟩ := exists_translation_of_parabolic htrans hΓ (hmem y hy) hy' hs hh
  obtain ⟨w, hw⟩ := exists_translation_of_parabolic htrans hΓ (hmem y hy) hy' hs (hmem y hy)
  refine hr (IsometryEquiv.ext fun x => a.injective ?_)
  simp only [map_mul, IsometryEquiv.mul_apply, hv, hw]
  exact ext_horiz (by simp; abel) (by simp)

/-- Two cusp groups with a common element other than the identity are equal. -/
theorem eq_of_mem_inter {P Q : Subgroup G} {a b : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    (hP : (cuspStab r.range a).comap r = P) (hQ : (cuspStab r.range b).comap r = Q)
    (hPa : ∀ g ∈ P, g ≠ 1 → fixedBoundary (r g) = {cuspPoint a})
    (hQb : ∀ g ∈ Q, g ≠ 1 → fixedBoundary (r g) = {cuspPoint b}) {g : G} (hgP : g ∈ P)
    (hgQ : g ∈ Q) (hg : g ≠ 1) : P = Q := by
  have h : cuspPoint a = cuspPoint b :=
    Set.singleton_eq_singleton_iff.1 ((hPa g hgP hg).symm.trans (hQb g hgQ hg))
  rw [← hP, ← hQ]
  ext x
  simp only [Subgroup.mem_comap, mem_cuspStab, h]

include htrans in
/-- The group of a cusp of a system of cusps is free abelian of rank two. -/
theorem nonempty_mulEquiv_cuspGroup (hr : Function.Injective r)
    (hΓ : IsTorsionFreeLattice r.range) {k : ℕ} {a : Fin k → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    {p0 : HalfSpaceModel 2} {R : ℝ}
    (hc : IsCuspSystem r.range a p0 R) (i : Fin k) :
    Nonempty ((cuspStab r.range (a i)).comap r ≃* Multiplicative (ℤ × ℤ)) := by
  obtain ⟨_, hp, _, hq, v, w, hvw, hv, hw, hgen⟩ := exists_translation_basis hΓ hc i
    fun g hg => htrans _ g hg (hc.height_eq i g hg)
  obtain ⟨p, rfl⟩ := hp.1
  obtain ⟨q, rfl⟩ := hq.1
  set P := (cuspStab r.range (a i)).comap r
  have hpq : Commute p q := hr (IsometryEquiv.ext fun x => (a i).injective (by
    simp only [map_mul, IsometryEquiv.mul_apply, hv, hw]
    exact ext_horiz (by simp; abel) (by simp)))
  let f : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun m => p ^ m.toAdd.1 * q ^ m.toAdd.2
      map_one' := by simp
      map_mul' := fun m m' => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        rw [mul_assoc, mul_assoc]
        congr 1
        rw [← mul_assoc, ← mul_assoc, (hpq.zpow_zpow m'.toAdd.1 m.toAdd.2).eq] }
  have hpow : ∀ (g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) (u : EuclideanSpace ℝ (Fin 2)),
      (∀ x, a i (g x) = similarity 1 one_pos (.refl ℝ _) u (a i x)) →
      ∀ (s : ℤ) x, horiz (a i ((g ^ s) x)) = horiz (a i x) + (s : ℝ) • u := by
    intro g u hu s
    induction s using Int.induction_on with
    | zero => simp
    | succ j hj =>
      intro x
      rw [zpow_add_one, IsometryEquiv.mul_apply, hj, hu]
      push_cast
      simp only [horiz_similarity, one_smul, LinearIsometryEquiv.coe_refl, id_eq]
      module
    | pred j hj =>
      intro x
      have := hu (g⁻¹ x)
      rw [IsometryEquiv.apply_inv_self] at this
      have h' : horiz (a i x) = horiz (a i (g⁻¹ x)) + u := by rw [this]; simp
      rw [zpow_sub_one, IsometryEquiv.mul_apply, hj, h']
      push_cast
      module
  have hfinj : Function.Injective f := by
    refine (injective_iff_map_eq_one f).2 fun m hm => ?_
    have h0 := congrArg (fun g => horiz (a i (r g ((a i).symm (mk' 0 1 one_pos))))) hm
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_zpow, map_one,
      IsometryEquiv.mul_apply, hpow _ _ hv, hpow _ _ hw, IsometryEquiv.coe_one, id_eq,
      IsometryEquiv.apply_symm_apply, horiz_mk', zero_add] at h0
    rw [add_comm] at h0
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hvw _ _ h0
    exact Multiplicative.toAdd.injective (Prod.ext (Int.cast_eq_zero.1 h1) (Int.cast_eq_zero.1 h2))
  have hrange : f.range = P := le_antisymm
    (by rintro _ ⟨m, rfl⟩; exact P.mul_mem (P.zpow_mem hp _) (P.zpow_mem hq _))
    fun g hg => by
      obtain ⟨s, t, he⟩ := hgen _ hg
      exact ⟨Multiplicative.ofAdd (s, t), hr (by simpa [f] using he.symm)⟩
  exact ⟨((MonoidHom.ofInjective hfinj).trans (MulEquiv.subgroupCongr hrange)).symm⟩

end LowDimensionalTopology
