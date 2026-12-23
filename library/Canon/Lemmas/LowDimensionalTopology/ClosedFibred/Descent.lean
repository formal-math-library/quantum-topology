/-
Isomorphisms of closed Seifert groups keep the fibre, but over two flat bases.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Families
import Canon.Lemmas.NormalSurfaces.SeifertClass.NormalCyclic

/-!
# The fibre of a closed Seifert group

The bases with infinite groups are rigid, with no cyclic normal subgroup, or one of four whose
translations are a lattice.  An isomorphism of the groups keeps the fibre up to direction unless
both are flat over such lattices.

## Main definitions

* `LowDimensionalTopology.ClosedFibred.IsAdmissible`: normalised pairs over a base that is not spherical.
* `LowDimensionalTopology.ClosedFibred.IsFlat`: a flat group over one of the four bases.

## Main results

* `LowDimensionalTopology.ClosedFibred.IsAdmissible.rigid_or_lattice`: the alternative.
* `LowDimensionalTopology.ClosedFibred.isFlat_or_exists_descent`: the fibre is kept.
-/

open NormalSurfaces.SeifertClass Finset

namespace LowDimensionalTopology.ClosedFibred

variable {ε ε' : Bool} {g g' r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {b b' : ℤ}

/-- Normalised pairs over a base of characteristic not positive. -/
structure IsAdmissible (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ) : Prop where
  /-- The pairs are normalised. -/
  range : ∀ i, 0 < β i ∧ β i < α i
  /-- A base that is not orientable has a crosscap. -/
  crosscap : ε = false → g ≠ 0
  /-- The characteristic is not positive. -/
  char_le : ∑ i, (α i : ℚ)⁻¹ + 2 ≤ genCount ε g r

namespace IsAdmissible

variable (h : IsAdmissible ε g α β)
include h

/-- The multiplicities are at least two. -/
theorem two_le (i : Fin r) : 2 ≤ α i := by
  have := h.range i
  omega

/-- A sphere as base has three cones. -/
theorem three_le_of_sphere (hε : ε = true) (hg : g = 0) : 3 ≤ r := by
  subst hε hg
  have hc := h.char_le
  simp only [genCount, zero_mul, add_zero] at hc
  obtain hr | hr | hr : r = 0 ∨ 3 ≤ r ∨ (1 ≤ r ∧ r ≤ 2) := by omega
  · subst hr
    norm_num at hc
  · exact hr
  · have hpos : ∀ i, (0 : ℚ) < (α i : ℚ)⁻¹ := fun i => by
      have := h.two_le i
      positivity
    have : (0 : ℚ) < ∑ i, (α i : ℚ)⁻¹ :=
      sum_pos (fun i _ => hpos i) ⟨⟨0, hr.1⟩, mem_univ _⟩
    have : (r : ℚ) ≤ 2 := by exact_mod_cast hr.2
    linarith

/-- The base group has an element of infinite order. -/
theorem exists_not_isOfFinOrder : ∃ q : OrbifoldGroup ε g α, ¬ IsOfFinOrder q := by
  refine exists_not_isOfFinOrder_orbifold h.two_le h.crosscap (fun hε hg => ?_) fun hε hg => ?_
  · subst hε hg
    have hc := h.char_le
    simp only [genCount, cond_false] at hc
    by_contra hr
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · norm_num at hc
    · have := h.two_le 0
      simp at hc
      omega
  · obtain hr | hr : r = 3 ∨ 4 ≤ r := by
      have := h.three_le_of_sphere hε hg
      omega
    swap; · exact Or.inl hr
    subst hr hε hg
    refine Or.inr ⟨rfl, ?_⟩
    have hc := h.char_le
    simp only [genCount, zero_mul, add_zero, Fin.sum_univ_three, Nat.cast_ofNat] at hc
    have ha : ∀ i, (0 : ℚ) < α i := fun i => by
      have := h.two_le i
      exact_mod_cast (by omega : 0 < α i)
    have := ha 0
    have := ha 1
    have := ha 2
    field_simp at hc
    simp only [Fin.cast_eq_self]
    exact_mod_cast (by linarith : (α 1 : ℚ) * α 2 + α 0 * α 2 + α 0 * α 1 ≤ α 0 * α 1 * α 2)

/-- The base group is infinite. -/
theorem infinite : Infinite (OrbifoldGroup ε g α) :=
  let ⟨q, hq⟩ := h.exists_not_isOfFinOrder
  not_finite_iff_infinite.1 fun _ => hq (isOfFinOrder_of_finite q)

/-- The orders of the cones. -/
theorem orderOf_cone (i : Fin r) :
    orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) = α i :=
  orderOf_orbifold_cone h.two_le h.crosscap h.three_le_of_sphere i

/-- The torsion of the base. -/
theorem isConeTorsion :
    IsConeTorsion (fun i => (PresentedGroup.of (cone i) : OrbifoldGroup ε g α)) α := by
  have := h.infinite
  exact isConeTorsion_orbifoldGroup h.two_le h.orderOf_cone

/-- The fibre has infinite order. -/
theorem not_isOfFinOrder : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g α β b) := by
  have := h.infinite
  exact not_isOfFinOrder_fibre (fun i => by have := h.two_le i; omega) h.orderOf_cone

/-- No finite cyclic normal subgroup in the base. -/
theorem eq_one_of_normal {t : OrbifoldGroup ε g α} (ht : IsOfFinOrder t)
    (hN : (Subgroup.zpowers t).Normal) : t = 1 := by
  have := h.infinite
  exact (isOrbifoldSystem fun i => by have := h.two_le i; omega).eq_one_of_normal_zpowers ht hN

end IsAdmissible

/-- The base group has no cyclic normal subgroup but the trivial one. -/
def IsRigidBase (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) : Prop :=
  ∀ t : OrbifoldGroup ε g α, (Subgroup.zpowers t).Normal → t = 1

/-- One of the four bases with a lattice of translations. -/
def IsLatticeBase (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) : Prop :=
  (∀ i, α i = 2) ∧
    ((ε = true ∧ g = 1 ∧ r = 0) ∨ (ε = false ∧ g = 2 ∧ r = 0) ∨ (ε = true ∧ g = 0 ∧ r = 4) ∨
      (ε = false ∧ g = 1 ∧ r = 2))

/-- A flat group over one of the four bases: the translations commute. -/
def IsFlat (ε : Bool) (g : ℕ) {r : ℕ} (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) : Prop :=
  IsLatticeBase ε g α ∧
    ∃ A B : SeifertGroup ε g α β b,
      IsFibreLattice (toOrbifold ε g α β b) (PresentedGroup.of none) A B 0

/-- **Every admissible base is rigid or has a lattice, whose commutator is a nonzero multiple of
the Euler number.** -/
theorem IsAdmissible.rigid_or_lattice (h : IsAdmissible ε g α β) (b : ℤ) :
    IsRigidBase ε g α ∨ IsLatticeBase ε g α ∧ ∃ (A B : SeifertGroup ε g α β b) (N : ℤ),
      IsFibreLattice (toOrbifold ε g α β b) (PresentedGroup.of none) A B N ∧
        (N = 0 ↔ (b : ℚ) + ∑ i, (β i : ℚ) / α i = 0) := by
  have := h.infinite
  by_cases hcase : (∃ i, 3 ≤ α i) ∨ ∑ i, (α i : ℚ)⁻¹ + 2 ≠ genCount ε g r
  · refine Or.inl fun t ht => ?_
    refine (isOrbifoldSystem fun i => by have := h.two_le i; omega)
      |>.eq_one_of_normal_zpowers_of_cone_or_char ?_ ht
    simpa only [orbifoldGen_coneIndex, h.orderOf_cone] using hcase
  rw [not_or, not_exists, not_not] at hcase
  have h2 : ∀ i, α i = 2 := fun i => by
    have := h.two_le i
    have := hcase.1 i
    omega
  have h1 : ∀ i, β i = 1 := fun i => by
    have := h.range i
    have := h2 i
    omega
  have hc := hcase.2
  simp only [h2, Nat.cast_ofNat, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  right
  cases ε
  · simp only [genCount, cond_false, mul_one] at hc
    have e : r + 2 * g = 4 := by
      exact_mod_cast (by push_cast at hc ⊢; linarith : ((r + 2 * g : ℕ) : ℚ) = (4 : ℕ))
    have := h.crosscap rfl
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (g = 2 ∧ r = 0) ∨ (g = 1 ∧ r = 2) := by omega
    · obtain ⟨A, B, L⟩ := exists_fibreLattice_klein (α := α) (β := β) b
      exact ⟨⟨h2, by simp⟩, A, B, _, L, by simp⟩
    · obtain ⟨A, B, L⟩ := exists_fibreLattice_projective (α := α) b h2 h1
      refine ⟨⟨h2, by simp⟩, A, B, _, L, ?_⟩
      simp [h1, h2]
      constructor <;> intro e
      · have : b = -1 := by omega
        subst this
        norm_num
      · have : ((b : ℚ) + 1) = 0 := by linarith
        exact_mod_cast this
  · simp only [genCount, cond_true] at hc
    have e : r + 4 * g = 4 := by
      exact_mod_cast (by push_cast at hc ⊢; linarith : ((r + 4 * g : ℕ) : ℚ) = (4 : ℕ))
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (g = 1 ∧ r = 0) ∨ (g = 0 ∧ r = 4) := by omega
    · obtain ⟨A, B, L⟩ := exists_fibreLattice_torus (α := α) (β := β) b
      exact ⟨⟨h2, by simp⟩, A, B, _, L, by simp⟩
    · obtain ⟨A, B, L⟩ := exists_fibreLattice_pillow (α := α) b h2 h1
      refine ⟨⟨h2, by simp⟩, A, B, _, L, ?_⟩
      simp [h1, h2]
      constructor <;> intro e
      · have : b = -2 := by omega
        subst this
        norm_num
      · have : ((b : ℚ) + 2) = 0 := by linarith
        exact_mod_cast this

/-- **A rigid base against a lattice.** -/
theorem map_zpowers_of_lattice {P P' Q Q' : Type*} [Group P] [Group P'] [Group Q] [Group Q']
    [Infinite Q] {f : P →* Q} {f' : P' →* Q'} {h : P} {h' A B : P'} {N : ℤ}
    (hf : Function.Surjective f) (hker : f.ker = Subgroup.zpowers h)
    (hQ : ∀ t : Q, (Subgroup.zpowers t).Normal → t = 1) (hf' : Function.Surjective f')
    (hker' : f'.ker = Subgroup.zpowers h')
    (hfin : ∀ t : Q', IsOfFinOrder t → (Subgroup.zpowers t).Normal → t = 1)
    (L : IsFibreLattice f' h' A B N) (e : P ≃* P') :
    (Subgroup.zpowers h).map e.toMonoidHom = Subgroup.zpowers h' := by
  have hn : (Subgroup.zpowers h).Normal := hker ▸ f.normal_ker
  have hn' : (Subgroup.zpowers h').Normal := hker' ▸ f'.normal_ker
  have h1 : e.symm h' ∈ Subgroup.zpowers h := by
    refine mem_zpowers_of_normal hf hker hQ ?_
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
    exact hn'.map _ e.symm.surjective
  have hK : (Subgroup.zpowers (e h)).Normal := by
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
    exact hn.map _ e.surjective
  refine le_antisymm ?_ (by rwa [Subgroup.zpowers_le, Subgroup.mem_map_equiv])
  rw [MonoidHom.map_zpowers, Subgroup.zpowers_le, MulEquiv.coe_toMonoidHom, ← hker',
    MonoidHom.mem_ker]
  refine hfin _ ?_ (by rw [← MonoidHom.map_zpowers]; exact hK.map f' hf')
  by_contra hinf
  obtain ⟨m, hm, p, q, s, hxm⟩ := L.exists_pow_eq hker' (e h)
  let g := f.comp e.symm.toMonoidHom
  have hg : Function.Surjective g := hf.comp e.symm.surjective
  have hgh : g h' = 1 := MonoidHom.mem_ker.1 (hker.symm ▸ h1 : e.symm h' ∈ f.ker)
  have hgx : g (e h) = 1 := by
    simpa [g] using MonoidHom.mem_ker.1 (hker.symm ▸ Subgroup.mem_zpowers h : h ∈ f.ker)
  have hab : Commute (g A) (g B) := by
    have h2 := congrArg g L.conj_eq
    rw [map_mul, map_mul, map_inv, map_mul, map_zpow, hgh, one_zpow, mul_one,
      mul_inv_eq_iff_eq_mul] at h2
    exact h2
  have hrel : g A ^ p * g B ^ q = 1 := by
    have h2 := congrArg g hxm
    rw [map_pow, hgx, one_pow, map_mul, map_mul, map_zpow, map_zpow, map_zpow, hgh, one_zpow,
      mul_one] at h2
    exact h2.symm
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! hpq
    obtain ⟨rfl, rfl⟩ := hpq
    refine hinf (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩)
    rw [← map_pow, hxm, zpow_zero, zpow_zero, one_mul, one_mul, map_zpow,
      MonoidHom.mem_ker.1 (hker'.symm ▸ Subgroup.mem_zpowers h' : h' ∈ f'.ker), one_zpow]
  have hidx : (Subgroup.closure {g A, g B}).index ≠ 0 := by
    have hc : ((Subgroup.closure {f' A, f' B}).comap f').index ≠ 0 := by
      rw [Subgroup.index_comap_of_surjective _ hf']
      exact L.index_ne_zero
    refine fun h0 => hc (Nat.eq_zero_of_zero_dvd (dvd_trans ?_
      (Subgroup.index_map_dvd (f := g) _ hg)))
    rw [← h0]
    refine Subgroup.index_dvd_of_le ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p', q', hpq'⟩ := exists_eq_zpow_mul (L.commute_map hker') hz
    have hk : (A ^ p' * B ^ q')⁻¹ * z ∈ f'.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_zpow, map_zpow, hpq', inv_mul_cancel]
    rw [hker'] at hk
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hk
    rw [eq_inv_mul_iff_mul_eq] at hk
    rw [← hk, map_mul, map_mul, map_zpow, map_zpow, map_zpow, hgh, one_zpow, mul_one]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
      (zpow_mem (Subgroup.subset_closure (by simp)) _)
  obtain ⟨z, hz⟩ := exists_cyclic_finiteIndex hab hidx hpq hrel
  have : (Subgroup.zpowers z).FiniteIndex := ⟨hz⟩
  set C := (Subgroup.zpowers z).normalCore
  have hle : C ≤ Subgroup.zpowers z := Subgroup.normalCore_le _
  have : IsCyclic C :=
    isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  obtain ⟨w, hw⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top (H := C)).1 this
  have hw1 : w = 1 := hQ w (hw.symm ▸ Subgroup.normalCore_normal _)
  have : C.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [← hw, hw1, Subgroup.zpowers_one_eq_bot, Subgroup.index_bot] at this
  exact this Nat.card_eq_zero_of_infinite

/-- **An isomorphism of closed Seifert groups keeps the fibre, or both groups are flat over a
lattice.** -/
theorem isFlat_or_exists_descent (h : IsAdmissible ε g α β) (h' : IsAdmissible ε' g' α' β')
    (φ : SeifertGroup ε g α β b ≃* SeifertGroup ε' g' α' β' b') :
    IsFlat ε g α β b ∧ IsFlat ε' g' α' β' b' ∨
      ∃ (eQ : OrbifoldGroup ε g α ≃* OrbifoldGroup ε' g' α') (s : ℤˣ),
        (∀ x, eQ (toOrbifold ε g α β b x) = toOrbifold ε' g' α' β' b' (φ x)) ∧
          φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) := by
  have := h.infinite
  have := h'.infinite
  suffices IsFlat ε g α β b ∧ IsFlat ε' g' α' β' b' ∨
      (Subgroup.zpowers (PresentedGroup.of none : SeifertGroup ε g α β b)).map φ.toMonoidHom =
        Subgroup.zpowers (PresentedGroup.of none) by
    refine this.imp_right fun hmap => ?_
    obtain ⟨eQ, heQ⟩ := exists_baseEquiv_of_map toOrbifold_surjective ker_toOrbifold
      toOrbifold_surjective ker_toOrbifold φ hmap
    rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom] at hmap
    rcases (Subgroup.zpowers_eq_zpowers_iff h'.not_isOfFinOrder).1 hmap.symm with e | e
    · exact ⟨eQ, 1, heQ, by simpa using e.symm⟩
    · exact ⟨eQ, -1, heQ, by simpa using e.symm⟩
  -- two groups whose cyclic normal subgroups lie in the fibre's
  have hboth : (∀ x : SeifertGroup ε g α β b, (Subgroup.zpowers x).Normal →
      x ∈ Subgroup.zpowers (PresentedGroup.of none)) →
    (∀ x : SeifertGroup ε' g' α' β' b', (Subgroup.zpowers x).Normal →
      x ∈ Subgroup.zpowers (PresentedGroup.of none)) →
    (Subgroup.zpowers (PresentedGroup.of none : SeifertGroup ε g α β b)).map φ.toMonoidHom =
      Subgroup.zpowers (PresentedGroup.of none) := fun hU hU' => by
    refine le_antisymm ?_ ?_
    · rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
      refine hU' _ ?_
      rw [← MonoidHom.map_zpowers]
      exact normal_zpowers_fibre.map _ φ.surjective
    · rw [Subgroup.zpowers_le, Subgroup.mem_map_equiv]
      refine hU _ ?_
      rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
      exact normal_zpowers_fibre.map _ φ.symm.surjective
  rcases h.rigid_or_lattice b with hR | ⟨hB, A, B, N, L, -⟩
  · refine Or.inr ?_
    rcases h'.rigid_or_lattice b' with hR' | ⟨-, A', B', N', L', -⟩
    · exact hboth (fun x => mem_zpowers_of_normal toOrbifold_surjective ker_toOrbifold hR)
        fun x => mem_zpowers_of_normal toOrbifold_surjective ker_toOrbifold hR'
    · exact map_zpowers_of_lattice toOrbifold_surjective ker_toOrbifold hR toOrbifold_surjective
        ker_toOrbifold (fun t => h'.eq_one_of_normal) L' φ
  rcases h'.rigid_or_lattice b' with hR' | ⟨hB', A', B', N', L', -⟩
  · have h1 := map_zpowers_of_lattice toOrbifold_surjective ker_toOrbifold hR'
      toOrbifold_surjective ker_toOrbifold (fun t => h.eq_one_of_normal) L φ.symm
    refine Or.inr ?_
    rw [← h1, Subgroup.map_map]
    simp
  by_cases hN : N = 0
  · subst hN
    by_cases hN' : N' = 0
    · subst hN'
      exact Or.inl ⟨⟨hB, A, B, L⟩, hB', A', B', L'⟩
    · exact ((L'.isEmpty_mulEquiv_flat h'.not_isOfFinOrder hN' L toOrbifold_surjective
        ker_toOrbifold).false φ.symm).elim
  by_cases hN' : N' = 0
  · subst hN'
    exact ((L.isEmpty_mulEquiv_flat h.not_isOfFinOrder hN L' toOrbifold_surjective
      ker_toOrbifold).false φ).elim
  refine Or.inr (hboth (fun x => ?_) fun x => ?_)
  · exact L.mem_zpowers_of_normal toOrbifold_surjective ker_toOrbifold h.not_isOfFinOrder hN
      fun t => h.eq_one_of_normal
  · exact L'.mem_zpowers_of_normal toOrbifold_surjective ker_toOrbifold h'.not_isOfFinOrder hN'
      fun t => h'.eq_one_of_normal

end LowDimensionalTopology.ClosedFibred
