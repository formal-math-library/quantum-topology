/-
The torsion of an infinite orbifold group.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.ConeBijection
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldComplex
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The torsion of an infinite orbifold group

An element of prime order `p` moves the vertices and edges of the complex of an infinite orbifold
group freely, and the complex is exact, so over `ZMod p` the element keeps exactly one face, which
is then the coset of a cone: none kept would make the identity a norm, and two kept would give a
kept cycle that is no norm. Hence every element of finite order other than the identity keeps
exactly one coset of a cone. It is conjugate to a power of that cone and of no other, and it
generates no normal subgroup.

## Main results

* `IsOrbifoldSystem.existsUnique_fixed`: one coset of a cone is kept.
* `IsOrbifoldSystem.isConeTorsion`: the torsion of the group.
* `IsOrbifoldSystem.eq_one_of_normal_zpowers`: no finite cyclic normal subgroup.
-/

open Finset

namespace NormalSurfaces.SeifertClass

universe u

variable {Q : Type u} [Group Q] {n r : ℕ} {k : Type*} [CommRing k] {gen : Fin n → Q}
  {cone : Fin r → Fin n} {L : List (Fin n × Bool)}

/-- The boundary of edges commutes with the norm. -/
theorem edgeBoundary_orbitNorm (g : Q) (y : Edge Q n →₀ k) :
    edgeBoundary k gen (orbitNorm k g y) = orbitNorm k g (edgeBoundary k gen y) := by
  simp only [orbitNorm_apply, map_sum, permute_edgeBoundary]

/-- The boundary of faces commutes with the norm. -/
theorem IsOrbifoldSystem.faceBoundary_orbitNorm (h : IsOrbifoldSystem gen cone L) (g : Q)
    (c : Face gen cone →₀ k) :
    faceBoundary k gen cone L (orbitNorm k g c) =
      orbitNorm k g (faceBoundary k gen cone L c) := by
  simp only [orbitNorm_apply, map_sum, h.permute_faceBoundary]

/-- The sum of the coefficients. -/
noncomputable def augmentation (k : Type*) [CommRing k] (X : Type*) : (X →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k fun _ => 1

/-- A boundary of edges has sum zero. -/
theorem augmentation_edgeBoundary (y : Edge Q n →₀ k) :
    augmentation k Q (edgeBoundary k gen y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single e a =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, edgeBoundary_single]
    simp [augmentation]

/-- A combination of sum zero bounds. -/
theorem IsOrbifoldSystem.exists_edgeBoundary_of_augmentation (h : IsOrbifoldSystem gen cone L)
    {z : Q →₀ k}
    (hz : augmentation k Q z = 0) : ∃ y, edgeBoundary k gen y = z :=
  h.exists_edgeBoundary_eq k (by
    simpa [augmentation, Finsupp.linearCombination_apply] using hz)

/-- The action keeps the sum of the coefficients. -/
theorem augmentation_permute (g : Q) (z : Q →₀ k) :
    augmentation k Q (permute k g z) = augmentation k Q z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single q a =>
    rw [permute_single]
    simp [augmentation]

variable {g : Q}

/-- A norm has sum zero modulo the order. -/
theorem augmentation_orbitNorm (t : Q →₀ ZMod (orderOf g)) :
    augmentation _ Q (orbitNorm (ZMod (orderOf g)) g t) = 0 := by
  rw [orbitNorm_apply, map_sum, sum_congr rfl fun i _ => augmentation_permute _ _, sum_const,
    card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- An element of prime order moves the vertices freely. -/
theorem smul_vertex_ne (hg : (orderOf g).Prime) (q : Q) : g • q ≠ q := fun e => by
  have : g = 1 := mul_eq_right.1 (show g * q = q from e)
  rw [this, orderOf_one] at hg
  exact Nat.not_prime_one hg

/-- An element of prime order moves the edges freely. -/
theorem smul_edge_ne (hg : (orderOf g).Prime) (e : Edge Q n) : g • e ≠ e := by
  obtain ⟨j, q⟩ := e
  intro he
  refine smul_vertex_ne hg q ?_
  simpa [Sigma.smul_mk] using he

section Prime

variable [Infinite Q] (h : IsOrbifoldSystem gen cone L) (hg : (orderOf g).Prime)
include h

/-- **A kept combination of faces whose chain lifts to sum zero vanishes at kept faces.** -/
theorem IsOrbifoldSystem.apply_eq_zero_of_fixed {c : Face gen cone →₀ ZMod (orderOf g)}
    {y : Edge Q n →₀ ZMod (orderOf g)} {z : Q →₀ ZMod (orderOf g)}
    (hc : faceBoundary _ gen cone L c = orbitNorm _ g y)
    (hy : edgeBoundary _ gen y = permute _ g z - z) (hz : augmentation _ Q z = 0)
    {F : Face gen cone} (hF : g • F = F) : c F = 0 := by
  obtain ⟨w, rfl⟩ := h.exists_edgeBoundary_of_augmentation hz
  rw [permute_edgeBoundary, ← map_sub, ← sub_eq_zero, ← map_sub] at hy
  obtain ⟨c', hc'⟩ := h.exists_faceBoundary_eq hy
  have : c = orbitNorm _ g c' := h.faceBoundary_injective (by
    rw [h.faceBoundary_orbitNorm, hc', map_sub, orbitNorm_permute_sub, sub_zero, hc])
  rw [this, orbitNorm_apply_fixed hF, ZMod.natCast_self, zero_mul]

include hg

omit [Infinite Q] in
/-- A kept combination of faces has a chain lifting as wanted. -/
theorem IsOrbifoldSystem.exists_lift {c : Face gen cone →₀ ZMod (orderOf g)}
    (hc : permute _ g c = c) : ∃ y z, faceBoundary _ gen cone L c = orbitNorm _ g y ∧
      edgeBoundary _ gen y = permute _ g z - z := by
  obtain ⟨y, hy⟩ := exists_orbitNorm_eq hg (smul_edge_ne hg)
    (f := faceBoundary (ZMod (orderOf g)) gen cone L c) (by rw [h.permute_faceBoundary, hc])
  obtain ⟨z, hz⟩ := exists_permute_sub_eq hg (smul_vertex_ne hg)
    (f := edgeBoundary (ZMod (orderOf g)) gen y)
    (by rw [← edgeBoundary_orbitNorm, hy, h.edgeBoundary_faceBoundary])
  exact ⟨y, z, hy.symm, hz.symm⟩

/-- Some face is kept. -/
theorem IsOrbifoldSystem.exists_fixed_face : ∃ F : Face gen cone, g • F = F := by
  by_contra hnone
  push Not at hnone
  have : Fact (1 < orderOf g) := ⟨hg.one_lt⟩
  let e : Q →₀ ZMod (orderOf g) := Finsupp.single 1 1
  obtain ⟨y, hy⟩ := h.exists_edgeBoundary_of_augmentation (z := permute _ g e - e)
    (by rw [map_sub, augmentation_permute, sub_self])
  obtain ⟨c, hc⟩ := h.exists_faceBoundary_eq (y := orbitNorm _ g y)
    (by rw [edgeBoundary_orbitNorm, hy, orbitNorm_permute_sub])
  obtain ⟨c', rfl⟩ := exists_orbitNorm_eq hg hnone (f := c) (h.faceBoundary_injective (by
    rw [← h.permute_faceBoundary, hc, permute_orbitNorm]))
  obtain ⟨w, hw⟩ := exists_permute_sub_eq hg (smul_edge_ne hg)
    (f := y - faceBoundary _ gen cone L c')
    (by rw [map_sub, ← h.faceBoundary_orbitNorm, hc, sub_self])
  have hkept : permute _ g (e - edgeBoundary _ gen w) = e - edgeBoundary _ gen w := by
    have := congrArg (edgeBoundary (ZMod (orderOf g)) gen) hw
    rw [map_sub, map_sub, ← permute_edgeBoundary, h.edgeBoundary_faceBoundary, sub_zero, hy]
      at this
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← this]
  obtain ⟨t, ht⟩ := exists_orbitNorm_eq hg (smul_vertex_ne hg) hkept
  have := congrArg (augmentation _ Q) ht
  rw [augmentation_orbitNorm, map_sub, augmentation_edgeBoundary, sub_zero] at this
  exact zero_ne_one (this.trans (by simp [e, augmentation]))

/-- No two faces are kept. -/
theorem IsOrbifoldSystem.fixed_face_unique {F₁ F₂ : Face gen cone} (h₁ : g • F₁ = F₁)
    (h₂ : g • F₂ = F₂) : F₁ = F₂ := by
  by_contra hne
  have : Fact (1 < orderOf g) := ⟨hg.one_lt⟩
  let c₁ : Face gen cone →₀ ZMod (orderOf g) := Finsupp.single F₁ 1
  let c₂ : Face gen cone →₀ ZMod (orderOf g) := Finsupp.single F₂ 1
  obtain ⟨y₁, z₁, hc₁, hy₁⟩ := h.exists_lift hg (c := c₁) (by simp [c₁, permute_single, h₁])
  obtain ⟨y₂, z₂, hc₂, hy₂⟩ := h.exists_lift hg (c := c₂) (by simp [c₂, permute_single, h₂])
  set a₁ := augmentation _ Q z₁ with ha₁
  set a₂ := augmentation _ Q z₂ with ha₂
  have h0 := h.apply_eq_zero_of_fixed (c := a₂ • c₁ - a₁ • c₂) (y := a₂ • y₁ - a₁ • y₂)
    (z := a₂ • z₁ - a₁ • z₂) (by simp [map_sub, map_smul, hc₁, hc₂])
    (by simp [map_sub, map_smul, hy₁, hy₂, smul_sub]; abel)
    (by rw [map_sub, map_smul, map_smul, ← ha₁, ← ha₂, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]) h₂
  have hzero : a₁ = 0 := by simpa [c₁, c₂, Finsupp.single_apply, hne] using h0
  have h1 := h.apply_eq_zero_of_fixed hc₁ hy₁ hzero h₁
  rw [Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

end Prime

/-- **An element of finite order keeps exactly one coset of a cone.** -/
theorem IsOrbifoldSystem.existsUnique_fixed [Infinite Q] (h : IsOrbifoldSystem gen cone L)
    (hfin : IsOfFinOrder g) (hne : g ≠ 1) :
    ∃! F : Σ i, Q ⧸ Subgroup.zpowers (gen (cone i)), g • F = F := by
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hne)
  set s := g ^ (orderOf g / p) with hs
  have hord : orderOf s = p := orderOf_pow_orderOf_div hfin.orderOf_pos.ne' hdvd
  have hprime : (orderOf s).Prime := hord ▸ hp
  have hstab : ∀ F : Face gen cone, g • F = F → s • F = F := fun F hF =>
    MulAction.mem_stabilizer_iff.1 (Subgroup.pow_mem _ (MulAction.mem_stabilizer_iff.2 hF) _)
  obtain ⟨F, hF⟩ := h.exists_fixed_face hprime
  have hgF : g • F = F := h.fixed_face_unique hprime (by
    rw [← mul_smul, show s * g = g * s from ((Commute.refl g).pow_left _).eq, mul_smul, hF]) hF
  rcases F with q | F
  · exact absurd (Sum.inl.inj hF) (smul_vertex_ne hprime q)
  · refine ⟨F, Sum.inr.inj hgF, fun F' hF' => Sum.inr.inj
      (h.fixed_face_unique hprime (hstab _ (congrArg Sum.inr hF')) hF)⟩

/-- A coset is kept by the conjugates of the powers of its cone. -/
theorem smul_coset_eq_iff (i : Fin r) (q : Q) :
    g • (⟨i, q⟩ : Σ i, Q ⧸ Subgroup.zpowers (gen (cone i))) = ⟨i, q⟩ ↔
      q⁻¹ * g * q ∈ Subgroup.zpowers (gen (cone i)) := by
  rw [Sigma.smul_mk, Sigma.mk.inj_iff]
  simp only [heq_eq_eq, true_and]
  rw [eq_comm, MulAction.Quotient.smul_coe, QuotientGroup.eq, smul_eq_mul, mul_assoc]

/-- **The torsion of an infinite orbifold group.** -/
theorem IsOrbifoldSystem.isConeTorsion [Infinite Q] (h : IsOrbifoldSystem gen cone L)
    {α : Fin r → ℕ} (hα : ∀ i, orderOf (gen (cone i)) = α i) (htwo : ∀ i, 2 ≤ α i) :
    IsConeTorsion (gen ∘ cone) α where
  two_le := htwo
  orderOf_eq := hα
  exists_conj x hx hx1 := by
    obtain ⟨⟨i, F⟩, hF, -⟩ := h.existsUnique_fixed hx hx1
    induction F using QuotientGroup.induction_on with
    | H q =>
      obtain ⟨m, hm⟩ := (smul_coset_eq_iff i q).1 hF
      refine ⟨i, q, m, ?_⟩
      simp only [Function.comp_apply] at hm ⊢
      rw [hm]
      group
  eq_of_conj i j q a b e hne := by
    simp only [Function.comp_apply] at e hne
    have hfin : IsOfFinOrder (gen (cone j) ^ b) := (h.isOfFinOrder j).zpow
    obtain ⟨F, -, huniq⟩ := h.existsUnique_fixed hfin hne
    have hj := huniq ⟨j, (1 : Q)⟩ ((smul_coset_eq_iff j 1).2 (by
      simp))
    have hi := huniq ⟨i, q⟩ ((smul_coset_eq_iff i q).2 (by
      rw [← e]
      simp [mul_assoc]))
    exact congrArg Sigma.fst (hi.trans hj.symm)

/-- **No element of finite order generates a normal subgroup.** -/
theorem IsOrbifoldSystem.eq_one_of_normal_zpowers [Infinite Q] (h : IsOrbifoldSystem gen cone L)
    (hfin : IsOfFinOrder g) (hnormal : (Subgroup.zpowers g).Normal) : g = 1 := by
  by_contra hne
  obtain ⟨⟨i, F⟩, hF, huniq⟩ := h.existsUnique_fixed hfin hne
  induction F using QuotientGroup.induction_on with
  | H q =>
    have hall : ∀ x : Q, q⁻¹ * x * q ∈ Subgroup.zpowers (gen (cone i)) := fun x => by
      refine (smul_coset_eq_iff i q).1 (huniq _ ?_)
      have hmem : x⁻¹ * g * x⁻¹⁻¹ ∈ MulAction.stabilizer Q
          (⟨i, q⟩ : Σ i, Q ⧸ Subgroup.zpowers (gen (cone i))) := by
        refine Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hF) ?_
        exact hnormal.conj_mem g (Subgroup.mem_zpowers g) x⁻¹
      have := MulAction.mem_stabilizer_iff.1 hmem
      rwa [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at this
    have htop : Subgroup.zpowers (gen (cone i)) = ⊤ := by
      refine (Subgroup.eq_top_iff' _).2 fun x => ?_
      simpa [mul_assoc] using hall (q * x * q⁻¹)
    have : Finite (Subgroup.zpowers (gen (cone i))) := (h.isOfFinOrder i).finite_zpowers.to_subtype
    have : Finite Q := Finite.of_surjective (Subtype.val : Subgroup.zpowers (gen (cone i)) → Q)
      fun x => ⟨⟨x, htop ▸ Subgroup.mem_top x⟩, rfl⟩
    exact not_finite Q

end NormalSurfaces.SeifertClass
