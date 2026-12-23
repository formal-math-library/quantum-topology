/-
The number of the spun disc with holes in a unitary theory.
-/
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold3.GenusBound.BandNorm
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainAnnulus
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainSphere

/-!
# The number of the spun disc with holes

If the space of the two-sphere is one-dimensional, the spun disc with one hole, `S¹ × S²`, has
number `1` up to phase, being two cylinders; cutting at a level between two groups of holes
multiplies the numbers against that of the three-sphere.  So the spun disc with `g` holes, the
double of the handlebody of genus `g`, has number of modulus `s ^ (1 - g)`.

## Main results

* `Manifold3.GenusBound.norm_closedValue_spunDomain`: the modulus `s ^ (1 - g)`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB Manifold Manifold.SpunDomain

noncomputable section

namespace Manifold3.GenusBound

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- The points of the unit sphere. -/
private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- The model of a product of the line and a surface. -/
private abbrev IB := ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 2)
/-- The oriented two-sphere. -/
private abbrev S2o : ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

/-- A diffeomorphism of closed manifolds, the source connected, preserves the modulus of the
number, whether or not it preserves orientation. -/
theorem norm_closedValue_eq_of_diffeomorph (Z : ClosedGluingTheory)
    {M N : ClosedOrientedManifold 3} [PreconnectedSpace M.carrier]
    (φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier) :
    ‖Z.closedValue M‖ = ‖Z.closedValue N‖ := by
  have hd : ∀ x ∈ (univ : Set M.carrier), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x :=
    fun x _ => φ.isLocalDiffeomorph x
  have h := (ClosedGluingTheory.hasRegionNorm_univ (Z := Z) M).map hd
    (Manifold.Orientation.forall_preservesAt_or_forall_neg M.orientation N.orientation (n := ∞)
      (by simp) isPreconnected_univ hd) φ.injective.injOn
  rw [image_univ, show range (φ : M.carrier → N.carrier) = univ from φ.surjective.range_eq] at h
  exact h.unique (ClosedGluingTheory.hasRegionNorm_univ N)

/-- The spun disc has the modulus of the number of the unit three-sphere. -/
theorem norm_closedValue_spunDisc (Z : ClosedGluingTheory) (g : ℕ) :
    ‖Z.closedValue (spunDisc g)‖ = ‖Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 }‖ := by
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  exact (norm_closedValue_eq_of_diffeomorph Z (M :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }) (N := spunDisc g)
    (spunDiscDiffeomorph g).symm).symm

/-- An integer multiple of a full turn shorter than a full turn is zero. -/
theorem eq_zero_of_abs_mul_lt {n : ℤ} (h : |2 * Real.pi * n| < 2 * Real.pi) : n = 0 := by
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h
  have h2 : |(n : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)

/-- **The spun disc with one hole has number `1` up to phase.** -/
theorem norm_closedValue_oneHole (Z : ClosedGluingTheory) (hS2 : finrank ℂ (Z.H S2o) = 1)
    {g : ℕ} (hD : Z.closedValue (spunDisc g) ≠ 0) (i : Fin g) :
    ‖Z.closedValue (isDefining_profileFun g {i}).closedManifold‖ = 1 := by
  obtain ⟨f, hfd, hfo, hfs, hfe⟩ := exists_oneHole_covering i
  set M := (isDefining_profileFun g {i}).closedManifold
  have hc : Continuous f := continuous_iff_continuousAt.2 fun q =>
    (hfd q).contMDiffAt.continuousAt
  have hπ := Real.pi_pos
  have hπ3 := Real.two_le_pi
  have hinj : ∀ a b : ℝ, b - a < 2 * Real.pi → InjOn f (Icc a b ×ˢ univ) := by
    intro a b hab p hp q hq hpq
    obtain ⟨hz, n, hn⟩ := (hfe p q).1 hpq
    have hn0 : n = 0 := eq_zero_of_abs_mul_lt (abs_lt.2
      ⟨by linarith [hp.1.1, hq.1.1, hp.1.2, hq.1.2],
        by linarith [hp.1.1, hq.1.1, hp.1.2, hq.1.2]⟩)
    subst hn0
    simp only [Int.cast_zero, mul_zero, add_zero] at hn
    exact Prod.ext hn.symm hz
  have hmem : ∀ (a b : ℝ) (p : ℝ × S2),
      f p ∈ f '' (Icc a b ×ˢ univ) ↔ ∃ n : ℤ, p.1 + 2 * Real.pi * n ∈ Icc a b := by
    intro a b p
    constructor
    · rintro ⟨q, ⟨hq, -⟩, hqp⟩
      obtain ⟨-, n, hn⟩ := (hfe p q).1 hqp.symm
      exact ⟨n, hn ▸ hq⟩
    · rintro ⟨n, hn⟩
      exact ⟨(p.1 + 2 * Real.pi * n, p.2), ⟨hn, mem_univ _⟩,
        ((hfe p (p.1 + 2 * Real.pi * n, p.2)).2 ⟨rfl, n, rfl⟩).symm⟩
  set P := f '' (Icc 0 Real.pi ×ˢ univ) with hPdef
  set Q := f '' (Icc Real.pi (2 * Real.pi) ×ˢ univ) with hQdef
  have hclosed : ∀ a b : ℝ, IsClosed (f '' (Icc a b ×ˢ univ)) := fun a b =>
    ((isCompact_Icc.prod isCompact_univ).image hc).isClosed
  have hcover : P ∪ Q = univ := eq_univ_of_forall fun y => by
    obtain ⟨p, rfl⟩ := hfs y
    set n := ⌊p.1 / (2 * Real.pi)⌋
    have h1 : 0 ≤ p.1 + 2 * Real.pi * ((-n : ℤ) : ℝ) := by
      have := Int.floor_le (p.1 / (2 * Real.pi))
      rw [le_div_iff₀ Real.two_pi_pos] at this
      push_cast
      linarith
    have h2 : p.1 + 2 * Real.pi * ((-n : ℤ) : ℝ) ≤ 2 * Real.pi := by
      have := Int.lt_floor_add_one (p.1 / (2 * Real.pi))
      rw [div_lt_iff₀ Real.two_pi_pos] at this
      push_cast
      linarith
    rcases le_total (p.1 + 2 * Real.pi * ((-n : ℤ) : ℝ)) Real.pi with h | h
    · exact Or.inl ((hmem _ _ p).2 ⟨_, h1, h⟩)
    · exact Or.inr ((hmem _ _ p).2 ⟨_, h, h2⟩)
  have hs : ∀ (p : ℝ × S2), |p.1| < 1 / 2 → p.1 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun p hp =>
    ⟨(abs_lt.1 hp).1.le, (abs_lt.1 hp).2.le⟩
  obtain ⟨a, b, ha, hb, heq⟩ := exists_hasRegionNorm_two_spheres Z hS2
    (M := M) (P := P) (Q := Q) (fun p => f (1 * p.1 + Real.pi, p.2)) f (δ := 1 / 2) (by norm_num)
    (fun p _ => isLocalDiffeomorphAt_comp_affine (M := M) (L := S2o) one_ne_zero (hfd _))
    (fun p _ => hfd p)
    (fun p _ => (preservesAt_comp_affine (M := M) (L := S2o) (hfd _) (hfo _)).1 one_pos)
    (fun p _ => hfo p)
    (fun p hp q hq hpq => by
      have h := hinj (Real.pi - 1 / 2) (Real.pi + 1 / 2) (by linarith)
        (x₁ := (1 * p.1 + Real.pi, p.2))
        ⟨⟨by linarith [(hs p hp).1], by linarith [(hs p hp).2]⟩, mem_univ _⟩
        (x₂ := (1 * q.1 + Real.pi, q.2))
        ⟨⟨by linarith [(hs q hq).1], by linarith [(hs q hq).2]⟩, mem_univ _⟩ hpq
      exact Prod.ext (by linarith [(Prod.mk.inj h).1]) (Prod.mk.inj h).2)
    (fun p hp q hq hpq => hinj (-(1 / 2)) (1 / 2) (by linarith) ⟨hs p hp, mem_univ _⟩
      ⟨hs q hq, mem_univ _⟩ hpq)
    (fun p q hp hq hpq => by
      obtain ⟨-, n, hn⟩ := (hfe _ _).1 hpq
      simp only at hn
      have hn0 : n = 0 := eq_zero_of_abs_mul_lt (abs_lt.2
        ⟨by linarith [(hs p hp).1, (hs p hp).2, (hs q hq).1, (hs q hq).2],
          by linarith [(hs p hp).1, (hs p hp).2, (hs q hq).1, (hs q hq).2]⟩)
      subst hn0
      simp only [Int.cast_zero, mul_zero, add_zero] at hn
      linarith [(hs p hp).1, (hs p hp).2, (hs q hq).1, (hs q hq).2])
    (hclosed _ _) (hclosed _ _) hcover
    (fun p hp => by
      refine (hmem 0 Real.pi _).trans ?_
      constructor
      · rintro ⟨n, hn⟩
        simp only at hn
        have hn0 : n = 0 := eq_zero_of_abs_mul_lt (abs_lt.2
          ⟨by linarith [(hs p hp).1, (hs p hp).2, hn.1, hn.2],
            by linarith [(hs p hp).1, (hs p hp).2, hn.1, hn.2]⟩)
        subst hn0
        simp only [Int.cast_zero, mul_zero, add_zero] at hn
        linarith [hn.2]
      · intro h
        refine ⟨0, ?_⟩
        simp only [Int.cast_zero, mul_zero, add_zero]
        exact ⟨by linarith [(hs p hp).1], by linarith⟩)
    (fun p hp => by
      refine (hmem Real.pi (2 * Real.pi) _).trans ?_
      constructor
      · rintro ⟨n, hn⟩
        simp only at hn
        have hn0 : n = 0 := eq_zero_of_abs_mul_lt (abs_lt.2
          ⟨by linarith [(hs p hp).1, (hs p hp).2, hn.1, hn.2],
            by linarith [(hs p hp).1, (hs p hp).2, hn.1, hn.2]⟩)
        subst hn0
        simp only [Int.cast_zero, mul_zero, add_zero] at hn
        linarith [hn.1]
      · intro h
        refine ⟨0, ?_⟩
        simp only [Int.cast_zero, mul_zero, add_zero]
        exact ⟨by linarith, by linarith [(hs p hp).2]⟩)
    (fun p hp => by
      refine (hmem 0 Real.pi _).trans ?_
      constructor
      · rintro ⟨n, hn⟩
        have hn0 : n = 0 := eq_zero_of_abs_mul_lt (abs_lt.2
          ⟨by linarith [(hs p hp).1, (hs p hp).2, hn.1, hn.2],
            by linarith [(hs p hp).1, (hs p hp).2, hn.1, hn.2]⟩)
        subst hn0
        simp only [Int.cast_zero, mul_zero, add_zero] at hn
        linarith [hn.1]
      · intro h
        refine ⟨0, ?_⟩
        simp only [Int.cast_zero, mul_zero, add_zero]
        exact ⟨h, by linarith [(hs p hp).2]⟩)
    (fun p hp => by
      refine (hmem Real.pi (2 * Real.pi) _).trans ?_
      constructor
      · rintro ⟨n, hn⟩
        by_contra hcon
        have hn0 : n = 0 := eq_zero_of_abs_mul_lt (abs_lt.2
          ⟨by linarith [(hs p hp).1, (hs p hp).2, hn.1, hn.2],
            by linarith [(hs p hp).1, (hs p hp).2, hn.1, hn.2]⟩)
        subst hn0
        simp only [Int.cast_zero, mul_zero, add_zero] at hn
        linarith [hn.1, (hs p hp).2]
      · intro h
        refine ⟨1, ?_⟩
        simp only [Int.cast_one, mul_one]
        exact ⟨by linarith [(hs p hp).1], by linarith⟩)
    (by
      rintro _ ⟨⟨p, ⟨hp, -⟩, rfl⟩, hpQ⟩
      obtain ⟨n, hn⟩ := (hmem _ _ p).1 hpQ
      rcases eq_or_lt_of_le hp.1 with h | h
      · exact Or.inr ⟨p, h.symm, rfl⟩
      · have hn0 : n = 0 := eq_zero_of_abs_mul_lt (abs_lt.2
          ⟨by linarith [hn.1, hn.2, hp.2], by linarith [hn.1, hn.2, hp.2]⟩)
        subst hn0
        simp only [Int.cast_zero, mul_zero, add_zero] at hn
        refine Or.inl ⟨(0, p.2), rfl, ?_⟩
        change f (1 * 0 + Real.pi, p.2) = f p
        rw [mul_zero, zero_add, show Real.pi = p.1 from le_antisymm hn.1 hp.2])
  have hcyl : ∀ u v : ℝ, u < v → v - u < 2 * Real.pi →
      Z.HasRegionNorm M (f '' (Icc u v ×ˢ univ)) 1 := fun u v huv hlt =>
    hasRegionNorm_cylinder (M := M) Z hS2 hD huv f (fun p _ => hfd p) (fun p _ => hfo p)
      (hinj u v hlt)
  rw [heq, ha.unique (hcyl 0 Real.pi hπ (by linarith)),
    hb.unique (hcyl Real.pi (2 * Real.pi) (by linarith) (by linarith)), one_mul]

/-- The two sides of a level between two holes. -/
theorem exists_hasRegionNorm_cut (Z : ClosedGluingTheory) (hS2 : finrank ℂ (Z.H S2o) = 1)
    {g k : ℕ} (hk : 0 < k) (hkg : k < g) (S : Finset (Fin g)) :
    ∃ a b : ℝ,
      Z.HasRegionNorm (isDefining_profileFun g S).closedManifold
        {w | ((isDefining_profileFun g S).val w).1 0 ≤ cut g k} a ∧
      Z.HasRegionNorm (isDefining_profileFun g S).closedManifold
        {w | cut g k ≤ ((isDefining_profileFun g S).val w).1 0} b ∧
      ‖Z.closedValue (isDefining_profileFun g S).closedManifold‖ = a * b := by
  set h := isDefining_profileFun g S
  set δ := 1 / (3 * (g : ℝ)) with hδdef
  set c := cut g k with hcdef
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (hk.trans hkg)
  have hδ : 0 < δ := by positivity
  have hband : Icc (c - δ) (c + δ) ⊆ Ioo (-1 : ℝ) 1 := by
    have h1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    have h2 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hkg
    have e1 : c - δ = -1 + (6 * k - 1) / (3 * g) := by
      rw [hcdef, hδdef, cut]
      field_simp
      ring
    have e2 : c + δ = 1 - (6 * (g - k) - 1) / (3 * g) := by
      rw [hcdef, hδdef, cut]
      field_simp
      ring
    have p1 : 0 < (6 * (k : ℝ) - 1) / (3 * g) := div_pos (by linarith) (by positivity)
    have p2 : 0 < (6 * ((g : ℝ) - k) - 1) / (3 * g) := div_pos (by linarith) (by positivity)
    exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨β, hsrc, htgt, hval, hor⟩ := exists_slabChart S hband fun p hp =>
    profileFun_nonpos_congr fun i _ => (hole_pos_of_abs_sub_cut hp).le
  have hsl : ∀ p : ℝ × S2, |p.1| < δ → (1 * p.1 + c, p.2) ∈ β.source := fun p hp => by
    rw [hsrc]
    exact ⟨⟨by linarith [(abs_lt.1 hp).1], by linarith [(abs_lt.1 hp).2]⟩, mem_univ _⟩
  have hd : ∀ p : ℝ × S2, |p.1| < δ →
      IsLocalDiffeomorphAt IB (𝓡 3) ∞ β (1 * p.1 + c, p.2) := fun p hp =>
    ⟨β, hsl p hp, eqOn_refl _ _⟩
  have hx : ∀ p : ℝ × S2, |p.1| < δ → (h.val (β (1 * p.1 + c, p.2))).1 0 = p.1 + c :=
    fun p hp => (hval _ (hsl p hp)).trans (by ring)
  have hX := continuous_fstCoord h
  exact exists_hasRegionNorm_sphere Z hS2 (M := h.closedManifold)
    (fun p => β (1 * p.1 + c, p.2)) hδ
    (fun p hp => isLocalDiffeomorphAt_comp_affine (M := h.closedManifold) (L := S2o) one_ne_zero
      (hd p hp))
    (fun p hp q hq hpq => by
      have e := β.toPartialEquiv.injOn (hsl p hp) (hsl q hq) hpq
      exact Prod.ext (by linarith [(Prod.mk.inj e).1]) (Prod.mk.inj e).2)
    (fun p hp => (preservesAt_comp_affine (M := h.closedManifold) (L := S2o) (hd p hp)
      (hor _ (hsl p hp))).1 one_pos)
    (isClosed_le hX continuous_const) (isClosed_le continuous_const hX)
    (eq_univ_of_forall fun w => le_total _ c)
    (fun p hp => by
      change (h.val _).1 0 ≤ c ↔ p.1 ≤ 0
      rw [hx p hp]
      exact add_le_iff_nonpos_left)
    (fun p hp => by
      change c ≤ (h.val _).1 0 ↔ 0 ≤ p.1
      rw [hx p hp]
      exact le_add_iff_nonneg_left c)
    fun w hw => by
      have hwc : (h.val w).1 0 = c := le_antisymm hw.1 hw.2
      have hwt : w ∈ β.target := by
        rw [htgt]
        change |(h.val w).1 0 - c| < δ
        rw [hwc, sub_self, abs_zero]
        exact hδ
      have hq := β.toPartialEquiv.map_target hwt
      have hqw : β (β.toPartialEquiv.symm w) = w := β.toPartialEquiv.right_inv hwt
      have hq1 : (β.toPartialEquiv.symm w).1 = c := by
        rw [← hval _ hq, hqw, hwc]
      refine ⟨(0, (β.toPartialEquiv.symm w).2), rfl, ?_⟩
      change β (1 * 0 + c, _) = w
      rw [mul_zero, zero_add, ← hq1]
      exact hqw

/-- Two profiles which agree over an open half plane have sides of the same norm there. -/
theorem hasRegionNorm_of_agree (Z : ClosedGluingTheory) {g : ℕ} (S T : Finset (Fin g))
    (I J : Set ℝ) (hJ : IsOpen J) (hIJ : I ⊆ J)
    (hagree : ∀ p : E2, p 0 ∈ J → (profileFun g S p ≤ 0 ↔ profileFun g T p ≤ 0)) {r : ℝ}
    (h : Z.HasRegionNorm (isDefining_profileFun g S).closedManifold
      {w | ((isDefining_profileFun g S).val w).1 0 ∈ I} r) :
    Z.HasRegionNorm (isDefining_profileFun g T).closedManifold
      {w | ((isDefining_profileFun g T).val w).1 0 ∈ I} r := by
  obtain ⟨Ψ, s, hsrc, htgt, -, -, hval, hor⟩ := exists_partialDiffeomorph_profile S T
    (U := {p : E2 | p 0 ∈ J})
    (hJ.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) hagree
  have hx : ∀ w ∈ Ψ.source, ((isDefining_profileFun g T).val (Ψ w)).1 0 =
      ((isDefining_profileFun g S).val w).1 0 := fun w hw => by
    rw [hval w hw]
    rfl
  have hin : ∀ w ∈ {w : (isDefining_profileFun g S).Carrier |
      ((isDefining_profileFun g S).val w).1 0 ∈ I}, w ∈ Ψ.source := fun w hw => by
    rw [hsrc]
    exact hIJ hw
  have himg : Ψ '' {w : (isDefining_profileFun g S).Carrier |
      ((isDefining_profileFun g S).val w).1 0 ∈ I} =
      {w : (isDefining_profileFun g T).Carrier |
        ((isDefining_profileFun g T).val w).1 0 ∈ I} := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨w, hw, rfl⟩
      change _ ∈ I
      rw [hx w (hin w hw)]
      exact hw
    · have hy' : y ∈ Ψ.target := by
        rw [htgt]
        exact hIJ hy
      refine ⟨Ψ.toPartialEquiv.symm y, ?_, Ψ.toPartialEquiv.right_inv hy'⟩
      change _ ∈ I
      rw [← hx _ (Ψ.toPartialEquiv.map_target hy'),
        show Ψ (Ψ.toPartialEquiv.symm y) = y from Ψ.toPartialEquiv.right_inv hy']
      exact hy
  refine himg ▸ ?_
  exact h.map (fun w hw => ⟨Ψ, hin w hw, eqOn_refl _ _⟩)
    (Or.inl fun w hw => hor w (hin w hw))
    fun w hw w' hw' e => Ψ.toPartialEquiv.injOn (hin w hw) (hin w' hw') e

/-- **Cutting between two groups of holes.** -/
theorem norm_closedValue_union (Z : ClosedGluingTheory) (hS2 : finrank ℂ (Z.H S2o) = 1)
    {g k : ℕ} (hk : 0 < k) (hkg : k < g) (S₁ S₂ : Finset (Fin g))
    (h₁ : ∀ i ∈ S₁, (i : ℕ) < k) (h₂ : ∀ i ∈ S₂, k ≤ (i : ℕ)) :
    ‖Z.closedValue (isDefining_profileFun g (S₁ ∪ S₂)).closedManifold‖ *
        ‖Z.closedValue (spunDisc g)‖ =
      ‖Z.closedValue (isDefining_profileFun g S₁).closedManifold‖ *
        ‖Z.closedValue (isDefining_profileFun g S₂).closedManifold‖ := by
  obtain ⟨a, b, ha, hb, e⟩ := exists_hasRegionNorm_cut Z hS2 hk hkg (S₁ ∪ S₂)
  obtain ⟨a₁, b₁, ha₁, hb₁, e₁⟩ := exists_hasRegionNorm_cut Z hS2 hk hkg S₁
  obtain ⟨a₂, b₂, ha₂, hb₂, e₂⟩ := exists_hasRegionNorm_cut Z hS2 hk hkg S₂
  obtain ⟨a₀, b₀, ha₀, hb₀, e₀⟩ := exists_hasRegionNorm_cut Z hS2 hk hkg ∅
  have hL : ∀ (S T : Finset (Fin g)), (∀ i : Fin g, (i : ℕ) < k → (i ∈ S ↔ i ∈ T)) →
      ∀ r, Z.HasRegionNorm (isDefining_profileFun g S).closedManifold
          {w | ((isDefining_profileFun g S).val w).1 0 ≤ cut g k} r →
        Z.HasRegionNorm (isDefining_profileFun g T).closedManifold
          {w | ((isDefining_profileFun g T).val w).1 0 ≤ cut g k} r := fun S T hST r hr =>
    hasRegionNorm_of_agree Z S T (Iic (cut g k)) (Iio (cut g k + 1 / (3 * (g : ℝ)))) isOpen_Iio
      (fun x (hx : x ≤ cut g k) => lt_of_le_of_lt hx (lt_add_of_pos_right _ (by
        have : (0 : ℝ) < g := Nat.cast_pos.2 (hk.trans hkg)
        positivity)))
      (fun p hp => profileFun_nonpos_congr fun i hi =>
        (hole_pos_of_right (le_of_not_gt fun hlt => hi (hST i hlt)) hp).le) hr
  have hR : ∀ (S T : Finset (Fin g)), (∀ i : Fin g, k ≤ (i : ℕ) → (i ∈ S ↔ i ∈ T)) →
      ∀ r, Z.HasRegionNorm (isDefining_profileFun g S).closedManifold
          {w | cut g k ≤ ((isDefining_profileFun g S).val w).1 0} r →
        Z.HasRegionNorm (isDefining_profileFun g T).closedManifold
          {w | cut g k ≤ ((isDefining_profileFun g T).val w).1 0} r := fun S T hST r hr =>
    hasRegionNorm_of_agree Z S T (Ici (cut g k)) (Ioi (cut g k - 1 / (3 * (g : ℝ)))) isOpen_Ioi
      (fun x (hx : cut g k ≤ x) => lt_of_lt_of_le (sub_lt_self _ (by
        have : (0 : ℝ) < g := Nat.cast_pos.2 (hk.trans hkg)
        positivity)) hx)
      (fun p hp => profileFun_nonpos_congr fun i hi =>
        (hole_pos_of_left (lt_of_not_ge fun hle => hi (hST i hle)) hp).le) hr
  have ea : a = a₁ := (hL _ S₁ (fun i hi => by
    simp only [Finset.mem_union]
    exact or_iff_left fun h => (h₂ i h).not_gt hi) a ha).unique ha₁
  have eb : b = b₂ := (hR _ S₂ (fun i hi => by
    simp only [Finset.mem_union]
    exact or_iff_right fun h => (h₁ i h).not_ge hi) b hb).unique hb₂
  have ea₂ : a₂ = a₀ := (hL _ ∅ (fun i hi => by
    simp only [Finset.notMem_empty, iff_false]
    exact fun h => (h₂ i h).not_gt hi) a₂ ha₂).unique ha₀
  have eb₁ : b₁ = b₀ := (hR _ ∅ (fun i hi => by
    simp only [Finset.notMem_empty, iff_false]
    exact fun h => (h₁ i h).not_ge hi) b₁ hb₁).unique hb₀
  rw [e, e₁, e₂, show ‖Z.closedValue (spunDisc g)‖ = a₀ * b₀ from e₀, ea, eb, ea₂, eb₁]
  ring

/-- **The number of the double of the handlebody.**  The spun disc with `g` holes has number of
modulus `s ^ (1 - g)`, `s ≠ 0` being that of the three-sphere. -/
theorem norm_closedValue_spunDomain (Z : ClosedGluingTheory) (hS2 : finrank ℂ (Z.H S2o) = 1)
    {s : ℝ} (hs : 0 < s)
    (hS3 : ‖Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 }‖ = s) (g : ℕ) :
    ‖Z.closedValue (isDefining_profileFun g Finset.univ).closedManifold‖ =
      s ^ (1 - (g : ℤ)) := by
  have hD : ‖Z.closedValue (spunDisc g)‖ = s := (norm_closedValue_spunDisc Z g).trans hS3
  have hD0 : Z.closedValue (spunDisc g) ≠ 0 := norm_ne_zero_iff.1 (hD.trans_ne hs.ne')
  have key : ∀ k : ℕ, k ≤ g →
      ‖Z.closedValue (isDefining_profileFun g
        (Finset.univ.filter fun i : Fin g => (i : ℕ) < k)).closedManifold‖ =
        s ^ (1 - (k : ℤ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have he : (Finset.univ.filter fun i : Fin g => (i : ℕ) < 0) = ∅ := by simp
      rw [he, Nat.cast_zero, sub_zero, zpow_one]
      exact hD
    | succ k ih =>
      intro hk
      have hins : (Finset.univ.filter fun i : Fin g => (i : ℕ) < k + 1) =
          (Finset.univ.filter fun i : Fin g => (i : ℕ) < k) ∪ {⟨k, hk⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hins]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have he : (Finset.univ.filter fun i : Fin g => (i : ℕ) < 0) = ∅ := by simp
        rw [he, Finset.empty_union, norm_closedValue_oneHole Z hS2 hD0, zero_add, Nat.cast_one,
          sub_self, zpow_zero]
      · have h := norm_closedValue_union Z hS2 hkpos hk
          (Finset.univ.filter fun i : Fin g => (i : ℕ) < k) {⟨k, hk⟩}
          (fun i hi => (Finset.mem_filter.1 hi).2)
          (fun i hi => le_of_eq (congrArg Fin.val (Finset.mem_singleton.1 hi)).symm)
        rw [hD, norm_closedValue_oneHole Z hS2 hD0, mul_one, ih (Nat.le_of_succ_le hk)] at h
        refine mul_right_cancel₀ hs.ne' (h.trans ?_)
        rw [← zpow_add_one₀ hs.ne']
        congr 1
        push_cast
        ring
  have h := key g le_rfl
  rwa [Finset.filter_true_of_mem fun i _ => i.isLt] at h

end Manifold3.GenusBound
