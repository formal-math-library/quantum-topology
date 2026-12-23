import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Canon.Other.Proofs.Manifold.MappingTorus

/-!
# The cyclic cover of the mapping torus of a periodic map

If the `L`-th power of a diffeomorphism of a surface is the identity, the projection of a mapping
torus of it factors through the product of the surface with the circle of length `L`, and the
second map is a covering of degree `L`.

## Main results

* `Canon.isLocalDiffeomorph_circleWinding`;
* `Canon.IsMappingTorusProjection.exists_cyclicCover`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- Winding the line round the circle of length `L` is a local diffeomorphism of the products with
a surface. -/
theorem isLocalDiffeomorph_circleWinding {S : ClosedOrientedManifold 2} {L : ℕ} (hL : 0 < L) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞
      (fun z : S.carrier × ℝ => (z.1, Circle.exp (2 * Real.pi * z.2 / L))) := by
  rintro ⟨x, t⟩
  have hc : (2 * Real.pi / L : ℝ) ≠ 0 := by positivity
  have hs : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (Circle.exp ∘ fun s : ℝ => 2 * Real.pi / L * s) t :=
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 _ hc) : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isLocalDiffeomorph
      t).comp (K := 𝓡 1) (P := Circle) (TQFT.isLocalDiffeomorph_circleExp _)
  refine (((Diffeomorph.refl (𝓡 2) S.carrier ∞).isLocalDiffeomorph x).prodMap
    hs).congr_of_eventuallyEq (.of_forall fun z => ?_)
  exact Prod.ext rfl (congrArg Circle.exp (by ring))

/-- A mapping torus of a map whose `L`-th power is the identity is covered `L` times by the
product of the surface with the circle. -/
theorem IsMappingTorusProjection.exists_cyclicCover {S : ClosedOrientedManifold 2}
    {M : ClosedOrientedManifold 3} {f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier}
    {π : S.carrier × ℝ → M.carrier} (hπ : IsMappingTorusProjection f π) {L : ℕ} (hL : 0 < L)
    (hfL : (f.toEquiv : Equiv.Perm S.carrier) ^ L = 1) :
    ∃ (p : S.carrier × Circle → M.carrier)
      (o' : ManifoldOrientation ((𝓡 2).prod (𝓡 1)) (S.carrier × Circle)),
      ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ p ∧ IsOrientationPreserving o' M.orientation p ∧
      (∀ q, ∃ W ∈ 𝓝 q, InjOn p W) ∧
      (∀ y, ∃ F : Finset (S.carrier × Circle), F.card = L ∧ ∀ q, p q = y ↔ q ∈ F) ∧
      ∀ x t, p (x, Circle.exp (2 * Real.pi * t / L)) = π (x, t) := by
  classical
  obtain ⟨hsurj, hloc, -, hrel⟩ := hπ
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hπ0 : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hper : ∀ k : ℤ, (f.toEquiv : Equiv.Perm S.carrier) ^ ((L : ℤ) * k) = 1 := fun k => by
    rw [zpow_mul, zpow_natCast, hfL, one_zpow]
  set p : S.carrier × Circle → M.carrier :=
    fun z => π (z.1, L / (2 * Real.pi) * Complex.arg z.2)
  have hp : ∀ x t, p (x, Circle.exp (2 * Real.pi * t / L)) = π (x, t) := by
    intro x t
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      (Circle.exp_arg (Circle.exp (2 * Real.pi * t / L))).symm
    show π (x, L / (2 * Real.pi) * _) = _
    generalize Complex.arg (Circle.exp (2 * Real.pi * t / L) : ℂ) = A at hk ⊢
    refine ((hrel _ _ _ _).2 ⟨(L : ℤ) * (-k), by rw [hper]; rfl, ?_⟩).symm
    push_cast
    field_simp at hk ⊢
    linarith
  have hwind : ∀ z : S.carrier × Circle, ∃ t, (z.1, Circle.exp (2 * Real.pi * t / L)) = z :=
    fun z => ⟨L / (2 * Real.pi) * Complex.arg z.2, by
      conv_rhs => rw [← Prod.mk.eta (p := z), ← Circle.exp_arg z.2]
      congr 2
      field_simp⟩
  have hpl : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ p := fun z => by
    obtain ⟨t, ht⟩ := hwind z
    have h := IsLocalDiffeomorphAt.of_comp_right (h := p)
      (isLocalDiffeomorph_circleWinding hL (z.1, t))
      ((hloc (z.1, t)).congr_of_eventuallyEq (.of_forall fun w => hp w.1 w.2))
    simp only at h
    rwa [ht] at h
  refine ⟨p, M.orientation.comap p (hpl.contMDiff.of_le (by simp))
      (fun z => bijective_differential (hpl z) (by simp)), hpl.contMDiff,
    M.orientation.isOrientationPreserving_comap _ _ _, fun q => ?_, fun y => ?_, hp⟩
  · obtain ⟨W, hWo, hqW, hinj⟩ := hpl.isLocalHomeomorph.isLocallyInjective q
    exact ⟨W, hWo.mem_nhds hqW, hinj⟩
  · obtain ⟨⟨x₀, t₀⟩, rfl⟩ := hsurj y
    let e : ℕ → S.carrier × Circle := fun j =>
      (((f.toEquiv : Equiv.Perm S.carrier) ^ j) x₀, Circle.exp (2 * Real.pi * (t₀ + j) / L))
    refine ⟨(Finset.range L).image e, ?_, fun q => ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
      field_simp at hk
      have hk' : (i : ℤ) = j + k * L := by
        have : (i : ℝ) = j + k * L := by linarith
        exact_mod_cast this
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases lt_trichotomy k 0 with h0 | h0 | h0
      · nlinarith
      · subst h0; omega
      · nlinarith
    · obtain ⟨t, ht⟩ := hwind q
      obtain ⟨x, z⟩ := q
      obtain rfl : Circle.exp (2 * Real.pi * t / L) = z := congrArg Prod.snd ht
      simp only [hp, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        obtain ⟨N, hN, hNt⟩ := (hrel _ _ _ _).1 h.symm
        have hL' : (0 : ℤ) < L := by exact_mod_cast hL
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg N hL'.ne')
        have hjL : (j : ℤ) < L := hj ▸ Int.emod_lt_of_pos N hL'
        have hN' : N = (L : ℤ) * (N / L) + j := by rw [← hj, Int.mul_ediv_add_emod]
        refine ⟨j, by exact_mod_cast hjL, Prod.ext ?_ ?_⟩
        · rwa [hN', zpow_add, hper, one_mul, zpow_natCast] at hN
        · refine Circle.exp_eq_exp.2 ⟨-(N / L), ?_⟩
          have : (N : ℝ) = L * ((N / L : ℤ) : ℝ) + j := by exact_mod_cast hN'
          push_cast
          field_simp
          linarith
      · rintro ⟨j, -, hj⟩
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd hj)
        refine ((hrel _ _ _ _).2 ⟨(L : ℤ) * (-k) + j, ?_, ?_⟩).symm
        · rw [zpow_add, hper, one_mul, zpow_natCast]
          exact congrArg Prod.fst hj
        · push_cast
          field_simp at hk ⊢
          linarith

end Canon

end
