/-
The upper edges of another parametrisation of the bands, read off the centre lines.
-/
import Canon.Lemmas.Skein.LinkingSign.LevelTurn
import Canon.Lemmas.Skein.SameBands.EdgeReparam

/-!
# The product over the upper edges of another parametrisation

Let `b` and `b'` be two families of bands with the same underlying set and `τ` a path transport
with values in the signs on the complement of the centre lines of `b`.  The upper edges of the
bands of `b'` are closed curves off the centre lines of `b`, and the product of the values of
`τ` on them is the push-off sign of `b` with respect to `τ`.

Indeed the upper edge of a band of `b'` is an edge of the matching band of `b`, run in one of
its two directions after a change of the parameter.  The change of parameter and the starting
point are removed by a family of closed curves on the edge, the direction does not matter for a
sign, and the lower and upper edges of a band have the same value under every transport off the
centre lines.

## Main results

* `Skein.IsBandFamily.prod_toFun_edge_eq_pushOffSign_of_forall`: the statement in any manifold,
  given that the lower and the upper edge of every band of `b` have the same value under `τ`.
* `Skein.IsBandFamily.prod_toFun_edge_eq_pushOffSign`: the statement in an oriented
  three-manifold.
-/

open Set
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold J ∞ M]

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

omit [T2Space M] [IsManifold J ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- Reflecting all bands of a family in their middle lines does not change the set swept out. -/
theorem bandSet_comp_neg (b : Fin n → ℝ × ℝ → M) :
    bandSet (fun i (p : ℝ × ℝ) => b i (p.1, -1 * p.2)) = bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, -1 * t, by simpa using ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, -t, by simpa using ht, by simp⟩

/-- **The product over the upper edges of another parametrisation**, given the side switch.  Let
`b` and `b'` be two families of bands with the same underlying set and `τ` a path transport with
values in the signs on the complement of the centre lines of `b` which takes the same value on
the lower and on the upper edge of every band of `b`.  Then the product of the values of `τ` on
the upper edges of the bands of `b'`, read as loops off the centre lines of `b`, is the push-off
sign of `b` with respect to `τ`. -/
theorem IsBandFamily.prod_toFun_edge_eq_pushOffSign_of_forall (hb : IsBandFamily J b)
    (hb' : IsBandFamily J b') (h : bandSet b = bandSet b') (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ)
    (hrot : ∀ (i : Fin n) {y₁ y₂ : ↥(coreSet b)ᶜ} (g₁ : Path y₁ y₁) (g₂ : Path y₂ y₂),
      (∀ s : I, (g₁ s : M) = b i (s, -1)) → (∀ s : I, (g₂ s : M) = b i (s, 1)) →
        τ.toFun g₁ = τ.toFun g₂)
    {y : Fin n' → ↥(coreSet b)ᶜ} (g : ∀ j, Path (y j) (y j))
    (hg : ∀ j (s : I), (g j s : M) = b' j (s, 1)) :
    ∏ j, τ.toFun (g j) = hb.pushOffSign τ := by
  have hc' : IsBandFamily J fun j (p : ℝ × ℝ) => b' j (p.1, -1 * p.2) :=
    hb'.comp_sign (ε := fun _ => -1) fun _ => Or.inr rfl
  obtain ⟨ρ, hρ⟩ := hc'.exists_edge_eq hb ((bandSet_comp_neg b').trans h.symm)
  have key : ∀ j, τ.toFun (g j) = τ.toFun (hb.edgeLoop (ρ j)) := by
    intro j
    obtain ⟨κ, e, φ, a, c, d, hκ, he, hφ, hφ1, -, -, hedge⟩ := hρ j
    have hedge' : ∀ t, b' j (t, 1) = b (ρ j) (κ * φ t, -e) := fun t => by
      have h1 := (hedge t).1
      simpa using h1
    have hℓ : |(-e)| ≤ 1 := by rcases he with rfl | rfl <;> simp
    have hℓ0 : -e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    have hperκ : ∀ x t, b (ρ j) (x + κ, t) = b (ρ j) (x, t) := by
      intro x t
      rcases hκ with rfl | rfl
      · exact hb.2.1 _ x t
      · have h1 := hb.2.1 (ρ j) (x + -1) t
        rw [neg_add_cancel_right] at h1
        exact h1.symm
    have hφ01 : φ 1 = φ 0 + 1 := by
      have h1 := hφ1 0
      rwa [zero_add] at h1
    -- the curve of the band at the level `-e`, off the centre lines
    let p : Path (⟨b (ρ j) (0, -e), hb.notMem_coreSet (ρ j) 0 hℓ hℓ0⟩ : ↥(coreSet b)ᶜ)
        ⟨b (ρ j) (0, -e), hb.notMem_coreSet (ρ j) 0 hℓ hℓ0⟩ :=
      (hb.levelLoop (ρ j) (-e)).subtypeMk fun s => hb.notMem_coreSet (ρ j) s hℓ hℓ0
    have hp : ∀ s : I, (p s : M) = b (ρ j) (s, -e) := fun s => rfl
    -- the family of closed curves on the edge
    let K : C(I × I, M) :=
      ⟨fun q => b (ρ j) (κ * ((1 - (q.1 : ℝ)) * φ q.2 + q.1 * q.2), -e),
        (hb.1 (ρ j)).continuous.comp (by fun_prop)⟩
    have hK : ∀ r, K (r, 0) = K (r, 1) := fun r => by
      change b (ρ j) (κ * ((1 - (r : ℝ)) * φ ((0 : I) : ℝ) + r * ((0 : I) : ℝ)), -e) =
        b (ρ j) (κ * ((1 - (r : ℝ)) * φ ((1 : I) : ℝ) + r * ((1 : I) : ℝ)), -e)
      rw [Icc.coe_zero, Icc.coe_one, hφ01,
        show κ * ((1 - (r : ℝ)) * (φ 0 + 1) + r * 1) = κ * ((1 - (r : ℝ)) * φ 0 + r * 0) + κ by ring,
        hperκ]
    have hKC : ∀ q, K q ∉ coreSet b := fun q => hb.notMem_coreSet (ρ j) _ hℓ hℓ0
    have hK0 : ∀ s : I, (g j s : M) = K (0, s) := fun s => by
      rw [hg, hedge']
      change _ = b (ρ j) (κ * ((1 - ((0 : I) : ℝ)) * φ s + ((0 : I) : ℝ) * s), -e)
      rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    -- the change of parameter and the direction
    have hA : τ.toFun (g j) = τ.toFun p := by
      rcases hκ with rfl | rfl
      · refine τ.toFun_eq_of_freeHomotopy_compl K hK hKC (g j) p hK0 fun s => ?_
        rw [hp]
        change _ = b (ρ j) (1 * ((1 - ((1 : I) : ℝ)) * φ s + ((1 : I) : ℝ) * s), -e)
        rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, one_mul]
      · have h1 : τ.toFun (g j) = τ.toFun p.symm := by
          refine τ.toFun_eq_of_freeHomotopy_compl K hK hKC (g j) p.symm hK0 fun s => ?_
          change b (ρ j) (((unitInterval.symm s : I) : ℝ), -e) =
            b (ρ j) (-1 * ((1 - ((1 : I) : ℝ)) * φ s + ((1 : I) : ℝ) * s), -e)
          rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, unitInterval.coe_symm_eq,
            show (1 : ℝ) - s = -1 * (s : ℝ) + 1 by ring]
          exact hb.2.1 _ _ _
        have h2 : τ.toFun p.symm * τ.toFun p = 1 := by
          rw [← τ.map_trans, ← τ.map_refl]
          exact τ.map_homotopic ⟨(Path.Homotopy.reflSymmTrans p).symm⟩
        rw [h1, eq_inv_of_mul_eq_one_left h2, Int.units_inv_eq_self]
    -- the side
    rw [hA]
    rcases he with rfl | rfl
    · exact hrot (ρ j) p (hb.edgeLoop (ρ j)) hp fun s => rfl
    · exact τ.toFun_congr _ _ fun s => Subtype.ext (by
        change b (ρ j) (s, - -1) = b (ρ j) (s, 1)
        rw [neg_neg])
  rw [IsBandFamily.pushOffSign, Finset.prod_congr rfl fun j _ => key j]
  exact Equiv.prod_comp ρ fun i => τ.toFun (hb.edgeLoop i)

/-- **The product over the upper edges of another parametrisation.**  Let `b` and `b'` be two
families of bands of an oriented three-manifold with the same underlying set and `τ` a path
transport with values in the signs on the complement of the centre lines of `b`.  Then the
product of the values of `τ` on the upper edges of the bands of `b'`, read as loops off the
centre lines of `b`, is the push-off sign of `b` with respect to `τ`. -/
theorem IsBandFamily.prod_toFun_edge_eq_pushOffSign (o : Manifold.Orientation J M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily J b) (hb' : IsBandFamily J b')
    (h : bandSet b = bandSet b') (τ : PathTransport ↥(coreSet b)ᶜ ℤˣ)
    {y : Fin n' → ↥(coreSet b)ᶜ} (g : ∀ j, Path (y j) (y j))
    (hg : ∀ j (s : I), (g j s : M) = b' j (s, 1)) :
    ∏ j, τ.toFun (g j) = hb.pushOffSign τ :=
  hb.prod_toFun_edge_eq_pushOffSign_of_forall hb' h τ
    (fun i _ _ g₁ g₂ h₁ h₂ => hb.toFun_eq_of_levelLoop o hE τ i (by simp) (by norm_num)
      (by simp) one_ne_zero g₁ g₂ h₁ h₂) g hg

end Skein
