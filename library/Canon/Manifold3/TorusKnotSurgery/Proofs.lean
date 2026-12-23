/-
Proofs of Moser's theorems on surgeries on torus knots.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Multiplicity
import Canon.Manifold3.TorusKnotSurgery.Statements

/-!
# Dehn surgery on torus knots: proofs

The Seifert fibred surgeries: a surgery of coefficient `p / q` is the surgery of coefficient
`(p - r s q) / q` in the invariant tube, and the orbit map of the circle action extends to the
surgered manifold.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Manifold3

open TorusKnotSurgery

/-- Moser's theorem for `1 < |r s q - p|`: the surgery is Seifert fibred over the 2-sphere with
three exceptional fibres.

Route: the source cites Moser. Her proof fibres the 3-sphere by torus knots parallel to the given
one and replaces a fibred tube of the knot by a solid torus, whose meridian crosses the fibres
`|r s q - p|` times, so that the fibration extends over it. The same is done here. The coefficient
is moved to the invariant tube, where it is `(p - r s q) / q`
(`Manifold3.TorusKnotSurgery.isDehnSurgery_tube_zero`), and the surgered manifold is homeomorphic
to a compact oriented smooth manifold glued from the complement of the knot and a solid torus
(`Manifold3.TorusKnotSurgery.exists_model`). The fibres are the orbits of a circle action on the
3-sphere. Its orbit map extends to a projection of this manifold onto the 2-sphere, with charts of
multiplicity `|r|`, `|s|` and `|r s q - p|` at three points and one elsewhere
(`Manifold3.TorusKnotSurgery.exists_projCharts`); this stands for the extension of the fibration. -/
theorem exists_seifertFibration_torusKnot_surgery_proved (r s : ℤ) (hr : 2 ≤ |r|) (hs : 2 ≤ |s|)
    (hrs : Int.gcd s r = 1) (T : Knot.Tube (Knot.torusKnot s r hrs))
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (p q : ℤ) (hpq : IsCoprime p q) (hd : 1 < |r * s * q - p|)
    (W : Type*) [TopologicalSpace W] (hW : IsDehnSurgery T ![p] ![q] W) :
    ∃ (_ : T2Space W)
      (S : _root_.SeifertFibration W (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (a b c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {x | S.multiplicity x ≠ 1} = {a, b, c} ∧
      S.multiplicity a = r.natAbs ∧ S.multiplicity b = s.natAbs ∧
      S.multiplicity c = (r * s * q - p).natAbs := by
  classical
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hm : p - s * r * q ≠ 0 := fun h0 => by
    rw [show r * s * q - p = -(p - s * r * q) by ring, h0, neg_zero, abs_zero] at hd
    exact absurd hd (by norm_num)
  have hv : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x => funext fun i => by
    rw [Subsingleton.elim i 0, Matrix.cons_val_zero]
  rw [hv, hv] at hW
  obtain ⟨M, _, _, _, _, _, oM, e, h, r', s', he, hhs, hbh, hcov, hdet, hg, ⟨φ⟩⟩ :=
    exists_model (isDehnSurgery_tube_zero hT hT' hW)
  obtain ⟨Ψ, a, b, c, hΨc, hΨs, hab, hac, hbc, ha, hb, hc, h1⟩ :=
    exists_projCharts oM he hhs hbh hcov hdet hg hs0 hr0 hm
  set n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℕ := fun x =>
    if x = a then r.natAbs else if x = b then s.natAbs else
      if x = c then (r * s * q - p).natAbs else 1 with hn
  have hna : n a = r.natAbs := by simp [hn]
  have hnb : n b = s.natAbs := by simp [hn, hab.symm]
  have hnc : n c = (r * s * q - p).natAbs := by simp [hn, hac.symm, hbc.symm]
  have hn1 : ∀ x, x ≠ a → x ≠ b → x ≠ c → n x = 1 := fun x h₁ h₂ h₃ => by simp [hn, h₁, h₂, h₃]
  have hmem : ∀ x, n x ≠ 1 → x ∈ ({a, b, c} : Set _) := fun x hx => by
    simp only [mem_insert_iff, mem_singleton_iff]
    by_contra! hne
    exact hx (hn1 x hne.1 hne.2.1 hne.2.2)
  have hchart : ∀ x, IsProjChart Ψ x (n x) := by
    intro x
    rcases eq_or_ne x a with rfl | hxa
    · rwa [hna]
    rcases eq_or_ne x b with rfl | hxb
    · rwa [hnb]
    rcases eq_or_ne x c with rfl | hxc
    · rwa [hnc, show r * s * q - p = -(p - s * r * q) by ring, Int.natAbs_neg]
    · rw [hn1 x hxa hxb hxc]
      exact h1 x hxa hxb hxc
  have hW2 : T2Space W := φ.t2Space
  refine ⟨hW2, ⟨⟨Ψ ∘ φ.symm, hΨc.comp φ.symm.continuous⟩, hΨs.comp φ.symm.surjective, n,
    (Set.toFinite ({a, b, c} : Set _)).subset hmem, fun x => (hchart x).comp_homeomorph φ.symm⟩,
    a, b, c, hab, hac, hbc, ?_, hna, hnb, hnc⟩
  refine Subset.antisymm hmem ?_
  rintro x (rfl | rfl | rfl)
  · change n _ ≠ 1
    rw [hna]
    rw [Int.abs_eq_natAbs] at hr
    omega
  · change n _ ≠ 1
    rw [hnb]
    rw [Int.abs_eq_natAbs] at hs
    omega
  · change n _ ≠ 1
    rw [hnc]
    rw [Int.abs_eq_natAbs] at hd
    omega

end Manifold3
