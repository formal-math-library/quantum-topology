/-
The parity of the number of strands of a surface with coloured banded points.
-/
import Canon.Lemmas.WRT.PointStateSpace.Basic
import Canon.Lemmas.WRT.PointStateSpace.Cables

/-!
# The parity of the number of strands

The bands of a tangle have two ends each, so a surface with an odd number of strands bounds no
3-manifold with a tangle that ends at them, and its vector space is zero.

## Main results

* `Skein.Directed.IsRelLink.even`: the number of framed points of a relative framed link is even.
* `WRT.PointStateSpace.subsingleton_of_odd`: the space of an odd number of strands is zero.
-/

open scoped Manifold ContDiff
open Function Manifold Set

/-- **The number of framed points** of a relative framed link is even. -/
theorem Skein.Directed.IsRelLink.even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
    {L : Set W} (hL : Directed.IsRelLink I N ξ L) (hξ : Injective fun i => ξ i 0) : Even k := by
  obtain ⟨n, m, b, a, ⟨-, -, -, -, ha, -, -, hends, hfr⟩, -⟩ := hL
  choose i₀ i₁ h using fun j => (hends j).imp fun i => Exists.imp fun i' h => h 0 (by norm_num)
  let f : Fin m × Bool → Fin k := fun z => cond z.2 (i₁ z.1) (i₀ z.1)
  have hf : ∀ z, a z.1 (cond z.2 1 0, 0) = ξ (f z) 0 := by
    rintro ⟨j, _ | _⟩
    · exact (h j).1.trans (by rw [neg_zero]; rfl)
    · exact (h j).2
  have hmem : ∀ z : Bool, ((cond z 1 0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro (_ | _) <;> norm_num
  have hbij : Bijective f := by
    constructor
    · rintro ⟨j, z⟩ ⟨j', z'⟩ hz
      obtain ⟨h1, h2⟩ := ha _ _ _ (hmem z) _ (hmem z') ((hf ⟨j, z⟩).trans (hz ▸ (hf ⟨j', z'⟩).symm))
      have h3 : (cond z 1 0 : ℝ) = cond z' 1 0 := congrArg Prod.fst h2
      refine Prod.ext h1 ?_
      rcases z with _ | _ <;> rcases z' with _ | _
      exacts [rfl, absurd h3 zero_ne_one, absurd h3 one_ne_zero, rfl]
    · intro i
      obtain ⟨j, hj | hj⟩ := hfr i
      · exact ⟨⟨j, false⟩, hξ ((hf ⟨j, false⟩).symm.trans hj)⟩
      · exact ⟨⟨j, true⟩, hξ ((hf ⟨j, true⟩).symm.trans hj)⟩
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  exact ⟨m, by omega⟩

namespace WRT.PointStateSpace

/-- The space of a surface with an odd number of strands is zero. -/
theorem subsingleton_of_odd {S : BordismB.ExtendedSurface} {P : BandedPoints S} (p : ℕ) (A : ℂˣ)
    (hP : Odd P.strandCount) : Subsingleton (PointStateSpace p A P) := by
  have : IsEmpty (PointFilling P) := ⟨fun F => Nat.not_even_iff_odd.2 hP <|
    F.2.2.2.isRelLink.even fun j j' h => (BandedPoints.cable_eq_cable (by norm_num) (by norm_num)
      (congrArg Prod.snd (F.2.1.toBordismB.injective_outCollar h))).1⟩
  have h : (LinearMap.id : PointStateSpace p A P →ₗ[ℂ] _) = 0 := hom_ext isEmptyElim
  exact subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun h x

end WRT.PointStateSpace
