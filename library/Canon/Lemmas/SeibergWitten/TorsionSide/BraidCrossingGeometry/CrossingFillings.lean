/-
Admissibility for the exterior of a crossing and the refilling of the auxiliary knot.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Slices
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingClasses
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The exterior of a crossing and its fillings

The classes near the class of the link are non-zero on every torus of the exterior of a crossing
and of its fillings, as the auxiliary knot links the link `k ≠ 0` times and the circle once.
Filling the auxiliary knot back gives the class which is one on every meridian.

## Main definitions

* `SeibergWitten.TorsionSide.IsCrossingLink`: the linking conditions.

## Main results

* `SeibergWitten.TorsionSide.IsCrossingLink.exists_hom`: the classes of the exterior.
* `SeibergWitten.TorsionSide.IsCrossingLink.isAdmissible_slope`: admissibility after filling.
* `SeibergWitten.TorsionSide.TubeTurn.exists_hom_refill`: filling the auxiliary knot.
-/

open scoped Manifold ContDiff Topology
open Set Knot SingularHomology GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide

section Parallel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] {n : ℕ}
  {L : Link (𝓡 3) M (n + 1)} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {q : ℤ} {F : M → M}

theorem TubeTurn.inclH_linkParallel_castSucc (h : TubeTurn T o q F) (i : Fin n) :
    h.filling.inclH (linkParallel T o i.castSucc) = linkParallel h.tube o i := by
  have hi : (finSuccAboveEquiv (Fin.last n)).symm
      ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩ = i := by
    rw [finSuccAboveEquiv_symm_apply_last, Fin.castLT_castSucc]
  rw [linkParallel, TorusFilling.inclH, TorusManifold.mapH_classMap, linkParallel,
    ← integralH1.map_comp_apply]
  refine congrArg (fun u => TorusManifold.classMap _ (integralH1.map u _)) ?_
  exact (h.filling.inclH_torus ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩).trans
    (congrArg (linkPiece h.tube o).torus hi)

end Parallel

section Admissible

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A class non-zero on the meridian or the parallel of each of the components, of which there is
at least one, is admissible. -/
theorem isAdmissible_linkPiece' (T : Tube L) (i₀ : Fin n) {o : Manifold.Orientation (𝓡 3) M}
    {α : (linkPiece T o).H →+ ℤ}
    (h : ∀ i, α (linkMeridian T o i) ≠ 0 ∨ α (linkParallel T o i) ≠ 0) :
    (linkPiece T o).IsAdmissible α := by
  refine isAdmissible_linkPiece T (fun h0 => ?_) h
  rcases h i₀ with h1 | h1 <;> exact h1 (by rw [h0]; rfl)

end Admissible


variable {n : ℕ} {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)}

/-- The linking conditions on the circle, last, and the auxiliary knot, before it, of a
crossing. -/
structure IsCrossingLink (T : Tube L) (σ : ℤˣ) (k : ℤ) : Prop where
  preservesOrientation : T.PreservesOrientation (Manifold.sphereOrientation 3)
  framing_circle : (T.corePair (Fin.last (n + 1))).sphereLinkingNumber 0 1 = 0
  linking_circle : ∑ i : Fin n, L.sphereLinkingNumber (Fin.last (n + 1)) i.castSucc.castSucc = 0
  linking_circle_knot : L.sphereLinkingNumber (Fin.last (n + 1)) (Fin.last n).castSucc = σ
  linking_knot : ∑ i : Fin n, L.sphereLinkingNumber (Fin.last n).castSucc i.castSucc.castSucc = k
  linking_knot_ne_zero : k ≠ 0

namespace IsCrossingLink

variable {T : Tube L} {σ : ℤˣ} {k : ℤ} (h : IsCrossingLink T σ k)
include h

/-- The link has a component, as the auxiliary knot links it. -/
theorem pos : 0 < n :=
  Nat.pos_of_ne_zero fun h0 => h.linking_knot_ne_zero <| by
    subst h0
    simpa using h.linking_knot.symm

/-- **The classes of the exterior of a crossing.** -/
theorem exists_hom :
    ∃ π : (linkPiece T (Manifold.sphereOrientation 3)).H →+ ℤ × (ℤ × ℤ),
      (∀ i, π (linkMeridian T (Manifold.sphereOrientation 3) i) = crossingValue n i) ∧
      π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last (n + 1))) = (0, (0, (σ : ℤ))) ∧
      (π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last n).castSucc)).1 = k ∧
      (π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last n).castSucc)).2.1 = σ := by
  obtain ⟨π, hm, hp⟩ :=
    exists_linkPiece_hom T (o := (Manifold.sphereOrientation 3)) h.preservesOrientation
      (crossingValue n)
  have hoff : ∀ j, (Fin.last n).castSucc ≠ j →
      L.linkingMatrix (fun i => (T.corePair i).sphereLinkingNumber 0 1) (Fin.last n).castSucc j =
        L.sphereLinkingNumber (Fin.last n).castSucc j := fun j hj => if_neg hj
  have hσ : L.sphereLinkingNumber (Fin.last n).castSucc (Fin.last (n + 1)) = σ := by
    rw [L.sphereLinkingNumber_symm]
    exact h.linking_circle_knot
  have hne : ∀ i : Fin n, (Fin.last n).castSucc ≠ i.castSucc.castSucc := fun i =>
    (Fin.castSucc_injective _).ne (Fin.castSucc_lt_last i).ne'
  refine ⟨π, hm, ?_, ?_, ?_⟩
  · rw [hp, crossingValue, sum_linkingMatrix_last _ _ (1, (0, 0)) _ σ h.framing_circle
      h.linking_circle_knot (fun _ => rfl) h.linking_circle]
    simp
  · rw [hp, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [crossingValue, Prod.fst_sum, hoff _ (hne _), h.linking_knot]
  · rw [hp, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [crossingValue, Prod.snd_sum, hoff _ (hne _),
      hoff _ (Fin.castSucc_lt_last (Fin.last n)).ne, hσ]

variable {π : (linkPiece T (Manifold.sphereOrientation 3)).H →+ ℤ × (ℤ × ℤ)}
  (hm : ∀ i, π (linkMeridian T (Manifold.sphereOrientation 3) i) = crossingValue n i)
  (hc : π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last (n + 1))) = (0, (0, (σ : ℤ))))
  (hk₁ : (π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last n).castSucc)).1 = k)
  (hk₂ : (π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last n).castSucc)).2.1 = σ)
include hm hc hk₁ hk₂

/-- The classes near that of the link are admissible on the exterior. -/
theorem nearlyAdmissible {N : ℤ} {s : ℤ × ℤ →+ ℤ} (hs : s ≠ 0)
    (hN : |s (1, 0)| + |s (0, 1)| < N) :
    (linkPiece T (Manifold.sphereOrientation 3)).IsAdmissible ((sliceLevel N s).comp π) := by
  have hs' : ∀ x y : ℤ, s (x, y) = x * s (1, 0) + y * s (0, 1) := fun x y => by
    have hxy : (x, y) = x • ((1, 0) : ℤ × ℤ) + y • ((0, 1) : ℤ × ℤ) := by ext <;> simp
    rw [hxy, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
  have hN0 : 0 < N := (by positivity : (0 : ℤ) ≤ |s (1, 0)| + |s (0, 1)|).trans_lt hN
  refine isAdmissible_linkPiece' T (Fin.last _) fun i => ?_
  cases i using Fin.lastCases with
  | last =>
    by_cases h1 : s (1, 0) = 0
    · refine Or.inr ?_
      have h2 : s (0, 1) ≠ 0 := fun h2 => hs (AddMonoidHom.ext fun p => by
        rw [← Prod.mk.eta (p := p), hs', h1, h2]; simp)
      rw [AddMonoidHom.comp_apply, hc, sliceLevel_apply, hs' 0 σ, h1]
      simp [h2]
    · exact Or.inl (by simp [hm, crossingValue, h1])
  | cast i =>
    cases i using Fin.lastCases with
    | last =>
      by_cases h2 : s (0, 1) = 0
      · refine Or.inr fun h0 => h.linking_knot_ne_zero ?_
        obtain ⟨⟨a, b, c⟩, hp⟩ :=
          (⟨_, rfl⟩ : ∃ v, π (linkParallel T (Manifold.sphereOrientation 3) (Fin.last n).castSucc)
            = v)
        rw [hp] at hk₁ hk₂
        simp only at hk₁ hk₂
        subst hk₁ hk₂
        rw [AddMonoidHom.comp_apply, hp, sliceLevel_apply, hs' _ c, h2, mul_zero, add_zero] at h0
        have habs : |a| * N = |s (1, 0)| := by
          rw [← abs_of_pos hN0, ← abs_mul, show a * N = -((σ : ℤ) * s (1, 0)) by linarith,
            abs_neg, abs_mul]
          rcases Int.units_eq_one_or σ with e | e <;> simp [e]
        by_contra ha
        have h1 : N ≤ |a| * N := le_mul_of_one_le_left hN0.le (Int.one_le_abs ha)
        linarith [abs_nonneg (s (0, 1))]
      · exact Or.inl (by simp [hm, crossingValue, h2])
    | cast i => exact Or.inl (by simp [hm, crossingValue, Prod.mk_zero_zero, hN0.ne'])

omit hm hc hk₂ in
/-- The classes near that of the link are admissible on a filling along a slope. -/
theorem isAdmissible_slope {q : ℤ} {F : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
  (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {slope : ℤ × ℤ →+ ℤ} (hF : TubeTurn T
    (Manifold.sphereOrientation 3) q F)
    {p : (linkPiece hF.tube (Manifold.sphereOrientation 3)).H →+ ℤ × ℤ}
    (hp : ∀ i, p (linkMeridian hF.tube (Manifold.sphereOrientation 3) i) = filledValue n i)
    (hpi : p.comp hF.filling.inclH = ((AddMonoidHom.id ℤ).prodMap slope).comp π)
    {N : ℤ} {s : ℤ →+ ℤ} (hN : |s 1| < N) :
    (linkPiece hF.tube (Manifold.sphereOrientation 3)).IsAdmissible ((sliceLevel N s).comp p) := by
  have hN0 : 0 < N := (abs_nonneg _).trans_lt hN
  refine isAdmissible_linkPiece' _ (Fin.last _) fun i => ?_
  cases i using Fin.lastCases with
  | last =>
    by_cases h1 : s 1 = 0
    · refine Or.inr ?_
      have hs : ∀ x, s x = 0 := fun x => by
        rw [show x = x • (1 : ℤ) by simp, map_zsmul, h1, smul_zero]
      rw [AddMonoidHom.comp_apply, ← hF.inclH_linkParallel_castSucc (Fin.last n),
        ← AddMonoidHom.comp_apply (g := p), hpi]
      simp [hs, hk₁, hN0.ne', h.linking_knot_ne_zero]
    · exact Or.inl (by simp [hp, filledValue, h1])
  | cast i => exact Or.inl (by simp [hp, filledValue, hN0.ne'])

end IsCrossingLink

/-- **Filling the auxiliary knot back**: the classes which are one on every meridian restrict to
those of the meridians of the link. -/
theorem TubeTurn.exists_hom_refill {L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4))
  1) (n + 1)} {T' : Tube L'}
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) {q : ℤ} {F : (Metric.sphere (0 :
      EuclideanSpace ℝ (Fin 4)) 1) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h :
        TubeTurn T' (Manifold.sphereOrientation 3) q F)
    {p : (linkPiece T' (Manifold.sphereOrientation 3)).H →+ ℤ × ℤ}
    (hp : ∀ i, p (linkMeridian T' (Manifold.sphereOrientation 3) i) = filledValue n i) (hq : q = 0)
      (hn : 0 < n) :
    ∃ c : (linkPiece h.tube (Manifold.sphereOrientation 3)).H →+ ℤ, (∀ i, c (linkMeridian h.tube
      (Manifold.sphereOrientation 3) i) = 1) ∧
      c.comp h.filling.inclH = (AddMonoidHom.fst ℤ ℤ).comp p ∧
      (linkPiece h.tube (Manifold.sphereOrientation 3)).IsAdmissible c := by
  obtain ⟨c, hc, -⟩ := exists_linkPiece_hom h.tube (o := (Manifold.sphereOrientation 3))
    (h.preservesOrientation_tube hT')
    (fun _ => (1 : ℤ))
  refine ⟨c, hc, linkPiece_hom_ext T' fun i => ?_,
    isAdmissible_linkPiece' _ ⟨0, hn⟩ fun i => Or.inl (by simp [hc])⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hp]
  cases i using Fin.lastCases with
  | last => rw [h.inclH_linkMeridian_last, map_zsmul]; simp [filledValue, hq]
  | cast i => rw [h.inclH_linkMeridian_castSucc, hc]; simp [filledValue]

end SeibergWitten.TorsionSide

end
