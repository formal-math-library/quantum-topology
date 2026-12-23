/-
Values of the cycle that a smeared simplex makes.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ConeCells
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.DevelopedSimplex
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.SmearedCocycle

/-!
# Values of a smeared simplex

The weights of a smeared simplex make a cycle modulo the part near the singular locus of a cone
metric.  So a map of singular chains that vanishes on the relative cycles vanishes on it, and two
equivariant maps to hyperbolic space give it one volume if they do so near the singular locus.

## Main results

* `RefinedNotions.IsCellCover.sum_straightVolume_eq`: **the volume is that of the holonomy**.
* `RefinedNotions.sum_mul_value_eq_zero`: **values on the smeared cycle**.
-/

noncomputable section

open Set Metric Matrix
open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace SingularSubdivision
  Manifold3.Straighten Manifold3.GromovThurston KashaevVolumeConjecture.VolumeRigidity
open Canon.UpperHalfSpace3 (straightVolume congrMatrix IsConeForm)
open Hyperbolic.UpperHalfSpace (toOther)
open scoped MatrixGroups

namespace RefinedNotions

/-- Four dependent forms have no volume. -/
theorem straightVolume_eq_zero {w : Fin 4 → Fin 4 → ℝ} (hw : ¬ LinearIndependent ℝ w) :
    straightVolume w = 0 := by
  have h : (Matrix.of w).det = 0 := not_not.1 fun h0 =>
    hw (Matrix.linearIndependent_rows_of_det_ne_zero h0)
  simp [straightVolume, Canon.coneSign_eq_zero_of_det_eq_zero h]

section Volume

variable {Γ E : Type*} [Group Γ] [MetricSpace E] [MulAction Γ E] {D : E → Canon.UpperHalfSpace3}
  {δ : E → ℝ} {r r₁ η d : ℝ} {cell : E → Set E} {F : Set E} {x : Fin 4 → Canon.UpperHalfSpace3}
  {T : Finset (Fin 4 → E)}

/-- **The volume of a smeared simplex is that of the holonomy.**  Two maps to the cone of forms that
commute with the group give the smeared cycle one volume, if near the singular locus one of them is
constant and the other one degenerate. -/
theorem IsCellCover.sum_straightVolume_eq (hc : IsCellCover Γ δ r η cell)
    (h : IsDevelopedSpace Γ D δ) (h0 : 0 < r) (hηr : η ≤ r) (hr : r + d + 3 * η ≤ r₁)
    (hF : ∀ e, ∃! γ : Γ, γ • e ∈ F) (hx : ∀ i j, dist (x i) (x j) ≤ d)
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ) {P Q : E → Fin 4 → ℝ}
    (hP : ∀ p, IsConeForm (P p)) (hQ : ∀ p, IsConeForm (Q p))
    (hPQ : ∀ γ : Γ, ∃ A : SL(2, ℂ), ∀ p, (∃ c : ℝ, 0 < c ∧ congrMatrix A *ᵥ P p = c • P (γ • p)) ∧
      ∃ c : ℝ, 0 < c ∧ congrMatrix A *ᵥ Q p = c • Q (γ • p))
    (hu : ∀ u : Fin 3 → E, (∀ i, δ (u i) < r₁) → (∀ i j, dist (u i) (u j) ≤ d + 2 * η) →
      (∀ i, P (u i) = P (u 0)) ∧ ¬ LinearIndependent ℝ (Q ∘ u)) :
    ∑ κ ∈ T, (cellWeight (fun e => D '' cell e) x κ -
        cellWeight (fun e => D '' cell e) (mirror x) κ) * straightVolume (P ∘ κ) =
      ∑ κ ∈ T, (cellWeight (fun e => D '' cell e) x κ -
        cellWeight (fun e => D '' cell e) (mirror x) κ) * straightVolume (Q ∘ κ) := by
  classical
  let H : Bool × E → Fin 4 → ℝ := fun q => if q.1 then P q.2 else Q q.2
  have hH : ∀ q, IsConeForm (H q) := fun q => by
    simp only [H]
    split_ifs
    exacts [hP _, hQ _]
  let G : (Fin 4 → Bool × E) → ℝ := fun u => straightVolume fun l => H (u l)
  have hGΓ : ∀ (γ : Γ) u, G (fun l => ((u l).1, γ • (u l).2)) = G u := fun γ u => by
    obtain ⟨A, hA⟩ := hPQ γ
    have h1 : ∀ q : Bool × E, ∃ c : ℝ, 0 < c ∧ congrMatrix A *ᵥ H q = c • H (q.1, γ • q.2) := by
      rintro ⟨b, p⟩
      cases b
      exacts [(hA p).2, (hA p).1]
    choose c hc e using fun l => h1 (u l)
    exact (Canon.UpperHalfSpace3.straightVolume_smul hc).symm.trans
      ((congrArg straightVolume (funext fun l => (e l).symm)).trans
        (Canon.UpperHalfSpace3.straightVolume_congr A _))
  have hcocycle : ∀ u : Fin 5 → Bool × E,
      ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * G (u ∘ i.succAbove) = 0 := fun u =>
    Canon.UpperHalfSpace3.sum_straightVolume_succAbove (w := fun l => H (u l)) fun l => hH _
  -- the prisms on the faces
  let β : (Fin 3 → E) → ℝ := fun u => if ∀ i j, dist (u i) (u j) ≤ d + 2 * η then
    prismSum G (fun q => (true, q.2)) (fun j => (false, u j)) else 0
  have key := hc.sum_cellWeight_mul_boundary h h0 hr hF hx hT (β := β) hηr
    (fun γ u => by
      refine if_congr (by simp only [Pi.smul_apply, h.dist_smul]) ?_ rfl
      have h1 : ∀ u₀ u₁ u₂ u₃ : Bool × E,
          G ![(u₀.1, γ • u₀.2), (u₁.1, γ • u₁.2), (u₂.1, γ • u₂.2), (u₃.1, γ • u₃.2)] =
            G ![u₀, u₁, u₂, u₃] := fun u₀ u₁ u₂ u₃ => by
        refine Eq.trans ?_ (hGΓ γ ![u₀, u₁, u₂, u₃])
        exact congrArg G (funext fun l => by fin_cases l <;> rfl)
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (h1 (false, _) (true, _) (true, _) (true, _))
        (h1 (false, _) (false, _) (true, _) (true, _)))
          (h1 (false, _) (false, _) (false, _) (true, _)))
    (fun u hδ => by
      simp only [β]
      split_ifs with hd
      swap
      · rfl
      obtain ⟨h1, h2⟩ := hu u hδ hd
      have hrep : ∀ {v : Fin 4 → Bool × E} {i j : Fin 4}, i ≠ j → H (v i) = H (v j) → G v = 0 :=
        fun {v i j} hij e => straightVolume_eq_zero fun hli => hij (hli.injective e)
      have h3 : G ![(false, u 0), (false, u 1), (false, u 2), (true, u 2)] = 0 :=
        straightVolume_eq_zero fun hli => h2 (by
          convert hli.comp (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3) using 1
          funext l
          fin_cases l <;> rfl)
      have h4 : G ![(false, u 0), (true, u 0), (true, u 1), (true, u 2)] = 0 :=
        hrep (i := 1) (j := 2) (by decide) (h1 1).symm
      have h5 : G ![(false, u 0), (false, u 1), (true, u 1), (true, u 2)] = 0 :=
        hrep (i := 2) (j := 3) (by decide) ((h1 1).trans (h1 2).symm)
      rw [prismSum, h3, h4, h5, sub_zero, add_zero])
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun κ hκ => ?_) key
  rw [← mul_sub]
  congr 1
  have e := sub_eq_sum_prismSum G hcocycle (fun q => (true, q.2)) fun l => (false, κ l)
  refine e.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  exact (if_pos fun j j' => ((hT κ).1 hκ).2.2 _ _).symm

end Volume

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {h : IsLiftCover (coverMap S)} {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
  {n : ℕ}

/-- The projection of a developed simplex to the smooth part of the cone metric. -/
def coverSimplex (dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace)
    (u : Fin (n + 1) → LiftedSpace h) : C(Splx n, ↥Kᶜ) :=
  (CompleteStructure.IsCuspCoordinates.projMap S).comp (developedSimplex (E := LiftedSpace h) dev u)

/-- Translates have one projection. -/
theorem coverSimplex_smul {R : ℝ} {u : Fin (n + 1) → LiftedSpace h}
    (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h))
    (hu : ∀ i j, dist (u i) (u j) ≤ R) (hδ : ∀ i, 2 * R < depth h (u i)) (γ : S.Γ) :
    coverSimplex dev (γ • u) = coverSimplex dev u :=
  ContinuousMap.ext fun t => (congrArg S.proj (hD.developedSimplex_smul hu hδ γ t)).trans
    (S.proj_apply_of_mem γ.2 _)

/-- **Values on the smeared cycle.**  A map of singular chains that vanishes on the cycles modulo a
set about the singular locus vanishes on the smeared simplex. -/
theorem sum_mul_value_eq_zero {r r₁ η d : ℝ} {cell : LiftedSpace h → Set (LiftedSpace h)}
    {F : Set (LiftedSpace h)} {x : Fin 4 → Canon.UpperHalfSpace3}
    {T : Finset (Fin 4 → LiftedSpace h)} (hc : IsCellCover S.Γ (depth h) r η cell)
    (hD : IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h))
    (hη : 0 ≤ η) (hd : 0 < d) (hdr : 2 * (d + 2 * η) < r) (hr : r + d + 3 * η ≤ r₁)
    (hF : ∀ e, ∃! γ : S.Γ, γ • e ∈ F) (hx : ∀ i j, dist (x i) (x j) ≤ d)
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ) {A : Set ↥Kᶜ}
    {W : SChain ↥Kᶜ 3 →ₗ[ℤ] ℝ}
    (hW : ∀ z, (∀ τ ∈ (sbdry ↥Kᶜ 2 z).support, range τ ⊆ A) → W z = 0)
    (hA : ∀ p : LiftedSpace h, depth h p < r₁ + d + 2 * η → S.proj p ∈ A) :
    ∑ κ ∈ T, (cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) x κ -
        cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) (mirror x) κ) *
      W (Finsupp.single (coverSimplex dev κ) 1) = 0 := by
  classical
  obtain ⟨b, hbA, hb⟩ := exists_primitive hW
  let β : (Fin 3 → LiftedSpace h) → ℝ := fun u =>
    if (∀ i j, dist (u i) (u j) ≤ d + 2 * η) ∧ ∀ i, 2 * (d + 2 * η) < depth h (u i) then
      b (Finsupp.single (coverSimplex dev u) 1) else 0
  have key := hc.sum_cellWeight_mul_boundary hD (by linarith) hr hF hx hT (β := β) (by linarith)
    (fun γ u => ?_) fun u hu => ?_
  · refine Eq.trans (Finset.sum_congr rfl fun κ hκ => ?_) key
    congr 1
    have hκ' := ((hT κ).1 hκ).2
    have hdeep : ∀ i, 2 * (d + 2 * η) < depth h (κ i) := fun i =>
      hdr.trans_le (hc.le_of_nonempty _ (hκ'.1 i))
    rw [hb, sbdry_single, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
    push_cast
    congr 1
    refine Eq.trans ?_ (if_pos ⟨fun _ _ => hκ'.2 _ _, fun _ => hdeep _⟩).symm
    exact congrArg (fun σ : C(Splx 2, LiftedSpace h) => b (Finsupp.single
      ((CompleteStructure.IsCuspCoordinates.projMap S).comp σ) 1))
        (hD.developedSimplex_comp_face hκ'.2 hdeep i)
  · simp only [β, Pi.smul_apply, hD.dist_smul, hD.smul_eq]
    split_ifs with hu
    swap
    · rfl
    exact congrArg (fun σ => b (Finsupp.single σ 1)) (coverSimplex_smul hD hu.1 hu.2 γ)
  · simp only [β]
    split_ifs with hu'
    swap
    · rfl
    refine hbA _ ?_
    rintro _ ⟨t, rfl⟩
    refine hA _ ?_
    exact (hD.le_add_dist _ (u 0)).trans_lt ((add_lt_add_of_lt_of_le (hu 0)
      ((hD.apply_developedSimplex hu'.1 hu'.2 t).2 0)).trans_eq (add_assoc _ _ _).symm)

end RefinedNotions
