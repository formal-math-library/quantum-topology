/-
Comparisons along the projection from a product with the line that are bijective on sets with
interval fibres.
-/
import Canon.Lemmas.MicrolocalSheaf.Estimates.ConvexDeformation
import Canon.Lemmas.MicrolocalSheaf.Estimates.Localisation

/-!
# Systems with interval fibres

For a system `A` on `E` and a system `B` on `E × ℝ` with a comparison along the projection that is
bijective on open sets over `O × J` with nonempty interval fibres, as for the inverse image of a
sheaf (also cut off by `J`), the regions of a controlled strip family in `O × J` have the
cohomology of the product of the base.

## Main definitions

* `TopCat.CohomologicalSystem.Comparison.IsFibrewiseBijective`.

## Main results

* `TopCat.CohomologicalSystem.resBijective_region`.
-/

universe v w u

open TopologicalSpace Set Function Microlocal.Estimates

noncomputable section

namespace TopCat.CohomologicalSystem

variable {E : Type u} [TopologicalSpace E] {A : CohomologicalSystem.{w} E}
  {B : CohomologicalSystem.{v} (E × ℝ)}

/-- On open sets over `V` inside `E × J` whose fibres over the points of `V` are nonempty intervals
the comparison followed by restriction is bijective, for `V` inside `O`. -/
def Comparison.IsFibrewiseBijective (φ : Comparison A B ContinuousMap.fst) (O : Opens E)
    (J : Opens ℝ) : Prop :=
  ∀ (i : ℤ) (V : Opens E), V ≤ O → ∀ (D : Opens (E × ℝ)) (h : D ≤ Opens.comap ContinuousMap.fst V),
    D ≤ Opens.comap ContinuousMap.snd J →
      (∀ x ∈ V, ∃ u, (x, u) ∈ D) → (∀ x, {u | (x, u) ∈ D}.OrdConnected) →
        Bijective fun a : A.H i V => B.res i h (φ.app i V a)

variable {φ : Comparison A B ContinuousMap.fst} {O : Opens E} {J : Opens ℝ}

/-- Restriction between sets with interval fibres over `V` and `V₀` is bijective as soon as
restriction from `V` to `V₀` is. -/
theorem Comparison.IsFibrewiseBijective.resBijective (hφ : φ.IsFibrewiseBijective O J)
    {V V₀ : Opens E} (hVO : V ≤ O) {hV : V₀ ≤ V} (hA : A.ResBijective hV) {D D₀ : Opens (E × ℝ)}
    (hD : D ≤ Opens.comap ContinuousMap.fst V) (hD₀ : D₀ ≤ Opens.comap ContinuousMap.fst V₀)
    (hDJ : D ≤ Opens.comap ContinuousMap.snd J) (hne : ∀ x ∈ V, ∃ u, (x, u) ∈ D) (hne₀ : ∀ x ∈ V₀, ∃ u, (x, u) ∈ D₀)
    (hc : ∀ x, {u | (x, u) ∈ D}.OrdConnected) (hc₀ : ∀ x, {u | (x, u) ∈ D₀}.OrdConnected)
    (hle : D₀ ≤ D) : B.ResBijective hle := by
  intro i
  have hsq : (fun a => B.res i hle (B.res i hD (φ.app i V a))) =
      (fun a => B.res i hD₀ (φ.app i V₀ a)) ∘ ⇑(A.res i hV) := funext fun a => by
    simp [φ.app_res, B.res_res]
  refine (Bijective.of_comp_iff _ (hφ i V hVO D hD hDJ hne hc)).1 ?_
  show Bijective fun a => B.res i hle (B.res i hD (φ.app i V a))
  rw [hsq]
  exact (hφ i V₀ (hV.trans hVO) D₀ hD₀ (hle.trans hDJ) hne₀ hc₀).comp (hA i)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : CohomologicalSystem.{w} E}
  {B : CohomologicalSystem.{v} (E × ℝ)} {φ : Comparison A B ContinuousMap.fst} {O : Opens E}
  {J : Opens ℝ} {C : Set (E × (E →L[ℝ] ℝ))} {N : WithTop ℕ∞}

/-- The region of a controlled family restricts bijectively to the product of its base. -/
theorem resBijective_region (hA : A.IsDeformationInvariant) (hC : A.IsNonCharacteristic N C)
    (hN : N ≠ 0) (hB : B.IsContinuous) (hφ : φ.IsFibrewiseBijective O J) {S : StripFamily E}
    (hS : S.IsControlled N C) (hSO : S.B ≤ O) (hSJ : Ioo S.α S.β ⊆ J) :
    ∃ h : slab S.base S.α S.β ≤ S.region, B.ResBijective h := by
  refine S.induction (fun D D₀ => ∃ h : D₀ ≤ D, B.ResBijective h) ?_ ?_ ?_
  · intro u hu t ht a b ha hab hb
    obtain ⟨K, hK, hKB, hagree⟩ := hS.exists_compact
    have hα : S.α ∈ Icc S.α S.β := ⟨le_rfl, S.α_lt_β.le⟩
    have htT : t ∈ Icc 0 S.T := ⟨ht.1, ht.2.trans (by linarith [S.T_pos])⟩
    have hbase : S.base ≤ below S.B (S.slice u t) := S.base_le hu ht.2
    obtain ⟨hle, hbij⟩ := hC.resBijective_of_segment hA hN hK hKB
      (hS.contDiffOn S.α hα S.T) (hS.contDiffOn u hu t)
      (fun x hx hneg => ((mem_below (S.continuousOn_slice hu t)).1
        (hbase ((mem_below (S.continuousOn_slice hα S.T)).2 ⟨hx, hneg⟩))).2)
      (fun x hx h₀ h₁ => by
        by_contra hxK
        rw [hagree x hx hxK S.α hα u hu S.T t] at h₀
        linarith)
      (fun x hx c hc _ => hS.segment_mem x (hKB hx) S.α hα u hu S.T ⟨S.T_pos.le, le_rfl⟩ t htT c hc)
    have hne : ∀ (R : Opens E), ∀ x ∈ R, ∃ v, (x, v) ∈ slab R a b := fun R x hx =>
      ⟨(a + b) / 2, hx, by linarith, by linarith⟩
    have hc' : ∀ (R : Opens E) x, {v | (x, v) ∈ slab R a b}.OrdConnected := fun R x => by
      by_cases hx : x ∈ R
      · rw [show {v | (x, v) ∈ slab R a b} = Ioo a b from Set.ext fun v => and_iff_right hx]
        exact ordConnected_Ioo
      · rw [show {v | (x, v) ∈ slab R a b} = ∅ from Set.eq_empty_iff_forall_notMem.2
          fun v hv => hx hv.1]
        exact ordConnected_empty
    exact ⟨slab_mono hle le_rfl le_rfl, hφ.resBijective ((below_le _ _).trans hSO) hbij
      (fun p (hp : p ∈ slab _ a b) => hp.1) (fun p (hp : p ∈ slab _ a b) => hp.1)
      (fun p (hp : p ∈ slab _ a b) => hSJ ⟨ha.trans_lt hp.2.1, hp.2.2.trans_le hb⟩)
      (hne _) (hne _) (hc' _) (hc' _) _⟩
  · rintro D D' D₀ D₀' - - ⟨h₁, hb₁⟩ ⟨h₂, hb₂⟩ ⟨h₃, hb₃⟩
    exact ⟨sup_le_sup h₁ h₂, hb₁.sup hb₂ hb₃⟩
  · intro D D₀ hmono hle h
    exact ⟨(hle 0).trans (le_iSup D 0), hB.resBijective_iSup hmono hle fun n => (h n).2⟩

end TopCat.CohomologicalSystem
