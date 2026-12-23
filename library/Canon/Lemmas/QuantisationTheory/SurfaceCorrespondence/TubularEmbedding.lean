/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube
import Canon.Lemmas.KTheory.FHT.ExpWitness
import Canon.Lemmas.KTheory.FHT.Projection
import Canon.Lemmas.KTheory.FHT.Tube

/-!
# An injective tubular map of a surface

For a compact group of matrices and every surface with outgoing circles the correspondence has an
equivariant tubular map, with the scales `ε / (1 + ‖A‖)`.  For small scales it is injective, by the
uniform tubular neighbourhood of the group and the injectivity of the exponential near zero.

## Main results

* `QuantisationTheory.SurfaceCorrespondence.tubularMap`: the map.
* `QuantisationTheory.SurfaceCorrespondence.injective_tubularMap`: it is injective for small scales.
-/

noncomputable section

open Topology Module Set NormedSpace KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace QuantisationTheory.SurfaceCorrespondence

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

/-- The scale of a normal matrix. -/
def scale (ε : ℝ) (A : MatrixConj G) : ℝ :=
  ε / (1 + ‖A.out‖)

theorem scale_smul (ε : ℝ) (u : G) (A : MatrixConj G) : scale ε (u • A) = scale ε A := by
  rw [scale, norm_smul_out, scale]

theorem scale_pos {ε : ℝ} (hε : 0 < ε) (A : MatrixConj G) : 0 < scale ε A :=
  div_pos hε (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))

theorem continuous_scale (ε : ℝ) : Continuous (scale ε : MatrixConj G → ℝ) :=
  continuous_const.div (continuous_const.add (continuous_norm.comp
    (continuous_id : Continuous fun A : MatrixConj G => (A.out : Matrix n n ℂ))))
    fun _ => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne'

/-- The part of a normal matrix across the group, squeezed. -/
def across (π : MatrixConj G →ₗ[ℝ] AdjointSpace G) (ε : ℝ) (A : MatrixConj G) : Matrix n n ℂ :=
  scale ε A • (A.out - (π A).out.out)

/-- The tubular map of a surface for a projection and two radii. -/
def tubularFun [CompactSpace G] (π : MatrixConj G →ₗ[ℝ] AdjointSpace G) (ε δ : ℝ)
    (y : SuspendedConnection G g p m d × SourceNormal G g p m d) :
    CirclePower G d (m + 1) × TargetNormal G g p m d :=
  (fun i => ((Fin.cons (Conjugation.mk
        (y.1.1.headHolonomy * expGroup (squeeze δ (liePoint y.2.out.2.1))))
        (fun k => Conjugation.mk (y.1.1.tailHolonomy k)) : Fin (m + 1) → Conjugation G) i,
      WithTrivialAction.mk (y.2.out.2.2.out (.inr (.inl i)))),
    fun s => MatrixConj.mk
      ((1 + across π ε (y.2.out.1 s)) * toMatrix G (y.1.1.transport s)),
    Along.mk _ (fun s => scale ε (y.2.out.1 s) • π (y.2.out.1 s),
      WithTrivialAction.mk fun s => Sum.elim (fun h => y.2.out.2.2.out (.inl h))
        (Sum.elim (fun i => y.1.2.out i) fun k => y.2.out.2.2.out (.inr (.inr k))) s))

theorem continuous_tubularFun [CompactSpace G] (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
    (hπc : Continuous π) (ε δ : ℝ) :
    Continuous (tubularFun (g := g) (p := p) (m := m) (d := d) π ε δ) := by
  have hA : ∀ s, Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
      y.2.out.1 s := fun s => (continuous_apply s).comp (continuous_fst.comp continuous_snd)
  have hB : Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
      liePoint y.2.out.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hx : ∀ s, Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
      y.1.1.transport s := fun s => (continuous_apply s).comp
    (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have he : ∀ i, Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
      y.2.out.2.2.out i := fun i => (continuous_apply i).comp
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  refine (continuous_pi fun i => Continuous.prodMk ?_ (he _)).prodMk
    ((continuous_pi fun s => ?_).prodMk
      ((continuous_pi fun s => ?_).prodMk (continuous_pi fun s => ?_)))
  · induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact (SurfaceConnection.continuous_headHolonomy.comp
        (continuous_fst.comp continuous_fst)).mul
          (continuous_expGroup.comp (continuous_squeeze.comp hB))
    | succ k =>
      simp only [Fin.cons_succ]
      exact (continuous_apply k).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
  · have hAo : Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
        ((y.2.out.1 s).out : Matrix n n ℂ) := hA s
    have hπo : Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
        ((π (y.2.out.1 s)).out.out : Matrix n n ℂ) :=
      (continuous_subtype_val : Continuous fun X : lieSubmodule G => (X : Matrix n n ℂ)).comp
        (hπc.comp (hA s) :)
    exact (continuous_const.add (((continuous_scale ε).comp (hA s)).smul (hAo.sub hπo))).mul
      (continuous_toMatrix.comp (hx s))
  · have hπl : Continuous fun y : SuspendedConnection G g p m d × SourceNormal G g p m d =>
        liePoint (π (y.2.out.1 s)) := hπc.comp (hA s)
    exact (((continuous_scale ε).comp (hA s)).smul hπl :)
  · rcases s with h | i | k
    exacts [he _, (continuous_apply i).comp (continuous_snd.comp continuous_fst), he _]

set_option synthInstance.maxHeartbeats 100000 in
theorem tubularFun_smul [CompactSpace G] (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
    (hπ : ∀ (u : G) A, π (u • A) = u • π A) (ε δ : ℝ) (u : Fin (m + 1) → G)
    (y : SuspendedConnection G g p m d × SourceNormal G g p m d) :
    tubularFun π ε δ (u • y) = u • tubularFun π ε δ y := by
  refine Prod.ext (funext fun i => Prod.ext ?_ rfl)
    (Prod.ext (funext fun s => ?_) (Prod.ext (funext fun s => ?_) (funext fun s => ?_)))
  · induction i using Fin.cases with
    | zero =>
      change (u • y.1.1).headHolonomy * expGroup (squeeze δ (liePoint (u 0 • y.2.out.2.1))) =
        u 0 * (y.1.1.headHolonomy * expGroup (squeeze δ (liePoint y.2.out.2.1))) * (u 0)⁻¹
      have h := mk_expGroup_smul (u 0) (adjointPoint (squeeze δ (liePoint y.2.out.2.1)))
      rw [← adjointPoint_squeeze_smul] at h
      replace h : expGroup (squeeze δ (liePoint (u 0 • y.2.out.2.1))) =
          u 0 * expGroup (squeeze δ (liePoint y.2.out.2.1)) * (u 0)⁻¹ := h
      rw [SurfaceConnection.headHolonomy_smul, h]
      group
    | succ k => rfl
  · change (1 + across π ε (u 0 • y.2.out.1 s)) *
        toMatrix G (u 0 * y.1.1.transport s * (u (slotEnd s))⁻¹) =
      toMatrix G (u 0) * ((1 + across π ε (y.2.out.1 s)) * toMatrix G (y.1.1.transport s)) *
        star (toMatrix G (u (slotEnd s)))
    have e : across π ε (u 0 • y.2.out.1 s) =
        toMatrix G (u 0) * across π ε (y.2.out.1 s) * star (toMatrix G (u 0)) := by
      rw [across, across, scale_smul, hπ, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
      rfl
    rw [e, ConjugationTwisting.toMatrix_mul, ConjugationTwisting.toMatrix_mul,
      ConjugationTwisting.toMatrix_inv]
    simp only [mul_add, add_mul, one_mul, mul_assoc]
    congr 1
    rw [← mul_assoc (star (toMatrix G (u 0))), star_toMatrix_mul, one_mul]
  · change scale ε (u 0 • y.2.out.1 s) • π (u 0 • y.2.out.1 s) =
      u 0 • (scale ε (y.2.out.1 s) • π (y.2.out.1 s))
    rw [scale_smul, hπ, adjoint_smul_comm]
  · rcases s with h | i | k <;> rfl

set_option synthInstance.maxHeartbeats 100000 in
/-- The tubular map as an equivariant map. -/
def tubularMap [CompactSpace G] (π : MatrixConj G →ₗ[ℝ] AdjointSpace G) (hπc : Continuous π)
    (hπ : ∀ (u : G) A, π (u • A) = u • π A) (ε δ : ℝ) :
    EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d) :=
  ⟨⟨tubularFun π ε δ, continuous_tubularFun π hπc ε δ⟩, tubularFun_smul π hπ ε δ⟩

/-- The projection read on matrices. -/
def projMatrix (π : MatrixConj G →ₗ[ℝ] AdjointSpace G) : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ where
  toFun A := (π (MatrixConj.mk A)).out.out
  map_add' A B := congrArg (fun X : AdjointSpace G => X.out.out)
    (map_add π (MatrixConj.mk A) (MatrixConj.mk B))
  map_smul' c A := congrArg (fun X : AdjointSpace G => X.out.out)
    (map_smul π c (MatrixConj.mk A))

/-- For small radii the tubular map is injective. -/
theorem injective_tubularMap [CompactSpace G] (π : MatrixConj G →ₗ[ℝ] AdjointSpace G)
    (h₁ : ∀ A : AdjointSpace G, π A.out = A) (hπ : ∀ (u : G) A, π (u • A) = u • π A) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
      Function.Injective (tubularFun (g := g) (p := p) (m := m) (d := d) π ε δ) := by
  set C : ℝ := ‖LinearMap.toContinuousLinearMap (projMatrix π)‖ with hC
  have hPC : ∀ A, ‖projMatrix π A‖ ≤ C * ‖A‖ := fun A =>
    (LinearMap.toContinuousLinearMap (projMatrix π)).le_opNorm A
  obtain ⟨η, hη, htube⟩ := exists_tube (G := G) (norm_nonneg _ : (0 : ℝ) ≤ C)
  obtain ⟨δ, hδ, hinj⟩ := exists_injOn_expGroup_ball (G := G)
  have hC1 : 0 < 1 + C := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
  refine ⟨η / (2 * (1 + C)), δ, by positivity, hδ, fun y y' h => ?_⟩
  set ε := η / (2 * (1 + C)) with hεd
  have hε : 0 < ε := by positivity
  have hsmall : ∀ (x : G) (A : MatrixConj G),
      ‖(x⁻¹ • MatrixConj.mk (across π ε A) : MatrixConj G).out‖ < η := fun x A => by
    rw [norm_smul_out]
    change ‖scale ε A • (A.out - (π A).out.out)‖ < η
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos hε A)]
    have h2 : ‖A.out - (π A).out.out‖ ≤ (1 + C) * ‖A.out‖ :=
      (norm_sub_le _ _).trans ((add_le_add le_rfl (hPC A.out)).trans (le_of_eq (by ring)))
    have h3 : 0 < 1 + ‖A.out‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (scale_pos hε A).le) ?_
    have h4 : ε * (1 + C) = η / 2 := by
      rw [hεd]
      field_simp
    rw [scale, div_mul_eq_mul_div, div_lt_iff₀ h3]
    nlinarith [norm_nonneg A.out]
  have hker : ∀ (x : G) (A : MatrixConj G),
      projMatrix π (x⁻¹ • MatrixConj.mk (across π ε A) : MatrixConj G).out = 0 := fun x A => by
    have h0 : π (MatrixConj.mk (across π ε A)) = 0 := by
      change π (scale ε A • (A - (π A).out)) = 0
      rw [map_smul, map_sub, h₁, sub_self, smul_zero]
    change (π (x⁻¹ • MatrixConj.mk (across π ε A))).out.out = 0
    rw [hπ, h0]
    change toMatrix G x⁻¹ * (0 : Matrix n n ℂ) * star (toMatrix G x⁻¹) = 0
    rw [mul_zero, zero_mul]
  have hfix : ∀ A ∈ lieSubmodule G, projMatrix π A = A := fun A hA =>
    congrArg (fun X : AdjointSpace G => X.out.out) (h₁ (adjointPoint ⟨A, hA⟩))
  have hmove : ∀ (x : G) (W : Matrix n n ℂ),
      toMatrix G x * (1 + (x⁻¹ • MatrixConj.mk W : MatrixConj G).out) =
        (1 + W) * toMatrix G x := fun x W => by
    change toMatrix G x * (1 + toMatrix G x⁻¹ * W * star (toMatrix G x⁻¹)) = _
    rw [ConjugationTwisting.toMatrix_inv, star_star, mul_add, mul_one, add_mul, one_mul,
      ← mul_assoc, ← mul_assoc, toMatrix_mul_star, one_mul]
  obtain ⟨hfst, hM, hL, hE⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨congrArg Prod.fst h, congrArg (fun q => q.2.1) h, congrArg (fun q => q.2.2.out.1) h,
      congrArg (fun q => q.2.2.out.2) h⟩
  have hslot : ∀ s, y.1.1.transport s = y'.1.1.transport s ∧ y.2.out.1 s = y'.2.out.1 s :=
    fun s => by
    have hs : (1 + across π ε (y.2.out.1 s)) * toMatrix G (y.1.1.transport s) =
        (1 + across π ε (y'.2.out.1 s)) * toMatrix G (y'.1.1.transport s) := congrFun hM s
    rw [← hmove, ← hmove] at hs
    obtain ⟨hx, hD⟩ := htube (projMatrix π) hfix hPC _ _ _ _ (hker _ _) (hker _ _) (hsmall _ _)
      (hsmall _ _) hs
    rw [← hx] at hD
    have hW : across π ε (y.2.out.1 s) = across π ε (y'.2.out.1 s) :=
      (MulAction.injective (α := G) (β := MatrixConj G) _ hD : _)
    have hl : scale ε (y.2.out.1 s) • π (y.2.out.1 s) =
        scale ε (y'.2.out.1 s) • π (y'.2.out.1 s) := congrFun hL s
    have hl' : scale ε (y.2.out.1 s) • (π (y.2.out.1 s)).out.out =
        scale ε (y'.2.out.1 s) • (π (y'.2.out.1 s)).out.out :=
      congrArg (fun X : AdjointSpace G => X.out.out) hl
    refine ⟨hx, injective_squeeze (E := Matrix n n ℂ) hε ?_⟩
    change scale ε (y.2.out.1 s) • (y.2.out.1 s).out = scale ε (y'.2.out.1 s) • (y'.2.out.1 s).out
    have := congrArg₂ (· + ·) hW hl'
    simpa only [across, smul_sub, sub_add_cancel] using this
  have htail : ∀ k, y.1.1.tailHolonomy k = y'.1.1.tailHolonomy k := fun k =>
    congrArg Prod.fst (congrFun hfst k.succ)
  have hconn : y.1.1 = y'.1.1 := Prod.ext (funext fun s => (hslot s).1) (funext htail)
  have hB : y.2.out.2.1 = y'.2.out.2.1 := by
    have h0 : y.1.1.headHolonomy * expGroup (squeeze δ (liePoint y.2.out.2.1)) =
        y'.1.1.headHolonomy * expGroup (squeeze δ (liePoint y'.2.out.2.1)) := by
      have h' := congrArg Prod.fst (congrFun hfst 0)
      simp only [tubularFun, Fin.cons_zero] at h'
      exact h'
    rw [hconn] at h0
    exact (injective_squeeze hδ (hinj (mem_ball_zero_iff.2 (norm_squeeze_lt hδ _))
      (mem_ball_zero_iff.2 (norm_squeeze_lt hδ _)) (mul_left_cancel h0)) : _)
  refine Prod.ext (Prod.ext hconn (funext fun i => congrFun hE (.inr (.inl i))))
    (Prod.ext (funext fun s => (hslot s).2) (Prod.ext hB (funext fun i => ?_)))
  rcases i with h' | i | k
  exacts [congrFun hE (.inl h'), congrArg Prod.snd (congrFun hfst i), congrFun hE (.inr (.inr k))]

/-- Charts of a finite product. -/
theorem hasModel_pi {ι : Type*} [Finite ι] {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    (h : HasModel X F) : HasModel (ι → X) (ι → F) := fun q => by
  choose φ hφ using h
  exact ⟨OpenPartialHomeomorph.pi fun i => φ (q i), fun i _ => hφ (q i)⟩

end QuantisationTheory.SurfaceCorrespondence

end
