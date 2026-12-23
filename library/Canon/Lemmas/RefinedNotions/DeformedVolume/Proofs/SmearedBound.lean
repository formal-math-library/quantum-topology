/-
The representation volume of a cone metric of small angle.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.AxisCusps
import Canon.Lemmas.RefinedNotions.DeformedVolume.Basic
import Canon.Lemmas.RefinedNotions.DeformedVolume.FarVolume
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.CellMasses
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.VolumeBound
import Canon.Manifold3.GromovNorm.Proofs.Smearing.RegularVolume

/-!
# The representation volume of a cone metric of small angle

Over a cone metric of small angle copies of a large simplex, weighted by the volume that they start
from, have almost maximal volume unless they come near the singular locus, and few of them do.  So
the holonomy of the metric has almost the volume of the complete structure of the complement.

Route: Thurston's smearing, with the simplices developed near a vertex far from the axes.

## Main results

* `RefinedNotions.mul_abs_le_of_angle_le`: **a lower bound for the volume of the holonomy**.
* `RefinedNotions.exists_forall_mul_abs_le`: the same for all cone metrics of small angle.
-/

noncomputable section

open Set Metric MeasureTheory Topology
open Hyperbolic Hyperbolic.Branched Hyperbolic.CompleteStructure FiniteTypeFoundations
  KashaevVolumeConjecture Manifold3.GromovThurston
open Canon.UpperHalfSpace3 (lorentzPoint straightVolume)
open Hyperbolic.UpperHalfSpace (toOther)
open scoped MatrixGroups OnePoint ENNReal

namespace RefinedNotions

/-- What holds for the volumes of all simplices near a simplex holds for the volumes of the
simplices near its copies, up to the sign for a mirror image. -/
theorem forall_near_copy {x : Fin 4 → Canon.UpperHalfSpace3} {η : ℝ} {P : ℝ → Prop}
    (hx : ∀ w : Fin 4 → Canon.UpperHalfSpace3, (∀ i, dist (w i) (x i) ≤ η) →
      P (straightVolume fun i => lorentzPoint (w i)))
    (g : SL(2, ℂ)) (y : Fin 4 → Canon.UpperHalfSpace3) :
    ((∀ i, dist (g • x i) (y i) ≤ η) → P (straightVolume fun i => lorentzPoint (y i))) ∧
    ((∀ i, dist (g • mirror x i) (y i) ≤ η) →
      P (-straightVolume fun i => lorentzPoint (y i))) := by
  have hg : ∀ (g : SL(2, ℂ)) (y : Fin 4 → Canon.UpperHalfSpace3),
      straightVolume (fun i => lorentzPoint (g • y i)) =
        straightVolume fun i => lorentzPoint (y i) := fun g y =>
    (congrArg straightVolume
      (funext fun i => Canon.UpperHalfSpace3.lorentzPoint_smul g (y i))).trans
        (Canon.UpperHalfSpace3.straightVolume_congr g _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← hg g⁻¹]
    refine hx _ fun i => ?_
    rw [← dist_smul g, smul_inv_smul, dist_comm]
    exact h i
  · have h1 := hx (mirror fun i => g⁻¹ • y i) fun i => ?_
    · have e : (fun i => lorentzPoint (mirror (fun i => g⁻¹ • y i) i)) =
          fun i => Canon.UpperHalfSpace3.flipLast (lorentzPoint (g⁻¹ • y i)) :=
        funext fun i => (Canon.UpperHalfSpace3.lorentzPoint_conjugation _).trans
          (Canon.UpperHalfSpace3.flipLast_apply _).symm
      rwa [e, Canon.UpperHalfSpace3.straightVolume_flipLast
        fun i => Canon.UpperHalfSpace3.lorentzPoint_timelike _, hg] at h1
    · show dist (Canon.UpperHalfSpace3.conjugation (g⁻¹ • y i)) (x i) ≤ η
      rw [← Canon.UpperHalfSpace3.conjugation.dist_eq, dist_comm, ← dist_smul g]
      have e : Canon.UpperHalfSpace3.conjugation
          (Canon.UpperHalfSpace3.conjugation (g⁻¹ • y i)) = g⁻¹ • y i :=
        Canon.UpperHalfSpace3.conjugation.apply_symm_apply _
      rw [e, smul_inv_smul]
      exact h i

/-- **Copies of a large simplex have almost maximal volume**, also after a small change. -/
theorem exists_simplex_forall_near {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin 4 → Canon.UpperHalfSpace3, ∃ η > 0,
      ∀ (g : SL(2, ℂ)) (y : Fin 4 → Canon.UpperHalfSpace3),
      ((∀ i, dist (g • x i) (y i) ≤ η) →
        v3 - ε ≤ straightVolume fun i => lorentzPoint (y i)) ∧
      ((∀ i, dist (g • mirror x i) (y i) ≤ η) →
        straightVolume (fun i => lorentzPoint (y i)) ≤ -(v3 - ε)) := by
  obtain ⟨-, -, x, -, η, hη, hx⟩ := exists_regular_forall_near_straightVolume_gt hε 0
  exact ⟨x, η, hη, fun g y => (forall_near_copy (P := fun t => v3 - ε ≤ t)
    (fun w hw => (hx w hw).le) g y).imp_right fun h hy => le_neg_of_le_neg (h hy)⟩

/-- Points of different axes are far from each other. -/
theorem mem_component_of_dist_lt {E Y : Type*} [TopologicalSpace E] [MetricSpace Y]
    [CompleteSpace Y] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {Sing : Set Y}
    {π : E → Y} {h : IsLiftCover π} (hrange : range π = Singᶜ) (hcompact : IsCompact Sing) {θ R : ℝ}
    (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, C.angle = θ ∧ MeridianFree C π) (hR : 10000 ≤ R)
    (hθ0 : 0 < θ) (hθ : θ ≤ Real.exp (-R) / 10) {x x' : UniformSpace.Completion (LiftedSpace h)}
    (hx : x ∈ singularSet h) (hx' : x' ∈ singularSet h) (hd : dist x x' < 2 * R) :
    x' ∈ connectedComponentIn (singularSet h) x := by
  obtain ⟨dev, hdev⟩ := exists_dev h
  obtain ⟨En, t₁, hEn, hcar, hrad⟩ := exists_isEndSystem hrange hcompact hS hR hθ0 hθ hdev
  let i : axes h := ⟨_, x, hx, rfl⟩
  let j : axes h := ⟨_, x', hx', rfl⟩
  by_contra hne
  have hij : i ≠ j := fun hij => hne <| by
    have h1 : connectedComponentIn (singularSet h) x = connectedComponentIn (singularSet h) x' :=
      congrArg Subtype.val hij
    exact h1 ▸ mem_connectedComponentIn hx'
  have h1 := hEn.radius_add_le_dist (isHypBall_completion hrange fun y hy =>
    (hS y hy).imp fun C hC => hC.2) hij (a := x) (b := x')
    (by rw [hcar]; exact mem_connectedComponentIn hx)
    (by rw [hcar]; exact mem_connectedComponentIn hx')
  linarith [hrad i, hrad j]

/-- A group that acts freely has a set of representatives. -/
theorem exists_existsUnique_smul_mem {Γ E : Type*} [Group Γ] [MulAction Γ E]
    (hfree : ∀ (γ : Γ) (p : E), γ • p = p → γ = 1) : ∃ F : Set E, ∀ e, ∃! γ : Γ, γ • e ∈ F := by
  let r : E → E := fun e => Quotient.out (Quotient.mk'' e : MulAction.orbitRel.Quotient Γ E)
  have hr : ∀ (γ : Γ) e, r (γ • e) = r e := fun γ e =>
    congrArg Quotient.out (Quotient.sound' (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩))
  refine ⟨range r, fun e => ?_⟩
  obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact' (Quotient.out_eq'
    (Quotient.mk'' e : MulAction.orbitRel.Quotient Γ E)))
  have hγ' : γ • e = r e := hγ
  refine ⟨γ, ⟨e, hγ'.symm⟩, fun γ' ⟨e', he'⟩ => ?_⟩
  have h1 : r e = γ' • e := by
    have h2 : r (r e') = r e' := congrArg Quotient.out (Quotient.out_eq' _)
    rw [← he', ← h2, he', hr]
  have h3 := hfree (γ⁻¹ * γ') e (by rw [mul_smul, ← h1, ← hγ', inv_smul_smul])
  rw [inv_mul_eq_one] at h3
  exact h3.symm

section Masses

variable {Γ E : Type*} [Group Γ] [MetricSpace E] [MulAction Γ E] {D : E → Canon.UpperHalfSpace3}
  {δ : E → ℝ} {r r₁ η d : ℝ} {cell : E → Set E} {F : Set E} {x : Fin 4 → Canon.UpperHalfSpace3}
  {T : Finset (Fin 4 → E)}

open Classical in
/-- **Few of the weighted tetrahedra meet the tubes**, if there are few cells in a shell. -/
theorem IsCellCover.mul_sum_cellWeight_le (hc : IsCellCover Γ δ r η cell)
    (h : IsDevelopedSpace Γ D δ) (h0 : 0 < r) (hηr : η ≤ r) (hr : r + d + 3 * η ≤ r₁)
    (hd : 0 ≤ d + 2 * η) (hF : ∀ e, ∃! γ : Γ, γ • e ∈ F) (hx : ∀ i j, dist (x i) (x j) ≤ d)
    (hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ) {n : ℝ} (hn : 0 ≤ n)
    (hmass : n * ∑ e ∈ (hc.finite_fundamental hF).toFinset with r₁ ≤ δ e ∧ δ e < r₁ + d + 2 * η,
        Canon.UpperHalfSpace3.hyperbolicMeasure.real (D '' cell e) ≤
      ∑ e ∈ (hc.finite_fundamental hF).toFinset with r₁ + d + 2 * η ≤ δ e,
        Canon.UpperHalfSpace3.hyperbolicMeasure.real (D '' cell e))
    (hpos : 0 < ∑ e ∈ (hc.finite_fundamental hF).toFinset with r₁ + d + 2 * η ≤ δ e,
      Canon.UpperHalfSpace3.hyperbolicMeasure.real (D '' cell e)) :
    n * ∑ κ ∈ T with (∃ i, δ (κ i) < r₁) ∧ ∃ i, ¬δ (κ i) < r₁,
        (cellWeight (fun e => D '' cell e) x κ + cellWeight (fun e => D '' cell e) (mirror x) κ) ≤
      4 * ∑ κ ∈ T with ∀ i, ¬δ (κ i) < r₁,
        (cellWeight (fun e => D '' cell e) x κ + cellWeight (fun e => D '' cell e) (mirror x) κ) ∧
    0 < ∑ κ ∈ T with ∀ i, ¬δ (κ i) < r₁,
      (cellWeight (fun e => D '' cell e) x κ + cellWeight (fun e => D '' cell e) (mirror x) κ) := by
  set W : (Fin 4 → E) → ℝ := fun κ =>
    cellWeight (fun e => D '' cell e) x κ + cellWeight (fun e => D '' cell e) (mirror x) κ
  have hW : ∀ κ, 0 ≤ W κ := fun κ => add_nonneg measureReal_nonneg measureReal_nonneg
  obtain ⟨c, hc0, hhaar⟩ := exists_haar_eq
  set t := (hc.finite_fundamental hF).toFinset
  -- the weights with one vertex in given cells
  have hsum : ∀ (P : ℝ → Prop) [DecidablePred P], (∀ s, P s → r₁ ≤ s) → ∀ j,
      ∑ κ ∈ T with P (δ (κ j)), W κ = 2 * c * ∑ e ∈ t with P (δ e),
        Canon.UpperHalfSpace3.hyperbolicMeasure.real (D '' cell e) := fun P _ hP j => by
    have hu : ∀ y ∈ ({x, mirror x} : Set (Fin 4 → Canon.UpperHalfSpace3)),
        ∑ κ ∈ T with P (δ (κ j)), cellWeight (fun e => D '' cell e) y κ =
          c * ∑ e ∈ t with P (δ e),
            Canon.UpperHalfSpace3.hyperbolicMeasure.real (D '' cell e) := fun y hy => by
      have h1 := hc.sum_cellWeight_mul h h0 hr hF (dist_le_of_mem hx hy) hT
        (u := fun e => if P (δ e) then 1 else 0) hηr (fun γ e => by rw [h.smul_eq])
        (fun e he => if_neg fun h2 => he.not_ge (hP _ h2)) j
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => hhaar _ _ ((hc.isCellFamily h hηr).measurableSet e)
    simp only [W]
    rw [Finset.sum_add_distrib, hu x (Or.inl rfl), hu _ (Or.inr rfl)]
    ring
  have hδ : ∀ κ ∈ T, ∀ i j, δ (κ j) ≤ δ (κ i) + (d + 2 * η) := fun κ hκ i j =>
    (h.le_add_dist _ _).trans (add_le_add_right (((hT κ).1 hκ).2.2 j i) _)
  have h1 : ∑ κ ∈ T with (∃ i, δ (κ i) < r₁) ∧ ∃ i, ¬δ (κ i) < r₁, W κ ≤
      ∑ j : Fin 4, ∑ κ ∈ T with r₁ ≤ δ (κ j) ∧ δ (κ j) < r₁ + d + 2 * η, W κ := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun κ hκ => ?_
    have h2 : ∀ j, 0 ≤ if r₁ ≤ δ (κ j) ∧ δ (κ j) < r₁ + d + 2 * η then W κ else 0 := fun j => by
      split_ifs
      exacts [hW κ, le_rfl]
    split_ifs with hκ'
    · obtain ⟨⟨i, hi⟩, j, hj⟩ := hκ'
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => h2 j) (Finset.mem_univ j))
      exact (if_pos ⟨not_lt.1 hj, by linarith [hδ κ hκ i j]⟩).symm
    · exact Finset.sum_nonneg fun j _ => h2 j
  have h2 : ∑ κ ∈ T with r₁ + d + 2 * η ≤ δ (κ 0), W κ ≤
      ∑ κ ∈ T with ∀ i, ¬δ (κ i) < r₁, W κ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_) fun κ _ _ => hW κ
    obtain ⟨hκ, hκ0⟩ := Finset.mem_filter.1 hκ
    exact Finset.mem_filter.2 ⟨hκ, fun i hi => by linarith [hδ κ hκ i 0]⟩
  rw [hsum (fun s => r₁ + d + 2 * η ≤ s) (fun s hs => by linarith) 0] at h2
  replace h1 := h1.trans_eq (Finset.sum_congr rfl fun j _ =>
    hsum (fun s => r₁ ≤ s ∧ s < r₁ + d + 2 * η) (fun s hs => hs.1) j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine ⟨(mul_le_mul_of_nonneg_left h1 hn).trans ((le_of_eq ?_).trans
    ((mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 4 * (2 * c))).trans ?_)),
    (mul_pos (by positivity) hpos).trans_le h2⟩
  · push_cast
    ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)

end Masses

section Metric

variable {N : Type*} [MetricSpace N] [CompactSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
  {h : IsLiftCover (coverMap S)} {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}

/-- The distance from the singular set is invariant under the group. -/
theorem depth_smul (γ : S.Γ) (p : Hyperbolic.UpperHalfSpace) : depth h (γ • p) = depth h p := by
  have h1 := infDist_deckAction (range_coverMap S) (coverDeck γ) (coverPoint h p)
  rwa [deckAction_coverPoint] at h1

/-- **The volume of the holonomy of a cone metric** is almost that of the complete structure, if the
tubes about the axes are wide. -/
theorem mul_abs_le_of_angle_le {ε : ℝ} (hε : 0 < ε) (h : IsLiftCover (coverMap S))
    (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g a b) {ι : Type} [Fintype ι] {e : ι → ℤ}
    {pair : ι × Fin 4 → ι × Fin 4} (hpair : Function.Involutive pair)
    (hsign : ∀ f, e (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(e f.1 * (-1) ^ (f.2 : ℕ)))
    {z : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace}
    {φ : OnePoint ℂ → OnePoint ℂ} {x : Fin 4 → Canon.UpperHalfSpace3} {d η R θ : ℝ}
    (hx : ∀ (g : SL(2, ℂ)) (y : Fin 4 → Canon.UpperHalfSpace3),
      ((∀ i, dist (g • x i) (y i) ≤ η) →
        v3 - v3 * ε / 4 ≤ straightVolume fun i => lorentzPoint (y i)) ∧
      ((∀ i, dist (g • mirror x i) (y i) ≤ η) →
        straightVolume (fun i => lorentzPoint (y i)) ≤ -(v3 - v3 * ε / 4)))
    (hxd : ∀ i j, dist (x i) (x j) ≤ d) (hη : 0 < η) (hK : IsCompact K) (hne : K.Nonempty)
    (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, C.angle = θ ∧ MeridianFree C (coverMap S))
    (hR : 10000 ≤ R) (hθ0 : 0 < θ) (hθ : θ ≤ Real.exp (-R) / 10) {n : ℕ} (hn : 16 / ε ≤ n)
    (hnR : 2 * d + 6 * η + (n + 1) * (d + 4 * η) ≤ R)
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (coverMap S q) (coverMap S q')) :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • z f.1 (f.2.succAbove j) = z (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), (∀ p, dev (γ.1 p) = moebius A (dev p)) ∧
      ∀ z : OnePoint ℂ, φ (γ • z) = moebiusAtInfinity A (φ z)) →
    (1 - ε) * |blochWignerHom (∑ t, e t • PreBloch.tupleSymbol (z t))| ≤
      |blochWignerHom (∑ t, e t • PreBloch.tupleSymbol (φ ∘ z t))| := by
  classical
  let _ := infinityAction hΓ
  intro hglue hhol
  have hrange := range_coverMap S
  have hd : 0 ≤ d := dist_nonneg.trans (hxd 0 0)
  have hS' : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S) := fun y hy =>
    (hS y hy).imp fun C hC => hC.2
  have hne' := nonempty_singularSet (h := h) hrange hS' hne
  have hsep : ∀ x ∈ singularSet h, ∀ x' ∈ singularSet h, dist x x' < 2 * R →
      x' ∈ connectedComponentIn (singularSet h) x := fun x hx x' hx' =>
    mem_component_of_dist_lt hrange hK hS hR hθ0 hθ hx hx'
  have hD := isDevelopedSpace_lifted (h := h) hS' hne hdev fun γ => (hhol γ).imp fun A hA => hA.1
  -- cells and the tetrahedra between them
  obtain ⟨cell, hcell⟩ := hD.exists_isCellCover (r := d + 3 * η) (by positivity) hη
  obtain ⟨F, hF⟩ := exists_existsUnique_smul_mem hD.eq_one_of_smul_eq
  have hfin := hcell.finite_tuples hD hF (show d + 2 * η < d + 3 * η by linarith) 3
  set T := hfin.toFinset
  have hT : ∀ κ, κ ∈ T ↔ κ 0 ∈ F ∧ IsNearTuple cell (d + 2 * η) κ := fun κ => hfin.mem_toFinset
  set r := 2 * d + 6 * η with hr
  have hrR : r + 2 * (d + 4 * η) ≤ R := le_trans (by
    have hn0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 16 / ε).trans_le hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.cast_pos.1 hn0)
    gcongr
    linarith) hnR
  obtain ⟨ξ, hξ⟩ := exists_parabolicPoint (h := h) hΓ hc hS' hsep
  set A : Set Hyperbolic.UpperHalfSpace := {p | depth h p < r}
  have hA : ∀ p ∈ A, ∃ x ∈ singularSet h, dist (coverPoint h p) x < r := fun p hp =>
    (infDist_lt_iff hne').1 hp
  -- near points of the tubes have one parabolic point
  have hAξ : ∀ p ∈ A, ∀ q ∈ A, dist (coverPoint h p) (coverPoint h q) ≤ d + 2 * η → ξ q = ξ p :=
    fun p hp q hq hpq => by
      obtain ⟨u, hu, hpu⟩ := hA p hp
      obtain ⟨u', hu', hqu'⟩ := hA q hq
      refine (hξ p u hu (by linarith)).2.2 q u' (hsep u hu u' hu' ?_) (by linarith)
      have h1 := dist_triangle4 u (coverPoint h p) (coverPoint h q) u'
      rw [dist_comm u (coverPoint h p)] at h1
      linarith
  have hdist : ∀ κ ∈ T, ∀ i j, dist (coverPoint h (κ i)) (coverPoint h (κ j)) ≤ d + 2 * η :=
    fun κ hκ i j => (UniformSpace.Completion.dist_eq (κ i) (κ j)).trans_le (((hT κ).1 hκ).2.2 i j)
  set w : (Fin 4 → LiftedSpace h) → ℝ :=
    cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) x
  set w' : (Fin 4 → LiftedSpace h) → ℝ :=
    cellWeight (fun e => (fun p : LiftedSpace h => toOther (dev p)) '' cell e) (mirror x)
  have key := abs_mul_le_abs_mul (N := A) (ξ := ξ) (dev := dev) (φ := φ) (c := v3 - v3 * ε / 4)
    (T := T) (w := w) (w' := w') hΓ hc hpair hsign (fun p hp => by
      obtain ⟨u, hu, hpu⟩ := hA p hp
      exact (hξ p u hu (by linarith)).1) (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg)
    (fun v hv hvA i => hAξ _ (hvA 0) _ (hvA i) (hdist v hv 0 i))
    (fun v hv hvA => ⟨fun h0 => by
      obtain ⟨g, hg⟩ := hcell.exists_dist_lt hD (by linarith) h0
      exact (hx g _).1 fun i => (hg i).le, fun h0 => by
      obtain ⟨g, hg⟩ := hcell.exists_dist_lt hD (by linarith) h0
      exact (hx g _).2 fun i => (hg i).le⟩)
    hglue (fun γ p hp => ⟨(depth_smul γ p).trans_lt hp, by
      obtain ⟨u, hu, hpu⟩ := hA p hp
      exact (hξ p u hu (by linarith)).2.1 γ⟩) hhol
    (fun β hβ hβ0 => by
      have h1 := hcell.sum_cellWeight_mul_boundary hD (by positivity) (r₁ := r) (by linarith) hF hxd
        hT (β := fun u : Fin 3 → LiftedSpace h =>
          if ∀ i j, dist (u i) (u j) ≤ d + 2 * η then β u else 0) (by linarith)
        (fun γ u => if_congr (by simp only [Pi.smul_apply, dist_smul_lifted]) (hβ γ u) rfl)
        (fun u hu => by
          split_ifs with hdu
          · exact hβ0 u fun i => ⟨hu i, hAξ _ (hu 0) _ (hu i)
              ((UniformSpace.Completion.dist_eq (u 0) (u i)).trans_le (hdu 0 i))⟩
          · rfl)
      exact Eq.trans (Finset.sum_congr rfl fun v hv => congrArg _ (Finset.sum_congr rfl fun i _ =>
        congrArg _ (if_pos fun j j' => ((hT v).1 hv).2.2 _ _).symm)) h1)
  -- most of the tetrahedra are far from the singular set
  have hηr : η ≤ d + 3 * η := by linarith
  have hmass := hcell.mul_sum_measure_le hD hηr hK hS hR hθ0 hθ hF hη (a := r) (b := r + d + 2 * η)
    (by linarith) (by linarith) (by linarith) n
    ((by ring : r + (n + 1) * (r + d + 2 * η - r + 2 * η) = _).trans_le hnR)
  have hpos : 0 < ∑ e ∈ (hcell.finite_fundamental hF).toFinset with r + d + 2 * η ≤ depth h e,
      Canon.UpperHalfSpace3.hyperbolicMeasure.real
        ((fun p : LiftedSpace h => toOther (dev p)) '' cell e) := by
    let _ : MeasurableSpace N := borel N
    have : BorelSpace N := ⟨rfl⟩
    have htop := (hcell.isCellFamily hD hηr).measure_ne_top
    simp only [measureReal_def]
    rw [← ENNReal.toReal_sum fun e _ => htop e]
    refine ENNReal.toReal_pos ?_ (ENNReal.sum_ne_top.2 fun e _ => htop e)
    rw [hcell.sum_measure_image_cell hD hηr hF fun e he =>
      ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 he).1).1]
    refine ((pos_iff_ne_zero.2 (measure_shell_ne_zero (h := h) hrange hK hS hR hθ0 hθ hne'
      (a := r + d + 3 * η) (by linarith))).trans_le (measure_mono ?_)).ne'
    rintro _ ⟨p, hp, rfl⟩
    have hp' : r + d + 3 * η ≤ depth h p := hp
    obtain ⟨e, he⟩ := hcell.exists_mem p (by linarith)
    obtain ⟨γ, hγ, -⟩ := hF e
    have h2 := (hcell.smul_mem_iff γ e p).2 he
    refine ⟨γ • p, mem_iUnion₂.2 ⟨γ • e, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
      ⟨hγ, _, h2⟩, ?_⟩, h2⟩, congrArg Subtype.val (S.proj_apply_of_mem γ.2 p)⟩
    rw [hD.smul_eq]
    linarith [hD.le_add_dist p e, hcell.dist_lt he]
  obtain ⟨hPQ, hP0⟩ := hcell.mul_sum_cellWeight_le hD (by positivity) hηr
    (show d + 3 * η + d + 3 * η ≤ r by linarith) (by positivity) hF hxd hT n.cast_nonneg hmass hpos
  set P := ∑ v ∈ T with ∀ i, ¬depth h (v i) < r, (w v + w' v)
  set Q := ∑ v ∈ T with (∃ i, depth h (v i) < r) ∧ ∃ i, ¬depth h (v i) < r, (w v + w' v)
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun v _ => add_nonneg measureReal_nonneg measureReal_nonneg
  have hQP : Q ≤ ε / 4 * P := by
    have h1 := (mul_le_mul_of_nonneg_right hn hQ0).trans hPQ
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h1
    linarith
  have hv := v3_pos
  set U := |blochWignerHom (∑ t, e t • PreBloch.tupleSymbol (z t))|
  set W := |blochWignerHom (∑ t, e t • PreBloch.tupleSymbol (φ ∘ z t))|
  have hU : 0 ≤ U := abs_nonneg _
  have hW : 0 ≤ W := abs_nonneg _
  have h1 : U * (1 - ε / 2) ≤ W * (1 + ε / 4) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hv hP0)
    calc U * (1 - ε / 2) * (v3 * P)
        = U * ((v3 - v3 * ε / 4) * P - v3 * (ε / 4 * P)) := by ring
      _ ≤ U * ((v3 - v3 * ε / 4) * P - v3 * Q) := by gcongr
      _ ≤ W * (v3 * (P + Q)) := key
      _ ≤ W * (v3 * (P + ε / 4 * P)) := by gcongr
      _ = W * (1 + ε / 4) * (v3 * P) := by ring
  refine le_of_mul_le_mul_right ((?_ : _ ≤ U * (1 - ε / 2)).trans h1) (by positivity)
  nlinarith [mul_nonneg hU (mul_nonneg hε.le hε.le), mul_nonneg hU hε.le]

end Metric

variable {N : Type*} [t : TopologicalSpace N] [CompactSpace N] {K : Set N}
  {S : CompleteStructure ↥Kᶜ} {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The volume of the holonomy of a cone metric of small angle** is almost that of the complete
structure. -/
theorem exists_forall_mul_abs_le {ε : ℝ} (hε : 0 < ε) (hK : IsCompact K) (hne : K.Nonempty)
    (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g a b) {ι : Type} [Fintype ι] {e : ι → ℤ}
    {pair : ι × Fin 4 → ι × Fin 4} (hpair : Function.Involutive pair)
    (hsign : ∀ f, e (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(e f.1 * (-1) ^ (f.2 : ℕ)))
    {z : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace} :
    letI := infinityAction hΓ
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • z f.1 (f.2.succAbove j) = z (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    ∃ θ₀ > 0, ∀ (θ : ℝ) (D : MetricSpace N) dev φ, 0 < θ → θ < θ₀ →
      IsConeDevelopment hΓ θ D dev φ →
        (1 - ε) * |blochWignerHom (∑ t, e t • PreBloch.tupleSymbol (z t))| ≤
          |blochWignerHom (∑ t, e t • PreBloch.tupleSymbol (φ ∘ z t))| := by
  let _ := infinityAction hΓ
  intro hglue
  have hv := v3_pos
  obtain ⟨x, η, hη, hx⟩ := exists_simplex_forall_near (ε := v3 * ε / 4) (by positivity)
  obtain ⟨d, hd⟩ := (finite_range fun q : Fin 4 × Fin 4 => dist (x q.1) (x q.2)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge (16 / ε)
  obtain ⟨R, hR, hnR⟩ : ∃ R : ℝ, 10000 ≤ R ∧ 2 * d + 6 * η + (n + 1) * (d + 4 * η) ≤ R :=
    ⟨max 10000 (2 * d + 6 * η + (n + 1) * (d + 4 * η)), le_max_left _ _, le_max_right _ _⟩
  refine ⟨Real.exp (-R) / 10, by positivity, fun θ D dev φ hθ0 hθ hD => ?_⟩
  have hθ' : θ < 2 * Real.pi := by
    have h1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [Real.pi_gt_three]
  obtain ⟨rfl, -, hcone, hdev, hhol⟩ := hD
  exact mul_abs_le_of_angle_le hε (isLiftCover_coverMap S hK.isClosed hcone) hΓ hc hpair hsign hx
    (fun i j => hd ⟨(i, j), rfl⟩) hη hK hne
    (fun y hy => exists_meridianFree S hK.isClosed hcone hθ' hy) hR hθ0 hθ.le hn hnR hdev hglue hhol

end RefinedNotions
