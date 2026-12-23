/-
The bound for lines with uncrossed translates.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Axis
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.LineEnds
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.ChordSegment
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.Orbit

/-!
# Lines with uncrossed translates near a subgroup

A finitely generated subgroup of a surface group acting on hyperbolic space gives a lift to
matrices.  A line that crosses no translate of itself and is near the orbit of the subgroup only in
bounded time has two deep ends; the vertices of the deep directions make it a chord with unlinked
translates, and the bound for chords applies.

## Main results

* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_of_action`: the lift of a subgroup.
* `LowDimensionalTopology.Lerf.exists_arc_bound`: the bound for lines.
-/

open Set Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

open PlaneVec

/-- A finitely generated subgroup of a proper group of isometries, each given by a matrix and with
an axis, lifts to matrices in coordinates in which the base point is `i`. -/
theorem PlaneVec.Lift.exists_of_action {S : Type*} [Group S] (ρ : S →* (ℍ ≃ᵢ ℍ))
    (hSL : ∀ s, ∃ M : SL(2, ℝ), ∀ z, ρ s z = M • z)
    (hax : ∀ s, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ) (p : ℍ)
    (hfin : ∀ r : ℝ, {s | dist p (ρ s p) ≤ r}.Finite) {B : Subgroup S} (hB : B.FG) :
    ∃ (A : SL(2, ℝ)) (L : Lift B), A • UpperHalfPlane.I = p ∧
      (∀ b : B, ∀ z, L.mat b • z = A⁻¹ • ρ b (A • z)) ∧
      (∀ b : B, b ≠ 1 → 2 < |(L.mat b).1.trace|) ∧
      ∀ b : B, point (L.mat b⁻¹) = A⁻¹ • ρ b p := by
  choose lift hlift using hSL
  obtain ⟨A, hA⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I p
  set m : B → SL(2, ℝ) := fun b => A⁻¹ * lift b * A
  have hm : ∀ b : B, ∀ z, m b • z = A⁻¹ • ρ b (A • z) := fun b z => by
    rw [hlift, mul_smul, mul_smul]
  have hpt : ∀ b : B, point (m b⁻¹) = A⁻¹ • ρ b p := fun b => by
    rw [point, inv_smul_eq_iff, hm, Subgroup.coe_inv, map_inv,
      show A • A⁻¹ • ρ (b : S) p = ρ b p from smul_inv_smul _ _, IsometryEquiv.inv_apply_self,
      eq_inv_smul_iff, hA]
  obtain ⟨R, hR⟩ := exists_dist_orbit_le_of_straight ρ (fun s => ⟨lift s, hlift s⟩) hax p hfin hB
  refine ⟨A, ⟨m, fun g h => ?_, fun C => ?_, ⟨R, fun g x hx => ?_⟩⟩, hA, hm, fun b hb => ?_, hpt⟩
  · have h1 : ∀ z : ℍ, ((m g * m h)⁻¹ * m (g * h)) • z = z := fun z => by
      rw [mul_smul, inv_smul_eq_iff, hm, mul_smul (m g), hm, hm, smul_inv_smul, Subgroup.coe_mul,
        map_mul, IsometryEquiv.mul_apply]
    rcases eq_one_or_eq_neg_one_of_forall_smul_eq h1 with e | e
    · exact Or.inl (inv_mul_eq_one.1 e).symm
    · right
      rw [show m (g * h) = m g * m h * ((m g * m h)⁻¹ * m (g * h)) by group, e, mul_neg_one]
  · refine (((hfin C).preimage (f := fun g : B => ((g⁻¹ : B) : S)) ?_)).subset fun g hg => ?_
    · exact fun a _ b _ hab => inv_injective (Subtype.ext hab)
    · show dist p (ρ ((g⁻¹ : B) : S) p) ≤ C
      rw [← dist_smul A⁻¹, ← hpt, inv_inv, ← hA, inv_smul_smul]
      refine (Hyperbolic.HalfSpaceModel.le_cosh_self _).trans ?_
      have h2 := cosh_dist_point_one (m g)
      have h3 := two_le_matNorm (m g)
      linarith [show matNorm (m g) ≤ C from hg]
  · have h2 := smul_mem_segment A hx
    rw [hA, ← inv_inv g, hpt, smul_inv_smul] at h2
    obtain ⟨c, hc, hd⟩ := hR 1 B.one_mem ((g⁻¹ : B) : S) (g⁻¹ : B).2 (A • x) (by simpa using h2)
    refine ⟨(⟨c, hc⟩ : B)⁻¹, ?_⟩
    rw [hpt, ← dist_smul A, smul_inv_smul]
    exact hd
  · obtain ⟨γ, ℓ, hγ⟩ := hax b fun h => hb (Subtype.ext h)
    show 2 < |(m b).1.trace|
    have h := two_lt_abs_trace_of_isAxis hγ (hlift b)
    rwa [show (m b).1.trace = (lift b).1.trace by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul]]

/-- **Lines with uncrossed translates.**  Such a line near the orbit of the subgroup in bounded
time only passes, before and after, near two orbit points whose labels have the segment between
them near the orbit. -/
theorem exists_arc_bound {K : Type} [Group K] [Group.ResiduallyFinite K]
    (φ : K →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace} {D_X : ℝ}
    (hDX : ∀ x, ∃ g, dist x (φ g o) ≤ D_X)
    (hfinX : ∀ r : ℝ, {g | dist o (φ g o) ≤ r}.Finite)
    (hfreeX : ∀ g x, φ g x = x → g = 1) {S : Subgroup K} (ρ : S →* (ℍ ≃ᵢ ℍ)) {p : ℍ}
    (hSL : ∀ s, ∃ M : SL(2, ℝ), ∀ z : ℍ, ρ s z = M • z)
    (hax : ∀ s, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ)
    (hfin : ∀ r : ℝ, {s | dist p (ρ s p) ≤ r}.Finite) (B : Subgroup S) (hB : B.FG) :
    ∃ R₁ : ℝ, ∀ R, R₁ ≤ R → ∃ D' : ℝ,
      ∀ γ : ℝ → ℍ, (∀ s t, dist (γ s) (γ t) = |s - t|) →
      (∀ b ∈ B, ¬Crosses γ fun t => ρ b (γ t)) →
      (∃ M : ℝ, ∀ t, (∃ b ∈ B, dist (γ t) (ρ b p) ≤ R) → |t| ≤ M) →
      ∀ t₀ t₁, t₀ ≤ t₁ → (∃ b ∈ B, dist (γ t₀) (ρ b p) ≤ R) →
        (∃ b ∈ B, dist (γ t₁) (ρ b p) ≤ R) →
        ∃ τ₀ τ₁ : ℝ, τ₀ ≤ t₀ ∧ t₁ ≤ τ₁ ∧ ∃ b₀ ∈ B, ∃ b₁ ∈ B, dist (ρ b₀ p) (γ τ₀) ≤ D' ∧
          dist (ρ b₁ p) (γ τ₁) ≤ D' ∧ ∀ f : ℝ → UpperHalfSpace, f 0 = φ b₀ o →
            f (dist (φ b₀ o) (φ b₁ o)) = φ b₁ o →
            (∀ s ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)),
              dist (f s) (f t) = |s - t|) →
            ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∃ b ∈ B, dist (f t) (φ b o) ≤ D' := by
  classical
  by_cases hne : ∀ b : B, b = 1
  · refine ⟨0, fun R hR => ⟨R, fun γ _ _ _ t₀ t₁ _ ⟨a, ha, had⟩ ⟨c, hc, hcd⟩ => ?_⟩⟩
    have e : ∀ b ∈ B, b = 1 := fun b hb => congrArg Subtype.val (hne ⟨b, hb⟩)
    rw [e a ha] at had
    rw [e c hc] at hcd
    refine ⟨t₀, t₁, le_rfl, le_rfl, 1, B.one_mem, 1, B.one_mem, by rwa [dist_comm],
      by rwa [dist_comm], fun f hf0 _ hf t ht => ⟨1, B.one_mem, ?_⟩⟩
    obtain rfl : t = 0 := by
      have := ht.2
      rw [dist_self] at this
      linarith [ht.1]
    rw [hf0, dist_self]
    exact hR
  push Not at hne
  obtain ⟨A, L, hA, hL, hhyp, hpt⟩ := Lift.exists_of_action ρ hSL hax p hfin hB
  have htor : ∀ (g : B) (n : ℕ), 0 < n → g ^ n = 1 → g = 1 := fun g n hn hg => by
    by_contra h
    obtain ⟨γ, ℓ, hγ⟩ := hax g fun h' => h (Subtype.ext h')
    have h2 := hγ.pow_apply n 0
    rw [← map_pow, ← Subgroup.coe_pow, hg, Subgroup.coe_one, map_one, IsometryEquiv.coe_one,
      id_eq] at h2
    have h3 := hγ.dist_eq 0 (0 + n * ℓ)
    rw [← h2, dist_self] at h3
    simp [hn.ne', hγ.pos.ne'] at h3
  obtain ⟨μ, hμ, hmove⟩ := exists_pos_le_dist_apply φ hDX hfinX hfreeX
  have : Group.FG B := (Group.fg_iff_subgroup_fg B).2 hB
  obtain ⟨e₀, DX, he₀, hchord⟩ := L.exists_chord_segment_bound
    (φ.comp (S.subtype.comp B.subtype)) o htor hμ
    (fun g hg x => hmove (g : S) (fun h => hg (Subtype.ext (Subtype.ext h))) x) hhyp hne
  obtain ⟨R₀, hdeep⟩ := L.exists_isDeep_end
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨DY, hnear⟩ := L.exists_near_end he₀ R
  refine ⟨max DX DY, fun γ hγ huncr ⟨Tb, hTb⟩ t₀ t₁ _ ⟨a, ha, had⟩ ⟨c, hc, hcd⟩ => ?_⟩
  obtain ⟨M, hM⟩ := exists_eq_smul_line (γ := fun t => A⁻¹ • γ t)
    fun s t => by rw [dist_smul, hγ]
  obtain ⟨J, hJ, hJv⟩ := exists_flip
  have hM' : ∀ t, A⁻¹ • γ (-t) = (M * J) • UpperHalfPlane.imAxis t := fun t => by
    rw [hM, mul_smul, hJ]
  have hdist : ∀ t (b : B),
      dist (A⁻¹ • γ t) (point (L.mat b⁻¹)) = dist (γ t) (ρ b p) := fun t b => by
    rw [hpt, dist_smul]
  have hv : L.IsDeep (act M (1, 0)) := hdeep R hR M Tb fun t g h =>
    le_of_abs_le (hTb t ⟨_, (g⁻¹ : B).2, by rwa [← hdist, inv_inv, hM]⟩)
  have hw : L.IsDeep (act M (0, 1)) := by
    rw [← hJv, ← act_mul]
    exact hdeep R hR (M * J) Tb fun t g h => le_of_abs_le ((abs_neg t).symm.trans_le
      (hTb (-t) ⟨_, (g⁻¹ : B).2, by rwa [← hdist, inv_inv, hM']⟩))
  obtain ⟨l, r, hl, hr, hseg⟩ := hchord (act M (0, 1)) (act M (1, 0)) hw hv
    (by rw [det₂_act]; simp [det₂]) fun g hsep => huncr g g.2 <| by
      have := crosses_of_separates (M := M) (L.mat g) (by
        simp only [Separates, det₂] at hsep ⊢
        linarith)
      simp only [← hM, hL, smul_inv_smul] at this
      obtain ⟨hne', z, ⟨s, hs⟩, t, ht⟩ := this
      refine ⟨fun he => hne' ?_, A • z, ⟨s, by rw [← hs, smul_inv_smul]⟩,
        ⟨t, by rw [← ht, smul_inv_smul]⟩⟩
      rw [range_comp' (A⁻¹ • ·) γ, range_comp' (A⁻¹ • ·) fun t => ρ (g : S) (γ t), he]
  obtain ⟨τ₁, hτ₁, hd₁⟩ := hnear M r⁻¹ hr t₁ (⟨c, hc⟩ : B)⁻¹ (by rwa [← hM, hdist])
  rw [← hJv, ← act_mul M J] at hl
  obtain ⟨τ₀, hτ₀, hd₀⟩ := hnear (M * J) l⁻¹ hl (-t₀) (⟨a, ha⟩ : B)⁻¹
    (by rwa [← hM', neg_neg, hdist])
  rw [← hM', hdist, dist_comm] at hd₀
  rw [← hM, hdist, dist_comm] at hd₁
  exact ⟨-τ₀, τ₁, by linarith, hτ₁, l, l.2, r, r.2, hd₀.trans (le_max_right _ _),
    hd₁.trans (le_max_right _ _), fun f hf0 hf1 hf t ht =>
      let ⟨b, hb⟩ := hseg f hf0 hf1 hf t ht
      ⟨b, b.2, hb.trans (le_max_left _ _)⟩⟩

end LowDimensionalTopology.Lerf
