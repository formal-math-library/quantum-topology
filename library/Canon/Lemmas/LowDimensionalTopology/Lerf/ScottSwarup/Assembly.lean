/-
Cubic distortion in a fibre from a crossing family and the bounds on lines.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.Orbit
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.CubicDistortion
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Growth
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.UncrossedSubgroup
import Mathlib.GroupTheory.Schreier

/-!
# Assembly of cubic distortion

A residually finite group `K` acts freely, properly and coboundedly on hyperbolic space, and its
normal subgroup `S` on the plane.  Given crossing chains between elements of `S`, the bound on
lines with uncrossed translates and the bound on short elements, each finitely generated subgroup
of infinite index in `S` has a subgroup of finite index with cubic distortion: the one in a
normal subgroup that crosses no axis of the conjugates of a crossing family.

## Main results

* `LowDimensionalTopology.Lerf.exists_cubic_chains_finiteIndex`
-/

open Set Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- **Cubic distortion in a subgroup of finite index.** -/
theorem exists_cubic_chains_finiteIndex {K : Type} [Group K] [Group.ResiduallyFinite K]
    (φ : K →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {o : UpperHalfSpace} {D_X : ℝ}
    (hDX : ∀ x, ∃ g, dist x (φ g o) ≤ D_X)
    (hfinX : ∀ r : ℝ, {g | dist o (φ g o) ≤ r}.Finite)
    (hfreeX : ∀ g x, φ g x = x → g = 1) {S : Subgroup K} [S.Normal] (ρ : S →* (ℍ ≃ᵢ ℍ)) {p : ℍ}
    {D : ℝ} (hSL : ∀ s, ∃ M : SL(2, ℝ), ∀ z : ℍ, ρ s z = M • z)
    (hax : ∀ s, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ)
    (hD : ∀ z, ∃ s, dist z (ρ s p) ≤ D) (hfin : ∀ r : ℝ, {s | dist p (ρ s p) ≤ r}.Finite)
    (hchain : ∀ α α' : S, α ≠ 1 → α' ≠ 1 → ∃ (r : ℕ) (f : ℕ → S), 0 < r ∧ f 0 = α ∧ f r = α' ∧
      ∀ i < r, (∀ m, 0 < m → ¬Commute (f i ^ m) (f (i + 1))) ∧
        ∀ γ γ' ℓ ℓ', IsAxis (ρ (f i)) γ ℓ → IsAxis (ρ (f (i + 1))) γ' ℓ' → Crosses γ γ')
    (harc : ∀ B : Subgroup S, B.FG → B.index = 0 → ∃ R₁ : ℝ, ∀ R, R₁ ≤ R → ∃ D' : ℝ,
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
            ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∃ b ∈ B, dist (f t) (φ b o) ≤ D')
    (hclosed : ∀ B : Subgroup S, B.FG → B.index = 0 → ∀ T₀ : ℝ, ∃ L : ℝ, ∀ b ∈ B, ∀ γ ℓ,
      IsAxis (ρ b) γ ℓ → (∀ b' ∈ B, ¬Crosses γ fun t => ρ b' (γ t)) →
      (∃ q, dist q (φ b q) ≤ T₀) → ℓ ≤ L)
    (B : Subgroup S) (hB : B.FG) (hidx : B.index = 0) :
    ∃ B₁ : Subgroup K, B₁ ≤ B.map S.subtype ∧ B₁.relIndex (B.map S.subtype) ≠ 0 ∧ ∃ A : ℝ,
      ∀ a ∈ B₁, ∀ b ∈ B₁, ∃ (n : ℕ) (c : ℕ → K), c 0 = a ∧ c n = b ∧ (∀ i ≤ n, c i ∈ B₁) ∧
        (n : ℝ) ≤ A * (dist (φ a o) (φ b o) + 1) ^ 3 ∧
        ∀ i < n, dist (φ (c i) o) (φ (c (i + 1)) o) ≤ A := by
  classical
  -- the crossing families of the letters
  obtain ⟨α, hα⟩ : ∃ α : S, α ≠ 1 := by
    by_contra h
    push Not at h
    have : Subsingleton S := subsingleton_of_forall_eq 1 h
    exact one_ne_zero (Subgroup.index_eq_one.2 (Subsingleton.elim B ⊤) ▸ hidx)
  set T := (hfinX (2 * |D_X| + 1)).toFinset with hTdef
  have hF : ∀ x : K, ∃ (r : ℕ) (f : ℕ → S), 0 < r ∧ f 0 = α ∧ f r = MulAut.conjNormal x α ∧
      ∀ i < r, (∀ m, 0 < m → ¬Commute (f i ^ m) (f (i + 1))) ∧
        ∀ γ γ' ℓ ℓ', IsAxis (ρ (f i)) γ ℓ → IsAxis (ρ (f (i + 1))) γ' ℓ' → Crosses γ γ' :=
    fun x => hchain _ _ hα (by simpa using hα)
  choose r F hr hF0 hFr hFc using hF
  -- the subgroup of finite index
  obtain ⟨N, hN, hNfi, huncr⟩ := exists_finiteIndex_uncrossed ρ hD hfin hax
    (T.biUnion fun x => (Finset.range (r x + 1)).image (F x))
  set B₁ := B ⊓ N.subgroupOf S
  have hfi : B₁.relIndex B ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    exact fun h => (Subgroup.finiteIndex_iff.1 (inferInstance : (N.subgroupOf S).FiniteIndex))
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_index_of_normal (N.subgroupOf S) B))
  have hB₁ : B₁.FG := by
    have : Group.FG B := (Group.fg_iff_subgroup_fg B).2 hB
    have : (B₁.subgroupOf B).FiniteIndex := ⟨hfi⟩
    have : Group.FG (B₁.subgroupOf B) := Subgroup.fg_of_index_ne_zero _
    exact (Group.fg_iff_subgroup_fg B₁).1 (Group.fg_of_surjective
      (f := (Subgroup.subgroupOfEquivOfLe (inf_le_left : B₁ ≤ B)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe (inf_le_left : B₁ ≤ B)).surjective)
  have hidx₁ : B₁.index = 0 :=
    Nat.eq_zero_of_zero_dvd (hidx ▸ Subgroup.index_dvd_of_le inf_le_left)
  obtain ⟨R, hR⟩ := exists_dist_orbit_le_of_between ρ hSL hax p hfin hB₁
  obtain ⟨R₁, hR₁⟩ := harc B₁ hB₁ hidx₁
  obtain ⟨A, hA⟩ := exists_cubic_chains φ o ρ B₁ UpperHalfPlane.dist_add_dist_le_max (by norm_num)
    UpperHalfPlane.exists_segment_dist hD hfin (R₀ := max R R₁)
    (fun a ha b hb f h0 h1 hf t ht => by
      have e1 : dist (f 0) (f t) = t := by
        rw [hf 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
      have e2 : dist (f t) (f (dist (ρ a p) (ρ b p))) = dist (ρ a p) (ρ b p) - t := by
        rw [hf t ht _ ⟨dist_nonneg, le_rfl⟩, abs_of_nonpos (by linarith [ht.2])]
        ring
      rw [h0] at e1
      rw [h1] at e2
      obtain ⟨c, hc, hd⟩ := hR a ha b hb (f t) (by linarith)
      exact ⟨c, hc, hd.trans (le_max_left _ _)⟩)
    hax (fun a b => (exists_segment a b).imp fun f hf =>
      ⟨hf.1, hf.2.1, fun s _ t _ => hf.2.2 s t⟩) hDX hfinX
    (fun β hβ => exists_pos_mul_le_dist_pow φ hDX hfinX hfreeX fun h => by
      obtain ⟨γ, ℓ, hγ⟩ := hax β hβ
      have h2 : β ^ 2 = 1 := Subtype.ext (by simpa using h)
      have h3 := hγ.pow_apply 2 0
      rw [← map_pow, h2, map_one, IsometryEquiv.coe_one, id_eq] at h3
      have h4 := hγ.dist_eq 0 (0 + (2 : ℕ) * ℓ)
      rw [← h3, dist_self] at h4
      push_cast at h4
      simp [hγ.pos.ne'] at h4)
    (fun R hR => hR₁ R ((le_max_right _ _).trans hR))
    (hclosed B₁ hB₁ hidx₁) T (fun g hg => (hfinX _).mem_toFinset.2 hg) hα r F (fun x _ => hr x)
    (fun x _ => hF0 x) (fun x _ => hFr x) (fun x _ i hi => (hFc x i hi).1)
    (fun x _ i hi w _ γ γ' ℓ ℓ' hγ hγ' => by
      have hne : F x i ≠ 1 := fun h => (hFc x i hi).1 1 one_pos (by simp [h])
      have hne' : F x (i + 1) ≠ 1 := fun h => (hFc x i hi).1 1 one_pos (by simp [h])
      obtain ⟨η, m, hη⟩ := hax _ hne
      obtain ⟨η', m', hη'⟩ := hax _ hne'
      obtain ⟨-, _, ⟨u, rfl⟩, a, ha⟩ :=
        ((hFc x i hi).2 η η' m m' hη hη').map hD hfin (MulAut.conjNormal w.prod) hη hη' hγ hγ'
      exact ⟨u, a, ha.symm⟩)
    (fun x hx i hi k γ ℓ hγ b hb => huncr _ (Finset.mem_biUnion.2 ⟨x, hx,
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))⟩) k γ ℓ hγ b hb.2)
  refine ⟨B₁.map S.subtype, Subgroup.map_mono inf_le_left, ?_, A, fun a ha b hb => ?_⟩
  · rwa [Subgroup.relIndex_map_map_of_injective _ _ S.subtype_injective]
  · exact hA a ha b hb

end LowDimensionalTopology.Lerf
