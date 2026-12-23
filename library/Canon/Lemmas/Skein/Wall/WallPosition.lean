/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.FamilyTrans
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.HeightChange
import Canon.Lemmas.Skein.Wall.WallTransverse

/-!
# Good position with respect to a wall by ambient diffeomorphisms

Finitely many germs of tangles are carried to good position with respect to a wall (cores
transverse to the wall, distinct heights of the wall points over each component of the wall) by
the end of one smooth family of diffeomorphisms of the thickened surface: first the cores are made
transverse (`Skein.KRel.exists_diffeomorph_family_isCoreTransverse`), then the heights of the wall
points are made distinct by vertical diffeomorphisms
(`Skein.KRel.exists_diffeomorph_family_hasDistinctWallHeights`), which do not change the shadows
of the cores.

## Main statements

* `Skein.KRel.exists_diffeomorph_family_isCoreGood`: the relative form, for finitely many germs.
* `Skein.KRel.IsTangleGerm.exists_isTangleGermFamily_isCoreGood`: every germ of a tangle is joined
  to one in good position by a family of germs of tangles.
* `Skein.KRel.exists_diffeomorph_family_isCoreGood_chain`: the form for the junctions of a chain
  of local families.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-! ### Good position by ambient diffeomorphisms -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Two smooth families of diffeomorphisms starting at the identity are run through one after
the other by one smooth family which, at every real time, is a member of the first family or a
member of the second family after the end of the first: the time of the concatenated family is
clamped by the smooth step. -/
theorem exists_diffeomorph_family_trans_forall
    {Ψ Φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Ψ q.1 q.2)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Φ q.1 q.2)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΦ0 : ∀ x, Φ 0 x = x) :
    ∃ Ξ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ξ q.1 q.2) ∧
      (∀ x, Ξ 0 x = x) ∧ (∀ x, Ξ 1 x = Φ 1 (Ψ 1 x)) ∧
      ∀ v, (∃ v' ∈ Icc (0 : ℝ) 1, ∀ x, Ξ v x = Ψ v' x) ∨
        ∃ v' ∈ Icc (0 : ℝ) 1, ∀ x, Ξ v x = Φ v' (Ψ 1 x) := by
  obtain ⟨Ξ, hΞ, hΞ0, hΞ1, hΞv⟩ := exists_diffeomorph_family_trans hΨ hΦ hΨ0 hΦ0
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
      fun q : ℝ × S × ℝ => (Real.smoothTransition q.1, q.2) :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun v => Ξ (Real.smoothTransition v), hΞ.comp hτ, fun x => ?_, fun x => ?_,
    fun v => hΞv _ ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩⟩
  · change Ξ (Real.smoothTransition 0) x = x
    rw [Real.smoothTransition.zero]
    exact hΞ0 x
  · change Ξ (Real.smoothTransition 1) x = Φ 1 (Ψ 1 x)
    rw [Real.smoothTransition.one]
    exact hΞ1 x

/-- **Good position by ambient diffeomorphisms, relative form.**  Finitely many germs of
tangles are carried to germs in good position with respect to the wall by the end of one smooth
family of diffeomorphisms `Ψ v` of the thickened surface, starting at the identity, which fixes
the points over a closed set `Q` off the wall and over the boundary, maps given compact sets
`K k` into given open sets `U k` containing them, and keeps in good position, at all times, the
germs which are in good position.  The cores are first made transverse to the wall, then the
heights of the wall points are made distinct by vertical diffeomorphisms, which do not change
the shadows. -/
theorem exists_diffeomorph_family_isCoreGood [T2Space S]
    (o : Manifold.Orientation I S) {W X : Set S} (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ} {a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ}
    (hg : ∀ j, IsTangleGerm I X (c j) (a j)) {Q : Set S} (hQ : IsClosed Q) (hQW : Disjoint Q W)
    {κ : Type*} [Finite κ] {K U : κ → Set (S × ℝ)} (hK : ∀ k, IsCompact (K k))
    (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, x.1 ∈ Q ∪ I.boundary S → Ψ v x = x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
      (∀ j, IsCoreGood o W (fun i q => Ψ 1 (c j i q)) (fun i q => Ψ 1 (a j i q))) ∧
      ∀ j, IsCoreGood o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreGood o W (fun i q => Ψ v (c j i q)) (fun i q => Ψ v (a j i q)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨Ψ₁, hΨ₁, hΨ₁0, hfix₁, hK₁, htr₁, -, hgood₁⟩ :=
    exists_diffeomorph_family_isCoreTransverse o hW hchart hg hQ hQW hK hU hKU
  have hg' : ∀ j, IsTangleGerm I X (fun i q => Ψ₁ 1 (c j i q)) fun i q => Ψ₁ 1 (a j i q) :=
    fun j => ((hg j).isTangleGermFamily_diffeomorph hΨ₁
      fun v x hx => hfix₁ v x (Or.inr hx)).isTangleGerm h1
  obtain ⟨Ψ₂, hΨ₂, hΨ₂0, hvert, hfix₂, hK₂, hht, hkeep⟩ :=
    exists_diffeomorph_family_hasDistinctWallHeights o hW hchart hg' htr₁ hQ hQW
      (K := fun k => Ψ₁ 1 '' K k) (fun k => (hK k).image (Ψ₁ 1).continuous) hU
      fun k => hK₁ 1 h1 k
  obtain ⟨Ξ, hΞ, hΞ0, hΞ1, hΞv⟩ := exists_diffeomorph_family_trans_forall hΨ₁ hΨ₂ hΨ₁0 hΨ₂0
  refine ⟨Ξ, hΞ, hΞ0, fun v x hx => ?_, fun v _ k => ?_, fun j => ?_, fun j hj v _ => ?_⟩
  · rcases hΞv v with ⟨v', -, h⟩ | ⟨v', -, h⟩
    · rw [h, hfix₁ v' x hx]
    · rw [h, hfix₁ 1 x hx, hfix₂ v' x hx]
  · rcases hΞv v with ⟨v', hv', h⟩ | ⟨v', hv', h⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [h]
      exact hK₁ v' hv' k ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [h]
      exact hK₂ v' hv' k ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · simp only [hΞ1]
    exact ⟨(htr₁ j).comp_of_fst_eq (hvert 1), hht j⟩
  · rcases hΞv v with ⟨v', hv', h⟩ | ⟨v', hv', h⟩
    · simp only [h]
      exact hgood₁ j hj v' hv'
    · simp only [h]
      have hj1 := hgood₁ j hj 1 h1
      exact ⟨hj1.1.comp_of_fst_eq (hvert v'), hkeep j hj1.2 v' hv'⟩

/-- **Every germ of a tangle is joined to one in good position.**  Every germ of a tangle is
joined by a family of germs of tangles to one in good position with respect to the wall; the
family moves no point over a closed set `Q` off the wall. -/
theorem IsTangleGerm.exists_isTangleGermFamily_isCoreGood [T2Space S]
    (o : Manifold.Orientation I S) {W X : Set S} (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {Q : Set S} (hQ : IsClosed Q) (hQW : Disjoint Q W) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧ IsCoreGood o W (C 1) (A 1) ∧
      (∀ u i q, (c i q).1 ∈ Q → C u i q = c i q) ∧ ∀ u j q, (a j q).1 ∈ Q → A u j q = a j q := by
  obtain ⟨Ψ, hΨ, h0, hfix, -, hgood, -⟩ := exists_diffeomorph_family_isCoreGood o hW hchart
    (ι := Unit) (n := fun _ => n) (m := fun _ => m) (c := fun _ => c) (a := fun _ => a)
    (fun _ => hg) hQ hQW (κ := Empty) (K := fun k => k.elim) (U := fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
  refine ⟨fun v i q => Ψ v (c i q), fun v j q => Ψ v (a j q),
    hg.isTangleGermFamily_diffeomorph hΨ fun v x hx => hfix v x (Or.inr hx), ?_, ?_, hgood (),
    fun u i q hq => hfix u _ (Or.inl hq), fun u j q hq => hfix u _ (Or.inl hq)⟩
  · funext i q
    exact h0 _
  · funext j q
    exact h0 _

/-- **Good position for the junctions of a chain.**  Let `g 0, …, g N` be germs of tangles, the
first and the last in good position.  There is a smooth family of diffeomorphisms `Ψ v` of the
thickened surface, starting at the identity, fixing the points over the boundary and mapping
given compact sets into given open sets containing them, such that `Ψ 1` carries every `g k` to
good position, and the germs `Ψ v ∘ g 0` and `Ψ v ∘ g N` are in good position at all times of
`[0, 1]`. -/
theorem exists_diffeomorph_family_isCoreGood_chain [T2Space S]
    (o : Manifold.Orientation I S) {W X : Set S} (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {n m N : ℕ}
    {c : ℕ → Fin n → ℝ × ℝ → S × ℝ} {a : ℕ → Fin m → ℝ × ℝ → S × ℝ}
    (hg : ∀ k ≤ N, IsTangleGerm I X (c k) (a k)) (h0 : IsCoreGood o W (c 0) (a 0))
    (hN : IsCoreGood o W (c N) (a N)) {κ : Type*} [Finite κ] {K U : κ → Set (S × ℝ)}
    (hK : ∀ k, IsCompact (K k)) (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, x.1 ∈ I.boundary S → Ψ v x = x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
      (∀ k ≤ N, IsCoreGood o W (fun i q => Ψ 1 (c k i q)) (fun i q => Ψ 1 (a k i q))) ∧
      (∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreGood o W (fun i q => Ψ v (c 0 i q)) (fun i q => Ψ v (a 0 i q))) ∧
      ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreGood o W (fun i q => Ψ v (c N i q)) (fun i q => Ψ v (a N i q)) := by
  obtain ⟨Ψ, hΨ, hΨ0, hfix, hKΨ, hgood, hkeep⟩ := exists_diffeomorph_family_isCoreGood o hW
    hchart (ι := Fin (N + 1)) (n := fun _ => n) (m := fun _ => m) (c := fun k => c k)
    (a := fun k => a k) (fun k => hg k (Nat.lt_succ_iff.1 k.2)) isClosed_empty
    (empty_disjoint W) hK hU hKU
  refine ⟨Ψ, hΨ, hΨ0, fun v x hx => hfix v x (Or.inr hx), hKΨ, fun k hk => ?_, ?_, ?_⟩
  · exact hgood ⟨k, Nat.lt_succ_iff.2 hk⟩
  · exact hkeep ⟨0, Nat.succ_pos N⟩ h0
  · exact hkeep ⟨N, Nat.lt_succ_self N⟩ hN

end Skein.KRel
