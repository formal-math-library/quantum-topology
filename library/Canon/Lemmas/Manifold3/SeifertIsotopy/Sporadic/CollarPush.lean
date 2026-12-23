/-
Loops of the band near a spanning level have null push.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandLoop
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandTransport
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.Collar

/-!
# Pushes near spanning levels

A loop on a spanning level either lies in one arc, and then it is null, or avoids the arcs and
the edges, and then its push is null. A regular collar retracts to each of its levels, so the same
holds for loops near spanning levels, and paths of the band between two spanning levels with the
same ends have homotopic pushes.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.homotopic_refl_on_spanning_level`
* `Manifold3.SeifertIsotopy.IsBandPushed.homotopic_push_of_collars`
-/

open Set Function Filter Topology Port Surface AlgebraicTopology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- **A collar retracts to each of its levels.** -/
theorem exists_homotopic_id_level {g : ℝ × ℝ → ℝ} {c₁ c₂ ta : ℝ} (hc : c₁ < c₂)
    (hreg : ∀ r ∈ Icc c₁ c₂, IsRegularLevel g r) (hta : ta ∈ Icc c₁ c₂) :
    ∃ R : C(↥(bandDomain g c₁ c₂), ↥(bandDomain g c₁ c₂)),
      (ContinuousMap.id _).Homotopic R ∧ ∀ z, g (R z) = ta := by
  obtain ⟨T, hT⟩ := exists_isLevelFlow_of_levels hc.le hreg
  have hL : 0 < c₂ - c₁ := sub_pos.2 hc
  set ν : ℝ × ℝ → ℝ := fun z => (g z - c₁) / (c₂ - c₁)
  set na := (ta - c₁) / (c₂ - c₁)
  have hunit : ∀ v ∈ Icc c₁ c₂, (v - c₁) / (c₂ - c₁) ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨div_nonneg (by linarith [hv.1]) hL.le, (div_le_one hL).2 (by linarith [hv.2])⟩
  let r : I → ℝ × ℝ → ℝ := fun u z => (1 - (u : ℝ)) * ν z + u * na
  have hr : ∀ u, ∀ z ∈ bandDomain g c₁ c₂, r u z ∈ Icc (0 : ℝ) 1 := fun u z hz =>
    (convex_Icc (0 : ℝ) 1) (hunit _ hz.2) (hunit ta hta) (by linarith [u.2.2]) u.2.1
      (by ring)
  have hval : ∀ u, ∀ z ∈ bandDomain g c₁ c₂,
      |(T (ν z, r u z, z)).1| ≤ 1 ∧ g (T (ν z, r u z, z)) = c₁ + r u z * (c₂ - c₁) := fun u z hz =>
    have h := hT.mem _ (hunit _ hz.2) _ (hr u z hz) z hz.1
      (by field_simp; ring)
    ⟨h.1, sub_eq_zero.1 h.2⟩
  have hν : Continuous ν :=
    ((hreg ta hta).smooth.continuous.sub continuous_const).div_const _
  let H : C(I × ↥(bandDomain g c₁ c₂), ↥(bandDomain g c₁ c₂)) :=
    ⟨fun p => ⟨T (ν p.2, r p.1 p.2, p.2), (hval p.1 p.2 p.2.2).1, show g _ ∈ Icc c₁ c₂ from
      (hval p.1 p.2 p.2.2).2 ▸ segment_height_mem hc.le (hr p.1 p.2 p.2.2)⟩, by
      refine (T.continuous.comp ?_).subtype_mk _
      simp only [r]
      fun_prop⟩
  refine ⟨⟨fun z => H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨⟨H, fun z => ?_, fun z => rfl⟩⟩, fun z => ?_⟩
  · refine Subtype.ext ?_
    show T (ν z, r 0 z, z) = z
    simp [r, hT.refl]
  · show g (T (ν z, r 1 z, z)) = ta
    rw [(hval 1 z z.2).2]
    simp only [r, na, Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    field_simp
    ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}
  {Θ : ℝ → M → M} {U U' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ}
  {q q' t₀ t₀' : ℤ} {c c' d d' t ta tb c₂ d₂ : ℝ} {η : I} {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ}
  {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}} {cc : ZMod n → C(I, {y : M // h y = ta})}

namespace IsBandPushed

variable (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
include hp

/-- **Loops on a spanning level have null push.** -/
theorem homotopic_refl_on_spanning_level (hS : IsStripSide a U Φ ψ δ q t₀)
    (G : IsBandGraph γ a h ta τ θ θ' w P cc) {e : ℤ} (he : ∀ i, θ' i + δ = θ (i + e))
    (B : IsBandMap γ α a) (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (hUU : Disjoint U U')
    (hcompl : U ∪ U' = (a '' strip)ᶜ) [NeZero n] [CompactSpace {y : M // h y = ta}]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}] (hP : IsArcGraph P cc)
    (hta : ta ∈ Icc c d) (hta' : ta ∈ Icc c' d') (hq' : q' ≠ 0)
    (hfree : ∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ t) x)) {N : ℕ}
    (hN : IsHomologyFinite {y : M // h y = ta} N)
    (hmeet : ∀ x : {y : M // h y = ta}, (connectedComponent x ∩ graph P cc).Nonempty)
    (hfaces : ∀ x ∈ (graph P cc)ᶜ,
      eulerCharacteristic ↥(connectedComponentIn (graph P cc)ᶜ x) = 1 ∨
      (eulerCharacteristic ↥(connectedComponentIn (graph P cc)ᶜ x) = 0 ∧
        ∃ l, IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ
          (IsStripSide.liftArc ψ G.family.arc) l (connectedComponentIn (graph P cc)ᶜ x)))
    {k : ℕ} {jc : ℤ} (hk : (k : ℤ) * (τ + e) = n * jc) (hw : q * jc + t₀ * k ≠ 0)
    {z₀ : ↥(bandDomain (h ∘ a) c' d')} (Z : Path z₀ z₀) (hlev : ∀ s, h (a (Z s)) = ta) :
    (Z.map hp.push.continuous).Homotopic (Path.refl _) := by
  by_cases hmet : ∃ s m, ∃ y ∈ Icc (-1 : ℝ) 1,
      ((Z s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ) = w m y
  · obtain ⟨s, m, y, hy, hsy⟩ := hmet
    have hD : w m '' Icc (-1) 1 ⊆ bandDomain (h ∘ a) c' d' := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(G.family.arc m).abs_fst_le hv,
        show (h ∘ a) _ ∈ _ from ((G.family.arc m).level v hv).symm ▸ hta'⟩
    exact ((homotopic_refl_of_arc G.regular (G.family.arc m) hD Z
      (fun u => ⟨(Z u).2.1, hlev u⟩) ⟨y, hy, hsy.symm⟩).map hp.push).trans (Path.Homotopic.refl _)
  · push Not at hmet
    refine hp.homotopic_refl_of_loop hS G he B hS' hUU hcompl hP hta hq' hfree hN hmeet hfaces hk hw
      Z hlev (fun s => (Z s).2.1.lt_of_ne fun h1 => ?_) fun s m v hv => hmet s m v hv
    rcases (abs_eq zero_le_one).1 h1 with h1 | h1
    · obtain ⟨i, hi⟩ := G.right_zero (Z s : ℝ × ℝ).2 (by rw [← h1]; exact hlev s)
      refine hmet s (i - τ) 1 (by norm_num) ?_
      rw [G.family.right, sub_add_cancel, hi, ← h1]
    · obtain ⟨i, hi⟩ := G.left_zero (Z s : ℝ × ℝ).2 (by rw [← h1]; exact hlev s)
      refine hmet s i (-1) (by norm_num) ?_
      rw [G.family.left, hi, ← h1]

omit [T2Space M] in
/-- A loop of a collar is null after the push, if those on one of its levels are. -/
theorem homotopic_refl_of_collar {c₁ : ℝ} (hc : c' ≤ c₁) (h₁₂ : c₁ < c₂) (hd : c₂ ≤ d')
    (hreg : ∀ r ∈ Icc c₁ c₂, IsRegularLevel (h ∘ a) r) (hta : ta ∈ Icc c₁ c₂)
    (hnull : ∀ (x : ↥(bandDomain (h ∘ a) c' d')) (Z : Path x x), (∀ s, h (a (Z s)) = ta) →
      (Z.map hp.push.continuous).Homotopic (Path.refl _))
    {x : ↥(bandDomain (h ∘ a) c' d')} (l : Path x x) (hl : ∀ s, (h ∘ a) (l s) ∈ Icc c₁ c₂) :
    (l.map hp.push.continuous).Homotopic (Path.refl _) := by
  obtain ⟨R, ⟨H⟩, hR⟩ := exists_homotopic_id_level h₁₂ hreg hta
  let x' : ↥(bandDomain (h ∘ a) c₁ c₂) := ⟨x, x.2.1, by simpa using hl 0⟩
  let inc : C(↥(bandDomain (h ∘ a) c₁ c₂), ↥(bandDomain (h ∘ a) c' d')) :=
    ⟨fun z => ⟨z, bandDomain_mono hc hd z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let l' : Path x' x' := ⟨⟨fun s => ⟨l s, (l s).2.1, hl s⟩,
    (continuous_subtype_val.comp l.continuous).subtype_mk _⟩, Subtype.ext (by simp [x']),
    Subtype.ext (by simp [x'])⟩
  set f : C(↥(bandDomain (h ∘ a) c₁ c₂), LevelOff h γ t) := hp.push.comp inc
  let K : f.Homotopy (f.comp R) := ((ContinuousMap.Homotopy.refl f).comp H).cast f.comp_id rfl
  have h0 : (l'.map (f.comp R).continuous).Homotopic (Path.refl _) :=
    hnull (inc (R x')) ((l'.map R.continuous).map inc.continuous) fun s => hR (l' s)
  have h1 : ((l'.map f.continuous).trans (K.evalAt x')).Homotopic
      ((K.evalAt x').trans (l'.map (f.comp R).continuous)) := Path.Homotopic.map_trans_evalAt _ _
  rw [← Path.Homotopic.Quotient.eq] at h0 h1 ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl] at h0 h1 ⊢
  rw [h0, Path.Homotopic.Quotient.trans_refl] at h1
  have h2 := congrArg
    (fun z => z.trans (Path.Homotopic.Quotient.mk (K.evalAt x')).symm) h1
  simp [Path.Homotopic.Quotient.trans_assoc] at h2
  exact h2

omit [T2Space M] in
/-- **Transport between two spanning levels.** If the loops of two levels have null push and the
collars outside are regular, paths between the levels with the same ends have homotopic pushes. -/
theorem homotopic_push_of_collars (hc₂ : c' < c₂) (hcd : c₂ ≤ d₂) (hd₂ : d₂ < d')
    (hlow : ∀ r ∈ Icc c' c₂, IsRegularLevel (h ∘ a) r)
    (hhigh : ∀ r ∈ Icc d₂ d', IsRegularLevel (h ∘ a) r)
    (hta : ta ∈ Ioc c' c₂) (htb : tb ∈ Ico d₂ d')
    (hnull : ∀ r ∈ ({ta, tb} : Set ℝ), ∀ (x : ↥(bandDomain (h ∘ a) c' d')) (Z : Path x x),
      (∀ s, h (a (Z s)) = r) → (Z.map hp.push.continuous).Homotopic (Path.refl _))
    {x y : ↥(bandDomain (h ∘ a) c' d')} (p q : Path x y)
    (hpm : ∀ s, (h ∘ a) (p s) ∈ Icc ta tb) (hqm : ∀ s, (h ∘ a) (q s) ∈ Icc ta tb) :
    (p.map hp.push.continuous).Homotopic (q.map hp.push.continuous) := by
  have hg : Continuous (h ∘ a) := (hlow c' (left_mem_Icc.2 hc₂.le)).smooth.continuous
  have hsub : Icc ta tb ⊆ Ioo c' d' := Icc_subset_Ioo hta.1 htb.2
  refine hp.homotopic_push hg hc₂ hd₂ (fun x l hl => ?_) p q (fun s => hsub (hpm s))
    fun s => hsub (hqm s)
  have hlc : Continuous fun s => (h ∘ a) (l s) :=
    hg.comp (continuous_subtype_val.comp l.continuous)
  by_cases hlo : ∀ s, (h ∘ a) (l s) ≤ c₂
  · exact hp.homotopic_refl_of_collar le_rfl hc₂ (by linarith) hlow ⟨hta.1.le, hta.2⟩
      (hnull ta (by simp)) l fun s => ⟨(l s).2.2.1, hlo s⟩
  · simp only [not_forall, not_le] at hlo
    obtain ⟨u, hu⟩ := hlo
    refine hp.homotopic_refl_of_collar (by linarith) hd₂ le_rfl hhigh ⟨htb.1, htb.2.le⟩
      (hnull tb (by simp)) l fun s => ⟨?_, (l s).2.2.2⟩
    by_contra hs
    have hs' : (h ∘ a) (l s) < c₂ := (hl s).resolve_right (by linarith [not_le.1 hs])
    obtain ⟨v, hv⟩ := intermediate_value_univ s u hlc ⟨hs'.le, hu.le⟩
    rcases hl v with hv' | hv' <;> simp only [show (h ∘ a) (l v) = c₂ from hv] at hv' <;> linarith

end IsBandPushed

end Manifold3.SeifertIsotopy

end
