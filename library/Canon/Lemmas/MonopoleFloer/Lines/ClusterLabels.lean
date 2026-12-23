/-
Maps of monopole Floer theory which are given by trajectories respect the clusters.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterMaps
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.LabelLimits
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData

/-!
# Labels along trajectories

If the labels of pairs do not rise along trajectories, then maps whose entries are given by
trajectories respect the clusters of generators.  Even without trajectories the action does not
rise, if the values hardly do and the actions have gaps.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isClusterMap_of_areJoined`: maps given by trajectories.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLevelled.label_le`: the action does not rise.
-/

open Filter Finsupp MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {Λ : Type*} {A : Λ → ℝ} {D : SliceDatum}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {c c' : D.Change} {κ b b' a ε : ℝ}
  {l : c.datum.CriticalClass → Λ} {deg : c.datum.CriticalClass → ℤ}
  {l' : c'.datum.CriticalClass → Λ} {deg' : c'.datum.CriticalClass → ℤ}

/-- All representatives of a class of small action have labels. -/
theorem HasClusters.exists_mem_of_isRepresentedBy (hlab : IsLabelling D.isLocalFrameOn D.field lab)
    (hc : c.datum.HasClusters lab a l deg) {g : c.datum.CriticalClass} (hg : A (l g) ≤ a)
    {x : MonopoleFloer.Field D.Slice} (hx : g.IsRepresentedBy x) : ∃ m, x ∈ lab m := by
  obtain ⟨y, hy, m, hm⟩ := hc.exists_mem hg
  obtain ⟨h, hh, rfl⟩ := hy.iff.1 hx
  obtain ⟨σ, -, hσ⟩ := hlab.exists_gaugeField_mem hh
  exact ⟨σ m, hσ m y hm hy.isMonopole.smooth⟩

/-- **The value falls by a bounded amount** from a pair with a label to another stationary pair, if
the degree does not rise. -/
theorem IsLevelled.value_sub_le (hκ : 0 < κ) (h : c.datum.IsLevelled lab κ b a ε)
    (h' : c'.datum.IsLevelled lab κ b' a ε) (hb : |b - b'| ≤ 1) (hε : ε ≤ 1)
    {x y : MonopoleFloer.Field D.Slice} {j k : ℤ} {m : GradedLabel A}
    (hx : IsStationary D.isLocalFrameOn D.field c.perturbation x) (hxj : c.datum.HasDegree x j)
    (hxm : x ∈ lab m) (hm : A m.label ≤ a)
    (hy : IsStationary D.isLocalFrameOn D.field c'.perturbation y) (hyk : c'.datum.HasDegree y k)
    (hkj : k ≤ j) : c.datum.value x 0 - c'.datum.value y 0 ≤ (a + 4) / κ := by
  have h1 := (abs_le.1 (h.abs_sub_le hx hxj hxm)).2
  have h2 := h'.neg_two_le hy hyk
  have h3 : (0 : ℝ) ≤ κ * (2 * Real.pi ^ 2 * (j - k)) := by
    have : (k : ℝ) ≤ j := Int.cast_le.2 hkj
    exact mul_nonneg hκ.le (mul_nonneg (by positivity) (sub_nonneg.2 this))
  rw [le_div_iff₀ hκ]
  simp only [value] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  linarith [neg_le_abs (b - b')]

/-- **Maps given by trajectories respect the clusters**, if these do not raise labels. -/
theorem isClusterMap_of_areJoined {ι : Type*} [Fintype ι]
    {q : ι → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {B : ℕ → ℝ} {n : ℕ}
    {ρ E : ℝ} (hlab : IsLabelling D.isLocalFrameOn D.field lab)
    (hk : KeepsLabels D.isLocalFrameOn D.field lab q B n ρ E) (hq : ∃ i, q i = c'.perturbation)
    (hκ : 0 < κ) (h : c.datum.IsLevelled lab κ b a ε) (h' : c'.datum.IsLevelled lab κ b' a ε)
    (hb : |b - b'| ≤ 1) (hε : ε ≤ 1) (hE : 5 * ((a + 4) / κ) + 2 ≤ E)
    (hc : c.datum.HasClusters lab a l deg) (hc' : c'.datum.HasClusters lab a l' deg') {e : ℤ}
    (he : e ≤ 0) {F : (c.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (c'.datum.CriticalClass →₀ ℤ)}
    (hF : ∀ g g', F (single g 1) g' ≠ 0 → c.AreJoined c' q B n ρ e g g') :
    IsClusterMap A a l deg l' deg' e F := by
  intro g hg g' hgg'
  obtain ⟨p, z, x, y, hp, hz, hzx, hzy, hx, hy, hxy, hE'⟩ := hF g g' hgg'
  obtain ⟨m, hm⟩ := hc.exists_mem_of_isRepresentedBy hlab hg hx
  obtain ⟨k, hxk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := c.datum) hx.isMonopole.smooth)
  have hyk := hxy k hxk
  obtain ⟨h1, h2⟩ := hc.eq_of_mem hx hxk hm
  have h3 := h.value_sub_le hκ h' hb hε hx.isMonopole.toIsStationary hxk hm (h1 ▸ hg)
    hy.isMonopole.toIsStationary hyk (by omega)
  obtain ⟨i, hi⟩ := hq
  obtain ⟨m', hm', hy'⟩ := hk.exists_le_of_tendsToField hlab hz.1 hp
    (fun t => hz.2 t (Set.mem_univ t)) (fun s t hst => (hE' s t hst).trans (by linarith))
    hx.isMonopole.smooth hzx hzy (i := i) (hi ▸ hy.isMonopole.toIsStationary) hm
  obtain ⟨h6, h7⟩ := hc'.eq_of_mem hy hyk hy'
  rw [h1, h2, h6, h7]
  obtain rfl | ⟨h8, h9⟩ := hm'
  · exact .inl ⟨rfl, by ring⟩
  · exact .inr ⟨h8, by linarith⟩

/-- **The action does not rise** from one class to the next, if the actions have gaps. -/
theorem IsLevelled.label_le (hlab : IsLabelling D.isLocalFrameOn D.field lab) {γ : ℝ}
    (hA : ∀ l, A l ≤ a → A l + γ ≤ a ∧ ∀ l', A l' < A l + γ → A l' ≤ A l) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (h : c.datum.IsLevelled lab κ b a ε) (h' : c'.datum.IsLevelled lab κ b' a ε)
    (hc : c.datum.HasClusters lab a l deg) (hc' : c'.datum.HasClusters lab a l' deg') {j : ℤ}
    {η : ℝ} (hγ : κ * (η + 2 * Real.pi ^ 2 * j) + |b - b'| + 3 * ε ≤ γ) {g g'}
    (hn : c.datum.IsNext c'.datum j η g g') (hg : A (l g) ≤ a) : A (l' g') ≤ A (l g) := by
  obtain ⟨x, y, k, rfl, rfl, hxk, hyk, hv⟩ := hn
  obtain ⟨m, hm⟩ := hc.exists_mem_of_isRepresentedBy hlab hg x.isRepresentedBy
  obtain ⟨h1, -⟩ := hc.eq_of_mem x.isRepresentedBy hxk hm
  have h2 := (abs_le.1 (h.abs_sub_le x.isRepresentedBy.isMonopole.toIsStationary hxk hm)).2
  have h3 : κ * c'.datum.value y (k + j) + b' ≤ A (l x.toClass) + γ - 2 * ε := by
    have h4 := mul_le_mul_of_nonneg_left hv hκ
    simp only [value] at h2 h4 ⊢
    push_cast at h2 h4 ⊢
    rw [h1]
    linarith [neg_le_abs (b - b')]
  have hy := y.isRepresentedBy.isMonopole.toIsStationary
  obtain ⟨m', hm'⟩ := h'.exists_mem hy hyk (by linarith [(hA _ hg).1])
  have h5 := (abs_le.1 (h'.abs_sub_le hy hyk hm')).1
  obtain ⟨h6, -⟩ := hc'.eq_of_mem y.isRepresentedBy hyk hm'
  exact (hA _ hg).2 _ (by rw [h6]; linarith)

end FurtherProofs.MonopoleKnot.SliceDatum
