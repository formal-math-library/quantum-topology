/-
Solutions between pairs with labels tend to monopoles.
-/
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearPairs
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# The ends of limits

Clusters of stationary pairs have labels.  A limit of solutions of the Seiberg-Witten equations for
a moving one-form has finite energy, and its pairs have labels at early and late times.  If the
stationary pairs with these labels are nondegenerate monopoles, it tends to such monopoles at both
ends.  For this we apply the decay of trajectories to the region of all limits of pairs with these
labels.

## Main results

* `FurtherProofs.MonopoleKnot.exists_tendsToField_of_mem_label`: one end.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_isMovingLine_of_label`: both ends.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten (contMDiff_direction)
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Ends

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {Λ : Type*} [Preorder Λ]
  {lab : Λ → Set (MonopoleFloer.Field Y)} {K : Set Λ}

omit [T2Space Y] [CompactSpace Y] in
/-- Limits of pairs with labels in a set have no other labels. -/
private theorem mem_of_limit (hlab : IsLabelling he u lab) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (h : ∀ k, ∀ r > 0, ∃ l ∈ K, ∃ y ∈ lab l,
      IsSmoothField y ∧ fieldNorm e k (y - x) < r) {l : Λ} (hl : x ∈ lab l) : l ∈ K := by
  obtain ⟨k, r, hr, hy⟩ := hlab.exists_forall_mem hl hx
  obtain ⟨m, hm, y, hym, hys, hyx⟩ := h k r hr
  exact hlab.eq_of_mem hym (hy y hys hyx) ▸ hm

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hK : ∀ g ∈ gaugeGroup Y, ∀ l ∈ K, ∀ x ∈ lab l, IsSmoothField x →
    ∃ m ∈ K, gaugeField he u g x ∈ lab m)
include hu hu0 hK

omit [Preorder Λ] in
/-- The limits of pairs with labels in a set that gauge transformations keep are a region. -/
private theorem isRegion_limits : IsRegion he u
    {x | IsSmoothField x ∧ ∀ k, ∀ r > 0, ∃ l ∈ K, ∃ y ∈ lab l,
      IsSmoothField y ∧ fieldNorm e k (y - x) < r} where
  gaugeField_mem g hg x hx := by
    refine ⟨isSmoothField_gaugeField (contMDiff_direction he u hu hu0) hg hx.1, fun k r hr => ?_⟩
    choose l hl y hy hys hyx using fun n : ℕ => hx.2 k _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    obtain ⟨n, hn⟩ := ((tendsto_fieldNorm_gaugeField (he := he) hu hu0 hg hys hx.1 k
      (squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (hyx n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)).eventually_lt_const hr).exists
    obtain ⟨m, hm, hmy⟩ := hK g hg _ (hl n) _ (hy n) (hys n)
    exact ⟨m, hm, _, hmy, isSmoothField_gaugeField (contMDiff_direction he u hu hu0) hg (hys n), hn⟩
  mem_of_near y hy h := by
    refine ⟨hy, fun k r hr => ?_⟩
    obtain ⟨x, hx, hxs, hxy⟩ := h k (r / 2) (half_pos hr)
    obtain ⟨l, hl, z, hz, hzs, hzx⟩ := hx.2 k (r / 2) (half_pos hr)
    exact ⟨l, hl, z, hz, hzs, (fieldNorm_sub_le he hzs hxs hy k).trans_lt (by linarith)⟩

variable {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Trajectories of finite energy whose pairs have a label** tend to a stationary pair with this
label, if the functional is Morse at all stationary pairs whose labels lie in a set with this label
that gauge transformations keep. -/
theorem exists_tendsToField_of_mem_label [ConnectedSpace Y] (hq : IsTame he u q)
    (hlab : IsLabelling he u lab) {B : ℕ → ℝ} {n : ℕ} {ρ E : ℝ}
    (hqL : KeepsLabels he u lab (fun _ : Unit => q) B n ρ E)
    (hM : ∀ l ∈ K, ∀ x ∈ lab l, IsStationary he u q x → IsMorseAt he u q x) {I : Set ℝ}
    {v : ℝ → MonopoleFloer.Field Y} (hv : IsFlowOn he u (fun _ => q) I v) {C : ℝ}
    (hC : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 v t) ^ 2 ≤ C) {F : Filter ℝ}
    (hF : F = atBot ∨ F = atTop) (hI : I ∈ F) {l : Λ} (hl : l ∈ K) (h : ∀ᶠ t in F, v t ∈ lab l) :
    ∃ x ∈ lab l, IsStationary he u q x ∧ TendsToField e F v x := by
  have hvs := isSmoothField_slice hv.1
  set Ω := {x | IsSmoothField x ∧ ∀ k, ∀ r > 0, ∃ l ∈ K, ∃ y ∈ lab l,
    IsSmoothField y ∧ fieldNorm e k (y - x) < r}
  have hR : IsRegion he u Ω := isRegion_limits hu hu0 hK
  have hex (x) (hx : IsStationary he u q x) (hx' : ∀ k, ∀ r > 0, ∃ l, ∃ y ∈ lab l,
      IsSmoothField y ∧ fieldNorm e k (y - x) < r) : ∃ l, x ∈ lab l :=
    hqL.exists_mem (w := fun _ => 1) (fun _ => zero_le_one) (by simp) (by simpa using hx) hx'
  have hMΩ : IsMorse he u q Ω := by
    refine ⟨hR, fun x hx hx' => ?_⟩
    obtain ⟨l, hl⟩ := hex x hx' fun k r hr => (hx.2 k r hr).imp fun _ h => h.2
    exact hM l (mem_of_limit hlab hx.1 hx.2 hl) x hl hx'
  have hΩ : ∀ᶠ t in F, v t ∈ Ω := h.mono fun t ht => ⟨hvs t, fun k r hr =>
    ⟨l, hl, v t, ht, hvs t, by simpa [fieldNorm_zero_right] using hr⟩⟩
  obtain ⟨y, hy, hvy⟩ : ∃ y, IsStationary he u q y ∧ TendsToField e F v y := by
    rcases hF with rfl | rfl
    · obtain ⟨_, -, h1⟩ := hMΩ.exists_tendsToField_atBot hu hu0 hq
      obtain ⟨b, hb⟩ := eventually_atBot.1 (hΩ.and hI)
      obtain ⟨y, hy, hvy, -⟩ := h1 v b C fun a ha =>
        ⟨⟨hv.mono fun t ht => (hb t ht.2).2, fun t ht => (hb t ht.2).1⟩, hC a b ha⟩
      exact ⟨y, hy, hvy⟩
    · obtain ⟨_, -, h1⟩ := hMΩ.exists_tendsToField_atTop hu hu0 hq
      obtain ⟨a, ha⟩ := eventually_atTop.1 (hΩ.and hI)
      obtain ⟨y, hy, hvy, -⟩ := h1 v a C fun b hb =>
        ⟨⟨hv.mono fun t ht => (ha t ht.1).2, fun t ht => (ha t ht.1).1⟩, hC a b hb⟩
      exact ⟨y, hy, hvy⟩
  have hF' : F.NeBot := by
    rcases hF with rfl | rfl <;> infer_instance
  have hlim (k : ℕ) (r) (hr : r > 0) : ∃ m ∈ ({l} : Set Λ), ∃ z ∈ lab m,
      IsSmoothField z ∧ fieldNorm e k (z - y) < r := by
    obtain ⟨t, ht, hty⟩ := (h.and
      (((tendsToField_iff he hvs hy.smooth).1 hvy k).eventually_lt_const hr)).exists
    exact ⟨l, rfl, v t, ht, hvs t, hty⟩
  obtain ⟨m, hm⟩ := hex y hy fun k r hr => (hlim k r hr).imp fun _ h => h.2
  exact ⟨y, mem_of_limit hlab hy.smooth hlim hm ▸ hm, hy, hvy⟩

end Ends

variable {D : SliceDatum} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ}
  {η : Fin n → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z v : ℝ → MonopoleFloer.Field D.Slice} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}

/-- **Solutions of finite energy** between two labels tend to monopoles at both ends, if those with
these labels are nondegenerate. -/
theorem SliceDatum.IsRigidLine.exists_isMovingLine_of_label (h : D.IsRigidLine w S b η x y z)
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v)
    (hlab : IsLabelling D.isLocalFrameOn D.field lab)
    (hgl : ∀ g ∈ gaugeGroup D.Slice, ∀ m, ∀ x ∈ lab m, IsSmoothField x → ∃ m', m'.label = m.label ∧
      gaugeField D.isLocalFrameOn D.field g x ∈ lab m') {E : ℝ}
    (hK : ∀ s ∈ ({-S, S} : Set ℝ), KeepsLabels D.isLocalFrameOn D.field lab
      (fun (_ : Unit) _ => (w s, 0)) (fun _ => 1) 0 0 E)
    (hvE : ∃ C, ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ C)
    {l m : GradedLabel A} (hn : ∀ k, ∀ p ∈ lab k,
      (k.label = l.label → IsStationary D.isLocalFrameOn D.field (fun _ => (w (-S), 0)) p →
        (D.perturb (h.isTame (-S))).IsNondegenerate p) ∧
      (k.label = m.label → IsStationary D.isLocalFrameOn D.field (fun _ => (w S, 0)) p →
        (D.perturb (h.isTame S)).IsNondegenerate p))
    (hl : ∀ᶠ t in atBot, v t ∈ lab l) (hm : ∀ᶠ t in atTop, v t ∈ lab m) :
    ∃ x' ∈ lab l, ∃ y' ∈ lab m, (D.perturb (h.isTame (-S))).IsNondegenerate x' ∧
      (D.perturb (h.isTame S)).IsNondegenerate y' ∧
        IsMovingLine D.isLocalFrameOn D.field w x' y' v ∧ TendsToField D.frame atTop v y' := by
  obtain ⟨C, hC⟩ := hvE
  have hv' := fun t => hv.2 t (mem_univ t)
  have hg (c : Λ) (g) (hg : g ∈ gaugeGroup D.Slice) (k) (hk : k ∈ {k : GradedLabel A | k.label = c})
      (x) (hx : x ∈ lab k) (hxs : IsSmoothField x) : ∃ m ∈ {k : GradedLabel A | k.label = c},
      gaugeField D.isLocalFrameOn D.field g x ∈ lab m :=
    (hgl g hg k x hx hxs).imp fun _ h => ⟨h.1.trans hk, h.2⟩
  obtain ⟨x', hx', hxs, hvx⟩ := exists_tendsToField_of_mem_label D.contMDiff_field D.field_ne_zero
    (hg l.label) (h.isTame (-S)) hlab (hK _ (mem_insert _ _))
      (fun k hk p hp hps => ((hn k p hp).1 hk hps).isMorseAt) (I := Iic (-S))
        ⟨hv.1, fun t ht => by simpa only [h.eq_left ht] using hv' t⟩ hC (.inl rfl) (Iic_mem_atBot _)
          rfl hl
  obtain ⟨y', hy', hys, hvy⟩ := exists_tendsToField_of_mem_label D.contMDiff_field D.field_ne_zero
    (hg m.label) (h.isTame S) hlab (hK _ (mem_insert_of_mem _ rfl))
      (fun k hk p hp hps => ((hn k p hp).2 hk hps).isMorseAt) (I := Ici S)
        ⟨hv.1, fun t ht => by simpa only [h.eq_right ht] using hv' t⟩ hC (.inr rfl)
          (Ici_mem_atTop _) rfl hm
  exact ⟨x', hx', y', hy', (hn _ x' hx').1 rfl hxs, (hn _ y' hy').2 rfl hys, ⟨hv.1, hv', hvx, _,
    const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩, hvy⟩

end FurtherProofs.MonopoleKnot
