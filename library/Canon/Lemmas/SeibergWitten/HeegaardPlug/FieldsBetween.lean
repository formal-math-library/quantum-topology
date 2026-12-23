/-
Fields between a stopped field and its late end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedSequence

/-!
# Fields between a stopped field and its end

A moving field comes to rest at early and late times. The fields between it and the field at late
times move less, and they have the same bounds. At last they do not move at all.

## Main results

* `SeibergWitten.HeegaardPlug.IsMovingField.lineMap_mem`: the values.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_derivSize_lineMap_le`: the bounds.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_isMotion_lineMap`: the motion.
* `SeibergWitten.HeegaardPlug.IsMovingField.isLargeSequence_lineMap`: solutions for large multiples.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A : Set M} {G₁ G₂ : ExactField o}
  {G : ℝ → ExactField o}

/-- The derivatives of paths of fields between a path and a fixed field. -/
private theorem derivSize_lineMap_le {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {w : M → Fin 3 → ℝ}
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {v : ℝ → M → Fin 3 → ℝ}
    (hv : IsSmoothFunctionFamily v) {c : ℝ} (hc : c ∈ Icc 0 1) (k : ℕ) :
    IsSmoothFunctionFamily (fun t => AffineMap.lineMap w (v t) c) ∧ ∀ t x,
      derivSize e k (fun t => AffineMap.lineMap w (v t) c) t x ≤
        derivSize e k (fun _ => w) t x + derivSize e k v t x := by
  let L (a : ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := a • .id ℝ _
  have key {a : ℝ} (ha : a ∈ Icc 0 1) {v : ℝ → M → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
      (t : ℝ) (x : M) :
      derivSize e k (fun t x => L a (v t x)) t x ≤ derivSize e k v t x := by
    have hL : ‖L a‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      change ‖a • x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg ha.1]
      exact mul_le_mul_of_nonneg_right ha.2 (norm_nonneg x)
    exact (derivSize_clm_le he (L a) k hv t x).trans
      (mul_le_of_le_one_left (derivSize_nonneg _ _ _ _) hL)
  have h0 : IsSmoothFunctionFamily fun _ : ℝ => w := LargeField.isSmoothFunctionFamily_const hw
  have h1 : (fun t => AffineMap.lineMap w (v t) c) = fun t x => L (1 - c) (w x) + L c (v t x) :=
    funext₂ fun t x => congrFun (AffineMap.lineMap_apply_module _ _ c) x
  have h2 := h0.clm_comp (L (1 - c))
  have h3 := hv.clm_comp (L c)
  rw [h1]
  exact ⟨h2.add h3, fun t x => (derivSize_add_le he k h2 h3 t x).trans (add_le_add
    (key ⟨sub_nonneg.2 hc.2, sub_le_self 1 hc.1⟩ h0 t x) (key hc hv t x))⟩

variable [T2Space M] [CompactSpace M]

/-- **The values** of the fields between a stopped field and its late end. -/
theorem IsMovingField.lineMap_mem (h : IsMovingField G A G₁ G₂) {x : M} {K : Set (Fin 3 → ℝ)}
    (hK : Convex ℝ K) (hK' : IsClosed K) (hG : ∀ s, (G s).field x ∈ K) {R : ℝ} (hR : 0 ≤ R) {c : ℝ}
    (hc : c ∈ Icc 0 1) (t : ℝ) :
    AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ R t) c x ∈ K := by
  have h1 := h.stoppedField_mem hK hK' hG hR
  have h2 : G₂.field x ∈ K := by
    rw [← (stoppedField_of_le (F := G) (G := G₁) (G' := G₂) hR le_rfl).2]
    exact h1 _
  rw [AffineMap.lineMap_apply_module]
  exact hK h2 (h1 t) (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)

/-- **The fields between a stopped field and its late end** have bounded derivatives. -/
theorem IsMovingField.exists_derivSize_lineMap_le (h : IsMovingField G A G₁ G₂) (k : ℕ) :
    ∃ C, ∀ R, ∀ c ∈ Icc (0 : ℝ) 1,
      let v t := AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ R t) c
      IsSmoothFunctionFamily v ∧ ∀ t x, derivSize G₁.frame k v t x ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_derivSize_stoppedField_le k
  obtain ⟨C', hC'⟩ := (IsSteady.const G₁.isFrame
    G₂.contMDiff).toHasBoundedDerivs.exists_derivSize_le G₁.isFrame k
  refine ⟨C' + C, fun R c hc => ?_⟩
  obtain ⟨h1, h2⟩ := derivSize_lineMap_le G₁.isFrame G₂.contMDiff (hC R).1 hc k
  exact ⟨h1, fun t x => (h2 t x).trans (add_le_add (hC' t x) ((hC R).2 t x))⟩

/-- **The fields between a stopped field and its late end** move in a small set. -/
theorem IsMovingField.exists_isMotion_lineMap {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
    {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L} (h : IsMovingField G A G₁ G₂)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (heG : ∀ k x, e k x = -G₁.frame k x)
    (hA : IsClosed A) (hF : ∀ x ∉ A, G₁.form x = F.form x ∧ ∀ k, G₁.frame k x = F.frame k x) :
    ∃ κ, ∀ R ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, F.IsMotion A e κ fun t =>
      AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ R (-t)) s := by
  obtain ⟨κ, hκ⟩ := h.exists_derivSize_lineMap_le 2
  obtain ⟨κ', hκ'⟩ := h.exists_isMotion heG hA hF
  obtain rfl : e = fun k x => -G₁.frame k x := funext₂ heG
  refine ⟨κ, fun R hR s hs => ?_⟩
  obtain ⟨S, hS⟩ := (hκ' R hR).exists_eq
  obtain ⟨v, hv⟩ : ∃ v : ℝ → M → Fin 3 → ℝ,
    ∀ t, v t = AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ R t) s := ⟨_, fun _ => rfl⟩
  have h1 := hκ R s hs
  simp only [← hv] at h1 ⊢
  exact {
    smooth := h1.1.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    exists_eq := ⟨S, fun t => by rw [hv, hv, hS]⟩
    derivSize_le := fun t x => (derivSize_comp_neg 2 _ t x).trans_le (h1.2 _ x)
    frame_eq := (hκ' R hR).frame_eq
    eq_field := fun t x hx => by
      rw [hv]
      exact h.lineMap_mem (convex_singleton _) isClosed_singleton (fun t =>
        ExactField.field_eq_of_eventually (G := F.toExactField)
          (mem_of_superset (hA.isOpen_compl.mem_nhds hx) fun y hy =>
            (h.form_eq t y hy).trans (hF y hy).1) fun k => by rw [h.frame_eq, (hF x hx).2])
        hR hs _ }

/-- **Solutions for larger and larger multiples** of fields between a stopped field and its late
end. -/
theorem IsMovingField.isLargeSequence_lineMap [MeasurableSpace M] [BorelSpace M]
    (h : IsMovingField G A G₁ G₂) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (heG : G₁.frame = e)
    {u : (x : M) → TangentSpace (𝓡 3) x} {r c : ℕ → ℝ} {c₀ : ℝ} (hr : Tendsto r atTop atTop)
    (hc : ∀ n, c n ∈ Icc 0 1) (hc₀ : Tendsto c atTop (𝓝 c₀)) {v : ℕ → ℝ → M → Fin 3 → ℝ}
    (hv : ∀ n t, v n t =
      AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (c n))
    {z : ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ n, IsFlowOn he u (fun t _ => (r n • v n t, 0)) univ (z n)) {E : ℝ}
    (hE : ∀ᶠ n in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity he u
      (fun t => r n • v n t) (z n) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤ E * r n) :
    IsLargeSequence he u v (fun t => AffineMap.lineMap G₂.field (G t).field c₀) r z := by
  obtain rfl : v = fun n t =>
    AffineMap.lineMap G₂.field (stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (c n) := funext₂ hv
  subst heG
  obtain ⟨D, hD⟩ := h.exists_derivSize_lineMap_le 3
  obtain ⟨D₁, hD₁⟩ := h.isSteady.1.toHasBoundedDerivs.exists_derivSize_le he 1
  obtain ⟨D₂, hD₂⟩ := (IsSteady.const he G₂.contMDiff).toHasBoundedDerivs.exists_derivSize_le he 1
  obtain ⟨h0, h1⟩ := derivSize_lineMap_le he G₂.contMDiff (v := fun t => (G t).field)
    h.isSteady.1.contMDiff (isClosed_Icc.mem_of_tendsto hc₀ (.of_forall hc)) 1
  refine ⟨hr, fun n => (hD _ _ (hc n)).1, h0, hz, fun t x => ?_, ⟨max (D₂ + D₁) D, fun t y =>
    ((h1 t y).trans (add_le_add (hD₂ t y) (hD₁ t y))).trans (le_max_left _ _),
      fun s => .of_forall fun n t _ y => ((hD _ _ (hc n)).2 t y).trans (le_max_right _ _)⟩,
        ⟨E, fun s => hE.mono fun n hn => hn s⟩⟩
  have h2 : Tendsto (fun n => stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t x) atTop
      (𝓝 ((G t).field x)) := by
    refine (tendsto_const_nhds (x := (G t).field x)).congr_dist (squeeze_zero' (.of_forall fun n =>
      dist_nonneg) ?_ hr.inv_tendsto_atTop)
    filter_upwards [hr.eventually h.eventually_mul_norm_sub_le, hr.eventually_gt_atTop 0]
      with n hn hrn
    rw [dist_comm, dist_eq_norm, Pi.inv_apply, ← one_div, le_div_iff₀' hrn]
    exact hn _ _
  have h3 (a b : M → Fin 3 → ℝ) (c : ℝ) : AffineMap.lineMap a b c x =
      (1 - c) • a x + c • b x := congrFun (AffineMap.lineMap_apply_module a b c) x
  simp only [h3]
  exact ((hc₀.const_sub 1).smul_const _).add (hc₀.smul h2)

end SeibergWitten.HeegaardPlug
