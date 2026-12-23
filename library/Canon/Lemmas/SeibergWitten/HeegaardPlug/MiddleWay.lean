/-
The way from a field with turned handles to its image under an isotopy.
-/
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.DiffeomorphDeriv
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightWay

/-!
# The middle way

An isotopy that turns a handle takes a field `G` with turned handles to another such field `G'`. The
images of `G` between them need not have turned handles, but those of the field of the plug do. So
we go from `G` to the field of the plug, turn it, and go on to `G'`.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.field_eq_iff`: fields in one frame.

In the namespace `SeibergWitten.HeegaardPlug.AlignedField.HasVariants`:

* `exists_isVariantFamily`: the variants between a field with turned handles and the field of the
  plug.
* `exists_isStraightWay_of_pullback`: **their images under the isotopy lead to a static field.**
-/

open Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Exact fields in one frame agree if and only if their two-forms do. -/
theorem ExactField.field_eq_iff {G G' : ExactField o} (h : G.frame = G'.frame) :
    G.field = G'.field ↔ extDeriv (𝓡 3) G.form = extDeriv (𝓡 3) G'.form := by
  refine ⟨fun h' => funext fun x => ?_, fun h' => ?_⟩
  · ext v
    have h1 (u : TangentSpace (𝓡 3) x) : ∑ k, G.coord x u k • G.frame k x = u := G.vector_coord x u
    have h2 : v = ![∑ k, G.coord x (v 0) k • G.frame k x, ∑ k, G.coord x (v 1) k • G.frame k x] :=
      funext fun i => by fin_cases i <;> exact (h1 _).symm
    rw [h2, G.extDeriv_apply, h, G'.extDeriv_apply, h']
  · funext x k
    rw [G.field_apply, G'.field_apply, h, h']

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {l C E μ' : ℝ}

/-- **The middle way** from the field `G` to its image `G'` under the isotopy `Ξ`, which moves from
`1` to `5`: from `G` to the field of the plug, which the isotopy turns to `F' u`, and on to `G'`. -/
private theorem AlignedField.HasTurnedHandles.exists_middleWay {G G' : ExactField o}
    (hG : N.HasTurnedHandles l C 1 G) (hG' : N.HasTurnedHandles l C 1 G')
    {Ξ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΞ : ∀ u ≤ 1, ⇑(Ξ u) = id) (hΞ' : ∀ u ≥ 5, Ξ u = Ξ 5)
    (hGG : pullback (𝓡 3) (𝓡 3) (Ξ 5) (extDeriv (𝓡 3) G'.form) = extDeriv (𝓡 3) G.form)
    {F' : ℝ → ExactField o} (hF' : ∀ u, N.HasTurnedHandles l C 0 (F' u))
    (hFs : IsSmoothFunctionFamily fun u x k => (F' u).form x fun _ => N.frame k x)
    (hFΞ : ∀ u, pullback (𝓡 3) (𝓡 3) (Ξ u) (extDeriv (𝓡 3) (F' u).form) = extDeriv (𝓡 3) F.form) :
    ∃ (t : ℝ → ℝ) (K : ℝ → ExactField o), ContDiff ℝ ∞ t ∧ (∀ u, t u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, N.HasTurnedHandles l C (t u) (K u)) ∧
      (IsSmoothFunctionFamily fun u x k => (K u).form x fun _ => N.frame k x) ∧
      (K 0).field = G.field ∧ (∀ u ≥ 6, (K u).field = G'.field) ∧
      ∀ u, let q := Real.smoothTransition
        let m := q (q u - q (u - 5))
        pullback (𝓡 3) (𝓡 3) (Ξ u) (extDeriv (𝓡 3) (K u).form) =
          (1 - m) • extDeriv (𝓡 3) G.form + m • extDeriv (𝓡 3) F.form := by
  set q := Real.smoothTransition
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hq0 {t : ℝ} (ht : t ≤ 0) : q t = 0 := Real.smoothTransition.zero_of_nonpos ht
  have hq1 {t : ℝ} (ht : 1 ≤ t) : q t = 1 := Real.smoothTransition.one_of_one_le ht
  have hq01 (t : ℝ) : q t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hconst {G : ExactField o} : IsSmoothFunctionFamily
      fun (_ : ℝ) x k => G.form x fun _ => N.frame k x :=
    contMDiff_pi_space.2 fun k =>
      (VortexSurface.contMDiff_apply_frame N.isFrame G.isSmoothForm k).comp contMDiff_snd
  obtain ⟨K₁, h1, h1s, h1f⟩ := HasTurnedHandles.exists_combination (fun _ : ℝ => hG) (fun _ => hG')
    hconst hconst (hq.comp (contDiff_id.sub contDiff_const)) fun u => hq01 (u - 3)
  obtain ⟨K, h2, h2s, h2f⟩ := HasTurnedHandles.exists_combination h1 hF' h1s hFs
    (hq.comp (hq.sub (hq.comp (contDiff_id.sub contDiff_const)))) fun u => hq01 (q u - q (u - 5))
  have hd (u : ℝ) : extDeriv (𝓡 3) (K u).form = (1 - q (q u - q (u - 5))) •
      ((1 - q (u - 3)) • extDeriv (𝓡 3) G.form + q (u - 3) • extDeriv (𝓡 3) G'.form) +
        q (q u - q (u - 5)) • extDeriv (𝓡 3) (F' u).form := by
    have h3 {G G' G'' : ExactField o} {s : ℝ} (h : G''.form = (1 - s) • G.form + s • G'.form) :
        extDeriv (𝓡 3) G''.form = (1 - s) • extDeriv (𝓡 3) G.form + s • extDeriv (𝓡 3) G'.form := by
      rw [h, extDeriv_add (G.isSmoothForm.const_smul _) (G'.isSmoothForm.const_smul _),
        Manifold.extDeriv_smul, Manifold.extDeriv_smul]
    rw [h3 (h2f u).1, h3 (h1f u).1]
    rfl
  refine ⟨_, K, by fun_prop, fun u => ?_, h2, h2s, ?_, fun u hu => ?_, fun u => ?_⟩
  · simpa using ⟨(hq01 (q u - q (u - 5))).2, (hq01 (q u - q (u - 5))).1⟩
  · rw [(h2f 0).2, (h1f 0).2]
    simp only [Function.comp_apply, id]
    rw [hq0 (t := 0) le_rfl, hq0 (t := 0 - 5) (by norm_num), hq0 (t := 0 - 3) (by norm_num)]
    simp [q]
  · rw [(h2f u).2, (h1f u).2]
    simp only [Function.comp_apply, id]
    rw [hq1 (t := u) (by linarith), hq1 (t := u - 5) (by linarith), hq1 (t := u - 3) (by linarith)]
    simp [q]
  intro q' m
  have h3 : (1 - m) • pullback (𝓡 3) (𝓡 3) (Ξ u) ((1 - q (u - 3)) • extDeriv (𝓡 3) G.form +
      q (u - 3) • extDeriv (𝓡 3) G'.form) = (1 - m) • extDeriv (𝓡 3) G.form := by
    rcases le_total u 1 with hu | hu
    · rw [hq0 (t := u - 3) (by linarith), sub_zero, one_smul, zero_smul, add_zero, hΞ u hu,
        pullback_id]
    rcases le_total u 5 with hu' | hu'
    · have h4 : m = 1 := by
        simp only [m, q']
        rw [hq1 hu, hq0 (t := u - 5) (by linarith), sub_zero, hq1 le_rfl]
      rw [h4, sub_self, zero_smul, zero_smul]
    · rw [hq1 (t := u - 3) (by linarith), sub_self, one_smul, zero_smul, zero_add, hΞ' u hu', hGG]
  rw [hd, pullback_add, pullback_smul, pullback_smul, hFΞ]
  exact congrArg (· + m • extDeriv (𝓡 3) F.form) h3

/-- **A family of variants** from the field `G` to that of the plug. -/
theorem AlignedField.HasVariants.exists_isVariantFamily (hN : N.HasVariants l C E μ')
    {G F' : ExactField o} (hG : N.HasTurnedHandles l C 1 G) (hF' : N.HasTurnedHandles l C 0 F')
    (hFF : extDeriv (𝓡 3) F'.form = extDeriv (𝓡 3) F.form) :
    ∃ K : ℝ → ExactField o, F.IsVariantFamily A E μ' K ∧ (∀ m, (K m).frame = G.frame) ∧
      (K 0).field = G.field ∧ ∀ m, extDeriv (𝓡 3) (K m).form =
        (1 - m.smoothTransition) • extDeriv (𝓡 3) G.form +
          m.smoothTransition • extDeriv (𝓡 3) F.form := by
  set q := Real.smoothTransition
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hq01 (t : ℝ) : q t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hconst {G : ExactField o} : IsSmoothFunctionFamily
      fun (_ : ℝ × ℝ) x k => G.form x fun _ => N.frame k x :=
    contMDiff_pi_space.2 fun k =>
      (VortexSurface.contMDiff_apply_frame N.isFrame G.isSmoothForm k).comp contMDiff_snd
  obtain ⟨K₁, h1, h1s, h1f⟩ := HasTurnedHandles.exists_combination (fun _ : ℝ × ℝ => hG)
    (fun _ => hF') hconst hconst (hq.comp contDiff_fst) fun p => hq01 p.1
  obtain ⟨K, hK, h2⟩ := hN _ K₁ (by fun_prop) h1s fun p =>
    ⟨by simpa using ⟨(hq01 p.1).2, (hq01 p.1).1⟩, h1 p⟩
  refine ⟨K ∘ fun m : ℝ => (m, 0), hK.comp (by fun_prop), fun m =>
    (h2 (m, 0)).1.trans hG.frame_eq.symm, ?_, fun m => ?_⟩
  · refine (h2 (0, 0)).2.trans ((h1f (0, 0)).2.trans ?_)
    simp [q]
  · change extDeriv (𝓡 3) (K (m, 0)).form = _
    rw [(ExactField.field_eq_iff ((h2 (m, 0)).1.trans (h1 _).frame_eq.symm)).1 (h2 (m, 0)).2,
      (h1f (m, 0)).1, extDeriv_add (G.isSmoothForm.const_smul _) (F'.isSmoothForm.const_smul _),
      Manifold.extDeriv_smul, Manifold.extDeriv_smul, hFF]
    rfl

/-- **The square between the two ways** from `G₁` to `G₀`. The fields `K (u, 1)` are the images of
those between `G₁` and the field of the plug. -/
theorem AlignedField.HasVariants.exists_isStraightWay_of_pullback (hN : N.HasVariants l C E μ')
    {F₀ G₀ G₁ G' : ExactField o} (hF₀ : F₀.frame = N.frame) (hF₀F : F₀.form = F.form)
    (hG₀ : N.HasTurnedHandles l C 1 G₀) (hG₁ : N.HasTurnedHandles l C 1 G₁)
    (hG' : N.HasTurnedHandles l C 1 G') {Ξ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΞ : ∀ u ≤ 1, ⇑(Ξ u) = id)
    (hΞ' : ∀ u ≥ 5, Ξ u = Ξ 5)
    (hGG : pullback (𝓡 3) (𝓡 3) (Ξ 5) (extDeriv (𝓡 3) G'.form) = extDeriv (𝓡 3) G₁.form)
    {F' : ℝ → ExactField o} (hF' : ∀ u, N.HasTurnedHandles l C 0 (F' u))
    (hFs : IsSmoothFunctionFamily fun u x k => (F' u).form x fun _ => N.frame k x)
    (hFΞ : ∀ u, pullback (𝓡 3) (𝓡 3) (Ξ u) (extDeriv (𝓡 3) (F' u).form) = extDeriv (𝓡 3) F.form)
    {K : ℝ × ℝ → ExactField o} (hK : ∀ u, (K (u, 1)).frame = G₁.frame)
    (hKΞ : ∀ u, let q := Real.smoothTransition
      let m := q (q u - q (u - 5))
      extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡 3) (Ξ u) (K (u, 1)).form) =
        (1 - m) • extDeriv (𝓡 3) G₁.form + m • extDeriv (𝓡 3) F.form) {L : Set M}
    (hL : ∀ᶠ z in 𝓝ˢ L, G'.field z = G₀.field z) :
    ∃ K', F.IsVariantFamily A E μ' K' ∧ IsStraightWay F₀ G₀ G₁ L K K' := by
  obtain ⟨t, G, ht, ht1, hG, hGs, hG0, hG6, hGΞ⟩ :=
    hG₁.exists_middleWay hG' hΞ hΞ' hGG hF' hFs hFΞ
  have h0 : (F' 0).field = F₀.field := by
    have h1 := hFΞ 0
    rw [hΞ 0 zero_le_one, pullback_id] at h1
    rw [ExactField.field_eq_iff ((hF' 0).frame_eq.trans hF₀.symm), h1, hF₀F]
  obtain ⟨K', hK', h⟩ := hN.exists_isStraightWay (hF' 0) hG₀ hG₁ ht ht1 hG hGs hG0
    (fun u hu => (hG6 u hu).trans (hG6 6 le_rfl).symm) (K := K) (fun u _ => by
      have h1 := hKΞ u
      rw [extDeriv_pullback_diffeomorph] at h1
      rw [ExactField.field_eq_iff ((hG u).frame_eq.trans (hG₁.frame_eq.symm.trans (hK u).symm)),
        ← pullback_symm_pullback (Ξ u) (extDeriv (𝓡 3) (G u).form), hGΞ,
        ← pullback_symm_pullback (Ξ u) (extDeriv (𝓡 3) (K (u, 1)).form), h1])
    (hL.mono fun z hz => (congrFun (hG6 6 le_rfl) z).trans hz)
  exact ⟨K', hK', { h with field_official := h0 ▸ h.field_official }⟩

end SeibergWitten.HeegaardPlug
