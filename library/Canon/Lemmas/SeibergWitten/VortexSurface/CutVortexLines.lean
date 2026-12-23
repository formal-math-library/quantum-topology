/-
Long lines with vortices which are cut near one of their ends.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MovedOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CutLines
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionLimits

/-!
# Lines with vortices which are cut

The linearised monopole equations along a long line have further unknowns and equations, which are
concentrated at vortices. If some of these lie near one end of the line, then the equations are cut
there. Both parts are invertible, and the signs multiply.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.sign_vortexLine_early`: the early end is cut off.
* `FurtherProofs.MonopoleKnot.SliceDatum.sign_vortexLine_late`: the late end is cut off.
-/

open Filter Manifold MeasureTheory MonopoleFloer SeibergWitten.VortexSurface Set Topology
open scoped BoundedContinuousFunction Manifold Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ}

/-- Operators with further unknowns and equations depend continuously on them. -/
theorem _root_.Continuous.borderedBy {X : Type*} [TopologicalSpace X] {T : X → E →L[ℝ] F}
    {ψ : X → Fin p → F} {w : X → Fin q → E →L[ℝ] ℝ} (hT : Continuous T)
    (hψ : ∀ i, Continuous fun x => ψ x i) (hw : ∀ j, Continuous fun x => w x j)
    (M : Matrix (Fin q) (Fin p) ℝ) :
    Continuous fun x => InstantonKnot.borderedBy (T x) (ψ x) (w x) M := by
  have h (x : X) : InstantonKnot.borderedBy (T x) (ψ x) (w x) M = InstantonKnot.borderedBy 0 0 0 M +
      (.inl ℝ F (Fin q → ℝ) ∘L T x ∘L .fst ℝ E (Fin p → ℝ) +
        ∑ i, ContinuousLinearMap.smulRightL ℝ _ _ (.proj i ∘L .snd ℝ E (Fin p → ℝ)) (ψ x i, 0) +
        ∑ j, ContinuousLinearMap.smulRightL ℝ _ _ (w x j ∘L .fst ℝ E (Fin p → ℝ))
          (0, Pi.single j 1)) := by
    refine ContinuousLinearMap.ext fun y => Prod.ext ?_ (funext fun k => ?_)
    · simp [borderedBy_apply, Prod.fst_sum]
    · simp [borderedBy_apply, Prod.snd_sum, Pi.single_apply, add_comm]
  simp only [h]
  fun_prop

/-- The same for equations which are given by products. -/
private theorem continuous_borderedBy_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Type*} [TopologicalSpace X] {T : X → E →L[ℝ] F}
    {ψ : X → Fin p → F} {w : X → Fin q → H}
    (hT : Continuous T) (hψ : ∀ i, Continuous fun x => ψ x i) (hw : ∀ j, Continuous fun x => w x j)
    (π : E →L[ℝ] H) (M : Matrix (Fin q) (Fin p) ℝ) :
    Continuous fun x => borderedBy (T x) (ψ x) (fun j => innerSL ℝ (w x j) ∘L π) M :=
  hT.borderedBy hψ (fun j => ((innerSL ℝ).continuous.comp (hw j)).clm_comp continuous_const) M

/-- Signs are constant along continuous families of invertible operators. -/
theorem Orients.eq_of_continuousOn [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)}
    {σ : BorderFunction E F} (hσ : Orients 𝒟 σ) (h𝒟 : IsOperatorClass 𝒟) {Z : Set ℝ}
    (hZ : IsPreconnected Z) {S : ℝ → E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (hS : ContinuousOn S Z) (hc : ∀ z ∈ Z, corner (S z) ∈ 𝒟) (hi : ∀ z ∈ Z, (S z).IsInvertible)
    {z z' : ℝ} (hz : z ∈ Z) (hz' : z' ∈ Z) : σ (S z) = σ (S z') := by
  have h1 : IsMoving (fun _ : Z => (0 : E →L[ℝ] F)) fun _ => 𝒟 :=
    ⟨continuous_const, fun _ => h𝒟, fun hT _ => by rwa [sub_self, add_zero]⟩
  have := Subtype.preconnectedSpace hZ
  exact (hσ.orientsMoving h1).eq_of_continuous hS.domRestrict (fun z => hc z z.2)
    (fun z => hi z z.2) ⟨z, hz⟩ ⟨z', hz'⟩

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- The lengths of spinors which converge uniformly. -/
private theorem tendsto_norm_of_forall {l : Filter ℝ} [l.NeBot] {φ₀ : ℝ → D.Slice → ℍ[ℝ]}
    {φ : D.Slice → ℍ[ℝ]} (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖)
    (hφ : ∀ ε > 0, ∀ᶠ t in l, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε) :
    (Continuous fun p => ‖φ p‖) ∧ ∀ {e : ℝ → ℝ} (p : ℝ × D.Slice),
      Tendsto (fun z : ℝ × (ℝ × D.Slice) => z.2.1 + e z.1) (atTop ×ˢ 𝓝 p) l →
        Tendsto (fun z : ℝ × (ℝ × D.Slice) => ‖φ₀ (z.2.1 + e z.1) z.2.2‖) (atTop ×ˢ 𝓝 p)
          (𝓝 ‖φ p.2‖) := by
  have h1 : TendstoUniformly (fun t p => ‖φ₀ t p‖) (fun p => ‖φ p‖) l :=
    Metric.tendstoUniformly_iff.2 fun ε hε => (hφ (ε / 2) (half_pos hε)).mono fun t ht p => by
      rw [dist_comm, Real.dist_eq]
      exact (ht p).trans_lt (half_lt_self hε)
  have h2 : Continuous fun p => ‖φ p‖ := h1.continuous (.of_forall fun t => hφ₀.comp (by fun_prop :
    Continuous fun p : D.Slice => (t, p)))
  refine ⟨h2, fun {e} p he => ?_⟩
  have h3 : TendstoUniformly (fun (z : ℝ × (ℝ × D.Slice)) q => ‖φ₀ (z.2.1 + e z.1) q‖)
    (fun p => ‖φ p‖) (atTop ×ˢ 𝓝 p) := fun v hv => he.eventually (h1 v hv)
  exact h3.tendstoLocallyUniformly.tendsto_comp h2.continuousAt
    ((continuous_snd.tendsto p).comp tendsto_snd)

section Signs

variable {r a K : ℝ} {φ₀ φ' φ'' : ℝ → D.Slice → ℍ[ℝ]}

section Moved

variable (r a φ₀) in
/-- The functions `f` and `g`, which are moved by the times `e` and `e'`, as unknowns. -/
private def movedFields {p q : ℕ} (f : Fin p → ℝ → D.Slice → ℍ[ℝ]) (g : Fin q → ℝ → D.Slice → ℍ[ℝ])
    (e e' : ℝ) (i : Fin (p + q)) : Lp PairSpace 2 D.metric.cylinder.volume :=
  a • D.quaternionLp (borderField r φ₀
    (Fin.append (fun i t => f i (t - e)) (fun i t => g i (t - e')) i))

variable {p q : ℕ} {f : Fin p → ℝ → D.Slice → ℍ[ℝ]} {g : Fin q → ℝ → D.Slice → ℍ[ℝ]} {e e' : ℝ → ℝ}
  (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖)
include hφ₀

private theorem continuous_movedFields (he : Continuous e) (he' : Continuous e')
    (hf : ∀ i, IsCompactPath (f i)) (hg : ∀ i, IsCompactPath (g i)) (i : Fin (p + q)) :
    Continuous fun s => movedFields r a φ₀ f g (e s) (e' s) i := by
  refine i.addCases (fun i => ?_) fun i => ?_ <;>
    simp only [movedFields, Fin.append_left, Fin.append_right]
  · exact ((continuous_quaternionLp_borderField (hf i) hφ₀).comp he).const_smul a
  · exact ((continuous_quaternionLp_borderField (hg i) hφ₀).comp he').const_smul a

private theorem tendsto_movedFields_left (hf : ∀ i, IsCompactPath (f i))
    (hφ' : Continuous fun p : ℝ × D.Slice => ‖φ' p.1 p.2‖)
    (h : ∀ p : ℝ × D.Slice, Tendsto (fun z : ℝ × (ℝ × D.Slice) => ‖φ₀ (z.2.1 + e z.1) z.2.2‖)
      (atTop ×ˢ 𝓝 p) (𝓝 ‖φ' p.1 p.2‖)) (i : Fin p) :
    Tendsto (fun c => D.moveLp (e c) (movedFields r a φ₀ f g (e c) (e' c) (.castAdd q i))) atTop
      (𝓝 (a • D.quaternionLp (borderField r φ' (f i)))) := by
  simp only [movedFields, Fin.append_left, map_smul]
  exact (tendsto_moveLp_borderField (hf i) hφ₀ hφ' h).const_smul a

private theorem tendsto_movedFields_right (hg : ∀ i, IsCompactPath (g i))
    (hφ' : Continuous fun p : ℝ × D.Slice => ‖φ' p.1 p.2‖)
    (h : ∀ p : ℝ × D.Slice, Tendsto (fun z : ℝ × (ℝ × D.Slice) => ‖φ₀ (z.2.1 + e' z.1) z.2.2‖)
      (atTop ×ˢ 𝓝 p) (𝓝 ‖φ' p.1 p.2‖)) (i : Fin q) :
    Tendsto (fun c => D.moveLp (e' c) (movedFields r a φ₀ f g (e c) (e' c) (.natAdd p i))) atTop
      (𝓝 (a • D.quaternionLp (borderField r φ' (g i)))) := by
  simp only [movedFields, Fin.append_right, map_smul]
  exact (tendsto_moveLp_borderField (hg i) hφ₀ hφ' h).const_smul a

end Moved

variable {𝓛 : Type*} [MulAction D.turns 𝓛] {β : 𝓛 → D.ZeroTerm} {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hβ : ∀ s, (D.line (.const ℝ (β s))).IsInvertible)
  (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t => D.lines (-1) (by norm_num) (β s) (β t)) D.jetTurns D.lpTurns C τ σ)
include hβ hσ

/-- Signs are constant along a family of lines. -/
private theorem sign_borderedLine_eq {s u : 𝓛} {b : ℝ → ℝ →ᵇ D.ZeroTerm} (hb : Continuous b)
    {c₀ : ℝ} (hb₀ : ∀ c, c₀ ≤ c → Tendsto (b c) atTop (𝓝 (β s)) ∧ Tendsto (b c) atBot (𝓝 (β u)))
    {p q : ℕ} {U : ℝ → Fin p → Lp PairSpace 2 D.metric.cylinder.volume}
    {W : ℝ → Fin q → Lp PairSpace 2 D.metric.cylinder.volume} (hU : ∀ i, Continuous fun c => U c i)
    (hW : ∀ i, Continuous fun c => W c i)
    (h : ∀ c, c₀ ≤ c → (D.borderedLine (b c) (U c) (W c) 0).IsInvertible) {c c' : ℝ} (hc : c₀ ≤ c)
    (hc' : c₀ ≤ c') :
    σ s u (D.borderedLine (b c) (U c) (W c) 0) = σ s u (D.borderedLine (b c') (U c') (W c') 0) := by
  have h1 : Continuous fun c => D.borderedLine (b c) (U c) (W c) 0 :=
    continuous_borderedBy_inner (continuous_line.comp hb) hU hW D.spinc.pairs.jetValue 0
  refine (hσ.orients s u).eq_of_continuousOn (isOperatorClass_lines (hβ s) (hβ u))
    isPreconnected_Ici h1.continuousOn (fun c hc => ?_) h hc hc'
  obtain ⟨h2, h3⟩ := hb₀ c hc
  rw [borderedLine, corner_borderedBy]
  exact line_mem_lines_of_tendsto h3 h2

variable {s t u : 𝓛} {b' b'' : ℝ →ᵇ D.ZeroTerm} {b : ℝ → ℝ →ᵇ D.ZeroTerm} {c₀ : ℝ}
  (hb : Continuous b) (hb' : Tendsto b' atTop (𝓝 (β s)) ∧ Tendsto b' atBot (𝓝 (β t)))
  (hb'' : Tendsto b'' atTop (𝓝 (β t)) ∧ Tendsto b'' atBot (𝓝 (β u)))
  (hb₀ : ∀ c, c₀ ≤ c → Tendsto (b c) atTop (𝓝 (β s)) ∧ Tendsto (b c) atBot (𝓝 (β u)))
  {F' F'' : FunctionBorder D.Slice} (hF' : F'.IsCompact) (hF'' : F''.IsCompact) (hm : Even F'.m)
  (hφ₀ : Continuous fun p : ℝ × D.Slice => ‖φ₀ p.1 p.2‖)
include hb hb' hb'' hb₀ hF' hF'' hm hφ₀

private theorem sign_eq_mul {e : ℝ → ℝ} (he : Continuous e)
    (hbb : ∀ η > 0, ∀ᶠ c in atTop, (∀ x, -(4 / 5 * c) ≤ x → ‖b c (x + e c) - b' x‖ ≤ η) ∧
      ∀ x, x ≤ 4 / 5 * c → ‖b c (x + (e c - c)) - b'' x‖ ≤ η)
    (hφ' : Continuous fun p : ℝ × D.Slice => ‖φ' p.1 p.2‖)
    (hφ'' : Continuous fun p : ℝ × D.Slice => ‖φ'' p.1 p.2‖)
    (h' : ∀ p : ℝ × D.Slice, Tendsto (fun z : ℝ × (ℝ × D.Slice) => ‖φ₀ (z.2.1 + e z.1) z.2.2‖)
      (atTop ×ˢ 𝓝 p) (𝓝 ‖φ' p.1 p.2‖))
    (h'' : ∀ p : ℝ × D.Slice, Tendsto (fun z : ℝ × (ℝ × D.Slice) =>
      ‖φ₀ (z.2.1 + (e z.1 - z.1)) z.2.2‖) (atTop ×ˢ 𝓝 p) (𝓝 ‖φ'' p.1 p.2‖))
    {F : ℝ → FunctionBorder D.Slice}
    (hF : ∀ c, (F'.move (e c)).append (F''.move (e c - c)) = F c) :
    let S c := D.vortexLine r a (b c) φ₀ (F c) 0
    let S' := D.vortexLine r a b' φ' F' 0
    let S'' := D.vortexLine r a b'' φ'' F'' 0
    (∀ c, c₀ ≤ c → (S c).IsInvertible ∧ ∀ J, ‖J‖ ≤ K * ‖S c J‖) →
      (S'.IsInvertible ∧ ∀ J, ‖J‖ ≤ 16 * K * ‖S' J‖) ∧ S''.IsInvertible ∧
        ∀ c, c₀ ≤ c → σ s u (S c) = σ s t S' * σ t u S'' := by
  intro S S' S'' hS
  obtain rfl := funext hF
  let U c := movedFields r a φ₀ F'.unknown F''.unknown (e c) (e c - c)
  let W c := movedFields r a φ₀ F'.equation F''.equation (e c) (e c - c)
  have h0 : ∀ c, c₀ ≤ c → (D.borderedLine (b c) (U c) (W c) 0).IsInvertible ∧
    ∀ J, ‖J‖ ≤ K * ‖D.borderedLine (b c) (U c) (W c) 0 J‖ := hS
  obtain ⟨h2, h3, h4⟩ := isInvertible_and_sign_borderedLine hβ hσ hb' hb''
    ((eventually_ge_atTop c₀).mono hb₀) hbb (U := U) (W := W)
    (tendsto_movedFields_left hφ₀ hF'.1 hφ' h') (tendsto_movedFields_right hφ₀ hF''.1 hφ'' h'')
    (tendsto_movedFields_left hφ₀ hF'.2 hφ' h') (tendsto_movedFields_right hφ₀ hF''.2 hφ'' h'')
    ((eventually_ge_atTop c₀).mono h0)
  refine ⟨h2, h3.1, fun c hc => ?_⟩
  obtain ⟨c', hc', h5⟩ := ((eventually_ge_atTop c₀).and h4).exists
  rw [(hm.mul_right _).neg_one_pow, one_mul] at h5
  have he' : Continuous fun c => e c - c := he.sub continuous_id
  exact (sign_borderedLine_eq hβ hσ hb hb₀ (continuous_movedFields hφ₀ he he' hF'.1 hF''.1)
    (continuous_movedFields hφ₀ he he' hF'.2 hF''.2) (fun c hc => (h0 c hc).1) hc hc').trans h5

variable {φ : D.Slice → ℍ[ℝ]}

/-- **The early end of a long line is cut off**, and the signs multiply. -/
theorem sign_vortexLine_early
    (hbb : ∀ η > 0, ∀ᶠ c in atTop, (∀ x, -(4 / 5 * c) ≤ x → ‖b c x - b' x‖ ≤ η) ∧
      ∀ x, x ≤ 4 / 5 * c → ‖b c (x - c) - b'' x‖ ≤ η)
    (hφ : ∀ ε > 0, ∀ᶠ t in atBot, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε) :
    let S c := D.vortexLine r a (b c) φ₀ (F'.append (F''.move (-c))) 0
    let S' := D.vortexLine r a b' φ₀ F' 0
    let S'' := D.vortexLine r a b'' (fun _ => φ) F'' 0
    (∀ c, c₀ ≤ c → (S c).IsInvertible ∧ ∀ J, ‖J‖ ≤ K * ‖S c J‖) →
      (S'.IsInvertible ∧ ∀ J, ‖J‖ ≤ 16 * K * ‖S' J‖) ∧ S''.IsInvertible ∧
        ∀ c, c₀ ≤ c → σ s u (S c) = σ s t S' * σ t u S'' := by
  obtain ⟨h1, h2⟩ := tendsto_norm_of_forall hφ₀ hφ
  refine sign_eq_mul hβ hσ hb hb' hb'' hb₀ hF' hF'' hm hφ₀ (e := fun _ => 0) continuous_const ?_
    hφ₀ (h1.comp continuous_snd) (fun p => ?_)
    (fun p => h2 (e := fun c => 0 - c) p ?_) fun c => ?_
  · simpa only [add_zero, zero_sub, ← sub_eq_add_neg] using hbb
  · simp only [add_zero]
    exact (hφ₀.tendsto p).comp tendsto_snd
  · simp only [zero_sub]
    exact ((continuous_fst.tendsto p).comp tendsto_snd).add_atBot
      (tendsto_neg_atTop_atBot.comp tendsto_fst)
  · rw [FunctionBorder.move_zero, zero_sub]

/-- **The late end of a long line is cut off**, and the signs multiply. -/
theorem sign_vortexLine_late
    (hbb : ∀ η > 0, ∀ᶠ c in atTop, (∀ x, -(4 / 5 * c) ≤ x → ‖b c (x + c) - b' x‖ ≤ η) ∧
      ∀ x, x ≤ 4 / 5 * c → ‖b c x - b'' x‖ ≤ η)
    (hφ : ∀ ε > 0, ∀ᶠ t in atTop, ∀ p, |‖φ₀ t p‖ - ‖φ p‖| ≤ ε) :
    let S c := D.vortexLine r a (b c) φ₀ ((F'.move c).append F'') 0
    let S' := D.vortexLine r a b' (fun _ => φ) F' 0
    let S'' := D.vortexLine r a b'' φ₀ F'' 0
    (∀ c, c₀ ≤ c → (S c).IsInvertible ∧ ∀ J, ‖J‖ ≤ K * ‖S c J‖) →
      (S'.IsInvertible ∧ ∀ J, ‖J‖ ≤ 16 * K * ‖S' J‖) ∧ S''.IsInvertible ∧
        ∀ c, c₀ ≤ c → σ s u (S c) = σ s t S' * σ t u S'' := by
  obtain ⟨h1, h2⟩ := tendsto_norm_of_forall hφ₀ hφ
  refine sign_eq_mul hβ hσ hb hb' hb'' hb₀ hF' hF'' hm hφ₀
    (e := fun c => c) continuous_id ?_ (h1.comp continuous_snd) hφ₀
    (fun p => h2 (e := fun c => c) p ?_) (fun p => ?_) fun c => ?_
  · simpa only [sub_self, add_zero] using hbb
  · exact ((continuous_fst.tendsto p).comp tendsto_snd).add_atTop tendsto_fst
  · simp only [sub_self, add_zero]
    exact (hφ₀.tendsto p).comp tendsto_snd
  · rw [sub_self, FunctionBorder.move_zero]

end Signs

end FurtherProofs.MonopoleKnot.SliceDatum
