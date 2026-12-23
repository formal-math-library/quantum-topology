/-
A tangency of the shadows of a family of band germs is a second Reidemeister move.
-/
import Canon.Lemmas.Skein.Fibred.TwoStrandPicture
import Canon.Lemmas.Skein.Fibred.StrandGraph
import Canon.Lemmas.Skein.Fibred.TangencyBox
import Canon.Lemmas.Skein.Fibred.EventHybrid
import Canon.Lemmas.SurfaceDiagram.LocalEqMoves
import Canon.Lemmas.SurfaceDiagram.GraphBigon

/-!
# A tangency of the shadows is a second Reidemeister move

Let `p : M → F` be a smoothly fibred map from an oriented three-manifold to a surface and let a
smooth family of band germs move only over a disc of a fibre chart.  When the shadows of the
cores pass through a nondegenerate tangency, two strands of the shadow diagram cross each other
twice or are pulled apart: the diagrams before and after differ by a second Reidemeister move,
and have the same class in the skein module of the surface.

The move is first shown for two core systems which are two strands over the same box of a fibre
chart (`Skein.Fibred.IsTwoStrandBox`): the strands are graphs over the first coordinate of the
box, and the diagrams are the pictures of the second Reidemeister move for two graphs in a
window.  The local picture of a tangency provides such a box for the cores just before the
tangency and for a hybrid family which has passed the tangency near the point and not yet away
from it.

## Main results

* `Skein.Fibred.localEq_of_isTwoStrandBox`: the second Reidemeister move for two core systems
  which are two strands over a box, disjoint for one system and crossing twice for the other.
* `Skein.Fibred.localEq_of_isTangencyEvent`: shadow diagrams of the cores of a family of band
  germs before and after a nondegenerate tangency of the shadows are locally equal in the domain
  of the chart, with factor `1`.
* `Skein.Fibred.mk_eq_of_isTangencyEvent`: so they have the same class.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ}

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **The second Reidemeister move for core systems.**  Let two core systems with
regular shadows be two strands over the same box of a fibre chart, with the same data, and let
them coincide outside the two windows and, on the windows, where the first coordinate of the
shadow is at least `ℓ / 2` in absolute value.  If the strands of the first are disjoint and the
strands of the second cross exactly twice, near the middle of the box, then shadow diagrams of
the two systems are locally equal, with factor `1`, in every set which contains the domain of
the base chart, for the diagrams of every marked surface `(F, B)`. -/
theorem localEq_of_isTwoStrandBox [T2Space M] [T2Space F]
    (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {B : Set F} (hB : B ⊆ (𝓡∂ 2).boundary F)
    (hψ : IsFibreChart o p e ψ) {Ω : Set F} (hΩ : e.source ⊆ Ω)
    {c c' : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (hreg : IsRegularOver o p c Set.univ) (hreg' : IsRegularOver o p c' Set.univ)
    {i j : Fin n} {s₁ s₂ w ℓ h ε₁ ε₂ ζ : ℝ}
    (hbox : IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hbox' : IsTwoStrandBox p e ψ c' i j s₁ s₂ w ℓ h ε₁ ε₂ ζ)
    (hoff : ∀ l s, ¬ InWindow i s₁ w l s → ¬ InWindow j s₂ w l s → c' l s = c l s)
    (hend₁ : ∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), ℓ / 2 ≤ |e (p (c i s)) 0| → c' i s = c i s)
    (hend₂ : ∀ s ∈ Set.Icc (s₂ - w) (s₂ + w), ℓ / 2 ≤ |e (p (c j s)) 0| → c' j s = c j s)
    (hdisj : StrandsDisjoint p c i j s₁ s₂ w)
    (hcross : StrandsCrossTwice p e c' i j s₁ s₂ w (ℓ / 20))
    {D D' : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D)
    (hD' : IsShadowDiagram o p c' D') :
    LocalEq T R A B Ω 0 D D' := by
  have hw := hbox.pos_width
  have hℓ := hbox.pos_length
  have hab₁ : s₁ - w < s₁ + w := by linarith
  have hab₂ : s₂ - w < s₂ + w := by linarith
  -- the four strands are graphs
  obtain ⟨g₁, a₁, hcg₁, ha₁, hg₁, hgs₁⟩ := hψ.exists_graph_of_strand hp.1 hc hab₁ hbox.sign₁
    hbox.mem_source₁ hbox.deriv_pos₁ hbox.left₁ hbox.right₁
  obtain ⟨g₂, a₂, hcg₂, ha₂, hg₂, hgs₂⟩ := hψ.exists_graph_of_strand hp.1 hc hab₂ hbox.sign₂
    hbox.mem_source₂ hbox.deriv_pos₂ hbox.left₂ hbox.right₂
  obtain ⟨f₁, b₁, hcf₁, hb₁, hf₁, hfs₁⟩ := hψ.exists_graph_of_strand hp.1 hc' hab₁ hbox'.sign₁
    hbox'.mem_source₁ hbox'.deriv_pos₁ hbox'.left₁ hbox'.right₁
  obtain ⟨f₂, b₂, hcf₂, hb₂, hf₂, hfs₂⟩ := hψ.exists_graph_of_strand hp.1 hc' hab₂ hbox'.sign₂
    hbox'.mem_source₂ hbox'.deriv_pos₂ hbox'.left₂ hbox'.right₂
  -- the two crossings of the second system
  obtain ⟨t₁, ht₁, t₂, ht₂, t₁', ht₁', t₂', ht₂', heq₁, heq₂, hlt, hd₁, hd₂, hzero⟩ :=
    hbox'.exists_crossings hψ hc' (by linarith : ℓ / 20 ≤ ℓ) hcross hb₁ hb₂ hf₁ hfs₁ hf₂ hfs₂
  have hxℓ₁ : |e (p (c' i t₁)) 0| ≤ ℓ := by linarith
  have hxℓ₂ : |e (p (c' i t₂)) 0| ≤ ℓ := by linarith
  obtain ⟨hsl₁, hm₁⟩ := hbox'.mark_eq_of_crossing hp.1 hψ hc' hreg' hD' hcf₁ hcf₂ hb₁ hb₂ hf₁ hf₂
    ht₁ ht₁' heq₁ hxℓ₁
  obtain ⟨hsl₂, hm₂⟩ := hbox'.mark_eq_of_crossing hp.1 hψ hc' hreg' hD' hcf₁ hcf₂ hb₁ hb₂ hf₁ hf₂
    ht₂ ht₂' heq₂ hxℓ₂
  have hpt₁ : e.symm !₂[e (p (c' i t₁)) 0, f₁ (e (p (c' i t₁)) 0)] = p (c' i t₁) :=
    symm_apply_eq_of_apply_eq (hbox'.mem_source₁ t₁ (Ioo_subset_Icc_self ht₁)) rfl
      (hf₁ t₁ (Ioo_subset_Icc_self ht₁) (hxℓ₁.trans_lt hb₁))
  have hpt₂ : e.symm !₂[e (p (c' i t₂)) 0, f₁ (e (p (c' i t₂)) 0)] = p (c' i t₂) :=
    symm_apply_eq_of_apply_eq (hbox'.mem_source₁ t₂ (Ioo_subset_Icc_self ht₂)) rfl
      (hf₁ t₂ (Ioo_subset_Icc_self ht₂) (hxℓ₂.trans_lt hb₁))
  rw [abs_lt] at hd₁ hd₂
  have h0 : ∀ k : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)) k = 0 := fun k => rfl
  refine (LocalEq.of_graphs_of_over hB hT (hp.2 e ψ hψ) (z₀ := 0)
    (r₁ := ℓ) (r₂ := h) (by rw [hψ.target_eq]; exact subset_univ _) hΩ hcf₁ hcf₂ hcg₁ hcg₂
    (fun x hx => ?_) (fun x hx => ?_) (fun q hq hq0 hq1 => ?_) (fun q hq hq0 hq1 => ?_)
    (x₁ := e (p (c' i t₁)) 0) (x₂ := e (p (c' i t₂)) 0) ?_ hlt ?_ (fun x hx => ?_) hsl₁ hsl₂
    (fun x hx => ?_) (r := ℓ / 2) (by linarith) (fun x hx₁ hx₂ => ?_) hbox.sign_height ?_ ?_
    fun q hq => ?_).symm.congr neg_zero
  · rw [h0, sub_zero] at hx
    rw [h0, sub_zero, sub_zero]
    exact ⟨hbox'.abs_graph_lt hb₁ hf₁ hfs₁ hx, hbox'.symm.abs_graph_lt hb₂ hf₂ hfs₂ hx⟩
  · rw [h0, sub_zero] at hx
    rw [h0, sub_zero, sub_zero]
    exact ⟨hbox.abs_graph_lt ha₁ hg₁ hgs₁ hx, hbox.symm.abs_graph_lt ha₂ hg₂ hgs₂ hx⟩
  · rw [h0, sub_zero] at hq0 hq1
    exact hbox'.mem_carrier_iff hc' hD' hb₁ hb₂ hf₁ hfs₁ hf₂ hfs₂ hq hq0 hq1
  · rw [h0, sub_zero] at hq0 hq1
    exact hbox.mem_carrier_iff hc hD ha₁ ha₂ hg₁ hgs₁ hg₂ hgs₂ hq hq0 hq1
  · rw [h0]
    linarith [hd₁.1]
  · rw [h0]
    linarith [hd₂.2]
  · rw [h0, sub_zero] at hx
    exact hzero x hx
  · rw [h0, sub_zero] at hx
    exact hbox.graph_ne hdisj ha₁ ha₂ hg₁ hgs₁ hg₂ hgs₂ hx
  · rw [h0, sub_zero] at hx₁ hx₂
    exact ⟨graph_eq_of_le ha₁ hb₁ hend₁ hg₁ hgs₁ hf₁ hx₁ hx₂,
      graph_eq_of_le ha₂ hb₂ hend₂ hg₂ hgs₂ hf₂ hx₁ hx₂⟩
  · rw [hpt₁]
    exact hm₁
  · rw [hpt₂]
    exact hm₂
  · simp only [h0, sub_zero] at hq
    exact hbox.agree_off hp hψ hc hc' hreg hreg' hbox' hoff hend₁ hend₂ hD hD' hq

/-- **A tangency of the shadows is a second Reidemeister move.**  Let a smooth family of band
germs move only over a disc of the base chart of a fibre chart, with regular shadows of the
cores at all times of `[a, b]` except one time `c` strictly in between, at which the shadows
have one nondegenerate tangency.  Then shadow diagrams of the cores at the times `a` and `b`
are locally equal in the domain of the chart, with factor `1`, for the diagrams of every marked
surface `(F, B)`. -/
theorem localEq_of_isTangencyEvent [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {B : Set F} (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {i j : Fin n} {s₁ s₂ : ℝ}
    (hev : IsTangencyEvent o p e (fun u i s => G u i (s, 0)) c i j s₁ s₂)
    {Da Db : SurfaceDiagram (∅ : Set F)}
    (hDa : IsShadowDiagram o p (fun i s => G a i (s, 0)) Da)
    (hDb : IsShadowDiagram o p (fun i s => G b i (s, 0)) Db) :
    LocalEq T R A B e.source 0 Da Db := by
  have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hac, lt_of_lt_of_le hcb hb⟩
  obtain ⟨e', ψ', w, ℓ, h, ε₁, ε₂, ζ, ρ, hψ', hsrc, hρ, hA⟩ :=
    hev.exists_isTwoStrandBox hp hψ hG hloc hc01
  have hx₀ : e.symm (e (p (G c i (s₁, 0)))) = p (G c i (s₁, 0)) := e.left_inv hev.mem_source
  have hregc : IsRegularOver o p (fun i s => G c i (s, 0))
      {e.symm (e (p (G c i (s₁, 0))))}ᶜ := by
    rw [hx₀]
    exact hev.isRegularOver
  obtain ⟨σ, δ, hδ, hσ, hσper, hσ01, hσ1, hσ0, hH⟩ :=
    hloc.exists_hybrid_localEq (T := T) (R := R) (A := A) hp hB hψ hG ha hac hcb hb hreg hregc
      hρ
  obtain ⟨δ', hδ', hBox⟩ := hA σ hσ hσper hσ01 hσ1 hσ0
  set d : ℝ := min δ δ' / 2 with hd
  have hdpos : 0 < d := half_pos (lt_min hδ hδ')
  have hdδ : d < δ := lt_of_lt_of_le (half_lt_self (lt_min hδ hδ')) (min_le_left _ _)
  have hdδ' : d < δ' := lt_of_lt_of_le (half_lt_self (lt_min hδ hδ')) (min_le_right _ _)
  obtain ⟨haa', hb'b, hband, hregH, hmk₁, hmk₂⟩ :=
    hH (c - d) (c + d) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨hbox, hboxH, hoff, hend₁, hend₂, hendH₁, hendH₂, hcase⟩ :=
    hBox (c - d) (c + d) (by linarith) (by linarith) (by linarith) (by linarith)
  have ha'01 : c - d ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans haa', by linarith [hc01.2]⟩
  have hca' : IsCoreSystem I fun l s => G (c - d) l (s, 0) := (hG.2 _ ha'01).isCoreSystem
  have hcH : IsCoreSystem I fun l s => G (c - d + (c + d - (c - d)) * σ l s) l (s, 0) :=
    hband.isCoreSystem
  have hrega' : IsRegularOver o p (fun l s => G (c - d) l (s, 0)) Set.univ :=
    hreg _ ⟨haa', by linarith⟩ (by linarith)
  obtain ⟨Da', hDa'⟩ := exists_isShadowDiagram hp hca' hrega'
  obtain ⟨DH, hDH⟩ := exists_isShadowDiagram hp hcH hregH
  have hoff' : ∀ l s, ¬ InWindow i s₁ w l s → ¬ InWindow j s₂ w l s →
      G (c - d + (c + d - (c - d)) * σ l s) l (s, 0) = G (c - d) l (s, 0) := by
    intro l s h1 h2
    rw [hoff l s h1 h2, mul_zero, add_zero]
  have hend₁' : ∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), ℓ / 2 ≤ |e' (p (G (c - d) i (s, 0))) 0| →
      G (c - d + (c + d - (c - d)) * σ i s) i (s, 0) = G (c - d) i (s, 0) := by
    intro s hs h1
    rw [hend₁ s hs h1, mul_zero, add_zero]
  have hend₂' : ∀ s ∈ Set.Icc (s₂ - w) (s₂ + w), ℓ / 2 ≤ |e' (p (G (c - d) j (s, 0))) 0| →
      G (c - d + (c + d - (c - d)) * σ j s) j (s, 0) = G (c - d) j (s, 0) := by
    intro s hs h1
    rw [hend₂ s hs h1, mul_zero, add_zero]
  have hmid : LocalEq T R A B e.source 0 Da' DH := by
    rcases hcase with ⟨hdisj, hcross⟩ | ⟨hcross, hdisj⟩
    · exact localEq_of_isTwoStrandBox hp hT hB hψ' hsrc.le hca' hcH hrega' hregH hbox hboxH hoff'
        hend₁' hend₂' hdisj hcross hDa' hDH
    · refine (localEq_of_isTwoStrandBox hp hT hB hψ' hsrc.le hcH hca' hregH hrega' hboxH hbox
        (fun l s h1 h2 => (hoff' l s h1 h2).symm) (fun s hs h1 => ?_) (fun s hs h1 => ?_)
        hdisj hcross hDH hDa').symm.congr neg_zero
      · rw [hendH₁ s hs h1, mul_zero, add_zero]
      · rw [hendH₂ s hs h1, mul_zero, add_zero]
  exact (((hmk₁ Da Da' hDa hDa').trans e.open_source hmid).trans e.open_source
    (hmk₂ DH Db hDH hDb)).congr (by norm_num)

/-- **A tangency of the shadows is a second Reidemeister move.**  Let a smooth family of band
germs move only over a disc of the base chart of a fibre chart, with regular shadows of the
cores at all times of `[a, b]` except one time `c` strictly in between, at which the shadows
have one nondegenerate tangency.  Then shadow diagrams of the cores at the times `a` and `b`
have the same class. -/
theorem mk_eq_of_isTangencyEvent [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {i j : Fin n} {s₁ s₂ : ℝ}
    (hev : IsTangencyEvent o p e (fun u i s => G u i (s, 0)) c i j s₁ s₂)
    {Da Db : SurfaceDiagram (∅ : Set F)}
    (hDa : IsShadowDiagram o p (fun i s => G a i (s, 0)) Da)
    (hDb : IsShadowDiagram o p (fun i s => G b i (s, 0)) Db) :
    LoopSkein.mk T R A Da = LoopSkein.mk T R A Db := by
  have h := (localEq_of_isTangencyEvent (T := T) (R := R) (A := A) hp hT (empty_subset _) hψ hG
    hloc ha hac hcb hb hreg hev hDa hDb).mk_eq
  rwa [zpow_zero, Units.val_one, one_smul] at h

end Skein.Fibred
