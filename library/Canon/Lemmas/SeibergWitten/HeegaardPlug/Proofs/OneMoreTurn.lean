/-
Monopoles near a generator whose degrees differ by two.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscStarts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StarClass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformPage

/-!
# One more turn about the short orbit

Paths of pairs near the lines of a generator and a page outside the plug lead from a monopole near
the generator to another one, with one more turn about the short orbit. Its degree is lower by two.
Nothing moves on the other pages, so both have the same phase there.

## Main result

* `SeibergWitten.HeegaardPlug.holds_exists_isReference`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {ε₁ : ℝ} (hε₁ : (F 0).IsFine ε₁)
include hE hD hz hF ht hcl hv hwind hm hm1 hw hA hx' hε₁

/-- **One more turn about the short orbit**: there are monopoles with the same phase over the
surface, whose degrees differ by two. -/
theorem holds_isReference_succ {K : Set E.Surface} (hK : IsClosed K)
    (hK1 : Disjoint K (c.symm '' closedBall 0 1))
    (hK2 : ∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint K (chartDisc p ε₁)) (x : E.spinGenerators s) {k : ℕ} (hk : ((k + 1 : ℕ) : ℝ) < T) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ᶠ r in atTop, ∃ z₀ z₁ i,
        (F n).IsReference Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r
          (x.1.1, k) z₀ i ∧
        (F n).IsReference Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r
          (x.1.1, k + 1) z₁ (i - 2) ∧ (F n).phaseClass m K z₀ z₁ = 1 := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hstart⟩ := exists_holds_exists_isDiscStart (by simpa using hE.genus_pos)
    hD hF ht hv hwind hw hA hm hm1 hε₁ (q := fun x : E.spinGenerators s => x.1.1)
    fun x => ⟨x.1.2.2, x.1.2.1⟩
  -- the surface of the generator and of a page
  have hp : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨D⟩ := hE.nonempty_regularDisc_const (p := 3) (by norm_num) (by norm_num) x.1.2
  obtain ⟨D⟩ := D.nonempty_halfTurn
  rw [show Duality.halfTurn (.const (closedBall (0 : ℂ) 1) x.1.1) = .const _ x.1.1 from rfl,
    ← hz] at D
  -- a page outside the plug and its clocks
  have hT : 6 < T := hD.lt
  obtain ⟨X⟩ := (F 0).nonempty_pageDisc hD.closedBall_subset hT
  have hσ : X.time.im ∈ Ioo (5 / 2) (T + 1 / 2) := by
    rw [X.im_time]
    constructor <;> linarith
  obtain ⟨O, hO, hsurf⟩ :=
    exists_uniformPage hD hF hcl hv hwind hA hw D (hx' x) hδ₁ hη₁ hσ (X.place 0)
  have hO' : O ∈ 𝓝 ((0 : ℝ), X.point 0) := by
    rwa [← X.planeMap_eq (z := 0) (by simpa using X.radius_pos.le), zero_re, (F 0).planeMap_zero]
  obtain ⟨W⟩ := X.nonempty_clocks hT hO'
  obtain ⟨κ, ℓ, C, K', hκ, hℓ, hR⟩ := hsurf (b₀ := fun i => (W.weight i.castSucc).1)
    (f := fun i => W.factor i.castSucc) (fun i => ⟨(W.weight _).2.1, (W.weight _).2.2,
      W.contMDiff_factor _, W.prod_subset _, W.isPlaneTest _⟩) W.contMDiff_primitive
        W.linearIndependent
  have hc (q : ℝ × ℝ) : stripForm (.const (closedBall (0 : ℂ) 1) x.1.1) q = x.1.1 := by
    rw [stripForm, diskExtension]
    split_ifs <;> rfl
  have hline := hstart (x := x) (y := x) D.isWhitneyDisk D.isHolomorphicDisk D.hasExponentialEnds hκ
    hℓ (hx' x) (hx' x) C
  simp only [hc] at hline
  refine ((hR.exists_scale.and hline).and (.of_eventually
    (Q := fun {n _ _ _ _} _ _ => (F n).IsThin)
      ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn))).mono ?_
  rintro n d H μ B η N - ⟨⟨⟨_, h1⟩, h2⟩, hn⟩ G G₀ Q hG hQ hs
  obtain ⟨u, hu, hu0, hud, hclass⟩ := hG.exists_vectorField hs hz
  obtain ⟨R, -⟩ := h1 hu hu0 (hud ▸ hG.isFitting) (hclass x) (G x) (hG.isStill x) k hk
  obtain ⟨z, hz, h3⟩ := h2 R ((Nat.cast_lt.2 k.lt_succ_self).trans hk) hk hu hu0 (hud.trans hQ)
    (hG.isStill x) (hG.isStill x) hG.isFieldPath hG.frame_eq hQ (v := fun x => (G x).field)
    (v' := fun x => (G x).field) rfl rfl
  subst hQ
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  have hε := (hF.isFine_iff n).2 hε₁
  have hxT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hxK (p) (hp : p ∈ points x.1.1) : p ∉ K := fun h =>
    disjoint_left.1 (hK2 p (mem_circleSet_of_mem_points (hxT x) hp)) h
      ⟨chartAt ℂ p p, mem_ball_self hε₁.pos, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩
  have hclear := hz.eventually_isClear K hK hK1 hxK hxK 0 fun t _ s _ => by
    rwa [squeezedDisc_add_mul_I, hc]
  filter_upwards [h3, hclear, (hz.followsPoints (1 / 2) (by norm_num) ∅ isClosed_empty
    (notMem_empty _)).eventually_isSmoothFamily] with r ⟨z₀, z₁, p, hz₀, hz₁, h4, h5⟩ h6 h7
  have h8 (t : ℝ) := h6 t (abs_nonneg t)
  have hz' (t : ℝ) := isSmoothField_slice h7 t
  obtain ⟨t, ht⟩ := (h4.eventually_phaseClass_eq_one hn hm1 hε hK.isCompact hK1 hK2 hxT
    (.of_forall hz') hz₀).exists
  obtain ⟨t', ht'⟩ := (h5.eventually_phaseClass_eq_one hn hm1 hε hK.isCompact hK1 hK2 hxT
    (.of_forall hz') hz₁).exists
  have hz₀' := h4.isClear hm1 hε hK1 hK2 hxT
  have hz₁' := h5.isClear hm1 hε hK1 hK2 hxT
  have h9 := PlugField.phaseClass_mul_phaseClass hn hK0 hm1 hm.continuous (h8 t) hz₀' hz₁'
  rw [ht, one_mul] at h9
  refine ⟨z₀, z₁, p, h4, h5, h9.trans ?_⟩
  rw [← PlugField.phaseClass_mul_phaseClass hn hK0 hm1 hm.continuous (h8 t) (h8 t') hz₁', ht',
    mul_one]
  exact PlugField.phaseClass_eq_one hn hK0 hm1 hm.continuous hK.isCompact h7.2.continuous
    fun s _ => h8 s

end SeibergWitten.HeegaardPlug
