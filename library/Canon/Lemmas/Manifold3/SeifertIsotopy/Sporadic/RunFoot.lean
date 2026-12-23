/-
A simple foot of a run of pushed arcs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EmbeddedPath
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedRun

/-!
# The foot of a run

The arcs of a run have a simple representative on the level of the graph, which cuts the corners
between them and has a lift that goes straight to the chain of the arcs. The projection to another
level of a slab is one to one on that level and keeps the knot. So the run, closed up by the germs
at its two corners, is homotopic off the knot to a simple path of the level between the corners,
in either direction.

## Main results

* `Manifold3.SeifertIsotopy.IsPushed.coe_corner`
* `Manifold3.SeifertIsotopy.IsPushed.exists_footPath`
-/

open Set Function Filter Topology Port Surface
open scoped Manifold unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- Homotopic paths of a subspace off `P` are homotopic off `P` once they are closed up by paths
that are off `P` except where they begin. -/
theorem isHomotopicOff_conj {Y : Type*} [TopologicalSpace Y] {P s : Set Y}
    (hs : ∀ y ∈ s, y ∉ P) {x x' : Y} {u v : ↥s} (A : Path x u) (B : Path x' v)
    (hA : ∀ r : I, 0 < r → A r ∉ P) (hB : ∀ r : I, 0 < r → B r ∉ P) {g g' : Path u v}
    (h : g.Homotopic g') :
    IsHomotopicOff P ((A.trans (g.map continuous_subtype_val)).trans B.symm)
      ((A.trans (g'.map continuous_subtype_val)).trans B.symm) := by
  obtain ⟨H⟩ := h
  refine ⟨((Path.Homotopy.refl A).hcomp (H.map ⟨Subtype.val, continuous_subtype_val⟩)).hcomp
    (Path.Homotopy.refl B.symm), fun r w h0 h1 => ?_⟩
  have h0' : (0 : ℝ) < w := h0
  have h1' : (w : ℝ) < 1 := h1
  rw [Path.Homotopy.hcomp_apply]
  split_ifs with hw
  · show ((Path.Homotopy.refl A).hcomp (H.map ⟨Subtype.val, continuous_subtype_val⟩)) (r, _) ∉ P
    rw [Path.Homotopy.hcomp_apply]
    split_ifs with hw'
    · exact hA _ (show (0 : ℝ) < 2 * (2 * w) by linarith)
    · exact hs _ (H (r, _)).2
  · exact hB _ (show (0 : ℝ) < 1 - (2 * (w : ℝ) - 1) by linarith)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {c d t : ℝ} {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)}
  {sh q t' : ℤ} {η : I} {S : Type} [TopologicalSpace S] {n : ℕ} {j : C(S, M)} {P : Finset S}
  {cc : ZMod n → C(I, S)} {U : Set M}

namespace IsPushed

variable (hp : IsPushed h γ Θ c d t Φ b sh t' η)
include hp

/-- A corner is the projection of the vertex at which its arc begins. -/
theorem coe_corner (hs : IsGraphSide j P cc U Φ b sh q t') (l : ℤ) :
    (hp.corner l : M) = levelProj h Θ t (j (cc l 0)) := by
  show levelProj h Θ t (Φ (coverMap (shrinkCover 0 (b l 0)))) = _
  rw [shrinkCover_zero, hs.lift]

/-- **The simple foot of a run.** A run of different arcs, closed up by the germs, is homotopic
off the knot to a simple path between its corners whose inner points are off the knot, and so is
the run backwards to that path backwards. -/
theorem exists_footPath [T2Space M] [T2Space S] [NeZero n]
    (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ) (hs : IsGraphSide j P cc U Φ b sh q t')
    (hP : IsArcGraph P cc) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, cc l 0 = v) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc c d) (hjt : ∀ z, h (j z) = t₀)
    (hdom : ∀ x, h (Φ (coverMap x)) = t₀ → pushDomain h Φ c d η ∈ 𝓝 x)
    (hknot : ∀ z, j z ∈ range γ → z ∈ P) (l : ℤ) {k : ℕ} (hk : 0 < k)
    (hdist : ∀ i < k, ∀ i' < k,
      ((l + i * sh : ℤ) : ZMod n) = ((l + i' * sh : ℤ) : ZMod n) → i = i') :
    ∃ x : Path (hp.corner l) (hp.corner (l + k * sh)), IsSimplePath x ∧
      (∀ u : I, 0 < u → u < 1 → (x u : M) ∉ range γ) ∧
      IsHomotopicOff {y : {y : M // h y = t} | (y : M) ∈ range γ}
        (((hp.germ l).trans ((hp.run l k).map continuous_subtype_val)).trans
          (hp.germ (l + k * sh)).symm) x ∧
      IsHomotopicOff {y : {y : M // h y = t} | (y : M) ∈ range γ}
        (((hp.germ (l + k * sh)).trans ((hp.run l k).symm.map continuous_subtype_val)).trans
          (hp.germ l).symm) x.symm := by
  set D := pushDomain h Φ c d η
  have hKD : interior D ⊆ D := interior_subset
  have hKs : ∀ i y, y ∈ interior D → shift i y ∈ interior D := fun i y hy => by
    have hD : shift i ⁻¹' D = D := Set.ext fun y => shift_mem_pushDomain_iff
    rw [← hD, ← (shift i).preimage_interior] at hy
    exact hy
  have hbK : ∀ m s, b m s ∈ interior D := fun m s =>
    mem_interior_iff_mem_nhds.2 (hdom _ (by rw [hs.lift, hjt]))
  obtain ⟨x₀, X, τ, hx₀, hX, hx₀P, hlerp⟩ :=
    hs.exists_pushedPath hP hj hends l hk hdist isOpen_interior hKs hbK
  have hXD : ∀ s, X s ∈ D := fun s => by
    have := hKD (hlerp 0 s)
    rwa [coverLerp_zero] at this
  have hXoff : ∀ s : I, 0 < s → s < 1 → Φ (coverMap (X s)) ∉ range γ := fun s h0 h1 hm =>
    hx₀P s h0 h1 (hknot _ (hX s ▸ hm))
  have hjc : ∀ z, h (j z) ∈ Icc c d := fun z => (hjt z).symm ▸ ht₀
  have hcont : Continuous fun s : I => levelProj h Θ t (j (x₀ s)) :=
    (hp.flow.continuous_levelProj hp.continuous).comp (j.continuous.comp x₀.continuous)
  let x : Path (hp.corner l) (hp.corner (l + k * sh)) :=
    { toFun := fun s => ⟨levelProj h Θ t (j (x₀ s)), hp.flow.height_levelProj hp.level (hjc _)⟩
      continuous_toFun := hcont.subtype_mk _
      source' := Subtype.ext (by
        show levelProj h Θ t (j (x₀ 0)) = _
        rw [hp.coe_corner hs, x₀.source])
      target' := Subtype.ext (by
        show levelProj h Θ t (j (x₀ 1)) = _
        rw [hp.coe_corner hs, x₀.target]) }
  have hpX : ∀ s, (x s : M) = levelProj h Θ t (Φ (coverMap (X s))) := fun s =>
    (congrArg (levelProj h Θ t) (hX s)).symm
  -- the projection of the lift is homotopic to the run
  obtain ⟨F, hF, hrun⟩ := hp.exists_chain hoff l
  have hbeg : chainArc b sh t' l 0 = b l 0 := by
    simpa [shift_zero] using chainArc_eq hp.glue l 0 0
  have hend : chainArc b sh t' l (k : ℝ) = shift (k * t') (b (l + k * sh) 0) := by
    simpa using chainArc_eq hp.glue l k 0
  let g : Path (hp.base l) (hp.base (l + k * sh)) :=
    { toFun := fun s => hp.push hoff ⟨X s, hXD s⟩
      continuous_toFun := (hp.push hoff).continuous.comp (X.continuous.subtype_mk _)
      source' := Subtype.ext (Subtype.ext (by
        show pushProj h Θ t Φ η (X 0) = pushProj h Θ t Φ η (b l 0)
        rw [X.source]))
      target' := Subtype.ext (Subtype.ext (by
        show pushProj h Θ t Φ η (X 1) = pushProj h Θ t Φ η (b (l + k * sh) 0)
        rw [X.target, pushProj, pushProj, pushPoint_shift])) }
  let g₁ : Path (hp.base l) (hp.base (l + k * sh)) :=
    { toFun := fun s => F (τ s)
      continuous_toFun := F.continuous.comp τ.continuous
      source' := Subtype.ext (Subtype.ext (by
        show ((F (τ 0) : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (b l 0)
        rw [hF, τ.source, hbeg]))
      target' := Subtype.ext (Subtype.ext (by
        show ((F (τ 1) : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (b (l + k * sh) 0)
        rw [hF, τ.target, hend, pushProj, pushProj, pushPoint_shift])) }
  have hgg₁ : g.Homotopic g₁ := by
    refine ⟨{
      toFun := fun z => hp.push hoff
        ⟨coverLerp z.1 (X z.2) (chainArc b sh t' l (τ z.2)), hKD (hlerp z.1 z.2)⟩
      continuous_toFun := (hp.push hoff).continuous.comp ((continuous_coverLerp.comp
        (continuous_fst.prodMk ((X.continuous.comp continuous_snd).prodMk
          ((continuous_chainArc hp.glue l).comp (τ.continuous.comp continuous_snd))))).subtype_mk _)
      map_zero_left := fun s => Subtype.ext (Subtype.ext (by
        show pushProj h Θ t Φ η (coverLerp 0 (X s) _) = pushProj h Θ t Φ η (X s)
        rw [coverLerp_zero]))
      map_one_left := fun s => Subtype.ext (Subtype.ext (by
        show pushProj h Θ t Φ η (coverLerp 1 (X s) _) = ((F (τ s) : {y : M // h y = t}) : M)
        rw [coverLerp_one, hF]))
      prop' := fun r s hs' => Subtype.ext (Subtype.ext ?_) }⟩
    show pushProj h Θ t Φ η (coverLerp r (X s) _) = pushProj h Θ t Φ η (X s)
    rcases hs' with rfl | rfl
    · rw [X.source, τ.source, hbeg, coverLerp_self]
    · rw [X.target, τ.target, hend, coverLerp_self]
  have hg : g.Homotopic (hp.run l k) := hgg₁.trans (hrun k τ g₁ fun s => rfl)
  -- the lift backwards
  let X' : Path (b (l + k * sh) 0) (shift (-(k * t')) (b l 0)) :=
    (X.symm.map (shift (-(k * t'))).continuous).cast
      (by rw [shift_shift, neg_add_cancel, shift_zero]) rfl
  have hX' : ∀ s, X' s = shift (-(k * t')) (X (unitInterval.symm s)) := fun s => rfl
  have hlift := hp.isHomotopicOff_lift hoff X hXD hXoff g (fun s => rfl) x hpX
  have hlift' := hp.isHomotopicOff_lift hoff (l := l + k * sh) (l' := l) X'
    (fun s => shift_mem_pushDomain_iff.2 (hXD _)) (fun s h0 h1 => by
      rw [hX', coverMap_shift]
      exact hXoff _ (show (0 : ℝ) < 1 - (s : ℝ) by linarith [show (s : ℝ) < 1 from h1])
        (show 1 - (s : ℝ) < 1 by linarith [show (0 : ℝ) < s from h0]))
    g.symm (fun s => (hp.push_shift hoff (-(k * t')) (hXD (unitInterval.symm s))).symm) x.symm
    (fun s => by rw [hX', coverMap_shift]; exact hpX _)
  have hs0 : ∀ y ∈ {y : {y : M // h y = t} | (y : M) ∉ range γ},
      y ∉ {y : {y : M // h y = t} | (y : M) ∈ range γ} := fun y hy => hy
  have hgerm : ∀ m, ∀ r : I, 0 < r →
      hp.germ m r ∉ {y : {y : M // h y = t} | (y : M) ∈ range γ} := fun m r hr =>
    hp.germ_notMem m hr
  refine ⟨x, ?_, fun s h0 h1 hm => ?_,
    (isHomotopicOff_conj hs0 _ _ (hgerm l) (hgerm _) hg).symm.trans hlift,
    (isHomotopicOff_conj hs0 _ _ (hgerm _) (hgerm l) hg.symm₂).symm.trans hlift'⟩
  · intro s s' he
    refine hx₀ s s' (hj.injective ?_)
    have he' : levelProj h Θ t (j (x₀ s)) = levelProj h Θ t (j (x₀ s')) := congrArg Subtype.val he
    have := congrArg (levelProj h Θ t₀) he'
    rwa [hp.flow.levelProj_levelProj hp.level (hjc _),
      hp.flow.levelProj_levelProj hp.level (hjc _), levelProj_of_eq hp.flow.map_zero (hjt _),
      levelProj_of_eq hp.flow.map_zero (hjt _)] at this
  · exact hx₀P s h0 h1
      (hknot _ ((hp.flow.levelProj_mem_range_iff hp.level (hjc _)).1 hm))

end IsPushed

end Manifold3.SeifertIsotopy

end
