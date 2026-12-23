/-
The push of the route through a saddle conjugates the runs of the two arcs it joins.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.CircleMap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedRun
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleLift

/-!
# The route through a saddle

The arcs of a spanning level are pushed as the band is. The route of the strip along one arc to
the branch at a saddle, across and back along the neighbouring arc is homotopic in the pushed
domain to a path of the closure of the trace, the pieces with the lifted chord. So its push
conjugates the runs of the cycles of the two arcs, as homotopy classes in the level off the knot.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.isPushed`
* `Manifold3.SeifertIsotopy.IsBandPushed.homotopic_conj_route`
-/

open Set Function Filter Topology Port Surface AlgebraicTopology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}
  {Θ : ℝ → M → M} {U U' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ}
  {q q' t₀ t₀' : ℤ} {c c' d d' t ta : ℝ} {η : I} {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ}
  {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}} {cc : ZMod n → C(I, {y : M // h y = ta})}

namespace IsBandPushed

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem mem_bandDomain_arc (G : IsBandGraph γ a h ta τ θ θ' w P cc) (hta : ta ∈ Icc c' d') (l : ℤ)
    (s : I) :
    w l (2 * (s : ℝ) - 1) ∈ bandDomain (h ∘ a) c' d' :=
  ⟨G.mem_strip l s, by
    show h (a (w l (2 * (s : ℝ) - 1))) ∈ Icc c' d'
    rw [← G.arcs, (cc l s).2]
    exact hta⟩

variable (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η) (hS : IsStripSide a U Φ ψ δ q t₀)
  (G : IsBandGraph γ a h ta τ θ θ' w P cc) {e : ℤ} (he : ∀ i, θ' i + δ = θ (i + e))
include hp hS G

include he in
omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The arcs of a spanning level are pushed with the band. -/
theorem isPushed (hta : ta ∈ Icc c' d') :
    IsPushed h γ Θ c d t Φ (IsStripSide.liftArc ψ G.family.arc) (τ + e) t₀ η where
  continuous := hp.continuous
  flow := hp.flow
  level := hp.level
  pos := hp.pos
  height η' hη' l s := hp.height _ (mem_bandDomain_arc G hta l s) η' hη'
  off η' h0 _ _ _ := pushPoint_notMem hp.off h0 _
  glue l := by
    show ψ (w l (2 * ((1 : I) : ℝ) - 1)) = shift t₀ (ψ (w _ (2 * ((0 : I) : ℝ) - 1)))
    rw [Icc.coe_one, Icc.coe_zero, mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
      G.family.left, G.family.right, hS.seam, he, show l + τ + e = l + (τ + e) by ring]

variable (B : IsBandMap γ α a) (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (hUU : Disjoint U U')
  (hcompl : U ∪ U' = (a '' strip)ᶜ)
include he B hS' hUU hcompl

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The push of the route conjugates the runs.** The arcs `l` and `l'` reach the two branches at
a saddle, whose segment `z` has a homotopy `H` to a chord of the level on the side `U`, and the
face of the side beside `l` has Euler characteristic zero. Then the push of the route `Y` along
`l`, `z` and back along `l'` conjugates the run of the cycle of `l'` to that of the cycle of `l`. -/
theorem homotopic_conj_route [NeZero n] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}]
    (hP : IsArcGraph P cc) (hta : ta ∈ Ioo c' d')
    (hdom : ∀ x, h (Φ (coverMap x)) ∈ Icc c' d' → x ∈ pushDomain h Φ c d η)
    (hq' : q' ≠ 0) (hfree : ∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ t) x))
    {y : {y : M // h y = ta}} {f : Set {y : M // h y = ta}}
    (hfy : f = connectedComponentIn (graph P cc)ᶜ y) (hfo : IsOpen f) [NoncompactSpace ↥f]
    {N : ℕ} (hN : IsHomologyFinite ↥f N) (hχ : eulerCharacteristic ↥f = 0) {l l' : ℤ}
    (hfl : IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ
      (IsStripSide.liftArc ψ G.family.arc) l f)
    {s₁ s₂ : I} (h₁ : 0 < s₁) (h₁' : s₁ < 1) (h₂ : 0 < s₂) (h₂' : s₂ < 1)
    (z : Path (w l (2 * (s₁ : ℝ) - 1)) (w l' (2 * (s₂ : ℝ) - 1))) (hz : ∀ s, |(z s).1| < 1)
    (H : C(I × I, M)) (hzero : ∀ s, h (H (0, s)) = ta)
    (hside : ∀ s, 0 < s → s < 1 → H (0, s) ∈ U) (hone : ∀ s, H (1, s) = a (z s))
    (hends : ∀ r, H (r, 0) = a (w l (2 * (s₁ : ℝ) - 1)) ∧ H (r, 1) = a (w l' (2 * (s₂ : ℝ) - 1)))
    (hor : ∀ r s, H (r, s) ∈ U ∨ H (r, s) = a (z s)) (hheight : ∀ p, h (H p) ∈ Icc c' d')
    {zl zl' : ↥(bandDomain (h ∘ a) c' d')} (Y : Path zl zl')
    (hY : ∀ s, ((Y s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ) =
      (((curveSegment ⟨fun s : I => w l (2 * (s : ℝ) - 1),
          (G.family.arc l).smooth.continuous.comp (by fun_prop)⟩ 0 s₁).trans z).trans
        (curveSegment ⟨fun s : I => w l' (2 * (s : ℝ) - 1),
          (G.family.arc l').smooth.continuous.comp (by fun_prop)⟩ s₂ 0)) s)
    {k : ℕ} {jc : ℤ} (hk : (k : ℤ) * (τ + e) = n * jc) (hw : q * jc + t₀ * k ≠ 0)
    (e₀ : (hp.isPushed hS G he (Ioo_subset_Icc_self hta)).base l = hp.push zl)
    (e₁ : (hp.isPushed hS G he (Ioo_subset_Icc_self hta)).base l' = hp.push zl')
    (el : (hp.isPushed hS G he (Ioo_subset_Icc_self hta)).base l =
      (hp.isPushed hS G he (Ioo_subset_Icc_self hta)).base (l + k * (τ + e)))
    (el' : (hp.isPushed hS G he (Ioo_subset_Icc_self hta)).base l' =
      (hp.isPushed hS G he (Ioo_subset_Icc_self hta)).base (l' + k * (τ + e))) :
    ((((Y.map hp.push.continuous).cast e₀ e₁).trans
        (((hp.isPushed hS G he (Ioo_subset_Icc_self hta)).run l' k).cast rfl el')).trans
      ((Y.map hp.push.continuous).cast e₀ e₁).symm).Homotopic
      (((hp.isPushed hS G he (Ioo_subset_Icc_self hta)).run l k).cast rfl el) := by
  have hp' := hp.isPushed hS G he (Ioo_subset_Icc_self hta)
  have hband : Disjoint U (a '' strip) := disjoint_left.2 fun x hx hb =>
    hcompl.subset (Or.inl hx) hb
  obtain ⟨C, ζ, F, hC, hF0, hF1, hFe, hζ, -, hFor⟩ :=
    hS.exists_saddleLift B hband G h₁ h₁' h₂ h₂' z hz H hzero hside hone hends hor
  have hFmem : ∀ p, F p ∈ pushDomain h Φ c d η := by
    rintro ⟨r, s⟩
    refine hdom _ ?_
    rcases hFor r s with ⟨p, hp⟩ | ⟨m, y', hy', he', -⟩
    · rw [hp]
      exact hheight p
    · rw [he', show h (a (w m y')) = ta from (G.family.arc m).level y' hy']
      exact Ioo_subset_Icc_self hta
  let Pr : C(I × I, LevelOff h γ t) := (hp'.push hp.off).comp ⟨fun p => ⟨F p, hFmem p⟩,
    F.continuous.subtype_mk hFmem⟩
  have hlev : ∀ {x x' : LevelOff h γ t},
      ((x : {y : M // h y = t}) : M) = ((x' : {y : M // h y = t}) : M) → x = x' :=
    fun hx => Subtype.ext (Subtype.ext hx)
  let g₀ : Path (hp'.base l) (hp'.base l') := ⟨⟨fun s => Pr (0, s), by fun_prop⟩,
    hlev (congrArg (pushProj h Θ t Φ η) (hFe 0).1), hlev (congrArg (pushProj h Θ t Φ η) (hFe 0).2)⟩
  have hhom : g₀.Homotopic ((Y.map hp.push.continuous).cast e₀ e₁) :=
    ⟨{ toFun := fun p => Pr p
       continuous_toFun := Pr.continuous
       map_zero_left := fun s => rfl
       map_one_left := fun s => by
         refine hlev ?_
         show pushProj h Θ t Φ η (F (1, s)) =
           pushProj h Θ t Φ η (ψ (Y s : ↥(bandDomain (h ∘ a) c' d')))
         rw [hF1, hζ, hY]
       prop' := fun r s hs => by
         refine hlev ?_
         rcases hs with rfl | rfl
         · exact congrArg (pushProj h Θ t Φ η) ((hFe r).1.trans (hFe 0).1.symm)
         · exact congrArg (pushProj h Θ t Φ η) ((hFe r).2.trans (hFe 0).2.symm) }⟩
  have hta' : ta ∈ Icc c d := by
    have h1 := hp'.height 0 η.2.1 l 0
    have h2 : pushPoint Φ 0 (IsStripSide.liftArc ψ G.family.arc l 0) = (cc l 0 : M) := by
      rw [G.arcs, pushPoint, ContinuousMap.comp_apply, ContinuousMap.comp_apply, shrinkCover_zero]
      exact hS.lift _ (G.mem_strip l 0)
    rwa [h2, (cc l 0).2] at h1
  have hconj := hp'.homotopic_conj_run hp.off
    (hS.isGraphSide hS' G B hp.continuous hUU hcompl he) hP IsEmbedding.subtypeVal
    (fun v hv => (G.exists_start B hv).elim fun i hi => ⟨_, hi⟩)
    (t₀ := ta) hta'
    (fun z => z.2) (fun x hx => pushDomain_mem_nhds hp.continuous hdom hta hx)
    (fun z hz => Or.inl ((G.vertices z).2 hz)) (hS.hasCircleMap B hS' hUU hcompl G hq') hfree
    hfy hfo hN hχ hfl hk hw (z := 0) (C.cast rfl (shift_zero _)) (fun s => hC s) g₀
    (fun s => congrArg (pushProj h Θ t Φ η) (hF0 s)) el el'
  exact (Path.Homotopic.hcomp (Path.Homotopic.hcomp hhom.symm (Path.Homotopic.refl _))
    hhom.symm.symm₂).trans hconj

end IsBandPushed

end Manifold3.SeifertIsotopy

end
