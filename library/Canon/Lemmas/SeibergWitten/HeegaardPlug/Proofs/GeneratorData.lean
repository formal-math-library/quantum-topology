/-
Late data near the fields of the generators.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelledExists
import Canon.Lemmas.MonopoleFloer.Lines.NormalWays
import Canon.Lemmas.MonopoleFloer.Lines.OneGenerator
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillEnds

/-!
# Late data near the fields of the generators

A still field of an aligned field leads the lines of one generator of a Heegaard diagram to the
handles. For large multiples of it, and for late admissible perturbations near it, the monopoles of
small values have labels, up to a level. We show that exactly one of them belongs to each label of
this generator.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_exists_labelledDatum`
-/

open Filter FloerAnalysis HeegaardFloer MonopoleFloer Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold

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
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hLT haL hx hx'

/-- **Late data** near the field of a generator exist, and their labels belong to one generator
each. -/
theorem exists_holdsForStars_exists_labelledDatum {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    HoldsForStars F w A P ν ε δ a x' m (fun j : Empty => j.elim)
      fun {n _ _ _ _} _ _ _ Q r _ G _ lab =>
      let B := Q.opposite.datum r
      ∀ (x : E.spinGenerators s) (i : ℕ), (F n).action x.1.1 + i ≤ a →
        ∀ {p} (hp : ∀ k, IsTame B.isLocalFrameOn B.field (p k)), B.TendsTo p (r • (G x).field) →
          ∀ᶠ k in atTop, ∃ (X : B.LabelledDatum lab a) (t : _),
            X.toChange = B.lowChange (hp k) ((F n).reducibleValue (A n) / 4 * r ^ 2) ∧
              (∀ g, X.label g = (x, i) ↔ g = t) ∧ X.degree t = 0 := by
  obtain ⟨ε₂, hε₂, hstill⟩ := exists_forall_holds_still (s := s) hE hD hz hF ht hcl hshort hv hwind
    hw hA hx' hLT haL hx hm hm1
  obtain ⟨ε₃, hε₃, hlevel⟩ := exists_holds_exists_isLevelEnd (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx hm hm1
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have := AnalyticBridge.finite_generator E
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => (F n).IsThin :=
    .of_eventually ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn)
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun ε₁ hε₁ hf K hK hK1 hK2 hK3 => ?_⟩
  rw [lt_min_iff] at hε₁
  refine (((HoldsForFineFields.finite_forall fun z =>
    hstill ε₁ hε₁.1 hf K hK hK1 hK2 hK3 1 one_pos 0 z (x' z) (hx' z)).and
      (HoldsForFineFields.finite_forall fun z =>
        hlevel ε₁ hε₁.2 hf K hK hK1 hK2 hK3 0 z (x' z) (hx' z))).and hthin).holdsWithScale.mono ?_
  intro n d H μ B σ η N h G G₀ Q hG hQ hG₀ hs _ _
  obtain ⟨⟨h1, h2⟩, hn⟩ := h
  subst hQ
  have hi0 := (F n).reducibleValue_pos (A n)
  filter_upwards [eventually_all.2 fun z => (h1 z G G₀ Q hG rfl hG₀ hs (G z) (hG.isStill z)).2,
    eventually_all.2 fun z => h2 z G G₀ Q hG rfl hG₀ hs (G z) (hG.isStill z) _
      (div_pos hi0 (by norm_num : (0 : ℝ) < 8)), eventually_gt_atTop 0] with r e1 e2 hr Δ hΔ B x i
    hi p hp hpw
  obtain ⟨⟨b₁, hb₁⟩, hm₁⟩ := e1 x Δ hΔ
  obtain ⟨b₂, hb₂⟩ := e2 x Δ hΔ
  have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hr2 : 0 < (F n).reducibleValue (A n) * r ^ 2 := by positivity
  have hfr (k y) : Q.opposite.frame r k y = -(G x).frame k y := by
    rw [(hG.isStill x).frame_eq, ← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  have hξ := (G x).exactForm_smul (Q.opposite.isLocalFrameOn r) hfr r
  obtain ⟨k, hk⟩ := exists_nat_gt (a - (F n).action x.1.1)
  have h3 := hb₂.isClusterLabelling.exists_labelledDatum_lowChange h01
    (fun hflat z hz => hb₂.value_mem (hb₂.isClusterLabelling.isTame 0) hflat hz) (l₀ := (x, k))
    (by linarith) (hξ ▸ hpw.1) hp hpw.2 (α := (F n).reducibleValue (A n) / 4 * r ^ 2)
    ⟨by linarith, by linarith⟩
  have hiT : (i : ℝ) < T := by linarith [hF.action_nonneg hD hv x.1 n]
  obtain ⟨z, hz, ⟨hz', hzN⟩, hzu⟩ := hm₁ i hiT
  have hzm : z ∈ (F n).gradedSet Q.direction ε₁ r a Δ (fun x : E.spinGenerators s => x.1.1)
      ⟨(x, i), -Δ (x.1.1, i) (z.1, (√r)⁻¹ • z.2)⟩ := ⟨hi, hz, (neg_neg _).symm⟩
  have hg := hΔ.isGraded hm1 hn ((hF.isFine_iff n).2 hf) hK1 hK2 hgT x hiT a _ rfl z hzm ⟨hz', hzN⟩
  have h4 := hb₁.eventually_exists_isRepresentedBy h01 hpw.1 hzN hzm hi (fun {y l} hy hyl hl => by
    obtain ⟨γ, hγ, rfl⟩ := hzu y (by
      have h := hyl.2.1
      rwa [hl] at h) hy
    exact ⟨_, inv_mem_gaugeGroup hγ, gaugeField_inv_gaugeField B.field_ne_zero hγ z⟩) one_pos
  filter_upwards [h3, h4] with k ⟨X, hX⟩ h
  obtain ⟨t, ht, htu, htd, -⟩ := h X (congrArg SliceDatum.Change.perturbation hX)
  exact ⟨X, t, hX, fun g => ⟨htu g, fun h => h ▸ ht⟩, (htd _ ((SliceDatum.hasDegree_iff_of_const
    (D := B) rfl hz' hzN.1.smooth).2 hg)).trans (sub_self _)⟩

end SeibergWitten.HeegaardPlug
