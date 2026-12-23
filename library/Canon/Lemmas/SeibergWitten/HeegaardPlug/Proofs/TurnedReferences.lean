/-
The monopoles near the generators of a plug, for two lifts of the generators.
-/
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineSequences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GenericDiagram
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FineSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.OneMoreTurn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnedDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniqueMonopole
import Canon.Lemmas.SeibergWitten.HeegaardPlug.References
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceDegrees

/-!
# The monopoles of two lifts

The lines of a generator may be led to the handles of a fine field in several ways. The monopoles
near the generator for two of them have the same degrees if they have the same phases.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isReference`: **turned necks**.
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix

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
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {A : ℕ → Set Y}
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  {w : ℝ} (hw : 0 < w)
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
include hE hD hz hF ht hcl hshort hwind hv hm hm1 hLT haL hw hA hx

/-- **Turned necks**: the monopoles for two lifts of the generators have the same degrees, if they
have the same phases. -/
theorem exists_holds_isReference : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
      (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
        Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ x' x'' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ,
      (∀ x j, P j (x' x j) ∈ points x.1.1) → (∀ x j, P j (x'' x j) ∈ points x.1.1) →
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G' G₀ Q, N.IsStar η x' G G₀ Q →
        N.IsStar η x'' G' G₀ Q → Q.direction = m →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ᶠ r in atTop,
            ∀ (x : E.spinGenerators s) (k : ℕ) z i,
              (F n).IsReference Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G' x).field) ε₁ r
                (x.1.1, k) z i → ∃ z', (F n).IsReference Q (fun x : E.spinGenerators s => x.1.1)
                  (fun x => (G x).field) ε₁ r (x.1.1, k) z' i ∧ (F n).phaseClass m K z z' = 1 := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : Nonempty E.Surface := ⟨c.symm 0⟩
  have hgen : Function.Injective fun x : E.spinGenerators s => x.1.1 := fun x y h =>
    Subtype.ext (Subtype.ext h)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₁, hε₁, hturn⟩ := exists_eventually_add_eq (s := s) hD hz hF ht hcl hshort hv hm hm1 hLT
    haL hA.toIsShrinking
  obtain ⟨ε₂, hε₂, huniq⟩ :=
    exists_holds_exists_monopole (s := s) hE hD hz hF hcl ht hv hwind hm hm1 hw hA
  refine ⟨min ε₁ ε₂, by positivity, fun ε' hε' hfine K hK hK1 hK2 hKlog x' x'' hx' hx'' => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  obtain ⟨μ, hμ, hturn⟩ := hturn ε' hε'1 hfine K hK hK1 hK2
  have hT : Finite {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} :=
    ((finite_lt_nat ⌈T⌉₊).subset fun k (hk : ((k + 1 : ℕ) : ℝ) < T) =>
      (Nat.lt_succ_self k).trans (Nat.lt_ceil.2 hk)).to_subtype
  have hK0 : c.symm 0 ∉ K := fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩
  refine ((HoldsForFineFields.of_eventually (Q := fun {n _ _ _ _} _ _ => (F n).IsThin ∧ _)
    (((hF.eventually_isThin hD.lt).and hturn).mono fun n hn _ => hn)).and
    ((HoldsForFineFields.finite_forall fun x : E.spinGenerators s =>
      hA.holds_exists_isMildSegment hF hD ht hv hw (hgT x) (hx' x) hμ).and
    ((HoldsForFineFields.finite_forall fun x : E.spinGenerators s =>
      hA.holds_exists_isMildSegment hF hD ht hv hw (hgT x) (hx'' x) hμ).and
    ((HoldsForFineFields.finite_forall
      fun i : E.spinGenerators s × {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} => holds_isReference_succ
        (s := s) hE hD hz hF ht hcl hv hwind hm hm1 hw hA hx' hfine hK hK1 hK2 i.1 i.2.2).and
    ((HoldsForFineFields.finite_forall
      fun i : E.spinGenerators s × {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} => holds_isReference_succ
        (s := s) hE hD hz hF ht hcl hv hwind hm hm1 hw hA hx'' hfine hK hK1 hK2 i.1 i.2.2).and
    ((huniq ε' hε'2 hfine x' hx').and (huniq ε' hε'2 hfine x'' hx''))))))).mono
      fun {n _ _ _ _} η N _ h G G' G₀ Q hG hG' hQm hs => ?_
  obtain ⟨⟨hthin, hturn⟩, hseg, hseg', hstep, hstep', hU, hU'⟩ := h
  specialize hU G G₀ Q hG hQm hs
  specialize hU' G' G₀ Q hG' hQm hs
  have hdir (y : Y) : Q.direction y ⬝ᵥ Q.direction y = 1 := by rw [hQm, hm1]
  choose I hI hIf hIv _ using fun x => hseg x (G x) G₀ (hG.isStill x) hG.frame_eq hG.form_eq
  choose I' hI' hIf' hIv' _ using fun x => hseg' x (G' x) G₀ (hG'.isStill x) hG.frame_eq hG.form_eq
  have hI0 (x) : (I x 0).field = G₀.field := by rw [(hIf x 0).2, zero_smul, add_zero]
  have hI1 (x) : (I x 1).field = (G x).field := by rw [(hIf x 1).2, one_smul, add_sub_cancel]
  have hI1' (x) : (I' x 1).field = (G' x).field := by rw [(hIf' x 1).2, one_smul, add_sub_cancel]
  have hstar (x : E.spinGenerators s) := hturn ![I x, I' x] (Fin.forall_fin_two.2 ⟨hI x, hI' x⟩)
    ((hIf' x 0).1.trans (hIf x 0).1.symm) (by simp [hIf, hIf'])
    (Fin.forall_fin_two.2 ⟨hIv x, hIv' x⟩) Q
    ⟨fun t => (hG.isFieldPath.frame_eq t).trans (hG.frame_eq.trans (hIf x 0).1.symm),
      fun t y => (hI0 x).symm ▸ hG.isFieldPath.form_eq t y⟩ hQm hs
  filter_upwards [eventually_all.2 hstar, hU, hU',
    eventually_all.2 fun i => hstep i G G₀ Q hG hQm hs,
    eventually_all.2 fun i => hstep' i G' G₀ Q hG' hQm hs]
    with r hstar hU hU' hstep hstep' x k z i h
  rw [← hQm] at hU hU' hstar hstep hstep' ⊢
  have hfine' := (hF.isFine_iff n).2 hfine
  refine hthin.exists_isReference hdir hfine' hK1 hK2 hgT hgen (by linarith [hD.lt]) ?_ ?_
    (J₀ := Empty) (x₀ := nofun) (v₀ := nofun) (hthin.exists_hasLabelDegrees hK0 hdir
      (fun γ hγ h x k => (F n).hasDegree_gaugeField (D := Q.opposite.datum r) hK1 hKlog hγ h)
        (Function.injective_of_subsingleton _) nofun) ?_ x k h
  · rintro u (rfl | rfl) x k hk
    exacts [hU x k hk, hU' x k hk]
  · rintro u (rfl | rfl) x k hk
    exacts [hstep (x, ⟨k, hk⟩), hstep' (x, ⟨k, hk⟩)]
  · rintro B hB x z i z' i' h h'
    have hz := h.isClear hdir hfine' hK1 hK2 hgT
    have hz' := h'.isClear hdir hfine' hK1 hK2 hgT
    obtain ⟨hT, j, hj, w, hw, hwn, hwm, hwz⟩ := h
    obtain ⟨-, j', hj', w', hw', hwn', hwm', hwz'⟩ := h'
    obtain rfl := hgen hj
    obtain rfl := hgen hj'
    obtain ⟨_, -, -, h1⟩ := hU j' 0 hT
    obtain ⟨_, -, -, h2⟩ := hU' j' 0 hT
    have h3 : -i' + B _ (w'.1, (√r)⁻¹ • w'.2) = -i + B _ (w.1, (√r)⁻¹ • w.2) :=
      hstar j' j' 0 (by simpa using hx j') ![w', w] ![-i', -i] (Fin.forall_fin_two.2
        ⟨⟨hw', hwm', (hI1 j').symm ▸ hwn', fun z hz hzs => SliceDatum.exists_gaugeField_eq
          (D := Q.opposite.datum r) h1 hw' hwn'.choose_spec.1.toIsStationary hz (hI1 j' ▸ hzs)⟩,
        ⟨hw, hwm, (hI1' j').symm ▸ hwn, fun z hz hzs => SliceDatum.exists_gaugeField_eq
          (D := Q.opposite.datum r) h2 hw hwn.choose_spec.1.toIsStationary hz (hI1' j' ▸ hzs)⟩⟩)
            Empty nofun nofun B hB
    rw [hB.apply_eq hdir hthin hK0 hz (z' := (w.1, (√r)⁻¹ • w.2)) hwz.symm,
      hB.apply_eq hdir hthin hK0 hz' (z' := (w'.1, (√r)⁻¹ • w'.2)) hwz'.symm]
    omega

end SeibergWitten.HeegaardPlug
