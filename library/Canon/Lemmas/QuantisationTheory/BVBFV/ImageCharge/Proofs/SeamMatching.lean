/-
Gauge fixings with seam representatives and prescribed values on the boundary.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.BoundaryMatching
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamRepresentatives
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricSum

/-!
# Seam representatives with given values on the boundary

Every gauge fixing of a piece has one with representatives pulled back from the seam and with the
germ of the image charges there which restricts to the boundary as it does.

## Main results

* `QuantisationTheory.BVBFV.exists_seamCollarGaugeFixing_matching`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {m N : ℕ} {P Q : PolarisedManifold (m + 1)} {A : AngularForm.Data (𝓡∂ (m + 1 + 1)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {r : P.M → P.M} {W : Set P.M}
  (hW : SeamRegularisation.IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
  (hr : ContMDiffOn (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ r W)
  (hrW : ∀ x ∈ W, r x ∈ W ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)
  (hs : ∀ x, A.s x = 0) (hgr : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b)
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) S]
  {seam : S → P.M} {p : P.M → S} (hp : ContMDiffOn (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) ∞ p W)
  (hps : ∀ s, p (seam s) = s) (hsW : ∀ s, seam s ∈ W ∧ t (seam s) = 0 ∧ r (seam s) = seam s)

omit hW in
/-- A form pulled back by the retraction near a seam point is pulled back from the seam there. -/
theorem eventually_eq_pullback_seam (hWo : IsOpen W) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ f) {κ : S → Q.N}
    (hκ : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ κ)
    (hp : ContMDiffOn (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) ∞ p W) {c : Q.M → Q.M} {s : S}
    (hs : f (Q.incl (κ s)) ∈ W) (hc : c =ᶠ[𝓝 (Q.incl (κ s))] Q.incl ∘ κ ∘ p ∘ f) {k : ℕ}
    {η : (x : Q.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : ∀ᶠ y in 𝓝 (Q.incl (κ s)),
      η y = pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) c η y) :
    ∀ᶠ y in 𝓝 (Q.incl (κ s)), η y = pullback (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) (p ∘ f)
      (pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) (Q.incl ∘ κ) η) y := by
  filter_upwards [hη, eventually_eventually_nhds.2 hc,
    (hWo.preimage hf.continuous).mem_nhds hs] with y h1 h2 h3
  rw [h1]
  exact pullback_eq_of_eventuallyEq_seam hf hκ hWo hp h3 h2 η

include hW heW hr hrW hs hgr in
/-- The gauge fixing with representatives constant along a collar, the germ of the image charges
and the values of `g` on the boundary. -/
theorem exists_seamGaugeFixing_matching (g : GaugeFixing Q)
    (hAo : A.orientation = P.orientation) {Z : Set P.M} (hZW : Z ⊆ W)
    (hZ : ∀ z ∈ Z, r z = z) {f : Q.M → P.M} (hf : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ f)
    (hfd : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f x))
    (hfo : Q.orientation.Preserves P.orientation f) {K : Set Q.N} (hK : IsClopen K)
    (hKZ : ∀ z ∈ K, f (Q.incl z) ∈ Z ∧ t (f (Q.incl z)) = 0) {c : Q.M → Q.M} {U₀ : Set Q.M}
    (hU₀ : IsOpen U₀) (hbU₀ : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → y ∈ U₀)
    (hc : ∀ x ∈ U₀, ContMDiffAt (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ c x)
    (hcb : ∀ x ∈ U₀, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint (c x))
    (hcfix : ∀ y, (𝓡∂ (m + 1 + 1)).IsBoundaryPoint y → c y = y) :
    ∃ (gf : GaugeFixing Q) (γ : Q.PairForm (m + 1)),
      (IsSymmetricUpToSmooth gf.propagator ∧
        IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧ VanishesOnParts Q univ γ) ∧
      (∀ q x, IsCollarMatched c Q.aPart (gf.repA q x).1.1 (g.repA q x).1.1) ∧
      (∀ q x, IsCollarMatched c Q.bPart (gf.repB q x).1.1 (g.repB q x).1.1) ∧
      (∀ z ∈ K, z ∈ Q.aPart → ∀ᶠ q in 𝓝 (Q.incl z, Q.incl z), gf.propagator q =
        pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ q) ∧
      (∀ z ∈ K, z ∈ Q.bPart → ∀ᶠ q in 𝓝 (Q.incl z, Q.incl z), gf.propagator q =
        pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ q) ∧
      ∀ z ∈ Q.bPart, ∀ w ∈ Q.aPart,
        pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) gf.propagator (z, w) =
          pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) g.propagator (z, w) := by
  obtain ⟨g₀, γ, ⟨hsym, hγ, hγv⟩, hrA, hrB, hA, hB⟩ :=
    exists_seamGaugeFixing hW heW hr hrW hs hgr hAo hZW hZ hf hfd hfo hK hKZ hU₀ hbU₀ hc hcb hcfix
  obtain ⟨gf, ν, ⟨hν, hνv⟩, hgf, hmA, hmB, hmη⟩ :=
    exists_gaugeFixing_boundaryMatching hU₀ hbU₀ hc hcb hcfix g₀ g hrA hrB
  refine ⟨gf, γ - ν, ⟨hgf ▸ isSymmetricUpToSmooth_add hsym hν, hγ.sub hν, hγv.sub hνv⟩, hmA, hmB,
    fun z hz h => (hA z hz h).mono fun q hq => ?_,
    fun z hz h => (hB z hz h).mono fun q hq => ?_, hmη⟩
  all_goals rw [hgf, Pi.add_apply, hq, Pi.sub_apply, ← sub_add]

omit hr hrW hs hgr hps hsW heW in
include hW hp in
/-- From representatives constant along the collar to representatives pulled back from the seam. -/
theorem exists_seamCollarGaugeFixing_of_matched {g : GaugeFixing Q} {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ f) {κ : S → Q.N}
    (hκ : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ κ) {c : Q.M → Q.M}
    (hKO : ∀ s, f (Q.incl (κ s)) ∈ W)
    (hcq : ∀ z ∈ range κ, c =ᶠ[𝓝 (Q.incl z)] Q.incl ∘ κ ∘ p ∘ f)
    (h : ∃ (gf : GaugeFixing Q) (γ : Q.PairForm (m + 1)),
      (IsSymmetricUpToSmooth gf.propagator ∧
        IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧ VanishesOnParts Q univ γ) ∧
      (∀ q x, IsCollarMatched c Q.aPart (gf.repA q x).1.1 (g.repA q x).1.1) ∧
      (∀ q x, IsCollarMatched c Q.bPart (gf.repB q x).1.1 (g.repB q x).1.1) ∧
      (∀ z ∈ range κ, z ∈ Q.aPart → ∀ᶠ q in 𝓝 (Q.incl z, Q.incl z), gf.propagator q =
        pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ q) ∧
      (∀ z ∈ range κ, z ∈ Q.bPart → ∀ᶠ q in 𝓝 (Q.incl z, Q.incl z), gf.propagator q =
        pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ q) ∧
      ∀ z ∈ Q.bPart, ∀ w ∈ Q.aPart,
        pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) gf.propagator (z, w) =
          pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) g.propagator (z, w)) :
    ∃ (gf : GaugeFixing Q) (γ : Q.PairForm (m + 1)),
      (IsSymmetricUpToSmooth gf.propagator ∧
        IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧ VanishesOnParts Q univ γ) ∧
      (∀ s q x, (κ s ∈ Q.aPart → ∀ᶠ y in 𝓝 (Q.incl (κ s)), (gf.repA q x).1.1 y = 0) ∧
        (κ s ∈ Q.bPart → ∀ᶠ y in 𝓝 (Q.incl (κ s)), (gf.repA q x).1.1 y =
          pullback (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) (p ∘ f)
            (pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) (Q.incl ∘ κ) (gf.repA q x).1.1) y)) ∧
      (∀ s q x, (κ s ∈ Q.bPart → ∀ᶠ y in 𝓝 (Q.incl (κ s)), (gf.repB q x).1.1 y = 0) ∧
        (κ s ∈ Q.aPart → ∀ᶠ y in 𝓝 (Q.incl (κ s)), (gf.repB q x).1.1 y =
          pullback (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) (p ∘ f)
            (pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) (Q.incl ∘ κ) (gf.repB q x).1.1) y)) ∧
      (∀ s, κ s ∈ Q.aPart → ∀ᶠ q in 𝓝 (Q.incl (κ s), Q.incl (κ s)), gf.propagator q =
        pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ q) ∧
      (∀ s, κ s ∈ Q.bPart → ∀ᶠ q in 𝓝 (Q.incl (κ s), Q.incl (κ s)), gf.propagator q =
        pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ q) ∧
      (∀ q x z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (gf.repA q x).1.1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (g.repA q x).1.1 z) ∧
      (∀ q x z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (gf.repB q x).1.1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (g.repB q x).1.1 z) ∧
      ∀ z ∈ Q.bPart, ∀ w ∈ Q.aPart,
        pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) gf.propagator (z, w) =
          pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) g.propagator (z, w) := by
  obtain ⟨gf, γ, hγ, hmA, hmB, hA, hB, hmη⟩ := h
  exact ⟨gf, γ, hγ,
    fun s q x => ⟨fun h => (hmA q x).zero _ (mem_image_of_mem _ h),
      fun h => eventually_eq_pullback_seam hW.isOpen hf hκ hp (hKO s) (hcq _ (mem_range_self s))
        ((hmA q x).collar _ (mem_image_of_mem _ fun hn => h hn))⟩,
    fun s q x => ⟨fun h => (hmB q x).zero _ (mem_image_of_mem _ h),
      fun h => eventually_eq_pullback_seam hW.isOpen hf hκ hp (hKO s) (hcq _ (mem_range_self s))
        ((hmB q x).collar _ (mem_image_of_mem _ fun hn => hn h))⟩,
    fun s h => hA _ (mem_range_self s) h, fun s h => hB _ (mem_range_self s) h,
    fun q x => (hmA q x).value, fun q x => (hmB q x).value, hmη⟩


include hW heW hr hrW hs hgr hp hps hsW in
/-- **A gauge fixing with seam representatives and the values of `g` on the boundary.** -/
theorem exists_seamCollarGaugeFixing_matching (g : GaugeFixing Q)
    (hAo : A.orientation = P.orientation) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) ∞ f)
    (hfd : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) f x))
    (hfo : Q.orientation.Preserves P.orientation f) {κ : S → Q.N}
    (hκ : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ κ) (hκK : IsClopen (range κ))
    (hfκ : ∀ s, f (Q.incl (κ s)) = seam s) :
    ∃ (gf : GaugeFixing Q) (γ : Q.PairForm (m + 1)),
      (IsSymmetricUpToSmooth gf.propagator ∧
        IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) γ ∧ VanishesOnParts Q univ γ) ∧
      (∀ s q x, (κ s ∈ Q.aPart → ∀ᶠ y in 𝓝 (Q.incl (κ s)), (gf.repA q x).1.1 y = 0) ∧
        (κ s ∈ Q.bPart → ∀ᶠ y in 𝓝 (Q.incl (κ s)), (gf.repA q x).1.1 y =
          pullback (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) (p ∘ f)
            (pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) (Q.incl ∘ κ) (gf.repA q x).1.1) y)) ∧
      (∀ s q x, (κ s ∈ Q.bPart → ∀ᶠ y in 𝓝 (Q.incl (κ s)), (gf.repB q x).1.1 y = 0) ∧
        (κ s ∈ Q.aPart → ∀ᶠ y in 𝓝 (Q.incl (κ s)), (gf.repB q x).1.1 y =
          pullback (𝓡∂ (m + 1 + 1)) (𝓡 (m + 1)) (p ∘ f)
            (pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) (Q.incl ∘ κ) (gf.repB q x).1.1) y)) ∧
      (∀ s, κ s ∈ Q.aPart → ∀ᶠ q in 𝓝 (Q.incl (κ s), Q.incl (κ s)), gf.propagator q =
        pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ q) ∧
      (∀ s, κ s ∈ Q.bPart → ∀ᶠ q in 𝓝 (Q.incl (κ s), Q.incl (κ s)), gf.propagator q =
        pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map f f)
          (meanPullback A A.e A.e - pullback ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ q) ∧
      (∀ q x z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (gf.repA q x).1.1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (g.repA q x).1.1 z) ∧
      (∀ q x z, pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (gf.repB q x).1.1 z =
        pullback (𝓡 (m + 1)) (𝓡∂ (m + 1 + 1)) Q.incl (g.repB q x).1.1 z) ∧
      ∀ z ∈ Q.bPart, ∀ w ∈ Q.aPart,
        pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) gf.propagator (z, w) =
          pullback ((𝓡 (m + 1)).prod (𝓡 (m + 1))) ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1)))
            (Prod.map Q.incl Q.incl) g.propagator (z, w) := by
  have hO : IsOpen (f ⁻¹' W) := hW.isOpen.preimage hf.continuous
  have hKO : ∀ s, Q.incl (κ s) ∈ f ⁻¹' W := fun s => by
    rw [mem_preimage, hfκ]
    exact (hsW s).1
  obtain ⟨c, U₀, hU₀, hbU₀, hc, hcb, hcfix, hcq⟩ :=
    exists_boundaryRetraction_extending Q hκK hO (by rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact hKO s)
      (q := Q.incl ∘ κ ∘ p ∘ f)
      (fun x hx => (Q.smooth_incl.comp hκ).contMDiffAt.comp x
        ((hp.contMDiffAt (hW.isOpen.mem_nhds hx)).comp x hf.contMDiffAt))
      (fun x _ => isBoundaryPoint_incl Q _)
      (by rintro _ ⟨s, rfl⟩; simp only [comp_apply, hfκ, hps])
  exact exists_seamCollarGaugeFixing_of_matched hW hp hf hκ hKO hcq
    (exists_seamGaugeFixing_matching hW heW hr hrW hs hgr g hAo (Z := range seam)
      (range_subset_iff.2 fun s => (hsW s).1)
      (by rintro _ ⟨s, rfl⟩; exact (hsW s).2.2) hf hfd hfo hκK
      (by rintro _ ⟨s, rfl⟩; rw [hfκ]; exact ⟨⟨s, rfl⟩, (hsW s).2.1⟩) hU₀ hbU₀ hc hcb hcfix)

end QuantisationTheory.BVBFV

end
