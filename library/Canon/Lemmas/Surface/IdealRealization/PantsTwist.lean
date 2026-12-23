/-
The twist terms of freely homotopic closed curves on a surface triangulated by a pants pattern.
-/
import Canon.Lemmas.Covering.Annulus
import Canon.Lemmas.Covering.TwistCrossing
import Canon.Lemmas.Surface.IdealRealization.PantsCollar
import Canon.Lemmas.Surface.IdealRealization.PantsEssential
import Canon.Lemmas.Surface.IdealRealization.PantsRegions

/-!
# The twist terms of freely homotopic curves on a surface with a pants decomposition

Let `T` be a triangulation of the surface `S` by a pattern `Q` of pairs of pants, with the
masses `μ c` at the vertices on the pants curves: the pants curve `c` is `{z | μ c z = 1}` and
`{z | 1 / 2 < μ c z}` is its collar.

* `Surface.PuncturedIdealTriangulation.exists_int_forall_segOn_mul_segOn_eq_of_loopHomotopic`:
  two freely homotopic closed curves with itineraries for the pants curves cross the same
  pants curves, in the same order and directions, and have the same twist terms at
  corresponding crossings, for all cocycles on the paths inside the pairs of pants with their
  collars before and after the crossing.

This is `Surface.IsWallItinerary.exists_int_forall_segOn_mul_segOn_eq_of_loopHomotopic` for the
pants curves as simple loops (`exists_pantsLoops_essential`), whose collars carry no loop which
dies in the surface because each of them deforms into its curve
(`exists_pantsCollarDeformation`, `Separation.homotopic_refl_of_collars`), and for the pairs of
pants with their collars as pieces (`pantsCollar`, `pantsInterior`).
-/

open Set Topology unitInterval VanKampen Separation

namespace Surface

namespace PuncturedIdealTriangulation

variable {P Γ : Type*} {S : Type*} [TopologicalSpace S] {V : Set S}

variable {A : Type*} [CommGroup A]

/-- **Freely homotopic curves on a surface with a pants decomposition have the same twist
terms.**  Let `T` be a triangulation of the surface `S` by the pattern `Q` of pairs of pants,
`μ c` the mass at the vertex on the pants curve `c` and `s c` the side function of the collar
`1 / 2 < μ c` of the curve `μ c = 1`, and let every pants curve `i` have integers on the pants
curves, not zero on `i`, which add up to zero around every pair of pants.  Let `C` and `C'` be
freely homotopic closed curves with itineraries for the pants curves: `C` crosses them at the
times `t k`, on the curves `j k`, in the directions `ε k`, and `C'` at the times `t' k`, on the
curves `j' k`, in the directions `ε' k`, consecutive crossings being on different curves.

Then the two curves have the same number of crossings in a period, and there is an integer
`k₀` such that for every `k` the `k`-th crossing of `C` and the `(k + k₀)`-th crossing of `C'`
are on the same pants curve, in the same direction, and have the same twist term: if the arcs
of `C` and of `C'` before these crossings lie in the pair of pants `p₁` with its collars and
the arcs after them in the pair of pants `p₂` with its collars, then for all cocycles `Θ₁` on
the paths inside the first and `Θ₂` on the paths inside the second, with values in a
commutative group, such that `Θ₁` is trivial on the paths inside the curve of the crossing
before, `Θ₂` is trivial on the paths inside the curve of the crossing after, and the two agree
on the paths inside the curve `j k`, the product of the value of `Θ₁` on the arc before the
crossing and of the value of `Θ₂` on the arc after it is the same for `C` and for `C'`. -/
theorem exists_int_forall_segOn_mul_segOn_eq_of_loopHomotopic [DecidableEq Γ] [Finite Γ]
    [T2Space S] [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    (hS : SemilocallySimplyConnected S)
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (Q : PantsPattern P Γ) (hT : T.side = Q.side) {μ s : Γ → S → ℝ}
    (hμ : ∀ c f x, μ c (T.faceMap f x) = ∑ k, if Q.vert f k = c then (x : Fin 3 → ℝ) k else 0)
    (hW : IsWallSystem (fun c => {z | μ c z = 1}) (fun c => {z | 1 / 2 < μ c z}) s)
    (hω : ∀ i, ∃ ω : Γ → ℤ, ω i ≠ 0 ∧
      ∀ p, ω (Q.curve p 0) + ω (Q.curve p 1) + ω (Q.curve p 2) = 0)
    {C C' : ℝ → S} (hCC' : LoopHomotopic C C')
    {m m' : ℕ} {t t' : ℤ → ℝ} {j j' : ℤ → Γ} {ε ε' : ℤ → Bool}
    (hI : IsWallItinerary (fun c => {z | μ c z = 1}) s C m t j ε)
    (hI' : IsWallItinerary (fun c => {z | μ c z = 1}) s C' m' t' j' ε')
    (hne : ∀ k, j (k + 1) ≠ j k) (hne' : ∀ k, j' (k + 1) ≠ j' k) :
    m' = m ∧ ∃ k₀ : ℤ, ∀ k, j' (k + k₀) = j k ∧ ε' (k + k₀) = ε k ∧
      ∀ (p₁ p₂ : P) (Θ₁ Θ₂ : ∀ x y : S, Path x y → A),
        IsCocycleOn (T.pantsCollar Q μ p₁) Θ₁ → IsCocycleOn (T.pantsCollar Q μ p₂) Θ₂ →
        (∀ {x y : S} (q : Path x y), (∀ u, μ (j (k - 1)) (q u) = 1) → Θ₁ _ _ q = 1) →
        (∀ {x y : S} (q : Path x y), (∀ u, μ (j (k + 1)) (q u) = 1) → Θ₂ _ _ q = 1) →
        (∀ {x y : S} (q : Path x y), (∀ u, μ (j k) (q u) = 1) → Θ₁ _ _ q = Θ₂ _ _ q) →
        (∀ x ∈ Icc (t (k - 1)) (t k), C x ∈ T.pantsCollar Q μ p₁) →
        (∀ x ∈ Icc (t k) (t (k + 1)), C x ∈ T.pantsCollar Q μ p₂) →
        (∀ x ∈ Icc (t' (k + k₀ - 1)) (t' (k + k₀)), C' x ∈ T.pantsCollar Q μ p₁) →
        (∀ x ∈ Icc (t' (k + k₀)) (t' (k + k₀ + 1)), C' x ∈ T.pantsCollar Q μ p₂) →
        segOn Θ₁ C (t (k - 1)) (t k) * segOn Θ₂ C (t k) (t (k + 1)) =
          segOn Θ₁ C' (t' (k + k₀ - 1)) (t' (k + k₀)) *
            segOn Θ₂ C' (t' (k + k₀)) (t' (k + k₀ + 1)) := by
  obtain ⟨c, hc, hper, hinj, hrange, -, hess⟩ := T.exists_pantsLoops_essential Q hT hμ hω
  have hK : (fun i => range (c i)) = fun i => {z | μ i z = 1} := funext hrange
  -- the collars carry no loop which dies in the surface
  have hWinj : ∀ (w : ↥(⋃ i, {z | 1 / 2 < μ i z})) (q : Path w w),
      (q.map continuous_subtype_val).Homotopic (Path.refl (w : S)) → q.Homotopic (Path.refl w) :=
    homotopic_refl_of_collars hW.isOpen hW.pairwise_disjoint hc hper
      (fun i t t' h => (hinj i i t t' h).2) (fun i => hrange i ▸ hW.subset i) hess fun i => by
        obtain ⟨D, hD, hD0, hD1⟩ := T.exists_pantsCollarDeformation Q hT hμ i
        exact ⟨D, hD, hD0, fun w => hrange i ▸ hD1 w⟩
  obtain ⟨hm, k₀, hk₀⟩ := IsWallItinerary.exists_int_forall_segOn_mul_segOn_eq_of_loopHomotopic
    (A := A) hS hc hper hinj (hK ▸ hW) hWinj
    (Y := fun p => T.pantsCollar Q μ p) (Y₀ := fun p => T.pantsInterior μ p)
    (fun p => (T.isOpen_pantsInterior Q hT hμ p).union (isOpen_iUnion fun j => hW.isOpen _))
    (fun p => pantsInterior_subset_pantsCollar) (fun p => pantsCollar_subset)
    (fun p => by
      simpa only [hrange] using T.closure_pantsInterior_subset Q hT hμ p)
    (fun p x y q hq hx => T.mem_pantsCollar_of_forall_mem_iUnion hμ q hq hx)
    hCC' (hK ▸ hI) (hK ▸ hI') hne hne'
  refine ⟨hm, k₀, fun k => ?_⟩
  obtain ⟨hj, hε, h⟩ := hk₀ k
  refine ⟨hj, hε, fun p₁ p₂ Θ₁ Θ₂ h₁ h₂ h1 h2 h0 => ?_⟩
  exact h p₁ p₂ Θ₁ Θ₂ h₁ h₂ (fun q hq => h1 q fun u => (hrange _).subset (hq u))
    (fun q hq => h2 q fun u => (hrange _).subset (hq u))
    (fun q hq => h0 q fun u => (hrange _).subset (hq u))

end PuncturedIdealTriangulation

end Surface
