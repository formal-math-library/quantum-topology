/-
The bound on the number of a manifold with a smooth Heegaard splitting.
-/
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainDouble
import Canon.Lemmas.Manifold3.GenusBound.SpunValue
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar

/-!
# The bound by a Heegaard splitting

All embedded handlebodies of one genus are regions of one norm.  In the double of the standard
handlebody the two halves show that its square is `s ^ (1 - g)`, and in a manifold split into two
of them the Cauchy–Schwarz inequality gives `‖Z M‖ ≤ s ^ (1 - g)`.

## Main results

* `Manifold3.GenusBound.norm_closedValue_le_of_splitting`: the bound.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module BordismB Manifold Manifold.SpunDomain

noncomputable section

namespace Manifold3.GenusBound

/-- The oriented two-sphere. -/
private abbrev S2o : ClosedOrientedManifold 2 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  orientation := Manifold.sphereOrientation 2

variable {N M : ClosedOrientedManifold 3} {g : ℕ}

/-- Two embedded handlebodies of one genus correspond under a map which is a local diffeomorphism
at the points of the first and injective on it. -/
theorem exists_map_of_isSmoothHandlebody {H : Set N.carrier} {H' : Set M.carrier}
    (h : IsSmoothHandlebody g H) (h' : IsSmoothHandlebody g H') :
    ∃ φ : N.carrier → M.carrier, (∀ x ∈ H, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
      InjOn φ H ∧ φ '' H = H' := by
  obtain ⟨e, he, heinj, rfl⟩ := h
  obtain ⟨f, hf, hfinj, rfl⟩ := h'
  obtain ⟨T, hT, hTinj⟩ := heinj.exists_mem_nhdsSet (isCompact_smoothHandlebody g)
    (fun x hx => (he ⟨x, hx⟩).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, heq⟩ := he ⟨x, hx⟩
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun a ha c hc hac =>
        Φ.toPartialEquiv.injOn ha hc ((heq ha).symm.trans (hac.trans (heq hc)))⟩
  have hinv : ∀ q ∈ smoothHandlebody g, invFunOn e T (e q) = q := fun q hq =>
    hTinj (invFunOn_mem ⟨q, subset_of_mem_nhdsSet hT hq, rfl⟩) (subset_of_mem_nhdsSet hT hq)
      (invFunOn_eq ⟨q, subset_of_mem_nhdsSet hT hq, rfl⟩)
  refine ⟨f ∘ invFunOn e T, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨O, hO, hWO, hOT⟩ := mem_nhdsSet_iff_exists.1 hT
    obtain ⟨Φ, hqΦ, heq⟩ := he ⟨q, hq⟩
    have himg : (Φ '' (Φ.source ∩ O)) ∈ 𝓝 (e q) := by
      have hopen : IsOpen (Φ '' (Φ.source ∩ O)) :=
        Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hO)
          inter_subset_left
      exact hopen.mem_nhds ⟨q, ⟨hqΦ, hWO hq⟩, (heq hqΦ).symm⟩
    have hsymm : Φ.toPartialEquiv.symm (e q) = q := by
      rw [heq hqΦ]
      exact Φ.toPartialEquiv.left_inv hqΦ
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier
        (⟨Φ.symm, by rw [heq hqΦ]; exact Φ.toPartialEquiv.map_source hqΦ, eqOn_refl _ _⟩ :
          IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ.toPartialEquiv.symm (e q))
        (by rw [hsymm]; exact hf ⟨q, hq⟩)) ?_
    filter_upwards [himg] with y ⟨r, ⟨hrΦ, hrO⟩, hry⟩
    have h1 : Φ.toPartialEquiv.symm y = r := by
      rw [← hry]
      exact Φ.toPartialEquiv.left_inv hrΦ
    have h2 : e r = y := (heq hrΦ).trans hry
    have h3 : invFunOn e T y = r :=
      hTinj (invFunOn_mem ⟨r, hOT hrO, h2⟩) (hOT hrO)
        ((invFunOn_eq ⟨r, hOT hrO, h2⟩).trans h2.symm)
    simp only [Function.comp_apply, h1, h3]
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ hqr
    simp only [Function.comp_apply, hinv q hq, hinv r hr] at hqr
    rw [hfinj hq hr hqr]
  · rw [image_image]
    exact image_congr fun q hq => congrArg f (hinv q hq)

/-- Embedded handlebodies of one genus have one norm. -/
theorem hasRegionNorm_of_isSmoothHandlebody (Z : ClosedGluingTheory) {H : Set N.carrier}
    {H' : Set M.carrier} (h : IsSmoothHandlebody g H) (h' : IsSmoothHandlebody g H') {r : ℝ}
    (hr : Z.HasRegionNorm N H r) : Z.HasRegionNorm M H' r := by
  obtain ⟨φ, hd, hinj, rfl⟩ := exists_map_of_isSmoothHandlebody h h'
  exact hr.map hd (Manifold.Orientation.forall_preservesAt_or_forall_neg N.orientation
    M.orientation (n := ∞) (by simp) h.isPathConnected.isConnected.isPreconnected hd) hinj

/-- **The bound by a splitting**: `‖Z M‖ ≤ s ^ (1 - g)` when `M` has a smooth Heegaard splitting
of genus `g`. -/
theorem norm_closedValue_le_of_splitting (Z : ClosedGluingTheory)
    (hS2 : finrank ℂ (Z.H S2o) = 1) {s : ℝ} (hs : 0 < s)
    (hS3 : ‖Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 }‖ = s)
    {H₁ H₂ : Set M.carrier} (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    ‖Z.closedValue M‖ ≤ s ^ (1 - (g : ℤ)) := by
  set D := (isDefining_profileFun g Finset.univ).closedManifold
  obtain ⟨K₁, K₂, R, hK, hR, hRK, -, hfix⟩ := exists_double_splitting g
  obtain ⟨L, β, hβd, hβinj, hβo, hβ1, hβ2, hmeet⟩ :=
    exists_bicollar_of_splitting (M := D) hK
  obtain ⟨a, ha, hDa⟩ := ClosedGluingTheory.exists_hasRegionNorm_sq_of_reflection (Z := Z)
    (M := D) L β (δ := 1) one_pos (fun p _ => hβd p) hβinj.injOn (fun p _ => hβo p)
    hK.isSmoothHandlebody_fst.isCompact.isClosed hK.isSmoothHandlebody_snd.isCompact.isClosed
    hK.union_eq_univ (fun p _ => hβ1 p) (fun p _ => hβ2 p) hmeet (φ := R)
    (fun x _ => R.isLocalDiffeomorph x) (fun x _ => hR x) R.injective.injOn hRK hfix
  obtain ⟨L', β', hβd', hβinj', hβo', hβ1', hβ2', hmeet'⟩ := exists_bicollar_of_splitting h
  obtain ⟨b, c, hb, hc, hle, -⟩ := ClosedGluingTheory.exists_hasRegionNorm_of_cut (Z := Z)
    L' β' (δ := 1) one_pos (fun p _ => hβd' p) hβinj'.injOn (fun p _ => hβo' p)
    h.isSmoothHandlebody_fst.isCompact.isClosed h.isSmoothHandlebody_snd.isCompact.isClosed
    h.union_eq_univ (fun p _ => hβ1' p) (fun p _ => hβ2' p) hmeet'
  have hba : b = a := hb.unique (hasRegionNorm_of_isSmoothHandlebody (N := D) Z
    hK.isSmoothHandlebody_fst h.isSmoothHandlebody_fst ha)
  have hca : c = a := hc.unique (hasRegionNorm_of_isSmoothHandlebody (N := D) Z
    hK.isSmoothHandlebody_fst h.isSmoothHandlebody_snd ha)
  rw [← norm_closedValue_spunDomain Z hS2 hs hS3 g, hDa, sq]
  rwa [hba, hca] at hle

end Manifold3.GenusBound
