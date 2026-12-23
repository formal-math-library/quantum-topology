/-
The monopole homology of a knot and its summands.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.TwiceDegree
import Canon.Lemmas.MonopoleFloer.HomologySum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.PreferredClosure
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernEven
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernValue

/-!
# The summands of the monopole homology of a knot

The first Chern class of a spin-c structure has one value on the capped Seifert surface in a closure
of the exterior of a knot, and this value is even.  So the sutured monopole homology of the closure
is the direct sum of the groups `KHM(K, i)`.

## Main results

* `Sutured.KnotClosure.existsUnique_mem_summandStructures`: each structure lies in one degree.
* `Sutured.KnotClosure.isMonopoleHomology_iff_exists_isMonopoleSummand`: the homology is the direct
  sum of the summands.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- A partition of the set of spin-c structures splits the sum of their monopole Floer groups. -/
theorem isHomologySum_iff_exists_directSum {S : Set (Manifold.VectorFieldClass (𝓡 3) Y)}
    {T : ℤ → Set (Manifold.VectorFieldClass (𝓡 3) Y)} (hT : ∀ i, T i ⊆ S)
    (h : ∀ s ∈ S, ∃! i, s ∈ T i) {V : ModuleCat.{0} ℤ} :
    IsHomologySum o S V ↔ ∃ W : ℤ → ModuleCat.{0} ℤ, (∀ i, IsHomologySum o (T i) (W i)) ∧
      Nonempty ((⨁ i, W i) ≃ₗ[ℤ] V) := by
  classical
  let f : (Σ i, T i) ≃ S := Equiv.ofBijective (fun x => ⟨x.2, hT _ x.2.2⟩)
    ⟨fun ⟨i, t, ht⟩ ⟨j, t', ht'⟩ hxy => by
      obtain rfl : t = t' := congrArg Subtype.val hxy
      obtain rfl := (h t (hT i ht)).unique ht ht'
      rfl, fun s => let ⟨i, hi, _⟩ := h s s.2; ⟨⟨i, s, hi⟩, rfl⟩⟩
  have key (A : S → ModuleCat.{0} ℤ[X]) :
      Nonempty ((⨁ i, ⨁ t : T i, A ⟨t, hT i t.2⟩) ≃ₗ[ℤ] ⨁ s, A s) :=
    ⟨((DirectSum.lequivCongrLeft ℤ f.symm).trans
      (DirectSum.sigmaLcurryEquiv ℤ (δ := fun i (t : T i) => A ⟨t, hT i t.2⟩))).symm⟩
  constructor
  · rintro ⟨A, hA, ⟨e⟩⟩
    exact ⟨fun i => .of ℤ (⨁ t : T i, A ⟨t, hT i t.2⟩), fun i => ⟨fun t => A ⟨t, hT i t.2⟩,
      fun t => hA ⟨t, hT i t.2⟩, ⟨.refl ℤ _⟩⟩, (key A).map (·.trans e)⟩
  · rintro ⟨W, hW, ⟨e⟩⟩
    choose B hB g using hW
    choose i hi using fun s : S => (h s s.2).exists
    have hi' {j} (t : T j) : i ⟨t, hT j t.2⟩ = j := (h t (hT j t.2)).unique (hi ⟨t, _⟩) t.2
    have hA {j} (t : T j) : B (i ⟨t, hT j t.2⟩) ⟨t, hi ⟨t, _⟩⟩ = B j t := by
      obtain ⟨t, ht⟩ := t
      have h := hi' ⟨t, ht⟩
      have h' := hi ⟨t, hT j ht⟩
      change B (i ⟨t, hT j ht⟩) ⟨t, h'⟩ = B j ⟨t, ht⟩
      revert h'
      rw [h]
      exact fun _ => rfl
    obtain ⟨k⟩ := key fun s => B (i s) ⟨s, hi s⟩
    have e' (j) : (⨁ t : T j, B (i ⟨t, hT j t.2⟩) ⟨t, hi ⟨t, _⟩⟩) ≃ₗ[ℤ] ⨁ t : T j, B j t :=
      DFinsupp.mapRange.linearEquiv fun t => cast (congrArg (fun M : ModuleCat.{0} ℤ[X] =>
        (B (i ⟨t, hT j t.2⟩) ⟨t, hi ⟨t, _⟩⟩ ≃ₗ[ℤ] M)) (hA t)) (.refl ℤ _)
    have f : (⨁ j, ⨁ t : T j, B (i ⟨t, hT j t.2⟩) ⟨t, hi ⟨t, _⟩⟩) ≃+ ⨁ j, W j :=
      DFinsupp.mapRange.addEquiv fun j => ((e' j).trans (g j).some).toAddEquiv
    exact ⟨fun s => B (i s) ⟨s, hi s⟩, fun s => hB (i s) ⟨s, hi s⟩,
      ⟨(k.toAddEquiv.symm.trans (f.trans e.toAddEquiv)).toIntLinearEquiv⟩⟩

end MonopoleFloer

open MonopoleFloer

namespace Sutured.KnotClosure

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}
  (C : KnotClosure K oZ)

/-- The function dual to the capped surface is a smooth map to the circle, whether or not the knot
bounds a surface. -/
theorem contMDiff_cappedDual :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ C.cappedDual ∧ ∀ y, ‖C.cappedDual y‖ = 1 := by
  by_cases hK : ∃ F, Knot.IsSeifertSurface K F
  · have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
    obtain ⟨-, -, -, -, -, ⟨h, h', -⟩, -⟩ := C.isSeifertCapping
    exact ⟨h, h'⟩
  · have h := (C.eq_empty (not_exists.1 hK)).2
    exact ⟨funext h ▸ contMDiff_const, fun y => by simp [h]⟩

/-- Each structure of the closure lies in exactly one degree. -/
theorem existsUnique_mem_summandStructures {s : Manifold.VectorFieldClass (𝓡 3) C.Y}
    (hs : s ∈ C.closure.spincStructures) : ∃! i : ℤ, s ∈ C.summandStructures i := by
  obtain ⟨e, he, u, hu, ho, hus, hu', -⟩ := id hs
  obtain ⟨hθ, hθ1⟩ := C.contMDiff_cappedDual
  obtain ⟨k, hk⟩ := FloerAnalysis.SpinAdmissible.exists_int_two_mul_degree _ he ho hθ hθ1 hu' hu.2.1
  have h : HasChernValue C.orientation s C.cappedDual k :=
    ⟨e, he, u, hu, ho, hus, hu', hθ, hθ1, hk⟩
  obtain ⟨i, rfl⟩ := FurtherProofs.MonopoleKnot.even_of_hasChernValue h
  refine ⟨i, ⟨hs, two_mul i ▸ h⟩, fun j hj => ?_⟩
  have := FurtherProofs.MonopoleKnot.hasChernValue_unique hj.2 h
  omega

/-- **The monopole homology of a knot is the direct sum of the groups `KHM(K, i)`**: an abelian
group is the sutured monopole homology of the closure exactly when it is the direct sum, over all
integers `i`, of summands in the degrees `i`. -/
theorem isMonopoleHomology_iff_exists_isMonopoleSummand [T2Space Z] {V : ModuleCat.{0} ℤ} :
    C.closure.IsMonopoleHomology V ↔ ∃ W : ℤ → ModuleCat.{0} ℤ,
      (∀ i, C.IsMonopoleSummand i (W i)) ∧ Nonempty ((⨁ i, W i) ≃ₗ[ℤ] V) := by
  have h := isHomologySum_iff_exists_directSum (o := C.orientation) (T := C.summandStructures)
    (V := V) (fun _ => inter_subset_left) fun _ => C.existsUnique_mem_summandStructures
  have hR := C.closure.isConnected_surface
    (FurtherProofs.InstantonKnot.meets_annuli_of_isKnotExterior C.isKnotExterior)
  have hS : C.closure.spincStructures = {s | HasChernValue C.orientation s C.closure.dual
      (2 * C.closure.genus - 2)} := ext fun _ => C.closure.mem_spincStructures_iff
  rw [C.closure.isMonopoleHomology_iff, ← hS]
  constructor
  · rintro ⟨-, hg, hV⟩
    obtain ⟨W, hW, e⟩ := h.1 hV
    exact ⟨W, fun i => ⟨hg, hW i⟩, e⟩
  · rintro ⟨W, hW, e⟩
    exact ⟨hR, (hW 0).1, h.2 ⟨W, fun i => (hW i).2, e⟩⟩

end Sutured.KnotClosure

end
