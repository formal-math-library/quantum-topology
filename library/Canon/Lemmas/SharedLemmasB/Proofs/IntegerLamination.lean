/-
Integer laminations as smooth diagrams with integers and as sets of weighted curves.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Main
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Main
import Canon.Lemmas.SharedLemmasB.CrossinglessIsotopy
import Canon.Lemmas.SharedLemmasB.Proofs.MarkedCurveDiagram
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.PunctureShear

/-!
# The two notions of integer lamination agree

An integer lamination is one smooth diagram with a positive integer on each curve,
`Canon.MarkedSurface.IntegerLamination`, or a finite set of pairs of a positive integer and a
connected irreducible diagram, `IntegerLamination`. The curves and integers of the second kind are
those of the first kind after an isotopy which turns the ends at the marked points apart.

## Main statements

* `SharedLemmasB.exists_isRegularAt`: the isotopy.
* `SharedLemmasB.exists_smooth_integerLamination`: from the set of pairs to the smooth diagram.
-/

open Set
open scoped Manifold ContDiff

namespace SharedLemmasB

open Canon.MarkedSurface

variable {M : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-! ### Simple curves -/

section

variable {D : _root_.CurveDiagram (𝓡∂ 2) M.carrier M.marked}

/-- The points of a diagram with one component are those of this component. -/
theorem support_eq_component (hD : D.Connected) (c : Fin D.nA ⊕ Fin D.nL) :
    D.support = D.path c '' _root_.CurveDiagram.dom c := by
  have hn : D.nA + D.nL = 1 := hD
  have : Subsingleton (Fin D.nA ⊕ Fin D.nL) := by
    rw [← Fintype.card_le_one_iff_subsingleton]
    simp [hn]
  exact Subset.antisymm (iUnion_subset fun d ↦ by rw [Subsingleton.elim d c])
    (subset_iUnion (fun c ↦ D.path c '' _root_.CurveDiagram.dom c) c)

/-- Two parameters of one point of a simple loop differ by an integer. -/
theorem exists_eq_add_int (h : D.cross = ∅) {j : Fin D.nL} {s t : ℝ}
    (hst : D.path (.inr j) s = D.path (.inr j) t) : ∃ k : ℤ, t = s + k := by
  rw [← path_fract, ← path_fract j t] at hst
  have := (eq_of_cross_eq_empty h (c := .inr j) (d := .inr j)
    ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ hst).2
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 this.symm
  exact ⟨k, by linarith⟩

end

/-- The curve of a diagram with one component and no crossing is a smooth simple curve whose inner
points are not marked. -/
theorem exists_isSimpleCurve {D : _root_.CurveDiagram (𝓡∂ 2) M.carrier M.marked}
    (hD : D.Connected) (hc : D.cross = ∅) :
    ∃ (a : Bool) (γ : ℝ → M.carrier), IsSimpleCurve M a γ ∧ (∀ t ∈ innerDomain a, γ t ∉ M.marked) ∧
      γ '' paramDomain a = D.support := by
  have hn : D.nA + D.nL = 1 := hD
  have hv : ∀ {f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}, f ≠ 0 → f 1 ≠ 0 := fun hf h ↦
    hf (ContinuousLinearMap.ext_ring h)
  rcases Nat.eq_zero_or_pos D.nL with h0 | h0
  · let i : Fin D.nA := ⟨0, by omega⟩
    refine ⟨true, D.path (.inl i), ⟨fun h ↦ absurd h (by decide), D.contMDiffOn (.inl i),
      fun t ht ↦ hv (D.mfderivWithin_ne_zero (.inl i) t ht), fun _ b ↦ ?_,
      fun t ht ↦ ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h ↦
        D.notMem (.inl i) t ht (.inl h), fun s hs t ht e ↦ ⟨0, ?_⟩⟩,
      fun t ht h ↦ D.notMem (.inl i) t ht (.inr h), (support_eq_component hD (.inl i)).symm⟩
    · cases b
      · exact (D.end_mem i).1
      · exact (D.end_mem i).2
    · rw [(eq_of_cross_eq_empty hc (c := .inl i) (d := .inl i) hs ht e).2, Int.cast_zero, add_zero]
  · let j : Fin D.nL := ⟨0, h0⟩
    have hout : ∀ t, D.path (.inr j) t ∉ (𝓡∂ 2).boundary M.carrier ∪ M.marked := fun t ↦ by
      rw [← path_fract]
      exact D.notMem (.inr j) _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    exact ⟨false, D.path (.inr j), ⟨fun _ ↦ D.periodic j, D.contMDiffOn (.inr j),
      fun t ht ↦ hv (D.mfderivWithin_ne_zero (.inr j) t ht), fun h ↦ absurd h (by decide),
      fun t _ ↦ ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h ↦ hout t (.inl h),
      fun s _ t _ e ↦ exists_eq_add_int hc e⟩, fun t _ h ↦ hout t (.inr h),
      (support_eq_component hD (.inr j)).symm⟩

/-! ### Laminations -/

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- An isotopy of the surface which fixes the marked points makes a simple family of curves regular
at one of them. It stays regular where it was. -/
theorem exists_isRegularAt_single {k : ℕ} {a : Fin k → Bool} {γ : Fin k → ℝ → M.carrier}
    (h : IsSimpleFamily M a γ) (hm : ∀ i, ∀ t ∈ innerDomain (a i), γ i t ∉ M.marked)
    {p : M.carrier} (hp : p ∈ M.marked) :
    ∃ H : unitInterval → M.carrier ≃ₜ M.carrier,
      Continuous (fun x : unitInterval × M.carrier ↦ H x.1 x.2) ∧
      H 0 = Homeomorph.refl M.carrier ∧ (∀ u, ∀ x ∈ M.marked, H u x = x) ∧
      IsSimpleFamily M a (fun i t ↦ H 1 (γ i t)) ∧ IsRegularAt M a (fun i t ↦ H 1 (γ i t)) p ∧
      ∀ q ≠ p, IsRegularAt M a γ q → IsRegularAt M a (fun i t ↦ H 1 (γ i t)) q := by
  by_cases hb : p ∈ M.boundary
  · have hpi : ¬ (𝓡∂ 2).IsInteriorPoint p := fun hi ↦
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi hb
    obtain ⟨H, d, hd⟩ := exists_isShearAt h hpi
    have he : (fun i ↦ shearCurve H (γ i) 1) = fun i t ↦ H 1 (γ i t) :=
      funext fun i ↦ funext fun t ↦ congrArg (H · (γ i t)) unitTime_one
    exact ⟨H, hd.continuous, hd.zero, hd.fixed, he ▸ hd.isSimpleFamily hpi h 1,
      he ▸ hd.isRegularAt h, fun q hq hr ↦ he ▸ hd.isRegularAt_of_ne h hq hr⟩
  · obtain ⟨Q, rfl⟩ := Published.Links.IntegerLamination.exists_punctureChart hp hb
    exact Published.Links.IntegerLamination.exists_isRegularAt_puncture h hm Q

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- An isotopy of the surface which fixes the marked points makes a simple family of curves
regular at given marked points. -/
theorem exists_isRegularAt {k : ℕ} {a : Fin k → Bool} {γ : Fin k → ℝ → M.carrier}
    (h : IsSimpleFamily M a γ) (hm : ∀ i, ∀ t ∈ innerDomain (a i), γ i t ∉ M.marked)
    (P : Finset M.carrier) (hP : P ⊆ M.marked) :
    ∃ H : unitInterval → M.carrier ≃ₜ M.carrier,
      Continuous (fun x : unitInterval × M.carrier ↦ H x.1 x.2) ∧
      H 0 = Homeomorph.refl M.carrier ∧ (∀ u, ∀ x ∈ M.marked, H u x = x) ∧
      IsSimpleFamily M a (fun i t ↦ H 1 (γ i t)) ∧
      ∀ q ∈ P, IsRegularAt M a (fun i t ↦ H 1 (γ i t)) q := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ Homeomorph.refl _, continuous_snd, rfl, fun _ _ _ ↦ rfl, h,
      fun q hq ↦ absurd hq (Finset.notMem_empty q)⟩
  | insert p P hpP ih =>
    obtain ⟨H₀, hH₀, hH₀0, hH₀M, hfam, hreg⟩ := ih ((Finset.subset_insert p P).trans hP)
    obtain ⟨H, hH, hH0, hHM, hfam', hp, hne⟩ := exists_isRegularAt_single hfam (fun i t ht hmem ↦
      hm i t ht ((H₀ 1).injective (hH₀M 1 _ hmem) ▸ hmem)) (hP (Finset.mem_insert_self p P))
    refine ⟨fun u ↦ (H₀ u).trans (H u), hH.comp (continuous_fst.prodMk hH₀), ?_, fun u x hx ↦ ?_,
      hfam', fun q hq ↦ ?_⟩
    · change (H₀ 0).trans (H 0) = _
      rw [hH₀0, hH0]
      rfl
    · change H u (H₀ u x) = x
      rw [hH₀M u x hx, hHM u x hx]
    · rcases eq_or_ne q p with rfl | hqp
      · exact hp
      · exact hne q hqp (hreg q ((Finset.mem_insert.1 hq).resolve_left hqp))

/-- **The pairs of an integer lamination are the curves, with their integers, of a smooth
lamination**, after an isotopy of the surface which fixes the marked points. -/
theorem exists_smooth_integerLamination
    (ν : _root_.IntegerLamination (𝓡∂ 2) M.carrier M.marked) :
    ∃ (X : Canon.MarkedSurface.IntegerLamination M) (e : Fin X.numCurves ≃ ν.pairs)
      (H : unitInterval → M.carrier ≃ₜ M.carrier),
      Continuous (fun x : unitInterval × M.carrier ↦ H x.1 x.2) ∧
      H 0 = Homeomorph.refl M.carrier ∧ (∀ u, ∀ x ∈ M.marked, H u x = x) ∧
      ∀ i, X.weight i = (e i).1.1 ∧ X.component i = H 1 '' (e i).1.2.support := by
  have := M.secondCountableTopology_carrier
  let e : Fin ν.pairs.card ≃ ν.pairs := ν.pairs.equivFin.symm
  have hcon : ∀ i, (e i).1.2.Connected := fun i ↦ ν.connected _ (e i).2
  have hirr : ∀ i, (e i).1.2.IsIrreducible := fun i ↦ ν.isIrreducible _ (e i).2
  have hc : ∀ i, (e i).1.2.cross = ∅ := fun i ↦ (isIrreducible_iff_cross_eq_empty.1 (hirr i)).1
  have hne : ∀ {i j}, i ≠ j → (e i).1 ≠ (e j).1 := fun hij h ↦ hij (e.injective (Subtype.ext h))
  choose a γ hγ hm hs using fun i ↦ exists_isSimpleCurve (hcon i) (hc i)
  have hfam : IsSimpleFamily M a γ := ⟨hγ, fun i j s hs' t ht e' ↦ by
    by_contra hij
    refine hm i s hs' (ν.disjoint (e i).2 (e j).2 (hne hij) ⟨?_, ?_⟩)
    · exact hs i ▸ mem_image_of_mem _ (innerDomain_subset _ hs')
    · exact hs j ▸ e' ▸ mem_image_of_mem _ (innerDomain_subset _ ht)⟩
  obtain ⟨H, hH, hH0, hHM, hfam', hreg⟩ := exists_isRegularAt hfam hm M.marked subset_rfl
  let D : Canon.MarkedSurface.CurveDiagram M := ⟨_, a, _, hfam'.isTransverseMulticurve_of_notMem
    (fun i t ht hmem ↦ hm i t ht ((H 1).injective (hHM 1 _ hmem) ▸ hmem)) hreg⟩
  have hcomp : ∀ i, D.component i = H 1 '' (e i).1.2.support := fun i ↦ by
    rw [← hs i, image_image]
    rfl
  have hcross : D.IsCrossingless := fun i j s hs t ht e' ↦ by
    obtain rfl := hfam'.disjoint i j s hs t ht e'
    exact ⟨rfl, (hfam'.curve i).simple s hs t ht e'⟩
  have hMfix : H 1 '' (M.marked : Set M.carrier) = M.marked :=
    (image_congr fun x hx ↦ hHM 1 x hx).trans (image_id' _)
  have hamb : ∀ i, MarkedSurface.AmbientIsotopic (M.marked : Set M.carrier) (e i).1.2.support
      (D.component i) := fun i ↦ ⟨H, hH, hH0, hHM, (hcomp i).symm⟩
  refine ⟨⟨D, ⟨hcross, fun i ↦ ?_⟩, fun i ↦ (e i).1.1, fun i ↦ (e i).1.1.pos,
    fun i j hij h ↦ ?_⟩, e, H, hH, hH0, hHM, fun i ↦ ⟨rfl, hcomp i⟩⟩
  · have h1 : (D.single i).IsIrreducible := by
      refine (D.single i).isIrreducible_of_image rfl (fun p q s hs t ht e' ↦
        ⟨Subsingleton.elim (α := Fin 1) p q, (hcross i i s hs t ht e').2⟩) ?_
      rw [CurveDiagram.single_image i, hcomp i, ← hMfix]
      exact (isIrreducible_iff_support.1 (hirr i)).image (H 1)
    exact h1.2 (0 : Fin 1)
  · have h1 := CurveDiagram.IsIsotopic.ambientIsotopic h
    rw [CurveDiagram.single_image i, CurveDiagram.single_image j] at h1
    exact ν.not_ambientIsotopic (e i).2 (e j).2 (hne hij)
      ((ambientIsotopic_iff_support (hc i)).2
        (MarkedSurface.exists_isotopy_trans (MarkedSurface.exists_isotopy_trans (hamb i) h1)
          (MarkedSurface.exists_isotopy_symm (hamb j))))

end SharedLemmasB
