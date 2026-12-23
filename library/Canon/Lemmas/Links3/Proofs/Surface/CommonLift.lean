/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RotationImage.CommonLift
import Canon.Lemmas.FurtherTheory.MarkedSurface.PathEnds
import Canon.Lemmas.Links3.Proofs.Surface.PositiveFaces
import Canon.Lemmas.Links3.Proofs.Surface.PtolemyStep

/-!
# One universal cover for all ideal triangulations

The faces of two ideal triangulations of an oriented surface turn in one sense, so the comparison of
the universal covers made from them keeps the cyclic order of the cusps.  Hence all ideal
triangulations of a connected marked surface lift to one Farey set, and the steps between them are
the generators of its Ptolemy groupoid.

## Main results

* `Published3.Links.PtolemyStep.sbtw_equiv_iff`: the comparison of the covers keeps the order.
* `Published3.Links.PtolemyStep.exists_forall_isLift`: all ideal triangulations have lifts to one
  universal cover.
* `Published3.Links.PtolemyStep.exists_lift_step_iff`: steps are generators of the Ptolemy groupoid.
-/

open Filter Set Topology FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace Published3.Links.PtolemyStep

open PositiveFaces

section Positive

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Finset S}
  {G C X G' C' X' ι ι' : Type*} [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace X]
  [MulAction G X] [SimplyConnectedSpace X] [Group G'] [CircularOrder C'] [MulAction G' C']
  [TopologicalSpace X'] [MulAction G' X'] [SimplyConnectedSpace X']
  {p : X → {x : S // x ∉ (P : Set S)}} {p' : X' → {x : S // x ∉ (P : Set S)}}
  {cusp : C → Filter X} {cusp' : C' → Filter X'} {n n' : ℕ}
  {lam : Surface.IdealTriangulation {x : S // x ∉ (P : Set S)} (Fin n) ι}
  {lam' : Surface.IdealTriangulation {x : S // x ∉ (P : Set S)} (Fin n') ι'}
  {π : C × C × C → Fin n × Fin 3} {π' : C' × C' × C' → Fin n' × Fin 3}

/-- **Lifts of positive triangulations have the same cyclic order.** -/
theorem sbtw_equiv_iff (T : FareySet.IdealTriangulation G p cusp ι)
    (T' : FareySet.IdealTriangulation G' p' cusp' ι') (hπ : IsCornerMap G T.label lam.side π)
    (hL : HasFaceLifts p cusp T.label lam π) (hL' : HasFaceLifts p' cusp' T'.label lam' π')
    (hlam : ∀ f, MarkedSurface.IsPositiveFaceMap o fun x => (lam.faceMap f x).1)
    (hlam' : ∀ f, MarkedSurface.IsPositiveFaceMap o fun x => (lam'.faceMap f x).1)
    (Ψ : X ≃ₜ X') (φ : C ≃ C') (hΨ : ∀ z, p' (Ψ z) = p z)
    (hφ : ∀ c : C, map Ψ (cusp c) = cusp' (φ c)) (a b c : C) :
    sbtw (φ a) (φ b) (φ c) ↔ sbtw a b c := by
  refine IsLabelling.sbtw_equiv_iff_of_forall_isCorner T'.isLabelling φ (fun v x y h => ?_) a b c
  obtain ⟨L, hLc, hLp, hLv, hLx, hLy⟩ := hL' _ _ _ h
  have hback : ∀ c' : C', Tendsto Ψ.symm (cusp' c') (cusp (φ.symm c')) := fun c' => by
    conv_lhs => rw [← φ.apply_symm_apply c']
    rw [← hφ, tendsto_map'_iff, Ψ.symm_comp_self]
    exact tendsto_id
  obtain ⟨d1, d2, d3⟩ := FurtherTheory.RotationImage.ne_of_sbtw h.1
  set k := (π' (v, x, y)).2
  let w : Fin 3 → C := fun j => ![φ.symm v, φ.symm x, φ.symm y] (j - k)
  have hinj : Function.Injective ![φ.symm v, φ.symm x, φ.symm y] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd (φ.symm.injective hij) d1
      | exact absurd (φ.symm.injective hij) d2
      | exact absurd (φ.symm.injective hij) d3
      | exact absurd (φ.symm.injective hij) d1.symm
      | exact absurd (φ.symm.injective hij) d2.symm
      | exact absurd (φ.symm.injective hij) d3.symm
  have hs := (T.isPositiveFaceMap_iff_sbtw hπ hL hlam lam' (L' := fun z => Ψ.symm (L z)) (c := w)
    (Ψ.symm.continuous.comp hLc) (fun z => by rw [← hΨ, Ψ.apply_symm_apply]; exact hLp z)
    (fun i j hij => sub_left_injective (hinj hij)) fun j => ?_).1 (hlam' _)
  · rw [FurtherTheory.RotationImage.sbtw_add_iff w k] at hs
    simpa [w] using hs
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by simp⟩
    fin_cases i
    · simpa [w, vertexFilter, Function.comp_def] using (hback v).comp hLv
    · simpa [w, vertexFilter, Function.comp_def, add_comm] using (hback x).comp hLx
    · simpa [w, vertexFilter, Function.comp_def, add_comm] using (hback y).comp hLy

/-- **A positive triangulation lifts to the cover of any other.** -/
theorem exists_isGeometricLift_relabel [ConnectedSpace {x : S // x ∉ (P : Set S)}] [T1Space S]
    (T : FareySet.IdealTriangulation G p cusp ι) (hπ : IsCornerMap G T.label lam.side π)
    (hL : HasFaceLifts p cusp T.label lam π)
    (hlam : ∀ f, MarkedSurface.IsPositiveFaceMap o fun x => (lam.faceMap f x).1)
    (hlam' : ∀ f, MarkedSurface.IsPositiveFaceMap o fun x => (lam'.faceMap f x).1) :
    ∃ (U : FareySet.IdealTriangulation G p cusp ι) (ν : ι ≃ ι'),
      U.IsGeometricLift (lam'.relabel ν.symm) := by
  obtain ⟨G', C', _, _, _, X', _, _, _, p', cusp', T', π', hπ', hL'⟩ := exists_lift_of_surface lam'
  have := FurtherTheory.locallyPathConnectedSpace_cover T
  have := FurtherTheory.locallyPathConnectedSpace_cover T'
  obtain ⟨Ψ, ρ, φ, hΨ, -, hφ, hφρ⟩ := T.exists_homeomorph_mulEquiv_equiv T'
  have hord := sbtw_equiv_iff T T' hπ hL hL' hlam hlam' Ψ φ hΨ hφ
  obtain ⟨U, ν, hν⟩ := GarsideBaxter.DonaldsonThomas.exists_equiv_label_eq T
    (T'.isLabelling.comp_equiv ρ φ hφρ hord) fun j => by
      obtain ⟨s, hs⟩ := T'.exists_label_eq j
      exact ⟨Sym2.map φ.symm s, by simpa [Sym2.map_map] using hs⟩
  have hπU := hπ'.comp_equiv ρ φ hφρ hord
  have hLU := hL'.comp_homeomorph Ψ φ hΨ hφ hord
  have hfun : (fun s => T'.label (Sym2.map φ s)) = fun s => (U.label s).map ν :=
    funext fun s => (hν s).symm
  rw [hfun] at hπU hLU
  have hc : ∀ v x y, IsCorner (fun s => (U.label s).map ν) v x y ↔ IsCorner U.label v x y :=
    fun v x y => by simp only [IdealTriangulation.IsCorner, Option.isSome_map]
  refine ⟨U, ν, n', lam'.relabel ν.symm, fun t => π' (φ t.1, φ t.2.1, φ t.2.2),
    ⟨fun v x y h => ?_, fun v x y h => hπU.rotate _ _ _ ((hc _ _ _).2 h), fun c => ?_,
      fun v x y v' x' y' h h' => hπU.eq_iff _ _ _ _ _ _ ((hc _ _ _).2 h) ((hc _ _ _).2 h')⟩,
    fun v x y h => ?_, fun _ => rfl⟩
  · obtain ⟨i, hi, he⟩ := Option.map_eq_some_iff.1 (hπU.label_eq _ _ _ ((hc _ _ _).2 h))
    rw [hi, Surface.IdealTriangulation.relabel_side, ← he, Equiv.symm_apply_apply]
  · obtain ⟨v, x, y, h, e⟩ := hπU.surj c
    exact ⟨v, x, y, (hc _ _ _).1 h, e⟩
  · obtain ⟨L, hLc, hLp, hrest⟩ := hLU v x y ((hc _ _ _).2 h)
    exact ⟨L, hLc, fun z => (hLp z).trans (lam'.relabel_faceMap _ _ _).symm, hrest⟩

end Positive

/-- **One universal cover for all ideal triangulations.**  Every ideal triangulation of a marked
surface has a lift to the universal cover made from one of them. -/
theorem exists_forall_isLift {M : Canon.MarkedSurface} [ConnectedSpace M.punctured]
    (T₀ : Canon.IdealTriangulation M) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → M.punctured) (cusp : C → Filter E), ∀ T : Canon.IdealTriangulation M,
        ∃ F : FareySet.IdealTriangulation G p cusp (Fin T₀.numEdges), IsLift F T := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, F₀, π, hπ, hL⟩ :=
    exists_lift_of_surface (idealTriangulation T₀)
  have : ConnectedSpace {x : M.carrier // x ∉ (M.marked : Set M.carrier)} :=
    ‹ConnectedSpace M.punctured›
  refine ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, fun T => ?_⟩
  obtain ⟨U, ν, hU⟩ := exists_isGeometricLift_relabel (P := M.marked) (o := orientation M)
    (lam := idealTriangulation T₀) (lam' := idealTriangulation T) F₀ hπ hL
    (isPositiveFaceMap_idealTriangulation T₀) (isPositiveFaceMap_idealTriangulation T)
  replace hU : U.IsGeometricLift (S := M.punctured) ((idealTriangulation T).relabel ν.symm) := hU
  have h : T.numEdges = T₀.numEdges := Fin.equiv_iff_eq.1 ⟨ν.symm⟩
  have he : ∀ e, ((idealTriangulation T).relabel ν.symm).edgeSet e =
      (idealTriangulation T).edgeSet (ν e) := fun e => by
    rw [← Surface.IdealTriangulation.relabel_edgeSet _ ν.symm, Equiv.symm_apply_apply]
  exact ⟨U.reindex (ν.trans (finCongr h)).symm, h,
    hU.of_isIsotopic (σ := ν.trans (finCongr h)) ⟨Homeomorph.refl _, .refl _, fun e =>
      (image_id _).trans ((he e).trans (Surface.IdealTriangulation.relabel_edgeSet _ _ _).symm)⟩
      fun s => rfl⟩

/-- **Steps are generators of the Ptolemy groupoid.**  The ideal triangulations of a connected
marked surface lift to labelled triangulations on one Farey set, and two of them are related by a
step exactly when the Ptolemy groupoid has a generator from the lift of the first to that of the
second. -/
theorem exists_lift_step_iff {M : Canon.MarkedSurface} [ConnectedSpace M.punctured]
    (T₀ : Canon.IdealTriangulation M) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → M.punctured) (cusp : C → Filter E)
      (lift : Canon.IdealTriangulation M →
        FareySet.IdealTriangulation G p cusp (Fin T₀.numEdges)),
      (∀ T, IsLift (lift T) T) ∧
        ∀ T T', T.Step T' ↔ Nonempty (FareySet.PtolemyStep (lift T) (lift T')) := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, h⟩ := exists_forall_isLift T₀
  choose lift hlift using h
  exact ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, lift, hlift, fun T T' =>
      step_iff_nonempty_ptolemyStep (hlift T) (hlift T')⟩

end Published3.Links.PtolemyStep
