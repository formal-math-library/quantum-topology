/-
Contractible curves of subspaces of the torus bound discs.
-/
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Topology.DiscCone
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Contractible curves of a subspace of the torus

Let `X` be any space embedded in the torus `Circle × Circle`, for instance a torus with holes.  A
simple closed curve of `X` that is null-homotopic in `X` lifts to a Jordan curve of the plane, and
so does a null-homotopy of it.  So the cell of the lift contains no point over the complement of
`X`, and the Schoenflies disc of the curve lies in `X`.

## Main results

* `Surface.IsContractibleCurve.boundsDisk_of_isEmbedding_torus`: in a space embedded in the torus
  a contractible curve bounds a disc.
-/

open Topology Set Metric

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map of the closed disc to the circle has a continuous logarithm with a
prescribed value at one point. -/
theorem exists_lift_exp_closedBall (f : C(closedBall (0 : ℂ) 1, Circle))
    (a : closedBall (0 : ℂ) 1) {r : ℝ} (hr : Circle.exp r = f a) :
    ∃ F : C(closedBall (0 : ℂ) 1, ℝ), F a = r ∧ ∀ z, Circle.exp (F z) = f z := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF, hFf⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f a r hr
  exact ⟨F, hF, congrFun hFf⟩

/-- **In a space embedded in the torus a contractible curve bounds a disc.** -/
theorem IsContractibleCurve.boundsDisk_of_isEmbedding_torus {j : X → Circle × Circle}
    (hj : IsEmbedding j) {C : Set X} (hC : IsContractibleCurve C) : BoundsDisk C := by
  obtain ⟨γ, hγ, rfl, hnull⟩ := hC
  let ι : C(X, Circle × Circle) := ⟨j, hj.continuous⟩
  obtain ⟨γ', hγ'c, hγ'i, hpγ, hpinj⟩ := Jordan.exists_lift_injOn_cell_torus
    (ι.comp γ).continuous (hj.injective.comp hγ.injective) (hnull.comp_right ι)
  let p : ℂ → Circle × Circle := fun w => (Circle.exp w.re, Circle.exp w.im)
  have hpγ' : ∀ u, p (γ' u) = j (γ u) := hpγ
  have hpc : Continuous p :=
    (Circle.exp.continuous.comp Complex.continuous_re).prodMk
      (Circle.exp.continuous.comp Complex.continuous_im)
  obtain ⟨f₀, hf₀, hf₀img, hf₀range⟩ := Jordan.exists_isEmbedding_closedBall hγ'c hγ'i
  -- the cell of the lift lies over the subspace
  have hcell : ∀ w ∈ Jordan.cell (range γ'), p w ∈ range j := by
    intro w hw
    by_contra hout
    have hwin : w ∈ Jordan.inside (range γ') := by
      refine hw.resolve_right ?_
      rintro ⟨u, rfl⟩
      exact hout ⟨γ u, (hpγ' u).symm⟩
    -- a lift of a null-homotopy misses `w`
    obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hnull
    let a : closedBall (0 : ℂ) 1 := Circle.toClosedBall 1
    obtain ⟨F₁, hF₁a, hF₁⟩ := exists_lift_exp_closedBall
      ((ContinuousMap.fst.comp ι).comp g) a (r := (γ' 1).re)
      (by simpa [a, hg, p, ι] using congrArg Prod.fst (hpγ' 1))
    obtain ⟨F₂, hF₂a, hF₂⟩ := exists_lift_exp_closedBall
      ((ContinuousMap.snd.comp ι).comp g) a (r := (γ' 1).im)
      (by simpa [a, hg, p, ι] using congrArg Prod.snd (hpγ' 1))
    let G : C(closedBall (0 : ℂ) 1, ℂ) :=
      ⟨fun z => (F₁ z : ℂ) + (F₂ z : ℂ) * Complex.I, by fun_prop⟩
    have hpG : ∀ z, p (G z) = j (g z) := fun z =>
      Prod.ext (by simpa [p, G, ι] using hF₁ z)
        (by simpa [p, G, ι] using hF₂ z)
    have hGw : ∀ z, G z - w ≠ 0 := fun z hz => hout ⟨g z, by rw [← hpG, sub_eq_zero.1 hz]⟩
    have hGγ : ∀ u : Circle, G (Circle.toClosedBall u) = γ' u := by
      have hre : (fun u : Circle => F₁ (Circle.toClosedBall u)) = fun u => (γ' u).re :=
        Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
          (funext fun u => by
            simpa [hg] using (hF₁ (Circle.toClosedBall u)).trans
              (congrArg Prod.fst (show ι (g (Circle.toClosedBall u)) = p (γ' u) by
                rw [hg, hpγ']; rfl))) 1 hF₁a
      have him : (fun u : Circle => F₂ (Circle.toClosedBall u)) = fun u => (γ' u).im :=
        Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
          (funext fun u => by
            simpa [hg] using (hF₂ (Circle.toClosedBall u)).trans
              (congrArg Prod.snd (show ι (g (Circle.toClosedBall u)) = p (γ' u) by
                rw [hg, hpγ']; rfl))) 1 hF₂a
      intro u
      apply Complex.ext
      · simpa [G] using congrFun hre u
      · simpa [G] using congrFun him u
    let H : C(closedBall (0 : ℂ) 1, {z : ℂ // z ≠ 0}) :=
      ⟨fun z => ⟨G z - w, hGw z⟩, (G.continuous.sub continuous_const).subtype_mk _⟩
    let t : C(Circle, closedBall (0 : ℂ) 1) := ⟨Circle.toClosedBall, by fun_prop⟩
    let δ : C(Circle, {z : ℂ // z ≠ 0}) := H.comp t
    have hδ : ∀ u, (δ u : ℂ) = γ' u - w := fun u => congrArg (· - w) (hGγ u)
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have hδc : IsContractibleCurve (range δ) := by
      refine ⟨δ, (δ.continuous.isClosedEmbedding fun u v h => hγ'i ?_).isEmbedding, rfl,
        (show t.Nullhomotopic from ContinuousMap.id_comp t ▸
          (id_nullhomotopic _).comp_left t).comp_right H⟩
      simpa [hδ] using congrArg Subtype.val h
    refine hδc.boundsDisk_punctured_plane.zero_notMem_inside ?_
    have himg : Subtype.val '' range δ = Homeomorph.addRight (-w) '' range γ' := by
      rw [← range_comp, ← range_comp]
      congr 1
      funext u
      simp [hδ, sub_eq_add_neg]
    rw [himg, Jordan.inside_image]
    exact ⟨w, hwin, add_neg_cancel w⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine boundsDisk_of_isEmbedding hj (f := p ∘ f₀)
    ((hpc.comp hf₀.continuous).isClosedEmbedding fun x y hxy => hf₀.injective
      (hpinj (hf₀range ▸ mem_range_self x) (hf₀range ▸ mem_range_self y) hxy)).isEmbedding ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact hcell _ (hf₀range ▸ mem_range_self z)
  · rw [image_comp, hf₀img, ← range_comp, ← range_comp]
    exact congrArg range (funext hpγ')

end Surface
