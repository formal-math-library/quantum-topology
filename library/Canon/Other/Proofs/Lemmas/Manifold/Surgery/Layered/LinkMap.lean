import Canon.Other.Proofs.Lemmas.Knot.Isotopy.SphereMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic

/-!
# Layered links under maps of the sphere

A homeomorphism of the sphere, an orientation-preserving diffeomorphism off finitely many points,
which carries a band of levels of one collar to another by a diffeomorphism of the surfaces
carries the layered link of a word to one isotopic to the layered link of the image word.

## Main results

* `LayerCollar.isIsotopic_layeredLink_map`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F'] [T2Space F']

/-- A map of the sphere which is `f` on the levels of a collar up to beyond the length of a word
carries the layered link of the word to one isotopic to that of its image. -/
theorem isIsotopic_layeredLink_map (c : LayerCollar F) (c' : LayerCollar F')
    (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') (w : List (SignedBand F)) (Ψ : SphereThree ≃ₜ SphereThree)
    {P : Set SphereThree} (hP : P.Finite) (hPc : ∀ z, toSphereThree (c.toFun z) ∉ P)
    (hΨd : ∀ x ∉ P, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Ψ x)
    (hΨc : ∀ p t, |t| ≤ (w.length : ℝ) + 1 →
      Ψ (toSphereThree (c.toFun (p, t))) = toSphereThree (c'.toFun (f p, t))) :
    (c.layeredLink w).IsIsotopic (c'.layeredLink (w.map fun b => b.map f)) := by
  set N : ℝ := w.length + 1
  have hlev : ∀ i : Fin w.length, |((i : ℕ) : ℝ)| < N := fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_lt.2 i.2).trans (lt_add_one _)
  set w' := w.map fun b => b.map f
  let e : Fin w.length ≃ Fin w'.length := finCongr (List.length_map _).symm
  have he : ∀ i : Fin w.length, w'[e i] = w[i].map f := fun i => by
    simp [w', e, Fin.getElem_fin, finCongr]
  have hcurve : ∀ i t, (c'.layeredLink w').curve (e i) t =
      c'.toFun (f (w[i].band (t, 0)), ((i : ℕ) : ℝ) + 0) := fun i t => by
    show c'.thickBand w'[e i] (e i : ℕ) ((t, 0), 0) = _
    rw [he]
    rfl
  refine SpatialFramedLink.isIsotopic_of_sphereHomeomorph Ψ hP ?_ hΨd e
    (fun _ => .id) (fun i t => ?_) fun i => ?_
  · refine disjoint_left.2 fun x hx ⟨p, hp, e'⟩ => ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact hPc _ (by rw [← e'] at hx; exact hx)
  · show Ψ (toSphereThree (c.toFun (w[i].band (t, 0), ((i : ℕ) : ℝ) + 0))) = _
    rw [hΨc _ _ (by rw [add_zero]; exact (hlev i).le)]
    exact congrArg toSphereThree (hcurve i t).symm
  · suffices h : ∀ t, fderiv ℝ (fun p => ofSphereThree (Ψ (toSphereThree p)))
        ((c.layeredLink w).curve i t) ((c.layeredLink w).framing i t) =
        (c'.layeredLink w').framing (e i) t by
      have hr := ((c'.layeredLink w').isFraming (e i)).homotopic_refl
      simp only [CircleReparam.id, h]
      exact hr
    intro t
    set G := fun p => ofSphereThree (Ψ (toSphereThree p))
    set b := c.thickBand w[i] (i : ℕ)
    have hev : (fun q => G (b q)) =ᶠ[𝓝 ((t, 0), 0)] c'.thickBand w'[e i] (e i : ℕ) := by
      have ho : IsOpen {q : (ℝ × ℝ) × ℝ | |((i : ℕ) : ℝ) + q.2| < N} :=
        isOpen_lt (continuous_const.add continuous_snd).abs continuous_const
      filter_upwards [ho.mem_nhds (x := ((t, 0), 0)) (by simpa using hlev i)] with q hq
      show ofSphereThree (Ψ (toSphereThree (c.toFun _))) = _
      rw [hΨc _ _ hq.le, ofSphereThree_toSphereThree]
      exact (congrArg (fun d => c'.thickBand d ((e i : ℕ) : ℝ) q) (he i)).symm
    have hb : b ((t, 0), 0) = c.toFun (w[i].band (t, 0), ((i : ℕ) : ℝ) + 0) := rfl
    have hx : toSphereThree (b ((t, 0), 0)) ∉ P := hPc _
    have hne : Ψ (toSphereThree (b ((t, 0), 0))) ≠ SphereThree.northPole := by
      rw [hb, hΨc _ _ (by rw [add_zero]; exact (hlev i).le)]
      exact toSphereThree_ne_northPole _
    have hG : DifferentiableAt ℝ G (b ((t, 0), 0)) :=
      (((contMDiffOn_ofSphereThree.contMDiffAt (isOpen_compl_singleton.mem_nhds hne)).comp
        (f := fun p => Ψ (toSphereThree p)) (b ((t, 0), 0))
        ((hΨd _ hx).1.contMDiffAt.comp (f := toSphereThree) (b ((t, 0), 0))
          contMDiff_toSphereThree.contMDiffAt)).mdifferentiableAt (by simp)).differentiableAt
    have hch := (hG.hasFDerivAt.comp _
      ((c.contDiff_thickBand w[i] (i : ℕ)).differentiable (by simp) _).hasFDerivAt).fderiv
    show fderiv ℝ G (b ((t, 0), 0)) (fderiv ℝ b ((t, 0), 0) (LayerCollar.turn w[i].sign t)) =
      fderiv ℝ (c'.thickBand w'[e i] (e i : ℕ)) ((t, 0), 0) (LayerCollar.turn w'[e i].sign t)
    rw [← hev.fderiv_eq, show (fun q => G (b q)) = G ∘ b from rfl, hch,
      show w'[e i].sign = w[i].sign from (congrArg SignedBand.sign (he i)).trans rfl]
    rfl

end Canon.LayerCollar

end
