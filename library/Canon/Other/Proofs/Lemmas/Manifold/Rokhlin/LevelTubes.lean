import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.CurveCovers
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# Tubes in a surgery seen in space

The part of a surgery outside the image of space is a closed set covered by curves: the new cores
and the image of the pole. Tubes whose closures avoid it are images of tubes in space that stay
in a compact set off the link.

## Main results

* `Canon.Link.IsSurgeryGluing.coveredByCurves_outside`, `.isClosed_outside`;
* `Canon.Link.IsSurgeryGluing.exists_tubes_space`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

namespace Link.IsSurgeryGluing

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The new cores and the image of the pole form a closed set. -/
theorem isClosed_outside (g : L.IsSurgeryGluing o τ ψ σ) :
    IsClosed (insert (ψ northPole) (tubeCores σ)) := by
  rw [insert_eq]
  exact isClosed_singleton.union g.isSurgeryExchange.target_tubes.isCompact_tubeCores.isClosed

omit [T2Space M] in
/-- The new cores and the image of the pole are covered by curves. -/
theorem coveredByCurves_outside (g : L.IsSurgeryGluing o τ ψ σ) :
    CoveredByCurves (𝓡 3) (insert (ψ northPole) (tubeCores σ)) := by
  rw [insert_eq]
  refine .union ((coveredByCurves_range (γ := fun _ : ℝ => ψ northPole) contMDiff_const).mono
    (singleton_subset_iff.2 ⟨0, rfl⟩)) (.iUnion fun i => coveredByCurves_range fun t => ?_)
  exact (g.solid_localDiffeomorph i (t, 0)).contMDiffAt.comp t
    (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt

omit [T2Space M] in
/-- Tubes whose closures avoid the new cores and the image of the pole come from tubes in space
inside a compact set off the link. -/
theorem exists_tubes_space [CompactSpace M] (g : L.IsSurgeryGluing o τ ψ σ) {n : ℕ}
    {θ : Fin n → Circle × ℂ → M} (hθ : IsFramedLinkTubes o θ)
    (hd : ∀ j, Disjoint (closure (range (θ j))) (insert (ψ northPole) (tubeCores σ))) :
    ∃ (T : Fin n → Circle × ℂ → EuclideanSpace ℝ (Fin 3)) (C : Set (EuclideanSpace ℝ (Fin 3))),
      IsFramedLinkTubes (standardOrientation 3) T ∧ IsCompact C ∧ Disjoint C L.image ∧
        (∀ j, range (T j) ⊆ C) ∧ ∀ j, ψ ∘ toSphereThree ∘ T j = θ j := by
  obtain ⟨φ, -, hφ⟩ := g.exists_exteriorInverse
  set U := (insert (ψ northPole) (tubeCores σ))ᶜ with hU
  let P : M → EuclideanSpace ℝ (Fin 3) := ofSphereThree ∘ φ
  have hcore : ∀ x ∈ U, x ∉ tubeCores σ := fun x hx h => hx (mem_insert_of_mem _ h)
  have hne : ∀ x ∈ U, φ x ≠ northPole := fun x hx e => hx <| by
    rw [← (hφ x (hcore x hx)).2.1, e]; exact mem_insert _ _
  have hback : ∀ x ∈ U, ψ (toSphereThree (P x)) = x ∧ P x ∉ L.image := fun x hx => by
    have e : toSphereThree (P x) = φ x := toSphereThree_ofSphereThree (hne x hx)
    exact ⟨by rw [e, (hφ x (hcore x hx)).2.1],
      fun h => (hφ x (hcore x hx)).1 ⟨P x, h, e⟩⟩
  have hP : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P x ∧
      PreservesOrientationAt o (standardOrientation 3) P x := fun x hx => by
    obtain ⟨-, -, h3, h4⟩ := hφ x (hcore x hx)
    obtain ⟨h5, h6⟩ := isLocalDiffeomorphAt_ofSphereThree (hne x hx)
    exact ⟨h3.comp _ _ h5, h6.comp h4 (h5.mdifferentiableAt (by simp))
      (h3.mdifferentiableAt (by simp))⟩
  have hinj : InjOn P U := fun x hx y hy e => by
    rw [← (hback x hx).1, ← (hback y hy).1, e]
  have hcl : ∀ j, closure (range (θ j)) ⊆ U := fun j => subset_compl_iff_disjoint_right.2 (hd j)
  have hsub : ∀ j, range (θ j) ⊆ U := fun j => subset_closure.trans (hcl j)
  refine ⟨fun j => P ∘ θ j, P '' ⋃ j, closure (range (θ j)),
    ⟨fun j => (hθ.tube j).comp_of_subset (hsub j) hinj (fun x hx => (hP x hx).1)
      fun x hx => (hP x hx).2, fun i j hij => ?_, hθ.finite⟩, ?_, ?_, fun j => ?_,
    fun j => funext fun p => (hback _ (hsub j (mem_range_self p))).1⟩
  · show Disjoint (range (P ∘ θ i)) (range (P ∘ θ j))
    rw [range_comp, range_comp]
    exact disjoint_image_image fun x hx y hy e => disjoint_left.1 (hθ.disjoint hij) hx
      (hinj (hsub i hx) (hsub j hy) e ▸ hy)
  · exact (isCompact_iUnion fun j => isClosed_closure.isCompact).image_of_continuousOn
      fun x hx => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact (hP x (hcl j hj)).1.contMDiffAt.continuousAt.continuousWithinAt
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact (hback x (hcl j hj)).2 h
  · rw [range_comp]
    exact image_mono (subset_iUnion_of_subset j subset_closure)

end Link.IsSurgeryGluing

end Canon

end
