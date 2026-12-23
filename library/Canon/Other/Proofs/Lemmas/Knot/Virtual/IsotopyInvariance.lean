import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GeneralPosition.Theorem
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Steps
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CuspMoves
import Canon.Other.Proofs.Lemmas.Knot.Virtual.TangencyMoves
import Canon.Other.Proofs.Lemmas.Knot.Virtual.TripleMoves

/-!
# Gauss diagrams of isotopic links

An isotopy between links with regular projections is perturbed, with its ends kept, to one in
general position. Between its events the Gauss diagram stays the same, and at each event it
changes by a move, so the diagrams at the two ends are virtually equivalent.

## Main result

* `Canon.SurfaceLink.IsIsotopic.isVirtuallyEquivalent`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {S : ClosedOrientedManifold 2}

namespace SurfaceFamily

variable {A : SurfaceAtlas S} {G : SurfaceFamily A} {τ₀ : ℝ}

/-- Near a time of general position the Gauss diagrams of a moving link are virtually
equivalent. -/
theorem IsGenericAt.exists_nhds_isVirtuallyEquivalent (h : G.IsGenericAt τ₀)
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 τ₀, (∀ σ ∈ U, σ ≠ τ₀ → G.IsGenericAt σ) ∧
      ∀ σ ∈ U, ∀ σ' ∈ U, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1)
        (D D' : GaussDiagram), D.IsGaussDiagramOf (G.linkAt hσ) →
          D'.IsGaussDiagramOf (G.linkAt hσ') → D.IsVirtuallyEquivalent D' := by
  obtain ⟨C, _, P, s, hcomp, -, hP⟩ := exists_nearby_crossings
    (ℓ := fun y : ThickenedSurface S => (y.2 : ℝ))
    (continuous_subtype_val.comp continuous_snd)
    (fun y y' hp hℓ => Prod.ext hp (Subtype.ext hℓ)) hτ₀ (fun _ => ∅) (fun _ => isOpen_empty)
    (fun _ _ ht => ht.elim)
    (by simpa using isGenericOn_univ_iff.2 h) fun a b _ ha => by simp at ha
  obtain ⟨U, hU, hUall⟩ := eventually_iff_exists_mem.1 ((h.eventually hτ₀).and hP)
  obtain ⟨D₀, hD₀⟩ := GaussDiagram.exists_isReadFrom (P τ₀) s hP.self_of_nhds.2.2.2.1
  suffices key : ∀ σ ∈ U, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (D : GaussDiagram),
      D.IsGaussDiagramOf (G.linkAt hσ) → D.IsVirtuallyEquivalent D₀ from
    ⟨U, hU, fun σ hσ _ => (hUall σ hσ).1, fun σ hσU σ' hσU' hσ hσ' D D' hD hD' =>
      Relation.EqvGen.trans _ _ _ (key σ hσU hσ D hD) (.symm _ _ (key σ' hσU' hσ' D' hD'))⟩
  intro σ hσU hσ D hD
  obtain ⟨hg, hm, hlt, hs, hinj, hfl, -, hcov⟩ := hUall σ hσU
  have hlist : G.IsListing σ (P σ) s :=
    ⟨hm, hlt, hinj, fun u v huv => (hcov u v huv).resolve_right fun h => h.1, hs⟩
  refine .rel _ _ (.inl (((hlist.isGaussDiagramOf_linkAt_iff hσ hg).1 hD).isIso_of_floor hD₀
    (fun x => (hcomp σ x).symm) fun x y hxy hne => hfl x y ?_ hne))
  rwa [hcomp σ x, hcomp σ y] at hxy

/-- The Gauss diagrams at the ends of a moving link in general position are virtually
equivalent. -/
theorem IsInGeneralPosition.isVirtuallyEquivalent (hG : G.IsInGeneralPosition)
    {D D' : GaussDiagram}
    (hD : D.IsGaussDiagramOf (G.linkAt (τ := 0) (left_mem_Icc.2 zero_le_one)))
    (hD' : D'.IsGaussDiagramOf (G.linkAt (τ := 1) (right_mem_Icc.2 zero_le_one))) :
    D.IsVirtuallyEquivalent D' := by
  let P : ℝ → Prop := fun σ =>
    ∃ (hσ : σ ∈ Icc (0 : ℝ) 1) (E : GaussDiagram), E.IsGaussDiagramOf (G.linkAt hσ)
  let R : ℝ → ℝ → Prop := fun σ σ' =>
    P σ ∧ P σ' ∧ ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1) (E E' : GaussDiagram),
      E.IsGaussDiagramOf (G.linkAt hσ) → E'.IsGaussDiagramOf (G.linkAt hσ') →
        E.IsVirtuallyEquivalent E'
  refine (rel_of_locally_rel (P := P) (R := R) one_pos ?_ (fun τ hτ => ?_)
    ⟨_, D, hD⟩ ⟨_, D', hD'⟩).2.2 _ _ D D' hD hD'
  · rintro x y z ⟨hx, ⟨hy, E, hE⟩, h₁⟩ ⟨-, hz, h₂⟩
    exact ⟨hx, hz, fun hxI hzI E₁ E₃ e₁ e₃ =>
      .trans _ _ _ (h₁ hxI hy E₁ E e₁ hE) (h₂ hy hzI E E₃ hE e₃)⟩
  · obtain ⟨U, hU, hgen, hmove⟩ : ∃ U ∈ 𝓝 τ, (∀ σ ∈ U, σ ≠ τ → G.IsGenericAt σ) ∧
        ∀ σ ∈ U, ∀ σ' ∈ U, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1)
          (E E' : GaussDiagram), E.IsGaussDiagramOf (G.linkAt hσ) →
            E'.IsGaussDiagramOf (G.linkAt hσ') → E.IsVirtuallyEquivalent E' := by
      rcases hG τ hτ with hg | ⟨-, ⟨x, hx⟩ | ⟨a, b, hab⟩ | ⟨a, b, c, habc⟩⟩
      exacts [hg.exists_nhds_isVirtuallyEquivalent hτ, hx.exists_nhds_isVirtuallyEquivalent hτ,
        hab.exists_nhds_isVirtuallyEquivalent hτ,
        IsTripleAt.exists_nhds_isVirtuallyEquivalent (a := ![a, b, c]) (by simpa using habc) hτ]
    refine ⟨U, hU, fun σ hσU hσ hne => ?_, fun σ hσU σ' hσU' _ _ hPσ hPσ' =>
      ⟨hPσ, hPσ', fun hσ hσ' E E' hE hE' => hmove σ hσU σ' hσU' hσ hσ' E E' hE hE'⟩⟩
    exact ⟨hσ, ((hgen σ hσU hne).isGeneric_linkAt hσ).exists_isGaussDiagramOf⟩

end SurfaceFamily

/-- Isotopic links with regular projections have virtually equivalent Gauss diagrams. -/
theorem SurfaceLink.IsIsotopic.isVirtuallyEquivalent {L L' : SurfaceLink S}
    (h : L.IsIsotopic L') {D D' : GaussDiagram} (hD : D.IsGaussDiagramOf L)
    (hD' : D'.IsGaussDiagramOf L') : D.IsVirtuallyEquivalent D' := by
  obtain ⟨A⟩ := nonempty_fibreAtlas_thickenedSurface S finrank_thickenedModel
  obtain ⟨G, h₀, h₁⟩ := h.exists_surfaceFamily A
  obtain ⟨n, W, hW⟩ := G.exists_covering_discs
  obtain ⟨q, hq, -, hgp⟩ := G.exists_perturb_isInGeneralPosition
    ((SurfaceFamily.isGeneric_linkAt_iff _).1 (h₀ D hD).1)
    ((SurfaceFamily.isGeneric_linkAt_iff _).1 (h₁ D' hD').1) W hW
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hend : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), τ * (1 - τ) = 0 →
      (G.perturb q hq).linkAt hτ = G.linkAt hτ := fun τ hτ h0 => by
    have hc : (fun i t => G.perturbCurve W q i (τ, t)) = fun i t => G.curve i (τ, t) :=
      funext fun i => funext fun t => G.perturbCurve_of_mul_eq_zero W q i h0 t
    simp only [SurfaceFamily.linkAt, SurfaceFamily.perturb]
    congr 1
  refine hgp.isVirtuallyEquivalent ?_ ?_
  · rw [hend 0 _ (by simp)]
    exact h₀ D hD
  · rw [hend 1 _ (by simp)]
    exact h₁ D' hD'

end Canon
