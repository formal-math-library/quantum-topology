import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Dihedral
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SeifertTube
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The meridian of a knot in the group of its diagrams

Every diagram with a crossing of a knot, or of the knot reversed, has a Wirtinger group isomorphic
to the knot group by a map that carries the meridian of a Seifert-framed tube to a generator.

## Main results

* `Canon.LinkDiagram.exists_tube_arcGen`
* `Canon.UnorientedDiagram.exists_tube_arcGen`
-/

noncomputable section

open Function

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram}

/-- A diagram of a knot, with a crossing, has its group isomorphic to the group of the knot so
that the meridian of a Seifert-framed tube about it is conjugate to each generator. -/
theorem exists_tube_arcGen {L : Link} (hL : L.IsKnot) (hD : D.Represents L)
    (x₀ : Fin D.numCrossings × Fin 4) :
    ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsOrientationPreservingTube τ ∧
      IsSeifertFramed τ ∧ tubeCore τ = L.sphereImage ∧
      ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* D.WirtingerGroup,
        IsConj (e hτ.meridianClass) (D.arcGen x₀) := by
  have hknot : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 hL
  obtain ⟨M, hiso, hproj⟩ := hD
  obtain ⟨V⟩ := hproj.nonempty_visits
  have hM : M.IsKnot := hproj.represents.isKnotDiagram_iff.1 hknot
  have hinj : Injective V.nextVisit := fun x y h => by
    have hx := V.edge_outSlot x
    rw [h, ← V.edge_outSlot y] at hx
    have h' := D.edge.injective hx
    obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := y
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h'
    cases b <;> cases b' <;> cases hp : D.isPositive c <;> simp [outSlot, hp] at h2 ⊢
  set v₀ : Fin D.numCrossings × Bool := (x₀.1, true)
  have hper : v₀ ∈ periodicPts V.nextVisit := hinj.mem_periodicPts v₀
  obtain ⟨τ, hτ, hor, hS, hcore, e, hμ, -⟩ := V.exists_seifertTube hM (fun j => V.nextVisit^[j] v₀)
    (minimalPeriod_pos_of_mem_periodicPts hper)
    (fun j _ => by rw [iterate_succ_apply']; exact V.edge_outSlot _) iterate_minimalPeriod
    (fun j h0 hj h => absurd h (not_isPeriodicPt_of_pos_of_lt_minimalPeriod h0.ne' hj))
  -- transport to the isotopic knot
  obtain ⟨ψe, ψ, g, H⟩ := hiso.symm
  set h := ψ.sphereHomeomorph
  have himg : h '' M.sphereImage = L.sphereImage := by
    rw [Link.sphereImage, Set.image_image,
      show (fun x => ψ.sphereHomeomorph (toSphereThree x)) =
        fun x => toSphereThree (ψ.toFun 1 x) from funext ψ.sphereHomeomorph_toSphereThree,
      ← Set.image_image, Link.image_eq_of_isotopy ψe ψ g H]
    rfl
  have hcore' : tubeCore (h ∘ τ) = h '' tubeCore τ := tubeCore_homeomorph_comp τ h
  refine ⟨h ∘ τ, hτ.homeomorph_comp h,
    hor.homeomorph_comp ψ.isOrientationPreservingEmbedding_sphereHomeomorph,
    hS.homeomorph_comp h, hcore'.trans (by rw [hcore, himg]), ?_⟩
  let φ : ↥(tubeCore τ)ᶜ ≃ₜ ↥(tubeCore (h ∘ τ))ᶜ :=
    (h.image _).trans (Homeomorph.setCongr (by rw [Set.image_compl_eq h.bijective, hcore']))
  let f := FundamentalGroup.map ⟨φ, φ.continuous⟩ (hτ.torusToCompl (1, 1))
  let f' := MulEquiv.ofBijective f (show Function.Bijective f from
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv φ.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _)
  refine ⟨f'.symm.trans e, ?_⟩
  show IsConj (e (f'.symm (f' hτ.meridianClass))) _
  rw [MulEquiv.symm_apply_apply, hμ]
  exact D.isWirtingerLabelling_arcGen.isConj hknot _ _

end LinkDiagram

namespace UnorientedDiagram

/-- An unoriented diagram of a knot, oriented in some way, has its group isomorphic to the group
of the knot so that the meridian of a Seifert-framed tube is conjugate to each generator. -/
theorem exists_tube_arcGen {U : UnorientedDiagram} {L : Link} (hL : L.IsKnot)
    (hU : U.Represents L) (hc : 0 < U.numCrossings) :
    ∃ (D : LinkDiagram) (x₀ : Fin D.numCrossings × Fin 4),
      D.IsKnotDiagram ∧ D.toUnorientedDiagram.IsIso U ∧
      ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsOrientationPreservingTube τ ∧
        IsSeifertFramed τ ∧ tubeCore τ = L.sphereImage ∧
        ∃ e : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* D.WirtingerGroup,
          IsConj (e hτ.meridianClass) (D.arcGen x₀) := by
  obtain ⟨D, hiso, r, hD⟩ := hU
  obtain ⟨hc', e, hφ⟩ := hiso
  let x₀ : Fin D.numCrossings × Fin 4 := (e.symm ⟨0, hc⟩, 0)
  have hL' : (L.reverseComponents r).IsKnot := hL
  refine ⟨D, x₀, hD.isKnotDiagram_iff.2 hL', ⟨hc', e, hφ⟩, ?_⟩
  rw [← Link.sphereImage_reverseComponents L r]
  exact D.exists_tube_arcGen hL' hD x₀

end UnorientedDiagram

end Canon

end
