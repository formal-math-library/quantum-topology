import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Classification
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.Connected
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.TorusKnotValues
import Canon.Bridge.Proofs.Manifold3.TorusKnotFibred
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.SeifertLinkComplement
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Manifold3.SeifertFibred.Statements

/-!
# Links of the 3-sphere with Seifert fibred complements: proof
-/

noncomputable section

open Set Topology Metric
open Canon
open scoped Function Manifold

namespace Manifold3

/-- **Links of the 3-sphere with Seifert fibred complements.**

Route: the page deduces this from its Proposition 3.2, that a Seifert fibred submanifold of the
sphere is a fibred sphere or solid torus less some fibres.  Its part used here is
`Manifold3.exists_standard_of_seifertFibration`.  Departures: complements are open and are only
topological, so the fibration is first made linear near the link
(`Manifold3.SeifertFibration.exists_linearTubes`); the tubes are filled all at once, without
induction and without the solid torus of Lemma 3.1 (`Manifold3.SeifertFibration.exists_filling`).
The base is planar because it is simply connected, not by the generalised Jordan curve theorem
(`Manifold3.SeifertFibration.exists_fibreSpace_homeomorph_onePoint`); meridian fibres leave no
singular one by winding numbers, not by the irreducibility of the sphere
(`Manifold3.SeifertFibration.exists_regular_plane_of_meridians`).  The classification of the
fibrings of the sphere is `Manifold3.SeifertFibration.exists_closedModel`, with linear coordinates,
and that of the solid torus `Manifold3.SeifertFibration.exists_meridianModel`.  The converse and the
Seifert invariants are
`Manifold3.nonempty_seifertFibration_compl_of_isTorusKnot`,
`Manifold3.nonempty_seifertFibration_compl_of_isFibredModel` and
`Knot.SeifertComplement.exists_isSeifertManifold_homeomorph`. -/
theorem nonempty_seifertFibration_compl_iff_isTorusKnot_proved :
    (∀ K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame K →
      (Nonempty (SeifertFibration ↥Kᶜ) ↔ Knot.IsTorusKnot K)) ∧
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
      Nonempty (SeifertFibration ↥(L.carrier)ᶜ) ↔
        (∃ (p q : ℤ) (X : Set (Fin 2)), p ≠ 0 ∧ q ≠ 0 ∧
          Knot.AmbientIsotopic L.carrier (Knot.seifertLink p q X)) ∨
        ∃ k : ℕ, Knot.AmbientIsotopic L.carrier (Knot.keyChainLink k)) ∧
    ∀ p q m l : ℤ, p ≠ 0 → q ≠ 0 →
      p / (Int.gcd p q : ℤ) * m - l * (q / (Int.gcd p q : ℤ)) = 1 →
      ∃ (X : Type) (_ : TopologicalSpace X),
        IsSeifertManifold 0 (Int.gcd p q)
            [(m : ℚ) / ((q / (Int.gcd p q : ℤ) : ℤ) : ℚ),
              -((l : ℚ) / ((p / (Int.gcd p q : ℤ) : ℤ) : ℚ))] X ∧
          Nonempty (↥(Knot.seifertLink p q ∅)ᶜ ≃ₜ ↥(TopManifold.boundary 3 X)ᶜ) := by
  refine ⟨fun K hK => ⟨fun hS => ?_, fun h => nonempty_seifertFibration_compl_of_isTorusKnot h⟩,
    fun n L => ⟨fun hS => ?_, ?_⟩, Knot.SeifertComplement.exists_isSeifertManifold_homeomorph⟩
  · obtain ⟨τ, ⟨ν, hν, hτν⟩, rfl⟩ := Knot.isTame_iff_isTameKnot.1 hK
    have hK' : Canon.tubeCore τ = range fun w => ν (w, 0) := by
      rw [Canon.tubeCore]
      exact congrArg range (funext fun w => hτν (SolidTorus.core w))
    have hU : (⋃ i : Fin 1, range fun w => (fun _ : Fin 1 => ν) i (w, 0)) = Canon.tubeCore τ := by
      rw [hK', iUnion_const]
    obtain ⟨S⟩ := hS
    rw [← hU] at S
    have hconn : IsPreconnected (Canon.tubeCore τ) := by
      rw [hK']
      exact isPreconnected_range (hν.continuous.comp (Continuous.prodMk_left 0))
    rcases exists_standard_of_seifertFibration one_pos (fun _ => ν) (fun _ => hν)
        (fun i j hij => (hij (Subsingleton.elim i j)).elim) S with
      ⟨p, q, X, hp, hq, h⟩ | ⟨k, h⟩
    · rw [hU] at h
      obtain ⟨e, he⟩ := h.exists_homeomorph
      obtain ⟨hd, rfl⟩ := Knot.gcd_eq_one_and_eq_empty_of_isPreconnected_seifertLink hp hq
        (he ▸ hconn.image e e.continuous.continuousOn)
      obtain ⟨γ, hγ, hγT, hγi⟩ := Knot.isTorusKnot_seifertLink_empty_of_gcd_eq_one hp hq hd
      exact ⟨γ, hγ, hγT, h.trans hγi⟩
    · rw [hU] at h
      obtain ⟨e, he⟩ := h.exists_homeomorph
      obtain rfl := Knot.eq_zero_of_isPreconnected_keyChainLink
        (he ▸ hconn.image e e.continuous.continuousOn)
      obtain ⟨γ, hγ, hγT, hγi⟩ := Knot.isTorusKnot_keyChain_ring
      exact ⟨γ, hγ, hγT, h.trans hγi⟩
  · obtain ⟨T⟩ := Knot.Tube.nonempty_sphere L
    obtain ⟨S⟩ := hS
    have hU : (⋃ i, range fun w => T.circleTube i (w, 0)) = L.carrier :=
      iUnion_congr fun i => T.range_circleTube_core i
    rw [← hU] at S
    have h := exists_standard_of_seifertFibration n.succ_pos (fun i => T.circleTube i)
      T.isOpenEmbedding_circleTube (fun i j hij => T.disjoint_range_circleTube hij) S
    rwa [hU] at h
  · exact nonempty_seifertFibration_compl_of_isFibredModel

end Manifold3
