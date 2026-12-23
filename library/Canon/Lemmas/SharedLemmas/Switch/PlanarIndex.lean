/-
The index of planar symmetry protected phases, with implementers in the sense of the library.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.GappedPath
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone

/-!
# The index of two-dimensional symmetry protected topological phases

* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_planarIndex_switched`: the theorem
  `Quantum.Lattice.IsQuasiLocalAlgebra.exists_planarIndex`, proved with
  `Quantum.Lattice.IsQuasiLocalAlgebra.Implements` as the only notion of unitaries implementing
  automorphisms.

The ground state of a short-range entangled interaction is a product state composed with an
automorphism cut along every cone, so it has cone data for a symmetry, and the class of their
cocycle does not depend on them.  Along a symmetric path this automorphism commutes, cut by cut,
with the symmetry, so the class is constant.
-/

open groupCohomology Quantum.Lattice TwistedConjugation
open SharedLemmas SharedLemmas.Quantum.Lattice SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra

universe u

/-- The automorphisms of the algebra of a region are those supported in it. -/
theorem SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra.isAutOn_iff {V : Type*} [DecidableEq V]
    {d : V → ℕ} {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V} {η : A ≃⋆ₐ[ℂ] A} :
    hι.IsAutOn Γ η ↔ η ∈ hι.supportedAut Γ := by
  refine ⟨fun h => ⟨h.2, fun a ha => ⟨h.1.subset ⟨a, ha, rfl⟩, ?_⟩⟩,
    fun h => ⟨Set.Subset.antisymm (Set.image_subset_iff.2 fun a ha => (h.2 a ha).1)
      fun a ha => ⟨η.symm a, (h.2 a ha).2, η.apply_symm_apply a⟩, h.1⟩⟩
  obtain ⟨b, hb, rfl⟩ := h.1.symm.subset ha
  rwa [StarAlgEquiv.symm_apply_apply]

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {G : Type} [Group G] [Finite G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

set_option linter.unusedSectionVars false in
/-- **Ogata's index of two-dimensional symmetry protected topological phases.**

Route: as in Ogata's paper. The spectral flow of a gapped path transports the ground states
(Moon–Ogata, `IsAdmissibleFamily.apply_eq_apply_limit_flow`), here without her fixed product state:
the trivial ground state is a product by `IsGroundState.isPureState_and_product`. The flow is cut
along any cone (`IsCuttableWith`), by a gluing lemma in the interaction picture in place of her
factorisation of the flow into quadrants; the frames of the cones give the implementers, the
cocycle (`IsConeData.existsUnique_obstruction`) and the independence of the data, and a symmetric
path carries data to data with the same cocycle (`HasPlanarClass.comp_cuttable`). -/
theorem exists_planarIndex_switched (hn : 1 ≤ n) (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    (∀ Γ, ∃! β, hι.IsOnSiteAction U Γ β) ∧
    ∀ β βU, hι.IsOnSiteAction U Set.univ β → hι.IsOnSiteAction U {p | 0 ≤ p 1} βU →
    ∃ index : (∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X) →
        groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3,
      (∀ Φ, hι.IsShortRangeEntangled Φ → (∀ g X, β g (ι X (Φ X)) = ι X (Φ X)) →
        ∀ ω, IsGroundState ι Φ ω →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H), π.IsGNSTriple ω Ω →
        π.IsIrreducibleRep ∧
        ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
          (∀ g, ∃ (ηL ηR : A ≃⋆ₐ[ℂ] A) (W : unitary (H →L[ℂ] H)),
            hι.IsAutOn (planarCone θ ∩ {p | p 0 < 0}) ηL ∧
            hι.IsAutOn (planarCone θ ∩ {p | 0 ≤ p 0}) ηR ∧
            ∀ a, π (βU g a) = (W : H →L[ℂ] H) * π (ηL (ηR a)) * star (W : H →L[ℂ] H)) ∧
          ∀ (ηL ηR : G → A ≃⋆ₐ[ℂ] A) (W : G → unitary (H →L[ℂ] H)),
            (∀ g, hι.IsAutOn (planarCone θ ∩ {p | p 0 < 0}) (ηL g) ∧
              hι.IsAutOn (planarCone θ ∩ {p | 0 ≤ p 0}) (ηR g) ∧
              ∀ a, π (βU g a) = (W g : H →L[ℂ] H) * π (ηL g (ηR g a)) * star (W g : H →L[ℂ] H)) →
            (∀ g h, hι.IsAutOn (planarCone θ ∩ {p | 0 ≤ p 0}) ((ηR (g * h)).symm.trans
              ((βU h).trans ((ηR g).trans ((βU h).symm.trans (ηR h)))))) ∧
            (∀ g h, ∃ u : unitary (H →L[ℂ] H), ∀ a,
              π (ηR h ((βU h).symm (ηR g (βU h ((ηR (g * h)).symm a))))) =
                (u : H →L[ℂ] H) * π a * star (u : H →L[ℂ] H)) ∧
            ∀ u : G → G → unitary (H →L[ℂ] H),
              (∀ g h a, π (ηR h ((βU h).symm (ηR g (βU h ((ηR (g * h)).symm a))))) =
                (u g h : H →L[ℂ] H) * π a * star (u g h : H →L[ℂ] H)) →
              (∃! c : G → G → G → Circle, ∀ g h k,
                star (W k : H →L[ℂ] H) * u g h * W k * u (g * h) k =
                  (c g h k : ℂ) • ((u h k : H →L[ℂ] H) * u g (h * k))) ∧
              ∀ c : G → G → G → Circle,
                (∀ g h k, star (W k : H →L[ℂ] H) * u g h * W k * u (g * h) k =
                  (c g h k : ℂ) • ((u h k : H →L[ℂ] H) * u g (h * k))) →
                ∃ hc, groupCohomology.π (Rep.trivial ℤ G (Additive Circle)) 3
                  (cocyclesMk (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) hc) =
                    index Φ) ∧
      ∀ Φ₁ Φ₂ Ψ, hι.IsShortRangeEntangled Φ₁ → hι.IsShortRangeEntangled Φ₂ →
        (∀ g X, β g (ι X (Φ₁ X)) = ι X (Φ₁ X)) → (∀ g X, β g (ι X (Φ₂ X)) = ι X (Φ₂ X)) →
        hι.IsGappedPath Ψ → (∀ X, Ψ 0 X = Φ₁ X) → (∀ X, Ψ 1 X = Φ₂ X) →
        (∀ g, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X, β g (ι X (Ψ s X)) = ι X (Ψ s X)) →
        index Φ₁ = index Φ₂ := by
  refine ⟨fun Γ => hι.existsUnique_isOnSiteAction U Γ, fun β βU hβ hU => ?_⟩
  classical
  have : NeZero n := ⟨by omega⟩
  have hloc : ∀ g X a, ∃ a', β g (ι X a) = ι X a' := fun g X a => ⟨_, hβ g X a⟩
  have hclass : ∀ Φ, hι.IsShortRangeEntangled Φ → (∀ g X, β g (ι X (Φ X)) = ι X (Φ X)) →
      ∃ x, ∀ ω, IsGroundState ι Φ ω → IsPreparedState hι ω ∧ (∀ g a, ω (β g a) = ω a) ∧
        HasPlanarClass hι hU.toMonoidHom ω x := fun Φ hΦ hfix => by
    obtain ⟨ω, hω, hprep, huniq⟩ := hΦ.exists_preparedState
    have hinv : ∀ g a, ω (β g a) = ω a := fun g => hΦ.apply_eq hω (β g) (hloc g) (hfix g)
    obtain ⟨x, hx, -⟩ := hprep.existsUnique_hasPlanarClass hn hβ hU hinv
    refine ⟨x, fun φ hφ => ?_⟩
    rw [huniq φ hφ]
    exact ⟨hprep, hinv, hx⟩
  refine ⟨fun Φ => if h : hι.IsShortRangeEntangled Φ ∧ ∀ g X, β g (ι X (Φ X)) = ι X (Φ X) then
    (hclass Φ h.1 h.2).choose else 0, fun Φ hΦ hfix ω hω H _ _ _ π Ω hπ => ?_,
    fun Φ₁ Φ₂ Ψ hΦ₁ hΦ₂ hfix₁ hfix₂ hΨ h₀ h₁ hsym => ?_⟩
  · obtain ⟨hprep, hinv, hx⟩ := (hclass Φ hΦ hfix).choose_spec ω hω
    refine ⟨(hprep.isConeFrame hπ one_pos).isIrreducibleRep, fun θ hθ => ?_⟩
    have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have hF := hprep.isConeFrame hπ ht
    have hcone : planarCone θ = slopeCone (Real.tan θ) :=
      Set.ext fun p => mem_planarCone_iff (by linarith [hθ.1, Real.pi_pos]) hθ.2
    rw [hcone]
    refine ⟨fun g => ?_, fun ηL ηR W hW => ?_⟩
    · obtain ⟨ηL, ηR, W, hD⟩ := hprep.exists_coneData hn hπ hβ hU hinv ht
      refine ⟨ηL g, ηR g, W g, isAutOn_iff.2 (hD.left_mem g), isAutOn_iff.2 (hD.right_mem g),
        fun a => ?_⟩
      have h := implements_univ_iff.1 hD.implements g (ηL g (ηR g a))
      change π (βU g ((ηL g * ηR g).symm ((ηL g * ηR g) a))) = _ at h
      rwa [StarAlgEquiv.symm_apply_apply] at h
    have hD : IsConeData hι π (slopeCone (Real.tan θ) ∩ leftHalf)
        (slopeCone (Real.tan θ) ∩ rightHalf) hU.toMonoidHom ηL ηR W :=
      ⟨fun g => isAutOn_iff.1 (hW g).1, fun g => isAutOn_iff.1 (hW g).2.1,
        hU.mem_regionPreserving, implements_univ_iff.2 fun g a => by
          show π (βU g ((ηL g * ηR g).symm a)) = _
          rw [(hW g).2.2, ← StarAlgEquiv.mul_apply, StarAlgEquiv.apply_symm_apply]⟩
    obtain ⟨u₀, hu₀⟩ := hD.exists_implements_twist hF
    refine ⟨fun g h => isAutOn_iff.2 (hD.coneTwist_mem g h), fun g h =>
      ⟨u₀ g h, implements_univ_iff.1 (hu₀ g) h⟩, fun u hu => ?_⟩
    have hu' : ∀ g, hι.Implements Set.univ (coneTwist hU.toMonoidHom ηR g)
      (π.comp (hι.regionAlgebra Set.univ).subtype) (u g) := fun g => implements_univ_iff.2 (hu g)
    obtain ⟨⟨c, hc, hcu⟩, -⟩ := hD.existsUnique_obstruction hF hu'
    have hiff : ∀ c' : G → G → G → Circle, IsObstruction (Unitary.scalarHom H) W u c' ↔
        ∀ g h k, star (W k : H →L[ℂ] H) * u g h * W k * u (g * h) k =
          (c' g h k : ℂ) • ((u h k : H →L[ℂ] H) * u g (h * k)) := fun c' => by
      refine forall₃_congr fun g h k => ?_
      rw [Subtype.ext_iff, ← one_mul ((u h k : H →L[ℂ] H) * u g (h * k)), ← smul_mul_assoc]
      rfl
    refine ⟨⟨c, (hiff c).1 hc, fun c' hc' => hcu c' ((hiff c').2 hc')⟩, fun c' hc' => ?_⟩
    simp only [dif_pos (And.intro hΦ hfix)]
    exact hx H π Ω hπ _ ht ηL ηR W u c' hD hu' ((hiff c').2 hc')
  · simp only [dif_pos (And.intro hΦ₁ hfix₁), dif_pos (And.intro hΦ₂ hfix₂)]
    obtain ⟨ω, hω, γ, hγ, hcut⟩ := hΨ.exists_transport
    obtain ⟨hp₁, hinv₁, hx₁⟩ := (hclass Φ₁ hΦ₁ hfix₁).choose_spec (ω 0)
      (funext h₀ ▸ (hω 0 (Set.left_mem_Icc.2 zero_le_one)).1)
    obtain ⟨-, -, hx₂⟩ := (hclass Φ₂ hΦ₂ hfix₂).choose_spec (ω 1)
      (funext h₁ ▸ (hω 1 (Set.right_mem_Icc.2 zero_le_one)).1)
    refine (hx₁.comp_cuttable (hβ := hβ) hx₂ hn hp₁ hinv₁ (hcut _ ?_ ?_) hγ).symm
    · rintro _ ⟨g, rfl⟩ X a
      exact ⟨_, (hβ g X a).symm⟩
    · rintro _ ⟨g, rfl⟩
      exact hsym g

end Quantum.Lattice.IsQuasiLocalAlgebra
