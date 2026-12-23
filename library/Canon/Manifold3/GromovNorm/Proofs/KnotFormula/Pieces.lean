/-
The volumes of the pieces of a cut 3-manifold and the sum over the hyperbolic ones.
-/
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Manifold3.GromovNorm.Proofs

/-!
# The simplicial volume as a sum of hyperbolic volumes

By proportionality all complete hyperbolic structures of finite volume on the interior of a
compact orientable 3-manifold have one volume, `v₃` times its simplicial volume.  So if the
simplicial volume with small boundary of `M` is the sum over the pieces of a cut, agrees with the
simplicial volume on `M` and on the pieces, and each piece is Seifert fibred or hyperbolic, then
the simplicial volume of `M` is `1 / v₃` times the sum of the volumes of the hyperbolic pieces.

## Main results

* `Manifold3.GromovThurston.volume_eq_of_ne_top`: one volume for all finite structures.
* `Manifold3.GromovThurston.simplicialVolume_eq_finsum_volume`: the sum formula.
-/

noncomputable section

open Set Topology TopManifold
open scoped ENNReal

universe u

namespace Manifold3.GromovThurston

section OnePiece

variable {P : Type u} [TopologicalSpace P] [CompactSpace P] [ConnectedSpace P]

/-- The interior of a compact connected 3-manifold is connected. -/
theorem connectedSpace_compl_boundary (hP : IsTopologicalManifold 3 P) :
    ConnectedSpace ↥(TopManifold.boundary 3 P)ᶜ := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty P)
  obtain ⟨G, -, hG, -⟩ := exists_push_off_boundary hP
  exact isConnected_iff_connectedSpace.1
    ⟨⟨G (x₀, 1), hG x₀⟩, isPreconnected_compl_boundary hP⟩

/-- The volume of a structure of finite volume on the interior is `v₃` times the simplicial
volume, for every orientation. -/
theorem toReal_volume_eq_v3_mul (hP : IsTopologicalManifold 3 P)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 P)ᶜ)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ) (hS : S.volume ≠ ⊤) :
    S.volume.toReal = Hyperbolic.v3 * simplicialVolume μ := by
  have := connectedSpace_compl_boundary hP
  exact (((volume_eq_v3_mul_simplicialVolume_proved S ⟨μ⟩ hS).2 P hP
    ⟨Homeomorph.refl _⟩).2.2 μ).2

/-- Two complete hyperbolic structures of finite volume on the interior of a compact orientable
3-manifold have the same volume. -/
theorem volume_eq_of_ne_top (hP : IsTopologicalManifold 3 P)
    (hμ : Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 P)ᶜ))
    (S S' : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ) (hS : S.volume ≠ ⊤)
    (hS' : S'.volume ≠ ⊤) : S.volume = S'.volume := by
  obtain ⟨μ⟩ := hμ
  refine (ENNReal.toReal_eq_toReal_iff' hS hS').1 ?_
  rw [toReal_volume_eq_v3_mul hP μ S hS, toReal_volume_eq_v3_mul hP μ S' hS']

/-- The hyperbolic volume of the interior of a compact orientable 3-manifold with a structure of
finite volume is `v₃` times its simplicial volume. -/
theorem toReal_hyperbolicVolume_eq_v3_mul (hP : IsTopologicalManifold 3 P)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 P)ᶜ)
    (h : ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) :
    (Hyperbolic.volume ↥(TopManifold.boundary 3 P)ᶜ).toReal =
      Hyperbolic.v3 * simplicialVolume μ := by
  obtain ⟨S, hS⟩ := h
  have : Hyperbolic.volume ↥(TopManifold.boundary 3 P)ᶜ = S.volume := by
    refine le_antisymm (iInf_le _ S) (le_iInf fun S' => ?_)
    by_cases hS' : S'.volume = ⊤
    · exact hS' ▸ le_top
    · exact (volume_eq_of_ne_top hP ⟨μ⟩ S S' hS hS').le
  rw [this, toReal_volume_eq_v3_mul hP μ S hS]

end OnePiece

variable {M : Type u} [TopologicalSpace M]

/-- The volume of a structure of finite volume on a component of a cut depends on the component
alone. -/
theorem volume_piece_unique {N : Set M}
    (hP : ∀ P ∈ {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      CompactSpace ↥P ∧ IsTopologicalManifold 3 ↥P ∧
        Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥P)ᶜ))
    {x : M} (hx : x ∈ N)
    (S S' : Hyperbolic.CompleteStructure
      ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ)
    (hS : S.volume ≠ ⊤) (hS' : S'.volume ≠ ⊤) : S.volume = S'.volume := by
  obtain ⟨hc, hm, ho⟩ := hP _ ⟨x, hx, rfl⟩
  have : ConnectedSpace ↥(connectedComponentIn N x) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  exact volume_eq_of_ne_top hm ho S S' hS hS'

/-- **The sum formula.**  Let the simplicial volume with small boundary of `M` be the sum of
those of the finitely many compact oriented pieces of a cut, let it agree with the simplicial
volume on `M` and on the pieces, and let each piece be Seifert fibred or have an interior with a
complete hyperbolic structure of finite volume.  Then the simplicial volume of `M` is `1 / v₃`
times the sum of the volumes of the pieces of the second kind. -/
theorem simplicialVolume_eq_finsum_volume {N : Set M}
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ)
    (hfin : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}.Finite)
    (hP : ∀ P ∈ {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      CompactSpace ↥P ∧ IsTopologicalManifold 3 ↥P ∧
        Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥P)ᶜ))
    (hnorm : smallBoundaryVolume μ = ENNReal.ofReal (simplicialVolume μ))
    (hadd : ∀ ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
        ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set M))ᶜ,
      smallBoundaryVolume μ = ∑' P, smallBoundaryVolume (ν P))
    (hpiece : ∀ P ∈ {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ∀ ν : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥P)ᶜ,
        smallBoundaryVolume ν = ENNReal.ofReal (simplicialVolume ν))
    (hkind : ∀ x ∈ N, Nonempty (SeifertFibration ↥(connectedComponentIn N x)) ∨
      ∃ S : Hyperbolic.CompleteStructure
        ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ, S.volume ≠ ⊤) :
    simplicialVolume μ = 1 / Hyperbolic.v3 *
      ∑ᶠ P ∈ {P : Set M | (∃ x ∈ N, P = connectedComponentIn N x) ∧
          ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥P)ᶜ, S.volume ≠ ⊤},
        (Hyperbolic.volume ↥(TopManifold.boundary 3 ↥P)ᶜ).toReal := by
  classical
  set Ps := {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}
  let ν : ∀ P : Ps, ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) ↥(P : Set M))ᶜ :=
    fun P => (hP P P.2).2.2.some
  -- what each piece contributes
  have hterm : ∀ P : Ps, simplicialVolume (ν P) = 1 / Hyperbolic.v3 *
      (if ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥(P : Set M))ᶜ,
          S.volume ≠ ⊤
        then (Hyperbolic.volume ↥(TopManifold.boundary 3 ↥(P : Set M))ᶜ).toReal else 0) := by
    rintro ⟨P, hPm⟩
    obtain ⟨x, hx, rfl⟩ := id hPm
    obtain ⟨hc, hm, -⟩ := hP _ hPm
    have : ConnectedSpace ↥(connectedComponentIn N x) :=
      isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
    split_ifs with hS
    · rw [toReal_hyperbolicVolume_eq_v3_mul hm (ν ⟨_, hPm⟩) hS, one_div,
        inv_mul_cancel_left₀ v3_pos.ne']
    · obtain ⟨F⟩ := (hkind x hx).resolve_right hS
      rw [(simplicialVolume_eq_zero_of_seifertFibration_proved F (ν ⟨_, hPm⟩)).2.2, mul_zero]
  have : Fintype Ps := hfin.fintype
  have hnn : ∀ P : Ps, 0 ≤ simplicialVolume (ν P) := fun P => by
    rw [hterm P]
    have := v3_pos
    split_ifs <;> positivity
  have hμ : 0 ≤ simplicialVolume μ := Real.sInf_nonneg <| by
    rintro r ⟨c, -, -, rfl⟩
    exact gromovNorm_nonneg _
  have key : simplicialVolume μ = ∑ P : Ps, simplicialVolume (ν P) := by
    refine (ENNReal.ofReal_eq_ofReal_iff hμ (Finset.sum_nonneg fun P _ => hnn P)).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun P _ => hnn P, ← hnorm, hadd ν, tsum_fintype]
    exact Finset.sum_congr rfl fun P _ => hpiece P P.2 (ν P)
  rw [key, Finset.sum_congr rfl fun P _ => hterm P, ← Finset.mul_sum]
  congr 1
  rw [finsum_mem_eq_finite_toFinset_sum _ (hfin.subset fun P hp => hp.1), ← Finset.sum_filter]
  refine Finset.sum_bij (fun (P : Ps) _ => (P : Set M)) (fun P hp => ?_)
    (fun P _ Q _ h => Subtype.ext h) (fun P hp => ?_) fun P _ => rfl
  · exact (Set.Finite.mem_toFinset _).2 ⟨P.2, (Finset.mem_filter.1 hp).2⟩
  · obtain ⟨hp1, hp2⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact ⟨⟨P, hp1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp2⟩, rfl⟩

end Manifold3.GromovThurston
