/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedSetup
import Canon.Manifold3.SeifertInvariants.Proofs.BaseBasisPunctured
import Canon.Manifold3.SeifertInvariants.Proofs.DiscPart
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Keeps
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.OfDiscPart
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.OfSection

/-!
# A marked presentation from the bases of the base less points

Seifert invariants give a marked presentation once the base less the centres of any chart has a
basis with the lassos in place in which the generators of the surface keep the direction of the
fibres as they keep the orientation. An orientable base has such bases.

## Main results

* `NormalSurfaces.SeifertClass.HasSignedBases`: the bases.
* `NormalSurfaces.SeifertClass.hasSignedBases_of_isOfType`: the orientable base.
* `NormalSurfaces.SeifertClass.exists_twistedFree_of_chart`,
  `NormalSurfaces.SeifertClass.exists_twistedFree_of_hasSignedBases`: the group over the base
  less the centres.
* `NormalSurfaces.SeifertClass.exists_markedPresentation_of_hasSignedBases`: the presentation.
-/

open Set Topology Manifold3 FundamentalGroup
open Canon.AxisPunctures (base lasso)
open scoped Manifold

universe u

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}

/-- In every chart with a connected outside the base less the centres has a basis with the
lassos in place in which the generators of the surface keep the direction of the fibres of every
section exactly when they keep the orientation. -/
def HasSignedBases (S : SeifertFibration M) (ε : Bool) (g : ℕ) : Prop :=
  ∀ (r : ℕ) (J : ℂ → Quotient S.fibres) (hJ : IsOpenEmbedding J),
    IsPathConnected (outerPart J r) →
    ∃ ψ : FundamentalGroup ↥(centresCompl J r)
        (centresMap hJ.continuous hJ.injective r (base (r + 1))) ≃* FreeGroup (Gen ε g r),
      (∀ i : Fin r, ψ (FundamentalGroup.map (centresMap hJ.continuous hJ.injective r) _
        (lasso (r + 1) i.castSucc)) = FreeGroup.of (cone i)) ∧
      ψ (FundamentalGroup.map (centresMap hJ.continuous hJ.injective r) _
          (lasso (r + 1) (Fin.last r))) =
        surfaceWord ε g r * (baseWord ε g r)⁻¹ * (surfaceWord ε g r)⁻¹ ∧
      ∀ (s : Quotient S.fibres → M) (T : Set (ℂ × Circle → M))
        (hs : IsRoundSection S T (centresCompl J r) s) (x₀ : directions S T (centresCompl J r) s)
        (hx₀ : centresMap hJ.continuous hJ.injective r (base (r + 1)) = directionMap x₀)
        (p : Fin g × cond ε Bool Unit),
        KeepsDirection hs x₀
            (mapOfEq (ContinuousMap.id _) hx₀ (ψ.symm (FreeGroup.of (Sum.inr p)))) ↔
          baseSign (Sum.inr p : Gen ε g r) = 1

/-- **An orientable base has signed bases.** -/
theorem hasSignedBases_of_isOfType (o : Manifold.Orientation (𝓡 3) M) {g : ℕ}
    (hT : Surface.IsOfType (Quotient S.fibres) g 0 0) : HasSignedBases S true g := by
  intro r J hJ hout
  have := S.t2Space
  have := S.t2Space_fibreSpace
  obtain ⟨ψ, h₁, h₂⟩ := exists_basis_centresCompl_orientable (r := r) hT hJ hout
  exact ⟨ψ, h₁, h₂, fun s T hs x₀ hx₀ p =>
    iff_of_true (keepsDirection_of_isOfType o hs hT _) (by simp [baseSign])⟩

/-- **The group over a punctured base in a given chart**: if the chart has the centres of
positive tubes at `0, …, r` and the section has indices there, the loops of the cones and the
fibre generate the group over the base less the centres as twisted free. -/
theorem exists_twistedFree_of_chart {ε : Bool} {g r : ℕ} (hB : HasSignedBases S ε g)
    {W : Fin (r + 1) → S.FibredTube} {β : Fin (r + 1) → ℤ} {J : ℂ → Quotient S.fibres}
    {F : Set (Quotient S.fibres)} {s : Quotient S.fibres → M} (hpos : ∀ k, (W k).IsPositive o)
    (hJ : IsOpenEmbedding J) (hJW : ∀ k : Fin (r + 1), J ((k : ℕ) : ℂ) = S.fibreMk (W k).centre)
    (hF : F = range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ)) (hreg : Fᶜ ⊆ S.regularPart)
    (hs : S.IsSectionOn univ F s)
    (hidx : ∀ k : Fin (r + 1), S.HasIndex o s (J ((k : ℕ) : ℂ)) (β k))
    (hpc : PathConnectedSpace ↥(S.fibreMk ⁻¹' Fᶜ)) (hout : IsPathConnected (outerPart J r)) :
    ∃ (D : DiscPart o S J s (fun k => (W k).α) β)
      (hsub : discSpace S J (r + 1) ⊆
        S.fibreMk ⁻¹' (range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ))ᶜ)
      (x : Option (Gen ε g r) → FundamentalGroup _
        (ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1))))),
      IsTwistedFree x ∧
      x none = FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass ∧
      (∀ i : Fin r, x (some (cone i)) =
        FundamentalGroup.map (ContinuousMap.inclusion hsub) _ (coneLoop D.sectionMap i.castSucc)) ∧
      FundamentalGroup.map (ContinuousMap.inclusion hsub) _
          (coneLoop D.sectionMap (Fin.last r)) =
        FreeGroup.lift x (liftWord (surfaceWord ε g r)) *
          (FreeGroup.lift x (liftWord (baseWord ε g r)))⁻¹ *
          (FreeGroup.lift x (liftWord (surfaceWord ε g r)))⁻¹ := by
  have := S.t2Space
  have := S.t2Space_fibreSpace
  have hJR : Canon.AxisPunctures.complement (r + 1) ⊆ J ⁻¹' Fᶜ := fun z hz hzF => by
    obtain ⟨k, hk⟩ := hF.subset hzF
    exact hz k (hJ.injective hk).symm
  obtain ⟨D⟩ := exists_discPart (o := o) hJ ((image_subset_iff.2 hJR).trans hreg) hs hF.subset W
    hpos (fun k => (hJW k).symm) hidx
  subst hF
  obtain ⟨ψ, hcone, hlast, hsign⟩ := hB r J hJ hout
  obtain ⟨T, hT⟩ := exists_isRoundSection (R := centresCompl J r) (S := S) (s := s)
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
    (finite_range _).isClosed.isOpen_compl hreg
    (hs.continuousOn.mono fun b hb => ⟨mem_univ _, hb⟩)
    fun b hb => hs.fibreMk_eq b ⟨mem_univ _, hb⟩
  obtain ⟨x₀, hx⟩ := hT.exists_pair (centresMap hJ.continuous hJ.injective r (base (r + 1))).2
  have hx₀ : centresMap hJ.continuous hJ.injective r (base (r + 1)) = directionMap x₀ :=
    Subtype.ext hx.symm
  have : PathConnectedSpace ↥(bundleOver S (centresCompl J r)) := hpc
  -- the basis at the base point of the direction
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : FundamentalGroup ↥(centresCompl J r) (directionMap x₀) ≃*
      FreeGroup (Gen ε g r),
      (∀ a, ψ' (mapOfEq (centresMap hJ.continuous hJ.injective r) hx₀ a) =
          ψ (FundamentalGroup.map (centresMap hJ.continuous hJ.injective r) _ a)) ∧
      ∀ w, ψ'.symm w = mapOfEq (ContinuousMap.id _) hx₀ (ψ.symm w) := by
    generalize directionMap x₀ = b at hx₀
    subst hx₀
    refine ⟨ψ, fun a => by rw [mapOfEq_rfl], fun w => ?_⟩
    exact ((mapOfEq_rfl (ContinuousMap.id _) _).trans (map_id_apply _ _)).symm
  have hsub : discSpace S J (r + 1) ⊆
      S.fibreMk ⁻¹' (range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ))ᶜ := by
    rintro y ⟨z, hz, hzy⟩ ⟨k, hk⟩
    exact hz k (hJ.injective (hk.trans hzy.symm)).symm
  have hkeep : ∀ a, KeepsDirection hT x₀ (ψ'.symm (FreeGroup.of a)) ↔ baseSign a = 1 := fun a => by
    rcases a with i | p
    · have e : ψ'.symm (FreeGroup.of (cone i)) =
          mapOfEq (centresMap hJ.continuous hJ.injective r) hx₀ (lasso (r + 1) i.castSucc) :=
        ψ'.symm_apply_eq.2 ((hψ'.1 _).trans (hcone i)).symm
      refine iff_of_true ?_ (by simp [baseSign])
      show KeepsDirection hT x₀ (ψ'.symm (FreeGroup.of (cone i)))
      rw [e]
      exact keepsDirection_mapOfEq o hT hJ _ (fun z => rfl) hx₀ _
    · rw [hψ'.2]
      exact hsign s T hT x₀ hx₀ p
  obtain ⟨y, hy, hy₀, hy₁, hy₂⟩ := D.exists_twistedFree_of_section hT
    (centresMap hJ.continuous hJ.injective r) (fun z => rfl) x₀ hx₀ ψ'
    (fun i => (hψ'.1 _).trans (hcone i)) ((hψ'.1 _).trans hlast) hkeep hsub
  exact ⟨D, hsub, y, hy, hy₀, hy₁, hy₂⟩

/-- **The group over the punctured base from signed bases**: in the part over a disc round all
centres, with tubes that are positive for the reversed orientation, the loops of the cones and the
fibre generate it as twisted free. -/
theorem exists_twistedFree_of_hasSignedBases [CompactSpace M] [ConnectedSpace M]
    {I : SeifertSymbol} (h : S.HasInvariants o I)
    (hB : HasSignedBases S I.orientableBase I.genus) :
    ∃ (r : ℕ) (α : Fin (r + 1) → ℕ) (β : Fin (r + 1) → ℤ) (J : ℂ → Quotient S.fibres)
      (s : Quotient S.fibres → M) (D : DiscPart (-o) S J s α β) (_ : IsOpenEmbedding J)
      (_ : PathConnectedSpace
        ↥(S.fibreMk ⁻¹' (range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ))ᶜ))
      (hsub : discSpace S J (r + 1) ⊆
        S.fibreMk ⁻¹' (range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ))ᶜ)
      (x : Option (Gen I.orientableBase I.genus r) → FundamentalGroup _
        (ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1))))),
      α (Fin.last r) = 1 ∧ (range fun k : Fin (r + 1) => J ((k : ℕ) : ℂ))ᶜ ⊆ S.regularPart ∧
      I.b = β (Fin.last r) ∧
      I.pairs = Finset.univ.val.map (fun i : Fin r => (α i.castSucc, β i.castSucc)) ∧
      IsTwistedFree x ∧
      x none = FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass ∧
      (∀ i : Fin r, x (some (cone i)) =
        FundamentalGroup.map (ContinuousMap.inclusion hsub) _ (coneLoop D.sectionMap i.castSucc)) ∧
      FundamentalGroup.map (ContinuousMap.inclusion hsub) _
          (coneLoop D.sectionMap (Fin.last r)) =
        FreeGroup.lift x (liftWord (surfaceWord I.orientableBase I.genus r)) *
          (FreeGroup.lift x (liftWord (baseWord I.orientableBase I.genus r)))⁻¹ *
          (FreeGroup.lift x (liftWord (surfaceWord I.orientableBase I.genus r)))⁻¹ := by
  obtain ⟨r, W, β, J, F, s, hpos, hα, hJ, hJW, hF, hreg, hs, hidx, hpc, hout, hb, hpairs⟩ :=
    exists_markedSetup h
  obtain ⟨D, hsub, y, hy, hy₀, hy₁, hy₂⟩ :=
    exists_twistedFree_of_chart hB hpos hJ hJW hF hreg hs hidx hpc hout
  subst hF
  exact ⟨r, _, β, J, s, D, hJ, hpc, hsub, y, hα, hreg, hb, hpairs, hy, hy₀, hy₁, hy₂⟩

/-- **A marked presentation from signed bases**, for the reversed orientation. -/
theorem exists_markedPresentation_of_hasSignedBases [CompactSpace M] [ConnectedSpace M]
    {I : SeifertSymbol} (h : S.HasInvariants o I)
    (hB : HasSignedBases S I.orientableBase I.genus) :
    ∃ (r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ),
      I.pairs = Finset.univ.val.map (fun i => (α i, β i)) ∧
        Nonempty (MarkedPresentation (-o) S I.orientableBase I.genus α β I.b) := by
  obtain ⟨r, α, β, J, s, D, hJ, hpc, hsub, x, hα, -, hb, hpairs, hx, hx₀, hx₁, hx₂⟩ :=
    exists_twistedFree_of_hasSignedBases h hB
  rw [hb]
  exact ⟨r, _, _, hpairs, D.exists_markedPresentation hJ.injective hα rfl hsub hx hx₀ hx₁ hx₂⟩

end NormalSurfaces.SeifertClass
