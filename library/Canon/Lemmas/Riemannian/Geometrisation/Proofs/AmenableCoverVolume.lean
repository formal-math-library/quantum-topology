/-
The simplicial volume vanishes for covers with amenable images and small multiplicity.
-/
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.SingularHomology.Bounded.Duality
import Canon.Lemmas.SingularHomology.Bounded.StraightVanishing
import Canon.Lemmas.SingularHomology.Bounded.Straightening
import Canon.Manifold3.GromovNorm.Proofs.SmallBoundary.Finite

/-!
# Amenable covers of 3-manifolds with toroidal boundary

Let a 3-manifold with toroidal boundary have a universal cover with fillings and invisible
three-cycles, as when it is aspherical.  If finitely many open sets with amenable images in the
fundamental group cover it, no four meeting and no three meeting on the boundary, its simplicial
volume is zero.

Route: Gromov's vanishing theorem, from straightening, the vanishing for straightened cocycles and
duality.

## Main results

* `Manifold3.simplicialVolume_eq_zero_of_amenable_cover`: the vanishing.
-/

noncomputable section

open Set Topology TopManifold SingularSubdivision Manifold3.SmallBoundary

universe u

namespace Manifold3

/-- **Gromov's vanishing theorem** in dimension three, relative to toroidal boundary: if the
universal cover has fillings and invisible three-cycles and an open cover has amenable images,
no four members meeting and no three on the boundary, the simplicial volume is zero. -/
theorem simplicialVolume_eq_zero_of_amenable_cover {M : Type u} [TopologicalSpace M]
    (hbd : HasToroidalBoundary M)
    {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {Γ : Type*} [Group Γ] [MulAction Γ E] {p : E → M} (hp : IsQuotientCoveringMap p Γ)
    (hE : HasFillings E) (h3 : CocyclesVanish E)
    {ι : Type*} [LinearOrder ι] [Fintype ι] (U : ι → Set M) (hU : ∀ a, IsOpen (U a))
    (hcover : ⋃ a, U a = univ)
    (hmean : ∀ a (u : ↥(U a)), HasInvariantMean
      ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(U a), M)) u).range)
    (h₄ : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅)
    (hA : ∀ a b c, b < a → c < b → U a ∩ U b ∩ U c ∩ TopManifold.boundary 3 M = ∅)
    (μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 M)ᶜ) :
    simplicialVolume μ = 0 := by
  have := hp.toContinuousConstSMul
  obtain ⟨k, ⟨e⟩⟩ := hbd
  let A : Set M := TopManifold.boundary 3 M
  let e₁ : C(↥A, Fin k × (Circle × Circle)) := ⟨e, e.continuous⟩
  let e₂ : C(Fin k × (Circle × Circle), ↥A) := ⟨e.symm, e.symm.continuous⟩
  have hid : e₂.comp e₁ = ContinuousMap.id ↥A := ContinuousMap.ext e.symm_apply_apply
  -- the tori double their cycles
  have hdouble : ∀ z : SChain ↥A 2, sbdry ↥A 1 z = 0 →
      ∃ u, sbdry ↥A 2 u = push (e₂.comp ((squareTori k).comp e₁)) 2 z - (2 : ℤ) • z := by
    intro z hz
    obtain ⟨u, hu⟩ := exists_sbdry_eq_push_squareTori_sub k (push e₁ 2 z)
      (by rw [← push_sbdry, hz, map_zero])
    refine ⟨push e₂ 3 u, ?_⟩
    rw [← push_sbdry, hu, map_sub, map_zsmul, ← push_comp, ← push_comp, ← push_comp, hid, push_id,
      ContinuousMap.comp_assoc]
  -- the tori have commutative fundamental groups
  have hcomm : ∀ (u : ↥A) (a b : FundamentalGroup ↥A u), a * b = b * a := fun u =>
    FundamentalGroup.mul_comm_of_leftInverse e₁ e₂ e.symm_apply_apply
      (FundamentalGroup.mul_comm_of_malcev
        (fun x y z : Fin k × (Circle × Circle) =>
          (if x.1 = y.1 then z.1 else x.1, x.2 * y.2⁻¹ * z.2))
        (by
          refine Continuous.prodMk ?_ (by fun_prop)
          exact (continuous_of_discreteTopology
            (f := fun q : Fin k × Fin k × Fin k => if q.1 = q.2.1 then q.2.2 else q.1)).comp
            (by fun_prop : Continuous fun t :
              (Fin k × (Circle × Circle)) × (Fin k × (Circle × Circle)) ×
                (Fin k × (Circle × Circle)) => (t.1.1, t.2.1.1, t.2.2.1)))
        (fun x y => Prod.ext (by dsimp only; split_ifs with h <;> simp [h]) (by simp))
        (fun y z => Prod.ext (if_pos rfl) (by simp)) (e₁ u))
  have hAmean : ∀ u : ↥A, HasInvariantMean
      ↥(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, M)) u).range :=
    fun u => @hasInvariantMean_of_commGroup _
      { Subgroup.toGroup _ with
        mul_comm := by
          rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
          exact Subtype.ext (by simp only [Subgroup.coe_mul, ← map_mul, hcomm u a b]) }
  have hvan : ∀ f : C(Splx (2 + 1), M) → ℝ, IsBoundedRel A f →
      (∀ σ, cobdry M (2 + 1) f σ = 0) → ∀ c : SChain M (2 + 1),
        (∀ τ ∈ (sbdry M 2 c).support, range τ ⊆ A) → Finsupp.linearCombination ℤ f c = 0 := by
    intro f hf hcyc c hc
    obtain ⟨C, hC⟩ := hf.exists_bound
    let q : C(E, M) := ⟨p, hp.isCoveringMap.continuous⟩
    obtain ⟨φ, hφC, hφ, hφinv, b, hb, hfφ⟩ := exists_vertex_cochain (G := Γ) q hE h3
      (fun g x h => hp.isCancelSMul.right_cancel' g 1 x (h.trans (one_smul Γ x).symm))
      (fun g x => hp.map_smul g)
      (fun σ => by
        obtain ⟨τ, hτ⟩ := hp.isCoveringMap.exists_stdSimplex_lift hp.surjective σ
        exact ⟨τ, ContinuousMap.ext hτ⟩)
      (fun τ τ' h => by
        obtain ⟨g, hg⟩ := hp.exists_smul_eq_of_stdSimplex_lifts (F := τ) (F' := τ')
          fun s => (DFunLike.congr_fun h s).symm
        exact ⟨g, ContinuousMap.ext hg⟩)
      hcyc hC
    refine linearCombination_eq_zero_of_straight hp hAmean _ hdouble U hU hcover hmean h₄ hA hf
      ⟨C, hφC⟩ hφinv (fun x => congrFun hφ x) hb (fun σ ρ hρ => ?_) c hc
    have h := hfφ ρ
    rw [show q.comp ρ = σ from ContinuousMap.ext hρ] at h
    linarith
  unfold simplicialVolume
  refine le_antisymm (Real.sInf_nonpos ?_) (Real.sInf_nonneg ?_) <;>
    rintro r ⟨c₀, hc₀, -, rfl⟩
  · exact (gromovNorm_changeCoeff_eq_zero hvan c₀ hc₀).le
  · exact (gromovNorm_changeCoeff_eq_zero hvan c₀ hc₀).ge

end Manifold3
