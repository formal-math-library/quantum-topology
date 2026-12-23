import Canon.Other.Proofs.Manifold.FirstHomology
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# First homology from a simply connected covering

When the deck group of a simply connected covering is commutative it is the first homology of
the base.
-/

noncomputable section

namespace Canon

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- The first homology of the base of a simply connected regular covering with commutative deck
group is that group. -/
def firstHomologyEquivDeck [CommGroup G] [MulAction G E] [SimplyConnectedSpace E] {p : E → X}
    (hp : IsQuotientCoveringMap p G) {x : X} (e : p ⁻¹' {x}) :
    AbelianizedFundamentalGroup X x ≃+ Additive G :=
  MulEquiv.toAdditive <| (((hp.fundamentalGroupEquiv e).trans MulOpposite.opMulEquiv.symm
    ).abelianizationCongr).trans Abelianization.equivOfComm.symm

/-- The first homology of the circle is infinite cyclic. -/
theorem nonempty_firstHomology_circle_addEquiv_int (z : Circle) :
    Nonempty (AbelianizedFundamentalGroup Circle z ≃+ ℤ) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  let q := Circle.isAddQuotientCoveringMap_exp.toMultiplicative
  let g : ℤ →+ AddSubgroup.zmultiples (2 * Real.pi) :=
    zmultiplesHom _ ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun k hk => ?_, fun ⟨r, hr⟩ => ?_⟩
    · have := congrArg Subtype.val hk
      simp [g, Real.pi_ne_zero] at this
      exact this
    · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hr
      exact ⟨k, Subtype.ext (by simp [g])⟩
  exact ⟨(firstHomologyEquivDeck q (x := z) ⟨a, ha⟩).trans
    ((AddEquiv.additiveMultiplicative _).trans (AddEquiv.ofBijective g hg).symm)⟩

/-- The projection of `X × Y` to `X` induces an isomorphism of first homology when `Y` is simply
connected. -/
theorem nonempty_firstHomology_prod_addEquiv {Y : Type*} [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (x : X) (y : Y) :
    Nonempty (AbelianizedFundamentalGroup (X × Y) (x, y) ≃+ AbelianizedFundamentalGroup X x) := by
  have hb : Function.Bijective
      (FundamentalGroup.map (ContinuousMap.fst : C(X × Y, X)) (x, y)) := by
    constructor
    · intro γ δ h
      show @Eq (Path.Homotopic.Quotient (x, y) (x, y)) γ δ
      rw [← Path.Homotopic.prod_projLeft_projRight γ, ← Path.Homotopic.prod_projLeft_projRight δ]
      exact congrArg₂ Path.Homotopic.prod h (Subsingleton.elim _ _)
    · intro α
      exact ⟨Path.Homotopic.prod α (Path.Homotopic.Quotient.refl y),
        Path.Homotopic.projLeft_prod _ _⟩
  exact ⟨MulEquiv.toAdditive (MulEquiv.ofBijective _ hb).abelianizationCongr⟩

end Canon

end
