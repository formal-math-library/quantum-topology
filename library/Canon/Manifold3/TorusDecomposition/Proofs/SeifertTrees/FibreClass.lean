/-
The normal cyclic class of the fibres of a bordered Seifert piece.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.SlopeFibre

/-!
# The class of the fibres

At every point of a piece there is an orbit class; its conjugates are itself and its inverse, so
it generates a normal subgroup, and it has infinite order, as a fibre in the boundary has.  A
loop with a power among the powers of an orbit class is a fibre up to powers.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_isOrbitClass`
* `NormalSurfaces.TorusUniqueness.not_isOfFinOrder_of_isOrbitClass`
* `NormalSurfaces.TorusUniqueness.isFibreLike_of_zpow_eq_orbitClass`

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon FundamentalGroup

noncomputable section

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X] {S : Manifold3.SeifertFibration X}

/-- Every point has an orbit class. -/
theorem exists_isOrbitClass (S : Manifold3.SeifertFibration X) (x : X) :
    ∃ h : FundamentalGroup X x, TorusFamily.IsOrbitClass S h := by
  obtain ⟨K, hK⟩ := TorusFamily.exists_fibreModel S x
  exact ⟨_, K, hK, .inl rfl⟩

/-- Two orbit classes at one point are equal or inverse. -/
theorem eq_or_inv_of_isOrbitClass [T2Space X] [LocallyPathConnectedSpace X] {x : X}
    {h h' : FundamentalGroup X x} (hh : TorusFamily.IsOrbitClass S h)
    (hh' : TorusFamily.IsOrbitClass S h') : h' = h ∨ h' = h⁻¹ := by
  obtain ⟨K, hK, e⟩ := hh
  rcases hh'.eq_or_inv K hK with e' | e' <;> rcases e with e | e <;> simp [e, e']

variable (hX : IsToralPiece X)
include hX

/-- An orbit class has a power that a path carries to a power of a fibre in the boundary. -/
theorem exists_path_fibre_of_isOrbitClass {x : X} {h : FundamentalGroup X x}
    (hh : TorusFamily.IsOrbitClass S h) :
    ∃ (g : C(Circle, X)) (l : Path x (g 1)) (n : ℤ), n ≠ 0 ∧ Injective g ∧
      range g ∈ S.fibres.classes ∧ range g ⊆ Canon.manifoldBoundary 3 X ∧
        fundamentalGroupMulEquivOfPath l h = curveClass g ^ n := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨b, hb⟩ := hX.boundary_nonempty
  obtain ⟨g, hg, hfib, hmem⟩ := exists_fibre_component hX S hb
  have hgb : range g ⊆ Canon.manifoldBoundary 3 X :=
    range_subset_iff.2 fun z => connectedComponentIn_subset _ _ (hmem z)
  obtain ⟨k, hk, hd⟩ := TorusFamily.exists_zpow_isOrbitClass hg hfib
  rw [← SeifertClass.mapOfEq_rfl, ← curveClass_eq_mapOfEq] at hd
  let l : Path x (g 1) := PathConnectedSpace.somePath _ _
  rcases eq_or_inv_of_isOrbitClass hd (hh.mulEquivOfPath l) with e | e
  · exact ⟨g, l, k, hk, hg, hfib, hgb, e⟩
  · exact ⟨g, l, -k, neg_ne_zero.2 hk, hg, hfib, hgb, by rw [e, zpow_neg]⟩

/-- An orbit class has infinite order. -/
theorem not_isOfFinOrder_of_isOrbitClass {x : X} {h : FundamentalGroup X x}
    (hh : TorusFamily.IsOrbitClass S h) : ¬ IsOfFinOrder h := fun hf => by
  obtain ⟨g, l, n, hn, hg, hfib, hgb, e⟩ := exists_path_fibre_of_isOrbitClass hX hh
  obtain ⟨k, hk, hhk⟩ := isOfFinOrder_iff_zpow_eq_one.1 hf
  have h1 : curveClass g ^ (n * k) = 1 := by
    rw [zpow_mul, ← e, ← map_zpow, hhk]
    exact map_one _
  exact mul_ne_zero hn hk (curveClass_fibre_zpow_ne_one hX hg hfib hgb h1)

/-- A loop with a power that a path carries to a power of an orbit class is a fibre up to
powers. -/
theorem isFibreLike_of_zpow_eq_orbitClass {γ : C(Circle, X)} {x : X}
    {h : FundamentalGroup X x} (hh : TorusFamily.IsOrbitClass S h) (p : Path (γ 1) x) {m k : ℤ}
    (hm : m ≠ 0) (hk : k ≠ 0)
    (e : fundamentalGroupMulEquivOfPath p (curveClass γ ^ m) = h ^ k) : IsFibreLike S γ := by
  obtain ⟨g, l, n, hn, hg, hfib, hgb, el⟩ := exists_path_fibre_of_isOrbitClass hX hh
  refine .of_path hg hfib hgb (p.trans l) hm (mul_ne_zero hn hk) ?_
  rw [fundamentalGroupMulEquivOfPath_trans, e, map_zpow, el, ← zpow_mul]

end NormalSurfaces.TorusUniqueness

end
