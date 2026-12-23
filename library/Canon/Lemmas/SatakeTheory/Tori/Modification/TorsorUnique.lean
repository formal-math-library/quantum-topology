import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.SatakeTheory.Tori.Modification.LineUnique

/-!
# Modifications of torsors of the multiplicative group at a moving point

Over a reduced base a torsor of the multiplicative group on a family of curves is determined by
its restriction off the graph of a point and the degree of its line.

## Main results

* `SatakeTheory.Tori.exists_mapOver_of_degree`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Autoduality
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands.ClassifyingStack

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X S U : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [IsReduced S.left] (z : S ⟶ X) {j : U ⟶ X ⊗ S}
  [IsOpenImmersion j.left]

/-- **Torsors with one restriction off the graph and lines of one degree are isomorphic**, by an
isomorphism that extends the identity of the restrictions. -/
theorem exists_mapOver_of_degree
    (hj : Set.range j.left.base = (Set.range (lift z (𝟙 S)).left.base)ᶜ)
    {P Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)}
    {N : SchemeTorsor (multiplicativeGroup k) U} (m : MapOver j N P) (m' : MapOver j N Q) {d : ℤ}
    (dP : HasFibreDegree P.characterLine d) (dQ : HasFibreDegree Q.characterLine d) :
    ∃ t : MapOver (𝟙 (X ⊗ S)) P Q, m.hom ≫ t.hom = m'.hom := by
  have hI : (idealModule (lift z (𝟙 S)).left).IsInvertible :=
    DetCohomology.isInvertible_idealModule_section (lift_left_snd z)
  choose V l q hy hl hq h using exists_common_generator_of_degree z hj
    (isInvertible_characterLine P) (isInvertible_characterLine Q)
    (isGenerator_bundleComparison m) (isGenerator_bundleComparison m') dP dQ
  have hV : IsOpenCover V := top_le_iff.1 fun y _ => Opens.mem_iSup.2 ⟨y, hy y⟩
  have hid : ∀ (W : (X ⊗ S).left.Opens) (r : Γ((X ⊗ S).left, W)),
      (𝟙 (X ⊗ S) : X ⊗ S ⟶ X ⊗ S).left.appLE W (_ ⁻¹ᵁ W) le_rfl r = r := fun W r => by
    rw [← Scheme.Hom.app_eq_appLE]
    rfl
  have hres : ∀ (y) {W : (X ⊗ S).left.Opens} (hW : W ≤ V y),
      pushApp j.left (bundleComparison m (FDComod.character k (1 : ℤ))) W
          (P.characterLine.res hW (l y)) =
        pushApp j.left (bundleComparison m' (FDComod.character k (1 : ℤ))) W
          (Q.characterLine.res hW (q y)) := fun y W hW => by
    rw [← res_app_pushforward, ← res_app_pushforward, h]
  obtain ⟨t, ht, -⟩ := existsUnique_pullLine (P := Q) (Q := P) (f := 𝟙 (X ⊗ S)) hV hq l hl
    fun y y' W hW hW' r hr => (smul_eq_of_smul_eq hj hI (isGenerator_bundleComparison m')
      ((hl y).res hW) ((hq y).res hW) (hres y hW) (hres y' hW') hr).trans
      (congrArg (· • _) (hid W r).symm)
  refine ⟨t, congrArg MapOver.hom (mapOver_ext_pullLine (m := m.compOver t (Category.comp_id j))
    (m' := m') hV hq fun y => ?_)⟩
  refine (pullLine_compOver m t (Category.comp_id j) (V := (𝟙 (X ⊗ S) : _ ⟶ X ⊗ S).left ⁻¹ᵁ V y)
    le_rfl le_rfl le_rfl (q y)).trans ((congrArg (pullLine m le_rfl) (ht y)).trans ?_)
  exact congrArg (N.characterLine.res le_rfl) (h y)

end SatakeTheory.Tori

end
