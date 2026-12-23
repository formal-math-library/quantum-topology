import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CoprimeCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyTorsorCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapPuncture

/-!
# The source of the family of pairs where its roots differ

Over parameters of the line where the root is invertible the graphs with a second lattice are off
the torsor or in the coprime part, and a point of the coprime part with graph off the torsor has
its first lattice off the points of loops.

## Main results

* `LanglandsSatake.mem_torsorFreeOpen_or_mem_range_coprimeTorsorMap`
* `LanglandsSatake.pointImage_mem_loopFreeOpen_of_coprimeTorsorMap`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands DerivedGeometry
  HopfAlgebra ClassicalLanglands.ProperComparison

open scoped Polynomial

open Polynomial (X)

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- There is a map from the spectrum of the field to the point. -/
theorem nonempty_baseOver_hom_point {k : Type u} [Field k] :
    Nonempty (baseOver k k ⟶ (point (k := k)).obj) := by
  rw [show (point (k := k)).obj = Over.mk (𝟙 (Spec (CommRingCat.of k))) from rfl]
  exact ⟨Over.mkIdTerminal.from _⟩

/-- The image of a point under maps, computed on the closed point of the spectrum of the field. -/
theorem left_comp_apply_closedPoint {k : Type u} [Field k] {A B C : SmoothVariety k}
    (f : baseOver k k ⟶ (point (k := k)).obj) (x : point (k := k) ⟶ A) (g : A ⟶ B) (h : B ⟶ C) :
    ((f ≫ x.hom) ≫ g.hom ≫ h.hom).left (IsLocalRing.closedPoint k) =
      toSchemeHom h (pointImage (x ≫ g)) := by
  simp only [Over.comp_left]
  exact congrArg (fun y => h.hom.left (g.hom.left (x.hom.left y))) (Subsingleton.elim _ _)

/-- The image of a point under three maps. -/
private theorem left_comp_comp_apply_closedPoint {k : Type u} [Field k] {A B C D : SmoothVariety k}
    (f : baseOver k k ⟶ (point (k := k)).obj) (x : point (k := k) ⟶ A) (g : A ⟶ B) (g' : B ⟶ C)
    (h : C ⟶ D) :
    ((f ≫ x.hom) ≫ g.hom ≫ g'.hom ≫ h.hom).left (IsLocalRing.closedPoint k) =
      toSchemeHom h (pointImage (x ≫ g ≫ g')) := by
  rw [← left_comp_apply_closedPoint f, ObjectProperty.FullSubcategory.comp_hom,
    Category.assoc g.hom]

attribute [local instance] smooth_line smooth_coordinates

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N a : ℕ}
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R']
  (φ : k[X] →ₐ[k] R') (hs : IsUnit (φ X)) {r q : R'[X]}
  (hq : IsRootMultiplier N a (φ X) r q)

include hG F in
/-- **Where the roots differ the graphs are off the torsor or in the coprime part.** -/
theorem mem_torsorFreeOpen_or_mem_range_coprimeTorsorMap
    (o : (familyGraphs (R := R') ρ a (N + a)).obj.left) :
    toSchemeHom (familyChange φ (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a))) o ∈
        toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
          (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a ∨
      o ∈ Set.range (toSchemeHom (coprimeTorsorMap ρ φ X hs hq)) := by
  refine or_iff_not_imp_left.2 fun hD => ?_
  refine preimage_familyTorsor_subset_range_coprimeTorsor ρ φ hs hq hG P
    (familyTorsor_inter_closedPoints hG ρ F a) ?_
  have e : parameterChange φ (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ≫
      prod.map prod.fst (𝟙 _) =
        (prod.map prod.fst (baseMap k φ) :
          (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶ _) := by
    rw [parameterChange, prod.map_map, Category.id_comp, Category.comp_id]
  change (prod.map prod.fst (baseMap k φ) :
    (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶ _).left o ∈
      (familyTorsor ρ a (N + a) N (X : k[X]) :
        Set (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left)
  rw [← e]
  exact not_not.1 hD

include hG F in
/-- **A point of the coprime part with graph off the torsor is off the points of loops.** -/
theorem pointImage_mem_loopFreeOpen_of_coprimeTorsorMap
    (x : point (k := k) ⟶ prodVariety (prodVariety (prodVariety (ambientVariety ρ N)
      (jetVariety k H a)) (ambientVariety ρ a)) (parameterVariety k R'))
    (hx : pointImage (x ≫ coprimeTorsorMap ρ φ X hs hq ≫ familyChange φ _) ∈
      toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
        (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a) :
    pointImage (x ≫ prodVarietyFst _ _ ≫ forgetJets ρ N a) ∈
      toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a)) ⁻¹ᵁ
        loopFreeOpen ρ N := by
  obtain ⟨f₀⟩ := nonempty_baseOver_hom_point (k := k)
  let z : baseOver k k ⟶ ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯
      ρ.latticeAmbient a k) ⨯ baseOver k R' :=
    f₀ ≫ x.hom
  let u : baseOver k k ⟶ ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) :=
    z ≫ prod.fst ≫ prod.fst
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_point (k := k) (A := k) (x := 𝟙 _) (Category.id_comp _)
    (z ≫ prod.snd : baseOver k k ⟶ baseOver k R')
  rw [Category.id_comp] at hψ
  have hz₂ : z ≫ prod.snd = baseMap k ψ := Over.OverMorphism.ext hψ
  have e : z ≫ coprimeTorsor ρ rfl hs hq ≫ parameterChange φ _ ≫ prod.map prod.fst (𝟙 _) =
      u ≫ rootSlice ρ hs hq ψ ≫ rationalSlice (ψ.comp φ) _ := by
    have hu : prod.lift u (z ≫ prod.snd) = u ≫ rationalSlice ψ _ := by
      rw [comp_rationalSlice, hz₂]
    have hm : z ≫ prod.map prod.fst (𝟙 _) = prod.lift u (z ≫ prod.snd) := by
      refine Limits.prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.map_fst, prod.lift_fst]
      · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
    have hc : coprimeTorsor ρ rfl hs hq ≫ prod.map prod.fst (𝟙 _) =
        prod.map prod.fst (𝟙 _) ≫ rootGraph ρ (rfl : N + a = N + a) hs hq := by
      rw [coprimeTorsor, insertFactor_map_fst (R := R') _ _ (rootGraph_snd ρ rfl hs hq)]
    have hp : parameterChange φ (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ≫
        prod.map prod.fst (𝟙 _) = prod.map prod.fst (𝟙 _) ≫ parameterChange φ _ := by
      refine Limits.prod.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, prod.map_fst, parameterChange_fst,
          parameterChange_fst_assoc, prod.map_fst]
      · rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, parameterChange_snd,
          parameterChange_snd, prod.map_snd_assoc, Category.id_comp]
    have hr := rationalSlice_comp_parameterChange φ ψ (graphAmbient ρ a (N + a))
    rw [hp, reassoc_of% hc, reassoc_of% hm, hu, Category.assoc,
      reassoc_of% rationalSlice_comp_eq ψ _ (rootGraph_snd ρ rfl hs hq), hr]
    rfl
  by_contra hoff
  have e₁ := left_comp_comp_apply_closedPoint f₀ x (coprimeTorsorMap ρ φ X hs hq) (familyChange φ _)
    (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a) (parameterVariety k k[X]))
  have e₂ := left_comp_comp_apply_closedPoint f₀ x (prodVarietyFst _ _) (forgetJets ρ N a)
    (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a))
  refine hx ?_
  have eu : z ≫ prod.fst ≫ prod.map prod.fst (𝟙 (ρ.latticeAmbient a k)) ≫ prod.fst =
      u ≫ prod.fst := by
    rw [prod.map_fst]
    simp only [u, Category.assoc]
  have hu : (u ≫ prod.fst).left (IsLocalRing.closedPoint k) ∈
      closure (ρ.levelPoints N Set.univ) := by_contra fun h => hoff (by
    refine (e₂ ▸ ?_ : toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a))
      (pointImage (x ≫ prodVarietyFst _ _ ≫ forgetJets ρ N a)) ∈ loopFreeOpen ρ N)
    change (z ≫ prod.fst ≫ prod.map prod.fst (𝟙 (ρ.latticeAmbient a k)) ≫ prod.fst).left
      (IsLocalRing.closedPoint k) ∈ (loopFreeOpen ρ N : Set (ρ.latticeAmbient N k).left)
    rw [eu]
    exact h)
  have hmem : (rootSlice ρ hs hq ψ).left (u.left (IsLocalRing.closedPoint k)) ∈
      (rationalSlice (ψ.comp φ) (graphAmbient ρ a (N + a))).left ⁻¹'
        (familyTorsor ρ a (N + a) N (X : k[X]) : Set _) := by
    rw [preimage_familyTorsor_root ρ hs hq ψ (ψ.comp φ) rfl hG P
      (familyTorsor_inter_closedPoints hG ρ F a)]
    refine ⟨_, closure_mono (fun v hv => ?_) hu, rfl⟩
    obtain ⟨g, hg, rfl⟩ := hv
    exact ⟨g, hg.1, rfl⟩
  have he := congrArg (fun f : baseOver k k ⟶ _ => f.left (IsLocalRing.closedPoint k)) e
  rw [← e₁]
  change (z ≫ coprimeTorsor ρ rfl hs hq ≫ parameterChange φ _ ≫ prod.map prod.fst (𝟙 _)).left
    (IsLocalRing.closedPoint k) ∈ (familyTorsor ρ a (N + a) N (X : k[X]) :
      Set (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left)
  exact he ▸ hmem

end SatakePackage.LanglandsSatake

end
