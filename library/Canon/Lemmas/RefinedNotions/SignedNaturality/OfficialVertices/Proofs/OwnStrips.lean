/-
Signed counts of strips as morphisms of the signed complexes of vertices.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.ReadComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.StripNumbers

/-!
# Strips of a vertex as morphisms

The signed count of the strips of a family that leads from the path of a vertex to another one is,
for a system of orientations with the absolute signs, the morphism of the signed complexes that has
the absolute numbers of strips as its matrix.

## Main results

* `RefinedNotions.SignedNaturality.isMap_circleComplex`: matrices of maps of Floer groups.
* `RefinedNotions.SignedNaturality.exists_strips_comp_ownIso_of_isLowRegular`,
  `RefinedNotions.SignedNaturality.exists_strips_comp_ownIso`: signed counts of strips.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FarFloer.ContactIndependence (signedStripCount)
open FurtherProofs.FloerNaturality hiding circleComplex
open StatementNotions
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} {ε : n.diagram.Generator → ℤˣ}
  (hd : 0 < n.diagram.genus + 1 - 1) [Fact (1 ≤ (3 : ℝ≥0∞))] {W : C(n.diagram.Surface, Circle)}
  {j : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
    (FloerAnalysis.Isotopy.isDiagramFamily_lower _) (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
    (AnalyticBridge.pointed n.diagram hd).crosses (ownSurface n hd)}

/-- **The matrix of a map of Floer groups** is a map of the signed complexes, up to the signs of the
generators. -/
theorem isMap_circleComplex {hd' : 0 < n'.diagram.genus + 1 - 1}
    {W' : C(n'.diagram.Surface, Circle)} {ε' : n'.diagram.Generator → ℤˣ}
    {j' : CirclePath (E := AnalyticBridge.pointed n'.diagram hd') (spinTuples s n'.diagram)
      (FloerAnalysis.Isotopy.isDiagramFamily_lower _)
      (FloerAnalysis.Isotopy.isDiagramFamily_upper _)
      (AnalyticBridge.pointed n'.diagram hd').crosses (ownSurface n' hd')}
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
    (hj : (AnalyticBridge.data n.diagram hd).IsPath j.2.1)
    (hlow : IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 (n.diagram.spinGenerators s)
      j.2.1) (hj' : (AnalyticBridge.data n'.diagram hd').IsPath j'.2.1)
    (hlow' : IsLowRegular (D := AnalyticBridge.pointed n'.diagram hd') 3
      (n'.diagram.spinGenerators s) j'.2.1)
    {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ℤ}
    {e : n.diagram.integralHomology o j.2.1 .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' j'.2.1 .hat (n'.diagram.spinGenerators s)}
    (he : InducesOnHomology (levelMap c Flavour.hat.levels) e)
    {f : (n.diagram.spinGenerators s →₀ ℤ) →ₗ[ℤ] (n'.diagram.spinGenerators s →₀ ℤ)}
    (hc : ∀ x y, c x y 0 = ε x.1 * ε' y.1 * f (Finsupp.single x 1) y) :
    (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) j).IsMap
      (circleComplex (E := AnalyticBridge.pointed n'.diagram hd') W' (0 : Fin 1) j') f := by
  have := finite_spinGenerators (n := n') hd'
  exact ((h.isCarriedBy_circleComplex hd hj hlow).symm (κ := fun x => x) (fun _ => rfl)
    fun _ => rfl).isMap_of ((h'.isCarriedBy_circleComplex hd' hj' hlow').symm (κ := fun x => x)
      (fun _ => rfl) fun _ => rfl) (fun x y => (hatChains_levelMap c x y).trans (hc x y))
        (fun _ v _ => ⟨v, rfl⟩) (isMap_of_inducesOnHomology he)

/-- **Signed counts of strips** from a path with regular discs to that of a vertex are morphisms of
the signed complexes. -/
theorem exists_strips_comp_ownIso_of_isLowRegular
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (hj : (AnalyticBridge.data n.diagram hd).IsPath j.2.1)
    (hlow : IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 (n.diagram.spinGenerators s)
      j.2.1)
    {e : n.diagram.integralHomology o j.2.1 .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s)}
    (he : IsSignedStripCount o j.2.1 n.path e) :
    ∃ (N : ℝ → n.diagram.StructurePath) (T : ℝ),
      (∀ S, IsLowRegular (D := AnalyticBridge.pointed n.diagram hd) 3 S j.2.1 →
        IsLowRegularJoining (AnalyticBridge.data n.diagram hd) 3 S N j.2.1 n.path T) ∧
      ∃ hf : (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) j).IsMap
          (ownComplex hd W) (matrixMap fun x y : n.diagram.spinGenerators s =>
            strips (a := n.diagram.lower) (b := n.diagram.upper) (classTwist W {n.diagram.lower}) N
              n.diagram.basepoint x.1 y.1),
        SignedGroup.map e.toAddMonoidHom ≫ (ownIso hd h).hom =
          (circleIso hd h hj hlow).hom ≫ ClassComplex.hom _ hf := by
  obtain ⟨T, K, hK, hreg, he⟩ := he
  obtain ⟨N, hN, hc⟩ :=
    h.exists_isLowRegularJoining_of_isLowRegular hd hj hlow n.mem_generic hK hreg
  have := finite_spinGenerators (n := n) hd
  have hm := fun x y => (matrixMap_single_apply (fun x y : n.diagram.spinGenerators s => strips
    (a := n.diagram.lower) (b := n.diagram.upper) (classTwist W {n.diagram.lower}) N
      n.diagram.basepoint x.1 y.1) x 1 y).trans (one_mul _)
  have hf := isMap_circleComplex (n' := n) (hd' := hd) (j' := ownPath n hd)
    (c := fun x y => signedStripCount n.diagram.basepoint o j.2.1 K T x.1 y.1) hd h h hj hlow
      n.mem_generic.1 (Placement.isLowRegular_of_mem_genericPaths hd n.mem_generic _) he
      fun x y => (hc x y).trans (congrArg₂ (· * ·) (Units.val_mul _ _) (hm x y).symm)
  refine ⟨N, _, hN, hf, map_comp_circleIso (n' := n) (hd' := hd) (j' := ownPath n hd)
    (c := fun x y => signedStripCount n.diagram.basepoint o j.2.1 K T x.1 y.1) hd h h
      he hf 1 fun x y => (hm x y).trans ?_⟩
  rw [hc x y, Units.val_mul, Units.val_one]
  linear_combination -strips (a := n.diagram.lower) (b := n.diagram.upper)
    (classTwist W {n.diagram.lower}) N n.diagram.basepoint x.1 y.1 *
      (Int.units_coe_mul_self (ε x.1) * ε y.1 * ε y.1 + Int.units_coe_mul_self (ε y.1))

/-- **Signed counts of strips** between vertices are morphisms of the signed complexes. -/
theorem exists_strips_comp_ownIso
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    {J : n.diagram.StructurePath} {hJ : J ∈ GenericPaths n.diagram}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup { n with path := J, mem_generic := hJ } o}
    (he : IsSignedStripCount o n.path J e.toLinearMap) :
    ∃ (N : ℝ → n.diagram.StructurePath) (T : ℝ),
      (∀ S, IsLowRegularJoining (AnalyticBridge.data n.diagram hd) 3 S N n.path J T) ∧
      ∃ hf : (ownComplex hd W).IsMap
          (ownComplex (n := { n with path := J, mem_generic := hJ }) hd W)
          (matrixMap fun x y : n.diagram.spinGenerators s => strips (a := n.diagram.lower)
            (b := n.diagram.upper) (classTwist W {n.diagram.lower}) N n.diagram.basepoint x.1 y.1),
        officialHom (n' := { n with path := J, mem_generic := hJ }) e ≫
            (ownIso (n := { n with path := J, mem_generic := hJ }) hd h).hom =
          (ownIso hd h).hom ≫ ClassComplex.hom _ hf :=
  have hlow := Placement.isLowRegular_of_mem_genericPaths hd n.mem_generic
  let ⟨N, T, hN, hf, H⟩ := exists_strips_comp_ownIso_of_isLowRegular hd
    (n := { n with path := J, mem_generic := hJ }) (j := ownPath n hd) h n.mem_generic.1 (hlow _) he
  ⟨N, T, fun S => hN S (hlow S), hf, H⟩

end RefinedNotions.SignedNaturality
