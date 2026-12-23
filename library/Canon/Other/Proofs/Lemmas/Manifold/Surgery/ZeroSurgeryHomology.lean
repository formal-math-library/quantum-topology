import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CoreComplementHomology
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingTopology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Homotopy

/-!
# The second homology of zero surgery

Zero surgery on a knot in the 3-sphere has infinite cyclic second homology: the connecting map of
the filling takes it isomorphically to the classes of the meridian of the new solid torus.

## Main results

* `Canon.IsZeroSurgery.nonempty_singularHomology_two_equiv`
-/

noncomputable section

open Set Topology

namespace Canon

open SolidTorus

/-- The meridian circle of the torus, as a map. -/
def torusMeridian : C(Circle, Torus) := ⟨fun w => (1, w), by fun_prop⟩

/-- The longitude circle of the torus, as a map. -/
def torusLongitude : C(Circle, Torus) := ⟨fun z => (z, 1), by fun_prop⟩

/-- A null-homologous curve induces zero on first homology. -/
theorem reducedMap_one_eq_zero_of_isNullHomologousCurve {X : Type} [TopologicalSpace X]
    {γ : C(Circle, X)} (hγ : IsNullHomologousCurve γ) :
    (reducedMap γ 1 : ReducedHomology Circle 1 →+ ReducedHomology X 1) = 0 := by
  have : PathConnectedSpace Circle :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one)
  refine AddMonoidHom.ext fun u => (reducedHomologyEquiv X 0).injective ?_
  rw [reducedHomologyEquiv_naturality, AddMonoidHom.zero_apply, map_zero]
  obtain ⟨a, ha⟩ := (Hurewicz.hurewiczIso (1 : Circle)).toLinearEquiv.surjective
    (reducedHomologyEquiv Circle 0 u)
  rw [← ha]
  show singularHomologyMap 1 γ ((Hurewicz.toHomology (1 : Circle)).hom a) = 0
  rw [Hurewicz.toHomology_naturality]
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  obtain ⟨n, rfl⟩ := exists_zpow_circlePath g
  have h1 : AbelianizedFundamentalGroup.map γ 1 (abelianizedClass
    (FundamentalGroup.fromPath ⟦circlePath⟧ ^ n)) =
      n • abelianizedClass (curveClass γ) := by
    show Additive.ofMul (Abelianization.of (FundamentalGroup.map γ 1 _)) = _
    rw [map_zpow, map_zpow, ofMul_zpow]
    rfl
  rw [h1, show abelianizedClass (curveClass γ) = 0 from hγ, smul_zero]
  exact map_zero _

/-- A first homology class of the torus is the sum of its parts along the two circles. -/
theorem reducedMap_torus_decomposition (y : ReducedHomology Torus 1) :
    reducedMap torusLongitude 1 (reducedMap ContinuousMap.fst 1 y) +
      reducedMap torusMeridian 1 (reducedMap ContinuousMap.snd 1 y) = y := by
  have : PathConnectedSpace Circle :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one)
  refine (reducedHomologyEquiv Torus 0).injective ?_
  rw [map_add, reducedHomologyEquiv_naturality, reducedHomologyEquiv_naturality,
    reducedHomologyEquiv_naturality, reducedHomologyEquiv_naturality, ← singularHomologyMap_comp,
    ← singularHomologyMap_comp]
  obtain ⟨a, ha⟩ := (Hurewicz.hurewiczIso ((1, 1) : Torus)).toLinearEquiv.surjective
    (reducedHomologyEquiv Torus 0 y)
  rw [← ha]
  show singularHomologyMap 1 _ ((Hurewicz.toHomology ((1, 1) : Torus)).hom a) +
    singularHomologyMap 1 _ ((Hurewicz.toHomology ((1, 1) : Torus)).hom a) =
      (Hurewicz.toHomology ((1, 1) : Torus)).hom a
  rw [Hurewicz.toHomology_naturality, Hurewicz.toHomology_naturality]
  show (Hurewicz.toHomology ((1, 1) : Torus)).hom _ + (Hurewicz.toHomology ((1, 1) : Torus)).hom _ =
    _
  refine (map_add _ _ _).symm.trans (congrArg _ ?_)
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  let g₁ : FundamentalGroup Torus (1, 1) :=
    FundamentalGroup.map (torusLongitude.comp ContinuousMap.fst) ((1, 1) : Torus) g
  let g₂ : FundamentalGroup Torus (1, 1) :=
    FundamentalGroup.map (torusMeridian.comp ContinuousMap.snd) ((1, 1) : Torus) g
  show Additive.ofMul (Abelianization.of g₁) + Additive.ofMul (Abelianization.of g₂) =
      Additive.ofMul (Abelianization.of g)
  rw [← ofMul_mul, ← map_mul]
  refine congrArg (fun q => Additive.ofMul (Abelianization.of q)) ?_
  induction g using Quotient.inductionOn with | _ p
  let q₁ : Path ((1, 1) : Torus) (1, 1) :=
    p.map (torusLongitude.comp (ContinuousMap.fst : C(Torus, Circle))).continuous
  let q₂ : Path ((1, 1) : Torus) (1, 1) :=
    p.map (torusMeridian.comp (ContinuousMap.snd : C(Torus, Circle))).continuous
  show Path.Homotopic.Quotient.trans ⟦q₂⟧ ⟦q₁⟧ = ⟦p⟧
  have e1 : (⟦q₁⟧ : Path.Homotopic.Quotient ((1, 1) : Torus) (1, 1)) =
      Path.Homotopic.prod ⟦p.map continuous_fst⟧ ⟦Path.refl 1⟧ :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))
  have e2 : (⟦q₂⟧ : Path.Homotopic.Quotient ((1, 1) : Torus) (1, 1)) =
      Path.Homotopic.prod ⟦Path.refl 1⟧ ⟦p.map continuous_snd⟧ :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => rfl))
  rw [e1, e2]
  refine (Path.Homotopic.comp_prod_eq_prod_comp _ _ _ _).trans ?_
  refine Eq.trans ?_ (Path.Homotopic.prod_projLeft_projRight ⟦p⟧)
  congr 1
  · exact Path.Homotopic.Quotient.refl_trans _
  · exact Path.Homotopic.Quotient.trans_refl _

namespace IsTube

variable {τ : SolidTorus → SphereThree} (hτ : IsTube τ)

/-- The boundary torus, as a continuous map into the exterior. -/
def boundaryTorusMap : C(Torus, knotExterior τ) :=
  hτ.isDehnFillingBy_meridian.gluing (Homeomorph.refl Torus)

include hτ

/-- The longitude of a Seifert-framed tube dies in the first homology of the exterior. -/
theorem reducedMap_boundaryTorus_longitude (h : IsNullHomologousCurve hτ.longitudeLoop)
    (u : ReducedHomology Circle 1) :
    reducedMap hτ.boundaryTorusMap 1 (reducedMap torusLongitude 1 u) = 0 := by
  obtain ⟨E, hE⟩ := hτ.exists_exteriorHomotopyEquiv
  refine (reducedEquivOfHomotopyEquiv E 1).injective ?_
  rw [map_zero]
  show reducedMap E.toFun 1 _ = 0
  rw [← reducedMap_comp, ← reducedMap_comp, hE,
    show ((knotExteriorToCompl τ).comp hτ.boundaryTorusMap).comp torusLongitude =
      hτ.longitudeLoop from ContinuousMap.ext fun z => Subtype.ext rfl,
    reducedMap_one_eq_zero_of_isNullHomologousCurve h]
  rfl

end IsTube

/-- The gluing of a filling along the longitude carries the meridian, up to homotopy, into the
longitude. -/
theorem IsDehnFillingBy.exists_homotopic_longitude {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {e : Torus → M} {j : M → N} {h : Unit → SolidTorus → N}
    (hf : IsDehnFillingBy (fun _ : Unit => e) (fun _ => Slope.ofRat (0 : ℚ)) j h)
    {φ : Torus ≃ₜ Torus} (hφ : ∀ t, j (e (φ t)) = h () (boundaryMap t)) :
    ∃ ψ : C(Circle, Circle),
      ((φ : C(Torus, Torus)).comp torusMeridian).Homotopic (torusLongitude.comp ψ) := by
  obtain ⟨hC, hs⟩ := hf.isRepresentedBy_gluingMap () hφ
  obtain ⟨f, hf', hfC⟩ := (Quotient.exact hs :
    AreAmbientIsotopic _ (range (torusCurve (0 : ℚ).num (0 : ℚ).den)))
  have hin : ∀ w, (f (φ (torusMeridian w))).2 = 1 := fun w => by
    obtain ⟨z, hz⟩ := hfC.subset (mem_image_of_mem f ⟨torusMeridian w, rfl, rfl⟩)
    rw [← hz]
    simp [torusCurve]
  refine ⟨(ContinuousMap.fst.comp (f : C(Torus, Torus))).comp
    ((φ : C(Torus, Torus)).comp torusMeridian), ?_⟩
  have h1 := (hf'.homotopic_comp (ContinuousMap.id Torus)).comp
    (ContinuousMap.Homotopic.refl ((φ : C(Torus, Torus)).comp torusMeridian))
  have e : ((ContinuousMap.id Torus).comp (f : C(Torus, Torus))).comp
      ((φ : C(Torus, Torus)).comp torusMeridian) =
      torusLongitude.comp ((ContinuousMap.fst.comp (f : C(Torus, Torus))).comp
        ((φ : C(Torus, Torus)).comp torusMeridian)) :=
    ContinuousMap.ext fun w => Prod.ext rfl (hin w)
  rw [e] at h1
  exact h1

/-- The second homology of zero surgery on a knot is infinite cyclic. -/
theorem IsZeroSurgery.nonempty_singularHomology_two_equiv {K : Set SphereThree} {N : Type}
    [TopologicalSpace N] (hN : IsZeroSurgery K N) :
    Nonempty (singularHomology 2 N ≃+ ℤ) := by
  obtain ⟨τ, -, ⟨hτ, hnull⟩, -, hfam, j, g, hf₀⟩ := hN
  have hf : IsDehnFillingBy (fun _ : Unit => hτ.isTubeFamily.boundaryTorus ())
      (fun _ => Slope.ofRat (0 : ℚ)) j g := hf₀
  have := hf.t2Space_of_t2Space
  obtain ⟨φ, hφ⟩ := hf.exists_gluingMap ()
  obtain ⟨D, hker, hrange⟩ := hf.exists_homologyBoundary (φ := φ) hφ
  have hglue : hf.gluing φ = hτ.boundaryTorusMap.comp (φ : C(Torus, Torus)) :=
    ContinuousMap.ext fun t => rfl
  have hE : Subsingleton (ReducedHomology (knotExterior τ) 2) := by
    have := hτ.subsingleton_singularHomology_knotExterior (n := 2) le_rfl
    exact (reducedHomologyEquiv _ 1).injective.subsingleton
  have hcopy : ∀ a, reducedMap hf.copyMap 2 a = 0 := fun a => by
    rw [Subsingleton.elim a 0, map_zero]
  obtain ⟨ψ, hψ⟩ := hf.exists_homotopic_longitude hφ
  have hmer : ∀ u, reducedMap (hf.gluing φ) 1 (reducedMap torusMeridian 1 u) = 0 := fun u => by
    rw [hglue, ← reducedMap_comp, ContinuousMap.comp_assoc, reducedMap_comp,
      reducedMap_eq_of_homotopic hψ, reducedMap_comp]
    exact hτ.reducedMap_boundaryTorus_longitude hnull _
  have hfst : ∀ u, reducedMap (ContinuousMap.fst : C(Torus, Circle)) 1
      (reducedMap torusMeridian 1 u) = 0 := fun u => by
    rw [← reducedMap_comp,
      show ContinuousMap.fst.comp torusMeridian = ContinuousMap.const Circle (1 : Circle) from rfl,
      reducedMap_const]
  let S : ReducedHomology N 2 →+ ReducedHomology Circle 1 :=
    (reducedMap (ContinuousMap.snd : C(Torus, Circle)) 1).comp D
  have hsnd : ∀ u, reducedMap (ContinuousMap.snd : C(Torus, Circle)) 1
      (reducedMap torusMeridian 1 u) = u := fun u => by
    rw [← reducedMap_comp,
      show ContinuousMap.snd.comp torusMeridian = ContinuousMap.id Circle from rfl, reducedMap_id]
  have hS : Function.Bijective S := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun u => ?_⟩
    · have h1 := ((hrange (D x)).1 ⟨x, rfl⟩).1
      have h2 : D x = 0 := by
        rw [← reducedMap_torus_decomposition (D x), h1, map_zero, zero_add]
        exact (congrArg _ (hx : reducedMap ContinuousMap.snd 1 (D x) = 0)).trans (map_zero _)
      obtain ⟨a, rfl⟩ := (hker x).1 h2
      exact hcopy a
    · obtain ⟨x, hx⟩ := (hrange (reducedMap torusMeridian 1 u)).2 ⟨hfst u, hmer u⟩
      exact ⟨x, (congrArg _ hx).trans (hsnd u)⟩
  obtain ⟨e⟩ := (reducedHomology_sphere 1 ℂ Complex.finrank_real_complex).1
  exact ⟨(reducedHomologyEquiv N 1).symm.trans ((AddEquiv.ofBijective S hS).trans e)⟩

end Canon

end
