import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TupleSheaves
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorFamilies

/-!
# Transport on classes of sheaves

Objects over a tuple in a family of sheaves on spaces over the operations are determined up to
equivalence by the classes of the sheaves at the colours.  Where the points over an operator are
those over its outputs, transport takes the class at an output to the product of the pulled back
classes at its inputs.

## Main definitions and results

* `SatakeTheory.colourClass`: the class of the sheaf at a colour.
* `SatakeTheory.nonempty_iso_of_colourClass`: objects with the same classes.
* `SatakeTheory.exists_isStronglyCocartesian_of_colourClass`: universal arrows from classes.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- A universal arrow between isomorphisms over the identities. -/
theorem isStronglyCocartesian_iso_comp_iso {𝒳 O : Type*} [Category* 𝒳] [Category* O] {P : 𝒳 ⥤ O}
    {R S : O} {f : R ⟶ S} {x x' y y' : 𝒳} {i : x ≅ x'} (hi : P.IsHomLift (𝟙 R) i.hom)
    {φ : x' ⟶ y} (hφ : P.IsStronglyCocartesian f φ) {j : y ≅ y'} (hj : P.IsHomLift (𝟙 S) j.hom) :
    P.IsStronglyCocartesian f (i.hom ≫ φ ≫ j.hom) := by
  have h₁ := Functor.IsStronglyCocartesian.of_isIso P (𝟙 R) i.hom
  have h₂ := Functor.IsStronglyCocartesian.of_isIso P (𝟙 S) j.hom
  simpa using (inferInstance : P.IsStronglyCocartesian (𝟙 R ≫ f ≫ 𝟙 S) (i.hom ≫ φ ≫ j.hom))

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)] (hV : leftFibrations (lift ω a))
  {Y Z : FactorisationOperad.{u + 1}}

/-- **The class of the sheaf at a colour** of an object over a tuple. -/
def colourClass (x : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌)
    (i : Fin Y.index.card) : SheafClasses (colourPrestack hV Y i) :=
  sheafClass ((colourSheaf hV Y i).app _ x)

/-- **Objects with the same classes** are isomorphic. -/
theorem nonempty_iso_of_colourClass
    {x y : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ i, colourClass hV x i = colourClass hV y i) : Nonempty (hoObj x ≅ hoObj y) := by
  let F := Functor.pi' fun i => (hoFunctor.map (colourSheaf hV Y i)).toFunctor
  have hF : F.IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  let e := fun i => (sheafClass_eq_iff.1 (h i)).some
  exact ⟨F.preimageIso ⟨fun i => (e i).hom, fun i => (e i).inv, funext fun i => (e i).hom_inv_id,
    funext fun i => (e i).inv_hom_id⟩⟩

/-- The class at a colour of an object given by a section over the tuple. -/
theorem colourClass_toFibre (s : (sheavesOver ω a (.mk₀ Y)) _⦋0⦌) (i : Fin Y.index.card) :
    colourClass hV ((toFibre _ _ _ (ComposableArrows.mk₀ Y)).app _ s) i =
      sheafClass ((positionSheaf hV (.mk₀ Y) i).app _ s) := by
  have := (isEquivalence_toFibre_sheafFamily ω a Y).1
  have h := (toFibre_fromFibre (ω := ω) (a := a) Y).comp_right (positionSheaf hV (.mk₀ Y) i)
  rw [Category.id_comp] at h
  exact (sheafClass_app_eq h s).symm

variable {f : Y ⟶ Z} (M : ∀ c, OutputMaps (π := FactorisationOperad.toFinPtd) hV f c)

/-- **Universal arrows from classes of sheaves**: where the points over an operator are those over
its outputs, an object over the end whose class at each output is the product of the classes at the
inputs is a transport. -/
theorem exists_isStronglyCocartesian_of_colourClass
    (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
    (hM : ∀ c, IsPointwiseEquivalence (M c).toOutput)
    {x : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    {y : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ c, pullbackClass (M c).toOutput (colourClass hV y c) =
      ∏ i, pullbackClass ((M c).toInput i) (colourClass hV x ((M c).input i))) :
    ∃ φ : hoObj x.1 ⟶ hoObj y.1,
      (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f φ := by
  let s := (fromFibre Y).app _ x
  let a' : (Δ[0] : SSet.{u + 1}) ⟶ sheavesOver ω a (.mk₀ Y) := SSet.const s
  have key : ∀ c, ∃ b : (Δ[0] : SSet.{u + 1}) ⟶ (QCoh (colourPrestack hV Z c) : SSet.{u + 1}),
      (∀ v, sheafClass (b.app _ v) = colourClass hV y c) ∧ ∃ x pr t, IsUniversalTransformation
        (p := moduleFamilyProj k)
        (k := dgPoints.algebra (outputPrestack (π := FactorisationOperad.toFinPtd) hV f c))
        (y := dgPoints.algebra (colourPrestack hV Z c))
        (fun i => (a' ≫ positionSheaf hV (.mk₀ Y) ((M c).input i) ≫
          underlyingPullback ((M c).toInput i)) ≫
            (QCoh (outputPrestack (π := FactorisationOperad.toFinPtd) hV f c)).ι)
        (b ≫ (QCoh (colourPrestack hV Z c)).ι)
        (dgPointsMap (M c).toOutput) (dgPointsMap_algebra (M c).toOutput) x pr t := fun c => by
    have := isSymmetricMonoidal_qcoh
      (outputPrestack (π := FactorisationOperad.toFinPtd) hV f c)
    obtain ⟨x', pr, b, t, ht⟩ := exists_isPointwiseTensorOf (qcohProj (outputPrestack
      (π := FactorisationOperad.toFinPtd) hV f c)) fun i =>
        a' ≫ positionSheaf hV (.mk₀ Y) ((M c).input i) ≫ underlyingPullback ((M c).toInput i)
    obtain ⟨l, hl, hc⟩ := exists_inverse_push (hM c)
    obtain ⟨u, hu⟩ := hl.exists_universal ht
    refine ⟨b ≫ l, fun v => (bijective_pullbackClass (hM c)).1 ?_, x', pr, u, hu⟩
    refine (hc (b.app _ v)).trans ((sheafClass_eq_prod ht v).trans (Eq.trans ?_ (h c).symm))
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (congrArg (fun z => sheafClass ((underlyingPullback _).app _
      ((positionSheaf hV (.mk₀ Y) _).app _ z))) (InfinityCat.const_app_vertex s v)).trans
        (pullbackClass_sheafClass _ _).symm
  choose b hb hu using key
  obtain ⟨b', hb'⟩ := exists_hom_positionSheaf (π := FactorisationOperad.toFinPtd) hV
    (σ₀ := ComposableArrows.mk₀ Z) b
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ := exists_family_of_sheaves (π := FactorisationOperad.toFinPtd)
    hV M (a' := a') (b' := b') fun c => (hb' c).symm ▸ hu c
  have := quasicategory_dgAlgebra k
  have : Quasicategory (sheafFamily ω a) := quasicategory_of_innerFibration (sheafFamily.proj ω a)
  let v : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let e := MapEdge.component F hF₀ hF₁ v
  have he : IsCoCartesianEdge (sheafFamily.proj ω a) e.edge :=
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
      (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
        (fillsHornsOverEdge_of_isUniversalEdge (leftFibrations_dgLift hV) (hFu v)))
  have hf : (sheafFamily.proj ω a).app _ e.edge = ComposableArrows.mk₁ f := by
    have h₁ := congrArg (fun g => SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ g)) hF
    have h₂ : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ snd _ _ ≫
        SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) = (nerve.edgeMk f).edge := by
      rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    exact ((SSet.yonedaEquiv_comp _ _).symm.trans h₁).trans h₂
  have he' := he.isStronglyCocartesian_homMk f hf
  obtain ⟨ix⟩ := nonempty_iso_of_colourClass hV (x := x)
    (y := (toFibre _ _ _ (ComposableArrows.mk₀ Y)).app _ (a'.app _ v)) fun i => by
      rw [colourClass_toFibre, InfinityCat.const_app_vertex]
      rfl
  obtain ⟨iy⟩ := nonempty_iso_of_colourClass hV
    (x := (toFibre _ _ _ (ComposableArrows.mk₀ Z)).app _ (b'.app _ v)) (y := y) fun c => by
      rw [colourClass_toFibre, ← hb c v, ← hb' c]
      rfl
  exact ⟨_, isStronglyCocartesian_iso_comp_iso (i := (fibreHo (sheafFamily.proj ω a) Y).mapIso ix)
    (j := (fibreHo (sheafFamily.proj ω a) Z).mapIso iy)
    (isHomLift_fibreHo_map (p := sheafFamily.proj ω a) ix.hom) he'
    (isHomLift_fibreHo_map (p := sheafFamily.proj ω a) iy.hom)⟩

end SatakeTheory
