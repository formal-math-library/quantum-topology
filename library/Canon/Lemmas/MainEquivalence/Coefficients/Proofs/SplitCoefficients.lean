import Canon.Lemmas.MainEquivalence.Coefficients.AtlasTower
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SectionValues
import Canon.Lemmas.MainEquivalence.Lines.PullbackRoots
import Canon.Lemmas.MainEquivalence.Push.InducedTypes

/-!
# Coefficients of crystals on bundles that come from a subgroup

Let `B ⟶ B'` be a homomorphism of groups with a section `s`, for instance from a Borel subgroup of
`G` to that of a Levi subgroup `M`. If the bundles for `B` of a given type in the support of a
half-twisted crystal on the stack of bundles for `G` come from `B'`, the coefficient of the crystal
along them is one of its inverse image to the stack of bundles for `M`, up to a shift.

## Main results

* `MainEquivalence.IsFreeAtlas.tower`: universal bundles over a free atlas.
* `MainEquivalence.exists_pullHalfTwisted_coefficient_iso`: coefficients of inverse images.
* `MainEquivalence.exists_coefficient_tower_iso`: coefficients over a bundle for `B'`.
* `MainEquivalence.exists_coefficient_iso_inverseImage`: **the two coefficients.**
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace MainEquivalence

section Atlas

variable {k : Type u} [CommRing k] {X B B' T : Over (Spec (CommRingCat.of k))} [GrpObj B]
  [GrpObj B'] [GrpObj T] {ρ : B ⟶ B'} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom ρ] [IsMonHom τ]
  [IsMonHom π] [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]
  [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom] (h : ρ ≫ τ = π)

/-- The universal bundle over a free atlas is a free atlas. -/
theorem IsFreeAtlas.tower {V : BunPoint X T} {c : BundlesOfType X τ V}
    (hc : IsFreeAtlas (BundlesOfType.toAlgebra X τ V) c) {E : BundlesOfType X ρ c.right}
    (hE : Nonempty (Limits.IsInitial E)) :
    IsFreeAtlas (BundlesOfType.toAlgebra X π V) ((c.tower h).obj E) := by
  subst h
  have (A : BunPoint X B) : IsIso ((inducedSteps X (rfl : ρ ≫ τ = ρ ≫ τ)).app A) :=
    isIso_of_map _ (by
      rw [map_inducedSteps]
      exact inferInstanceAs (IsIso (𝟙 A.algebra)))
  have := NatIso.isIso_of_isIso_app (inducedSteps X (rfl : ρ ≫ τ = ρ ≫ τ))
  exact hc.of_isInitial hE (asIso (inducedSteps X rfl))

end Atlas

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X B B' T M G : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] [GrpObj T] [GrpObj M]
  [GrpObj G] {ρ : B ⟶ B'} {s : B' ⟶ B} {τ : B' ⟶ T} {π : B ⟶ T} {j : B ⟶ G} {j' : B' ⟶ M}
  {ι : M ⟶ G} [IsMonHom ρ] [IsMonHom s] [IsMonHom τ] [IsMonHom π] [IsMonHom j] [IsMonHom j']
  [IsMonHom ι] [IsAffineHom B.hom] [Flat B.hom] [LocallyOfFinitePresentation B.hom]
  [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom] [IsAffineHom T.hom]
  [Flat T.hom] [LocallyOfFinitePresentation T.hom] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {L : StackLine (bunStack X G)}
  {rt : BunPoint X B ⥤ (squareRootGerbe L).obj}
  (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  (h : ρ ≫ τ = π) (h' : s ≫ π = τ) (hs : s ≫ ρ = 𝟙 B')

omit [IsAlgClosed k] [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom] in
/-- **Coefficients of inverse images** to the stack of bundles for `M`, along bundles for `B'`. -/
theorem exists_pullHalfTwisted_coefficient_iso (hj : s ≫ j = j' ≫ ι) :
    ∃ (rt' : BunPoint X B' ⥤ (squareRootGerbe (L.pullback (bunStackMap X ι))).obj)
      (i' : rt' ⋙ (squareRootGerbeProj _).toFunctor ≅ inducedFunctor X j'),
      ∀ {V : BunPoint X T} [Algebra.Smooth k V.algebra]
        {ψ : ∀ E : BundlesOfType X τ V, E.right.algebra}
        (hψ : ∀ {E E' : BundlesOfType X τ V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
        (e : BundlesOfType X τ V) [Algebra.Smooth k ((squareRootGerbe _).p.obj
          ((CoefficientDatum.ofRoots i' V ψ hψ).point.obj e))]
        [Algebra.Smooth k ((squareRootGerbe L).p.obj
          (rt.obj ((inducedFunctor X s).obj e.right)))],
        Nonempty (pullHalfTwisted (bunStackMap X ι) (.refl _) ⋙
            (CoefficientDatum.ofRoots i' V ψ hψ).coefficient e ≅
          ofHalfTwisted L ⋙ Joint.coefficient (rt.obj ((inducedFunctor X s).obj e.right))
            (e.hom.map ≫ (i.inv.app ((inducedFunctor X s).obj e.right)).map).hom
            ((i.inv.app ((inducedFunctor X s).obj e.right)).map (ψ e))) := by
  obtain ⟨β, b, hβ⟩ := exists_inducedSquare X hj
  obtain ⟨rt', i', γ, hγ⟩ := exists_pullbackRoots (bunStackMap X ι) (r := inducedFunctor X s ⋙ rt)
    (F := inducedFunctor X j') (Functor.isoWhiskerLeft (inducedFunctor X s) i ≪≫ β.symm)
  let κ := γ.symm
  refine ⟨rt', i', fun {V} _ ψ hψ e h _ => ?_⟩
  let W := e.right
  let W₁ := (inducedFunctor X s).obj W
  let K : (squareRootGerbe _).p.obj (rt'.obj W) ≅ (squareRootGerbe L).p.obj (rt.obj W₁) :=
    (squareRootGerbe L).p.mapIso (κ.app W)
  let I : (squareRootGerbe L).p.obj (rt.obj W₁) ≅ W.algebra :=
    (bunStack X G).p.mapIso (i.app W₁)
  let I' : (squareRootGerbe _).p.obj (rt'.obj W) ≅ W.algebra :=
    (bunStack X M).p.mapIso (i'.app W)
  have : Algebra.Smooth k ((squareRootGerbe _).p.obj (rt'.obj W)) := h
  have h₁ : (β.inv.app W).map = 𝟙 W.algebra :=
    (Category.id_comp _).symm.trans ((congrArg (· ≫ (β.inv.app W).map) (hβ W).1.symm).trans
      (congrArg BunPoint.Hom.map (β.hom_inv_id_app W)))
  have h₂ : K ≪≫ I = I' := Iso.ext <| ((congrArg (K.hom ≫ ·) ((Category.comp_id _).symm.trans
    (congrArg (I.hom ≫ ·) h₁.symm))).trans (congrArg BunPoint.Hom.map
    ((Iso.inv_comp_eq ((squareRootGerbeProj L).toFunctor.mapIso (γ.app W))).2 (hγ W).symm)))
  have h₃ : (i.inv.app W₁).map ≫ K.inv = (i'.inv.app W).map := congrArg Iso.inv h₂
  have : (squareRootGerbe L).p.IsHomLift K.inv (κ.inv.app W) :=
    inferInstanceAs ((squareRootGerbe L).p.IsHomLift ((squareRootGerbe L).p.map (κ.inv.app W)) _)
  obtain ⟨α⟩ := Joint.nonempty_hoPull_coefficient_iso
    (squareRootGerbeMap (bunStackMap X ι) (.refl (L.pullback (bunStackMap X ι))))
    (x := rt'.obj W) (y := rt.obj W₁) (κ.inv.app W) (φ := K.inv)
    (CommAlgCat.algEquivOfIso K.symm).bijective
    (f := (e.hom.map ≫ (i.inv.app W₁).map).hom)
    (f' := (e.hom.map ≫ (i'.inv.app W).map).hom)
    (congrArg CommAlgCat.Hom.hom ((Category.assoc _ _ _).trans (congrArg (e.hom.map ≫ ·) h₃)))
    (ψ := (i.inv.app W₁).map (ψ e)) (ψ' := (i'.inv.app W).map (ψ e))
    (ConcreteCategory.congr_hom h₃ (ψ e))
  let C := Joint.coefficient (X := squareRootGerbe (L.pullback (bunStackMap X ι))) (rt'.obj W)
    (e.hom.map ≫ (i'.inv.app W).map).hom ((i'.inv.app W).map (ψ e))
  have h₄ := congrArg (· ⋙ C) (pullHalfTwisted_comp_ofHalfTwisted (L := L) (bunStackMap X ι)
    (.refl (L.pullback (bunStackMap X ι))))
  exact ⟨eqToIso h₄ ≪≫ Functor.isoWhiskerLeft (ofHalfTwisted L) α⟩

section Section

variable {V : BunPoint X T} [Algebra.Smooth k V.algebra]
  {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
  (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
  {ψ' : ∀ E : BundlesOfType X τ V, E.right.algebra}
  (hψ' : ∀ {E E' : BundlesOfType X τ V} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E')
  (H : ∀ (E : BundlesOfType X π V) (E' : BundlesOfType X s E.right),
    ψ' ((E.tower h').obj E') = E'.hom.map (ψ E))
  {U : ObjectProperty (bunStack X G).obj} (hU : (bunStack X G).IsOpenPart U)

include hs hψ' H hU

/-- **Coefficients on the bundles for `B` over a bundle for `B'`** are values at the bundle for `B`
that it induces. -/
theorem exists_coefficient_tower_iso (e : BundlesOfType X τ V) {E₀ : BundlesOfType X ρ e.right}
    (hE₀ : Nonempty (Limits.IsInitial E₀)) {n : ℕ} {x : Fin n → E₀.right.algebra}
    (hx : BunUnipotent.IsFreeExtension E₀.hom.map x)
    (hE : ∀ E : BundlesOfType X π V, Function.Bijective (algebraMap k E.right.algebra) →
      ¬ U ((inducedFunctor X j).obj E.right) →
        ∃ W : BunPoint X B', Nonempty (E.right ≅ (inducedFunctor X s).obj W))
    [Algebra.Smooth k e.right.algebra] [Algebra.Smooth k ((squareRootGerbe L).p.obj
      ((CoefficientDatum.ofRoots i V ψ hψ).point.obj ((e.tower h).obj E₀)))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj
      (rt.obj ((inducedFunctor X s).obj e.right)))] :
    ∃ m : ℤ, Nonempty ((vanishingHalfTwisted L U).ι ⋙
        (CoefficientDatum.ofRoots i V ψ hψ).coefficient ((e.tower h).obj E₀) ≅
      (vanishingHalfTwisted L U).ι ⋙ (ofHalfTwisted L ⋙
        Joint.coefficient (rt.obj ((inducedFunctor X s).obj e.right))
          (e.hom.map ≫ (i.inv.app ((inducedFunctor X s).obj e.right)).map).hom
          ((i.inv.app ((inducedFunctor X s).obj e.right)).map (ψ' e))) ⋙ shiftFunctor _ m) := by
  obtain ⟨hE₀⟩ := hE₀
  obtain ⟨η, hη, hψη⟩ := e.exists_apply_section h h' hs
  have hi : IsIso η := isIso_of_map η (by
    rw [hη]
    exact inferInstanceAs (IsIso (𝟙 e.right.algebra)))
  obtain ⟨γ⟩ := nonempty_inducedFunctor_comp_iso X hs
  let t := hE₀.to (StructuredArrow.mk η)
  let y := E₀.right
  let z := (inducedFunctor X s).obj e.right
  let t₁ : y ⟶ z := t.right
  let f : e.right.algebra ⟶ (squareRootGerbe L).p.obj (rt.obj y) :=
    E₀.hom.map ≫ (i.inv.app y).map
  have hy : (i.inv.app y).map ≫ (squareRootGerbe L).p.map (rt.map t₁) =
      t₁.map ≫ (i.inv.app z).map := congrArg BunPoint.Hom.map (i.inv.naturality t₁).symm
  have ht : E₀.hom.map ≫ t₁.map = 𝟙 e.right.algebra :=
    (congrArg BunPoint.Hom.map (StructuredArrow.w t)).trans hη
  let w : e.right.algebra ⟶ (squareRootGerbe L).p.obj (rt.obj z) := (i.inv.app z).map
  have hf : f ≫ (squareRootGerbe L).p.map (rt.map t₁) = w :=
    (Category.assoc _ _ _).trans ((congrArg (E₀.hom.map ≫ ·) hy).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) ht).trans
        (Category.id_comp _))))
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj y)) := ‹_›
  have : IsIso w := ((bunStack X G).p.mapIso (i.app z).symm).isIso_hom
  have : Algebra.Smooth k y.algebra := hx.smooth_of_smooth
  have : Algebra.FiniteType k y.algebra := inferInstance
  let E := (e.tower h).obj E₀
  have hE₁ : f.hom.comp e.hom.map.hom = (E.hom.map ≫ (i.inv.app y).map).hom :=
    congrArg CommAlgCat.Hom.hom ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (i.inv.app y).map) (e.map_hom_tower h E₀).symm))
  have hχ : (squareRootGerbe L).p.map (rt.map t₁) ((i.inv.app y).map (ψ E)) =
      w (ψ' e) := (ConcreteCategory.congr_hom hy (ψ E)).trans (congrArg w
      ((hψ ((e.tower h).map t)).trans (hψη hψ' H)))
  have key := exists_coefficient_iso_of_section (L := L) (U := U) (y := rt.obj y) (σ := rt.obj z)
    (f := f) (x := fun t => (i.inv.app y).map (x t))
    (hx.of_iso (.refl _) ((bunStack X G).p.mapIso (i.app y).symm) (Category.id_comp f)) (rt.map t₁)
    hf (fun a g hg => prop_of_map_ker_eq_top i hU t₁ (fun x m hx hUx => by
      obtain ⟨W, ⟨u⟩⟩ := hE ((e.tower h).obj (StructuredArrow.mk (Y := x)
        (E₀.hom ≫ (inducedFunctor X ρ).map m))) hx hUx
      exact StructuredArrow.exists_comp_eq_of_retract γ hE₀ η u m) g hg) hχ e.hom.map.hom
  rw [hE₁] at key
  exact key

end Section

include h hs in
/-- **Coefficients are those of inverse images** if the bundles in the support come from `B'`. -/
theorem exists_coefficient_iso_inverseImage (hj : s ≫ j = j' ≫ ι) :
    ∃ (rt' : BunPoint X B' ⥤ (squareRootGerbe (L.pullback (bunStackMap X ι))).obj)
      (i' : rt' ⋙ (squareRootGerbeProj _).toFunctor ≅ inducedFunctor X j'),
      ∀ {V : BunPoint X T} [Algebra.Smooth k V.algebra]
        {ψ : ∀ E : BundlesOfType X π V, E.right.algebra}
        (hψ : ∀ {E E' : BundlesOfType X π V} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
        {ψ' : ∀ E : BundlesOfType X τ V, E.right.algebra}
        (hψ' : ∀ {E E' : BundlesOfType X τ V} (m : E ⟶ E'), m.right.map (ψ' E) = ψ' E'),
        (∀ (E : BundlesOfType X π V) (E' : BundlesOfType X s E.right),
          ψ' ((E.tower h').obj E') = E'.hom.map (ψ E)) →
      ∀ {b : BundlesOfType X π V} [Algebra.Smooth k ((squareRootGerbe L).p.obj
          ((CoefficientDatum.ofRoots i V ψ hψ).point.obj b))],
        IsFreeAtlas (BundlesOfType.toAlgebra X π V) b →
      ∀ {e : BundlesOfType X τ V} [Algebra.Smooth k ((squareRootGerbe _).p.obj
          ((CoefficientDatum.ofRoots i' V ψ' hψ').point.obj e))],
        IsFreeAtlas (BundlesOfType.toAlgebra X τ V) e →
      ∀ {E₀ : BundlesOfType X ρ e.right} {n : ℕ} {x : Fin n → E₀.right.algebra},
        BunUnipotent.IsFreeExtension E₀.hom.map x → Nonempty (Limits.IsInitial E₀) →
      ∀ {U : ObjectProperty (bunStack X G).obj}, (bunStack X G).IsOpenPart U →
        (∀ E : BundlesOfType X π V, Function.Bijective (algebraMap k E.right.algebra) →
          ¬ U ((inducedFunctor X j).obj E.right) →
            ∃ W : BunPoint X B', Nonempty (E.right ≅ (inducedFunctor X s).obj W)) →
        ∃ m : ℤ, Nonempty ((vanishingHalfTwisted L U).ι ⋙
          (CoefficientDatum.ofRoots i V ψ hψ).coefficient b ≅ (vanishingHalfTwisted L U).ι ⋙
            pullHalfTwisted (bunStackMap X ι) (.refl _) ⋙
              (CoefficientDatum.ofRoots i' V ψ' hψ').coefficient e ⋙ shiftFunctor _ m) := by
  obtain ⟨rt', i', K⟩ := exists_pullHalfTwisted_coefficient_iso (τ := τ) i hj
  refine ⟨rt', i', fun {V} _ ψ hψ ψ' hψ' H b _ hb e he' he E₀ n x hx hE₀ U hU hE => ?_⟩
  let z := (inducedFunctor X s).obj e.right
  let κ : (squareRootGerbe _).p.obj (rt'.obj e.right) ≅ e.right.algebra :=
    (bunStack X M).p.mapIso (i'.app e.right)
  have : Algebra.Smooth k ((squareRootGerbe _).p.obj (rt'.obj e.right)) := he'
  have : Algebra.Smooth k e.right.algebra := .of_equiv (CommAlgCat.algEquivOfIso κ)
  have : Algebra.Smooth k E₀.right.algebra := hx.smooth_of_smooth
  have hr {y : BunPoint X B} (hy : Algebra.Smooth k y.algebra) :
      Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj y)) := by
    let κ : y.algebra ≅ (squareRootGerbe L).p.obj (rt.obj y) :=
      (bunStack X G).p.mapIso (i.app y).symm
    exact .of_equiv (CommAlgCat.algEquivOfIso κ)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj z)) := hr ‹_›
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
    ((CoefficientDatum.ofRoots i V ψ hψ).point.obj ((e.tower h).obj E₀))) := hr ‹_›
  obtain ⟨α⟩ := CoefficientDatum.nonempty_coefficient_iso (D := CoefficientDatum.ofRoots i V ψ hψ)
    hb (he.tower h hE₀)
  obtain ⟨m, ⟨β⟩⟩ := exists_coefficient_tower_iso i h h' hs hψ hψ' H hU e hE₀ hx hE
  obtain ⟨γ⟩ := K hψ' e
  exact ⟨m, ⟨Functor.isoWhiskerLeft _ α ≪≫ β ≪≫ Functor.isoWhiskerLeft (vanishingHalfTwisted L U).ι
    (Functor.isoWhiskerRight γ.symm (shiftFunctor _ m))⟩⟩

end MainEquivalence

end
