import Canon.Lemmas.MainEquivalence.Atlas.InitialObjects
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DatumBaseChange
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.FreeAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistCalculus
import Canon.Lemmas.MainEquivalence.Coefficients.InitialBundles
import Canon.Lemmas.MainEquivalence.Coefficients.PushedDatum
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.MissedRoots
import Canon.Lemmas.MainEquivalence.Punctured.Proofs.PointCovers

/-!
# Constant terms of carried crystals

Let `P → M` and `P → G` be homomorphisms of groups. The constant term of a half-twisted crystal on
the stack of `G`-bundles at a family of `M`-bundles is its coefficient for the function zero. It is
zero if the crystal is carried by a map that does not meet the zero sections of contracting charts,
which consist of the bundles for `P` over smooth charts of the stack of `M`-bundles.

## Main results

* `MainEquivalence.CoefficientDatum.exists_isZero_coefficient`: over one chart.
* `MainEquivalence.CoefficientDatum.isZero_coefficient_of_forall_chart`: in general.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} {D : CoefficientDatum π j L} [Algebra.Smooth k D.type.algebra]

/-- If the function of the data is zero, a coefficient is zero where the direct image is zero. -/
theorem CoefficientDatum.isZero_coefficient_of_isZero_directImage (hD : ∀ E, D.function E = 0)
    {b : BundlesOfType X π D.type} [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))]
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (h : IsZero ((Joint.directImage (b.hom.map ≫ D.toPoint b).hom).obj
      ((Joint.chartComplex (D.point.obj b)).obj ((ofHalfTwisted L).obj N)))) :
    IsZero ((D.coefficient b).obj N) := by
  have h₀ : D.toPoint b (D.function b) = (b.hom.map ≫ D.toPoint b).hom 0 := by
    rw [hD]
    exact (map_zero (D.toPoint b).hom).trans (map_zero _).symm
  obtain ⟨e⟩ := Joint.nonempty_exponentialTwist_directImage 
    (b.hom.map ≫ D.toPoint b).hom 0
  unfold CoefficientDatum.coefficient Joint.coefficient
  rw [h₀]
  exact IsZero.of_iso ((Joint.exponentialTwist 0).map_isZero h) (e.app _)

/-- **Constant terms of carried crystals over contracting charts** that do not meet the carrier. -/
theorem CoefficientDatum.exists_isZero_coefficient [IsAlgClosed k]
    (hL : ∀ (t : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj t)],
      (squareRootGerbe L).HasInfinitesimalLifting t → ∀ x : (squareRootGerbe L).obj,
        ∃ (d : (squareRootGerbe L).obj) (m : x ⟶ d) (n : t ⟶ d),
          ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : t ⟶ y), ∃! s : d ⟶ y,
            m ≫ s = f ∧ n ≫ s = g)
    (hD : ∀ E, D.function E = 0) {A : BunPoint X M} (n : A ⟶ D.type) {E : BundlesOfType X π A}
    (hE : IsInitial E) (d : (bunStack X G).ContractingChart) [IsDomain d.base] {m : ℕ}
    (x : CoordinateSystem k d.base (Fin m)) {ω : L.module d.point}
    (hω : Submodule.span ((bunStack X G).p.obj d.point) {ω} = ⊤)
    (g : (inducedFunctor X j).obj E.right ≅ d.point) {q : A.algebra →ₐ[k] d.base}
    (hq : Function.Bijective q)
    (hd : ∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
      MvPolynomial.C (q a))
    {W : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    (hF : ∀ (w : W.obj) (y : BunPoint X G)
      (_ : (squareRootGerbeProj L).toFunctor.obj (F.obj w) ⟶ y) (n : d.point ⟶ y),
        d.zeroIdeal.map ((bunStack X G).p.map n).hom = ⊤)
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : IsCarriedBy F ((ofHalfTwisted L).obj N)) :
    ∃ (b : BundlesOfType X π D.type)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))),
      IsFreeAtlas (BundlesOfType.toAlgebra X π D.type) b ∧ IsZero ((D.coefficient b).obj N) := by
  obtain ⟨b, f, ⟨hb⟩, -, hP⟩ := exists_isInitial_of_hom n hE
  let i : d.point ⟶ (squareRootGerbeProj L).toFunctor.obj (D.point.obj b) :=
    g.inv ≫ (inducedFunctor X j).map f ≫ D.iso.inv.app b
  let α : A.algebra ≅ CommAlgCat.of k d.base :=
    CommAlgCat.isoMk (AlgEquiv.ofBijective q hq)
  let β : E.right.algebra ≅ (bunStack X G).p.obj d.point := (bunStack X G).p.mapIso g
  let γ : b.right.algebra ≅ (squareRootGerbe L).p.obj (D.point.obj b) :=
    (bunStack X G).p.mapIso (D.iso.symm.app b)
  have hP' : IsPushout (CommAlgCat.ofHom d.projection) (α.inv ≫ n.map) ((bunStack X G).p.map i)
      (b.hom.map ≫ D.toPoint b) := by
    refine hP.of_iso α β (Iso.refl _) γ ?_ ?_ ?_ ?_
    · ext a
      exact (d.coordinates.symm_apply_apply _).symm.trans (congrArg d.coordinates.symm (hd a))
    · rw [Iso.refl_hom, Category.comp_id, α.hom_inv_id_assoc]
    · exact congrArg (bunStack X G).p.map
        (g.hom_inv_id_assoc ((inducedFunctor X j).map f ≫ D.iso.inv.app b)).symm
    · exact (Category.id_comp _).symm
  have hs : Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b)) := by
    rw [← RingHom.smooth_algebraMap, ← AlgHom.comp_algebraMap (b.hom.map ≫ D.toPoint b).hom]
    exact (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k D.type.algebra›).comp
      (smooth_of_isPushout hP'.flip d.smooth_projection)
  exact ⟨b, hs, isFreeAtlas_of_isInitial _ hb, isZero_coefficient_of_isZero_directImage hD
    (isZero_directImage_squareRoot hL d x hω F hF hN i hP')⟩

/-- **Constant terms of carried crystals**, if near each bundle of the type there is a contracting
chart that does not meet the carrier. -/
theorem CoefficientDatum.isZero_coefficient_of_forall_chart [IsAlgClosed k]
    (hL : ∀ (t : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj t)],
      (squareRootGerbe L).HasInfinitesimalLifting t → ∀ x : (squareRootGerbe L).obj,
        ∃ (d : (squareRootGerbe L).obj) (m : x ⟶ d) (n : t ⟶ d),
          ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          ∀ {y : (squareRootGerbe L).obj} (f : x ⟶ y) (g : t ⟶ y), ∃! s : d ⟶ y,
            m ≫ s = f ∧ n ≫ s = g)
    (hM : ∀ (t : BunPoint X M) [Algebra.Smooth k t.algebra],
      (bunStack X M).HasInfinitesimalLifting t →
        ∃ (d : BunPoint X M) (m : D.type ⟶ d) (n : t ⟶ d), m.map.hom.toRingHom.Smooth ∧
          ∀ {y : BunPoint X M} (f : D.type ⟶ y) (g : t ⟶ y), ∃! s : d ⟶ y,
            m ≫ s = f ∧ n ≫ s = g)
    (hD : ∀ E, D.function E = 0)
    {W : ClassicalPrestack k} (F : W.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
    (h : ∀ (V : BunPoint X M), (D.type ⟶ V) → Function.Bijective (algebraMap k V.algebra) →
      ∃ (A : BunPoint X M) (_ : Algebra.Smooth k A.algebra) (E : BundlesOfType X π A)
        (d : (bunStack X G).ContractingChart) (g : (inducedFunctor X j).obj E.right ≅ d.point)
        (q : A.algebra →ₐ[k] d.base) (m : ℕ) (_ : CoordinateSystem k d.base (Fin m))
        (ω : L.module d.point), (bunStack X M).HasInfinitesimalLifting A ∧ Nonempty (A ⟶ V) ∧
        Nonempty (IsInitial E) ∧ IsDomain d.base ∧ Function.Bijective q ∧
        (∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
          MvPolynomial.C (q a)) ∧
        Submodule.span ((bunStack X G).p.obj d.point) {ω} = ⊤ ∧
        ∀ (w : W.obj) (y : BunPoint X G)
          (_ : (squareRootGerbeProj L).toFunctor.obj (F.obj w) ⟶ y) (n : d.point ⟶ y),
            d.zeroIdeal.map ((bunStack X G).p.map n).hom = ⊤)
    {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : IsCarriedBy F ((ofHalfTwisted L).obj N)) {b : BundlesOfType X π D.type}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π D.type) b) (hs : b.hom.map.hom.toRingHom.Smooth)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj b))] :
    IsZero ((D.coefficient b).obj N) := by
  have : Algebra.Smooth k ((bunStack X M).p.obj D.type) := ‹Algebra.Smooth k D.type.algebra›
  refine isZero_of_forall_point (X := bunStack X M) (a := D.type) fun V v hV => ?_
  obtain ⟨A, _, E, d, g, q, l, x, ω, hA, ⟨t⟩, ⟨hE⟩, _, hq, hd, hω, hF⟩ := h V v hV
  obtain ⟨z, m, n, hm, hz⟩ := hM A hA
  obtain ⟨s, ⟨hs', -⟩, -⟩ := hz v t
  have hz' : Algebra.Smooth k z.algebra := by
    rw [← RingHom.smooth_algebraMap, ← AlgHom.comp_algebraMap m.map.hom]
    exact (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k D.type.algebra›).comp hm
  have : Algebra.Smooth k (D.push m).type.algebra := hz'
  obtain ⟨b', _, hb', -, ⟨e⟩⟩ := (D.toPush m).exists_coefficient_iso hb hs
  obtain ⟨b'', _, hb'', h₀⟩ := exists_isZero_coefficient (D := D.push m) hL (fun E => hD _) n hE d
    x hω g hq hd F hF hN
  obtain ⟨e'⟩ := (D.push m).nonempty_coefficient_iso hb' hb''
  exact ⟨z, m, s, hm, hs', (h₀.of_iso (e'.app N)).of_iso (e.symm.app N)⟩

end MainEquivalence

end
