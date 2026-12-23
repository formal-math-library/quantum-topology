import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.ComponentConnected
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.GluedCharts
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.ConstantClasses

/-!
# The component of the constant family on a scheme covered by two charts

Let `X` be covered by two opens with a rational point `p` in their intersection and `π : T ⟶ Z` a
map with connected fibres.  Families on the de Rham prestack of `X` rigidified at `p` along `π`
that are constant on both opens form one component over a vertex, as soon as the rigidified
families on the intersection have connected loops at the constant one there.  Over `T' ⊕ N[m]` the
restriction to an open of a family leading to the constant one over the quotient is constant, as
soon as the rigidified families on the open are local along the square and have connected loops at
the constant one over `T' ⊕ N[m + 1]`.

## Main results

* `LanglandsStatement.π₀_mk_rigidified_eq_of_chartCover`
* `LanglandsStatement.π₀_mk_precomp_eq_of_transports`
* `LanglandsStatement.π₀_mk_eq_constants_of_chartCover`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
  InfinityCat.LeftLocalization HigherCat
open DGQuotient SquareZeroIdeals
open SatakeTheory.RankOne.InfinityCat.mappingFibration (sectionFibrePoint constantFamilyPoint
  constantsRigidSection)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X U U₁ U₂ : Over (Spec (CommRingCat.of k))}
  {Z : Prestack k} {T : Over (animatedAlgebras k : SSet.{u + 1})} (π : T ⟶ Z.obj)
  (τ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ T) (hT : leftFibrations T.hom)
  (hTc : ∀ s, Subsingleton (SSet.π₀ (pullback T.hom (SSet.const (X := Δ[0]) s))))

/-- The point of rigidified families over a vertex given by the constant one. -/
abbrev constantsPoint (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    Δ[0] ⟶ pullback (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) π).hom
      (SSet.const (X := Δ[0]) s) :=
  sectionFibrePoint (constantsRigidSection π τ (pointSection p)) s

omit [Algebra ℚ k] in
/-- The family of the constant point is the constant family. -/
theorem π₀_mk_fst_constantsPoint (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _) s).app _
        (SSet.yonedaEquiv (constantsPoint π τ p s))) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint
        (N := (schemeDeRham X).obj) (τ ≫ π) s)) := by
  rw [← SSet.yonedaEquiv_comp]
  exact congrArg (fun m => SSet.π₀.mk (SSet.yonedaEquiv m))
    (mappingFibration.sectionFibrePoint_constantsRigidSection_fst π τ _ s)

include hT hTc in
omit [Algebra ℚ k] in
/-- **Families constant on both charts are constant**, when the rigidified families on their
intersection have connected loops at the constant one. -/
theorem π₀_mk_rigidified_eq_of_chartCover {a : U ⟶ U₁} {b : U ⟶ U₂} {c : U₁ ⟶ X} {d : U₂ ⟶ X}
    [IsOpenImmersion c.left] [IsOpenImmersion d.left] (hab : IsPullback a b c d)
    (hcov : Set.range c.left ∪ Set.range d.left = Set.univ)
    (hbasic : ∀ (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      Ideal.span (Set.range f) = ⊤ →
        LeftLocalization.Restricts (LeftLocalization.subι (LeftLocalization.sliceEnd s)
          (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f))) Z.obj)
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U) (hq : q ≫ a ≫ c = p)
    (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (h₀ : Subsingleton (SSet.π₀ (hoPullback (constantsPoint π τ q s) (constantsPoint π τ q s))))
    (y : (pullback (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) π).hom
      (SSet.const (X := Δ[0]) s)) _⦋0⦌)
    (h₁ : SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _ ≫
          mappingFibration.precomp (chartDeRhamMap c) Z.obj) s).app _ y) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint
        (N := (schemeDeRham U₁).obj) (τ ≫ π) s)))
    (h₂ : SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _ ≫
          mappingFibration.precomp (chartDeRhamMap d) Z.obj) s).app _ y) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint
        (N := (schemeDeRham U₂).obj) (τ ≫ π) s))) :
    SSet.π₀.mk y = SSet.π₀.mk (SSet.yonedaEquiv (constantsPoint π τ p s)) := by
  subst hq
  have := animatedAlgebras.quasicategory k
  have := hTc s
  let p := q ≫ a ≫ c
  let pc := mappingFibration.precomp (chartDeRhamMap c) Z.obj
  let pd := mappingFibration.precomp (chartDeRhamMap d) Z.obj
  let pa := mappingFibration.precomp (chartDeRhamMap a) Z.obj
  let pb := mappingFibration.precomp (chartDeRhamMap b) Z.obj
  let eq := mappingFibration.evalSection (pointSection q) Z.obj
  let ep := mappingFibration.evalSection (pointSection p) Z.obj
  have hM : ∀ N : Over (animatedAlgebras k : SSet.{u + 1}),
      leftFibrations (mappingFibration N Z.obj).hom := fun N =>
    mappingFibration.leftFibrations_hom Z.property
  have hP := pathFibreProduct.leftFibrations_hom pa pb (hM _) (hM _) (hM _)
  have hcd : pc ≫ pa = pd ≫ pb := by
    simp only [pc, pa, pd, pb]
    rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp', ← chartDeRhamMap_comp,
      ← chartDeRhamMap_comp, hab.w]
  have hqa : pa ≫ eq = mappingFibration.evalSection (pointSection (q ≫ a)) Z.obj :=
    precomp_evalSection_pointSection a q _
  have hqb : pb ≫ eq = mappingFibration.evalSection (pointSection (q ≫ b)) Z.obj :=
    precomp_evalSection_pointSection b q _
  have hqc : pc ≫ pa ≫ eq = ep := by
    rw [hqa]
    exact (precomp_evalSection_pointSection c (q ≫ a) _).trans
      (by simp only [ep, p, Category.assoc])
  -- the fibres
  have := kanComplex_fibre_of_leftFibration (hM (schemeDeRham X).obj) s
  have := kanComplex_fibre_of_leftFibration (hM (schemeDeRham U).obj) s
  have := kanComplex_fibre_of_leftFibration (hM (schemeDeRham U₁).obj) s
  have := kanComplex_fibre_of_leftFibration (hM (schemeDeRham U₂).obj) s
  have := kanComplex_fibre_of_leftFibration Z.property s
  have := kanComplex_fibre_of_leftFibration hT s
  have := kanComplex_fibre_of_leftFibration hP s
  let a' := overFibreMap pa s
  let b' := overFibreMap pb s
  let e' := overFibreMap eq s
  let π' := overFibreMap π s
  let Γ : mappingFibration (schemeDeRham X).obj Z.obj ⟶ pathFibreProduct pa pb :=
    pathFibreProduct.lift pc pd hcd
  let γ := overFibreMap Γ s ≫ pathFibreProduct.toFibreMaps pa pb s
  obtain ⟨hf₁, hf₂, -⟩ := pathFibreProduct.toFibreMaps_components (s := s) pa pb
  have hγ₁ : γ ≫ hoPullback.fst a' b' = overFibreMap pc s := by
    rw [Category.assoc, hf₁, ← pathFibreProduct.overFibreMap_comp_eq,
      show Γ ≫ pathFibreProduct.fst pa pb = pc from
        Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ hcd).1]
  have hγ₂ : γ ≫ hoPullback.snd a' b' = overFibreMap pd s := by
    rw [Category.assoc, hf₂, ← pathFibreProduct.overFibreMap_comp_eq,
      show Γ ≫ pathFibreProduct.snd pa pb = pd from
        Over.OverMorphism.ext (pathFibreProduct.lift_projections _ _ hcd).2.1]
  have hγ : HigherCat.IsWeakEquivalence γ := by
    obtain ⟨hw, Γ', hΓ', h₁, h₂⟩ :=
      isEquivalenceOver_chartGluing hab hcov Z.property hbasic
    obtain ⟨-, Φ, hΦ₀, hΦ₁, hΦ, -⟩ := h₁
    obtain ⟨-, Ψ, hΨ₀, hΨ₁, hΨ, -⟩ :=
      CatTransfer.areNaturallyEquivalentOver_symm (SSet.leftFibrations.isCoCartesianFibration hP) h₂
    rw [Category.id_comp] at hΦ hΨ
    exact (isWeakEquivalence_fibre_of_homotopyInverse Γ.left hw Γ' hΓ' Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁
      hΨ s).comp (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreMaps pa pb s))
  have hbase : overFibreMap ep s = γ ≫ hoPullback.fst a' b' ≫ a' ≫ e' := by
    rw [reassoc_of% hγ₁, ← pathFibreProduct.overFibreMap_comp_eq,
      ← pathFibreProduct.overFibreMap_comp_eq, hqc]
  have := kanComplex_hoPullback a' b'
  let ψ : hoPullback (overFibreMap ep s) π' ⟶ hoPullback (hoPullback.fst a' b' ≫ a' ≫ e') π' :=
    hoPullback.map γ (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hbase)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hψ : HigherCat.IsWeakEquivalence ψ :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hγ (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) _ _
  let χ := pathFibreProduct.toFibreMaps ep π s
  refine (HigherCat.isWeakEquivalence_of_isIso χ).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine hψ.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  -- the ends
  obtain ⟨hg₁, -, -⟩ := pathFibreProduct.toFibreMaps_components (s := s) ep π
  have he₁ : χ ≫ ψ ≫ hoPullback.fst _ π' ≫ hoPullback.fst a' b' =
      overFibreMap (pathFibreProduct.fst ep π ≫ pc) s := by
    rw [hoPullback.map_fst_assoc, hγ₁, reassoc_of% hg₁, pathFibreProduct.overFibreMap_comp_eq]
  have he₂ : χ ≫ ψ ≫ hoPullback.fst _ π' ≫ hoPullback.snd a' b' =
      overFibreMap (pathFibreProduct.fst ep π ≫ pd) s := by
    rw [hoPullback.map_fst_assoc, hγ₂, reassoc_of% hg₁, pathFibreProduct.overFibreMap_comp_eq]
  have hends : ∀ {V : Over (Spec (CommRingCat.of k))} (j : V ⟶ X),
      SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst ep π ≫
          mappingFibration.precomp (chartDeRhamMap j) Z.obj) s).app _
            (SSet.yonedaEquiv (constantsPoint π τ p s))) =
        SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint
          (N := (schemeDeRham V).obj) (τ ≫ π) s)) := fun {V} j => by
    rw [pathFibreProduct.overFibreMap_comp_eq]
    refine (congrArg
      (SSet.mapπ₀ (overFibreMap (mappingFibration.precomp (chartDeRhamMap j) Z.obj) s))
      (π₀_mk_fst_constantsPoint π τ p s)).trans ?_
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, mappingFibration.constantFamilyPoint_precomp]
  let SA : Set ((pullback (mappingFibration (schemeDeRham U₁).obj Z.obj).hom
      (SSet.const (X := Δ[0]) s)) _⦋0⦌) :=
    {x | SSet.π₀.mk x = SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (τ ≫ π) s))}
  let SB : Set ((pullback (mappingFibration (schemeDeRham U₂).obj Z.obj).hom
      (SSet.const (X := Δ[0]) s)) _⦋0⦌) :=
    {x | SSet.π₀.mk x = SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (τ ≫ π) s))}
  have hsame : ∀ {V : Over (Spec (CommRingCat.of k))}
      (v : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V) f
      (_ : f = overFibreMap (mappingFibration.evalSection (pointSection v) Z.obj) s)
      (z z' : (hoPullback f π') _⦋0⦌),
      SSet.π₀.mk ((hoPullback.fst f π').app _ z) =
        SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (τ ≫ π) s)) →
      SSet.π₀.mk ((hoPullback.fst f π').app _ z') =
        SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (τ ≫ π) s)) →
      SSet.π₀.mk z = SSet.π₀.mk z' := by
    rintro V v _ rfl z z' hz hz'
    exact mappingFibration.π₀_mk_rigidified_eq π τ (pointSection v) s Z.property hT hz hz'
  have hA : overFibreMap (mappingFibration.evalSection (pointSection (q ≫ a)) Z.obj) s = a' ≫ e' :=
    (congrArg (fun m => overFibreMap m s) hqa).symm.trans
      (pathFibreProduct.overFibreMap_comp_eq _ _)
  have hB : overFibreMap (mappingFibration.evalSection (pointSection (q ≫ b)) Z.obj) s = b' ≫ e' :=
    (congrArg (fun m => overFibreMap m s) hqb).symm.trans
      (pathFibreProduct.overFibreMap_comp_eq _ _)
  refine π₀_mk_eq_of_rigidified_legs a' b' e' π' SA SB
    (hsame (q ≫ a) _ hA.symm) (hsame (q ≫ b) _ hB.symm) (fun z hz => ?_) ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · have := kanComplex_fibre_of_leftFibration
      (pathFibreProduct.leftFibrations_hom eq π (hM _) hT Z.property) s
    have : SSet.KanComplex (hoPullback (overFibreMap eq s) (overFibreMap π s)) :=
      kanComplex_hoPullback _ _
    have := kanComplex_stdSimplex_zero.{u + 1}
    let w := constantsPoint π τ q s ≫ pathFibreProduct.toFibreMaps eq π s
    have hw : Subsingleton (SSet.π₀ (hoPullback w w)) :=
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
        (isWeakEquivalence_id _)
        (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreMaps eq π s))
        (Category.id_comp _).symm (Category.id_comp _).symm).bijective_mapπ₀.2.subsingleton
    have := kanComplex_hoPullback e' π'
    obtain ⟨hk₁, -, -⟩ := pathFibreProduct.toFibreMaps_components (s := s) eq π
    refine subsingleton_π₀_loops_congr
      (mappingFibration.π₀_mk_rigidified_eq π τ (pointSection q) s Z.property hT ?_ ?_) hw
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hk₁]
      exact (congrArg SSet.π₀.mk (SSet.yonedaEquiv_comp _ _)).trans
        (π₀_mk_fst_constantsPoint π τ q s)
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hoPullback.map_fst, ← Category.assoc,
        SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk]
      refine (congrArg (SSet.mapπ₀ a') hz).trans ?_
      rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, mappingFibration.constantFamilyPoint_precomp]
  · exact (congrArg SSet.π₀.mk (congrArg (fun m => m.app (op ⦋0⦌) y) he₁)).trans h₁
  · exact (congrArg SSet.π₀.mk (congrArg (fun m => m.app (op ⦋0⦌) y) he₂)).trans h₂
  · exact (congrArg SSet.π₀.mk (congrArg (fun m => m.app (op ⦋0⦌)
      (SSet.yonedaEquiv (constantsPoint π τ p s))) he₁)).trans (hends c)
  · exact (congrArg SSet.π₀.mk (congrArg (fun m => m.app (op ⦋0⦌)
      (SSet.yonedaEquiv (constantsPoint π τ p s))) he₂)).trans (hends d)

variable (T' : Type u) [CommRing T'] [Algebra k T'] (N : Type u) [AddCommGroup N] [Module k N]
  [Module T' N] [Module T'ᵐᵒᵖ N] [IsCentralScalar T' N] [IsScalarTower k T' N]

include hT hTc in
/-- **The restriction to an open of a family leading to the constant one is constant.** -/
theorem π₀_mk_precomp_eq_of_transports {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (g : U ⟶ X) (v : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U) (hv : v ≫ g = p) (m : ℕ)
    (hs : SSet.IsLocalAlong (coneInclusion (splitSquareZero k T' N m).squareCone)
      (pathFibreProduct (mappingFibration.evalSection (pointSection v) Z.obj) π))
    (hloops : Subsingleton (SSet.π₀ (hoPullback
      (constantsPoint π τ v (resolvedPoint (squareZeroShift k T' N (m + 1 : ℕ))))
      (constantsPoint π τ v (resolvedPoint (squareZeroShift k T' N (m + 1 : ℕ)))))))
    (x : (algebraFibre (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) π)
      (squareZeroShift k T' N (m : ℕ))) _⦋0⦌)
    {y : (algebraFibre (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) π)
      (commQuotient (splitSquareZero k T' N m).isDGIdeal_ann)) _⦋0⦌}
    (hxy : Transports (resolvedClass
      (commQuotientMap (splitSquareZero k T' N m).isDGIdeal_ann)) x y)
    (hy : SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _) _).app _ y) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := (schemeDeRham X).obj) (τ ≫ π)
        (resolvedPoint (commQuotient (splitSquareZero k T' N m).isDGIdeal_ann))))) :
    SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _ ≫
        mappingFibration.precomp (chartDeRhamMap g) Z.obj)
          (resolvedPoint (squareZeroShift k T' N (m : ℕ)))).app _ x) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := (schemeDeRham U).obj) (τ ≫ π)
        (resolvedPoint (squareZeroShift k T' N (m : ℕ))))) := by
  have := animatedAlgebras.quasicategory k
  let pg := mappingFibration.precomp (chartDeRhamMap g) Z.obj
  let ev := mappingFibration.evalSection (pointSection v) Z.obj
  have hev : pg ≫ ev = mappingFibration.evalSection (pointSection p) Z.obj :=
    (precomp_evalSection_pointSection g v _).trans (by rw [hv])
  have key : ∀ (E : mappingFibration (schemeDeRham X).obj Z.obj ⟶ Z.obj) (_ : pg ≫ ev = E),
      ∃ r : pathFibreProduct E π ⟶ pathFibreProduct ev π,
        r ≫ pathFibreProduct.fst ev π = pathFibreProduct.fst E π ≫ pg := by
    rintro _ rfl
    obtain ⟨r, hr, -, -⟩ := pathFibreProduct.exists_map_fst pg ev π
    exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := key _ hev
  have hM : ∀ N : Over (animatedAlgebras k : SSet.{u + 1}),
      leftFibrations (mappingFibration N Z.obj).hom := fun N =>
    mappingFibration.leftFibrations_hom Z.property
  have hR := pathFibreProduct.leftFibrations_hom ev π (hM _) hT Z.property
  have hfst : ∀ s z, (overFibreMap (pathFibreProduct.fst ev π) s).app (op ⦋0⦌)
      ((overFibreMap r s).app _ z) = (overFibreMap pg s).app _
        ((overFibreMap (pathFibreProduct.fst _ π) s).app _ z) := fun s z =>
    congrArg (fun m => m.app (op ⦋0⦌) z)
      ((pathFibreProduct.overFibreMap_comp_eq r _).symm.trans
        ((congrArg (fun m => overFibreMap m s) hr).trans
          (pathFibreProduct.overFibreMap_comp_eq _ _)))
  let Q := resolvedPoint (commQuotient (splitSquareZero k T' N (m : ℤ)).isDGIdeal_ann)
  let A := resolvedPoint (squareZeroShift k T' N (m : ℕ))
  have := hTc Q
  have hq : SSet.π₀.mk ((overFibreMap r Q).app _ y) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantsPoint π τ v Q)) := by
    refine mappingFibration.π₀_mk_rigidified_fibre_eq π τ (pointSection v) Q Z.property hT ?_
      (π₀_mk_fst_constantsPoint π τ v Q)
    refine (congrArg SSet.π₀.mk (hfst Q y)).trans ((congrArg (SSet.mapπ₀ (overFibreMap pg Q))
      hy).trans ?_)
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, mappingFibration.constantFamilyPoint_precomp]
  have hx := DerivedGeometry.π₀_mk_eq_squareZeroShift_of_transports T' N hR m hs
    (constantsRigidSection π τ (pointSection v)) (fun w hw => ?_) _ (hxy.map r) hq
  · rw [pathFibreProduct.overFibreMap_comp_eq]
    refine (congrArg SSet.π₀.mk (hfst A x)).symm.trans ?_
    exact (congrArg (SSet.mapπ₀ (overFibreMap (pathFibreProduct.fst ev π) A)) hx).trans
      (π₀_mk_fst_constantsPoint π τ v A)
  · rwa [show w = constantsPoint π τ v _ from pullback.hom_ext
      (hw.trans ((pullback.lift_fst _ _ _).trans (SSet.const_comp _ _)).symm)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)]

include hT hTc in
/-- **The families over `T' ⊕ N[m]` leading to the constant one form one component**, on a scheme
covered by two charts. -/
theorem π₀_mk_eq_constants_of_chartCover {a : U ⟶ U₁} {b : U ⟶ U₂} {c : U₁ ⟶ X} {d : U₂ ⟶ X}
    [IsOpenImmersion c.left] [IsOpenImmersion d.left] (hab : IsPullback a b c d)
    (hcov : Set.range c.left ∪ Set.range d.left = Set.univ)
    (hbasic : ∀ (s : (animatedAlgebras k) _⦋0⦌) (n : ℕ)
      (f : Fin n → pointRing (animatedAlgebras.piZero k) (𝟙 (animatedAlgebras k)) s),
      Ideal.span (Set.range f) = ⊤ →
        LeftLocalization.Restricts (LeftLocalization.subι (LeftLocalization.sliceEnd s)
          (fullSubcomplex _ (unitArrows (animatedAlgebras.piZero k) f))) Z.obj)
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ U) (hq : q ≫ a ≫ c = p) (m : ℕ)
    (hs : ∀ {V : Over (Spec (CommRingCat.of k))}
      (v : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V), V = U₁ ∨ V = U₂ →
        SSet.IsLocalAlong (coneInclusion (splitSquareZero k T' N m).squareCone)
          (pathFibreProduct (mappingFibration.evalSection (pointSection v) Z.obj) π))
    (hloops : ∀ {V : Over (Spec (CommRingCat.of k))}
      (v : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ V), V = U₁ ∨ V = U₂ →
        Subsingleton (SSet.π₀ (hoPullback
          (constantsPoint π τ v (resolvedPoint (squareZeroShift k T' N (m + 1 : ℕ))))
          (constantsPoint π τ v (resolvedPoint (squareZeroShift k T' N (m + 1 : ℕ)))))))
    (h₀ : Subsingleton (SSet.π₀ (hoPullback
      (constantsPoint π τ q (resolvedPoint (squareZeroShift k T' N (m : ℕ))))
      (constantsPoint π τ q (resolvedPoint (squareZeroShift k T' N (m : ℕ)))))))
    (x : (algebraFibre (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) π)
      (squareZeroShift k T' N (m : ℕ))) _⦋0⦌)
    {y : (algebraFibre (pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) π)
      (commQuotient (splitSquareZero k T' N m).isDGIdeal_ann)) _⦋0⦌}
    (hxy : Transports (resolvedClass
      (commQuotientMap (splitSquareZero k T' N m).isDGIdeal_ann)) x y)
    (hy : SSet.π₀.mk ((overFibreMap (pathFibreProduct.fst _ _) _).app _ y) =
      SSet.π₀.mk (SSet.yonedaEquiv (constantFamilyPoint (N := (schemeDeRham X).obj) (τ ≫ π)
        (resolvedPoint (commQuotient (splitSquareZero k T' N m).isDGIdeal_ann))))) :
    SSet.π₀.mk x = SSet.π₀.mk (SSet.yonedaEquiv
      (constantsPoint π τ p (resolvedPoint (squareZeroShift k T' N (m : ℕ))))) :=
  π₀_mk_rigidified_eq_of_chartCover π τ hT hTc hab hcov hbasic q hq _ h₀ x
    (π₀_mk_precomp_eq_of_transports π τ hT hTc T' N c (q ≫ a)
      ((Category.assoc _ _ _).trans hq) m (hs _ (Or.inl rfl)) (hloops _ (Or.inl rfl)) x hxy hy)
    (π₀_mk_precomp_eq_of_transports π τ hT hTc T' N d (q ≫ b)
      (((Category.assoc _ _ _).trans (congrArg (q ≫ ·) hab.w.symm)).trans hq) m
      (hs _ (Or.inr rfl)) (hloops _ (Or.inr rfl)) x hxy hy)

end SatakeTheory.RankOne.LanglandsStatement

end
