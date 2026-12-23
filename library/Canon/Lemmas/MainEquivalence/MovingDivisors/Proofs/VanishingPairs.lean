import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SmoothExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LoopsOfPairs
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SeparatedPushes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.VanishingValues

/-!
# Sheaves that vanish where one bundle is not the push of another

Let a bundle for the Borel subgroup and its push have the same push as another bundle. The first and
the last bundle give a family of pairs of bundles for the reductive group, and the last one is the
push of the first one over a closed part of this family. Sheaves on pairs with the values of
products of kernels for a dominant cocharacter are zero off this part.

## Main results

* `SatakeTheory.MainEquivalence.exists_ideal_of_familyProduct`: the closed part.
* `SatakeTheory.MainEquivalence.zeroColours_of_hasProductValues`: the sheaves.
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsSatake HopfAlgebra
open MainEquivalence SatakeTheory.OneLabel TensorProduct
open AlgebraicGeometry.SchemeTorsor (MapOver)
open ClassicalLanglands (pushforwardDModule bunStack BunPoint)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor)
open DerivedGeometry.Prestack (QCoh SheafClasses)
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory.MainEquivalence

/-- An ideal generates the unit ideal unless it vanishes in some nonzero algebra. -/
theorem map_ne_top_iff_exists {k : Type u} [CommRing k] {R A : CommAlgCat.{u} k} {u : R ⟶ A}
    {I : Ideal R} : I.map u.hom ≠ ⊤ ↔
      ∃ (B : CommAlgCat.{u} k) (ε : A ⟶ B), Nontrivial B ∧ I ≤ RingHom.ker (u ≫ ε).hom := by
  refine ⟨fun h => ?_, fun ⟨B, ε, hB, h⟩ h₁ => ?_⟩
  · let J : Ideal A := I.map u.hom
    exact ⟨.of k (A ⧸ J), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J),
      Ideal.Quotient.nontrivial_iff.2 h, fun x hx =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)⟩
  · have h₂ : I.map u.hom ≤ RingHom.ker ε.hom := Ideal.map_le_iff_le_comap.2 h
    rw [h₁, top_le_iff] at h₂
    exact one_ne_zero (α := B) ((map_one ε.hom).symm.trans
      ((RingHom.mem_ker (f := ε.hom)).1 (h₂ ▸ Submodule.mem_top)))

section Ideals

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {X P M : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj P] [GrpObj M] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom]
  [Flat M.hom] [LocallyOfFinitePresentation M.hom] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ} {m : ℕ}
  (hs : s.HasDegree m)
  -- two types with one push
  {c₀ c : Contraction P} {c₀' c' : Contraction M} (hc₀' : c₀'.act = snd _ _)
  (hc₀ : c₀.IsCompatible c₀' π) {V₀ V V₁ : BunPoint X M} {t₀ : TypePush c₀' V₀ V₁}
  {t : TypePush c' V V₁} (r₀ : t₀.SectionMap s) (r : t.SectionMap s) [IsIso r₀.base]
  {E₁ : BundlesOfType X π V₁} {g : E₁.right.algebra ⟶ S} {j : P ⟶ hopfGroup k H} [IsMonHom j]
  [IsClosedImmersion j.left]
  (hg₀ : ∀ {E : BundlesOfType X π V₀} (p : t₀.Push c₀ E E₁), g ≫ r₀.base ≫ E.hom.map = p.base)
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₁), g ≫ r.base ≫ E.hom.map = p.base)
  -- canonical roots
  {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
  {z : (t.pushPrestack c E₁).obj} {y z₀ : (t₀.pushPrestack c₀ E₁).obj}

include hs hc₀' hc₀ in
/-- **The closed part of a product of families** where two bundles with a push agree. -/
theorem exists_ideal_of_familyProduct {q : y.1.right.algebra ⟶ z.1.right.algebra}
    (hq : (r₀.base ≫ y.1.hom.map) ≫ q = r.base ≫ z.1.hom.map)
    (a : FamilyProduct (r.rootedPair hg i z) (r₀.rootedPair hg₀ i z₀)) :
    ∃ I : Ideal ((rootedPairsOff L s.partToBase s.partToCurve).p.obj a.pair),
      ∀ {d : (rootedPairsOff L s.partToBase s.partToCurve).obj} (u : a.pair ⟶ d),
        I.map ((rootedPairsOff L s.partToBase s.partToCurve).p.map u).hom = ⊤ ↔
          ∀ {w : (t₀.pushPrestack c₀ E₁).obj} (f : y ⟶ w) (n : z₀ ⟶ w)
            (ε : (rootedPairsOff L s.partToBase s.partToCurve).p.obj d ⟶ w.1.right.algebra),
            f.1.right.map = (q ≫ (i.inv.app z.1.right).map ≫ a.fromLeft) ≫
              (rootedPairsOff L s.partToBase s.partToCurve).p.map u ≫ ε →
            n.1.right.map = ((i.inv.app z₀.1.right).map ≫ a.fromRight) ≫
              (rootedPairsOff L s.partToBase s.partToCurve).p.map u ≫ ε →
                ¬ Nontrivial w.1.right.algebra := by
  let T := rootedPairsOff L s.partToBase s.partToCurve
  let φ : y.1.right.algebra ⟶ T.p.obj a.pair := q ≫ (i.inv.app z.1.right).map ≫ a.fromLeft
  let ζ : z₀.1.right.algebra ⟶ T.p.obj a.pair := (i.inv.app z₀.1.right).map ≫ a.fromRight
  have e₁ := (congrArg (· ≫ a.fromLeft) (r.fromBase_rootedPair hg i z)).symm.trans
    (a.isPushout.w.trans (congrArg (· ≫ a.fromRight) (r₀.fromBase_rootedPair hg₀ i z₀)))
  have e₂ : (r₀.base ≫ y.1.hom.map) ≫ φ = (r₀.base ≫ z₀.1.hom.map) ≫ ζ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (i.inv.app z.1.right).map ≫ a.fromLeft)
      hq).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.fromLeft)
        (Category.assoc _ _ _)).trans (e₁.trans ?_))))
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ a.fromRight) (Category.assoc _ _ _))).symm
  obtain ⟨I, hI⟩ := r₀.exists_ideal_hom j hg₀ hs hc₀' hc₀ (y := y) (z := z₀) e₂
  refine ⟨I, fun {d} u => ⟨fun h w f n ε hf hn hw => ?_, fun h => ?_⟩⟩
  · exact map_ne_top_iff_exists.2 ⟨_, ε, hw, (hI n (T.p.map u ≫ ε) hn.symm).1 ⟨f, hf⟩⟩ h
  · by_contra h'
    obtain ⟨B, ε, hB, hε⟩ := map_ne_top_iff_exists.1 h'
    obtain ⟨w, n, hn⟩ := (t₀.pushPrestack c₀ E₁).exists_lift z₀ (ζ ≫ T.p.map u ≫ ε)
    obtain rfl : w.1.right.algebra = B :=
      @IsHomLift.codomain_eq _ _ _ _ (t₀.pushPrestack c₀ E₁).p _ _ _ _ _ n hn
    have hn' : n.1.right.map = ζ ≫ T.p.map u ≫ ε :=
      (@IsHomLift.fac' _ _ _ _ (t₀.pushPrestack c₀ E₁).p _ _ _ _ _ n hn).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    obtain ⟨f, hf⟩ := (hI n (T.p.map u ≫ ε) hn'.symm).2 hε
    exact h f n ε hf hn' hB

end Ideals

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H]
  {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {C : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hC : ∀ Y, IsCrystalComparison Y (C Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {Q : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hQ : Q.crystal = levelCrystal ρ P C) [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {ν₁ ν₀ : Λ →+ ℤ} {N : ℕ → ρ.SatakeCategory P} (hν : P.IsDominant (ν₁ - ν₀))
  (hN : ∀ n, 0 < n → ∃ m, ρ.IsIntersectionCohomologySystem P m (N n) ∧
    P.grassmannianPoint (-(n • (ν₁ - ν₀))) ∈ P.arcOrbit m)
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  (hD : RootDecomposition P.torus D.P) (htor : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ} {m : ℕ}
  (hs : s.HasDegree m)
  -- the contractions
  {c₁ c c₀ : Contraction P.borelGroup} {c₁' c' c₀' : Contraction P.torusGroup}
  (hc₁' : c₁'.act = snd _ _) (hc₀' : c₀'.act = snd _ _) (hc₀ : c₀.IsCompatible c₀' (groupMap r))
  (hcν₁ : c₁.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₁).comp P.torusRestriction))
  (hcν₀ : c₀.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν₀).comp P.torusRestriction))
  -- the pushes
  {V V₀ V₁ : BunPoint X P.torusGroup} {t : TypePush c' V V₀} {t₀ : TypePush c₀' V₀ V₁}
  [IsIso t.base] [IsIso t₀.base] {h' : c₁'.IsComposite c' c₀'}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun}
  (r₁ : (t.trans h' t₀ l hl).SectionMap s) (r₀ : t₀.SectionMap s) [IsIso r₁.base] [IsIso r₀.base]
  {E₁ : BundlesOfType X (groupMap r) V₁} {g : E₁.right.algebra ⟶ S}
  (hg₁ : ∀ {E : BundlesOfType X (groupMap r) V} (p : (t.trans h' t₀ l hl).Push c₁ E E₁),
    g ≫ r₁.base ≫ E.hom.map = p.base)
  (hg₀ : ∀ {E : BundlesOfType X (groupMap r) V₀} (p : t₀.Push c₀ E E₁),
    g ≫ r₀.base ≫ E.hom.map = p.base)
  (hgt : E₁.hom.map ≫ g ≫ r₁.base = (t.trans h' t₀ l hl).base)
  (hgt₀ : E₁.hom.map ≫ g ≫ r₀.base = t₀.base)
  -- canonical roots
  {L : StackLine (bunStack X (hopfGroup k H))}
  {R : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)

include hC hQ hH hν hN hD htor hev hlpos hpos hr hs hc₁' hc₀' hc₀ hcν₁ hcν₀ hgt hgt₀ in
/-- **Sheaves with the values of products of kernels** are zero at the pairs of bundles where the
second one is nowhere the push of the first one. -/
theorem zeroColours_of_hasProductValues (h : c₁.IsComposite c c₀)
    {z : ((t.trans h' t₀ l hl).pushPrestack c₁ E₁).obj} {y z₀ : (t₀.pushPrestack c₀ E₁).obj}
    (p : t.Push c z.1 y.1) (hp : p.trans h y.2 = z.2)
    (a : FamilyProduct (r₁.rootedPair hg₁ i z) (r₀.rootedPair hg₀ i z₀))
    [Algebra.FiniteType k ((rootedPairsOff L s.partToBase s.partToCurve).p.obj a.pair)]
    {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    (hK : HasProductValues Q D s N K) :
    zeroColours {d | ∃ u : a.pair ⟶ d, ∀ {w : (t₀.pushPrestack c₀ E₁).obj} (f : y ⟶ w) (n : z₀ ⟶ w)
      (ε : (rootedPairsOff L s.partToBase s.partToCurve).p.obj d ⟶ w.1.right.algebra),
        f.1.right.map = (p.base ≫ (i.inv.app z.1.right).map ≫ a.fromLeft) ≫
          (rootedPairsOff L s.partToBase s.partToCurve).p.map u ≫ ε →
        n.1.right.map = ((i.inv.app z₀.1.right).map ≫ a.fromRight) ≫
          (rootedPairsOff L s.partToBase s.partToCurve).p.map u ≫ ε →
            ¬ Nontrivial w.1.right.algebra} K := by
  have : IsClosedImmersion P.borelInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have e : r₀.base ≫ t.base = r₁.base := comp_eq_of_triangles hgt₀ hgt
  obtain ⟨I, hI⟩ := exists_ideal_of_familyProduct hs hc₀' hc₀ r₀ r₁ hg₀ hg₁ i (q := p.base)
    ((Category.assoc _ _ _).trans ((congrArg (r₀.base ≫ ·) p.map_comp_base).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z.1.hom.map) e)))) a
  refine zeroColours_of_isReduced (O := {d | ∃ u : a.pair ⟶ d,
    I.map ((rootedPairsOff L s.partToBase s.partToCurve).p.map u).hom = ⊤})
      (fun d ⟨u, hu⟩ _ => ⟨u, (hI u).2 hu⟩)
        (zeroColours_of_smoothExtensions I fun {d} u h₁ h₂ hu => ?_)
  have : Algebra.Smooth k d.fst.point.fst.algebra := h₁
  have : IsDomain d.fst.point.fst.algebra := h₂
  obtain ⟨d', e, J, _, n, F, v, h₃, h₄, he, hn, hF, hz, hv, hl, hv'⟩ :=
    exists_loops_of_familyProduct hev htor hr hc₁' hc₀' hc₀ hcν₁ hcν₀ r₁ r₀ hg₁ hg₀ i hH hgt hgt₀ hs
      h p hp a u
  by_cases h₅ : ∀ j, v j ∈ (ArcGroup.toLoopGroup k H d'.fst.point.fst.algebra).range
  · obtain ⟨w, f, n, ε, h₆, hf, hn⟩ := hv' h₅
    exact ((hI u).1 hu f n ε hf hn h₆).elim
  · push Not at h₅
    obtain ⟨j, hj⟩ := h₅
    obtain ⟨b', μ, -, h₆, hμ, h₇⟩ := exists_isZero_of_hasLoops hC hQ hH hν hN hD htor hlpos hpos hK
      (a := d') hF hn hz hv hl hj
    exact ⟨b', e ≫ μ, h₆.toNontrivial, hμ.comp he, h₇⟩

end SatakeTheory.MainEquivalence

end
