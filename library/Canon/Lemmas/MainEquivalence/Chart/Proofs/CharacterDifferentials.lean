import Canon.Lemmas.MainEquivalence.Chart.ModifiedCharacter
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFunction
import Canon.Lemmas.SatakeTheory.PointWindow.ReducedLoops

/-!
# The character of a modification in families

The character of `Bun_N` changes under a modification of bundles by the sum of the residues of the
simple coordinates of its loops, if the frames at the points are normalised. Over the ground field
this is `IsRootCharacter.exists_differentials_of_bijective`. We read it at the points of a
reduced family.

## Main results

* `LanglandsStatement.IsRootCharacter.exists_differentials`: **the character of a
  modification.**
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
open ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement HopfAlgebra CurveField
open SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.OpenWindow HopfAlgebra.BorelTorus
open MainEquivalence Opposite
open AlgebraicGeometry.SchemeTorsor (MapOver)
open TensorProduct KaehlerDifferential
open scoped LaurentSeries

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [CharZero k] [Algebra.FiniteType k H] {ι Y : Type u} [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H) {P : Pinning k H Λ} {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  (hχ : IsRootCharacter P F χ) (hD : D.torus = P.torus) (hb : P.HasBasedRootDatum D.P b)
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) (w : TorusFrame F)

include hG hθω hF hχ hD hb hlpos

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hG hθω hF hχ hD hb hlpos in
/-- The value of a modification of bundles of constant type at a point of the parameters. -/
theorem exists_modification_value {J : Type u} [Fintype J]
    {E E' : BundlesOfType X (groupMap r) (constantType F)}
    {G : J → SatakeTheory.MainEquivalence.FramedPoint E.right}
    {f : E.right.algebra →ₐ[k] E'.right.algebra}
    {a : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) f))
      (E.right.torsor.pullback (offToBase _ f)) E'.right.torsor}
    (ha : a.hom ≫ E'.toType ≫ F.pullbackFst _ =
      E.right.torsor.pullbackFst _ ≫ E.toType ≫ F.pullbackFst _)
    {g : J → LoopGroup k (H ⧸ P.borel) E'.right.algebra}
    (hg : ∀ j, (G j).HasClass (⟨f, E'.right.torsor, a⟩ : Modification _ _ E.right.torsor)
      (loopTorsorClass k (H ⧸ P.borel) _ (g j))) {K : CommAlgCat.{u} k}
    (z : E'.right.algebra ⟶ K) :
    ∃ (V : SchemeTorsor (hopfGroup k (H ⧸ P.borel)) (X ⊗ (algSpec (.of k)).obj (op K)))
      (n : E'.right ⟶ ⟨K, V⟩) (_ : n.map = z)
      (a' : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) (z.hom.comp f)))
        (E.right.torsor.pullback (offToBase _ (z.hom.comp f))) V),
      a'.hom ≫ n.torsor.hom ≫ E'.toType ≫ F.pullbackFst _ =
        E.right.torsor.pullbackFst _ ≫ E.toType ≫ F.pullbackFst _ ∧
      ∀ j, (G j).HasClass (⟨z.hom.comp f, V, a'⟩ : Modification _ _ E.right.torsor)
        (loopTorsorClass k (H ⧸ P.borel) _
          (pointsMap k _ (LaurentSeries.mapCoeffAlgHom z.hom) (g j))) := by
  let M : Modification E'.right.algebra (fun j => (G j).point) E.right.torsor :=
    ⟨f, E'.right.torsor, a⟩
  refine ⟨(M.push z.hom).source, ⟨z, MapOver.ofPullback M.source _⟩, rfl, (M.push z.hom).off, ?_,
    fun j => (congrArg ((G j).HasClass (M.push z.hom))
      (AlgebraicGeometry.map_loopTorsorClass k _ z (g j))).mp
        ((hg j).map (M' := M.push z.hom) (f := z) (M.isPush_push z.hom))⟩
  have h₁ : (M.push z.hom).off.hom ≫ (MapOver.ofPullback M.source (X ◁ algHomEquivSpec z.hom)).hom =
      (offMap _ E.right.torsor rfl).hom ≫ a.hom :=
    MapOver.lift_hom_fst _ _ _ rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ E'.toType ≫ F.pullbackFst _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ha).trans (offMap_hom_fst_assoc _ _))))

/-- **The character of a modification**: it changes by the sum of the residues of the simple
coordinates of the loops, if the frames are normalised. -/
theorem IsRootCharacter.exists_differentials :
    ∃ η : b.support → Ω[w.curve.A₁⁄k], (∀ i, Submodule.span w.curve.A₁ {η i} = ⊤) ∧
      ∀ {J : Type u} [Fintype J] {E E' : BundlesOfType X (groupMap r) (constantType F)}
        [Algebra.FiniteType k E'.right.algebra] [_root_.IsReduced E'.right.algebra]
        (G : J → SatakeTheory.MainEquivalence.FramedPoint E.right) (_ : AreApart fun j => (G j).point)
        (_ : ∀ j, w.IsNormalised η ((G j).seriesFrame ≫ E.toType ≫ F.pullbackFst _))
        (f : E.right.algebra →ₐ[k] E'.right.algebra)
        (a : MapOver (graphsComplementι (paramTuple (fun j => (G j).point) f))
          (E.right.torsor.pullback (offToBase _ f)) E'.right.torsor)
        (_ : a.hom ≫ E'.toType ≫ F.pullbackFst _ =
          E.right.torsor.pullbackFst _ ≫ E.toType ≫ F.pullbackFst _)
        {x : J → ι → E'.right.algebra⸨X⸩} {g : J → LoopGroup k (H ⧸ P.borel) E'.right.algebra}
        (_ : ∀ j, subgroupPoints P.borel (g j) = (D.lpos.map fun i => D.x i (x j i)).prod)
        (_ : ∀ j, (G j).HasClass (⟨f, E'.right.torsor, a⟩ : Modification _ _ E.right.torsor)
          (loopTorsorClass k (H ⧸ P.borel) _ (g j))),
        lineValue χ ((constantTypeFunctor hinj hr F).obj E') =
          f (lineValue χ ((constantTypeFunctor hinj hr F).obj E)) +
            ∑ j, ∑ i : b.support, (x j i).coeff (-1) := by
  obtain ⟨η, hη, key⟩ := IsRootCharacter.exists_differentials_of_bijective hG hθω hF hχ hD hb
    hlpos hinj hr w
  refine ⟨η, hη, fun {J _ E E'} _ _ G hapart hnorm f a ha x g hg hclass =>
    OneLabel.eq_of_forall_algHom (k := k) (R := E'.right.algebra) fun z => ?_⟩
  let K : CommAlgCat.{u} k := .of k k
  obtain ⟨V, n, hn, a', ha', hclass'⟩ := exists_modification_value ha hclass
    (CommAlgCat.ofHom z : E'.right.algebra ⟶ K)
  let R : BunPoint X (hopfGroup k (H ⧸ P.borel)) := ⟨K, V⟩
  let E'' : BundlesOfType X (groupMap r) (constantType F) :=
    StructuredArrow.mk (Y := R) (E'.hom ≫ (inducedFunctor X (groupMap r)).map n)
  let m : E' ⟶ E'' := StructuredArrow.homMk n rfl
  let φ := LaurentSeries.mapCoeffAlgHom z
  have hprod (j : J) : subgroupPoints P.borel (pointsMap k (H ⧸ P.borel) φ (g j)) =
      (D.lpos.map fun i => D.x i (φ (x j i))).prod := by
    refine (pointsMap_subgroupPoints P.borel φ (g j)).symm.trans ?_
    rw [hg, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => D.map_x _ _ _)
  have hm : n.torsor.hom ≫ E'.toType = E''.toType := BundlesOfType.hom_toType m
  have hoff : a'.hom ≫ E''.toType ≫ F.pullbackFst _ =
      E.right.torsor.pullbackFst _ ≫ E.toType ≫ F.pullbackFst _ :=
    (congrArg (fun t => a'.hom ≫ t ≫ F.pullbackFst _) hm.symm).trans
      ((congrArg (a'.hom ≫ ·) (Category.assoc _ _ _)).trans ha')
  have e := key (E := E) (E' := E'') Function.bijective_id G hapart hnorm (z.comp f) a' hoff
    hprod hclass'
  have h := map_lineValue χ ((constantTypeFunctor hinj hr F).map m)
  refine Eq.trans ?_ (h.trans (e.trans ?_))
  · exact (congrArg (fun t : E'.right.algebra ⟶ K => t.hom _) hn).symm
  · rw [map_add, map_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (map_sum z _ _).symm)

end LanglandsStatement
