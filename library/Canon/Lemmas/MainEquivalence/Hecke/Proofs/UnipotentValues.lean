import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PolynomialValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.UnipotentCharts

/-!
# Values of a kernel at unipotent loops

A family of unipotent loops over an affine space, translated by a given loop over the ring of
coefficients, has charts with spinors where one coefficient is invertible.  So a crystal on the
affine Grassmannian that comes, at the loops of a level, from the lattice ambient has values at
these loops, after an extension of the ring of coefficients.

## Main results

* `SatakeTheory.MainEquivalence.exists_hasWindowValue_of_unipotent`: values at unipotent loops.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke InfinityCat SSet
open SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.OneLabel
open SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)
open LanglandsStatement.FactorisationOperation (identity)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Algebra.FinitePresentation k H]
  {V : X.left.Opens} {t : Γ(X.left, V)} (hV : IsAffineOpen V) (ht : IsCoordinate X.hom t)
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {ρ : MatrixRealisation k H} {N : ℕ}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
  (K : SchemeCrystals (ρ.latticeAmbient N k)) (hρ : IsSelfDual ρ)

/-- **Values of a kernel over polynomial rings**, at unipotent loops that are translated by a loop
over the coefficients: after an extension of the ring of coefficients they come from the lattice
ambient. -/
theorem exists_hasWindowValue_of_unipotent
    (i : (hoPullback (windowChains hV ht hH 𝒜 F P hL hρ N)).obj J ≅
      (hoPullback (openSchemeWindow hV ht hH 𝒜 F P hρ N).toScheme).obj
        ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V ρ N ⟶ _)))).obj K))
    {I Λ' Y : Type*} [AddCommGroup Λ'] [AddCommGroup Y] {D : CellDatum k H I Λ' Y}
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S] [IsDomain S] {σ : Type u} [Finite σ]
    {g : LoopGroup k H S} {x : testScheme S ⟶ X} {a : (openGrassmannian H V).obj}
    (e : CommAlgCat.of k (MvPolynomial σ S) ≅ (openGrassmannian H V).p.obj a)
    (f : S ⟶ (openGrassmannian H V).p.obj a)
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ e.hom = f)
    (hx : ∀ i, a.obj.obj.point.chain.points i = testHom f ≫ x)
    {y : I → LaurentSeries ((openGrassmannian H V).p.obj a)}
    (hc : (movingClass hV ht).cls a = loopTorsorClass k H _
      ((pointsMap k H (mapCoeffAlgHom f.hom) g)⁻¹ * (D.lpos.map fun i => D.x i (y i)).prod))
    (hN : OneLabel.HasLevel ρ N
      ((pointsMap k H (mapCoeffAlgHom f.hom) g)⁻¹ * (D.lpos.map fun i => D.x i (y i)).prod)) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (q : S ⟶ S')
      (_ : Function.Injective q.hom), ∀ {a' : (openGrassmannian H V).obj} (m : a ⟶ a')
        (f' : S' ⟶ (openGrassmannian H V).p.obj a'), f ≫ (openGrassmannian H V).p.map m = q ≫ f' →
          HasWindowValue hV ht hL J K a' := by
  obtain ⟨r, hr, h⟩ := exists_isChartedIn_of_unipotent hV ht hH 𝒜 F D g x
  obtain ⟨S', _, _, _, _, q, hq, h'⟩ := exists_hasWindowValue_of_isChartedIn hH hV ht 𝒜 F hL J K hρ
    i (CommAlgCat.algEquivOfIso e) ⟨_, hN, hc.symm⟩ hr fun {b} m hb => by
      refine h (f ≫ (openGrassmannian H V).p.map m) (fun i => ?_)
        (fun i => mapCoeffAlgHom ((openGrassmannian H V).p.map m).hom (y i)) ?_
          ((congrArg (fun f => IsUnit (((openGrassmannian H V).p.map m).hom (f.hom r))) hf).mp hb)
      · rw [m.hom.hom.hom.chain.points_eq i, hx, PuncturedDiscData.testHom_comp, Category.assoc]
        rfl
      · rw [← (movingClass hV ht).map_cls m, hc, OneLabel.map_loopTorsorClass, map_mul, map_inv,
          map_list_prod, List.map_map]
        exact congrArg (fun l => loopTorsorClass k H _ (_ * l)) (congrArg List.prod
          (List.map_congr_left fun i _ => D.map_x _ i (y i)))
  exact ⟨.of k S', ‹_›, ‹_›, CommAlgCat.ofHom q, hq, fun m f' hf' => h' m f'.hom fun s =>
    congrArg (fun f => f.hom s) ((congrArg (· ≫ _) hf).trans hf')⟩

end SatakeTheory.MainEquivalence

end
