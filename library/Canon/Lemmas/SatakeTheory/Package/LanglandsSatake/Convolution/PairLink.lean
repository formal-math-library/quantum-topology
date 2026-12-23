import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.IsoTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairImage

/-!
# Convolution through pairs is the direct image along the action

Let `π : S ⟶ Amb M × Amb M'` and modules on `S` with twisted charts of invariant supported modules
on `Amb M × Amb N`.  Then, naturally in such modules, the direct image by the second projection of
`H^{-d} π_*` is in degree zero and is `H^{-d}` of the direct image along `π` followed by that
projection; the latter is in degrees at least `-d`.  With isomorphisms in front and behind this is
also the lowest direct image along a map equal to it up to these isomorphisms.

## Main results

* `LanglandsSatake.HasPairCharts`: the hypothesis on a module.
* `LanglandsSatake.isGE_push_pairSnd_comp`
* `LanglandsSatake.nonempty_pairSnd_lowest_push_iso`
* `LanglandsSatake.nonempty_lowest_push_square_iso`
-/

universe w u v' u'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_ambientPair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {M N M' : ℕ} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (B : HopfAlgebra.BorelTorus k H X)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The module `E` has twisted charts of a holonomic module on `Amb M × Amb N` which is invariant
under the jets of both factors and vanishes off a product of finite unions of Schubert varieties. -/
def HasPairCharts {S : SmoothVariety k} (π : S ⟶ ambientPair ρ M M') (J : SmoothVariety k) (d : ℕ)
    (N : ℕ) (E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)) : Prop :=
  ∃ E₀ : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k)),
    (haveI := (ambientPair ρ M N).property.1; IsHolonomicDModule E₀) ∧
    IsInvariantAlong (prod.map (ρ.ambientAction M) (ρ.ambientAction N))
      (prod.map (ρ.ambientProjection M (JetAlgebra k H (2 * M)))
        (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) E₀ ∧
    (∃ A A' : Finset (X →+ ℤ),
      ∀ V : (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left.Opens,
        Disjoint (V : Set (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k).left)
          ((prod.fst : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
              (⋃ l ∈ A, ρ.schubertVariety B M l) ∩
            (prod.snd : ρ.latticeAmbient M k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
              (⋃ m ∈ A', ρ.schubertVariety B N m)) → IsZeroOn E₀ V) ∧
    HasTwistedCharts (X := ambientPair ρ M N) π J d E E₀ (IsTwistedPoint ρ)

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {P : HolonomicPreservation.{w} k}
  {S : SmoothVariety k} {π : S ⟶ ambientPair ρ M M'} {J : SmoothVariety k} {d : ℕ}

include hG P in
/-- The bounds on the cohomology of the direct image of a module with pair charts. -/
theorem bounds_of_hasPairCharts [SmoothOfRelativeDimension d J.obj.hom]
    {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)} (hE : IsHolonomicDModule E)
    (hc : HasPairCharts ρ B π J d N E) :
    let C := fun n : ℤ => (directImage (pairSnd ρ M M').hom).obj ((singleFunctor _ 0).obj
      ((homologyFunctor _ n).obj ((directImage π.hom).obj ((singleFunctor _ 0).obj E))))
    ((directImage π.hom).obj ((singleFunctor _ 0).obj E)).IsGE (-(d : ℤ)) ∧
      ∀ n, (C n).IsGE 0 ∧ (C n).IsLE 0 := by
  obtain ⟨E₀, hE₀, hinv, ⟨A, A', hsupp⟩, hc⟩ := hc
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨S₀, hS₀, hK⟩ := exists_hasPairCostalks_pushHomology (P := P) ρ hG B hE₀ hinv A A'
    hsupp hc hE
  have h₁ := hc.isGE_push I hE hE₀
  have h₂ := fun n => isGE_push_pairSnd B hG ρ hS₀ (hK n).1
  have h₃ := fun n => isLE_push_pairSnd B hG ρ hS₀ (hK n).2
  exact ⟨h₁, fun n => ⟨h₂ n, h₃ n⟩⟩

variable {C : Type u'} [Category.{v'} C]
    (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj))
  (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c)) (hc : ∀ c, HasPairCharts ρ B π J d N (Φ.obj c))
  [SmoothOfRelativeDimension d J.obj.hom]

include hG P hΦ hc in
/-- The direct image along the composite with the second projection is in degrees at least
`-d`. -/
theorem isGE_push_pairSnd_comp (c : C) :
    ((directImage (π ≫ pairSnd ρ M M').hom).obj ((singleFunctor _ 0).obj (Φ.obj c))).IsGE
      (-(d : ℤ)) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  exact isGE_push_comp I π _ Φ hΦ _
    (fun c => (bounds_of_hasPairCharts (P := P) ρ B hG (hΦ c) (hc c)).1)
    (fun c n _ => ((bounds_of_hasPairCharts (P := P) ρ B hG (hΦ c) (hc c)).2 n).1) c

include hG P hΦ hc in
/-- **Convolution through pairs.** The direct image by the second projection of the lowest
cohomology on pairs is naturally the lowest cohomology along the composite, in degree zero. -/
theorem nonempty_pairSnd_lowest_push_iso :
    Nonempty ((Φ ⋙ singleFunctor _ 0 ⋙ directImage π.hom ⋙ homologyFunctor _ (-(d : ℤ))) ⋙
        singleFunctor _ 0 ⋙ directImage (pairSnd ρ M M').hom ≅
      (Φ ⋙ singleFunctor _ 0 ⋙ directImage (π ≫ pairSnd ρ M M').hom ⋙
        homologyFunctor _ (-(d : ℤ))) ⋙ singleFunctor _ 0) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  have h := fun c => bounds_of_hasPairCharts (P := P) ρ B hG (hΦ c) (hc c)
  exact nonempty_push_lowest_push_iso I π _ Φ hΦ _ (fun c => (h c).1)
    (fun c n _ => ((h c).2 n).1) fun c => ((h c).2 _).2

omit ρ B hG [ConnectedSpace (PrimeSpectrum H)] hc [SmoothOfRelativeDimension d J.obj.hom] in
include P hΦ in
/-- **The lowest direct image across isomorphisms.** If `g ≫ q = e ≫ f` with `e`, `q` invertible,
the lowest direct image along `g` of the inverse image along `e` is naturally the inverse image
along `q` of that along `f`. -/
theorem nonempty_lowest_push_square_iso {S' T' T : SmoothVariety k} (e : S' ⟶ S) [IsIso e]
    (q : T' ⟶ T) [IsIso q] (f : S ⟶ T) (g : S' ⟶ T') (h : g ≫ q = e ≫ f) (a : ℤ) :
    Nonempty ((Φ ⋙ modulePullback e.hom) ⋙ singleFunctor _ 0 ⋙ directImage g.hom ⋙
        homologyFunctor _ a ≅
      (Φ ⋙ singleFunctor _ 0 ⋙ directImage f.hom ⋙ homologyFunctor _ a) ⋙
        modulePullback q.hom) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  have := isIso_toSchemeHom e
  have hΦ' : ∀ c, IsHolonomicDModule ((Φ ⋙ modulePullback e.hom).obj c) := fun c => by
    have := S.property.1
    have := S'.property.1
    obtain ⟨s⟩ := nonempty_single_shriekPullback_iso e Φ
    exact IsHolonomicDModule.prop_of_iso ((singleFunctorCompHomologyFunctorIso _ 0).app _)
      (((holonomicComplexes S'.obj).prop_of_iso (s.app c).symm
        (P.pull e _ (holonomicComplexes_single S.obj (hΦ c)))).2 0)
  obtain ⟨p⟩ := nonempty_lowest_push_pullback_iso I g q a (Φ ⋙ modulePullback e.hom) hΦ'
  obtain ⟨r⟩ := nonempty_pullback_push_iso I e f Φ hΦ
  rw [h] at p
  let t : (Φ ⋙ modulePullback e.hom) ⋙ singleFunctor _ 0 ⋙ directImage (e ≫ f).hom ⋙
      homologyFunctor _ a ≅ Φ ⋙ singleFunctor _ 0 ⋙ directImage f.hom ⋙ homologyFunctor _ a :=
    NatIso.ofComponents (fun c => (homologyFunctor _ a).mapIso (r.app c))
      fun m => (Functor.map_comp _ _ _).symm.trans
        ((congrArg (homologyFunctor _ a).map (r.hom.naturality m)).trans (Functor.map_comp _ _ _))
  exact ⟨p ≪≫ Functor.isoWhiskerRight t (modulePullback q.hom)⟩

end SatakePackage.LanglandsSatake

end
