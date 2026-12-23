import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.LanglandsStatement.Satake.ClosureWeights
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic

/-!
# The weight subspaces and the closures of the semi-infinite orbits

For a Satake module at a level the classes of weight `l` are carried bijectively by restriction to
the closure of the semi-infinite orbit of `l`, whose cohomology in degree `⟨2ρ, l⟩` is the weight
functor of `l`.

## Main results

* `LanglandsSatake.weightFunctorToClosure_and_bijOn_closureWeights`: both bijections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

/-- A map that reads the piece `l` of a sum bijectively is bijective on the elements whose other
pieces vanish. -/
theorem bijOn_of_splitting {ι : Type*} {W : ι → Type*} [∀ m, AddCommMonoid (W m)] {V C : Type*}
    {f : V → ⨁ m, W m} (hfb : Function.Bijective f) {l : ι} {j : W l → C}
    (hj : Function.Bijective j) {r : V → C} (hf : ∀ a, j (f a l) = r a) {S : Set V}
    (hS : ∀ a, a ∈ S ↔ ∀ m, m ≠ l → f a m = 0) :
    Set.BijOn r S Set.univ := by
  classical
  refine ⟨fun _ _ => trivial, fun a ha b hb hab => ?_, fun y _ => ?_⟩
  · refine hfb.1 (DFinsupp.ext fun m => ?_)
    by_cases hml : m = l
    · subst hml
      exact hj.1 (by rw [hf a, hf b, hab])
    · rw [(hS a).1 ha m hml, (hS b).1 hb m hml]
  · obtain ⟨x, rfl⟩ := hj.2 y
    obtain ⟨a, ha⟩ := hfb.2 (DirectSum.of W l x)
    refine ⟨a, (hS a).2 fun m hml => ?_, ?_⟩
    · rw [ha, DirectSum.of_eq_of_ne _ _ _ hml]
    · rw [← hf, ha, DirectSum.of_eq_same]

/-- The splitting of a family of functors reads the common kernel of the other restrictions
bijectively. -/
private theorem bijOn_iInf_ker_of_splitting {K : Type*} [CommRing K] {D : Type*} [Category* D]
    {A : D} {X : Type*} [AddCommGroup X] {t : X} {T : Type*} [TopologicalSpace T]
    {S : (X →+ ℤ) → Set T} {hS : ∀ l, IsClosed (S l)} {V : ℤ → D ⥤ ModuleCat K}
    {W : (X →+ ℤ) → D ⥤ ModuleCat K} {C : ∀ Z : Set T, IsLocallyClosed Z → ℤ → D ⥤ ModuleCat K}
    {j : ∀ l, W l ⟶ C _ (hS l).isLocallyClosed (l t)}
    {r : ∀ (Z : Set T) (hZ : IsClosed Z) (e : ℤ), V e ⟶ C Z hZ.isLocallyClosed e}
    {p : Prop} (h : p ∧ (∀ l, Function.Bijective ((j l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((V e).obj A) ≃ₗ[K] ⨁ l : {l : X →+ ℤ // l t = e}, (W l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (V (l t)).obj A),
          ((j l).app A).hom (f (l t) a ⟨l, rfl⟩) = ((r _ (hS l) (l t)).app A).hom a)
    (l : X →+ ℤ) {Q : Submodule K ((V (l t)).obj A)}
    (hQ : Function.Surjective ((j l).app A).hom → Q = ⨅ (m : X →+ ℤ) (_ : m ≠ l) (_ : m t = l t),
      LinearMap.ker ((r _ (hS m) (l t)).app A).hom) :
    Function.Bijective ((j l).app A).hom ∧
      Set.BijOn ((r _ (hS l) (l t)).app A).hom Q Set.univ := by
  obtain ⟨-, hb, f, hf⟩ := h
  have key : ∀ (e : ℤ) (m : X →+ ℤ) (hm : m t = e) (a : (V e).obj A),
      f e a ⟨m, hm⟩ = 0 ↔ ((r _ (hS m) e).app A).hom a = 0 := by
    rintro e m rfl a
    rw [← hf m a, map_eq_zero_iff _ (hb m).1]
  refine ⟨hb l, bijOn_of_splitting (f (l t)).bijective (l := ⟨l, rfl⟩) (hb l) (hf l) fun a => ?_⟩
  rw [SetLike.mem_coe, hQ (hb l).2]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h m hml
    exact (key _ m.1 m.2 a).2 (h m.1 (fun e => hml (Subtype.ext e)) m.2)
  · intro h m hml hm
    exact (key _ m hm a).1 (h ⟨m, hm⟩ fun e => hml (congrArg Subtype.val e))

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

/-- The weight functor maps bijectively to the cohomology of the closure, and restriction maps
the weight subspace bijectively to it. -/
theorem weightFunctorToClosure_and_bijOn_closureWeights (hA : ρ.IsSatakeModule P N A)
    (l : X →+ ℤ) :
    Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom ∧
      Set.BijOn ((deRhamRestriction (ρ.latticeAmbient N k)
        (ρ.isClosed_semiInfiniteClosure P N l) (l P.twoRho)).app A).hom
        (ρ.closureWeights P N l A) Set.univ :=
  bijOn_iInf_ker_of_splitting (weightClauses hG ρ P N hA) l
    (ρ.closureWeights_eq_of_surjective P N l A)

end SatakePackage.LanglandsSatake

end
