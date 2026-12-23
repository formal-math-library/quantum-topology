import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ClassesInput
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupFaithfulLevels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.LevelInjective
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelCount
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelDetection
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ReachingSplit

/-!
# The clauses on classes of geometric Satake from the inputs of the levels

On a reaching family of lowest vectors the clauses that no class acts by zero and that the
homogeneous vectors of the centraliser of the principal nilpotent are images of classes follow
from three facts on the levels: detection by finitely many of the vectors, the count of the values
of classes on each of them and the independence of the values on finitely many of them.

## Main results

* `SatakeTheory.classes_of_levels`
* `SatakeTheory.classes_of_step`: the inputs of the levels hold, so only the step of the induction
  on cocharacters that reach is left.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CategoryTheory.FibreFunctor SatakePackage.CategoryTheory.FibreFunctor

open ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}

set_option maxHeartbeats 1000000 in
-- the instances on the category of germs are found by unfolding
/-- **The clauses on classes, from the step of the induction and the inputs of the levels.** -/
theorem classes_of_levels (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    (hpair : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        let F := ρ.cohomology P.toBorelTorus γ
        let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
        t ≫ (c.app A ▷ F.obj B) = (c.app A ▷ F.obj B) ≫ t)
    (hIC : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
      Simple V → Pd.IsHighestWeight V l →
        ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V))
    (hstep : ∀ θ μ : X →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → ReachesSchubert ρ P.toBorelTorus μ →
        ReachesSchubert ρ P.toBorelTorus (θ + μ))
    (hlevels : ∀ (ι : Type u) [Fintype ι] (R : RootDatum ι (Module.Dual ℤ X) X) (b : R.Base),
      Pd.HasBasedRootDatum R b → evalDegree k P.twoRho = twoRhoCheckMap k b →
      ∀ (T₀ : TopFamily.{u, u} Pd b) (wgt : T₀.Idx → ℕ → Module.Dual ℤ X),
        IsReachingFamily ρ P Pd S T₀ wgt →
        (∀ n, ∃ (Q : Finset T₀.Idx) (N : ℕ), ∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
          ∀ η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
            (∀ q ∈ Q, (η.app (S.obj (T₀.obj q N))).hom
              ((overEquiv _ β (T₀.obj q N)).symm (T₀.vec q N)) = 0) → x n = 0) ∧
        (∀ q n, ∃ s : Finset ℕ,
          Nat.card {ψ : Module.Dual ℤ X // FDComod.weightSpace Pd.torus (T₀.obj q n) ψ ≠ ⊥} ≤
            ∑ a ∈ s, Module.finrank k (Submodule.span k {v : T₀.obj q n |
              ∃ y ∈ Paired.grassmannianCohomology ρ γ a, ∃ η, Paired.IsActionOf ρ γ
                  P.toBorelTorus y η ∧
                conjEnd _ β η (T₀.obj q n) (T₀.vec q n) = v})) ∧
        ∀ (a : ℕ) (Q : Finset T₀.Idx) (n : ℕ) (y : T₀.Idx → Paired.LevelClasses ρ a),
          (∀ q, y q ∈ Paired.grassmannianCohomology ρ γ a) →
          ∃ z ∈ Paired.grassmannianCohomology ρ γ a, ∀ q ∈ Q, ∀ η η',
            Paired.IsActionOf ρ γ P.toBorelTorus z η → Paired.IsActionOf ρ γ
                P.toBorelTorus (y q) η' →
              conjEnd _ β η (T₀.obj q n) (T₀.vec q n) =
                conjEnd _ β η' (T₀.obj q n) (T₀.vec q n)) :
    (∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
      Paired.IsActionOf ρ γ P.toBorelTorus x 0 → x = 0) ∧
    ∀ (a : ℕ) (ξ : PointDerivation k Hd), ξ ∈ principalCentralizer Pd →
      ξ ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k) →
      ∃ x ∈ Paired.grassmannianCohomology ρ γ a, Paired.IsLieAlgebraImage ρ γ
          P.toBorelTorus S β x ξ := by
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  obtain ⟨ι, _, R, b, hRd, hdeg, T₀, wgt, hT₀⟩ :=
    exists_isReachingFamily hG hGd hdual hIC hstep
  obtain ⟨hdetect, hcount, hsplit⟩ := hlevels ι R b hRd hdeg T₀ wgt hT₀
  exact classes_of_topFamily hG hGd hγ hwt hS hpair hRd hdeg T₀ hT₀.simple hdetect hcount hsplit

set_option maxHeartbeats 1000000 in
-- the instances on the category of germs are found by unfolding
/-- **The clauses on classes, from the step of the induction.** -/
theorem classes_of_step (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
    (hγ : ∀ n, IsFundamentalClass (γ n))
    (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
    (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β)
    (hpair : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A B : ρ.SatakeCategory P.toBorelTorus,
        let F := ρ.cohomology P.toBorelTorus γ
        let t := Functor.LaxMonoidal.μ F A B ≫ η.app (A ⊗ B) ≫ Functor.OplaxMonoidal.δ F A B
        t ≫ (c.app A ▷ F.obj B) = (c.app A ▷ F.obj B) ≫ t)
    (hIC : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
      Simple V → Pd.IsHighestWeight V l →
        ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V))
    (hstep : ∀ θ μ : X →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → ReachesSchubert ρ P.toBorelTorus μ →
        ReachesSchubert ρ P.toBorelTorus (θ + μ)) :
    (∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
      Paired.IsActionOf ρ γ P.toBorelTorus x 0 → x = 0) ∧
    ∀ (a : ℕ) (ξ : PointDerivation k Hd), ξ ∈ principalCentralizer Pd →
      ξ ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k) →
      ∃ x ∈ Paired.grassmannianCohomology ρ γ a, Paired.IsLieAlgebraImage ρ γ
          P.toBorelTorus S β x ξ := by
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  have hinj : ∀ a n, CupTransfer.IsPushInjective γ a n :=
    CupTransfer.isPushInjective hG P.toBorelTorus hγ
  refine classes_of_levels hG hGd hdual hγ hwt hS hpair hIC hstep
    fun ι _ R b hRd hdeg T₀ wgt hT₀ => ⟨fun n => exists_detecting_vectors hG hGd hγ hwt hS hRd hdeg
      hT₀ (fun _ x hx => restrictsAt_of_mem_grassmannianCohomology hG P.toBorelTorus ρ hγ hx) n,
    fun q n => hT₀.exists_count hG hGd hγ hwt hS hRd hdeg hinj q n,
    fun a Q n y _ => hT₀.exists_split hG hdual hγ hRd hinj a Q n y⟩

end SatakePackage.SatakeTheory

end
