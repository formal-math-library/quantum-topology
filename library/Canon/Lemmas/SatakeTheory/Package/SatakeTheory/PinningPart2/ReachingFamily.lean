import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaReaches
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.TopFamilyCocharacters
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.TopFamilyExists

/-!
# Lowest vectors of a cofinal family of reaching cocharacters

For a pinned dual group and a functor that takes the irreducible representation of highest weight
`μ` to the intersection cohomology of `μ`, there is a family of lowest vectors of irreducible
representations whose highest weights are reaching cocharacters, one sequence in each class modulo
the coroots, cofinal in each class, as soon as adding a quasi-minuscule cocharacter keeps reaching.

## Main results

* `SatakeTheory.IsReachingFamily`: such a family.
* `SatakeTheory.exists_isReachingFamily`
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

open ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {ι : Type u} [Fintype ι]
  {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base}

/-- The vectors of `T₀` are lowest lines of irreducible representations of highest weights `wgt`,
which go to intersection cohomology, reach, differ modulo the coroots and are cofinal. -/
structure IsReachingFamily (ρ : MatrixRealisation k H) (P : Pinning k H X)
    (Pd : Pinning k Hd (Module.Dual ℤ X)) (S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus)
    (T₀ : TopFamily.{u, v} Pd b) (wgt : T₀.Idx → ℕ → Module.Dual ℤ X) : Prop where
  simple : ∀ q n, Simple (T₀.obj q n)
  isHighestWeight : ∀ q n, Pd.IsHighestWeight (T₀.obj q n) (wgt q n)
  isDominant : ∀ q n, P.IsDominant (wgt q n).toAddMonoidHom
  isLowestLine : ∀ q n,
    IsLowestLine Pd.torus b (T₀.obj q n) (T₀.base q + n • T₀.ν) (T₀.vec q n)
  isSystem : ∀ q n, ρ.IsIntersectionCohomologySystem P.toBorelTorus (wgt q n).toAddMonoidHom
    (S.obj (T₀.obj q n))
  reaches : ∀ q n, ReachesSchubert ρ P.toBorelTorus (wgt q n).toAddMonoidHom
  eq_of_sub_mem : ∀ {q q'} (n m : ℕ),
    wgt q n - wgt q' m ∈ AddSubgroup.closure (R.root '' b.support) → q = q'
  cofinal : ∀ F : Finset (X →+ ℤ), ∃ (Q : Finset T₀.Idx) (n₀ : ℕ), ∀ y ∈ F, ∃ q ∈ Q,
    ∀ n, n₀ ≤ n → P.DominanceLE y (wgt q n).toAddMonoidHom

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  [Algebra.FiniteType k Hd] (hG : IsReductive k H) (hGd : IsReductive k Hd)
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)} (hdual : P.IsDual Pd)
  {ρ : MatrixRealisation k H} {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus}

omit [Fintype ι] in
include hG hGd hdual in
/-- **Reaching families exist when adding a quasi-minuscule cocharacter keeps reaching.** -/
theorem exists_isReachingFamily
    (hIC : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
      Simple V → Pd.IsHighestWeight V l →
        ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V))
    (hstep : ∀ θ μ : X →+ ℤ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → ReachesSchubert ρ P.toBorelTorus μ →
        ReachesSchubert ρ P.toBorelTorus (θ + μ)) :
    ∃ (ι : Type u) (_ : Fintype ι) (R : RootDatum ι (Module.Dual ℤ X) X) (b : R.Base),
      Pd.HasBasedRootDatum R b ∧ evalDegree k P.twoRho = twoRhoCheckMap k b ∧
      ∃ (T₀ : TopFamily.{u, u} Pd b) (wgt : T₀.Idx → ℕ → Module.Dual ℤ X),
        IsReachingFamily ρ P Pd S T₀ wgt := by
  classical
  obtain ⟨ι, _, R, b, hRd, hdeg, μ, L, hμ, hL, hLdom, hLcl, hLJ, hcof⟩ :=
    exists_topFamilyCocharacters hG hdual
  obtain ⟨_, ι₀, _, R₀, _, ⟨F₀⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hGd hRd
  obtain ⟨F⟩ := RootDecomposition.exists_ofHasBasedRootDatum F₀ hRd
  obtain ⟨b', T, hb', -, hT⟩ := F.exists_triangularFrame_borelLie (P := Pd.toBorelTorus)
  obtain rfl : b' = b := by
    have h : b'.support = b.support := Finset.coe_injective
      (R.root.injective.image_injective (hb'.image_support.trans hRd.image_support.symm))
    cases b'
    cases b
    obtain rfl := h
    rfl
  obtain ⟨T₀, e, hT₀⟩ := exists_topFamily T μ (fun q => (hμ q).2.2.2)
    (fun x => ⟨QuotientAddGroup.mk x,
      QuotientAddGroup.eq_iff_sub_mem.1 (hμ (QuotientAddGroup.mk x)).1⟩)
    hLdom hLcl hLJ
  let p : Module.Dual ℤ X → Prop := fun l => ReachesSchubert ρ P.toBorelTorus l.toAddMonoidHom
  let dom : Module.Dual ℤ X → Prop := fun l => P.IsDominant l.toAddMonoidHom
  have hadd : ∀ θ ∈ L, ∀ l, dom l → dom (θ + l) := fun θ hθ l hl α hα => by
    simpa using add_nonneg ((hL θ hθ).2.1 α hα) (hl α hα)
  have hreach : ∀ q (n : ℕ), p (μ q + n • L.sum) := fun q n =>
    forall_add_nsmul_sum p dom L hadd (fun θ hθ l hl h =>
      hstep θ.toAddMonoidHom l.toAddMonoidHom (hL θ hθ).1 (hL θ hθ).2.1 (hL θ hθ).2.2.1
        (hL θ hθ).2.2.2 hl h)
      (reachesSchubert_of_minimal hG P.toBorelTorus ρ (hμ q).2.1 (hμ q).2.2.1) (hμ q).2.1 n
  have hdomn : ∀ q (n : ℕ), dom (μ q + n • L.sum) := fun q n =>
    forall_add_nsmul_sum dom dom L hadd (fun θ hθ l hl _ => hadd θ hθ l hl) (hμ q).2.1 (hμ q).2.1 n
  have hhw : ∀ q n, Pd.IsHighestWeight (T₀.obj q n) (μ (e q) + n • L.sum) := fun q n => by
    obtain ⟨u, hu, hu0⟩ := (hT₀ q n).2.1
    exact (BorelTorus.isHighestWeight_iff hT).2 ⟨u, hu, hu0⟩
  refine ⟨ι, inferInstance, R, b', hRd, hdeg, T₀, fun q n => μ (e q) + n • L.sum,
    fun q n => (hT₀ q n).1, hhw, fun q n => hdomn (e q) n, fun q n => (hT₀ q n).2.2,
    fun q n => hIC _ (hdomn (e q) n) _ (hT₀ q n).1 (hhw q n), fun q n => hreach (e q) n,
    fun {q q'} n m h => ?_, fun F => ?_⟩
  · refine e.injective ?_
    rw [← (hμ (e q)).1, ← (hμ (e q')).1, QuotientAddGroup.eq_iff_sub_mem]
    convert add_mem h (sub_mem (nsmul_mem hLcl m) (nsmul_mem hLcl n)) using 1
    abel
  · obtain ⟨Q, n₀, hQ⟩ := hcof F
    refine ⟨Q.image e.symm, n₀, fun y hy => ?_⟩
    obtain ⟨q, hq, -, hle⟩ := hQ y hy
    exact ⟨e.symm q, Finset.mem_image_of_mem _ hq, by simpa using hle⟩

end SatakePackage.SatakeTheory

end
