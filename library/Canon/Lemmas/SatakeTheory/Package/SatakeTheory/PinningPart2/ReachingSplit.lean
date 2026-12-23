import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelSplit
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ReachingFamily

/-!
# Independence of the values on the vectors of a reaching family

The weights of different members of a reaching family differ modulo the coroots, so their objects
have disjoint supports and the values of classes on their vectors are independent.

## Main results

* `SatakeTheory.toIntLinearMap_mem_closure_root`: the coroots in the lattice of the dual roots.
* `SatakeTheory.IsReachingFamily.exists_split`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CategoryTheory.FibreFunctor

open ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)} {ι : Type u} [Fintype ι]
  {R : RootDatum ι (Module.Dual ℤ X) X} {b : R.Base}

omit [Fintype ι] in
/-- **The lattice of the coroots is the lattice of the roots of a dual pinned group.** -/
theorem toIntLinearMap_mem_closure_root (hG : IsReductive k H) (hdual : P.IsDual Pd)
    (hRd : Pd.HasBasedRootDatum R b) {x : X →+ ℤ}
    (hx : x ∈ AddSubgroup.closure P.toBorelTorus.positiveCoroots) :
    x.toIntLinearMap ∈ AddSubgroup.closure (R.root '' b.support) := by
  obtain ⟨ι₀, _, R₀, b₀, hev, hR₀, hR₀d⟩ := hdual
  have := Fintype.ofFinite ι₀
  obtain ⟨-, -, hle⟩ := P.toBorelTorus.cocharacter_data hG hev hR₀
  have hsupp : (R₀.coroot '' b₀.support : Set (Module.Dual ℤ X)) = R.root '' b.support :=
    hR₀d.image_support.trans hRd.image_support.symm
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    rw [← hsupp]
    refine AddSubgroup.le_closure_toAddSubmonoid _ ?_
    simpa using hle 0 y.toIntLinearMap
      (show y - 0 ∈ AddSubmonoid.closure P.toBorelTorus.positiveCoroots by
        rw [sub_zero]
        exact AddSubmonoid.subset_closure hy)
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | neg y _ hy => exact neg_mem hy

variable {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus}
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- **The independence on the vectors of a reaching family.** -/
theorem IsReachingFamily.exists_split (hG : IsReductive k H) (hdual : P.IsDual Pd)
    (hγ : ∀ n, IsFundamentalClass (γ n)) (hRd : Pd.HasBasedRootDatum R b)
    (hinj : ∀ a n, CupTransfer.IsPushInjective γ a n) {T₀ : TopFamily.{u, u} Pd b}
    {wgt : T₀.Idx → ℕ → Module.Dual ℤ X} (hT₀ : IsReachingFamily ρ P Pd S T₀ wgt)
    (a : ℕ) (Q : Finset T₀.Idx) (n : ℕ) (y : T₀.Idx → Paired.LevelClasses ρ a) :
    ∃ z ∈ Paired.grassmannianCohomology ρ γ a, ∀ q ∈ Q, ∀ η η',
      Paired.IsActionOf ρ γ P.toBorelTorus z η → Paired.IsActionOf ρ γ P.toBorelTorus (y q) η' →
        conjEnd _ β η (T₀.obj q n) (T₀.vec q n) = conjEnd _ β η' (T₀.obj q n) (T₀.vec q n) :=
  SatakeTheory.exists_split hγ hG (hinj a) Q (fun q => T₀.obj q n) (fun q => T₀.vec q n)
    (fun q => (wgt q n).toAddMonoidHom) (fun q => hT₀.isDominant q n)
    (fun q q' h => hT₀.eq_of_sub_mem n n (by
      convert toIntLinearMap_mem_closure_root hG hdual hRd h using 1
      exact LinearMap.ext fun _ => rfl))
    (fun q => hT₀.isSystem q n) y

end SatakePackage.SatakeTheory

end
