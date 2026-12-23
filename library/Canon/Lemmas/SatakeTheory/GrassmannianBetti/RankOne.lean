import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FrameDecomposition
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.LanglandsSatake.AdjointRealisation
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsStatement.Satake.InclusionExact
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Frame
import Canon.Lemmas.RootSystem.ReductiveExamples
import Canon.Lemmas.SatakeTheory.GrassmannianBetti.Limit

/-!
# The Betti numbers of the affine Grassmannian in rank one

The groups `SL₂` and `PGL₂` have the characters `ℤ` and the positive roots `2` and `1`. The affine
Grassmannian of the first has one class in each even degree, as the loop space of the
three-sphere, and that of the second, which has two components, has two.

## Main results

* `SatakeTheory.finrank_grassmannianCohomology_slTwo`: one class in each even degree.
* `SatakeTheory.finrank_grassmannianCohomology_pglTwo`: two classes in each even degree.
* `SatakeTheory.exists_borelTorus_rankOne`, `SatakeTheory.exists_model_isFundamentalClass`: these groups
  exist, and every reductive group has a lattice model with fundamental classes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation HopfAlgebra

namespace SatakeTheory

section Examples

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

/-- A connected reductive group of rank one with a given positive root. -/
theorem exists_borelTorus_rankOne (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {r c : ℤ}
    (h : r * c = 2) :
    ∃ (H : Type) (_ : CommRing H) (_ : HopfAlgebra k H), HopfAlgebra.IsReductive k H ∧
      ConnectedSpace (PrimeSpectrum H) ∧ ∃ P : BorelTorus k H ℤ, P.positiveRoots = {r} := by
  let b := IntegralRootDatum.rankOneBase r c h
  have hconn : ConnectedSpace (PrimeSpectrum (b.FunctionRing k)) :=
    RootPairing.Base.FunctionRing.connectedSpace
  let T := RootPairing.Base.FunctionRing.triangularFrame k b
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  refine ⟨b.FunctionRing k, _, _, T.isReductive, hconn, F.toBorelTorus F.minimal_isTorus_ker b, ?_⟩
  rw [RootDecomposition.positiveRoots_eq (P := F.toBorelTorus F.minimal_isTorus_ker b) F rfl]
  obtain ⟨ht, hf⟩ := IntegralRootDatum.rankOneBase_isPos r c h
  ext x
  simp [Bool.exists_bool, b, ht, hf, IntegralRootDatum.rankOne_root, eq_comm]

end Examples

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {H : Type} [CommRing H]
  [HopfAlgebra k H]

omit [CharZero k] in
/-- The dimension of the Iwahori orbit of a translation with one positive root. -/
theorem iwahoriDim_zmultiplesHom (P : BorelTorus k H ℤ) {r : ℤ} (hr : P.positiveRoots = {r})
    (n : ℤ) :
    iwahoriDim P (zmultiplesHom ℤ n) = if r * n < 0 then -(r * n) - 1 else r * n := by
  rw [iwahoriDim, hr, finsum_mem_singleton, zmultiplesHom_apply, smul_eq_mul]

/-- A reductive group has a lattice model with fundamental classes of the inclusions of levels. -/
theorem exists_model_isFundamentalClass (hG : HopfAlgebra.IsReductive k H) :
    ∃ (ρ : MatrixRealisation k H)
      (_ : ∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (_ : ∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (d : ℕ → ℕ) (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (structureModule (ρ.latticeAmbient n k))) (d n)),
      ∀ n, IsFundamentalClass (γ n) := by
  obtain ⟨ρ, -⟩ := LanglandsSatake.exists_isAdjointRepresentation_of_isReductive hG
  have h₁ n := ρ.preservesFiniteLimits_pushforward_ambientInclusion n
  have h₂ n := ρ.preservesFiniteColimits_pushforward_ambientInclusion n
  choose d γ hγ using fun n => ρ.exists_isFundamentalClass_ambientInclusion n
  exact ⟨ρ, h₁, h₂, d, γ, hγ⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (P : BorelTorus k H ℤ) {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n)) (a : ℕ)

include hG hγ

/-- The Betti numbers of the affine Grassmannian in rank one, counted by integers. -/
theorem finrank_grassmannianCohomology_rankOne {r : ℤ} (hr : P.positiveRoots = {r}) :
    Module.finrank k (Paired.grassmannianCohomology ρ γ a) =
      {n : ℤ | (a : ℤ) = 2 * if r * n < 0 then -(r * n) - 1 else r * n}.ncard := by
  rw [finrank_grassmannianCohomology hG P hγ, ← Set.ncard_image_of_injective _
    (zmultiplesHom ℤ).symm.injective, Equiv.image_symm_eq_preimage]
  congr 1
  ext n
  simp [iwahoriDim_zmultiplesHom P hr]

/-- **The affine Grassmannian of `SL₂` has one class in each even degree.** -/
theorem finrank_grassmannianCohomology_slTwo (hP : P.positiveRoots = {2}) :
    Module.finrank k (Paired.grassmannianCohomology ρ γ a) = if Even a then 1 else 0 := by
  rw [finrank_grassmannianCohomology_rankOne hG P hγ a hP]
  split_ifs with ha
  · obtain ⟨m, rfl⟩ := ha
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · refine Set.ncard_eq_one.2 ⟨i, Set.ext fun n => ?_⟩
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      split_ifs <;> omega
    · refine Set.ncard_eq_one.2 ⟨-(i + 1), Set.ext fun n => ?_⟩
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      split_ifs <;> omega
  · rw [Set.eq_empty_of_forall_notMem (s := {n : ℤ | _}) fun n hn => ha ?_, Set.ncard_empty]
    rw [Set.mem_ofPred_eq] at hn
    exact (Int.even_coe_nat a).1 (hn ▸ even_two_mul _)

/-- **The affine Grassmannian of `PGL₂` has two classes in each even degree.** -/
theorem finrank_grassmannianCohomology_pglTwo (hP : P.positiveRoots = {1}) :
    Module.finrank k (Paired.grassmannianCohomology ρ γ a) = if Even a then 2 else 0 := by
  rw [finrank_grassmannianCohomology_rankOne hG P hγ a hP]
  split_ifs with ha
  · obtain ⟨m, rfl⟩ := ha
    refine Set.ncard_eq_two.2 ⟨m, -(m + 1), by omega, Set.ext fun n => ?_⟩
    rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs <;> omega
  · rw [Set.eq_empty_of_forall_notMem (s := {n : ℤ | _}) fun n hn => ha ?_, Set.ncard_empty]
    rw [Set.mem_ofPred_eq] at hn
    exact (Int.even_coe_nat a).1 (hn ▸ even_two_mul _)

end SatakeTheory

end
