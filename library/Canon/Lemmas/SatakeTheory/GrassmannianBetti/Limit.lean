import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.SatakeTheory.GrassmannianBetti.Parts
import Canon.Lemmas.SatakeTheory.PinningPart2.CupFaithfulLevels
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.LevelInjective

/-!
# Betti numbers of the affine Grassmannian

For a connected reductive group every class of a level is that of a class on the affine
Grassmannian, and a class that vanishes on a level vanishes on the smaller ones. So the cohomology
of the affine Grassmannian is the limit of that of its levels, and it has in degree `a` one
dimension for each translation `t^l` whose Iwahori orbit has dimension `a / 2`.

## Main results

* `SatakeTheory.surjective_levelEval`: every class of a level extends.
* `SatakeTheory.finrank_grassmannianCohomology`: the Betti numbers of the affine Grassmannian.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation HopfAlgebra

namespace SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)) (a : ℕ)

/-- The class of a level of a class on the affine Grassmannian. -/
def levelEval (n : ℕ) : Paired.grassmannianCohomology ρ γ a →ₗ[k]
    Paired.closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a :=
  (LinearMap.proj (R := k) (φ := fun n =>
    Paired.closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a) n).comp
    (Paired.grassmannianCohomology ρ γ a).subtype

variable {γ a}

theorem levelEval_apply (n : ℕ) (x : Paired.grassmannianCohomology ρ γ a) :
    levelEval γ a n x = x.1 n := rfl

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG P hγ

/-- Every class of a level is that of a class on the affine Grassmannian. -/
theorem surjective_levelEval (n : ℕ) : Function.Surjective (levelEval γ a n) := fun c => by
  obtain ⟨x, hx, h⟩ := CupTransfer.exists_mem_grassmannianCohomology_of_level hG P hγ n c
  exact ⟨⟨x, hx⟩, h⟩

/-- A class on the affine Grassmannian that vanishes on a level vanishes on the one before. -/
theorem ker_levelEval_succ_le (n : ℕ) :
    LinearMap.ker (levelEval γ a (n + 1)) ≤ LinearMap.ker (levelEval γ a n) := fun x hx => by
  have := ρ.isClosedImmersion_ambientInclusion n k
  have h := restrictsAt_of_mem_grassmannianCohomology hG P ρ hγ x.2 n
  have h₀ := restrictsAt_of_mem_grassmannianCohomology hG P ρ hγ
    (Submodule.zero_mem (Paired.grassmannianCohomology ρ γ a)) n
  rw [LinearMap.mem_ker, levelEval_apply] at hx ⊢
  rw [hx] at h
  exact (CupTransfer.exists_restricts (ρ.ambientInclusion n k)
    (isClosed_grassmannianPart ρ n) (isClosed_grassmannianPart ρ (n + 1))
    (CupTransfer.mem_grassmannianPart_succ n) (hγ n) 0).unique h h₀

/-- Where two consecutive levels have the same Betti number, a class that vanishes on the smaller
one vanishes on the larger one. -/
theorem ker_levelEval_succ_eq {n : ℕ}
    (h : Module.finrank k
        (Paired.closedCohomology (ρ.latticeAmbient (n + 1) k)
            (isClosed_grassmannianPart ρ (n + 1)) a) =
      Module.finrank k
        (Paired.closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a)) :
    LinearMap.ker (levelEval γ a (n + 1)) = LinearMap.ker (levelEval γ a n) := by
  have hle := ker_levelEval_succ_le (a := a) hG P hγ n
  have e := fun n => (levelEval γ a n).quotKerEquivOfSurjective (surjective_levelEval hG P hγ n)
  have := fun n => (finrank_closedCohomology_grassmannianPart hG P ρ n a).1
  have := fun n => Module.Finite.equiv (e n).symm
  let f := Submodule.mapQ _ _ LinearMap.id (hle.trans_eq (Submodule.comap_id _).symm)
  have hf : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [(e _).finrank_eq, (e _).finrank_eq, h])).2
      fun y => Submodule.Quotient.induction_on _ y fun y => ⟨Submodule.Quotient.mk y, rfl⟩
  refine hle.antisymm fun x hx => (Submodule.Quotient.mk_eq_zero _).1 (hf ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 hx

omit hγ [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The translations of the degree `a` in the part of a level. -/
theorem finrank_level_eq (n : ℕ) (h : ∀ l : X →+ ℤ, (a : ℤ) = 2 * iwahoriDim P l →
    ρ.IsBounded n (P.loopPoint l)) :
    Module.finrank k (Paired.closedCohomology (ρ.latticeAmbient n k)
        (isClosed_grassmannianPart ρ n) a) =
      {l : X →+ ℤ | (a : ℤ) = 2 * iwahoriDim P l}.ncard := by
  rw [(finrank_closedCohomology_grassmannianPart hG P ρ n a).2]
  congr 1
  ext l
  exact ⟨fun hl => hl.2, fun hl => ⟨h l hl, hl⟩⟩

/-- When all translations of the degree `a` lie in a level, the classes of that level are those on
the affine Grassmannian. -/
theorem bijective_levelEval (n : ℕ) (h : ∀ l : X →+ ℤ, (a : ℤ) = 2 * iwahoriDim P l →
    ρ.IsBounded n (P.loopPoint l)) : Function.Bijective (levelEval γ a n) := by
  refine ⟨LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun x hx => ?_), surjective_levelEval hG P hγ n⟩
  have hup : ∀ i, n ≤ i → x ∈ LinearMap.ker (levelEval γ a i) := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base => exact hx
    | succ i hi ih =>
      have h₀ := finrank_level_eq hG P i fun l hl => (h l hl).mono hi
      have h₁ := finrank_level_eq hG P (i + 1) fun l hl => (h l hl).mono (hi.trans (Nat.le_succ i))
      rw [ker_levelEval_succ_eq hG P hγ (h₁.trans h₀.symm)]
      exact ih
  have hdown : Antitone fun i => LinearMap.ker (levelEval γ a i) :=
    antitone_nat_of_succ_le (ker_levelEval_succ_le hG P hγ)
  exact (Submodule.mem_bot k).2 (Subtype.ext (funext fun m =>
    hdown (le_max_right n m) (hup _ (le_max_left n m))))

/-- **The Betti numbers of the affine Grassmannian** of a connected reductive group: in degree `a`
one dimension for each translation whose Iwahori orbit has dimension `a / 2`, where both sides are
zero if these are infinitely many. -/
theorem finrank_grassmannianCohomology :
    Module.finrank k (Paired.grassmannianCohomology ρ γ a) =
      {l : X →+ ℤ | (a : ℤ) = 2 * iwahoriDim P l}.ncard := by
  let A := {l : X →+ ℤ | (a : ℤ) = 2 * iwahoriDim P l}
  have hlevel : ∀ s : Set (X →+ ℤ), s.Finite →
      ∃ n, ∀ l ∈ s, ρ.IsBounded n (P.loopPoint l) := fun s hs => by
    choose N hN using fun l => ρ.exists_isBounded (P.loopPoint l)
    obtain ⟨n, hn⟩ := (hs.image N).bddAbove
    exact ⟨n, fun l hl => (hN l).mono (hn ⟨l, hl, rfl⟩)⟩
  by_cases hA : A.Finite
  · obtain ⟨n, hn⟩ := hlevel A hA
    rw [← finrank_level_eq hG P n hn]
    exact (LinearEquiv.ofBijective _ (bijective_levelEval hG P hγ n hn)).finrank_eq
  · refine Eq.trans ?_ (Set.Infinite.ncard hA).symm
    by_contra hne
    have := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hne)
    obtain ⟨s, hsA, hs⟩ := Set.Infinite.exists_subset_card_eq hA
      (Module.finrank k (Paired.grassmannianCohomology ρ γ a) + 1)
    obtain ⟨n, hn⟩ := hlevel s s.finite_toSet
    have h := LinearMap.finrank_le_finrank_of_surjective (surjective_levelEval (a := a) hG P hγ n)
    rw [(finrank_closedCohomology_grassmannianPart hG P ρ n a).2] at h
    have hfin : {l : X →+ ℤ | ρ.IsBounded n (P.loopPoint l) ∧
        (a : ℤ) = 2 * iwahoriDim P l}.Finite :=
      (ρ.finite_setOf_isBounded_loopPoint hG P).subset fun l hl => hl.1
    have hsub : (s : Set (X →+ ℤ)) ⊆ {l : X →+ ℤ | ρ.IsBounded n (P.loopPoint l) ∧
        (a : ℤ) = 2 * iwahoriDim P l} := fun l hl => ⟨hn l hl, hsA hl⟩
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at hle
    omega

end SatakeTheory

end
