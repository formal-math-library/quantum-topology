import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Levels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.Gysin

/-!
# Families of classes of the levels that restrict into one another

In a lattice model a family of classes, each the restriction of the next along the inclusion of
levels, is a class on the affine Grassmannian. Where pushing extensions to the higher levels is
injective, every class of a level is a member of such a family.

## Main results

* `SatakeTheory.CupTransfer.mem_grassmannianCohomology_of_restricts`
* `SatakeTheory.CupTransfer.exists_mem_grassmannianCohomology_eq`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.SatakeTheory.CupTransfer

open _root_.SatakeTheory

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}

omit [CharZero k] in
/-- The inclusion takes the points of the part of a level into that of the next. -/
theorem mem_grassmannianPart_succ (n : ℕ) :
    ∀ x ∈ grassmannianPart ρ n, (ρ.ambientInclusion n k).left x ∈ grassmannianPart ρ (n + 1) :=
  fun x hx => image_grassmannianPart_subset ρ n ⟨x, hx, rfl⟩

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)) {a : ℕ}

/-- The class of a level is the restriction of that of the next. -/
abbrev RestrictsAt (n : ℕ)
    (c : Paired.closedCohomology (ρ.latticeAmbient n k) (isClosed_grassmannianPart ρ n) a)
    (c' : Paired.closedCohomology (ρ.latticeAmbient (n + 1) k)
        (isClosed_grassmannianPart ρ (n + 1)) a) :
    Prop :=
  letI := ρ.isClosedImmersion_ambientInclusion n k
  Restricts (ρ.ambientInclusion n k) (isClosed_grassmannianPart ρ n)
    (isClosed_grassmannianPart ρ (n + 1)) (mem_grassmannianPart_succ n) (γ n) c c'

/-- Pushing extensions of the part of level `n` to the next level is injective. -/
abbrev IsPushInjective (a n : ℕ) : Prop :=
  letI := ρ.isClosedImmersion_ambientInclusion n k
  IsPushInjectiveAlong (k := k) (F := pushforwardDModule (ρ.ambientInclusion n k))
    (fun p => gysinClassPart (γ n) (p + d n) p) (supportComparison (ρ.ambientInclusion n k)
      (isClosed_grassmannianPart ρ n) (isClosed_grassmannianPart ρ (n + 1))
      (mem_grassmannianPart_succ n)) IsHolonomicDModule a

variable {γ} (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- **A family of classes each restricting the next is a class on the affine Grassmannian.** -/
theorem mem_grassmannianCohomology_of_restricts {x : Paired.LevelClasses ρ a}
    (hx : ∀ n, RestrictsAt γ n (x n) (x (n + 1))) : x ∈ Paired.grassmannianCohomology ρ γ a := by
  intro n M hM hV e h
  have := ρ.isClosedImmersion_ambientInclusion n k
  exact ⟨cupLinear hM hV (x n) e h, (isCupProduct_iff_eq_cupLinear hM hV _ _ _).2 rfl,
    isCupProduct_gysinMap (ρ.ambientInclusion n k) (isClosed_grassmannianPart ρ n)
      (isClosed_grassmannianPart ρ (n + 1)) (mem_grassmannianPart_succ n) (hγ n) (hx n) hM
      (fun z hz => Semipurity.isZero_stalkAb_of_isZeroOn
        (hV ⟨(grassmannianPart ρ n)ᶜ, (isClosed_grassmannianPart ρ n).isOpen_compl⟩
          disjoint_compl_left) (x := z) hz)
      ((isCupProduct_iff_eq_cupLinear hM hV (x n) h _).2 rfl)⟩

include hγ in
/-- Every class of a level is that of a family restricting downwards. -/
theorem exists_family_restricts_below (m : ℕ)
    (c : Paired.closedCohomology (ρ.latticeAmbient m k) (isClosed_grassmannianPart ρ m) a) :
    ∃ x : Paired.LevelClasses ρ a, x m = c ∧ ∀ n < m, RestrictsAt γ n (x n) (x (n + 1)) := by
  induction m with
  | zero => exact ⟨Function.update 0 0 c, Function.update_self _ _ _, fun n hn => by omega⟩
  | succ m ih =>
    have := ρ.isClosedImmersion_ambientInclusion m k
    obtain ⟨c₀, hc₀, -⟩ := exists_restricts (ρ.ambientInclusion m k)
      (isClosed_grassmannianPart ρ m) (isClosed_grassmannianPart ρ (m + 1))
      (mem_grassmannianPart_succ m) (hγ m) c
    obtain ⟨x, hxm, hx⟩ := ih c₀
    refine ⟨Function.update x (m + 1) c, Function.update_self _ _ _, fun n hn => ?_⟩
    rw [Function.update_of_ne (show n ≠ m + 1 by omega)]
    rcases Nat.lt_or_ge n m with h | h
    · rw [Function.update_of_ne (show n + 1 ≠ m + 1 by omega)]
      exact hx n h
    · obtain rfl : n = m := by omega
      rw [Function.update_self, hxm]
      exact hc₀

include hγ in
/-- **Every class of a level extends to the affine Grassmannian**, when pushing extensions from
that level upwards is injective. -/
theorem exists_mem_grassmannianCohomology_eq (m : ℕ) (hinj : ∀ n, m ≤ n → IsPushInjective γ a n)
    (c : Paired.closedCohomology (ρ.latticeAmbient m k) (isClosed_grassmannianPart ρ m) a) :
    ∃ x ∈ Paired.grassmannianCohomology ρ γ a, x m = c := by
  obtain ⟨x₀, hx₀m, hx₀⟩ := exists_family_restricts_below hγ m c
  have step : ∀ (n : ℕ), m ≤ n → ∀ y : Paired.LevelClasses ρ a,
      ∃ c', RestrictsAt γ n (y n) c' := fun n hn y => by
    have := ρ.isClosedImmersion_ambientInclusion n k
    exact exists_extends (ρ.ambientInclusion n k) (isClosed_grassmannianPart ρ n)
      (isClosed_grassmannianPart ρ (n + 1)) (mem_grassmannianPart_succ n) (hγ n) (y n) (hinj n hn)
  choose up hup using step
  let F : ℕ → Paired.LevelClasses ρ a := fun j => Nat.rec x₀
    (fun j y => Function.update y (m + j + 1) (up (m + j) (Nat.le_add_right m j) y)) j
  have hF : ∀ j i n, n ≤ m + j → F (j + i) n = F j n := fun j i n hn => by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (Function.update_of_ne (show n ≠ m + (j + i) + 1 by omega) _ _).trans ih
  have hrel : ∀ n, RestrictsAt γ n (F n n) (F (n + 1) (n + 1)) := fun n => by
    rcases Nat.lt_or_ge n m with h | h
    · have h₁ := hF 0 n n (by omega)
      have h₂ := hF 0 (n + 1) (n + 1) (by omega)
      rw [zero_add] at h₁ h₂
      rw [h₁, h₂]
      exact hx₀ n h
    · obtain ⟨j, rfl⟩ : ∃ j, n = m + j := ⟨n - m, by omega⟩
      have h₁ := hF j m (m + j) le_rfl
      have h₂ := hF (j + 1) m (m + j + 1) (by omega)
      rw [add_comm j m] at h₁
      rw [show j + 1 + m = m + j + 1 by omega] at h₂
      rw [h₁, h₂]
      have h₃ : F (j + 1) (m + j + 1) = up (m + j) (Nat.le_add_right m j) (F j) :=
        Function.update_self _ _ _
      rw [h₃]
      exact hup (m + j) _ (F j)
  refine ⟨fun n => F n n, mem_grassmannianCohomology_of_restricts hγ hrel, ?_⟩
  have h := hF 0 m m (by omega)
  rw [zero_add] at h
  exact h.trans hx₀m

end SatakePackage.SatakeTheory.CupTransfer

end
