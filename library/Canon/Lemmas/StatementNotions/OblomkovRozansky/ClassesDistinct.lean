/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Linear
import Canon.OblomkovRozansky.Generators

/-!
# The crossings of two strands are not isomorphic to the unit

The scaling element fixes the origin of `𝒳_2`, so the values there of maps and homotopies keep its
eigenvalues.  The bottom of a crossing has an eigenvalue that the unit does not have, and no other
vector of the crossing has it, so it cannot be zero up to homotopy.

## Main results

* `OblomkovRozansky.ClassesDistinct.isEmpty_iso_crossing_unit`.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization

namespace OblomkovRozansky.ClassesDistinct

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- At no generators a form times a generator vanishes. -/
theorem formsExt_apply_empty {I Z V : Type} [LinearOrder I] [AddCommGroup V] [Module ℂ V] (a : I)
    (m : Finset I → Z → V) : Forms.ext a m ∅ = 0 := by
  funext z
  simp [Forms.ext, Forms.mul,
    Forms.single]

/-- At no generators a field acts by its component there. -/
theorem act_apply_empty {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) (z : S.Point) :
    S.act σ σ' f m ∅ z = f ∅ z (m ∅ z) := by
  simp [BorelSpace.act, Forms.mul]

/-- At no generators the total operator is the differential. -/
theorem total_apply_empty (X : MixedFactorization S F)
    (m : Finset (Root n ℓ) → S.Point → X.carrier) (z : S.Point) :
    X.total m ∅ z = X.diff ∅ z (m ∅ z) := by
  simp [EquivariantFactorization.total, BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn,
    BorelSpace.bracketForm, formsExt_apply_empty, act_apply_empty, Finset.sum_apply]

/-- A vector in a basis of eigenvectors has no coordinate at another eigenvalue. -/
theorem eq_smul_of_eigen {I W : Type} [AddCommGroup W] [Module ℂ W] (e : Module.Basis I ℂ W)
    {f : W →ₗ[ℂ] W} {c : I → ℂ} (hf : ∀ A, f (e A) = c A • e A) {v : W} {d : ℂ}
    (hd : f v = d • v) (A : I) (hA : c A ≠ d) : e.repr v A = 0 := by
  have h : e.coord A ∘ₗ f = c A • e.coord A := e.ext fun B => by
    rcases eq_or_ne B A with rfl | hB
    · simp [hf]
    · simp [hf, hB]
  have h2 := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply, hd, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h2
  by_contra h0
  exact hA (mul_right_cancel₀ h0 h2).symm

/-- An eigenvalue at a fixed point that one vector of a basis has and no vector of the other
factorization separates two factorizations. -/
theorem isEmpty_iso_of_eigenvalue {X U : MixedFactorization S F} {I J : Type}
    (b : Module.Basis I ℂ X.carrier) (u : Module.Basis J ℂ U.carrier) {s : StrongGroup G n ℓ}
    (hs : s.2.2.2 = 1) {z : S.Point} (hz : strongIncl G n ℓ s • z = z) {c : I → ℂ} {d : J → ℂ}
    (hc : ∀ A, X.rep (strongIncl G n ℓ s) (b A) = c A • b A)
    (hd : ∀ A, U.rep (strongIncl G n ℓ s) (u A) = d A • u A) {A₀ : I} {ε : ℂ} (hε : ε ≠ 0)
    (hp : X.sign (b A₀) = ε • b A₀) (hA : ∀ A, A ≠ A₀ → c A ≠ c A₀) (hB : ∀ A, d A ≠ c A₀) :
    IsEmpty ((Quotient.functor (homotopic (S := S) (F := F))).obj X ≅
      (Quotient.functor homotopic).obj U) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨f, hf⟩ := (Quotient.functor _).map_surjective i.hom
  obtain ⟨g, hg⟩ := (Quotient.functor _).map_surjective i.inv
  have hfg : homotopic (f ≫ g) (𝟙 X) :=
    (Quotient.functor_map_eq_iff _ _ _).1 (by rw [Functor.map_comp, hf, hg, i.hom_inv_id,
      CategoryTheory.Functor.map_id])
  obtain ⟨h, hh, e⟩ := hfg
  -- the values at the fixed point keep the eigenvalue
  have heig : ∀ {W' : Type} [AddCommGroup W'] [Module ℂ W']
      {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}
      {k : S.Field X.carrier W'}, S.IsHomogeneous X.rep X.sign ρ' σ' p k →
      ρ' (strongIncl G n ℓ s) (k ∅ z (b A₀)) = c A₀ • k ∅ z (b A₀) := fun {_ _ _ _ _ _ k} hk => by
    have h0 := hk.equivariant s ∅ z (b A₀)
    rw [hz, hc, map_smul] at h0
    simpa [hs] using h0.symm
  have hw : f.field ∅ z (b A₀) = 0 := u.repr.injective (Finsupp.ext fun A => by
    simpa using eq_smul_of_eigen u hd (heig f.homogeneous) A (hB A))
  -- an odd image of the vector in its own factorization vanishes
  have hodd : ∀ (p : ℤ) (k : S.Field X.carrier X.carrier), Odd p →
      S.IsHomogeneous X.rep X.sign X.rep X.sign p k → k ∅ z (b A₀) = 0 := by
    intro p k hp' hk
    have hline : k ∅ z (b A₀) = b.repr (k ∅ z (b A₀)) A₀ • b A₀ :=
      b.repr.injective (Finsupp.ext fun A => by
        by_cases hA' : A = A₀
        · subst hA'; simp
        · rw [eq_smul_of_eigen b hc (heig hk) A (hA A hA'), map_smul, b.repr_self,
            Finsupp.smul_single, Finsupp.single_eq_of_ne hA'])
    have h1 := hk.parity ∅ z (b A₀)
    rw [hp, map_smul, hline, map_smul, hp] at h1
    simp only [Finset.card_empty, Nat.cast_zero, add_zero, hp'.neg_one_zpow] at h1
    have h2 := congrArg (fun w => b.repr w A₀) h1
    simp at h2
    rw [hline, (mul_eq_zero.1 (show b.repr (k ∅ z (b A₀)) A₀ * ε = 0 by
      linear_combination (1 / 2 : ℂ) * h2)).resolve_right hε, zero_smul]
  have h0 := congrFun (congrFun (e _ (BorelSpace.single_mem_cochains (S := S) ∅
    (const_mem_regularMaps (b A₀)))) ∅) z
  simp only [Pi.add_apply, act_apply_empty, total_apply_empty, Pi.sub_apply, comp_field,
    EquivariantFactorization.id_field, Forms.single_apply_self,
    hodd (-1) h (by decide) hh, hodd 1 X.diff odd_one X.homogeneous, map_zero, add_zero,
    LinearMap.sub_apply] at h0
  simp [BorelSpace.compField, BorelSpace.idField, Forms.mul,
    Forms.single, hw] at h0
  exact b.ne_zero A₀ h0

/-- The scaling element used to separate a crossing from the unit. -/
def doublingElement : StrongGroup (GL (Fin 2) ℂ) 2 2 :=
  (1, 1, Units.mk0 2 two_ne_zero, 1)

/-- The origin of `𝒳_2`. -/
def twoStrandOrigin : (configurationSpace 2 2).Point :=
  ⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩

theorem doublingElement_smul :
    strongIncl (GL (Fin 2) ℂ) 2 2 doublingElement • twoStrandOrigin = twoStrandOrigin := by
  show strongIncl (GL (Fin 2) ℂ) 2 2 doublingElement •
      (⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩ : ConfigPoint 2 2) = _
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · rw [smul_X]; simp [twoStrandOrigin]
  · rw [smul_g]; simp [doublingElement, twoStrandOrigin, strongIncl]
  · rw [smul_Y]; simp [twoStrandOrigin]

theorem rootSets_two (A : Finset (Root 2 2)) :
    A = ∅ ∨ A = {⟨0, 0, 1, by decide⟩} ∨ A = {⟨1, 0, 1, by decide⟩} ∨
      A = {⟨0, 0, 1, by decide⟩, ⟨1, 0, 1, by decide⟩} := by
  revert A
  decide

/-- Neither crossing of two strands is isomorphic to the unit in the homotopy category. -/
theorem isEmpty_iso_crossing_unit
    {X U : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (hX : IsNegativeCrossing (n := 2) ⟨0, by decide⟩ X ∨
      IsPositiveCrossing (n := 2) ⟨0, by decide⟩ X) (hU : IsUnitFactorization U) :
    IsEmpty ((Quotient.functor (homotopic (S := configurationSpace 2 2) (F := potential 2))).obj X ≅
      (Quotient.functor homotopic).obj U) := by
  let s := doublingElement
  obtain ⟨b, hp, c, hc, hc0, hc1⟩ : ∃ b : Module.Basis (Finset (Root 2 2)) ℂ X.carrier,
      (∀ A, X.sign (b A) = (-1 : ℂ) ^ (lowerCount 2 + 1 + A.card) • b A) ∧
      ∃ c : Finset (Root 2 2) → ℂ, (∀ A, X.rep (strongIncl _ 2 2 s) (b A) = c A • b A) ∧
        c ∅ = 1 / 8 ∧ ∀ A, A ≠ ∅ → c A ≠ 1 / 8 := by
    rcases hX with ⟨b, hb, hp, -⟩ | ⟨b, hb, hp, -⟩ <;>
      refine ⟨b, hp, _, fun A => hb s A, ?_, fun A hA => ?_⟩ <;>
      first
        | (rcases rootSets_two A with rfl | rfl | rfl | rfl <;>
            simp [positiveBottom, crossingBottom, unitBottom, crossingRowWeight, unitRowWeight,
              crossingRoot, leftStrand, rightStrand, lowerCount, s, doublingElement,
              Root.ext_iff] at hA ⊢ <;>
            norm_num)
        | (simp [positiveBottom, crossingBottom, unitBottom, lowerCount, s, doublingElement]
           norm_num)
  obtain ⟨u, d, hu, hd⟩ : ∃ u : Module.Basis (Finset (Root 2 2)) ℂ U.carrier,
      ∃ d : Finset (Root 2 2) → ℂ, (∀ A, U.rep (strongIncl _ 2 2 s) (u A) = d A • u A) ∧
        ∀ A, d A ≠ 1 / 8 := by
    obtain ⟨u, hu, -⟩ := hU
    refine ⟨u, _, fun A => hu s A, fun A => ?_⟩
    rcases rootSets_two A with rfl | rfl | rfl | rfl <;>
      simp [unitBottom, unitRowWeight, lowerCount, s, doublingElement, Root.ext_iff] <;> norm_num
  exact isEmpty_iso_of_eigenvalue b u rfl doublingElement_smul hc hu (by simp) (hp ∅)
    (by simpa only [hc0] using hc1) (by simpa only [hc0] using hd)

end OblomkovRozansky.ClassesDistinct
