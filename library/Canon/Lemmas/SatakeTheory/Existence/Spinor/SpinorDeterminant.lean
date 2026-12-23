import Canon.Lemmas.SatakeTheory.Existence.Spinor.MapDeterminant
import Canon.Lemmas.SatakeTheory.Existence.Spinor.VacuumCharacter

/-!
# Relative determinants of spinors

Let two lattices be Lagrangian submodules of one quadratic module, with dual systems at arbitrarily
small stages.  A spinor that moves one to the other has a determinant in their relative
determinant.  Multiplying the image of the vacuum by a scalar multiplies the determinant by its
square.

## Main definitions

* `SatakeTheory.IsPolarised`: the hypotheses on the two lattices.
* `SatakeTheory.IsSpinorDet`: an element is the determinant of a spinor.

## Main results

* `SatakeTheory.IsPolarised.exists_isSpinorDet`
* `SatakeTheory.IsSpinorDet.eq_sq_smul`
* `SatakeTheory.IsSpinorDet.exists_eq_smul`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open CliffordAlgebra QuadraticMap exteriorPower LanglandsStatement LanglandsStatement.RankedDet
  LanglandsSpectral

namespace SatakeTheory

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ V : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup V] [Module R V]

/-- Two lattices in a quadratic module whose agreeing pairs are the equal ones, the first being
Lagrangian with dual systems at arbitrarily small stages. -/
structure IsPolarised (Q : QuadraticForm R V) (j₀ : N₀ →ₗ[R] V) (j₁ : N₁ →ₗ[R] V) (J : Ideal A)
    (Γ : Submodule A (N₀ × N₁)) : Prop where
  injective₀ : Function.Injective j₀
  injective₁ : Function.Injective j₁
  mem_iff : ∀ p, p ∈ Γ ↔ j₀ p.1 = j₁ p.2
  isLagrangian : IsLagrangian Q (LinearMap.range j₀)
  directed : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1
  nonempty : Nonempty (Stage R J Γ)
  exists_system : ∀ (s : Stage R J Γ) (F : Finset V), ∃ t : Stage R J Γ, t.1.1 ≤ s.1.1 ∧
    ∃ (e : Fin t.1.2 → N₀) (f : Fin t.1.2 → V),
      IsDualSystem Q (LinearMap.range j₀) (fun i => j₀ (e i)) f ∧
      (∀ x ∈ F, x ∈ LinearMap.range j₀ ⊔ Submodule.span R (Set.range f)) ∧
      ∀ x, x ∈ t.1.1.map (LinearMap.fst A N₀ N₁) ↔ ∀ i, polar Q (j₀ x) (f i) = 0

variable {Q : QuadraticForm R V} {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V} {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)}

variable (Q j₀ j₁) in
/-- The element is the determinant of the spinor, times its norm. -/
def IsSpinorDet (c : (CliffordAlgebra Q)ˣ) (ω : Family R J Γ) : Prop :=
  ∃ (ρ : V ≃ₗ[R] V) (ν ε : Rˣ) (r : N₀ →ₗ[R] N₁), IsSpinor Q ρ ν ε c ∧
    (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁ ∧
      (∀ x, j₁ (r x) = ρ (j₀ x)) ∧ IsDetOf r (ν : R) ω

/-- A map between submodules is one between modules that embed as them. -/
theorem exists_latticeMap (h₁ : Function.Injective j₁) {ρ : V ≃ₗ[R] V}
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) ≤ LinearMap.range j₁) :
    ∃ r : N₀ →ₗ[R] N₁, ∀ x, j₁ (r x) = ρ (j₀ x) := by
  let e := LinearEquiv.ofInjective j₁ h₁
  refine ⟨e.symm.toLinearMap ∘ₗ ((ρ : V →ₗ[R] V) ∘ₗ j₀).codRestrict _ fun x =>
    hρ ⟨j₀ x, ⟨x, rfl⟩, rfl⟩, fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply _)

namespace IsPolarised

variable (H : IsPolarised Q j₀ j₁ J Γ)
include H

theorem eq_zero_fst : ∀ p ∈ Γ, p.1 = 0 → p = 0 := fun p hp h => Prod.ext h <| H.injective₁ <| by
  rw [← (H.mem_iff p).1 hp, h, map_zero, Prod.snd_zero, map_zero]

theorem eq_zero_snd : ∀ p ∈ Γ, p.2 = 0 → p = 0 := fun p hp h => Prod.ext (H.injective₀ <| by
  rw [(H.mem_iff p).1 hp, h, map_zero, Prod.fst_zero, map_zero]) h

/-- Below every stage is one that the map of a spinor fixes. -/
theorem exists_fixesStage [Invertible (2 : R)] {ρ : V ≃ₗ[R] V} {ν ε : Rˣ}
    {c : (CliffordAlgebra Q)ˣ} (h : IsSpinor Q ρ ν ε c) {r : N₀ →ₗ[R] N₁}
    (hr : ∀ x, j₁ (r x) = ρ (j₀ x)) (s : Stage R J Γ) :
    ∃ t : Stage R J Γ, t.1.1 ≤ s.1.1 ∧ FixesStage r t.1.1 := by
  obtain ⟨F, hF⟩ := h.exists_finset_apply_eq
  obtain ⟨t, hts, e, f, hef, hFf, ht⟩ := H.exists_system s F
  refine ⟨t, hts, fun p hp => H.injective₁ ?_⟩
  rw [hr, ← (H.mem_iff p).1 (t.2.1 hp)]
  have hd : j₀ p.1 ∈ deepPart Q (LinearMap.range j₀) f := ⟨⟨_, rfl⟩, (ht _).1 ⟨p, hp, rfl⟩⟩
  exact hF _ fun x hx => polar_eq_zero_of_mem_deepPart H.isLagrangian.isotropic hd (hFf x hx)

/-- **A spinor that moves one lattice to the other has a determinant.** -/
theorem exists_isSpinorDet [Invertible (2 : R)] {ρ : V ≃ₗ[R] V} {ν ε : Rˣ}
    {c : (CliffordAlgebra Q)ˣ} (h : IsSpinor Q ρ ν ε c)
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁) :
    ∃ ω : rankedDetLine R J Γ, IsSpinorDet Q j₀ j₁ c ω.1 := by
  obtain ⟨r, hr⟩ := exists_latticeMap H.injective₁ hρ.le
  refine H.nonempty.elim fun s => (H.exists_fixesStage h hr s).elim fun t ht => ?_
  exact (existsUnique_isDetOf H.eq_zero_fst H.eq_zero_snd H.directed (ν : R) ht.2).exists.imp
    fun ω hω => ⟨ρ, ν, ε, r, h, hρ, hr, hω⟩

end IsPolarised

/-- Maps from the exterior power of a module with as many generators agree when they agree on the
product of the generators. -/
theorem map_eq_of_ιMulti_eq {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P]
    [Module R P] {n : ℕ} {φ ψ : ⋀[R]^n M →ₗ[R] P} {e : Fin n → M}
    (he : ∀ x, ∃ a : Fin n → R, x = ∑ j, a j • e j)
    (h : φ (ιMulti R n e) = ψ (ιMulti R n e)) : φ = ψ := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  choose a ha using fun i => he (v i)
  obtain rfl : v = fun i => ∑ j, a i j • e j := funext ha
  have hι := alternatingMap_sum_smul (ιMulti R n) e (Matrix.of a)
  simp only [Matrix.of_apply] at hι
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, hι, map_smul,
    map_smul, h]

/-- The exterior power of a module with as many generators is spanned by their product. -/
theorem exists_eq_smul_ιMulti {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ} {e : Fin n → M}
    (he : ∀ x, ∃ a : Fin n → R, x = ∑ j, a j • e j) (z : ⋀[R]^n M) :
    ∃ b : R, z = b • ιMulti R n e := by
  have h : (Submodule.span R {ιMulti R n e}).mkQ = 0 := map_eq_of_ιMulti_eq he
    ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _))
  exact (Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1
    (LinearMap.congr_fun h z))).imp fun _ h => h.symm

/-- A scalar by which a spinor that preserves a Lagrangian submodule acts on its vacuum is a
unit. -/
theorem IsSpinor.isUnit_of_smul_vacuum [Invertible (2 : R)] {L : Submodule R V}
    (hL : IsLagrangian Q L) {ρ : V ≃ₗ[R] V} {ν ε : Rˣ} {c : (CliffordAlgebra Q)ˣ}
    (h : IsSpinor Q ρ ν ε c) (hρ : L.map (ρ : V →ₗ[R] V) = L) {a : R}
    (ha : (c : CliffordAlgebra Q) • vacuum Q L = a • vacuum Q L) : IsUnit a := by
  obtain ⟨b, hb⟩ := h.exists_eq_smul hρ hL (s := vacuum Q L) fun l hl => ι_smul_vacuum hl
  refine .of_mul_eq_one b (sub_eq_zero.1 (hL.eq_zero_of_smul_vacuum ?_))
  rw [sub_smul, one_smul, mul_comm, mul_smul, ← ha, ← hb, sub_self]

omit [Algebra R A] [IsScalarTower R A N₀] [Module R N₁] [IsScalarTower R A N₁] in
/-- A member of the first lattice is its combination of the dual system up to the stage. -/
theorem mk_eq_sum_smul {K : Submodule A (N₀ × N₁)} {n : ℕ} {e : Fin n → N₀} {f : Fin n → V}
    (h : IsDualSystem Q (LinearMap.range j₀) (fun i => j₀ (e i)) f)
    (hK : ∀ x, x ∈ K.map (LinearMap.fst A N₀ N₁) ↔ ∀ i, polar Q (j₀ x) (f i) = 0) (x : N₀) :
    x - ∑ i, polar Q (j₀ x) (f i) • e i ∈ K.map (LinearMap.fst A N₀ N₁) := by
  refine (hK _).2 fun i => ?_
  have := (h.sub_sum_mem_deepPart ⟨x, rfl⟩).2 i
  rwa [map_sub, map_sum, Finset.sum_congr rfl fun i _ => map_smul j₀ _ (e i)]

omit [IsScalarTower R A N₀] in
/-- The image of a vector by a map that fixes a stage, in terms of a dual system. -/
theorem FixesStage.mk_apply_eq_sum {K : Submodule A (N₀ × N₁)} {n : ℕ} {e : Fin n → N₀}
    {f : Fin n → V} {r : N₀ →ₗ[R] N₁} (h : FixesStage r K)
    (hef : IsDualSystem Q (LinearMap.range j₀) (fun i => j₀ (e i)) f)
    (hK : ∀ x, x ∈ K.map (LinearMap.fst A N₀ N₁) ↔ ∀ i, polar Q (j₀ x) (f i) = 0) (x : N₀) :
    (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R (r x) = ∑ j, polar Q (j₀ x) (f j) •
      (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R (r (e j)) := by
  obtain ⟨p, hp, hpx⟩ := mk_eq_sum_smul hef hK x
  have h₀ : (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R
      (r (x - ∑ j, polar Q (j₀ x) (f j) • e j)) = 0 := by
    rw [← hpx]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨p, hp, (h p hp).symm⟩
  rw [map_sub, map_sub, sub_eq_zero] at h₀
  simpa only [map_sum, map_smul] using h₀

/-- The top powers of the maps of two spinors at a small stage. -/
theorem exists_ιMulti_eq_sq_smul [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    {ρ ρ' : V ≃ₗ[R] V} {ν ν' ε ε' : Rˣ} {c c' : (CliffordAlgebra Q)ˣ} (hc : IsSpinor Q ρ ν ε c)
    (hc' : IsSpinor Q ρ' ν' ε' c')
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁)
    (hρ' : (LinearMap.range j₀).map (ρ' : V →ₗ[R] V) = LinearMap.range j₁) {r r' : N₀ →ₗ[R] N₁}
    (hr : ∀ x, j₁ (r x) = ρ (j₀ x)) (hr' : ∀ x, j₁ (r' x) = ρ' (j₀ x)) {a : R}
    (ha : (c' : CliffordAlgebra Q) • vacuum Q _ =
      a • (c : CliffordAlgebra Q) • vacuum Q (LinearMap.range j₀)) :
    ∃ t : Stage R J Γ, FixesStage r t.1.1 ∧ FixesStage r' t.1.1 ∧ ∃ e : Fin t.1.2 → N₀,
      (∀ x, ∃ b : Fin t.1.2 → R, x - ∑ i, b i • e i ∈ t.1.1.map (LinearMap.fst A N₀ N₁)) ∧
      (ν' : R) • ιMulti R t.1.2
          (fun i => (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R (r' (e i))) =
        (a * a * ν) • ιMulti R t.1.2
          (fun i => (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R (r (e i))) := by
  have hγ := hc.inv.mul hc'
  have hγL : (LinearMap.range j₀).map ((ρ⁻¹ * ρ' : V ≃ₗ[R] V) : V →ₗ[R] V) =
      LinearMap.range j₀ := by
    rw [show ((ρ⁻¹ * ρ' : V ≃ₗ[R] V) : V →ₗ[R] V) = (ρ⁻¹ : V ≃ₗ[R] V).toLinearMap ∘ₗ ρ' from rfl,
      Submodule.map_comp, hρ', ← hρ, ← Submodule.map_comp]
    exact (congrArg (Submodule.map · _) (LinearMap.ext ρ.symm_apply_apply)).trans
      (Submodule.map_id _)
  have hγa : ((c⁻¹ * c' : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) • vacuum Q _ =
      a • vacuum Q (LinearMap.range j₀) := by
    rw [Units.val_mul, mul_smul, ha, smul_comm, smul_smul _ (c : CliffordAlgebra Q), Units.inv_mul,
      one_smul]
  obtain ⟨a, rfl⟩ := hγ.isUnit_of_smul_vacuum H.isLagrangian hγL hγa
  obtain ⟨F, hF⟩ := hγ.exists_finset_sq_eq H.isLagrangian hγL hγa
  obtain ⟨s⟩ := H.nonempty
  obtain ⟨t₁, -, h₁⟩ := H.exists_fixesStage hc hr s
  obtain ⟨t₂, h₂₁, h₂⟩ := H.exists_fixesStage hc' hr' t₁
  obtain ⟨t, hts, e, f, hef, hFf, ht⟩ := H.exists_system t₂ F
  have h₁ := h₁.mono (hts.trans h₂₁)
  refine ⟨t, h₁, h₂.mono hts, e, fun x => ⟨_, mk_eq_sum_smul hef ht x⟩, ?_⟩
  have hy (i : Fin t.1.2) : ∃ y, j₀ y = (ρ⁻¹ * ρ') (j₀ (e i)) :=
    hγL.le (Submodule.mem_map_of_mem ⟨e i, rfl⟩)
  choose y hy using hy
  have hry (i : Fin t.1.2) : r (y i) = r' (e i) := H.injective₁ <| by
    rw [hr, hr', hy]
    exact ρ.apply_symm_apply _
  let π₁ := (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R
  have hπ (i : Fin t.1.2) : π₁ (r' (e i)) = ∑ j, polar Q (j₀ (y i)) (f j) • π₁ (r (e j)) := by
    rw [← hry]
    exact h₁.mk_apply_eq_sum hef ht (y i)
  have hdet := alternatingMap_sum_smul (ιMulti R t.1.2) (fun j => π₁ (r (e j)))
    (Matrix.of fun i j => polar Q (j₀ (y i)) (f j))
  simp only [Matrix.of_apply, ← hπ] at hdet
  have hν := hF hef hFf
  simp only [← hy] at hν
  rw [hdet, smul_smul, ← pow_two, ← hν, Units.val_mul, mul_comm _ (ν : R), ← mul_assoc, ← mul_assoc,
    Units.mul_inv, one_mul]

/-- Two determinants are compared on generators of a stage. -/
theorem IsDetOf.eq_smul_of_ιMulti {r r' : N₀ →ₗ[R] N₁} {ν ν' b : R} {ω ω' : Family R J Γ}
    (hω : IsDetOf r ν ω) (hω' : IsDetOf r' ν' ω') {t : Stage R J Γ} (h : FixesStage r t.1.1)
    (h' : FixesStage r' t.1.1) {e : Fin t.1.2 → N₀}
    (he : ∀ x, ∃ b : Fin t.1.2 → R, x - ∑ i, b i • e i ∈ t.1.1.map (LinearMap.fst A N₀ N₁))
    (hb : ν' • ιMulti R t.1.2
          (fun i => (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R (r' (e i))) =
        (b * ν) • ιMulti R t.1.2
          (fun i => (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R (r (e i)))) :
    ω' t = b • ω t := by
  let π₀ := (t.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R
  have hx : ιMulti R t.1.2 (fun i => π₀ (e i)) = exteriorPower.map t.1.2 π₀ (ιMulti R t.1.2 e) :=
    (map_apply_ιMulti _ _).symm
  refine map_eq_of_ιMulti_eq (e := fun i => π₀ (e i)) (fun z => ?_) ?_
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨b, hb⟩ := he x
    refine ⟨b, sub_eq_zero.1 (Eq.trans ?_ ((Submodule.Quotient.mk_eq_zero _).2 hb))⟩
    simp only [← map_smul, ← map_sum]
    rfl
  · rw [LinearMap.smul_apply, hx]
    refine (hω' t h' _).trans (Eq.trans ?_ (congrArg (b • ·) (hω t h _)).symm)
    simp only [map_smul, map_apply_ιMulti]
    exact hb.trans (mul_smul _ _ _)

/-- **Multiplying the image of the vacuum by a scalar multiplies the determinant by its square.** -/
theorem IsSpinorDet.eq_sq_smul [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    {c c' : (CliffordAlgebra Q)ˣ} {ω ω' : rankedDetLine R J Γ} (h : IsSpinorDet Q j₀ j₁ c ω.1)
    (h' : IsSpinorDet Q j₀ j₁ c' ω'.1) {a : R} (ha : (c' : CliffordAlgebra Q) • vacuum Q _ =
      a • (c : CliffordAlgebra Q) • vacuum Q (LinearMap.range j₀)) : ω' = (a * a) • ω :=
  h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h'.elim fun _ h' =>
    h'.elim fun _ h' => h'.elim fun _ h' => h'.elim fun _ h' =>
      (exists_ιMulti_eq_sq_smul H h.1 h'.1 h.2.1 h'.2.1 h.2.2.1 h'.2.2.1 ha).elim fun t ht =>
        ht.2.2.elim fun _ he => (bijective_atStage H.eq_zero_fst H.eq_zero_snd H.directed t).1
          ((h.2.2.2.eq_smul_of_ιMulti h'.2.2.2 ht.1 ht.2.1 he.1 he.2).trans
            (map_smul (atStage R J Γ t) _ ω).symm)

/-- At a small stage every map is a multiple of the determinant of a spinor. -/
theorem IsDetOf.exists_eq_smul [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ) {ρ : V ≃ₗ[R] V}
    {ν ε : Rˣ} {c : (CliffordAlgebra Q)ˣ} (hc : IsSpinor Q ρ ν ε c)
    (hρ : (LinearMap.range j₀).map (ρ : V →ₗ[R] V) = LinearMap.range j₁) {r : N₀ →ₗ[R] N₁}
    (hr : ∀ x, j₁ (r x) = ρ (j₀ x)) {ω : Family R J Γ} (hω : IsDetOf r (ν : R) ω) :
    ∃ t : Stage R J Γ, ∀ φ, ∃ b : R, φ = b • ω t := by
  obtain ⟨s⟩ := H.nonempty
  obtain ⟨t₁, -, h₁⟩ := H.exists_fixesStage hc hr s
  obtain ⟨t, hts, e, f, hef, -, ht⟩ := H.exists_system t₁ ∅
  have h := h₁.mono hts
  let π₀ := (t.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R
  let π₁ := (t.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R
  have he (x : N₀) : π₀ x = ∑ i, polar Q (j₀ x) (f i) • π₀ (e i) := by
    refine sub_eq_zero.1 (Eq.trans ?_
      ((Submodule.Quotient.mk_eq_zero _).2 (mk_eq_sum_smul hef ht x)))
    simp only [← map_smul, ← map_sum]
    rfl
  have he' (x : N₀) : π₁ (r x) = ∑ i, polar Q (j₀ x) (f i) • π₁ (r (e i)) :=
    h.mk_apply_eq_sum hef ht x
  have hs (z : N₁ ⧸ t.1.1.map (LinearMap.snd A N₀ N₁)) :
      ∃ a : Fin t.1.2 → R, z = ∑ i, a i • π₁ (r (e i)) := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hρ.ge ⟨y, rfl⟩
    obtain rfl : r x = y := H.injective₁ ((hr x).trans hx)
    exact ⟨_, he' x⟩
  refine ⟨t, fun φ => ?_⟩
  obtain ⟨b, hb⟩ := exists_eq_smul_ιMulti hs (φ (ιMulti R t.1.2 fun i => π₀ (e i)))
  refine ⟨b * ↑ν⁻¹, map_eq_of_ιMulti_eq (e := fun i => π₀ (e i)) (fun z => ?_) ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨_, he x⟩
  · have hx := hω t h (ιMulti R t.1.2 e)
    unfold Relates at hx
    rw [map_smul, map_apply_ιMulti, map_apply_ιMulti, map_apply_ιMulti] at hx
    rw [hb, LinearMap.smul_apply]
    refine Eq.trans ?_ (congrArg ((b * (↑ν⁻¹ : R)) • ·) hx.symm)
    rw [smul_smul, mul_assoc, Units.inv_mul, mul_one]
    rfl

/-- **The determinant of a spinor spans the relative determinant.** -/
theorem IsSpinorDet.exists_eq_smul [Invertible (2 : R)] (H : IsPolarised Q j₀ j₁ J Γ)
    {c : (CliffordAlgebra Q)ˣ} {ω : rankedDetLine R J Γ} (h : IsSpinorDet Q j₀ j₁ c ω.1)
    (η : rankedDetLine R J Γ) : ∃ b : R, η = b • ω :=
  h.elim fun _ h => h.elim fun _ h => h.elim fun _ h => h.elim fun _ h =>
    (h.2.2.2.exists_eq_smul H h.1 h.2.1 h.2.2.1).elim fun t ht => (ht (η.1 t)).imp fun _ hb =>
      (bijective_atStage H.eq_zero_fst H.eq_zero_snd H.directed t).1
        (hb.trans (map_smul (atStage R J Γ t) _ ω).symm)

end SatakeTheory
