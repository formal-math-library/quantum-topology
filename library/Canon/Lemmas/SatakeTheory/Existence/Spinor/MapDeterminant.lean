import Canon.Lemmas.LanglandsTheory.RunMul.CompositeStages
import Canon.Lemmas.LanglandsTheory.RunMul.ExtensionStages

/-!
# Relative determinants of maps of lattices

Let a map between two lattices be the identity on all agreeing pairs of some stage.  Its exterior
powers give one element of the relative determinant, multiplicatively in the map.

## Main definitions

* `SatakeTheory.FixesStage r K`: the map `r` identifies the agreeing pairs of `K`.
* `SatakeTheory.IsDetOf r ν ω`: the element `ω` is `ν` times the determinant of `r`.

## Main results

* `SatakeTheory.existsUnique_isDetOf`: existence.
* `SatakeTheory.IsDetOf.of_stage`: one stage suffices.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace SatakeTheory

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

/-- The map identifies the agreeing pairs. -/
def FixesStage (r : N₀ →ₗ[R] N₁) (K : Submodule A (N₀ × N₁)) : Prop :=
  ∀ p ∈ K, r p.1 = p.2

/-- At every stage that the map fixes the family is a multiple of its exterior power. -/
def IsDetOf (r : N₀ →ₗ[R] N₁) (ν : R) (ω : Family R J Γ) : Prop :=
  ∀ s : Stage R J Γ, FixesStage r s.1.1 →
    ∀ x, Relates ω s x (ν • exteriorPower.map s.1.2 r x)

omit [Algebra R A] [IsScalarTower R A N₀] [IsScalarTower R A N₁] in
theorem FixesStage.mono {r : N₀ →ₗ[R] N₁} {K K' : Submodule A (N₀ × N₁)} (h : FixesStage r K)
    (hle : K' ≤ K) : FixesStage r K' := fun p hp => h p (hle hp)

/-- The map of the quotients at a stage. -/
theorem exists_stageMap {r : N₀ →ₗ[R] N₁} {K : Submodule A (N₀ × N₁)} (h : FixesStage r K) :
    ∃ q : (N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) →ₗ[R] N₁ ⧸ K.map (LinearMap.snd A N₀ N₁),
      ∀ x, q (Submodule.Quotient.mk x) = Submodule.Quotient.mk (r x) :=
  ⟨((K.map (LinearMap.fst A N₀ N₁)).restrictScalars R).liftQ
      ((K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R ∘ₗ r) (by
        rintro _ ⟨p, hp, rfl⟩
        exact LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨p, hp, (h p hp).symm⟩)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (K.map (LinearMap.fst A N₀ N₁))).symm.toLinearMap,
    fun _ => rfl⟩

/-- Multiples of the exterior powers of a map, read on lifts. -/
theorem forall_eq_map_smul_iff {L₀ L₁ M₀ M₁ : Type u} [AddCommGroup L₀] [Module R L₀]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    {n : ℕ} {π₀ : L₀ →ₗ[R] M₀} (hπ₀ : Function.Surjective π₀) {π₁ : L₁ →ₗ[R] M₁} {r : L₀ →ₗ[R] L₁}
    {ν : R} {q : M₀ →ₗ[R] M₁} (hq : ∀ x, q (π₀ x) = π₁ (r x)) (φ : ⋀[R]^n M₀ →ₗ[R] ⋀[R]^n M₁) :
    (∀ x, φ (exteriorPower.map n π₀ x) = exteriorPower.map n π₁ (ν • exteriorPower.map n r x)) ↔
      φ = ν • exteriorPower.map n q := by
  have e (x : ⋀[R]^n L₀) : exteriorPower.map n π₁ (ν • exteriorPower.map n r x) =
      (ν • exteriorPower.map n q) (exteriorPower.map n π₀ x) := by
    rw [map_smul, map_map_apply, LinearMap.smul_apply, map_map_apply,
      show q ∘ₗ π₀ = π₁ ∘ₗ r from LinearMap.ext hq]
  refine ⟨fun h => LinearMap.ext fun z => ?_, fun h x => h ▸ (e x).symm⟩
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective hπ₀ z
  exact (h x).trans (e x)

/-- A map of top exterior powers is determined by the products with vectors of a kernel. -/
theorem eq_smul_map_of_wedgeRight {L₀ L₁ M₀ M₁ M₀'' : Type u} [AddCommGroup L₀] [Module R L₀]
    [AddCommGroup L₁] [Module R L₁] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₀''] [Module R M₀''] [Module.Finite R M₀] [Module.Projective R M₀]
    [Module.Finite R M₀''] [Module.Projective R M₀''] {n m : ℕ} {π₀ : L₀ →ₗ[R] M₀}
    (hπ₀ : Function.Surjective π₀) {π₁ : L₁ →ₗ[R] M₁} {p : M₀ →ₗ[R] M₀''}
    (hp : Function.Surjective p) (hM : ∀ P, Module.rankAtStalk (R := R) M₀ P = n + m)
    (hM'' : ∀ P, Module.rankAtStalk (R := R) M₀'' P = n) {r : L₀ →ₗ[R] L₁} {ν : R}
    {φ : ⋀[R]^(n + m) M₀ →ₗ[R] ⋀[R]^(n + m) M₁}
    (h : ∀ (a : Fin m → M₀), (∀ i, p (a i) = 0) → ∃ w : Fin m → L₀, (∀ i, π₀ (w i) = a i) ∧
      ∀ x : ⋀[R]^n L₀, φ (exteriorPower.map (n + m) π₀ (wedgeRight n w x)) =
        exteriorPower.map (n + m) π₁ (ν • exteriorPower.map (n + m) r (wedgeRight n w x)))
    {q : M₀ →ₗ[R] M₁} (hq : ∀ x, q (π₀ x) = π₁ (r x)) : φ = ν • exteriorPower.map (n + m) q := by
  refine LinearMap.ext_on (span_wedgeRight hp hM hM'') ?_
  rintro _ ⟨⟨x', a⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective hπ₀ x'
  obtain ⟨w, hw, hφ⟩ := h (fun i => a i) fun i => a i |>.2
  have e : wedgeRight n (fun i => (a i : M₀)) (exteriorPower.map n π₀ x) =
      exteriorPower.map (n + m) π₀ (wedgeRight n w x) :=
    (congrArg (fun f => wedgeRight n f _) (funext fun i => (hw i).symm)).trans
      (map_wedgeRight π₀ w x).symm
  dsimp only
  rw [e, hφ]
  exact ((forall_eq_map_smul_iff hπ₀ hq _).2 rfl _).symm

/-- Determinants pass to smaller stages. -/
theorem relates_of_stage_le [Nontrivial R] {r : N₀ →ₗ[R] N₁} {ν : R} {ω : Family R J Γ}
    (hω : IsCompatible ω) {s t : Stage R J Γ} (hts : t.1.1 ≤ s.1.1) (hs : FixesStage r s.1.1)
    (h : ∀ x, Relates ω s x (ν • exteriorPower.map s.1.2 r x)) (X : ⋀[R]^t.1.2 N₀) :
    Relates ω t X (ν • exteriorPower.map t.1.2 r X) := by
  obtain ⟨m, hm⟩ := exists_rank_add hts
  obtain ⟨⟨K, k⟩, hK⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain ⟨q, hq⟩ := exists_stageMap (hs.mono hts)
  obtain ⟨-, ⟨_, _, t₀⟩, -, -⟩ := id hK
  obtain ⟨-, ⟨_, _, s₀⟩, -, -⟩ := id s.2
  have e := eq_smul_map_of_wedgeRight
    (π₀ := (K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _)
    (π₁ := (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (factor_restrictScalars_surjective (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) hts)) t₀ s₀
    (r := r) (ν := ν) (φ := ω ⟨(K, s.1.2 + m), hK⟩) (fun a ha => ?_) hq
  · exact (forall_eq_map_smul_iff (Submodule.Quotient.mk_surjective _) hq _).2 e X
  · have hp (i : Fin m) : ∃ p ∈ s.1.1,
        (K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R p.1 = a i := by
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (a i)
      have h₀ := ha i
      rw [← hz] at h₀
      obtain ⟨p, hp, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 h₀
      exact ⟨p, hp, hz⟩
    choose p hp hpa using hp
    refine ⟨fun i => (p i).1, hpa, fun x => ?_⟩
    refine isCompatible_iff.1 hω s ⟨(K, s.1.2 + m), hK⟩ hts m rfl p hp x _ _ _ rfl ?_ (h x)
    rw [map_wedgeRight r, ← map_smul]
    exact congrArg (fun f => ((wedgeRight s.1.2 f (ν • exteriorPower.map s.1.2 r x) :
      ⋀[R]^(s.1.2 + m) N₁) : ExteriorAlgebra R N₁)) (funext fun i => hs _ (hp i))

/-- Determinants pass to larger stages. -/
theorem relates_of_le_stage [Nontrivial R] {r : N₀ →ₗ[R] N₁} {ν : R} {ω : Family R J Γ}
    (hω : IsCompatible ω) {s t : Stage R J Γ} (hts : t.1.1 ≤ s.1.1) (hs : FixesStage r s.1.1)
    (h : ∀ X, Relates ω t X (ν • exteriorPower.map t.1.2 r X)) (x : ⋀[R]^s.1.2 N₀) :
    Relates ω s x (ν • exteriorPower.map s.1.2 r x) := by
  obtain ⟨m, hm⟩ := exists_rank_add hts
  obtain ⟨⟨K, k⟩, hK⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain ⟨-, -, ⟨_, _, t₁⟩, -⟩ := id hK
  obtain ⟨-, -, ⟨_, _, s₁⟩, -⟩ := id s.2
  let π₁ := (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R
  let q₁ := (Submodule.factor
    (Submodule.map_mono (f := LinearMap.snd A N₀ N₁) hts)).restrictScalars R
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective
    (f := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ω s (exteriorPower.map s.1.2
      ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x))
  refine hy.symm.trans (sub_eq_zero.1 ?_)
  have e (v : ⋀[R]^s.1.2 N₁) : exteriorPower.map s.1.2 q₁ (exteriorPower.map s.1.2 π₁ v) =
      exteriorPower.map s.1.2 ((s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R) v :=
    map_map_apply _ _ _
  rw [← e, ← e, ← map_sub]
  refine map_eq_zero_of_wedgeRight_eq_zero (factor_restrictScalars_surjective _) t₁ s₁
    (S := Set.univ) (Submodule.span_univ (R := R)) fun a _ => ?_
  have hp (i : Fin m) : ∃ p ∈ s.1.1, π₁ p.2 = (a i : N₁ ⧸ K.map (LinearMap.snd A N₀ N₁)) := by
    obtain ⟨b, hb⟩ := a i
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨p, hp, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hb
    exact ⟨p, hp, rfl⟩
  choose p hp hpa using hp
  have hc := (isCompatible_iff.1 hω s ⟨(K, s.1.2 + m), hK⟩ hts m rfl p hp x y _ _ rfl rfl
    hy.symm).symm.trans (h _)
  rw [map_sub, sub_eq_zero, ← funext hpa]
  refine (map_wedgeRight π₁ (fun i => (p i).2) y).symm.trans (hc.trans ?_)
  rw [map_wedgeRight r, ← map_smul, map_wedgeRight]
  exact congrArg (fun f => wedgeRight _ f _) (funext fun i => congrArg π₁ (hs _ (hp i)))

/-- **A determinant is recognised at one stage.** -/
theorem IsDetOf.of_stage (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ,
      u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1) {r : N₀ →ₗ[R] N₁} {ν : R} {ω : Family R J Γ}
    (hω : IsCompatible ω) {s₀ : Stage R J Γ} (h₀ : FixesStage r s₀.1.1)
    (h : ∀ x, Relates ω s₀ x (ν • exteriorPower.map s₀.1.2 r x)) : IsDetOf r ν ω := fun s hs => by
  cases subsingleton_or_nontrivial R
  · exact fun x => (Module.subsingleton R _).elim _ _
  obtain ⟨u, hus, hu₀⟩ := hdir s s₀
  exact relates_of_le_stage hω hus hs (relates_of_stage_le hω hu₀ h₀ h)

/-- **The determinant of a map that fixes a stage.** -/
theorem existsUnique_isDetOf (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
    {r : N₀ →ₗ[R] N₁} (ν : R) {s₀ : Stage R J Γ} (h₀ : FixesStage r s₀.1.1) :
    ∃! ω : rankedDetLine R J Γ, IsDetOf r ν ω.1 := by
  obtain ⟨q, hq⟩ := exists_stageMap h₀
  have hb := bijective_atStage hΓ₀ hΓ₁ hdir s₀
  have hiff (ω : rankedDetLine R J Γ) :
      (∀ x, Relates ω.1 s₀ x (ν • exteriorPower.map s₀.1.2 r x)) ↔
        ω.1 s₀ = ν • exteriorPower.map s₀.1.2 q :=
    forall_eq_map_smul_iff (Submodule.Quotient.mk_surjective _) hq _
  obtain ⟨ω, hω⟩ := hb.2 (ν • exteriorPower.map s₀.1.2 q)
  exact ⟨ω, .of_stage hdir ω.2 h₀ ((hiff ω).2 hω), fun ω' h' =>
    hb.1 (((hiff ω').1 (h' s₀ h₀)).trans hω.symm)⟩

end SatakeTheory
