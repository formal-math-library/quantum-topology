import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorComposite

/-!
# Extensions of determinants of spinors

Where restriction to a smaller disc is injective, the determinant of a spinor on the larger disc
extends the one on the smaller.

## Main results

* `SatakeTheory.IsDetOf.extension`: for maps that fix a stage.
* `SatakeTheory.IsSpinorDet.isExtensionOf`: for spinors.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open CliffordAlgebra QuadraticMap exteriorPower LanglandsStatement LanglandsStatement.RankedDet
  LanglandsSpectral LanglandsTheory.RunMul

namespace SatakeTheory

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ V : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] [AddCommGroup V] [Module R V] {Q : QuadraticForm R V} {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B} {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀}
  {π₁ : P₁ →ₗ[R] N₁}

/-- An extension of the determinant of a map is the determinant of a map over it. -/
theorem IsDetOf.extension (H : IsStageRestriction π₀ π₁ J Γ JB ΓB) {r : N₀ →ₗ[R] N₁}
    {r' : P₀ →ₗ[R] P₁} (hπ : Function.Injective π₁) (hr : ∀ x, π₁ (r' x) = r (π₀ x)) {ν : R}
    {ω : Family R J Γ} (hω : IsDetOf r ν ω) {η : Family R JB ΓB} (hη : IsCompatible η)
    (h : IsExtensionOf π₀ π₁ η ω) {s : Stage R J Γ} (hs : FixesStage r s.1.1) :
    IsDetOf r' ν η := by
  cases subsingleton_or_nontrivial R
  · exact fun _ _ _ => (Module.subsingleton R _).elim _ _
  obtain ⟨t₀⟩ := H.nonempty'
  obtain ⟨t, -, ht⟩ := H.exists_restrict s t₀
  have hr' (p : P₀ × P₁) (hp : (π₀ p.1, π₁ p.2) ∈ s.1.1) : r' p.1 = p.2 :=
    hπ ((hr _).trans (hs _ hp))
  have hft : FixesStage r' t.1.1 := fun p hp => hr' p (ht p hp)
  refine .of_stage H.directed' hη hft ?_
  obtain ⟨m, hm⟩ := H.exists_rank_add_restrict ht
  obtain ⟨⟨T, k⟩, hT⟩ := t
  obtain rfl : s.1.2 + m = k := hm
  obtain ⟨-, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, -⟩ := id s.2
  obtain ⟨-, ⟨_, _, t₀⟩, ⟨_, _, t₁⟩, -⟩ := id hT
  obtain ⟨q, hq⟩ := exists_stageMap hft
  obtain ⟨q₀, hq₀s, hq₀⟩ := exists_quotientMap_of_surjective_comp (π := π₀)
    (T.map (LinearMap.fst B P₀ P₁)) (s.1.1.map (LinearMap.fst A N₀ N₁)) (H.surjective_fst s)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₀ e⟩
  obtain ⟨q₁, -, hq₁⟩ := exists_quotientMap_of_surjective_comp (π := π₁)
    (T.map (LinearMap.snd B P₀ P₁)) (s.1.1.map (LinearMap.snd A N₀ N₁)) (H.surjective_snd s)
    fun u ⟨p, hp, e⟩ => ⟨_, ht p hp, congrArg π₁ e⟩
  obtain ⟨hlift, -, -⟩ := exists_extensionKerEquiv H.restrict_mem H.exists_fst H.exists_snd
    H.eq_zero_fst H.eq_zero_snd H.eq_zero_fst' H.eq_zero_snd'
    (t := ⟨(T, s.1.2 + m), hT⟩) hq₀ hq₁
  refine (forall_eq_map_smul_iff (Submodule.Quotient.mk_surjective _) hq _).2
    (eq_smul_map_of_wedgeRight (π₀ := (T.map (LinearMap.fst B P₀ P₁)).mkQ.restrictScalars R)
      (Submodule.Quotient.mk_surjective _)
      (π₁ := (T.map (LinearMap.snd B P₀ P₁)).mkQ.restrictScalars R) hq₀s t₀ r₀ (r := r')
      (fun a ha => ?_) hq)
  choose p hp hpa using fun i => hlift ⟨a i, LinearMap.mem_ker.2 (ha i)⟩
  refine ⟨fun i => (p i).1, fun i => (hpa i).symm, fun x => ?_⟩
  have hx : exteriorPower.map s.1.2 π₁ (ν • exteriorPower.map s.1.2 r' x) =
      ν • exteriorPower.map s.1.2 r (exteriorPower.map s.1.2 π₀ x) := by
    rw [map_smul, map_map_apply, map_map_apply, show π₁ ∘ₗ r' = r ∘ₗ π₀ from LinearMap.ext hr]
  have key := h s m T hT ht p hp x (ν • exteriorPower.map s.1.2 r' x)
    (by rw [hx]; exact hω s hs _)
  refine Eq.trans key (congrArg _ ?_)
  rw [map_smul, map_wedgeRight]
  exact congrArg (fun f => ν • wedgeRight s.1.2 f (exteriorPower.map s.1.2 r' x))
    (funext fun i => (hr' _ (hp i).2).symm)

variable {i₀ : P₀ →ₗ[R] V} {i₁ : P₁ →ₗ[R] V} {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V}

/-- **The determinant of a spinor on the larger disc extends the one on the smaller.** -/
theorem IsSpinorDet.isExtensionOf [Invertible (2 : R)] (H : IsStageRestriction π₀ π₁ J Γ JB ΓB)
    (HN : IsPolarised Q j₀ j₁ J Γ) (HP : IsPolarised Q i₀ i₁ JB ΓB) (h₀ : ∀ x, j₀ (π₀ x) = i₀ x)
    (h₁ : ∀ x, j₁ (π₁ x) = i₁ x) {c : (CliffordAlgebra Q)ˣ} {ω : rankedDetLine R J Γ}
    {η : rankedDetLine R JB ΓB} (hω : IsSpinorDet Q j₀ j₁ c ω.1)
    (hη : IsSpinorDet Q i₀ i₁ c η.1) : IsExtensionOf π₀ π₁ η.1 ω.1 := by
  obtain ⟨ρ, ν, ε, r, s, hρ, hr, hω⟩ := hω
  obtain ⟨ρ', ν', ε', r', s', hρ', hr', hη⟩ := hη
  obtain ⟨rfl, rfl⟩ := s.unique s'
  have hπ : Function.Injective π₁ := fun x y e => HP.injective₁ (by rw [← h₁, ← h₁, e])
  have hrr (x : P₀) : π₁ (r' x) = r (π₀ x) := HN.injective₁ (by rw [h₁, hr', hr, h₀])
  exact HN.nonempty.elim fun u => (HN.exists_fixesStage s hr u).elim fun t ht =>
    HP.nonempty.elim fun u' => (HP.exists_fixesStage s hr' u').elim fun t' ht' =>
    (H.existsUnique_isExtensionOf ω).exists.elim fun η' h' => by
      rwa [(existsUnique_isDetOf HP.eq_zero_fst HP.eq_zero_snd HP.directed (ν : R) ht'.2).unique hη
        (hω.extension H hπ hrr η'.2 h' ht.2)]

end SatakeTheory
