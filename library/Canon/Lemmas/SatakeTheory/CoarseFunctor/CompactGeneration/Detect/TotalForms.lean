import Canon.Lemmas.ClassicalLanglands.DeRham.Coordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.TensorConnection
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Forms on a Lie–Rinehart ring with values in a complex

A complex of flat connections over a Lie–Rinehart ring `L`, unbounded in both directions, is given
by its direct sum `N` with the differential `δ`, a horizontal endomorphism.  The families of forms
on `L` with values in `N`, one in each degree, carry the total differential.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Detect.totalDiff`: the total differential.
* `SatakeTheory.CoarseFunctor.Detect.IsFormExact`: closed families are exact.
* `SatakeTheory.CoarseFunctor.Detect.IsFormExact.of_retract`: this passes to retracts.
* `SatakeTheory.CoarseFunctor.Detect.isFormExact_of_localization`: it holds on a localisation at a
  horizontal endomorphism if each closed family becomes exact after some power of it.
-/

universe u v w

open ClassicalLanglands ClassicalLanglands.DeRhamForm

namespace SatakeTheory.CoarseFunctor.Detect

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {N : Type w} [AddCommGroup N] [Module A N] [LieRingModule L N]
  [IsFlatConnection A L N] {N' : Type w} [AddCommGroup N'] [Module A N'] [LieRingModule L N']
  [IsFlatConnection A L N']

section Maps

variable (L) in
/-- A horizontal map of complexes of flat connections. -/
structure IsHorizontalMap (δ : Module.End A N) (δ' : Module.End A N') (g : N →ₗ[A] N') : Prop where
  map_lie (x : L) (n : N) : g ⁅x, n⁆ = ⁅x, g n⁆
  map_diff (n : N) : g (δ n) = δ' (g n)

variable {δ : Module.End A N} {δ' : Module.End A N'} {g : N →ₗ[A] N'}

omit [Module A L] [LieRingModule L A] [LieRinehartRing A L] [IsFlatConnection A L N]
  [IsFlatConnection A L N'] in
/-- The inverse of a bijective horizontal map is horizontal. -/
theorem IsHorizontalMap.symm {e : N ≃ₗ[A] N'} (he : IsHorizontalMap L δ δ' e.toLinearMap) :
    IsHorizontalMap L δ' δ e.symm.toLinearMap where
  map_lie x n := e.injective (by simpa using (he.map_lie x (e.symm n)).symm)
  map_diff n := e.injective (by simpa using (he.map_diff (e.symm n)).symm)

omit [Module A L] [LieRingModule L A] [LieRinehartRing A L] [IsFlatConnection A L N] in
/-- The powers of a horizontal endomorphism are horizontal. -/
theorem IsHorizontalMap.pow {s : Module.End A N} (hs : IsHorizontalMap L δ δ s) (k : ℕ) :
    IsHorizontalMap L δ δ (s ^ k) := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    exact ⟨fun x n => by simp [pow_succ', ih.map_lie, hs.map_lie],
      fun n => by simp [pow_succ', ih.map_diff, hs.map_diff]⟩

end Maps

/-- The total differential of a family of forms with values in a complex. -/
noncomputable def totalDiff (δ : Module.End A N) :
    (∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N) →+ ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N :=
  AddMonoidHom.mk' (fun θ p => match p with
    | 0 => δ.compAlternatingMap (θ 0)
    | p + 1 => diff p (θ p) + (-1 : ℤ) ^ (p + 1) • δ.compAlternatingMap (θ (p + 1)))
    fun θ η => funext fun p => by
      match p with
      | 0 => exact LinearMap.compAlternatingMap_add δ _ _
      | p + 1 =>
        simp only [Pi.add_apply, map_add, LinearMap.compAlternatingMap_add, smul_add]
        abel

variable {δ : Module.End A N} {δ' : Module.End A N'}

theorem totalDiff_succ (θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N) (p : ℕ) :
    totalDiff δ θ (p + 1) =
      diff p (θ p) + (-1 : ℤ) ^ (p + 1) • δ.compAlternatingMap (θ (p + 1)) :=
  rfl

variable (L) in
/-- Families of forms that are closed for the total differential are exact. -/
def IsFormExact (δ : Module.End A N) : Prop :=
  ∀ θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N, totalDiff δ θ = 0 → ∃ η, totalDiff δ η = θ

/-- The values of a map on a family of forms. -/
def mapForms (g : N →ₗ[A] N') :
    (∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N) →+ ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N' :=
  AddMonoidHom.mk' (fun θ p => g.compAlternatingMap (θ p)) fun θ η => funext fun p =>
    LinearMap.compAlternatingMap_add g (θ p) (η p)

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N]
  [LieRingModule L N'] [IsFlatConnection A L N'] in
@[simp]
theorem mapForms_apply (g : N →ₗ[A] N') (θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N) (p : ℕ)
    (v : Fin p → L) : mapForms g θ p v = g (θ p v) :=
  rfl

/-- **Horizontal maps commute with the total differential.** -/
theorem totalDiff_mapForms {g : N →ₗ[A] N'} (hg : IsHorizontalMap L δ δ' g)
    (θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N) :
    totalDiff δ' (mapForms g θ) = mapForms g (totalDiff δ θ) := by
  funext p
  match p with
  | 0 => exact AlternatingMap.ext fun v => (hg.map_diff _).symm
  | p + 1 =>
    rw [totalDiff_succ, show mapForms g θ p = g.compAlternatingMap (θ p) from rfl,
      Point.diff_compAlternatingMap hg.map_lie]
    ext v
    simp [totalDiff_succ, hg.map_diff]

/-- Exactness passes to retracts. -/
theorem IsFormExact.of_retract (h : IsFormExact L δ') {i : N →ₗ[A] N'} {r : N' →ₗ[A] N}
    (hi : IsHorizontalMap L δ δ' i) (hr : IsHorizontalMap L δ' δ r) (hri : ∀ n, r (i n) = n) :
    IsFormExact L δ := fun θ hθ => by
  obtain ⟨η, hη⟩ := h (mapForms i θ) (by rw [totalDiff_mapForms hi, hθ, map_zero])
  refine ⟨mapForms r η, ?_⟩
  rw [totalDiff_mapForms hr, hη]
  exact funext fun p => AlternatingMap.ext fun v => hri _

/-- A finite sum of families that some power of a horizontal endomorphism makes exact is one. -/
theorem exists_pow_sum {s : Module.End A N} (hs : IsHorizontalMap L δ δ s) {J : Type*}
    (F : Finset J) {θ : J → ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N}
    (h : ∀ j, ∃ (k : ℕ) (η : _), totalDiff δ η = mapForms (s ^ k) (θ j)) :
    ∃ (k : ℕ) (η : _), totalDiff δ η = mapForms (s ^ k) (∑ j ∈ F, θ j) := by
  choose k η hη using h
  refine ⟨F.sup k, ∑ j ∈ F, mapForms (s ^ (F.sup k - k j)) (η j), ?_⟩
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [totalDiff_mapForms (hs.pow _), hη]
  refine funext fun p => AlternatingMap.ext fun v => ?_
  rw [mapForms_apply, mapForms_apply, mapForms_apply, ← Module.End.mul_apply, ← pow_add,
    Nat.sub_add_cancel (Finset.le_sup hj)]

section Localization

open Filter Set.powersetCard

variable (A L) in
omit [LieRingModule L A] [LieRinehartRing A L] in
/-- Forms on a finite projective module are given by finitely many values, in all degrees. -/
theorem exists_formCoords [Module.Finite A L] [Module.Projective A L] :
    ∃ (r : ℕ) (e : ∀ p, Set.powersetCard (Fin r) p → Fin p → L)
      (ω : ∀ p, Set.powersetCard (Fin r) p → L [⋀^Fin p]→ₗ[A] A),
      ∀ (N : Type w) [AddCommGroup N] [Module A N] (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N)
        (v : Fin p → L), θ v = ∑ s, ω p s v • θ (e p s) := by
  obtain ⟨r, g, f, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A L
  let b := (Pi.basisFun A (Fin r)).exteriorPower
  refine ⟨r, fun p s ↦ g ∘ Pi.basisFun A (Fin r) ∘ ofFinEmbEquiv.symm s, fun p s ↦
    (((b p).coord s).compAlternatingMap (exteriorPower.ιMulti A p)).compLinearMap f,
    fun N _ _ p θ v ↦ ?_⟩
  have h₁ : θ v = exteriorPower.alternatingMapLinearEquiv (θ.compLinearMap g)
      (exteriorPower.ιMulti A p (f ∘ v)) := by
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact congrArg θ (funext fun i ↦ (LinearMap.congr_fun h (v i)).symm)
  rw [h₁, ← (b p).sum_repr (exteriorPower.ιMulti A p (f ∘ v)), map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

omit [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L N] [IsFlatConnection A L N] in
/-- What holds eventually for each element does so for finitely many values of a family of forms. -/
theorem eventually_formCoords {r : ℕ} (e : ∀ p, Set.powersetCard (Fin r) p → Fin p → L)
    {κ : Type*} {l : Filter κ} {P : κ → N → Prop} (hP : ∀ n, ∀ᶠ k in l, P k n)
    (θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N) : ∀ᶠ k in l, ∀ p s, P k (θ p (e p s)) := by
  have h : ∀ᶠ k in l, ∀ p : Fin (r + 1), ∀ s, P k (θ p (e p s)) :=
    eventually_all.2 fun p => eventually_all.2 fun s => hP _
  refine h.mono fun k hk p s => ?_
  have hp : p < r + 1 := by
    have := s.1.card_le_univ
    rw [Fintype.card_fin, s.2] at this
    omega
  exact hk ⟨p, hp⟩ s

variable [Module.Finite A L] [Module.Projective A L] {f : N →ₗ[A] N'} {s : Module.End A N}
  {s' : Module.End A N'}

/-- **Exactness on a localisation.**  Let `N'` be the localisation of `N` at a horizontal
endomorphism.  If each closed family with values in `N` becomes exact after applying some power of
the endomorphism, closed families with values in `N'` are exact. -/
theorem isFormExact_of_localization (hf : IsHorizontalMap L δ δ' f) (hs : IsHorizontalMap L δ δ s)
    (hs' : IsHorizontalMap L δ' δ' s') (hfs : ∀ n, f (s n) = s' (f n))
    (hbij : Function.Bijective s') (hsurj : ∀ y, ∃ k n, (s' ^ k) y = f n)
    (hker : ∀ n, f n = 0 → ∃ k, (s ^ k) n = 0)
    (h : ∀ θ : ∀ p : ℕ, L [⋀^Fin p]→ₗ[A] N, totalDiff δ θ = 0 →
      ∃ (k : ℕ) (η : _), totalDiff δ η = mapForms (s ^ k) θ) : IsFormExact L δ' := fun θ hθ => by
  obtain ⟨r, e, ω, hω⟩ := exists_formCoords.{u, v, w} A L
  have hfs (k : ℕ) (n : N) : f ((s ^ k) n) = (s' ^ k) (f n) := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, hfs, pow_succ, Module.End.mul_apply]
  -- a power of the endomorphism lifts the family
  obtain ⟨k₀, hk₀⟩ := (eventually_formCoords e (P := fun k y => (s' ^ k) y ∈ LinearMap.range f)
    (fun y => by
      obtain ⟨k, n, hn⟩ := hsurj y
      refine eventually_atTop.2 ⟨k, fun l hl => ⟨(s ^ (l - k)) n, ?_⟩⟩
      rw [hfs, ← hn, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hl]) θ).exists
  choose v hv using hk₀
  let θ₀ (p : ℕ) : L [⋀^Fin p]→ₗ[A] N :=
    ∑ t, (LinearMap.toSpanSingleton A N (v p t)).compAlternatingMap (ω p t)
  have h₀ : mapForms f θ₀ = mapForms (s' ^ k₀) θ := funext fun p => AlternatingMap.ext fun x => by
    let ev : (L [⋀^Fin p]→ₗ[A] N) →+ N := ⟨⟨fun η => η x, rfl⟩, fun _ _ => rfl⟩
    rw [mapForms_apply, mapForms_apply, hω N' p (θ p) x, map_sum]
    refine (congrArg f (map_sum ev _ _)).trans ((map_sum f _ _).trans ?_)
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, ← hv]
    exact map_smul f _ _
  -- a further power makes the lift closed
  obtain ⟨k₁, hk₁⟩ := (eventually_formCoords e (P := fun k n => f n = 0 → (s ^ k) n = 0)
    (fun n => by
      by_cases hn : f n = 0
      · obtain ⟨k, hk⟩ := hker n hn
        refine eventually_atTop.2 ⟨k, fun l hl _ => ?_⟩
        rw [← Nat.sub_add_cancel hl, pow_add, Module.End.mul_apply, hk, map_zero]
      · exact Eventually.of_forall fun _ h => absurd h hn) (totalDiff δ θ₀)).exists
  have h₁ : mapForms f (totalDiff δ θ₀) = 0 := by
    rw [← totalDiff_mapForms hf, h₀, totalDiff_mapForms (hs'.pow k₀), hθ, map_zero]
  have h₂ : totalDiff δ (mapForms (s ^ k₁) θ₀) = 0 := by
    rw [totalDiff_mapForms (hs.pow k₁)]
    refine funext fun p => AlternatingMap.ext fun x => ?_
    rw [hω]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [mapForms_apply, hk₁ p t (DFunLike.congr_fun (congrFun h₁ p) (e p t)), smul_zero]
  obtain ⟨k₂, η, hη⟩ := h _ h₂
  let e := LinearEquiv.ofBijective (s' ^ (k₂ + k₁ + k₀)) (by
    rw [Module.End.coe_pow]
    exact hbij.iterate _)
  have he : IsHorizontalMap L δ' δ' e.toLinearMap := hs'.pow _
  refine ⟨mapForms e.symm.toLinearMap (mapForms f η), ?_⟩
  rw [totalDiff_mapForms he.symm, totalDiff_mapForms hf, hη]
  refine funext fun p => AlternatingMap.ext fun v => e.injective ?_
  have h₃ := DFunLike.congr_fun (congrFun h₀ p) v
  simp only [mapForms_apply] at h₃ ⊢
  rw [LinearEquiv.coe_coe, e.apply_symm_apply, hfs, hfs, h₃, ← Module.End.mul_apply,
    ← Module.End.mul_apply, ← pow_add, ← pow_add]
  rfl

end Localization

end SatakeTheory.CoarseFunctor.Detect
