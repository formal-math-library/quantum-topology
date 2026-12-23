/-
The image of the homogeneous cycle over a generator of the plus homology.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.GeneratorCycle
import Canon.Lemmas.RefinedNotions.OpenBookClass.LeadingValue

/-!
# The image of the cycle over a generator

In a stepped pair of differentials let a chain map `Φ` keep the degrees and kill the generators of
the second kind, and let it send the first generator to a multiple of one cycle `c` by a unit.  If
all lower degrees are exact, or `c` is a boundary and so is the first generator, up to generators of
the second kind, then the cycle over a generator of the plus homology is sent to a multiple of `c`
by a unit, up to boundaries.  The first generator is such a boundary if `Φ` is bijective on the
chains of the first kind.

## Main results

* `RefinedNotions.exists_forall_notMem_eq`: the first generator as a boundary.
* `RefinedNotions.IsStepped.exists_unit_apply_eq`: the image.
-/

open Finsupp HeegaardFloer FloerAnalysis.FlavourLevels

namespace RefinedNotions

variable {R X Y : Type*} [CommRing R] {A B : (X →₀ R) →ₗ[R] (X →₀ R)}
  {deg : X → ℤ} {s : ℤ} {p q : X} {x : X →₀ R} {Φ : (X →₀ R) →ₗ[R] (Y →₀ R)}
  {D : (Y →₀ R) →ₗ[R] (Y →₀ R)} {deg' : Y → ℤ} {c : Y} {η : Rˣ} {T : Set X}

/-- **The first generator as a boundary.**  Let the chain map `Φ` kill the generators in `T` and be
bijective on the chains of the generators `f y`, and let these have arrows to each other and to `T`
alone.  If `c` is a boundary, then `f c` is one, up to generators in `T`. -/
theorem exists_forall_notMem_eq [Finite X] {f : Y → X} (hf : Function.Injective f)
    (hΦ : ∀ v, Φ (A v) = D (Φ v)) (hT : ∀ x ∈ T, Φ (single x 1) = 0)
    (hA : ∀ y, ∀ x ∉ T, A (single (f y) 1) x ≠ 0 → x ∈ Set.range f)
    (hbij : Function.Bijective (Φ ∘ₗ lmapDomain R R f)) (hc : Φ (single (f c) 1) = single c (η : R))
    {b : Y →₀ R} (hb : D b = single c 1) :
    ∃ t : X →₀ R, (∀ x ∉ Set.range f, t x = 0) ∧ ∀ x ∉ T, A t x = single (f c) 1 x := by
  classical
  obtain ⟨t, ht⟩ := hbij.surjective ((η : R) • b)
  rw [LinearMap.comp_apply, lmapDomain_apply] at ht
  have ht0 : ∀ x ∉ Set.range f, t.mapDomain f x = 0 := fun x hx => mapDomain_of_notMem_range t x hx
  have hA0 : ∀ x ∉ T, x ∉ Set.range f → A (t.mapDomain f) x = 0 := fun x hx hx' =>
    apply_eq_zero fun z hz => by_contra fun h0 => hx' (by
      by_cases hz' : z ∈ Set.range f
      · obtain ⟨y, rfl⟩ := hz'
        exact hA y x hx h0
      · exact absurd (ht0 z hz') hz)
  refine ⟨t.mapDomain f, ht0, ?_⟩
  -- the part of the boundary in the range of `f`
  let u := (A (t.mapDomain f)).comapDomain f hf.injOn
  have hu : u = single c 1 := hbij.injective (by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply, lmapDomain_apply,
      mapDomain_single, hc, ← smul_single_one, ← hb, ← map_smul, ← ht, ← hΦ]
    refine Finsupp.ext fun y => apply_congr fun x => ?_
    by_cases hx : x ∈ Set.range f
    · obtain ⟨z, rfl⟩ := hx
      rw [mapDomain_apply hf, comapDomain_apply]
    · by_cases hxT : x ∈ T
      · rw [hT x hxT, Finsupp.zero_apply, mul_zero, mul_zero]
      · rw [mapDomain_of_notMem_range _ _ hx, hA0 x hxT hx])
  intro x hx
  by_cases hx' : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx'
    rw [single_apply_left hf, ← hu, comapDomain_apply]
  · rw [hA0 x hx hx', single_eq_of_ne fun e => hx' ⟨c, e.symm⟩]

/-- **The image of the leading cycle** is a multiple of `c` by a unit, up to boundaries. -/
theorem IsStepped.exists_apply_eq [Finite X] [Finite Y] (h : IsStepped A B deg s p q) (hs : 2 ≤ s)
    (hB : ∀ v, B (B v) = 0) (hx : A x = 0) (hxp : IsLed deg s p x) (hΦ : ∀ v, Φ (A v) = D (Φ v))
    (hdeg : ∀ y z, Φ (single y 1) z ≠ 0 → deg' z = deg y)
    (hp : Φ (single p 1) = single c (η : R)) (hc : D (single c 1) = 0)
    (hD : ∀ y y', D (single y 1) y' ≠ 0 → deg' y' = deg' y - 1)
    (hT : ∀ y ∈ T, Φ (single y 1) = 0) (hq : q ∈ T)
    (hA : ∀ y z, (y ∈ T ∨ z ∉ T) → A (single y 1) z ≠ 0 → deg z = deg y - 1)
    (hbd : ∀ b, D b = single c 1 →
      ∃ t, (∀ y ∈ T, t y = 0) ∧ ∀ y ∉ T, A t y = single p 1 y)
    (hlow : (∀ b, D b ≠ single c 1) → ∀ (v : Y →₀ R) (e : ℤ), e < deg p → e ≡ deg p [ZMOD s] →
      D v = 0 → (∀ y, v y ≠ 0 → deg' y = e ∧ ∃ x, Φ (single x 1) y ≠ 0) → ∃ b, D b = v) :
    ∃ b, Φ x = single c (η : R) + D b := by
  by_cases h0 : ∃ b, D b = single c 1
  swap
  · exact hxp.exists_apply_eq hx hΦ hdeg hp hc hD (hlow (not_exists.1 h0))
  obtain ⟨b, hb⟩ := h0
  obtain ⟨t, ht, htA⟩ := hbd b hb
  have hcη : D ((η : R) • b) = single c (η : R) := by rw [map_smul, hb, smul_single_one]
  obtain ⟨b', hb'⟩ := h.exists_apply_eq_of_boundary hs hB hx hxp hΦ hT hq
    (fun y hy z => hA y z (Or.inl hy)) (fun y _ z hz => hA y z (Or.inr hz)) ht htA
    ⟨_, hp.trans hcη.symm⟩
  exact ⟨b' - (η : R) • b, by rw [map_sub, hcη, hb', add_sub_cancel]⟩

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

/-- **The image of the cycle over a generator** of the plus homology is a multiple of `c` by a unit,
up to boundaries. -/
theorem IsStepped.exists_unit_apply_eq [Nontrivial R] {G : Type*} [Finite G] {κ : G → G → ℤ → R}
    {deg : G → ℤ} {p q : G × Flavour.hat.levels}
    {B : (G × Flavour.hat.levels →₀ R) →ₗ[R] (G × Flavour.hat.levels →₀ R)}
    (h : IsStepped (levelDifferential κ Flavour.hat.levels) B (fun x => deg x.1) s p q) (hs : 3 ≤ s)
    {Φ : (G × Flavour.hat.levels →₀ R) →ₗ[R] (Y →₀ R)}
    (hΦ : ∀ v, Φ (levelDifferential κ Flavour.hat.levels v) = D (Φ v))
    (himg : ∀ x, levelDifferential κ Flavour.hat.levels x = 0 → IsLed (fun x => deg x.1) s p x →
      ∃ b, Φ x = single c (η : R) + D b)
    (hneg : ∀ x y n, n < 0 → κ x y n = 0)
    (hsq : ∀ v, levelDifferential κ Flavour.plus.levels
      (levelDifferential κ Flavour.plus.levels v) = 0)
    (hdeg : ∀ x y n, κ x y n ≠ 0 → deg y ≡ deg x + 2 * n - 1 [ZMOD s])
    {v : G × Flavour.hat.levels →₀ R} (hv : levelDifferential κ Flavour.hat.levels v = 0) {e : ℤ}
    (hve : ∀ p, v p ≠ 0 → deg p.1 ≡ e [ZMOD s])
    (hgen : ∀ w, levelDifferential κ Flavour.plus.levels w = 0 → ∃ (k : R) (b : _),
      w = k • levelShift R G 0 Flavour.hat.levels Flavour.plus.levels v +
        levelDifferential κ Flavour.plus.levels b)
    (hfree : ∀ (k : R) b, k • levelShift R G 0 Flavour.hat.levels Flavour.plus.levels v =
      levelDifferential κ Flavour.plus.levels b → k = 0) :
    ∃ (u : Rˣ) (b : _), Φ v = single c (u : R) + D b := by
  have : Finite Flavour.hat.levels := Set.finite_singleton (0 : ℤ)
  obtain ⟨x, hx, hxp⟩ := h.exists_isLed (by omega)
  obtain ⟨b, hb⟩ := himg x hx hxp
  obtain ⟨u, b', rfl⟩ := exists_unit_smul_add hneg hsq hdeg hs hx (d := deg p.1)
    (fun e z he hz hze => h.exists_eq_smul_add (by omega) hx hxp
      (by rwa [show deg q.1 = deg p.1 + 1 from h.degree_last]) hz hze) hv hve hgen hfree
  refine ⟨u * η, (u : R) • b + Φ b', ?_⟩
  rw [map_add, map_smul, hb, hΦ, smul_add, smul_single, smul_eq_mul, Units.val_mul, map_add,
    map_smul, add_assoc]

end RefinedNotions
