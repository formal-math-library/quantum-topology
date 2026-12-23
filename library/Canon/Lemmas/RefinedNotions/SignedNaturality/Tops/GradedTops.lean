/-
The highest class of a complex with graded basis.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.MarkedHomology
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The highest class of a graded complex

Let a complex have a basis with degrees.  A chain of degree `e` is a graded top when its class
generates the classes of that degree freely and all cycles of higher degree are boundaries.  Maps
that shift the degrees, and that are bijective on the classes from degree `e` on, take graded tops
to graded tops.

## Main definitions

* `RefinedNotions.SignedNaturality.ShiftsDegree M M' c φ`: the map `φ` shifts the degrees by `c`.
* `RefinedNotions.SignedNaturality.IsGradedTop d M e t`: the chain `t` of degree `e` is a graded top.

## Main results

* `RefinedNotions.SignedNaturality.IsGradedTop.exists_unit`: they are unique up to units.
* `RefinedNotions.SignedNaturality.IsGradedTop.map`: maps that are bijective on high classes.
* `RefinedNotions.SignedNaturality.IsGradedTop.map_of_bijective`: maps that are bijective on classes.
* `RefinedNotions.SignedNaturality.IsGradedTop.map_of_exact`: subcomplexes.
-/

open Finsupp

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {R A A' : Type*} [CommRing R]

variable (R) in
/-- The chains of degree `k`. -/
abbrev chainsOfDegree (M : A → ℤ) (k : ℤ) : Submodule R (A →₀ R) :=
  supported R R {x | M x = k}

/-- The map `φ` shifts the degrees by `c`. -/
def ShiftsDegree (M : A → ℤ) (M' : A' → ℤ) (c : ℤ) (φ : (A →₀ R) →ₗ[R] (A' →₀ R)) : Prop :=
  ∀ x, φ (single x 1) ∈ chainsOfDegree R M' (M x + c)

/-- The class of the chain `t` of degree `e` generates the classes of degree `e` freely, and the
cycles of higher degree are boundaries. -/
structure IsGradedTop (d : (A →₀ R) →ₗ[R] (A →₀ R)) (M : A → ℤ) (e : ℤ) (t : A →₀ R) : Prop where
  /-- The class generates those of its degree. -/
  isFreeTop : IsFreeTop d (chainsOfDegree R M e) t
  /-- There are no classes of higher degree. -/
  mem_range {k : ℤ} (hk : e < k) {s : A →₀ R} (hs : s ∈ chainsOfDegree R M k) (h0 : d s = 0) :
    s ∈ LinearMap.range d

variable {d : (A →₀ R) →ₗ[R] (A →₀ R)} {d' : (A' →₀ R) →ₗ[R] (A' →₀ R)} {M : A → ℤ} {M' : A' → ℤ}
  {c e : ℤ} {t : A →₀ R} {φ : (A →₀ R) →ₗ[R] (A' →₀ R)}

section Two

variable [Nontrivial R] (h : IsGradedTop d M e t) {N : A → ℤ} {e' : ℤ} {t' : A →₀ R}
  (h' : IsGradedTop d N e' t') (hN : ∀ x y, N x - N y = M x - M y)
include h h' hN

/-- **Two graded tops** for degrees with the same differences have the same chains of top degree. -/
theorem IsGradedTop.chainsOfDegree_eq : chainsOfDegree R N e' = chainsOfDegree R M e := by
  have hne : ∀ {M e t}, IsGradedTop d M e t → t ∉ LinearMap.range d := fun {M e t} h hr =>
    one_ne_zero (h.isFreeTop.eq_zero_of_smul_mem_range (1 : R) (by rwa [one_smul]))
  obtain ⟨x, hx⟩ : ∃ x, t x ≠ 0 := by
    by_contra! h0
    exact hne h ⟨0, (map_zero d).trans (Finsupp.ext h0).symm⟩
  have hc : ∀ k, chainsOfDegree R N k = chainsOfDegree R M (k - (N x - M x)) := fun k =>
    congrArg (supported R R) (Set.ext fun y => by
      have := hN x y
      exact (by omega : N y = k ↔ M y = k - (N x - M x)))
  rw [hc]
  obtain ⟨ht, ht0, -⟩ := h.isFreeTop
  obtain ⟨ht', ht0', -⟩ := h'.isFreeTop
  rcases lt_trichotomy (e' - (N x - M x)) e with hlt | he | hlt
  · exact absurd (h'.mem_range (k := e + (N x - M x)) (by omega)
      (by rwa [hc, add_sub_cancel_right]) ht0) (hne h)
  · rw [he]
  · exact absurd (h.mem_range hlt (hc e' ▸ ht') ht0') (hne h')

/-- They differ by a unit and a boundary. -/
theorem IsGradedTop.exists_unit : ∃ u : Rˣ, t - u • t' ∈ LinearMap.range d :=
  h.isFreeTop.exists_unit (h.chainsOfDegree_eq h' hN ▸ h'.isFreeTop)

end Two

/-- Graded tops for other degrees with the same differences. -/
theorem IsGradedTop.of_sub_eq (h : IsGradedTop d M e t) {N : A → ℤ}
    (hN : ∀ x y, N x - N y = M x - M y) : ∃ e', IsGradedTop d N e' t := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, N x = M x + c := by
    rcases isEmpty_or_nonempty A with hA | ⟨⟨y⟩⟩
    · exact ⟨0, fun x => hA.elim x⟩
    · exact ⟨N y - M y, fun x => by have := hN x y; omega⟩
  have hk : ∀ k, chainsOfDegree R N (k + c) = chainsOfDegree R M k := fun k =>
    congrArg (supported R R) (Set.ext fun x => by simp [hc])
  exact ⟨e + c, (hk e).symm ▸ h.isFreeTop, fun {k} hlt s hs =>
    h.mem_range (k := k - c) (by omega) (by rwa [← hk, sub_add_cancel])⟩

/-- Graded tops of a differential times a unit. -/
theorem IsGradedTop.smul (h : IsGradedTop d M e t) (u : Rˣ) : IsGradedTop ((u : R) • d) M e t := by
  have h0 : ∀ s, ((u : R) • d) s = 0 ↔ d s = 0 := fun s => u.isUnit.smul_eq_zero
  have hr : LinearMap.range ((u : R) • d) = LinearMap.range d := by
    refine (LinearMap.range_smul_le_range d _).antisymm ?_
    have := LinearMap.range_smul_le_range ((u : R) • d) (↑u⁻¹ : R)
    rwa [smul_smul, u.inv_mul, one_smul] at this
  obtain ⟨⟨ht, ht0, hfree, hgen⟩, hhigh⟩ := h
  exact ⟨⟨ht, (h0 t).2 ht0, hr ▸ hfree, fun s hs hs0 => hr ▸ hgen s hs ((h0 s).1 hs0)⟩,
    fun hk s hs hs0 => hr ▸ hhigh hk hs ((h0 s).1 hs0)⟩

/-- Graded tops times units. -/
theorem IsGradedTop.units_smul (h : IsGradedTop d M e t) (u : Rˣ) : IsGradedTop d M e (u • t) where
  isFreeTop := (h.isFreeTop.of_sub_smul_mem_range (Submodule.smul_mem _ (u : R) h.isFreeTop.mem)
    (by rw [map_smul, h.isFreeTop.map_eq_zero, smul_zero]) (q := ↑u⁻¹) (by
      rw [smul_smul, u.inv_mul, one_smul, sub_self]
      exact zero_mem _)).1
  mem_range := h.mem_range

section Degree

variable (hφ : ShiftsDegree M M' c φ)
include hφ

/-- Chains of one degree go to chains of one degree. -/
theorem ShiftsDegree.mem {k : ℤ} {s : A →₀ R} (hs : s ∈ chainsOfDegree R M k) :
    φ s ∈ chainsOfDegree R M' (k + c) := by
  rw [chainsOfDegree, supported_eq_span_single] at hs
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h h' => ?_) (fun r _ _ h => ?_) hs
  · rintro _ ⟨x, rfl, rfl⟩
    exact hφ x
  · rw [map_add]
    exact add_mem h h'
  · rw [map_smul]
    exact Submodule.smul_mem _ r h

open Classical in
/-- The parts of one degree. -/
theorem ShiftsDegree.filter (k : ℤ) (s : A →₀ R) :
    φ (s.filter (M · = k)) = (φ s).filter (M' · = k + c) := by
  induction s using Finsupp.induction_linear with
  | zero => rw [filter_zero, map_zero, filter_zero]
  | add s t hs ht => rw [filter_add, map_add, map_add, filter_add, hs, ht]
  | single x r =>
    have h := (mem_supported' _ _).1 (hφ.mem (single_mem_supported R r (a := x) rfl))
    by_cases hx : M x = k
    · rw [filter_single_of_pos (M · = k) hx]
      refine (filter_eq_self_iff _ _ |>.2 fun v hv => ?_).symm
      by_contra hne
      exact hv (h v fun e => hne (e.trans (by rw [hx])))
    · rw [filter_single_of_neg (M · = k) hx, map_zero]
      refine (filter_eq_zero_iff _ _ |>.2 fun v hv => ?_).symm
      exact h v fun e => hx (add_right_cancel (e.symm.trans hv))

end Degree

/-- **Maps that are bijective on the classes from degree `e` on** take graded tops of this degree to
graded tops. -/
theorem IsGradedTop.map (h : IsGradedTop d M e t) (hφ : ShiftsDegree M M' c φ)
    (h0 : ∀ s, d s = 0 → d' (φ s) = 0)
    (hr : ∀ k ≥ e, ∀ s ∈ chainsOfDegree R M k, d s = 0 →
      (φ s ∈ LinearMap.range d' ↔ s ∈ LinearMap.range d))
    (hs : ∀ k ≥ e, ∀ v ∈ chainsOfDegree R M' (k + c), d' v = 0 →
      ∃ s ∈ chainsOfDegree R M k, d s = 0 ∧ v - φ s ∈ LinearMap.range d') :
    IsGradedTop d' M' (e + c) (φ t) where
  isFreeTop := by
    obtain ⟨ht, ht0, hfree, hgen⟩ := h.isFreeTop
    refine ⟨hφ.mem ht, h0 t ht0, fun r hrt => ?_, fun v hv hv0 => ?_⟩
    · rw [← map_smul] at hrt
      exact hfree r ((hr e le_rfl _ (Submodule.smul_mem _ r ht) (by rw [map_smul, ht0,
        smul_zero])).1 hrt)
    · obtain ⟨s, hse, hs0, hvs⟩ := hs e le_rfl v hv hv0
      obtain ⟨r, hrs⟩ := hgen s hse hs0
      refine ⟨r, ?_⟩
      have := add_mem hvs ((hr e le_rfl _ (sub_mem hse (Submodule.smul_mem _ r ht))
        (by rw [map_sub, map_smul, hs0, ht0, smul_zero, sub_zero])).2 hrs)
      rwa [map_sub, map_smul, sub_add_sub_cancel] at this
  mem_range {k} hk v hv hv0 := by
    obtain ⟨s, hse, hs0, hvs⟩ := hs (k - c) (by omega) v (by rwa [sub_add_cancel]) hv0
    have := add_mem hvs ((hr (k - c) (by omega) s hse hs0).2 (h.mem_range (by omega) hse hs0))
    rwa [sub_add_cancel] at this

open Classical in
/-- The parts of a chain are chains of one degree. -/
theorem filter_mem_chainsOfDegree (k : ℤ) (s : A →₀ R) :
    s.filter (M · = k) ∈ chainsOfDegree R M k :=
  (mem_supported' _ _).2 fun _ hx => filter_apply_neg _ _ hx

open Classical in
/-- The part of its degree of a chain of one degree. -/
theorem filter_eq_self_of_mem {k : ℤ} {s : A →₀ R} (hs : s ∈ chainsOfDegree R M k) :
    s.filter (M · = k) = s :=
  filter_eq_self_iff _ _ |>.2 fun x hx => by
    by_contra hne
    exact hx ((mem_supported' _ _).1 hs x hne)

/-- **Maps that are bijective on classes** take graded tops to graded tops. -/
theorem IsGradedTop.map_of_bijective (h : IsGradedTop d M e t) (hφ : ShiftsDegree M M' c φ)
    (hd : ShiftsDegree M M (-1) d) (hd' : ShiftsDegree M' M' (-1) d')
    (h0 : ∀ s, d s = 0 → d' (φ s) = 0)
    (hr : ∀ s, d s = 0 → (φ s ∈ LinearMap.range d' ↔ s ∈ LinearMap.range d))
    (hs : ∀ v, d' v = 0 → ∃ s, d s = 0 ∧ v - φ s ∈ LinearMap.range d') :
    IsGradedTop d' M' (e + c) (φ t) := by
  classical
  refine h.map hφ h0 (fun _ _ s _ => hr s) fun k _ v hv hv0 => ?_
  obtain ⟨s, hs0, w, hw⟩ := hs v hv0
  refine ⟨s.filter (M · = k), filter_mem_chainsOfDegree k s, ?_, w.filter (M' · = k + c + 1), ?_⟩
  · rw [hd.filter, hs0, filter_zero]
  · rw [hd'.filter, hw, hφ.filter, add_neg_cancel_right, filter_sub, filter_eq_self_of_mem hv]

/-- **A subcomplex whose quotient has no classes from degree `e` on** has the graded tops of the
whole complex. -/
theorem IsGradedTop.map_of_exact (h : IsGradedTop d M e t) {B : Type*} {M'' : B → ℤ}
    {d'' : (B →₀ R) →ₗ[R] (B →₀ R)} {ψ : (A' →₀ R) →ₗ[R] (B →₀ R)} (hφ : ShiftsDegree M M' 0 φ)
    (hψ : ShiftsDegree M' M'' 0 ψ) (hd' : ShiftsDegree M' M' (-1) d') (hsq : ∀ v, d' (d' v) = 0)
    (hinj : Function.Injective φ) (hex : ∀ v, ψ v = 0 ↔ ∃ s, φ s = v)
    (hsurj : Function.Surjective ψ) (h₁ : ∀ s, d' (φ s) = φ (d s)) (h₂ : ∀ v, ψ (d' v) = d'' (ψ v))
    (hq : ∀ k ≥ e, ∀ z ∈ chainsOfDegree R M'' k, d'' z = 0 → z ∈ LinearMap.range d'') :
    IsGradedTop d' M' e (φ t) := by
  classical
  -- cycles of the quotient of high degree are boundaries
  have key : ∀ k ≥ e, ∀ v ∈ chainsOfDegree R M' k, ψ (d' v) = 0 → ∃ s w, φ s + d' w = v :=
    fun k hk v hv h0 => by
      have hv' := hψ.mem hv
      rw [add_zero] at hv'
      obtain ⟨z, hz⟩ := hq k hk _ hv' ((h₂ v).symm.trans h0)
      obtain ⟨w, rfl⟩ := hsurj z
      obtain ⟨s, hs⟩ := (hex (v - d' w)).1 (by rw [map_sub, h₂, hz, sub_self])
      exact ⟨s, w, by rw [hs, sub_add_cancel]⟩
  have hφe : ∀ k s, φ (s.filter (M · = k)) = (φ s).filter (M' · = k) := fun k s => by
    rw [hφ.filter, add_zero]
  have hde : ∀ k w, d' (w.filter (M' · = k + 1)) = (d' w).filter (M' · = k) := fun k w => by
    rw [hd'.filter, add_neg_cancel_right]
  rw [← add_zero e]
  refine h.map hφ (fun s hs => by rw [h₁, hs, map_zero]) (fun k hk s hs hs0 => ⟨fun ⟨w, hw⟩ => ?_,
    fun ⟨y, hy⟩ => ⟨φ y, by rw [h₁, hy]⟩⟩) fun k hk v hv hv0 => ?_
  · have hw' : d' (w.filter (M' · = k + 1)) = φ s := by
      rw [hde, hw, ← hφe, filter_eq_self_of_mem hs]
    obtain ⟨y, z, e₁⟩ := key (k + 1) (by omega) _ (filter_mem_chainsOfDegree _ w)
      (hw' ▸ (hex _).2 ⟨s, rfl⟩)
    refine ⟨y, hinj ?_⟩
    rw [← h₁, ← hw', ← e₁, map_add, hsq, add_zero]
  · rw [add_zero] at hv
    obtain ⟨s, w, rfl⟩ := key k hk v hv (by rw [hv0, map_zero])
    have e₁ : φ (s.filter (M · = k)) + d' (w.filter (M' · = k + 1)) = φ s + d' w := by
      rw [hφe, hde, ← filter_add, filter_eq_self_of_mem hv]
    refine ⟨s.filter (M · = k), filter_mem_chainsOfDegree k s, hinj ?_, _,
      (sub_eq_of_eq_add' e₁.symm).symm⟩
    rw [← h₁, map_zero, ← hv0, ← e₁, map_add, hsq, add_zero]

end RefinedNotions.SignedNaturality
