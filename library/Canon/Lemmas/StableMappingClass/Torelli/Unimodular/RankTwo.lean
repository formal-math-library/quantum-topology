/-
A transport on a hyperbolic plane comes from a function on primitive vectors.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Square

/-!
# The case of one hyperbolic plane

In rank two the height `|ω(a, x)|` of a primitive vector can be lowered to one along adjacent
vectors, any two lower neighbours of a vector are joined through lower neighbours, and vectors
of height above one with the same height are never adjacent.

## Main results

* `StableMappingClass.Unimodular.IsTransport.exists_potential_of_plane`
-/

namespace StableMappingClass.Unimodular

variable {V G : Type*} [AddCommGroup V] [Group G] {ω : LinearMap.BilinForm ℤ V} {τ : V → V → G}

/-- The form is a hyperbolic plane with basis `a`, `b`. -/
structure IsPlane (ω : LinearMap.BilinForm ℤ V) (a b : V) : Prop where
  pairing : ω a b = 1
  expand : ∀ v, v = ω v b • a + ω a v • b

namespace IsPlane

variable {a b : V} (hpl : IsPlane ω a b) (h : IsLattice ω)
include hpl h

/-- The form in coordinates. -/
theorem form_eq (v w : V) : ω v w = ω v b * ω a w - ω a v * ω w b := by
  conv_lhs => rw [hpl.expand v, hpl.expand w]
  simp [h.alt, h.swap a b, hpl.pairing]
  ring

/-- Expansion in an adjacent pair. -/
theorem expand_adj {x y : V} (hxy : Adj ω x y) (v : V) :
    v = (ω x y * ω v y) • x + (ω x y * ω x v) • y := by
  have hab : ∀ w : V, ω w b = ω v b → ω a w = ω a v → v = w := fun w h₁ h₂ => by
    rw [hpl.expand v, hpl.expand w, h₁, h₂]
  apply hab
  · simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hxy2 := hxy.mul_self
    rw [hpl.form_eq h x y, hpl.form_eq h v y, hpl.form_eq h x v] at *
    linear_combination (ω v b) * hxy2
  · simp only [map_add, map_zsmul, smul_eq_mul]
    have hxy2 := hxy.mul_self
    rw [hpl.form_eq h x y, hpl.form_eq h v y, hpl.form_eq h x v] at *
    linear_combination (ω a v) * hxy2

/-- A primitive vector of height zero is `a` or `-a`. -/
theorem eq_of_height_zero {x : V} (hx : IsPrimitive ω x) (h0 : ω a x = 0) : x = a ∨ x = -a := by
  obtain ⟨w, hw⟩ := hx
  rw [hpl.form_eq h, h0, zero_mul, sub_zero] at hw
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hw with e | e
  · exact Or.inl (by rw [hpl.expand x, h0, e]; simp)
  · exact Or.inr (by rw [hpl.expand x, h0, e]; simp)

omit hpl in
/-- A primitive vector of height above one has a lower neighbour. -/
theorem exists_lower {x : V} (hx : IsPrimitive ω x) (h2 : 1 < (ω a x).natAbs) :
    ∃ c, Adj ω c x ∧ (ω a c).natAbs < (ω a x).natAbs := by
  obtain ⟨w, hw⟩ := hx
  refine ⟨w - (ω a w / ω a x) • x, Or.inr (by simp [h.alt, h.swap x w, hw]), ?_⟩
  have : ω a (w - (ω a w / ω a x) • x) = ω a w % ω a x := by
    simp [Int.emod_def, mul_comm]
  rw [this]
  have h₁ := Int.emod_nonneg (ω a w) (b := ω a x) (by omega)
  have h₂ := Int.emod_lt_abs (ω a w) (b := ω a x) (by omega)
  rw [Int.abs_eq_natAbs] at h₂
  omega

/-- Adjacent vectors of height above one have different heights. -/
theorem height_ne {x y : V} (hxy : Adj ω x y) (h2 : 1 < (ω a x).natAbs) :
    (ω a y).natAbs ≠ (ω a x).natAbs := by
  intro he
  have hd : ((ω a x).natAbs : ℤ) ∣ ω x y := by
    rw [hpl.form_eq h x y]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natAbs_dvd.2 (Int.natAbs_dvd_natAbs.1 (by rw [he]))) _)
      (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _)
  have := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast, adj_iff_natAbs.1 hxy] at this
  have := Nat.le_of_dvd one_pos this
  omega

end IsPlane

open Classical in
/-- The potential: explicit up to height one, and continued along chosen lower neighbours. -/
noncomputable def descend (ω : LinearMap.BilinForm ℤ V) (τ : V → V → G) (a b : V) (x : V) : G :=
  if (ω a x).natAbs ≤ 1 then
    if x = a then 1 else if ω a x = 0 then τ a b * τ b (-a) else τ a x
  else if hlow : ∃ c, Adj ω c x ∧ (ω a c).natAbs < (ω a x).natAbs then
    descend ω τ a b hlow.choose * τ hlow.choose x
  else 1
termination_by (ω a x).natAbs
decreasing_by exact hlow.choose_spec.2

namespace IsTransport

/-- **No further cycles in rank two.**  On a hyperbolic plane every transport is the coboundary
of a function. -/
theorem exists_potential_of_plane (hτ : IsTransport ω τ) (h : IsLattice ω) {a b : V}
    (hpl : IsPlane ω a b) : ∃ f : V → G, ∀ x y, Adj ω x y → τ x y = (f x)⁻¹ * f y := by
  set f := descend ω τ a b with hf
  refine ⟨f, fun x y hxy => ?_⟩
  suffices key : ∀ n, ∀ x y, Adj ω x y → (ω a y).natAbs ≤ (ω a x).natAbs →
      (ω a x).natAbs = n → τ x y = (f x)⁻¹ * f y by
    rcases le_total (ω a y).natAbs (ω a x).natAbs with hle | hle
    · exact key _ x y hxy hle rfl
    · rw [hτ.inv y x (h.adj_symm hxy), key _ y x (h.adj_symm hxy) hle rfl]
      group
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hxy hle hn
    by_cases hsmall : n ≤ 1
    · have fa : f a = 1 := by simp [hf, descend, h.alt]
      have fna : f (-a) = τ a b * τ b (-a) := by
        have hne : -a ≠ a := fun e => by
          have := congrArg (fun v => ω v b) e
          simp [hpl.pairing] at this
        simp [hf, descend, h.alt, hne]
      have f1 : ∀ v, (ω a v).natAbs = 1 → f v = τ a v := fun v hv => by
        have hne : v ≠ a := fun e => by rw [e, h.alt] at hv; simp at hv
        rw [hf, descend, if_pos (le_of_eq hv), if_neg hne, if_neg (fun h0 => by simp [h0] at hv)]
      have hx1 : (ω a x).natAbs = 1 := by
        by_contra hne
        have hx0 : ω a x = 0 := by omega
        have hy0 : ω a y = 0 := by omega
        rcases hpl.eq_of_height_zero h hxy.isPrimitive hx0 with rfl | rfl <;>
          rcases hxy with e | e <;> simp [hy0] at e
      have hax : Adj ω a x := adj_iff_natAbs.2 hx1
      rw [f1 x hx1]
      by_cases hy1 : (ω a y).natAbs = 1
      · rw [f1 y hy1, ← hτ.triangle h hax hxy (adj_iff_natAbs.2 hy1)]
        group
      · have hy0 : ω a y = 0 := by omega
        rcases hpl.eq_of_height_zero h (h.adj_symm hxy).isPrimitive hy0 with rfl | rfl
        · rw [fa, hτ.inv y x hax]; simp
        · have hc : IsCommon ω a (-a) b :=
            ⟨Or.inl hpl.pairing, Or.inr (by simp [hpl.pairing])⟩
          have hd : IsCommon ω a (-a) x := ⟨hax, h.adj_symm hxy⟩
          rw [fna, show τ a b * τ b (-a) = τ a x * τ x (-a) from hτ.agree h hc hd]
          group
    · have hn2 : 1 < (ω a x).natAbs := by omega
      have step : ∀ c d, Adj ω c x → Adj ω d x → (ω a c).natAbs < n → (ω a d).natAbs < n →
          Adj ω c d → f c * τ c x = f d * τ d x := by
        intro c d hc hd hc' hd' hcd
        have hcd' : τ c d = (f c)⁻¹ * f d := by
          rcases le_total (ω a d).natAbs (ω a c).natAbs with hl | hl
          · exact ih _ hc' c d hcd hl rfl
          · rw [hτ.inv d c (h.adj_symm hcd), ih _ hd' d c (h.adj_symm hcd) hl rfl]
            group
        rw [← hτ.triangle h hcd hd hc, hcd']
        group
      have same : ∀ c d, Adj ω c x → Adj ω d x → (ω a c).natAbs < n → (ω a d).natAbs < n →
          f c * τ c x = f d * τ d x := by
        intro c d hc hd hc' hd'
        have hxc := h.adj_symm hc
        set k := ω x c * ω d c with hk
        set s := ω x c * ω x d with hs
        have hd0 : d = k • x + s • c := hpl.expand_adj h hxc d
        have hs1 : s = 1 ∨ s = -1 := by
          rcases hxc with e | e <;> rcases h.adj_symm hd with e' | e' <;> simp [hs, e, e']
        have hq : ω a d = k * ω a x + s * ω a c := by rw [hd0]; simp
        have hkb : k = -1 ∨ k = 0 ∨ k = 1 := by
          by_contra hk'
          have h2k : 2 ≤ k.natAbs := by omega
          have hmul : 2 * (ω a x).natAbs ≤ (k * ω a x).natAbs := by
            rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ h2k
          rcases hs1 with e | e <;> rw [e] at hq <;> omega
        have hcd : k ≠ 0 → Adj ω c d := fun hk0 => by
          rw [hd0]
          rcases hc with e | e <;> rcases hkb with e' | e' | e' <;>
            simp [Adj, h.alt, e, e'] at hk0 ⊢
        by_cases hk0 : k = 0
        swap
        · exact step c d hc hd hc' hd' (hcd hk0)
        rcases hs1 with e | e
        · rw [hd0, hk0, e]; simp
        have hd1 : d = -c := by rw [hd0, hk0, e]; simp
        have hc0 : ω a c ≠ 0 := fun h0 => by
          rcases hpl.eq_of_height_zero h hc.isPrimitive h0 with rfl | rfl
          · have := adj_iff_natAbs.1 hc; omega
          · have := adj_iff_natAbs.1 hc; simp at this; omega
        obtain ⟨σ, hσ, hlow⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
            (ω a (c + σ • x)).natAbs < n := by
          by_cases hpos : (0 ≤ ω a x) ↔ (0 ≤ ω a c)
          · exact ⟨-1, Or.inr rfl, by simp; omega⟩
          · exact ⟨1, Or.inl rfl, by simp; omega⟩
        have hmx : Adj ω (c + σ • x) x := by
          rcases hc with e | e <;> simp [Adj, h.alt, e]
        have hcm : Adj ω c (c + σ • x) := by
          rcases hc with e | e <;> rcases hσ with rfl | rfl <;> simp [Adj, h.alt, e]
        rw [hd1] at hd hd' ⊢
        exact (step c _ hc hmx hc' hlow hcm).trans
          (step _ _ hmx hd hlow hd' (h.adj_symm hcm).neg_right)
      have hlow := IsPlane.exists_lower (a := a) h hxy.isPrimitive hn2
      have hy : (ω a y).natAbs < n := by
        have := hpl.height_ne h hxy hn2; omega
      have fx : f x = f hlow.choose * τ hlow.choose x := by
        rw [hf, descend, if_neg (by omega), dif_pos hlow]
      rw [fx, same _ y hlow.choose_spec.1 (h.adj_symm hxy) (hn ▸ hlow.choose_spec.2) hy,
        hτ.inv x y hxy]
      group

end IsTransport

end StableMappingClass.Unimodular
