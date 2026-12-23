import Canon.Lemmas.MainEquivalence.DeepBundles.Triangular

/-!
# Solutions of an equation in a group with triangular coordinates

Two groups map to a group with triangular coordinates, which has a family `s` of further elements.
If every coordinate is a difference of coordinates of elements of the two groups up to one of `s`,
then the equation `l * s y = g * r` has solutions for every `g`. They are given by free coordinates
if the solutions of the linear equations for each coordinate are.

## Main results

* `MainEquivalence.IsTriangular.existsUnique_solution`
-/

noncomputable section

namespace MainEquivalence

open PositiveGradedBialgebra

variable {Γ Γ₀ Γ₁ D : Type*} [Group Γ] [Group Γ₁] {M M₀ M₁ : D → Type*}
  [∀ d, AddCommGroup (M d)] [∀ d, AddCommGroup (M₁ d)] {ℓ : D → ℕ} {x : Γ → ∀ d, M d}
  {x₀ : Γ₀ → ∀ d, M₀ d} {x₁ : Γ₁ → ∀ d, M₁ d}

/-- **An equation in a group with triangular coordinates**: if every coordinate is a difference of
coordinates of elements of two groups up to one of the elements `s y`, and the values `κ` determine
which one, then `l * s y = g * r` has exactly one solution with given values `κ`. -/
theorem IsTriangular.existsUnique_solution [Finite D] (h : IsTriangular ℓ x)
    (h₀ : Function.Bijective x₀) (h₁ : Function.Bijective x₁) {ι₀ : Γ₀ → Γ} {ι₁ : Γ₁ →* Γ}
    {r₀ : ∀ d, M₀ d → M d} {r₁ : ∀ d, M₁ d →+ M d} (hr₀ : ∀ g d, x (ι₀ g) d = r₀ d (x₀ g d))
    (hr₁ : ∀ g d, x (ι₁ g) d = r₁ d (x₁ g d)) {Y : D → Type*} {s : (∀ d, Y d) → Γ}
    {ε : ∀ d, Y d → M d} (hs : ∀ y d, x (s y) d = ε d (y d)) {Z : D → Type*}
    [∀ d, AddCommGroup (Z d)] {κ : ∀ d, (M₀ d × M₁ d) × Y d → Z d}
    (hb : ∀ d, Function.Bijective fun p : (M₀ d × M₁ d) × Y d ↦
      (r₀ d p.1.1 - r₁ d p.1.2 + ε d p.2, κ d p)) (g : Γ) (z : ∀ d, Z d) :
    ∃! p : (∀ d, Y d) × Γ₀ × Γ₁, ι₀ p.2.1 * s p.1 = g * ι₁ p.2.2 ∧
      ∀ d, κ d ((x₀ p.2.1 d, -x₁ p.2.2⁻¹ d), p.1 d) = z d := by
  let e₀ := Equiv.ofBijective x₀ h₀
  let e₁ := Equiv.ofBijective x₁ h₁
  let l (a : ∀ d, (M₀ d × M₁ d) × Y d) : Γ₀ := e₀.symm fun d ↦ (a d).1.1
  let m (a : ∀ d, (M₀ d × M₁ d) × Y d) : Γ₁ := e₁.symm fun d ↦ -(a d).1.2
  let y (a : ∀ d, (M₀ d × M₁ d) × Y d) (d : D) : Y d := (a d).2
  have hl₀ (a) : x₀ (l a) = fun d ↦ (a d).1.1 := e₀.apply_symm_apply _
  have hm₁ (a) : x₁ (m a) = fun d ↦ -(a d).1.2 := e₁.apply_symm_apply _
  have hl (a d) : x (ι₀ (l a)) d = r₀ d (a d).1.1 := by rw [hr₀, hl₀]
  have hm (a d) : x (ι₁ (m a)) d = -r₁ d (a d).1.2 := by rw [hr₁, hm₁, map_neg]
  let P (a : ∀ d, (M₀ d × M₁ d) × Y d) : Γ := ι₀ (l a) * s (y a) * ι₁ (m a)
  let f (a : ∀ d, (M₀ d × M₁ d) × Y d) (d : D) : M d × Z d := (x (P a) d, κ d (a d))
  have hf : Function.Bijective f := by
    refine bijective_of_sub_eq ℓ hb fun d a b hab ↦ Prod.ext ?_ rfl
    have el : ∀ c, ℓ c < ℓ d → x (ι₀ (l a)) c = x (ι₀ (l b)) c := fun c hc ↦ by
      rw [hl, hl, hab c hc]
    have es : ∀ c, ℓ c < ℓ d → x (s (y a)) c = x (s (y b)) c := fun c hc ↦ by
      rw [hs, hs, show y a c = y b c from congrArg Prod.snd (hab c hc)]
    have em : ∀ c, ℓ c < ℓ d → x (ι₁ (m a)) c = x (ι₁ (m b)) c := fun c hc ↦ by
      rw [hm, hm, hab c hc]
    refine (h.mul_sub_mul (h.mul_eq_mul el es) em).trans ?_
    rw [h.mul_sub_mul el es, hl, hl, hm, hm, hs, hs]
    show _ = (r₀ d (a d).1.1 - r₁ d (a d).1.2 + ε d (a d).2) -
      (r₀ d (b d).1.1 - r₁ d (b d).1.2 + ε d (b d).2)
    abel
  obtain ⟨a, ha, hu⟩ := hf.existsUnique fun d ↦ (x g d, z d)
  have hPa : P a = g := h.bijective.1 (funext fun d ↦ congrArg Prod.fst (congrFun ha d))
  refine ⟨(y a, l a, (m a)⁻¹), ⟨?_, fun d ↦ ?_⟩, fun ⟨c, u, v⟩ ⟨hp, hκ⟩ ↦ ?_⟩
  · change ι₀ (l a) * s (y a) = g * ι₁ (m a)⁻¹
    rw [map_inv, ← hPa, mul_inv_cancel_right]
  · show κ d ((x₀ (l a) d, -x₁ (m a)⁻¹⁻¹ d), y a d) = z d
    rw [inv_inv, hl₀, hm₁, neg_neg]
    exact congrArg Prod.snd (congrFun ha d)
  · let b (d : D) : (M₀ d × M₁ d) × Y d := ((x₀ u d, -x₁ v⁻¹ d), c d)
    have hlb : l b = u := e₀.symm_apply_apply u
    have hmb : m b = v⁻¹ :=
      (congrArg e₁.symm (funext fun d ↦ neg_neg _)).trans (e₁.symm_apply_apply v⁻¹)
    have hb : P b = g := by
      change ι₀ (l b) * s c * ι₁ (m b) = g
      rw [hlb, hmb, map_inv, mul_inv_eq_iff_eq_mul]
      exact hp
    rw [← hu b (funext fun d ↦ Prod.ext (congrFun (congrArg x hb) d) (hκ d)), hlb, hmb, inv_inv]

end MainEquivalence
