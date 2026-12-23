/-
Hedgehog fibrations of odd symplectic graded vector spaces.
-/
import Canon.FieldTheory.BVBFV.OddSymplectic

/-!
# Hedgehog fibrations

A linear map from an odd symplectic graded vector space to another one is a hedgehog fibration when
its source is the product, as an odd symplectic space over the target, of the target with a third
odd symplectic space, the fibre.  These are the maps whose adjoint preserves the forms.

## Main definitions

* `BVBFV.IsHedgehog b b' π`: the map `π` is a hedgehog fibration.

## Main results

* `BVBFV.isHedgehog_iff_exists_adjoint`: hedgehog fibrations and symplectic embeddings.
* `BVBFV.isHedgehog_fst`, `BVBFV.isHedgehog_id_iff`: projections of products and identities.
-/

open Module

universe u

namespace BVBFV

variable {V V' : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V' g)] [∀ g, Module ℝ (V' g)]

/-- The linear maps `π` are a **hedgehog fibration** of the odd symplectic space `(V, b)` over the
odd symplectic space `(V', b')`: over `V'`, the space `V` is the product of `V'` with an odd
symplectic space `F`, the fibre, and `b` is the sum of the forms of the two factors.  These are the
linear ones among the hedgehog fibrations of odd symplectic manifolds
(`QuantisationTheory.BVBFV.isHedgehog_iff_isHedgehogFibration`).

See more: cmr-perturbative-quantum-gauge p.17
See more: cmr-perturbative-quantum-gauge p.15
Convention: the linear case, with constant forms; over a vector space the bundle is a product. -/
def IsHedgehog (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ)
    (π : ∀ g, V g →ₗ[ℝ] V' g) : Prop :=
  ∃ (F : ℤ → Type u) (_ : ∀ g, AddCommGroup (F g)) (_ : ∀ g, Module ℝ (F g))
    (b'' : ∀ g h, F g →ₗ[ℝ] F h →ₗ[ℝ] ℝ) (φ : ∀ g, V g ≃ₗ[ℝ] V' g × F g),
    IsOddSymplectic b'' ∧ (∀ g v, (φ g v).1 = π g v) ∧
      ∀ g h v w, b g h v w = b' g h (φ g v).1 (φ h w).1 + b'' g h (φ g v).2 (φ h w).2

variable {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b' : ∀ g h, V' g →ₗ[ℝ] V' h →ₗ[ℝ] ℝ}
  {π : ∀ g, V g →ₗ[ℝ] V' g}

/-- A map with an adjoint that preserves the forms is inverse to it on the left. -/
theorem apply_adjoint (hb' : IsOddSymplectic b') {Φ : ∀ g, V' g →ₗ[ℝ] V g}
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b' g h x y)
    (hπ : ∀ g h x v, b g h (Φ g x) v = b' g h x (π h v)) (g : ℤ) (x : V' g) : π g (Φ g x) = x := by
  refine sub_eq_zero.1 (hb'.2.2.2.2 g _ fun h y => ?_)
  rw [hb'.2.2.2.1, map_sub, ← hπ, hΦ, sub_self]

/-- **Hedgehog fibrations are the maps whose adjoint preserves the forms.** -/
theorem isHedgehog_iff_exists_adjoint (hb : IsOddSymplectic b) (hb' : IsOddSymplectic b') :
    IsHedgehog b b' π ↔ ∃ Φ : ∀ g, V' g →ₗ[ℝ] V g,
      (∀ g h x y, b g h (Φ g x) (Φ h y) = b' g h x y) ∧
        ∀ g h x v, b g h (Φ g x) v = b' g h x (π h v) := by
  constructor
  · rintro ⟨F, _, _, b'', φ, -, hφ, hbφ⟩
    have h0 : ∀ g h (x : V' g) v, b g h ((φ g).symm (x, 0)) v = b' g h x (π h v) :=
      fun g h x v => by simp [hbφ, hφ]
    refine ⟨fun g => (φ g).symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _, fun g h x y => ?_, h0⟩
    exact (h0 g h x _).trans (by simp [← hφ])
  · rintro ⟨Φ, hΦ, hπ⟩
    have hπΦ := apply_adjoint hb' hΦ hπ
    have hker : ∀ g h (v : V g) (w : V h), π h w = 0 → b g h (Φ g (π g v)) w = 0 :=
      fun g h v w hw => by rw [hπ, hw, map_zero]
    let φ : ∀ g, V g ≃ₗ[ℝ] V' g × LinearMap.ker (π g) := fun g =>
      { toFun := fun v => (π g v, ⟨v - Φ g (π g v), by simp [hπΦ]⟩)
        map_add' := fun v w => Prod.ext (map_add _ _ _) (Subtype.ext (by simp; abel))
        map_smul' := fun c v => Prod.ext (map_smul _ _ _) (Subtype.ext (by simp [smul_sub]))
        invFun := fun x => Φ g x.1 + x.2
        left_inv := fun v => by simp
        right_inv := fun x => Prod.ext (by simp [hπΦ]) (Subtype.ext (by simp [hπΦ])) }
    refine ⟨fun g => LinearMap.ker (π g), inferInstance, inferInstance,
      fun g h => (b g h).domRestrict₁₂ _ _, φ, ⟨fun g => ?_, ?_, fun g h hgh => ?_,
        fun g h v w => hb.2.2.2.1 g h v w, fun g v hv => ?_⟩, fun g v => rfl, fun g h v w => ?_⟩
    · have := hb.1 g
      infer_instance
    · exact hb.2.1.subset fun g ⟨x, y, hxy⟩ => ⟨x, y, fun h => hxy (Subtype.ext h)⟩
    · exact LinearMap.ext₂ fun v w => LinearMap.congr_fun₂ (hb.2.2.1 g h hgh) v.1 w.1
    · refine Subtype.ext (hb.2.2.2.2 g v fun h w => ?_)
      have h0 : b g h v (w - Φ h (π h w)) = 0 := hv h ⟨w - Φ h (π h w), by simp [hπΦ]⟩
      rwa [map_sub, hb.2.2.2.1 g h _ (Φ h (π h w)), hker h g w v v.2, sub_zero] at h0
    · have h1 := hker g h v (w - Φ h (π h w)) (by simp [hπΦ])
      have h2 := hker h g w (v - Φ g (π g v)) (by simp [hπΦ])
      rw [hb.2.2.2.1] at h2
      show b g h v w = b' g h (π g v) (π h w) + b g h (v - Φ g (π g v)) (w - Φ h (π h w))
      rw [map_sub] at h1
      rw [map_sub, LinearMap.sub_apply] at h2
      simp only [map_sub, LinearMap.sub_apply, ← hΦ]
      linarith

/-- The projection of a product of two odd symplectic spaces is a hedgehog fibration. -/
theorem isHedgehog_fst {F : ℤ → Type u} [∀ g, AddCommGroup (F g)] [∀ g, Module ℝ (F g)]
    {b'' : ∀ g h, F g →ₗ[ℝ] F h →ₗ[ℝ] ℝ} (hb'' : IsOddSymplectic b'') :
    IsHedgehog (V := fun g => V' g × F g)
      (fun g h => (b' g h).compl₁₂ (.fst ℝ _ _) (.fst ℝ _ _) +
        (b'' g h).compl₁₂ (.snd ℝ _ _) (.snd ℝ _ _)) b' fun _ => .fst ℝ _ _ :=
  ⟨F, inferInstance, inferInstance, b'', fun _ => .refl ℝ _, hb'', fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩

/-- The identity is a hedgehog fibration only between equal forms. -/
theorem isHedgehog_id_iff {b₁ : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} (hb : IsOddSymplectic b)
    (hb₁ : IsOddSymplectic b₁) : IsHedgehog b b₁ (fun _ => .id) ↔ b = b₁ := by
  rw [isHedgehog_iff_exists_adjoint hb hb₁]
  constructor
  · rintro ⟨Φ, hΦ, hπ⟩
    refine funext₂ fun g h => LinearMap.ext₂ fun x y => ?_
    have h0 := apply_adjoint hb₁ hΦ hπ g x
    exact (congrArg (fun z => b g h z y) h0).symm.trans (hπ g h x y)
  · rintro rfl
    exact ⟨fun _ => .id, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end BVBFV
