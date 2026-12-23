/-
The determinant of the Mayer–Vietoris sequence of complexes.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Interchange

/-!
# The Mayer–Vietoris sequence in determinant lines

A complex `z` consists of the complexes `s` and `t` of its parts, and `p` is that of their common
part: `z → t × s → p` is a short exact sequence.  Let `a` consist of the cochains of `s` that vanish
on the common part.  Elements of the lines of `a` and `t` have a product in that of `z`, and those
of the lines of `a` and `p` have one in that of `s`.  The Mayer–Vietoris sequence relates the two.

## Main statements

* `RefinedNotions.DetGluing.isShortExact_difference`: the Mayer–Vietoris sequence.
* `RefinedNotions.DetGluing.isProduct_sum`: the products in determinant lines along it.
-/

open DetCohomology StatementNotions.OpenModuli Function

namespace RefinedNotions.DetGluing

universe u v

variable {R : Type u} [CommRing R] {A₀ A₁ P₀ P₁ S₀ S₁ T₀ T₁ Z₀ Z₁ : Type v} [AddCommGroup A₀]
  [AddCommGroup A₁] [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup S₀] [AddCommGroup S₁]
  [AddCommGroup T₀] [AddCommGroup T₁] [AddCommGroup Z₀] [AddCommGroup Z₁] [Module R A₀]
  [Module R A₁] [Module R P₀] [Module R P₁] [Module R S₀] [Module R S₁] [Module R T₀] [Module R T₁]
  [Module R Z₀] [Module R Z₁]

/-- The exact sequence of a module that consists of two parts. -/
theorem exact_difference {ε : A₀ →ₗ[R] Z₀} {τ : Z₀ →ₗ[R] T₀} {σ : Z₀ →ₗ[R] S₀} {ρ : S₀ →ₗ[R] P₀}
    {κ : T₀ →ₗ[R] P₀} (hι : Injective (σ.comp ε)) (hρ : Exact (σ.comp ε) ρ) (hε : Exact ε τ)
    (hτ : Surjective τ) (hκ : ∀ x, ρ (σ x) = κ (τ x)) :
    Injective (τ.prod σ) ∧ Exact (τ.prod σ) ((-κ).coprod ρ) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun ⟨y, w⟩ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h, h'⟩ := Prod.mk.inj hx
    obtain ⟨x, rfl⟩ := (hε x).1 h
    rw [(injective_iff_map_eq_zero _).1 hι x h', map_zero]
  · obtain ⟨x, rfl⟩ := hτ y
    obtain ⟨v, hv⟩ := (hρ (w - σ x)).1 (by
      rw [map_sub, hκ, sub_eq_neg_add]
      exact h)
    refine ⟨x + ε v, Prod.ext ?_ ?_⟩
    · simp [hε.apply_apply_eq_zero]
    · exact (map_add σ _ _).trans ((congrArg (σ x + ·) hv).trans (add_sub_cancel _ _))
  · rintro ⟨x, hx⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    simp [hκ]

variable {a : A₀ →ₗ[R] A₁} {p : P₀ →ₗ[R] P₁} {s : S₀ →ₗ[R] S₁} {t : T₀ →ₗ[R] T₁} {z : Z₀ →ₗ[R] Z₁}

/-- Two maps as one to the direct sum. -/
def toSum (τ : Square z t) (σ : Square z s) : Square z (t.prodMap s) where
  φ₀ := τ.φ₀.prod σ.φ₀
  φ₁ := τ.φ₁.prod σ.φ₁
  comm m := Prod.ext (τ.comm m) (σ.comm m)

/-- Two maps as one on the direct sum: the second minus the first. -/
def difference (κ : Square t p) (ρ : Square s p) : Square (t.prodMap s) p where
  φ₀ := (-κ.φ₀).coprod ρ.φ₀
  φ₁ := (-κ.φ₁).coprod ρ.φ₁
  comm m := by simp [κ.comm, ρ.comm]

variable {ι : Square a s} {ρ : Square s p} {ε : Square a z} {τ : Square z t} {σ : Square z s}
  {κ : Square t p}

/-- The Mayer–Vietoris sequence of complexes. -/
theorem isShortExact_difference (hs : IsShortExact ι ρ) (hz : IsShortExact ε τ)
    (hι : ε.comp σ = ι) (hκ : σ.comp ρ = τ.comp κ) :
    IsShortExact (toSum τ σ) (difference κ ρ) := by
  subst hι
  have h₀ := exact_difference hs.injective₀ hs.exact₀ hz.exact₀ hz.surjective₀
    (LinearMap.congr_fun (congrArg Square.φ₀ hκ))
  have h₁ := exact_difference hs.injective₁ hs.exact₁ hz.exact₁ hz.surjective₁
    (LinearMap.congr_fun (congrArg Square.φ₁ hκ))
  exact ⟨h₀.1, h₁.1, fun x => (hs.surjective₀ x).imp' (Prod.mk 0) fun y hy => by
    simp [difference, hy], fun x => (hs.surjective₁ x).imp' (Prod.mk 0) fun y hy => by
    simp [difference, hy], h₀.2, h₁.2⟩

variable (s t) in
/-- The second summand. -/
def inr : Square s (t.prodMap s) where
  φ₀ := .inr R T₀ S₀
  φ₁ := .inr R T₁ S₁
  comm m := by simp

variable (s t) in
/-- The projection to the first summand. -/
def fst : Square (t.prodMap s) t where
  φ₀ := .fst R T₀ S₀
  φ₁ := .fst R T₁ S₁
  comm _ := rfl

variable (t) in
/-- A map of the second summand. -/
def prodRight (ρ : Square s p) : Square (t.prodMap s) (t.prodMap p) where
  φ₀ := LinearMap.id.prodMap ρ.φ₀
  φ₁ := LinearMap.id.prodMap ρ.φ₁
  comm m := Prod.ext rfl (ρ.comm m.2)

variable (s t) in
theorem isShortExact_inr : IsShortExact (inr s t) (fst s t) where
  injective₀ := LinearMap.inr_injective
  injective₁ := LinearMap.inr_injective
  surjective₀ := LinearMap.fst_surjective
  surjective₁ := LinearMap.fst_surjective
  exact₀ := .inr_fst
  exact₁ := .inr_fst

variable (κ) in
theorem isShortExact_graph :
    IsShortExact (toSum (Square.id t) κ) (difference κ (Square.id p)) where
  injective₀ _ _ h := congrArg Prod.fst h
  injective₁ _ _ h := congrArg Prod.fst h
  surjective₀ y := ⟨(0, y), by simp [difference, Square.id]⟩
  surjective₁ y := ⟨(0, y), by simp [difference, Square.id]⟩
  exact₀ := fun ⟨x, y⟩ => ⟨fun h => ⟨x, Prod.ext rfl (neg_add_eq_zero.1 h)⟩, by
    rintro ⟨x, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact neg_add_cancel _⟩
  exact₁ := fun ⟨x, y⟩ => ⟨fun h => ⟨x, Prod.ext rfl (neg_add_eq_zero.1 h)⟩, by
    rintro ⟨x, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact neg_add_cancel _⟩

variable (t) in
theorem isShortExact_prodRight (hs : IsShortExact ι ρ) :
    IsShortExact (ι.comp (inr s t)) (prodRight t ρ) where
  injective₀ _ _ h := hs.injective₀ (congrArg Prod.snd h)
  injective₁ _ _ h := hs.injective₁ (congrArg Prod.snd h)
  surjective₀ := fun ⟨x, y⟩ => (hs.surjective₀ y).imp' (Prod.mk x) fun _ h => Prod.ext rfl h
  surjective₁ := fun ⟨x, y⟩ => (hs.surjective₁ y).imp' (Prod.mk x) fun _ h => Prod.ext rfl h
  exact₀ := fun ⟨x, y⟩ => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨rfl, h⟩ := Prod.mk.inj h
      exact ((hs.exact₀ y).1 h).imp fun _ h => Prod.ext rfl h
    · rintro ⟨w, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Prod.ext rfl (hs.exact₀.apply_apply_eq_zero w)
  exact₁ := fun ⟨x, y⟩ => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨rfl, h⟩ := Prod.mk.inj h
      exact ((hs.exact₁ y).1 h).imp fun _ h => Prod.ext rfl h
    · rintro ⟨w, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Prod.ext rfl (hs.exact₁.apply_apply_eq_zero w)

/-- The product along the Mayer–Vietoris sequence: with `ω_z = ω_a ω_t` and `ω_s = ω_a ω_p`, the
elements `ω_z ω_p` and `ω_s ω_t` agree up to the sign of the exchange of `ω_t` and `ω_p`. -/
theorem isProduct_sum (hs : IsShortExact ι ρ) (hz : IsShortExact ε τ) (hι : ε.comp σ = ι)
    (hκ : σ.comp ρ = τ.comp κ) (ra : Res a) (rp : Res p) (rt : Res t) {ωa : detLine a}
    {ωp : detLine p} {ωs : detLine s} {ωt : detLine t} {ωz : detLine z} {ω : detLine (t.prodMap s)}
    (pz : IsProduct ε τ ωa ωt ωz) (ps : IsProduct ι ρ ωa ωp ωs)
    (pω : IsProduct (toSum τ σ) (difference κ ρ) ωz ωp ω) : IsProduct (inr s t) (fst s t) ωs ωt
      (((-1) ^ ((rt.1.cx.rk₀ + rt.1.cx.rk₁) * (rp.1.cx.rk₀ + rp.1.cx.rk₁)) : R) • ω) := by
  have hι₀ := fun x => LinearMap.congr_fun (congrArg Square.φ₀ hι) x
  have hι₁ := fun x => LinearMap.congr_fun (congrArg Square.φ₁ hι) x
  have hκ₀ := fun x => LinearMap.congr_fun (congrArg Square.φ₀ hκ) x
  have hκ₁ := fun x => LinearMap.congr_fun (congrArg Square.φ₁ hκ) x
  obtain ⟨A⟩ := Adapted.exists_adapted (a'' := rp.1) hs ra.2
  obtain ⟨η, hη⟩ := exists_isProduct (isShortExact_graph κ) rt rp ωt ωp
  obtain ⟨ω', hω'⟩ := exists_isProduct (isShortExact_inr s t) ⟨A.approx, A.isQuis hs ra.2 rp.2⟩ rt
    ωs ωt
  have h₁ := IsProduct.assoc hz (isShortExact_graph κ) (isShortExact_difference hs hz hι hκ)
    (isShortExact_prodRight t hs)
    (square_ext' (fun x => Prod.ext (hz.exact₀.apply_apply_eq_zero x) (hι₀ x))
      fun x => Prod.ext (hz.exact₁.apply_apply_eq_zero x) (hι₁ x)) rfl
    (square_ext' (fun x => Prod.ext rfl (hκ₀ x)) fun x => Prod.ext rfl (hκ₁ x)) ra rt rp pz hη pω
  have h₂ := hη.swap (isShortExact_graph κ) (isShortExact_inr p t) rfl
    (square_ext' (fun x => by simp [difference, inr, Square.id, Square.comp])
      fun x => by simp [difference, inr, Square.id, Square.comp]) rt rp
  have h₃ := IsProduct.assoc hs (isShortExact_inr p t) (isShortExact_inr s t)
    (isShortExact_prodRight t hs) rfl rfl rfl ra rp rt ps h₂ hω'
  obtain ⟨G⟩ := Adapted.exists_adapted (a'' := rp.1) (isShortExact_graph κ) rt.2
  rwa [← h₃.unique (h₁.smul_right _) (isShortExact_prodRight t hs) ra
    ⟨G.approx, G.isQuis (isShortExact_graph κ) rt.2 rp.2⟩]

end RefinedNotions.DetGluing
