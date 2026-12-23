/-
Products of products in determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Swap

/-!
# The interchange of products in determinant lines

A complex with two subcomplexes has four layers, and elements of their determinant lines have a
product in two ways, which differ by the sign of the exchange of the middle layers.

## Main statements

* `StatementNotions.OpenModuli.IsProduct.interchange`.
-/

open DetCohomology Function

namespace StatementNotions.OpenModuli

universe u v

variable {R : Type u} [CommRing R]

section Modules

variable {X X' Y Y' U U' V W T : Type v} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y]
  [AddCommGroup Y'] [AddCommGroup U] [AddCommGroup U'] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup T] [Module R X] [Module R X'] [Module R Y] [Module R Y'] [Module R U] [Module R U']
  [Module R V] [Module R W] [Module R T]

/-- The pairs of elements of `U` and `V` with the same image in `X`. -/
abbrev fibreProduct (f : U →ₗ[R] X) (g : V →ₗ[R] X) : Submodule R (U × V) :=
  LinearMap.eqLocus (f.comp (LinearMap.fst R U V)) (g.comp (LinearMap.snd R U V))

/-- The map to a fibre product with given components. -/
abbrev toFibreProduct (f : U →ₗ[R] X) (g : V →ₗ[R] X) (p : T →ₗ[R] U) (q : T →ₗ[R] V)
    (h : ∀ t, f (p t) = g (q t)) : T →ₗ[R] fibreProduct f g :=
  (p.prod q).codRestrict _ h

/-- The maps of modules `f` and `g` form a short exact sequence. -/
structure IsShort (f : X →ₗ[R] Y) (g : Y →ₗ[R] U) : Prop where
  injective : Injective f
  surjective : Surjective g
  exact : Exact f g

variable {α₁ : U →ₗ[R] T} {β₁ : T →ₗ[R] U'} {α₂ : Y →ₗ[R] U} {β₂ : U →ₗ[R] X} {α₃ : Y' →ₗ[R] U'}
  {β₃ : U' →ₗ[R] X'} {α₄ : W →ₗ[R] T} {β₄ : T →ₗ[R] V} {α₅ : Y →ₗ[R] W} {β₅ : W →ₗ[R] Y'}
  {α₆ : X →ₗ[R] V} {β₆ : V →ₗ[R] X'}

theorem isShort_toFibreProduct (h₁ : IsShort α₁ β₁) (h₂ : IsShort α₂ β₂) (h₆ : IsShort α₆ β₆)
    (h₁₆ : ∀ u, β₄ (α₁ u) = α₆ (β₂ u)) (h : ∀ t, β₃ (β₁ t) = β₆ (β₄ t)) :
    IsShort (α₁.comp α₂) (toFibreProduct β₃ β₆ β₁ β₄ h) := by
  refine ⟨h₁.injective.comp h₂.injective, fun ⟨⟨a, b⟩, hab⟩ => ?_, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · obtain ⟨t, rfl⟩ := h₁.surjective a
    obtain ⟨ξ, hξ⟩ := (h₆.exact (β₄ t - b)).1 (by
      rw [map_sub, ← h, sub_eq_zero]
      exact hab)
    obtain ⟨u, rfl⟩ := h₂.surjective ξ
    refine ⟨t - α₁ u, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change β₁ (t - α₁ u) = β₁ t
      simp [h₁.exact.apply_apply_eq_zero]
    · change β₄ (t - α₁ u) = b
      simp [h₁₆, hξ]
  · have h₀ : β₁ t = 0 := congrArg (fun p : fibreProduct β₃ β₆ => p.1.1) ht
    obtain ⟨u, rfl⟩ := (h₁.exact t).1 h₀
    have h₀' : β₄ (α₁ u) = 0 := congrArg (fun p : fibreProduct β₃ β₆ => p.1.2) ht
    obtain ⟨y, rfl⟩ := (h₂.exact u).1 (h₆.injective (by rw [← h₁₆, h₀', map_zero]))
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact h₁.exact.apply_apply_eq_zero _
    · change β₄ (α₁ (α₂ y)) = 0
      rw [h₁₆, h₂.exact.apply_apply_eq_zero, map_zero]

theorem isShort_fibreProduct_fst (h₁ : Surjective β₁) (h₆ : IsShort α₆ β₆)
    (h : ∀ t, β₃ (β₁ t) = β₆ (β₄ t)) :
    IsShort (toFibreProduct β₃ β₆ 0 α₆ fun x => by simp [h₆.exact.apply_apply_eq_zero])
      ((LinearMap.fst R U' V).comp (fibreProduct β₃ β₆).subtype) := by
  refine ⟨fun x y hxy => h₆.injective (congrArg (fun p : fibreProduct β₃ β₆ => p.1.2) hxy),
    fun a => ?_, fun ⟨⟨a, b⟩, hab⟩ => ⟨fun h₀ => ?_, ?_⟩⟩
  · obtain ⟨t, rfl⟩ := h₁ a
    exact ⟨⟨(β₁ t, β₄ t), h t⟩, rfl⟩
  · obtain rfl : a = 0 := h₀
    obtain ⟨x, rfl⟩ := (h₆.exact b).1 (by simpa using hab.symm)
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact (congrArg (fun p : fibreProduct β₃ β₆ => p.1.1) hx).symm

theorem isShort_fibreProduct_snd (h₄ : Surjective β₄) (h₃ : IsShort α₃ β₃)
    (h : ∀ t, β₃ (β₁ t) = β₆ (β₄ t)) :
    IsShort (toFibreProduct β₃ β₆ α₃ 0 fun x => by simp [h₃.exact.apply_apply_eq_zero])
      ((LinearMap.snd R U' V).comp (fibreProduct β₃ β₆).subtype) := by
  refine ⟨fun x y hxy => h₃.injective (congrArg (fun p : fibreProduct β₃ β₆ => p.1.1) hxy),
    fun a => ?_, fun ⟨⟨a, b⟩, hab⟩ => ⟨fun h₀ => ?_, ?_⟩⟩
  · obtain ⟨t, rfl⟩ := h₄ a
    exact ⟨⟨(β₁ t, β₄ t), h t⟩, rfl⟩
  · obtain rfl : b = 0 := h₀
    obtain ⟨x, rfl⟩ := (h₃.exact a).1 (by simpa using hab)
    exact ⟨x, rfl⟩
  · rintro ⟨x, hx⟩
    exact (congrArg (fun p : fibreProduct β₃ β₆ => p.1.2) hx).symm

theorem isShort_prod_fibreProduct (h₃ : IsShort α₃ β₃) (h₆ : IsShort α₆ β₆) (h₄ : Surjective β₄)
    (h : ∀ t, β₃ (β₁ t) = β₆ (β₄ t)) :
    IsShort (toFibreProduct β₃ β₆ (α₃.comp (LinearMap.snd R X Y'))
      (α₆.comp (LinearMap.fst R X Y')) fun x => by
        simp [h₃.exact.apply_apply_eq_zero, h₆.exact.apply_apply_eq_zero])
      ((β₃.comp (LinearMap.fst R U' V)).comp (fibreProduct β₃ β₆).subtype) := by
  refine ⟨fun x y hxy => Prod.ext
      (h₆.injective (congrArg (fun p : fibreProduct β₃ β₆ => p.1.2) hxy))
      (h₃.injective (congrArg (fun p : fibreProduct β₃ β₆ => p.1.1) hxy)),
    fun a => ?_, fun ⟨⟨a, b⟩, hab⟩ => ⟨fun h₀ => ?_, ?_⟩⟩
  · obtain ⟨b, rfl⟩ := h₆.surjective a
    obtain ⟨t, rfl⟩ := h₄ b
    exact ⟨⟨(β₁ t, β₄ t), h t⟩, h t⟩
  · obtain ⟨y, rfl⟩ := (h₃.exact a).1 h₀
    obtain ⟨x, rfl⟩ := (h₆.exact b).1 (hab.symm.trans h₀)
    exact ⟨(x, y), rfl⟩
  · rintro ⟨x, hx⟩
    have : α₃ x.2 = a := congrArg (fun p : fibreProduct β₃ β₆ => p.1.1) hx
    simp [← this, h₃.exact.apply_apply_eq_zero]

end Modules

section Squares

variable {M₀ M₁ N₀ N₁ P₀ P₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup P₀] [AddCommGroup P₁] [Module R M₀] [Module R M₁]
  [Module R N₀] [Module R N₁] [Module R P₀] [Module R P₁]
  {d' : N₀ →ₗ[R] N₁} {d : M₀ →ₗ[R] M₁} {d'' : P₀ →ₗ[R] P₁} {α : Square d' d} {β : Square d d''}

theorem square_ext' {φ χ : Square d' d} (h₀ : ∀ x, φ.φ₀ x = χ.φ₀ x)
    (h₁ : ∀ x, φ.φ₁ x = χ.φ₁ x) : φ = χ := by
  obtain ⟨φ₀, φ₁, hφ⟩ := φ
  obtain ⟨χ₀, χ₁, hχ⟩ := χ
  obtain rfl : φ₀ = χ₀ := LinearMap.ext h₀
  obtain rfl : φ₁ = χ₁ := LinearMap.ext h₁
  rfl

theorem isShortExact_iff :
    IsShortExact α β ↔ IsShort α.φ₀ β.φ₀ ∧ IsShort α.φ₁ β.φ₁ :=
  ⟨fun h => ⟨⟨h.injective₀, h.surjective₀, h.exact₀⟩, ⟨h.injective₁, h.surjective₁, h.exact₁⟩⟩,
    fun h => ⟨h.1.injective, h.2.injective, h.1.surjective, h.2.surjective, h.1.exact, h.2.exact⟩⟩

theorem IsProduct.smul_left {ω' : detLine d'} {ω'' : detLine d''} {ω : detLine d}
    (h : IsProduct α β ω' ω'' ω) (r : R) : IsProduct α β (r • ω') ω'' (r • ω) :=
  fun a' a'' A hA => by
    change r * ω.1 _ = _ * (r * ω'.1 a' * _)
    rw [h a' a'' A hA]
    ring

theorem IsProduct.smul_right {ω' : detLine d'} {ω'' : detLine d''} {ω : detLine d}
    (h : IsProduct α β ω' ω'' ω) (r : R) : IsProduct α β ω' (r • ω'') (r • ω) :=
  fun a' a'' A hA => by
    change r * ω.1 _ = _ * (ω'.1 a' * (r * _))
    rw [h a' a'' A hA]
    ring

end Squares

section Interchange

variable {X₀ X₁ X'₀ X'₁ Y₀ Y₁ Y'₀ Y'₁ U₀ U₁ U'₀ U'₁ V₀ V₁ W₀ W₁ T₀ T₁ : Type v}
  [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup X'₀] [AddCommGroup X'₁] [AddCommGroup Y₀]
  [AddCommGroup Y₁] [AddCommGroup Y'₀] [AddCommGroup Y'₁] [AddCommGroup U₀] [AddCommGroup U₁]
  [AddCommGroup U'₀] [AddCommGroup U'₁] [AddCommGroup V₀] [AddCommGroup V₁] [AddCommGroup W₀]
  [AddCommGroup W₁] [AddCommGroup T₀] [AddCommGroup T₁] [Module R X₀] [Module R X₁] [Module R X'₀]
  [Module R X'₁] [Module R Y₀] [Module R Y₁] [Module R Y'₀] [Module R Y'₁] [Module R U₀]
  [Module R U₁] [Module R U'₀] [Module R U'₁] [Module R V₀] [Module R V₁] [Module R W₀]
  [Module R W₁] [Module R T₀] [Module R T₁] {x : X₀ →ₗ[R] X₁} {x' : X'₀ →ₗ[R] X'₁}
  {y : Y₀ →ₗ[R] Y₁} {y' : Y'₀ →ₗ[R] Y'₁} {u : U₀ →ₗ[R] U₁} {u' : U'₀ →ₗ[R] U'₁} {v : V₀ →ₗ[R] V₁}
  {w : W₀ →ₗ[R] W₁} {t : T₀ →ₗ[R] T₁} {α₁ : Square u t} {β₁ : Square t u'} {α₂ : Square y u}
  {β₂ : Square u x} {α₃ : Square y' u'} {β₃ : Square u' x'} {α₄ : Square w t} {β₄ : Square t v}
  {α₅ : Square y w} {β₅ : Square w y'} {α₆ : Square x v} {β₆ : Square v x'} {ωx : detLine x}
  {ωx' : detLine x'} {ωy : detLine y} {ωy' : detLine y'} {ωu : detLine u} {ωu' : detLine u'}
  {ωv : detLine v} {ωw : detLine w} {ωs ωt : detLine t}

/-- The two products of the layers of a complex with two subcomplexes differ by the sign of the
exchange of the middle layers. -/
theorem IsProduct.interchange (h₁ : IsShortExact α₁ β₁) (h₂ : IsShortExact α₂ β₂)
    (h₃ : IsShortExact α₃ β₃) (h₄ : IsShortExact α₄ β₄) (h₅ : IsShortExact α₅ β₅)
    (h₆ : IsShortExact α₆ β₆) (h₂₁ : α₂.comp α₁ = α₅.comp α₄) (h₁₄ : α₁.comp β₄ = β₂.comp α₆)
    (h₄₁ : α₄.comp β₁ = β₅.comp α₃) (h₁₃ : β₁.comp β₃ = β₄.comp β₆) (a : Res x) (a' : Res x')
    (b : Res y) (b' : Res y') (p₁ : IsProduct α₁ β₁ ωu ωu' ωs) (p₂ : IsProduct α₂ β₂ ωy ωx ωu)
    (p₃ : IsProduct α₃ β₃ ωy' ωx' ωu') (p₄ : IsProduct α₄ β₄ ωw ωv ωt)
    (p₅ : IsProduct α₅ β₅ ωy ωy' ωw) (p₆ : IsProduct α₆ β₆ ωx ωx' ωv) :
    ωt = ((-1) ^ ((a.1.cx.rk₀ + a.1.cx.rk₁) * (b'.1.cx.rk₀ + b'.1.cx.rk₁)) : R) • ωs := by
  have c₁₄ := fun z => LinearMap.congr_fun (congrArg Square.φ₀ h₁₄) z
  have c₁₄' := fun z => LinearMap.congr_fun (congrArg Square.φ₁ h₁₄) z
  have c₄₁ := fun z => LinearMap.congr_fun (congrArg Square.φ₀ h₄₁) z
  have c₄₁' := fun z => LinearMap.congr_fun (congrArg Square.φ₁ h₄₁) z
  have c₁₃ := fun z => LinearMap.congr_fun (congrArg Square.φ₀ h₁₃) z
  have c₁₃' := fun z => LinearMap.congr_fun (congrArg Square.φ₁ h₁₃) z
  have e₁ := isShortExact_iff.1 h₁
  have e₂ := isShortExact_iff.1 h₂
  have e₃ := isShortExact_iff.1 h₃
  have e₄ := isShortExact_iff.1 h₄
  have e₅ := isShortExact_iff.1 h₅
  have e₆ := isShortExact_iff.1 h₆
  let E₀ := fibreProduct β₃.φ₀ β₆.φ₀
  let E₁ := fibreProduct β₃.φ₁ β₆.φ₁
  let e : E₀ →ₗ[R] E₁ := toFibreProduct β₃.φ₁ β₆.φ₁
    (u'.comp ((LinearMap.fst R U'₀ V₀).comp E₀.subtype))
    (v.comp ((LinearMap.snd R U'₀ V₀).comp E₀.subtype)) fun p => by
      have hp : β₃.φ₀ p.1.1 = β₆.φ₀ p.1.2 := p.2
      simp [← β₃.comm, ← β₆.comm, hp]
  let α₇ : Square y t := α₂.comp α₁
  let β₇ : Square t e :=
    { φ₀ := toFibreProduct β₃.φ₀ β₆.φ₀ β₁.φ₀ β₄.φ₀ c₁₃
      φ₁ := toFibreProduct β₃.φ₁ β₆.φ₁ β₁.φ₁ β₄.φ₁ c₁₃'
      comm := fun z => Subtype.ext (Prod.ext (β₁.comm z) (β₄.comm z)) }
  have h₇ : IsShortExact α₇ β₇ := isShortExact_iff.2
    ⟨isShort_toFibreProduct e₁.1 e₂.1 e₆.1 c₁₄ c₁₃, isShort_toFibreProduct e₁.2 e₂.2 e₆.2 c₁₄' c₁₃'⟩
  let α₈ : Square x e :=
    { φ₀ := toFibreProduct β₃.φ₀ β₆.φ₀ 0 α₆.φ₀ fun z => by
        simp [h₆.exact₀.apply_apply_eq_zero]
      φ₁ := toFibreProduct β₃.φ₁ β₆.φ₁ 0 α₆.φ₁ fun z => by
        simp [h₆.exact₁.apply_apply_eq_zero]
      comm := fun z => Subtype.ext (Prod.ext (map_zero u') (α₆.comm z)) }
  let β₈ : Square e u' :=
    { φ₀ := (LinearMap.fst R U'₀ V₀).comp E₀.subtype
      φ₁ := (LinearMap.fst R U'₁ V₁).comp E₁.subtype
      comm := fun _ => rfl }
  have h₈ : IsShortExact α₈ β₈ := isShortExact_iff.2
    ⟨isShort_fibreProduct_fst e₁.1.surjective e₆.1 c₁₃,
      isShort_fibreProduct_fst e₁.2.surjective e₆.2 c₁₃'⟩
  let α₉ : Square y' e :=
    { φ₀ := toFibreProduct β₃.φ₀ β₆.φ₀ α₃.φ₀ 0 fun z => by
        simp [h₃.exact₀.apply_apply_eq_zero]
      φ₁ := toFibreProduct β₃.φ₁ β₆.φ₁ α₃.φ₁ 0 fun z => by
        simp [h₃.exact₁.apply_apply_eq_zero]
      comm := fun z => Subtype.ext (Prod.ext (α₃.comm z) (map_zero v)) }
  let β₉ : Square e v :=
    { φ₀ := (LinearMap.snd R U'₀ V₀).comp E₀.subtype
      φ₁ := (LinearMap.snd R U'₁ V₁).comp E₁.subtype
      comm := fun _ => rfl }
  have h₉ : IsShortExact α₉ β₉ := isShortExact_iff.2
    ⟨isShort_fibreProduct_snd e₄.1.surjective e₃.1 c₁₃,
      isShort_fibreProduct_snd e₄.2.surjective e₃.2 c₁₃'⟩
  let f : X₀ × Y'₀ →ₗ[R] X₁ × Y'₁ := x.prodMap y'
  let α₁₀ : Square f e :=
    { φ₀ := toFibreProduct β₃.φ₀ β₆.φ₀ (α₃.φ₀.comp (LinearMap.snd R X₀ Y'₀))
        (α₆.φ₀.comp (LinearMap.fst R X₀ Y'₀)) fun z => by
          simp [h₃.exact₀.apply_apply_eq_zero, h₆.exact₀.apply_apply_eq_zero]
      φ₁ := toFibreProduct β₃.φ₁ β₆.φ₁ (α₃.φ₁.comp (LinearMap.snd R X₁ Y'₁))
        (α₆.φ₁.comp (LinearMap.fst R X₁ Y'₁)) fun z => by
          simp [h₃.exact₁.apply_apply_eq_zero, h₆.exact₁.apply_apply_eq_zero]
      comm := fun z => Subtype.ext (Prod.ext (α₃.comm z.2) (α₆.comm z.1)) }
  let β₁₀ : Square e x' :=
    { φ₀ := (β₃.φ₀.comp (LinearMap.fst R U'₀ V₀)).comp E₀.subtype
      φ₁ := (β₃.φ₁.comp (LinearMap.fst R U'₁ V₁)).comp E₁.subtype
      comm := fun z => β₃.comm z.1.1 }
  have h₁₀ : IsShortExact α₁₀ β₁₀ := isShortExact_iff.2
    ⟨isShort_prod_fibreProduct e₃.1 e₆.1 e₄.1.surjective c₁₃,
      isShort_prod_fibreProduct e₃.2 e₆.2 e₄.2.surjective c₁₃'⟩
  let α₁₁ : Square x f :=
    ⟨LinearMap.inl R X₀ Y'₀, LinearMap.inl R X₁ Y'₁, fun z => Prod.ext rfl (map_zero y')⟩
  let β₁₁ : Square f y' := ⟨LinearMap.snd R X₀ Y'₀, LinearMap.snd R X₁ Y'₁, fun _ => rfl⟩
  let α₁₂ : Square y' f :=
    ⟨LinearMap.inr R X₀ Y'₀, LinearMap.inr R X₁ Y'₁, fun z => Prod.ext (map_zero x) rfl⟩
  let β₁₂ : Square f x := ⟨LinearMap.fst R X₀ Y'₀, LinearMap.fst R X₁ Y'₁, fun _ => rfl⟩
  have h₁₁ : IsShortExact α₁₁ β₁₁ :=
    ⟨LinearMap.inl_injective, LinearMap.inl_injective, LinearMap.snd_surjective,
      LinearMap.snd_surjective, Exact.inl_snd, Exact.inl_snd⟩
  have h₁₂ : IsShortExact α₁₂ β₁₂ :=
    ⟨LinearMap.inr_injective, LinearMap.inr_injective, LinearMap.fst_surjective,
      LinearMap.fst_surjective, Exact.inr_fst, Exact.inr_fst⟩
  obtain ⟨ωf, p₁₁⟩ := exists_isProduct h₁₁ a b' ωx ωy'
  obtain ⟨F⟩ := Adapted.exists_adapted (a'' := b'.1) h₁₁ a.2
  obtain ⟨ωe, p₁₀⟩ := exists_isProduct h₁₀ ⟨F.approx, F.isQuis h₁₁ a.2 b'.2⟩ a' ωf ωx'
  obtain ⟨A₃⟩ := Adapted.exists_adapted (a'' := a'.1) h₃ b'.2
  obtain ⟨A₆⟩ := Adapted.exists_adapted (a'' := a'.1) h₆ a.2
  let ru' : Res u' := ⟨A₃.approx, A₃.isQuis h₃ b'.2 a'.2⟩
  let rv : Res v := ⟨A₆.approx, A₆.isQuis h₆ a.2 a'.2⟩
  have p₈ : IsProduct α₈ β₈ ωx ωu' ωe := IsProduct.assoc h₁₁ h₃ h₁₀ h₈
    (square_ext' (fun z => Subtype.ext (Prod.ext (map_zero α₃.φ₀) rfl))
      fun z => Subtype.ext (Prod.ext (map_zero α₃.φ₁) rfl)) rfl rfl a b' a' p₁₁ p₃ p₁₀
  have p₉ := IsProduct.assoc h₁₂ h₆ h₁₀ h₉
    (square_ext' (fun z => Subtype.ext (Prod.ext rfl (map_zero α₆.φ₀)))
      fun z => Subtype.ext (Prod.ext rfl (map_zero α₆.φ₁)))
    (square_ext' (fun z => z.2.symm) fun z => z.2.symm) rfl b' a a'
    (p₁₁.swap h₁₁ h₁₂ rfl rfl a b') p₆ (p₁₀.smul_left _)
  have q₁ := IsProduct.assoc h₂ h₈ h₁ h₇ rfl rfl
    (square_ext' (fun z => Subtype.ext (Prod.ext (h₁.exact₀.apply_apply_eq_zero z) (c₁₄ z)))
      fun z => Subtype.ext (Prod.ext (h₁.exact₁.apply_apply_eq_zero z) (c₁₄' z))) b a ru' p₂ p₈ p₁
  have q₄ := IsProduct.assoc h₅ h₉ h₄ h₇ h₂₁.symm rfl
    (square_ext' (fun z => Subtype.ext (Prod.ext (c₄₁ z) (h₄.exact₀.apply_apply_eq_zero z)))
      fun z => Subtype.ext (Prod.ext (c₄₁' z) (h₄.exact₁.apply_apply_eq_zero z))) b b' rv p₅ p₉ p₄
  obtain ⟨A₈⟩ := Adapted.exists_adapted (a'' := ru'.1) h₈ a.2
  exact q₄.unique (q₁.smul_right _) h₇ b ⟨A₈.approx, A₈.isQuis h₈ a.2 ru'.2⟩

end Interchange

end StatementNotions.OpenModuli
