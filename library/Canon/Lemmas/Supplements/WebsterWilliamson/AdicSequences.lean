import Canon.Lemmas.Supplements.WebsterWilliamson.AdicSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LaterMembers
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

/-!
# Exact sequences of adic systems

## Main results

* `Supplements.WebsterWilliamson.exact_map_of_isAdicSystem`,
  `Supplements.WebsterWilliamson.isIso_map_of_smul_eq_zero`: the transition maps of adic systems.
* `Supplements.WebsterWilliamson.isClosedUnderExact_isIso_app`: the five lemma for a
  transformation.
* `Supplements.WebsterWilliamson.snakeInput`: the snake lemma for a transformation.
-/

open CategoryTheory Limits Opposite WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

/-- If the `m`-th object of a projective system is the quotient by `ℓ ^ m` of the next one, then it
is the quotient by `ℓ ^ m` of all later ones. -/
theorem exact_map_of_isAdicSystem {A : Type*} [Category* A] [Abelian A] {ℓ : ℕ} {H : ℕᵒᵖ ⥤ A}
    (h : IsAdicSystem ℓ H) (m r : ℕ) :
    ∃ w : (ℓ ^ m • 𝟙 (H.obj (op (m + r)))) ≫ H.map (homOfLE (m.le_add_right r)).op = 0,
      (ShortComplex.mk _ _ w).Exact := by
  have hπ (m r : ℕ) := (epi_map_and_smul_eq_zero h m r).1
  have h₀ (m : ℕ) : ℓ ^ m • 𝟙 (H.obj (op m)) = 0 := by
    obtain ⟨w, -⟩ := h m
    have := hπ m 1
    rw [← cancel_epi (H.map (homOfLE m.le_succ).op), Preadditive.comp_nsmul, Category.comp_id,
      comp_zero, ← w, Preadditive.nsmul_comp, Category.id_comp]
  have w (r : ℕ) :
      (ℓ ^ m • 𝟙 (H.obj (op (m + r)))) ≫ H.map (homOfLE (m.le_add_right r)).op = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id (H.map _),
      ← Preadditive.comp_nsmul, h₀, comp_zero]
  refine ⟨w r, (ShortComplex.exact_iff_exact_up_to_refinements _).2 ?_⟩
  suffices key : ∀ {X : A} (x : X ⟶ H.obj (op (m + r))),
      x ≫ H.map (homOfLE (m.le_add_right r)).op = 0 →
        ∃ (Y : A) (q : Y ⟶ X) (_ : Epi q) (y : Y ⟶ H.obj (op (m + r))), q ≫ x = ℓ ^ m • y from
    fun X x hx ↦ (key x hx).imp fun _ ↦ .imp fun _ ↦ .imp fun _ ↦ .imp fun y hy ↦
      hy.trans (by simp)
  induction r with
  | zero =>
    intro X x hx
    have h : H.map (homOfLE (m.le_add_right 0)).op = 𝟙 _ := H.map_id _
    rw [h, Category.comp_id] at hx
    exact ⟨X, 𝟙 X, inferInstance, 0, by simp [hx]⟩
  | succ r ih =>
    intro X x hx
    have h₁ : H.map (homOfLE (m.le_add_right (r + 1))).op =
        H.map (homOfLE (m + r).le_succ).op ≫ H.map (homOfLE (m.le_add_right r)).op :=
      H.map_comp (homOfLE (m + r).le_succ).op (homOfLE (m.le_add_right r)).op
    obtain ⟨Y, q, hq, y, hy⟩ := ih (x ≫ H.map (homOfLE (m + r).le_succ).op)
      ((Category.assoc _ _ _).trans (h₁ ▸ hx))
    have := hπ (m + r) 1
    obtain ⟨Y', q', hq', y', hy'⟩ :=
      surjective_up_to_refinements_of_epi (H.map (homOfLE (m + r).le_succ).op) y
    obtain ⟨w', hw'⟩ := h (m + r)
    obtain ⟨Z, p, hp, z, hz⟩ := (ShortComplex.exact_of_g_is_cokernel (.mk _ _ w')
      hw'.some).exact_up_to_refinements (q' ≫ q ≫ x - ℓ ^ m • y') (by
        change (q' ≫ q ≫ x - ℓ ^ m • y') ≫ H.map (homOfLE (m + r).le_succ).op = 0
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hy, Preadditive.nsmul_comp, ← hy',
          Preadditive.comp_nsmul, sub_self])
    refine ⟨Z, p ≫ q' ≫ q, inferInstance, p ≫ y' + ℓ ^ r • z, ?_⟩
    have hz' : p ≫ (q' ≫ q ≫ x - ℓ ^ m • y') = ℓ ^ (m + r) • z := hz.trans (by simp)
    rw [Preadditive.comp_sub, sub_eq_iff_eq_add] at hz'
    rw [Category.assoc, Category.assoc, hz', smul_add, smul_smul, ← pow_add]
    exact (add_comm _ _).trans (congrArg (· + _) (Preadditive.comp_nsmul ..))

/-- If moreover a power of `ℓ` kills all objects, then the transition maps between late objects are
isomorphisms. -/
theorem isIso_map_of_smul_eq_zero {A : Type*} [Category* A] [Abelian A] {ℓ : ℕ} {H : ℕᵒᵖ ⥤ A}
    (h : IsAdicSystem ℓ H) {N : ℕ} (hN : ∀ m, ℓ ^ N • 𝟙 (H.obj m) = 0) {i j : ℕ} (hij : i ≤ j)
    (hi : N ≤ i) : IsIso (H.map (homOfLE hij).op) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨w, hw⟩ := exact_map_of_isAdicSystem h (s + N) r
  have := (epi_map_and_smul_eq_zero h (s + N) r).1
  have : Mono (H.map (homOfLE hij).op) :=
    (ShortComplex.exact_iff_mono _ (by simp [pow_add, mul_smul, hN])).1 hw
  exact isIso_of_mono_of_epi _

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]

open ComposableArrows in
/-- **The five lemma** for the objects on which a transformation of exact functors is an
isomorphism. -/
theorem isClosedUnderExact_isIso_app {G G' : A ⥤ B} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] [G'.Additive] [PreservesFiniteLimits G']
    [PreservesFiniteColimits G'] (τ : G ⟶ G') : IsClosedUnderExact fun X ↦ IsIso (τ.app X) where
  prop_of_exact {X₁ X₂ X₃ X₄ X₅ f₁ f₂ f₃ f₄} _ _ _ e₁ e₂ e₃ h₁ h₂ h₄ h₅ := by
    let X := mk₄ f₁ f₂ f₃ f₄
    have hX : X.Exact := exact_of_δ₀ e₁.exact_toComposableArrows
      (exact_of_δ₀ e₂.exact_toComposableArrows e₃.exact_toComposableArrows)
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (hX.comp G) (hX.comp G')
      (Functor.whiskerLeft X τ) h₁.epi_of_iso h₂ h₄ h₅.mono_of_iso

variable {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (τ : T ⟶ 𝟭 A)

/-- The values of a transformation on a short complex. -/
def shortComplexMap (X : ShortComplex A) : X.map T ⟶ X where
  τ₁ := τ.app _
  τ₂ := τ.app _
  τ₃ := τ.app _
  comm₁₂ := (τ.naturality X.f).symm
  comm₂₃ := (τ.naturality X.g).symm

/-- The kernels and cokernels of a transformation on a short exact sequence. -/
def snakeInput {X : ShortComplex A} (hX : X.ShortExact) : ShortComplex.SnakeInput A where
  L₀ := kernel (shortComplexMap τ X)
  L₁ := X.map T
  L₂ := X
  L₃ := cokernel (shortComplexMap τ X)
  v₀₁ := kernel.ι _
  v₁₂ := shortComplexMap τ X
  v₂₃ := cokernel.π _
  h₀ := kernelIsKernel _
  h₃ := cokernelIsCokernel _
  L₁_exact := (hX.map_of_exact T).exact
  epi_L₁_g := (hX.map_of_exact T).epi_g
  L₂_exact := hX.exact
  mono_L₂_f := hX.mono_f

omit [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] in
/-- An exact sequence is composed of two short exact sequences. -/
theorem shortExact_kernel_lift {X : ShortComplex A} (hX : X.Exact)
    (w : kernel.ι X.f ≫ kernel.lift X.g X.f X.zero = 0) :
    (ShortComplex.mk (kernel.ι X.f) (kernel.lift X.g X.f X.zero) w).ShortExact where
  exact := by
    let φ : ShortComplex.mk (kernel.ι X.f) (kernel.lift X.g X.f X.zero) w ⟶
        .mk (kernel.ι X.f) X.f (kernel.condition X.f) :=
      { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := kernel.ι X.g }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel X.f)
  mono_f := inferInstanceAs (Mono (kernel.ι X.f))
  epi_g := X.exact_iff_epi_kernel_lift.1 hX

variable {P : ObjectProperty A} (D : ShortComplex.SnakeInput A)

theorem prop_kernel_of_snakeInput [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients]
    (h : P D.L₁.X₃) : P (kernel D.L₃.f) :=
  have : Epi (kernel.lift D.L₃.f D.δ D.δ_L₃_f) := D.L₂'.exact_iff_epi_kernel_lift.1 D.L₂'_exact
  P.prop_of_epi (kernel.lift D.L₃.f D.δ D.δ_L₃_f) (P.prop_of_mono D.v₀₁.τ₃ h)

theorem prop_of_snakeInput [IsClosedUnderExact P] [P.ContainsZero] [Mono D.v₁₂.τ₂]
    (h₁ : P D.L₁.X₃) (h₂ : P D.L₂.X₃) (h₃ : P D.L₃.X₂) : P D.L₃.X₁ := by
  have h₀ : IsZero D.L₀.X₂ :=
    IsZero.of_mono_eq_zero D.v₀₁.τ₂ ((cancel_mono D.v₁₂.τ₂).1 (by rw [D.w₀₂_τ₂, zero_comp]))
  have h₅ : P D.L₃.X₃ :=
    prop_of_epi (T := .mk _ _ D.w₁₃_τ₃) D.exact_C₃_down D.epi_v₂₃_τ₃ h₁ h₂
  exact IsClosedUnderExact.prop_of_exact (P := P) D.L₁'_exact D.L₂'_exact D.L₃_exact
    (P.prop_of_isZero h₀) (prop_of_mono D.exact_C₃_up D.mono_v₀₁_τ₃ h₁ h₂) h₃ h₅

end Supplements.WebsterWilliamson
