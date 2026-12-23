import Canon.Models.Published5.ScalarMap
import Canon.TensorCat.BraidedEquivalence.Sanity
import Canon.YangLee.Category.Sanity

/-!
# Field endomorphisms applied to the conjugates of the Fibonacci category

A field endomorphism `σ` of `ℂ`, applied to the entries of all matrices, is a braided functor from
the Fibonacci category with its structure constants conjugated by `τ` to the one with its structure
constants conjugated by `σ ∘ τ`.

* `Published5.fibonacciMap σ τ`: this functor.
* `Published5.not_isBraidedEquivalent_yangLee`: when `σ √5 = -√5` the conjugate by `σ` is not
  braided equivalent to the Fibonacci category.
-/

open CategoryTheory MonoidalCategory TensorCat YangLee CategorySanity FSymbol.Fibonacci

namespace Published5

/-- A field endomorphism applied to the F-symbols of the Fibonacci category is applied to their
parameters. -/
theorem map_fSymbol (σ : ℂ →+* ℂ) (a b : ℂ) (s t u v x y : Fin 2) :
    σ (FSymbol.Fibonacci.fSymbol a b s t u v x y) =
      FSymbol.Fibonacci.fSymbol (σ a) (σ b) s t u v x y := by
  rw [FSymbol.Fibonacci.fSymbol, FSymbol.Fibonacci.fSymbol]
  split_ifs <;> simp

/-- A field endomorphism applied to the R-symbols of the Fibonacci category is applied to their
parameters. -/
theorem map_rSymbol (σ : ℂ →+* ℂ) (a b : ℂ) (s t u : Fin 2) :
    σ (FSymbol.Fibonacci.rSymbol a b s t u) = FSymbol.Fibonacci.rSymbol (σ a) (σ b) s t u := by
  rw [FSymbol.Fibonacci.rSymbol, FSymbol.Fibonacci.rSymbol]
  split_ifs <;> simp

/-- The functor that applies a field endomorphism of `ℂ` to the entries of every morphism of a
conjugate of the Fibonacci category. -/
noncomputable def fibonacciMap (σ τ : ℂ →+* ℂ) :
    (FibonacciConjugate τ).Obj ⥤ (FibonacciConjugate (σ.comp τ)).Obj :=
  scalarMap σ

variable (σ τ : ℂ →+* ℂ)

/-- A field endomorphism takes the braiding of a conjugate of the Fibonacci category to that of the
next one. -/
theorem id_comp_scalarHom_braidHom (X Y : FusionMat.Obj ℂ (Fin 2)) :
    𝟙 _ ≫ scalarHom σ (FusionMat.braidHom symmFusion
        (FSymbol.Fibonacci.rSymbol (τ zeta ^ 6) (τ zeta ^ 3)) X Y) =
      FusionMat.braidHom symmFusion
        (FSymbol.Fibonacci.rSymbol (σ (τ zeta) ^ 6) (σ (τ zeta) ^ 3)) X Y ≫ 𝟙 _ := by
  rw [Category.id_comp, Category.comp_id, scalarHom_braidHom]
  simp only [map_rSymbol, map_pow]

noncomputable instance monoidal_fibonacciMap : (fibonacciMap σ τ).Monoidal :=
  scalarMapMonoidal σ (coherent_conjugate τ) (coherent_conjugate (σ.comp τ))
    fun s t u v x y => map_fSymbol σ _ _ s t u v x y

noncomputable instance braided_fibonacciMap : (fibonacciMap σ τ).Braided where
  braided X Y := id_comp_scalarHom_braidHom σ τ X Y

instance additive_fibonacciMap : (fibonacciMap σ τ).Additive where
  map_add {_ _ f g} := FusionMat.hom_ext fun i j => map_add σ (f.1 i j) (g.1 i j)

/-- The functor is semilinear: it takes the multiple of a morphism by `a` to the multiple by
`σ a`. -/
theorem fibonacciMap_map_smul (a : ℂ) {X Y : (FibonacciConjugate τ).Obj} (f : X ⟶ Y) :
    (fibonacciMap σ τ).map (a • f) = σ a • (fibonacciMap σ τ).map f :=
  FusionMat.hom_ext fun i j => map_mul σ a (f.1 i j)

/-- For a field automorphism the functor is an equivalence. -/
theorem isEquivalence_fibonacciMap (σ : ℂ ≃+* ℂ) (τ : ℂ →+* ℂ) :
    (fibonacciMap (σ : ℂ →+* ℂ) τ).IsEquivalence where
  faithful := ⟨fun {_ _ f g} h => FusionMat.hom_ext fun i j => σ.injective <| by
    have := congrArg (fun m => m.1 i j) h
    exact this⟩
  full := ⟨fun f => ⟨scalarHom (σ.symm : ℂ →+* ℂ) f,
    FusionMat.hom_ext fun i j => σ.apply_symm_apply (f.1 i j)⟩⟩
  essSurj := ⟨fun Y => ⟨Y, ⟨Iso.refl _⟩⟩⟩

/-- The basis vector of the channel `τ` of `τ ⊗ τ` is not zero. -/
theorem channelIn_ne_zero (σ : ℂ →+* ℂ) : channelIn σ 1 1 1 ≠ 0 := by
  intro h
  have h2 : channelIn σ 1 1 1 ≫ channelOut σ 1 1 1 = 𝟙 (FibonacciConjugate.label σ 1) :=
    FusionMat.vec_covec FSymbol.Fibonacci.fusion (by decide)
  rw [h, Limits.zero_comp] at h2
  exact id_nonzero (FibonacciConjugate.label σ 1) h2.symm

/-- The braiding of `τ` with itself acts on the morphisms from `τ` by `σ (e^{3πi/5})`. -/
theorem rSymbol_label (σ : ℂ →+* ℂ) :
    rSymbol ℂ (FibonacciConjugate.label σ 1) (FibonacciConjugate.label σ 1)
        (FibonacciConjugate.label σ 1) =
      σ (Complex.exp (3 * Real.pi * Complex.I / 5)) • LinearMap.id := by
  have h1 : Module.finrank ℂ (FibonacciConjugate.label σ 1 ⟶
      FibonacciConjugate.label σ 1 ⊗ FibonacciConjugate.label σ 1) = 1 :=
    (hasFusionRules_label σ).2.2.2.2 1 1 1
  refine LinearMap.ext fun f => ?_
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1 (channelIn_ne_zero σ) f
  rw [map_smul]
  change c • (channelIn σ 1 1 1 ≫ (β_ _ _).hom) = _
  rw [braiding_tau_tau σ, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]

/-- A Yang-Lee category is not braided equivalent to the Fibonacci category: the braiding of `τ`
with itself acts differently on the morphisms from `τ`. -/
theorem not_isBraidedEquivalent_yangLee {σ : ℂ →+* ℂ}
    (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ)) :
    ¬ IsBraidedEquivalent ℂ (FibonacciConjugate (RingHom.id ℂ)).Obj
      (FibonacciConjugate σ).Obj := by
  rintro ⟨F, hF, h⟩
  have := h.2
  have := h.1.faithful
  have hs : Simple (F.obj (FibonacciConjugate.label (RingHom.id ℂ) 1)) := simple_obj F _
  obtain ⟨i, ⟨e⟩⟩ := (hasFusionRules_label σ).2.2.2.1 _ hs
  have hi : i = 1 := by
    by_contra hi
    obtain rfl : i = 0 := by omega
    exact (isEmpty_label_one_iso (RingHom.id ℂ)).false
      (F.preimageIso (e ≪≫ (nonempty_label_zero_iso σ).some ≪≫ Functor.Monoidal.εIso F))
  subst hi
  have h1 := (BraidedEquivalenceSanity.isBraidedEquivalence_rSymbol_eq_smul_id_iff F h e e _).2
    (rSymbol_label (RingHom.id ℂ))
  have h2 := smul_left_injective ℂ (channelIn_ne_zero σ)
    (LinearMap.congr_fun ((rSymbol_label σ).symm.trans h1) (channelIn σ 1 1 1))
  rw [← zeta_pow_three, map_pow, map_pow, RingHom.id_apply] at h2
  have h5 := FSymbol.Fibonacci.zeta_pow_five
  have hc := FSymbol.Fibonacci.zeta_cyclotomic
  rcases FSymbol.Fibonacci.sigma_zeta hσ with hz | hz
  · rw [hz] at h2
    grind
  · rw [hz] at h2
    grind

end Published5
