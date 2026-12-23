import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing

/-!
# Extensions along weak equivalences relative to a subobject

Given a map of monomorphisms by weak equivalences, a map from the source into a Kan complex which
factors on the subobject through the target subobject is, up to a homotopy constant on the
subobject, the composite with a map from the target extending the given one.

## Main results

* `Canon.exists_extension_homotopy`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

attribute [local instance 10000] FunctorToTypes.monoidalClosed

universe u

namespace Canon

variable {A A' B B' E P M : SSet.{u}}

/-- Two edges with one end and one image under a Kan fibration have their starts joined by an edge
over a degenerate one. -/
theorem exists_edgeHom_fibre (p : E ⟶ P) [Fibration p] (h k : (Δ[1] : SSet.{u}) ⟶ E)
    (he : SSet.stdSimplex.δ (0 : Fin 2) ≫ h = SSet.stdSimplex.δ (0 : Fin 2) ≫ k)
    (hp : h ≫ p = k ≫ p) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ E,
      SSet.stdSimplex.δ (1 : Fin 2) ≫ e = SSet.stdSimplex.δ (1 : Fin 2) ≫ k ∧
      SSet.stdSimplex.δ (0 : Fin 2) ≫ e = SSet.stdSimplex.δ (1 : Fin 2) ≫ h ∧
      e ≫ p = SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫ k ≫ p := by
  let f : ∀ (j : Fin 3) (_ : j ≠ 2), (Δ[1] : SSet.{u}) ⟶ E :=
    fun j _ ↦ if j = 0 then h else k
  have hf : SSet.horn.IsCompatible (n := 1) (i := 2) f := by
    intro j l hj hl hjl
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ l = 1 := by fin_cases j <;> fin_cases l <;> simp_all
    exact he
  let σ : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.σ (0 : Fin 2)
  have : HasLiftingProperty (Λ[2, 2] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι p :=
    SSet.anodyneExtensions.horn_ι 2 p ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  have sq : CommSq hf.desc (Λ[2, 2] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι p (σ ≫ k ≫ p) := by
    refine ⟨SSet.horn.hom_ext' fun j hj ↦ ?_⟩
    rw [SSet.horn.IsCompatible.ι_desc_assoc, SSet.horn.ι_ι_assoc]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp_all
    · have hσ : SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = 𝟙 _ :=
        SSet.stdSimplex.δ_comp_σ_self (i := (0 : Fin 2))
      rw [reassoc_of% hσ]
      exact hp
    · have hσ : SSet.stdSimplex.δ (1 : Fin 3) ≫ σ = 𝟙 _ :=
        SSet.stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))
      rw [reassoc_of% hσ]
      rfl
  have face : ∀ j (hj : j ≠ (2 : Fin 3)), SSet.stdSimplex.δ j ≫ sq.lift = f j hj := fun j hj ↦ by
    rw [← SSet.horn.ι_ι 2 j hj, Category.assoc, sq.fac_left, SSet.horn.IsCompatible.ι_desc]
  refine ⟨SSet.stdSimplex.δ (2 : Fin 3) ≫ sq.lift, ?_, ?_, ?_⟩
  · rw [← Category.assoc,
      show SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) from
        SSet.stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl,
      Category.assoc]
    exact congrArg _ (face 1 (by decide))
  · rw [← Category.assoc,
      show SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) from
        SSet.stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide),
      Category.assoc]
    exact congrArg _ (face 0 (by decide))
  · rw [Category.assoc, sq.fac_right, ← Category.assoc,
      show SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.stdSimplex.σ (0 : Fin 1) ≫
        SSet.stdSimplex.δ (1 : Fin 2) from
        SSet.stdSimplex.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide),
      Category.assoc]

/-- A map into a Kan complex extends along weak equivalences up to a homotopy constant on a
subobject, with the given values on the target subobject. -/
theorem exists_extension_homotopy [SSet.KanComplex M] {i : A ⟶ B} [Mono i] {i' : A' ⟶ B'} [Mono i']
    {a : A ⟶ A'} {b : B ⟶ B'} (w : i ≫ b = a ≫ i') (ha : IsWeakEquivalence a)
    (hb : IsWeakEquivalence b) (t : B ⟶ M) (σ : A' ⟶ M) (hσ : i ≫ t = a ≫ σ) :
    ∃ (L : B' ⟶ M) (H : B ⊗ Δ[1] ⟶ M), i' ≫ L = σ ∧ SSet.ι₀ ≫ H = t ∧ SSet.ι₁ ≫ H = b ≫ L ∧
      i ▷ Δ[1] ≫ H = fst _ _ ≫ i ≫ t := by
  let pi := (MonoidalClosed.pre i).app M
  let pa := (MonoidalClosed.pre a).app M
  let pb := (MonoidalClosed.pre b).app M
  let pi' := (MonoidalClosed.pre i').app M
  have := fibration_pre_app (Z := M) i
  have := fibration_pre_app (Z := M) i'
  have hw : pb ≫ pi = pi' ≫ pa := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      ← MonoidalClosed.pre_map, w]
  let Φ := pullback.lift pb pi' hw
  have := fibration_pullback_snd pi pa
  have : SSet.KanComplex (pullback pi pa) := isFibrant_of_fibration (pullback.snd pi pa)
  have hΦ : IsWeakEquivalence Φ := by
    refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isPullback (g := pa) ha.pre_app
      (IsPullback.of_hasPullback pi pa))).1 ?_
    rw [pullback.lift_fst]
    exact hb.pre_app
  let y := pullback.lift (homVertexEquiv t) (homVertexEquiv σ) (by
    rw [homVertexEquiv_precomp, homVertexEquiv_precomp, hσ])
  obtain ⟨c, hc⟩ := hΦ.bijective_mapπ₀.2 (.mk (SSet.yonedaEquiv y))
  induction c with | mk x =>
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq hc.symm
  let ê := SSet.yonedaEquiv.symm e.edge
  have he₁ : SSet.stdSimplex.δ (1 : Fin 2) ≫ ê = y := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, Equiv.symm_apply_apply]
  have he₀ : SSet.stdSimplex.δ (0 : Fin 2) ≫ ê = SSet.yonedaEquiv.symm x ≫ Φ := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_comp]
  obtain ⟨ε, hε, hε'⟩ := exists_lift_edgeHom pi' (SSet.yonedaEquiv.symm x) 0
    (ê ≫ pullback.snd pi pa) (by rw [reassoc_of% he₀, pullback.lift_snd])
  obtain ⟨d, hd₁, hd₀, hd⟩ := exists_edgeHom_fibre pi (ε ≫ pb) (ê ≫ pullback.fst pi pa)
    (by rw [reassoc_of% hε, reassoc_of% he₀, pullback.lift_fst])
    (by rw [Category.assoc, hw, reassoc_of% hε', Category.assoc, pullback.condition])
  obtain ⟨L, hL⟩ := homVertexEquiv.surjective (SSet.stdSimplex.δ (1 : Fin 2) ≫ ε)
  refine ⟨L, uncurry d, homVertexEquiv.injective ?_, homVertexEquiv.injective ?_,
    homVertexEquiv.injective ?_, curry_injective ?_⟩
  · rw [← homVertexEquiv_precomp, hL, Category.assoc, hε', reassoc_of% he₁, pullback.lift_snd]
  · rw [← δ_one_curry, curry_uncurry, hd₁, reassoc_of% he₁, pullback.lift_fst]
  · rw [← δ_zero_curry, curry_uncurry, hd₀, ← homVertexEquiv_precomp, hL, Category.assoc]
  · rw [← curry_pre_app, curry_uncurry, hd, Category.assoc, reassoc_of% he₁,
      pullback.lift_fst_assoc,
      homVertexEquiv_precomp]
    change _ ≫ curry _ = _
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

end Canon
