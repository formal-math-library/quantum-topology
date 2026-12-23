/-
The pentagon defect of a lift is one class.
-/
import Canon.Lemmas.CategoricalGroup.ObstructionClass
import Canon.Lemmas.TensorCat.GradedExtension.PentagonChoices
import Canon.Lemmas.TensorCat.GradedExtension.PentagonComparison

/-!
# The class `O₄` of a lift

* `TensorCat.BrauerPicardPresentation.existsUnique_isPentagonDefect`: a lift has exactly one
  pentagon defect in `H⁴(G, k^×)`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

open GradedExtension.Realisation (liftComposite tensoratorTo isInduced_liftComposite)

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

section Cochains

/-- A function of three elements of `G` as a cochain with values in `k^×`. -/
def unitsCochain₃ (β : G → G → G → kˣ) : (Fin 3 → G) → unitsModule k G :=
  fun v => Additive.ofMul (β (v 0) (v 1) (v 2))

/-- A function of four elements of `G` as a cochain with values in `k^×`. -/
def unitsCochain₄ (z : G → G → G → G → kˣ) : (Fin 4 → G) → unitsModule k G :=
  fun v => Additive.ofMul (z (v 0) (v 1) (v 2) (v 3))

theorem d_unitsCochain₃ (β : G → G → G → kˣ) (v : Fin 4 → G) :
    inhomogeneousCochains.d (unitsModule k G) 3 (unitsCochain₃ β) v =
      Additive.ofMul (β (v 1) (v 2) (v 3) / β (v 0 * v 1) (v 2) (v 3) *
        β (v 0) (v 1 * v 2) (v 3) / β (v 0) (v 1) (v 2 * v 3) * β (v 0) (v 1) (v 2)) := by
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_four]
  simp only [unitsCochain₃, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  change Additive.ofMul (β (v 1) (v 2) (v 3)) +
      ((-1 : ℤ) • Additive.ofMul (β (v 0 * v 1) (v 2) (v 3)) +
        (1 : ℤ) • Additive.ofMul (β (v 0) (v 1 * v 2) (v 3)) +
        (-1 : ℤ) • Additive.ofMul (β (v 0) (v 1) (v 2 * v 3)) +
        (1 : ℤ) • Additive.ofMul (β (v 0) (v 1) (v 2))) =
      (Additive.ofMul _ - _ + _ - _ + _ : Additive kˣ)
  rw [neg_one_zsmul, neg_one_zsmul, one_zsmul, one_zsmul]
  abel

theorem d_unitsCochain₄ (z : G → G → G → G → kˣ) (v : Fin 5 → G) :
    inhomogeneousCochains.d (unitsModule k G) 4 (unitsCochain₄ z) v =
      Additive.ofMul (z (v 1) (v 2) (v 3) (v 4) / z (v 0 * v 1) (v 2) (v 3) (v 4) *
        z (v 0) (v 1 * v 2) (v 3) (v 4) / z (v 0) (v 1) (v 2 * v 3) (v 4) *
        z (v 0) (v 1) (v 2) (v 3 * v 4) / z (v 0) (v 1) (v 2) (v 3)) := by
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_five]
  simp only [unitsCochain₄, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  change Additive.ofMul (z (v 1) (v 2) (v 3) (v 4)) +
      ((-1 : ℤ) • Additive.ofMul (z (v 0 * v 1) (v 2) (v 3) (v 4)) +
        (1 : ℤ) • Additive.ofMul (z (v 0) (v 1 * v 2) (v 3) (v 4)) +
        (-1 : ℤ) • Additive.ofMul (z (v 0) (v 1) (v 2 * v 3) (v 4)) +
        (1 : ℤ) • Additive.ofMul (z (v 0) (v 1) (v 2) (v 3 * v 4)) +
        (-1 : ℤ) • Additive.ofMul (z (v 0) (v 1) (v 2) (v 3))) =
      (Additive.ofMul _ - _ + _ - _ + _ - _ : Additive kˣ)
  rw [neg_one_zsmul, neg_one_zsmul, neg_one_zsmul, one_zsmul, one_zsmul]
  abel

end Cochains

namespace BrauerPicardPresentation

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] [IsCategoricalGroup P]

/-- A lift has exactly one pentagon defect. -/
theorem existsUnique_isPentagonDefect [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (S : BrauerPicardPresentation k C P) (T : MonoidalFunctor (Discrete G) P) :
    ∃! x, S.IsPentagonDefect T x := by
  let M : G → FinBimodCat k C C := fun g => (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))
  have hM : ∀ g, (M g).IsInvertible := fun g => (S.obj (T.obj ⟨g⟩)).2
  let t₀ {g h m : G} (p : g * h = m) : FinBimodCat.Composite (M g) (M h) (M m) :=
    liftComposite S T p
  let a₀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) : BimodClass.AssocIso (t₀ p) (t₀ p') (t₀ q) (t₀ q') :=
    (S.nonempty_assocIso_liftComposite T p q p' q').some
  obtain ⟨z₀, hz₀⟩ := BimodClass.exists_isPentagonScalar (t := t₀) (a := a₀) hM
  have hd : inhomogeneousCochains.d (unitsModule k G) 4 (unitsCochain₄ z₀) = 0 := by
    funext v
    rw [d_unitsCochain₄]
    change Additive.ofMul _ = Additive.ofMul (1 : kˣ)
    refine congrArg _ ?_
    have h := hz₀.cocycle hM (v 0) (v 1) (v 2) (v 3) (v 4)
    apply Units.ext
    have h' := congrArg Units.val h
    simp only [Units.val_mul] at h'
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_one]
    field_simp
    linear_combination -h'
  refine ⟨π (unitsModule k G) 4 (cocyclesMk (unitsCochain₄ z₀) hd),
    ⟨fun p => t₀ p, fun p q p' q' => a₀ p q p' q', _, rfl,
      fun p => isInduced_liftComposite p,
      fun {g h l n gh hl ln ghl hln m} p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s => ?_⟩, ?_⟩
  · rw [iCocycles_mk]
    exact hz₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s
  rintro x ⟨t, a, z, rfl, ht, hz⟩
  let z₁ : G → G → G → G → kˣ := fun g h l n =>
    Additive.toMul (α := kˣ) (iCocycles (unitsModule k G) 4 z ![g, h, l, n])
  have hz₁ : BimodClass.IsPentagonScalar t a z₁ := hz
  have hθ : ∀ {g h m : G} (p : g * h = m), ∃ θ,
      (t₀ p).IsInducedIso (t p) (𝟙 (M g)) (𝟙 (M h)) (𝟙 (M m)) θ := fun p =>
    FinBimodCat.Composite.exists_isInducedIso_id (isInduced_liftComposite p) (ht p)
  choose θ hθ using @hθ
  obtain ⟨β, hβ⟩ := hz₀.exists_eq_mul_differential hM hz₁ (fun g => 𝟙 (M g))
    (fun g => inferInstanceAs (𝟭 (M g).carrier).IsEquivalence) @θ @hθ
  have hf : iCocycles (unitsModule k G) 4 z = unitsCochain₄ z₁ := funext fun v => by
    change iCocycles (unitsModule k G) 4 z v =
      iCocycles (unitsModule k G) 4 z ![v 0, v 1, v 2, v 3]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have hd₁ : inhomogeneousCochains.d (unitsModule k G) 4 (unitsCochain₄ z₁) = 0 := by
    rw [← hf]
    have h := ConcreteCategory.congr_hom ((inhomogeneousCochains (unitsModule k G)).iCycles_d 4 5) z
    rw [inhomogeneousCochains.d_def] at h
    exact h
  have hz' : z = cocyclesMk (unitsCochain₄ z₁) hd₁ := by
    apply (ModuleCat.mono_iff_injective (iCocycles (unitsModule k G) 4)).1 inferInstance
    rw [iCocycles_mk]
    exact hf
  rw [hz', IsCategoricalGroup.π_cocyclesMk_eq hd₁ hd]
  refine ⟨unitsCochain₃ β, funext fun v => ?_⟩
  rw [d_unitsCochain₃]
  change Additive.ofMul _ = Additive.ofMul (z₁ (v 0) (v 1) (v 2) (v 3)) -
    Additive.ofMul (z₀ (v 0) (v 1) (v 2) (v 3))
  rw [← ofMul_div]
  refine congrArg _ (Units.ext ?_)
  have h' := congrArg Units.val (hβ (v 0) (v 1) (v 2) (v 3))
  simp only [Units.val_mul] at h'
  simp only [Units.val_mul, Units.val_div_eq_div_val]
  field_simp
  linear_combination -h'

end BrauerPicardPresentation

end TensorCat

end
