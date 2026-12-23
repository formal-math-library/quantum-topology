/-
The ratio of the associativity constraints of two realisations of a lift.
-/
import Canon.Lemmas.TensorCat.GradedExtension.ComparisonScalar
import Canon.Lemmas.TensorCat.GradedExtension.DefectOfRealisation
import Canon.Lemmas.TensorCat.GradedExtension.PentagonComparison
import Canon.GroupCohomology.Cocycle3

/-!
# The ratio of two realised extensions

Comparisons of the products of the lift with the tensor product of a realised extension give
associativity isomorphisms.  Two realised extensions are in the ratio `ω` when for comparisons
with the first there are comparisons with the second whose associativity isomorphisms are `ω`
times those of the first.

* `TensorCat.RealisedExtension.HasRatio R R' ω`, with `HasRatio.trans`.
* `TensorCat.RealisedExtension.exists_hasRatio`: some cocycle is a ratio.
* `TensorCat.RealisedExtension.HasRatio.mul_coboundary`, `HasRatio.exists_eq_mul_coboundary`: the
  ratios are the multiples of one of them by coboundaries.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open GradedExtension GradedExtension.Realisation

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

namespace RealisedExtension

instance intoTotal_comp_full (R : RealisedExtension S T) (g : G) :
    (intoTotal (R.realisation.comp g)).Full :=
  R.realisation.comp_full g

instance intoTotal_comp_faithful (R : RealisedExtension S T) (g : G) :
    (intoTotal (R.realisation.comp g)).Faithful :=
  R.realisation.comp_faithful g

variable (S T) in
/-- The bimodule categories that a lift names are invertible. -/
theorem isInvertible_lift (g : G) :
    ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))).IsInvertible :=
  (S.obj (T.obj ⟨g⟩)).2

/-- Comparisons of the products of the lift with the tensor product of a realised extension. -/
abbrev Comparisons (R : RealisedExtension S T) : Type (w + 1) :=
  ∀ {g h m : G} (p : g * h = m), Comparison (liftComposite S T p) (R.realisation.comp g)
    (R.realisation.comp h) (R.realisation.comp m)

/-- Chosen comparisons. -/
def comparisons (R : RealisedExtension S T) : R.Comparisons :=
  fun p => (R.realisation.nonempty_comparison p).some

/-- Comparisons multiplied by a cochain. -/
def Comparisons.smul {R : RealisedExtension S T} (ψ : G → G → kˣ) (κ : R.Comparisons) :
    R.Comparisons :=
  fun {g h _} p => (κ p).smul (ψ g h)

/-- `R'` is in the ratio `ω` to `R`. -/
def HasRatio (R R' : RealisedExtension S T) (ω : G → G → G → kˣ) : Prop :=
  ∀ κ : R.Comparisons, ∃ κ' : R'.Comparisons, ∀ {g h l gh hl m : G} (p : g * h = gh)
    (q : h * l = hl) (p' : gh * l = m) (q' : g * hl = m) u v x,
    (Comparison.assocMap (κ' p) (κ' p') (κ' q) (κ' q') u v x).hom =
      (ω g h l : k) • (Comparison.assocMap (κ p) (κ p') (κ q) (κ q') u v x).hom

variable {R R' R'' : RealisedExtension S T}

theorem HasRatio.trans {ω ω' : G → G → G → kˣ} (h : R.HasRatio R' ω)
    (h' : R'.HasRatio R'' ω') : R.HasRatio R'' (fun g h l => ω g h l * ω' g h l) := fun κ => by
  obtain ⟨κ', e⟩ := h κ
  obtain ⟨κ'', e'⟩ := h' @κ'
  exact ⟨@κ'', fun p q p' q' u v x => by
    rw [e' p q p' q', e p q p' q', smul_smul, ← Units.val_mul, mul_comm]⟩

/-- A ratio can be changed by a coboundary. -/
theorem HasRatio.mul_coboundary {ω : G → G → G → kˣ} (h : R.HasRatio R' ω) (ψ : G → G → kˣ) :
    R.HasRatio R'
      (fun g h l => ω g h l * (ψ g h * ψ (g * h) l * (ψ h l * ψ g (h * l))⁻¹)) := fun κ => by
  obtain ⟨κ', e⟩ := h κ
  refine ⟨Comparisons.smul ψ @κ', fun {g h l gh hl m} p q p' q' u v x => ?_⟩
  rw [Comparison.assocMap_of_eq_smul (kP := κ' p) (kX := κ' p') (kQ := κ' q) (kY := κ' q')
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl), e p q p' q', smul_smul,
    ← Units.val_mul]
  subst p q
  congr 2
  exact mul_comm _ _

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)]

/-- Two families of comparisons differ by a cochain. -/
theorem Comparisons.exists_eq_smul (κ κ' : R.Comparisons) :
    ∃ ψ : G → G → kˣ, ∀ {g h m : G} (p : g * h = m) u v,
      ((κ' p).iso u v).hom = (ψ g h : k) • ((κ p).iso u v).hom := by
  choose ψ hψ using fun g h : G => Comparison.exists_eq_smul (isInvertible_lift S T (g * h))
    (κ (rfl : g * h = g * h)) (κ' rfl)
  exact ⟨ψ, fun {g h m} p => by subst p; exact hψ g h⟩

/-- One choice of comparisons suffices for a ratio. -/
theorem HasRatio.of_comparisons {ω : G → G → G → kˣ} (κ : R.Comparisons) (κ' : R'.Comparisons)
    (e : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) u v x,
      (Comparison.assocMap (κ' p) (κ' p') (κ' q) (κ' q') u v x).hom =
        (ω g h l : k) • (Comparison.assocMap (κ p) (κ p') (κ q) (κ q') u v x).hom) :
    R.HasRatio R' ω := fun κ₁ => by
  obtain ⟨ψ, hψ⟩ := Comparisons.exists_eq_smul @κ @κ₁
  refine ⟨Comparisons.smul ψ @κ', fun p q p' q' u v x => ?_⟩
  rw [Comparison.assocMap_of_eq_smul (kP := κ' p) (kX := κ' p') (kQ := κ' q) (kY := κ' q')
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
    Comparison.assocMap_of_eq_smul (kP := κ p) (kX := κ p') (kQ := κ q) (kY := κ q')
      (hψ p) (hψ p') (hψ q) (hψ q'), e p q p' q', smul_smul, smul_smul, mul_comm]

/-- Two associativity isomorphisms with invertible target differ by a scalar. -/
private theorem exists_assocIso_eq_smul {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
    {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
    {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}
    (hX : X.IsInvertible) (e e' : BimodClass.AssocIso cP cX cQ cY) :
    ∃ r : kˣ, ∀ m n x, (e'.iso m n x).hom = (r : k) • (e.iso m n x).hom := by
  obtain ⟨r, hr⟩ := BimodClass.AssocIso.exists_change_scalar hX e' e _ cP.isInducedIso_refl _
    cX.isInducedIso_refl _ cQ.isInducedIso_refl _ cY.isInducedIso_refl
  refine ⟨r, fun m n x => ?_⟩
  have h : (e'.iso m n x).hom ≫
      𝟙 ((cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x)) ≫
        (cY.functor.functor.obj m).map (𝟙 ((cQ.functor.functor.obj n).obj x)) =
      (r : k) • (𝟙 ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≫
        (cX.functor.functor.map (𝟙 ((cP.functor.functor.obj m).obj n))).app x ≫
          (e.iso m n x).hom) := hr m n x
  simpa using h

/-- Some cocycle is a ratio of two realised extensions of the same lift. -/
theorem exists_hasRatio (R R' : RealisedExtension S T) :
    ∃ ω, groupCohomology.IsMulCocycle₃B ω ∧ R.HasRatio R' ω := by
  let κ : R.Comparisons := R.comparisons
  let κ' : R'.Comparisons := R'.comparisons
  choose ω hω using fun g h l : G => exists_assocIso_eq_smul
    (isInvertible_lift S T (g * h * l))
    (Comparison.assocIso (κ (rfl : g * h = g * h)) (κ rfl) (κ (rfl : h * l = h * l))
      (κ (mul_assoc g h l).symm))
    (Comparison.assocIso (κ' (rfl : g * h = g * h)) (κ' rfl) (κ' (rfl : h * l = h * l))
      (κ' (mul_assoc g h l).symm))
  have key : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) u v x,
      (Comparison.assocMap (κ' p) (κ' p') (κ' q) (κ' q') u v x).hom =
        (ω g h l : k) • (Comparison.assocMap (κ p) (κ p') (κ q) (κ q') u v x).hom :=
    fun {g h l gh hl m} p q p' q' => by
      subst p q p'
      exact hω g h l
  refine ⟨ω, fun g h l n => ?_, HasRatio.of_comparisons @κ @κ' key⟩
  obtain ⟨gh, p₁⟩ : ∃ x, g * h = x := ⟨_, rfl⟩
  obtain ⟨hl, p₂⟩ : ∃ x, h * l = x := ⟨_, rfl⟩
  obtain ⟨ln, p₃⟩ : ∃ x, l * n = x := ⟨_, rfl⟩
  obtain ⟨ghl, p₄⟩ : ∃ x, gh * l = x := ⟨_, rfl⟩
  obtain ⟨hln, p₆⟩ : ∃ x, hl * n = x := ⟨_, rfl⟩
  obtain ⟨m, p₈⟩ : ∃ x, ghl * n = x := ⟨_, rfl⟩
  have p₅ : g * hl = ghl := by simp only [← p₁, ← p₂, ← p₄, mul_assoc]
  have p₇ : h * ln = hln := by simp only [← p₂, ← p₃, ← p₆, mul_assoc]
  have p₉ : gh * ln = m := by simp only [← p₁, ← p₃, ← p₄, ← p₈, mul_assoc]
  have p₁₀ : g * hln = m := by simp only [← p₁, ← p₂, ← p₄, ← p₆, ← p₈, mul_assoc]
  rw [p₁, p₂, p₃]
  obtain ⟨u, v, r, s, hne⟩ := BimodClass.exists_quad_not_isZero
    (M := fun g => (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)))
    (t := fun p => liftComposite S T p) (isInvertible_lift S T) p₁ p₄ p₈
  have e := Comparison.assocIso_pentagon (κ p₁) (κ p₂) (κ p₃) (κ p₄) (κ p₅) (κ p₆) (κ p₇)
    (κ p₈) (κ p₉) (κ p₁₀) u v r s
  have e' := Comparison.assocIso_pentagon (κ' p₁) (κ' p₂) (κ' p₃) (κ' p₄) (κ' p₅) (κ' p₆)
    (κ' p₇) (κ' p₈) (κ' p₉) (κ' p₁₀) u v r s
  simp only [key p₁ p₂ p₄ p₅, key p₄ p₃ p₈ p₉, key p₁ p₇ p₉ p₁₀, key p₅ p₆ p₈ p₁₀,
    key p₂ p₃ p₆ p₇, FinBimodCat.Composite.map_smul_left,
    FinBimodCat.Composite.map_smul_right, Linear.smul_comp, Linear.comp_smul, smul_smul] at e'
  rw [← e] at e'
  refine Units.ext ?_
  simp only [Units.val_mul]
  have := BimodClass.smul_iso_hom_injective hne
    (Comparison.assocMap (κ p₄) (κ p₈) (κ p₃) (κ p₉) _ r s ≪≫
      Comparison.assocMap (κ p₁) (κ p₉) (κ p₇) (κ p₁₀) u v _) e'
  linear_combination this

/-- Two ratios differ by a coboundary. -/
theorem HasRatio.exists_eq_mul_coboundary {ω ω' : G → G → G → kˣ} (h : R.HasRatio R' ω)
    (h' : R.HasRatio R' ω') :
    ∃ ψ : G → G → kˣ, ∀ g h l,
      ω' g h l = ω g h l * (ψ g h * ψ (g * h) l * (ψ h l * ψ g (h * l))⁻¹) := by
  obtain ⟨κ₁, e₁⟩ := h R.comparisons
  obtain ⟨κ₂, e₂⟩ := h' R.comparisons
  obtain ⟨ψ, hψ⟩ := Comparisons.exists_eq_smul @κ₁ @κ₂
  refine ⟨ψ, fun g h l => ?_⟩
  let q' : g * (h * l) = g * h * l := (mul_assoc g h l).symm
  let t := fun {g h m : G} (p : g * h = m) => liftComposite S T p
  obtain ⟨w, hw⟩ := (isInvertible_lift S T (g * h * l)).exists_not_isZero
  obtain ⟨uv, x, π, hπ⟩ := (t (rfl : g * h * l = g * h * l)).exists_epi_pure w
  obtain ⟨u, v, π', hπ'⟩ := (t (rfl : g * h = g * h)).exists_epi_pure uv
  have := (t (rfl : g * h * l = g * h * l)).epi_map_app π' x
  have hne : ¬ IsZero (((t (rfl : g * h * l = g * h * l)).functor.functor.obj
      (((t (rfl : g * h = g * h)).functor.functor.obj u).obj v)).obj x) :=
    fun hz => hw (IsZero.of_epi
      (((t (rfl : g * h * l = g * h * l)).functor.functor.map π').app x ≫ π) hz)
  let a := Comparison.assocMap (R.comparisons (rfl : g * h = g * h)) (R.comparisons rfl)
    (R.comparisons (rfl : h * l = h * l)) (R.comparisons q') u v x
  have ha : a.hom ≠ 0 := fun h0 => hne ((IsZero.iff_id_eq_zero _).2
    (by erw [← a.hom_inv_id, h0, zero_comp]))
  have k₂ := e₂ (rfl : g * h = g * h) rfl rfl q' u v x
  rw [Comparison.assocMap_of_eq_smul (hψ rfl) (hψ rfl) (hψ rfl) (hψ q'),
    e₁ rfl rfl rfl q', smul_smul] at k₂
  refine Units.ext ((smul_left_injective k ha k₂).symm.trans ?_)
  rw [← Units.val_mul, mul_comm]

end RealisedExtension

end TensorCat

end
