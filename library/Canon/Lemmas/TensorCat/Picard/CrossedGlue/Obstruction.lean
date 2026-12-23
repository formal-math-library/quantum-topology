/-
The fourth obstruction of a lift into the braided autoequivalences is one class.
-/
import Canon.Lemmas.CategoricalGroup.ObstructionClass
import Canon.Lemmas.GroupCohomology.TrivialCup
import Canon.Lemmas.TensorCat.GradedExtension.GlueData
import Canon.Lemmas.TensorCat.GradedExtension.PentagonComparison
import Canon.TensorCat.Picard.LiftRealisation

/-!
# The fourth obstruction class

The associativity isomorphisms of a realisation of a lift `L : G → Aut^br(C)` fail the pentagon by
a cocycle in `Z⁴(G, k^×)`.  Another choice of them, or another realisation equivalent to the
first, changes it by a coboundary, and it is a coboundary exactly when some choice satisfies the
pentagon.

* `TensorCat.LiftRealisation.exists_isFourthObstruction`: a realisation gives an obstruction.
* `TensorCat.IsFourthObstruction.unique`: the obstruction is one class.
* `TensorCat.existsUnique_isFourthObstruction`: it exists and is unique.
* `TensorCat.IsFourthObstruction.eq_zero_iff`: it vanishes exactly when some realisation has
  associativity isomorphisms satisfying the pentagon.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

universe w t

variable {k : Type w} [Field k]

section Cochains

variable {G : Type (max w t)} [Group G]

/-- A function of three elements of `G` as a cochain with values in `k^×`. -/
def trivialUnitsCochain₃ (β : G → G → G → kˣ) : (Fin 3 → G) → trivialUnitsModule.{w, t} k G :=
  fun v => ULift.up (Additive.ofMul (β (v 0) (v 1) (v 2)))

/-- A function of four elements of `G` as a cochain with values in `k^×`. -/
def trivialUnitsCochain₄ (z : G → G → G → G → kˣ) :
    (Fin 4 → G) → trivialUnitsModule.{w, t} k G :=
  fun v => ULift.up (Additive.ofMul (z (v 0) (v 1) (v 2) (v 3)))

/-- The differential of a cochain of degree three. -/
theorem d_trivialUnitsCochain₃ (β : G → G → G → kˣ) (v : Fin 4 → G) :
    inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 3 (trivialUnitsCochain₃ β) v =
      ULift.up (Additive.ofMul (β (v 1) (v 2) (v 3) / β (v 0 * v 1) (v 2) (v 3) *
        β (v 0) (v 1 * v 2) (v 3) / β (v 0) (v 1) (v 2 * v 3) * β (v 0) (v 1) (v 2))) := by
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_four]
  simp only [trivialUnitsCochain₃, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  apply ULift.down_injective
  simp only [ULift.add_down, ULift.neg_down]
  change Additive.ofMul (β (v 1) (v 2) (v 3)) +
      (-Additive.ofMul (β (v 0 * v 1) (v 2) (v 3)) +
        Additive.ofMul (β (v 0) (v 1 * v 2) (v 3)) +
        -Additive.ofMul (β (v 0) (v 1) (v 2 * v 3)) +
        Additive.ofMul (β (v 0) (v 1) (v 2))) =
      (Additive.ofMul _ - _ + _ - _ + _ : Additive kˣ)
  abel

/-- The differential of a cochain of degree four. -/
theorem d_trivialUnitsCochain₄ (z : G → G → G → G → kˣ) (v : Fin 5 → G) :
    inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 4 (trivialUnitsCochain₄ z) v =
      ULift.up (Additive.ofMul
        (z (v 1) (v 2) (v 3) (v 4) / z (v 0 * v 1) (v 2) (v 3) (v 4) *
        z (v 0) (v 1 * v 2) (v 3) (v 4) / z (v 0) (v 1) (v 2 * v 3) (v 4) *
        z (v 0) (v 1) (v 2) (v 3 * v 4) / z (v 0) (v 1) (v 2) (v 3))) := by
  erw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_five]
  simp only [trivialUnitsCochain₄, Fin.contractNth, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Fin.succ, Fin.castSucc]
  simp only [Fin.castAdd, Fin.castLE_zero] at *
  apply ULift.down_injective
  simp only [ULift.add_down, ULift.neg_down]
  change Additive.ofMul (z (v 1) (v 2) (v 3) (v 4)) +
      (-Additive.ofMul (z (v 0 * v 1) (v 2) (v 3) (v 4)) +
        Additive.ofMul (z (v 0) (v 1 * v 2) (v 3) (v 4)) +
        -Additive.ofMul (z (v 0) (v 1) (v 2 * v 3) (v 4)) +
        Additive.ofMul (z (v 0) (v 1) (v 2) (v 3 * v 4)) +
        -Additive.ofMul (z (v 0) (v 1) (v 2) (v 3))) =
      (Additive.ofMul _ - _ + _ - _ + _ - _ : Additive kˣ)
  abel

/-- A cocycle of degree four as a function of four elements of `G`. -/
def unitsOfCocycle₄ (z : cocycles (trivialUnitsModule.{w, t} k G) 4) (g h l n : G) : kˣ :=
  Additive.toMul (iCocycles (trivialUnitsModule.{w, t} k G) 4 z ![g, h, l, n]).down

/-- The cochain of a cocycle is that of its function. -/
theorem trivialUnitsCochain₄_unitsOfCocycle₄ (z : cocycles (trivialUnitsModule.{w, t} k G) 4) :
    trivialUnitsCochain₄ (unitsOfCocycle₄ z) =
      iCocycles (trivialUnitsModule.{w, t} k G) 4 z := funext fun v => by
  change iCocycles (trivialUnitsModule.{w, t} k G) 4 z ![v 0, v 1, v 2, v 3] = _
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- The class of a cocycle of degree four is zero exactly when it is a coboundary. -/
theorem π_eq_zero_iff_exists_units (z : cocycles (trivialUnitsModule.{w, t} k G) 4) :
    π (trivialUnitsModule.{w, t} k G) 4 z = 0 ↔ ∃ γ : G → G → G → kˣ, ∀ g h l n : G,
      unitsOfCocycle₄ z g h l n * (γ g h (l * n) * γ (g * h) l n) =
        γ h l n * γ g (h * l) n * γ g h l := by
  have key : ∀ b, iCocycles (trivialUnitsModule.{w, t} k G) 4
      (toCocycles (trivialUnitsModule.{w, t} k G) 3 4 b) =
      inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 3 b := fun b => by
    have h := ConcreteCategory.congr_hom
      ((inhomogeneousCochains (trivialUnitsModule.{w, t} k G)).toCycles_i 3 4) b
    rwa [inhomogeneousCochains.d_def] at h
  rw [groupCohomology.TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨fun g h l => Additive.toMul (b ![g, h, l]).down, fun g h l n => ?_⟩
    have hb : b = trivialUnitsCochain₃ fun g h l => Additive.toMul (b ![g, h, l]).down :=
      funext fun v => by
        change b v = b ![v 0, v 1, v 2]
        exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
    unfold unitsOfCocycle₄
    rw [key]
    conv_lhs => rw [hb, d_trivialUnitsCochain₃]
    simp only [trivialUnitsCochain₃, toMul_ofMul, Matrix.cons_val]
    apply Units.ext
    simp only [Units.val_mul, Units.val_div_eq_div_val]
    field_simp
  · rintro ⟨γ, hγ⟩
    refine ⟨trivialUnitsCochain₃ γ,
      (ModuleCat.mono_iff_injective (iCocycles (trivialUnitsModule.{w, t} k G) 4)).1 inferInstance
          ?_⟩
    rw [key, ← trivialUnitsCochain₄_unitsOfCocycle₄]
    funext v
    rw [d_trivialUnitsCochain₃]
    refine congrArg (fun u => ULift.up (Additive.ofMul u)) (Units.ext ?_)
    have h' := congrArg Units.val (hγ (v 0) (v 1) (v 2) (v 3))
    simp only [Units.val_mul] at h'
    simp only [Units.val_mul, Units.val_div_eq_div_val]
    field_simp
    linear_combination -h'

end Cochains

variable {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
  {G : Type (max w t)} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- A realisation with associativity isomorphisms gives a fourth obstruction. -/
theorem LiftRealisation.exists_isFourthObstruction (R : LiftRealisation L)
    (hR : ∀ g, (R.module g).revBimod.IsInvertible)
    (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m),
      BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q')) :
    ∃ x, IsFourthObstruction.{w, w, w + 1, t} L x := by
  obtain ⟨z, hz⟩ := BimodClass.exists_isPentagonScalar (M := fun g => (R.module g).revBimod)
    (t := fun e => R.product e) (a := fun p q p' q' => a p q p' q') hR
  have hd : inhomogeneousCochains.d (trivialUnitsModule.{w, t} k G) 4
      (trivialUnitsCochain₄ z) = 0 := by
    funext v
    rw [d_trivialUnitsCochain₄]
    change ULift.up (Additive.ofMul _) = ULift.up (Additive.ofMul (1 : kˣ))
    refine congrArg (fun u => ULift.up (Additive.ofMul u)) (Units.ext ?_)
    have h' := congrArg Units.val (hz.cocycle hR (v 0) (v 1) (v 2) (v 3) (v 4))
    simp only [Units.val_mul] at h'
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_one]
    field_simp
    linear_combination -h'
  refine ⟨_, R, fun p q p' q' => a p q p' q', cocyclesMk (trivialUnitsCochain₄ z) hd, rfl,
    fun {g h l n gh hl ln ghl hln m} p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s => ?_⟩
  rw [iCocycles_mk]
  exact hz p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s

/-- **The fourth obstruction is one class**, when invertible module categories are invertible
bimodule categories and any two realisations are equivalent. -/
theorem IsFourthObstruction.unique
    (hM : ∀ (R : LiftRealisation L) g, (R.module g).revBimod.IsInvertible)
    (hcomp : ∀ R R' : LiftRealisation L,
      ∃ Φ : ∀ g, (R.module g).revBimod ⟶ (R'.module g).revBimod,
        (∀ g, (Φ g).toFunctor.IsEquivalence) ∧
          ∀ {g h f : G} (e : g * h = f),
            (R.product e).IsInduced (R'.product e) (Φ g) (Φ h) (Φ f))
    {x y : groupCohomology (trivialUnitsModule.{w, t} k G) 4}
    (hx : IsFourthObstruction L x) (hy : IsFourthObstruction L y) : x = y := by
  obtain ⟨R, a, z, rfl, hz⟩ := hx
  obtain ⟨R', a', z', rfl, hz'⟩ := hy
  obtain ⟨Φ, hΦ, hind⟩ := hcomp R R'
  have hθ : ∀ {g h f : G} (e : g * h = f), ∃ θ,
      (R.product e).IsInducedIso (R'.product e) (Φ g) (Φ h) (Φ f) θ := fun e => hind e
  choose θ hθ using @hθ
  have hs : BimodClass.IsPentagonScalar (fun e => R.product e) (fun p q p' q' => a p q p' q')
      (unitsOfCocycle₄ z) := hz
  have hs' : BimodClass.IsPentagonScalar (fun e => R'.product e) (fun p q p' q' => a' p q p' q')
      (unitsOfCocycle₄ z') := hz'
  obtain ⟨β, hβ⟩ := hs.exists_eq_mul_differential (hM R) hs' Φ hΦ @θ @hθ
  rw [eq_comm, ← sub_eq_zero, ← map_sub, π_eq_zero_iff_exists_units]
  refine ⟨β, fun g h l n => ?_⟩
  have hsub : unitsOfCocycle₄ (z' - z) g h l n =
      unitsOfCocycle₄ z' g h l n / unitsOfCocycle₄ z g h l n := by
    simp only [unitsOfCocycle₄, map_sub]
    rfl
  rw [hsub]
  apply Units.ext
  have h' := congrArg Units.val (hβ g h l n)
  simp only [Units.val_mul] at h'
  simp only [Units.val_mul, Units.val_div_eq_div_val]
  field_simp
  linear_combination h'

/-- **The fourth obstruction exists and is unique**, when realisations exist, have associativity
isomorphisms and are equivalent to one another. -/
theorem existsUnique_isFourthObstruction
    (hM : ∀ (R : LiftRealisation L) g, (R.module g).revBimod.IsInvertible)
    (hne : Nonempty (LiftRealisation L))
    (hassoc : ∀ (R : LiftRealisation L) {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl)
      (p' : gh * l = m) (q' : g * hl = m), Nonempty
        (BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q')))
    (hcomp : ∀ R R' : LiftRealisation L,
      ∃ Φ : ∀ g, (R.module g).revBimod ⟶ (R'.module g).revBimod,
        (∀ g, (Φ g).toFunctor.IsEquivalence) ∧
          ∀ {g h f : G} (e : g * h = f),
            (R.product e).IsInduced (R'.product e) (Φ g) (Φ h) (Φ f)) :
    ∃! x : groupCohomology (trivialUnitsModule.{w, t} k G) 4, IsFourthObstruction L x := by
  obtain ⟨R⟩ := hne
  obtain ⟨x, hx⟩ :=
    R.exists_isFourthObstruction (hM R) fun p q p' q' => (hassoc R p q p' q').some
  exact ⟨x, hx, fun y hy => IsFourthObstruction.unique hM hcomp hy hx⟩

omit [IsAlgClosed k] [Simple (𝟙_ C.carrier)] in
/-- **The obstruction vanishes exactly when the pentagon can be satisfied.** -/
theorem IsFourthObstruction.eq_zero_iff {x : groupCohomology (trivialUnitsModule.{w, t} k G) 4}
    (hx : IsFourthObstruction L x) (huniq : ∀ y, IsFourthObstruction L y → y = x) :
    x = 0 ↔ ∃ (R : LiftRealisation L)
      (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
        (q' : g * hl = m),
        BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q')),
      ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
        (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
        (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
        (b₁ : (R.module g).revBimod.carrier) (b₂ : (R.module h).revBimod.carrier)
        (b₃ : (R.module l).revBimod.carrier) (b₄ : (R.module n).revBimod.carrier),
        ((a p₄ p₃ p₈ p₉).iso (((R.product p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
            ((a p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((R.product p₃).functor.functor.obj b₃).obj b₄)).hom =
          ((R.product p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
            ((a p₅ p₆ p₈ p₁₀).iso b₁ (((R.product p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
              ((R.product p₁₀).functor.functor.obj b₁).map ((a p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom := by
  constructor
  · rintro rfl
    obtain ⟨R, a, z, hz, hpent⟩ := hx
    obtain ⟨γ, hγ⟩ := (π_eq_zero_iff_exists_units z).1 hz
    refine ⟨R, fun {g h l gh hl m} p q p' q' => (a p q p' q').smul (γ g h l),
      fun {g h l n gh hl ln ghl hln m} p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄ => ?_⟩
    simp only [BimodClass.AssocIso.smul_iso_hom, FinBimodCat.Composite.map_smul_left,
      FinBimodCat.Composite.map_smul_right, Linear.smul_comp, Linear.comp_smul, smul_smul,
      hpent p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄]
    subst p₁ p₂ p₃
    congr 1
    have h' := congrArg Units.val (hγ g h l n)
    simp only [Units.val_mul, unitsOfCocycle₄] at h'
    linear_combination h'
  · rintro ⟨R, a, ha⟩
    refine (huniq 0 ⟨R, fun p q p' q' => a p q p' q', 0, map_zero _,
      fun p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄ => ?_⟩).symm
    rw [map_zero]
    change _ = ((1 : kˣ) : k) • _
    rw [Units.val_one, one_smul]
    exact ha p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄

end TensorCat

end
