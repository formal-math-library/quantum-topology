import Canon.Lemmas.StatementNotions.Supercohomology.Evaluation
import Canon.Lemmas.StatementNotions.Supercohomology.GroupClass
import Canon.Lemmas.StatementNotions.Supercohomology.Kan
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
# A supercohomology class that does not come from the point

The cocycle `x ∪ y ∪ z` on `ℤ/3 × ℤ/3`, where `x` is the generator of degree one of the first factor
and `y` and `z` are the generators of the degrees one and two of the second, gives phases on the
product of fermion parity with `ℤ/3 × ℤ/3`.  The fourth power of the phases of a supercohomology
cocycle is a cocycle, and its value on a 4-cycle tells this class from every class that is pulled
back from a point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

open Supercocycle Supersimplex

/-- There is a non-trivial character of `ℤ/3`. -/
theorem exists_character : ∃ χ : ZMod 3 →+ Additive ℂˣ, χ 1 ≠ 0 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  obtain ⟨u, hu⟩ := h.isUnit (by norm_num)
  have h3 : u ^ 3 = 1 :=
    Units.ext (by rw [Units.val_pow_eq_pow_val, hu, h.pow_eq_one, Units.val_one])
  have h1 : u ≠ 1 := fun h' => h.ne_one (by norm_num) (by rw [← hu, h', Units.val_one])
  refine ⟨ZMod.lift 3 ⟨zmultiplesHom (Additive ℂˣ) (.ofMul u), ?_⟩, ?_⟩
  · exact congrArg Additive.ofMul h3
  · rw [← Int.cast_one, ZMod.lift_coe]
    exact fun h' => h1 (by simpa using h')

/-- The carry of a sum of two digits to the base three. -/
def carry (x y : ZMod 3) : ZMod 3 := if x.val + y.val < 3 then 0 else 1

/-- A 4-cocycle on `ℤ/3 × ℤ/3`: the product of the two generators of degree one and the generator
of degree two of the second factor. -/
def cup (a b c d e : ZMod 3 × ZMod 3) : ZMod 3 :=
  (b.1 - a.1) * (c.2 - b.2) * carry (d.2 - c.2) (e.2 - d.2)

/-- The product is a cocycle. -/
theorem cup_closed (a b c d e f : ZMod 3 × ZMod 3) : cup b c d e f - cup a c d e f + cup a b d e f -
    cup a b c e f + cup a b c d f - cup a b c d e = 0 := by
  have h (x y z : ZMod 3) : carry y z - carry (x + y) z + carry x (y + z) - carry x y = 0 := by
    revert x y z
    decide
  have h' := h (d.2 - c.2) (e.2 - d.2) (f.2 - e.2)
  rw [show d.2 - c.2 + (e.2 - d.2) = e.2 - c.2 by ring,
    show e.2 - d.2 + (f.2 - e.2) = f.2 - d.2 by ring] at h'
  simp only [cup]
  linear_combination (b.1 - a.1) * (c.2 - b.2) * h'

/-- The coboundary of the phases is a fourth root of unity. -/
theorem phaseCoboundary_pow_four {ι : Type} (t : ι → ι → ι → ZMod 2) (n : ι → ι → ι → ι → ZMod 2)
    (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) :
    phaseCoboundary t n q a b c d e f ^ 4 = 1 := by
  have hi : imaginaryUnit ^ 4 = 1 := Units.ext Complex.I_pow_four
  have h1 : (-1 : ℂˣ) ^ 4 = 1 := Even.neg_one_pow (by decide)
  have h2 : (-imaginaryUnit) ^ 4 = 1 := (Even.neg_pow (by decide) _).trans hi
  have h (u : ℂˣ) (hu : u ^ 4 = 1) (k : ℕ) : (u ^ k) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]
  rw [phaseCoboundary, mul_pow, mul_pow, mul_pow, h _ h1, h _ h1, h _ hi, h _ h2, one_mul, one_mul,
    one_mul]

/-- The fourth power of the phase of a simplex. -/
def phasePower (y : supercohomologySpace.X _⦋4⦌) : Additive ℂˣ :=
  4 • .ofMul ((id y : Supersimplex (Fin 5)).phase 0 1 2 3 4)

/-- The fourth power of the phases is a cocycle. -/
theorem phasePower_closed (z : supercohomologySpace.X _⦋5⦌) :
    ∑ i : Fin 6, (-1 : ℤ) ^ (i : ℕ) • phasePower (supercohomologySpace.X.δ i z) = 0 := by
  let x : Supersimplex (Fin 6) := z
  have h : 4 • Additive.ofMul (x.phase 1 2 3 4 5 / x.phase 0 2 3 4 5 * x.phase 0 1 3 4 5 /
      x.phase 0 1 2 4 5 * x.phase 0 1 2 3 5 / x.phase 0 1 2 3 4) = 0 := by
    rw [x.coboundary_phase]
    exact congrArg Additive.ofMul (phaseCoboundary_pow_four _ _ _ _ _ _ _ _ _)
  rw [Fin.sum_univ_six]
  change (1 : ℤ) • 4 • Additive.ofMul (x.phase 1 2 3 4 5) +
    (-1 : ℤ) • 4 • Additive.ofMul (x.phase 0 2 3 4 5) +
    (1 : ℤ) • 4 • Additive.ofMul (x.phase 0 1 3 4 5) +
    (-1 : ℤ) • 4 • Additive.ofMul (x.phase 0 1 2 4 5) +
    (1 : ℤ) • 4 • Additive.ofMul (x.phase 0 1 2 3 5) +
    (-1 : ℤ) • 4 • Additive.ofMul (x.phase 0 1 2 3 4) = 0
  rw [← h]
  simp only [ofMul_mul, ofMul_div, one_smul, neg_smul]
  abel

/-- A sum of multiples of equal terms vanishes if the coefficients of each term add up to zero. -/
theorem sum_smul_eq_zero {κ Z M : Type*} [Fintype κ] [DecidableEq Z] [AddCommGroup M] (s : κ → ℤ)
    (F : κ → Z) (T : Z → M) (h : ∀ k, ∑ l, (if F l = F k then s l else 0) = 0) :
    ∑ k, s k • T (F k) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image F) (g := F)
    fun k _ => Finset.mem_image_of_mem F (Finset.mem_univ k)]
  refine Finset.sum_eq_zero fun z hz => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
  rw [Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2], ← Finset.sum_smul,
    Finset.sum_filter, h, zero_smul]

/-- The product of fermion parity with `ℤ/3 × ℤ/3`. -/
abbrev ProductGroup : Type := ℤˣ × Multiplicative (ZMod 3 × ZMod 3)

variable (θ : IdInvolution (SingleObj ProductGroup))

/-- The simplex of a classifying space with given elements at the vertices. -/
def chain {n : ℕ} (p : Fin (n + 1) → ProductGroup) : θ.superspace.X _⦋n⦌ where
  obj _ := SingleObj.star _
  map {i j} _ := (p j * (p i)⁻¹ : ProductGroup)
  map_id i := mul_inv_cancel (p i)
  map_comp {i j k} _ _ := by
    change p k * (p i)⁻¹ = p k * (p j)⁻¹ * (p j * (p i)⁻¹)
    rw [mul_assoc, inv_mul_cancel_left]

/-- The simplex does not change when the elements are translated. -/
theorem chain_mul {n : ℕ} (p : Fin (n + 1) → ProductGroup) (g : ProductGroup) :
    chain θ (fun i => p i * g) = chain θ p :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change p j * g * (p i * g)⁻¹ = p j * (p i)⁻¹
    rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]

/-- The faces of the simplex. -/
theorem δ_chain {n : ℕ} (p : Fin (n + 2) → ProductGroup) (i : Fin (n + 2)) :
    θ.superspace.X.δ i (chain θ p) = chain θ (p ∘ i.succAbove) := rfl

/-- The vertices of the simplices of a 4-cycle, the product of the generator of the first factor and
the 3-cycle of the second factor. -/
def cycleVertex (k : Fin 3 × Fin 4) (i : Fin 5) : ZMod 3 × ZMod 3 :=
  (if i ≤ k.2.castSucc then 0 else 1,
    ![0, 1, 1 + (k.1 : ℕ), 2 + (k.1 : ℕ)] (k.2.predAbove i))

/-- The 4-cycle. -/
noncomputable def cycle :
    AddCommGrpCat.of ℤ ⟶ (θ.superspace.X.chainComplex (AddCommGrpCat.of ℤ)).X 4 :=
  ∑ k : Fin 3 × Fin 4, (-1 : ℤ) ^ (k.2 : ℕ) •
    θ.superspace.X.ιChainComplex (chain θ fun i => (1, .ofAdd (cycleVertex k i)))

/-- The 4-cycle is a cycle. -/
theorem cycle_d : cycle θ ≫ (θ.superspace.X.chainComplex (AddCommGrpCat.of ℤ)).d 4 3 = 0 := by
  have h := sum_smul_eq_zero (κ := (Fin 3 × Fin 4) × Fin 5)
    (fun k => (-1 : ℤ) ^ (k.1.2 : ℕ) * (-1 : ℤ) ^ (k.2 : ℕ))
    (fun k (i : Fin 4) => cycleVertex k.1 (k.2.succAbove i) - cycleVertex k.1 (k.2.succAbove 0))
    (fun p => θ.superspace.X.ιChainComplex (R := AddCommGrpCat.of ℤ)
      (chain θ fun i => (1, .ofAdd (p i))))
    (by decide +kernel)
  rw [Fintype.sum_prod_type] at h
  rw [← h, cycle, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.zsmul_comp, SSet.ιChainComplex_d, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, δ_chain, ← chain_mul θ _ (1, .ofAdd (-cycleVertex k (j.succAbove 0)))]
  simp only [sub_eq_add_neg]
  rfl

/-- The value of the fourth power of the phases on the cycle. -/
theorem cycle_evaluation (f : θ.superspace.X ⟶ supercohomologySpace.X) :
    (cycle θ ≫ (SSet.chainComplexMap f (AddCommGrpCat.of ℤ)).f 4 ≫
      cochainMap phasePower).hom (1 : ℤ) =
      ∑ k : Fin 3 × Fin 4, (-1 : ℤ) ^ (k.2 : ℕ) •
        phasePower (f.app _ (chain θ fun i => (1, .ofAdd (cycleVertex k i)))) := by
  let F : (AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (Additive ℂˣ)) →+ Additive ℂˣ :=
    AddMonoidHom.mk' (fun f => f.hom (1 : ℤ)) fun _ _ => rfl
  change F (cycle θ ≫ (SSet.chainComplexMap f (AddCommGrpCat.of ℤ)).f 4 ≫ cochainMap phasePower) = _
  rw [cycle, Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f_assoc, ι_cochainMap, map_zsmul]
  exact congrArg _ (one_smul ℤ _)

/-- The cocycle on `ℤ/3 × ℤ/3` as a supercohomology cocycle on the product with fermion parity. -/
noncomputable def productCocycle (χ : ZMod 3 →+ Additive ℂˣ) : Supersimplex ProductGroup where
  parity a b := (if a.1 = 1 then 0 else 1) + if b.1 = 1 then 0 else 1
  twistCocycle := _
  twist_coboundary := twist_closed _
  twistCocycle_eq := rfl
  majorana _ _ _ := 0
  fermion _ _ _ _ := 0
  phase a b c d e := (χ (cup a.2.toAdd b.2.toAdd c.2.toAdd d.2.toAdd e.2.toAdd)).toMul
  majorana_coboundary _ _ _ _ := by simp
  fermion_coboundary _ _ _ _ _ := by simp [fermionCoboundary]
  phase_coboundary a b c d e f := by
    have h := congrArg χ (cup_closed a.2.toAdd b.2.toAdd c.2.toAdd d.2.toAdd e.2.toAdd f.2.toAdd)
    simp only [map_add, map_sub, map_zero] at h
    refine (congrArg Additive.toMul h).trans ?_
    simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary]

variable {θ} (hθ : θ.app (SingleObj.star ProductGroup) = ((-1, 1) : ProductGroup))

/-- The class of the cocycle. -/
noncomputable def productClass (χ : ZMod 3 →+ Additive ℂˣ) :
    θ.superspace ⟶ supercohomologySpace :=
  groupClass hθ (productCocycle χ)
    (fun g => by
      have h (u v g : ℤˣ) : (if u * g = 1 then (0 : ZMod 2) else 1) + (if v * g = 1 then 0 else 1) =
          (if u = 1 then 0 else 1) + if v = 1 then 0 else 1 := by
        revert u v g
        decide
      refine Supersimplex.ext (funext fun a => funext fun b => h a.1 b.1 g.1) rfl rfl ?_
      funext a b c d e
      refine congrArg (fun z => (χ z).toMul) ?_
      simp [cup])
    (fun v p => by
      have h (u v : ℤˣ) (p q : ZMod 2) :
          (if (if p = 0 then 1 else -1) * u = 1 then (0 : ZMod 2) else 1) +
            (if (if q = 0 then 1 else -1) * v = 1 then 0 else 1) =
          ((if u = 1 then 0 else 1) + if v = 1 then 0 else 1) + (p + q) := by
        revert u v p q
        decide
      have h1 (q : ZMod 2) (w : ProductGroup) :
          ((if q = 0 then 1 else (-1, 1)) * w).1 = (if q = 0 then 1 else -1) * w.1 := by
        split_ifs <;> rfl
      have h2 (q : ZMod 2) (w : ProductGroup) : ((if q = 0 then 1 else (-1, 1)) * w).2 = w.2 := by
        split_ifs
        exacts [one_mul w.2, one_mul w.2]
      refine Supersimplex.ext (funext fun a => funext fun b => ?_) rfl rfl ?_
      · refine Eq.trans ?_ (h (v a).1 (v b).1 (p a) (p b))
        simp only [pullback, productCocycle, h1]
      · simp only [pullback, productCocycle, translate, h2])

/-- The class is not pulled back from a superspace with one simplex in each dimension. -/
theorem mapπ₀_ne_productClass {χ : ZMod 3 →+ Additive ℂˣ} (hχ : χ 1 ≠ 0) {P : Superspace.{0}}
    (hP : Subsingleton (P.X _⦋4⦌)) (q : θ.superspace ⟶ P) [SSet.KanComplex supercohomologySpace.X]
    (y) : SSet.mapπ₀ (Superspace.mapSpacePre q supercohomologySpace) y ≠
      SSet.π₀.mk (Superspace.toMapSpace (productClass hθ χ)) := by
  refine fun h => hχ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  let f : θ.superspace.X ⟶ supercohomologySpace.X :=
    underlying (Superspace.toMapSpace (productClass hθ χ))
  let g : θ.superspace.X ⟶ supercohomologySpace.X :=
    underlying ((Superspace.mapSpacePre q supercohomologySpace).app _ y)
  have e := (cycle_evaluation θ g).symm.trans ((congrArg (fun f => f.hom (1 : ℤ))
    (evaluation_eq phasePower phasePower_closed (cycle θ) (cycle_d θ) h)).trans
      (cycle_evaluation θ f))
  have e1 (k : Fin 3 × Fin 4) :
      phasePower (f.app _ (chain θ fun i => (1, .ofAdd (cycleVertex k i)))) =
      χ (4 • cup (cycleVertex k 0 + -cycleVertex k 0) (cycleVertex k 1 + -cycleVertex k 0)
        (cycleVertex k 2 + -cycleVertex k 0) (cycleVertex k 3 + -cycleVertex k 0)
        (cycleVertex k 4 + -cycleVertex k 0)) := by
    rw [map_nsmul]
    rfl
  obtain ⟨K, e2⟩ : ∃ K, ∀ k : Fin 3 × Fin 4,
      phasePower (g.app _ (chain θ fun i => (1, .ofAdd (cycleVertex k i)))) = K :=
    ⟨phasePower ((underlying y).app (op ⦋4⦌) (q.hom.app (op ⦋4⦌)
      (chain θ fun i => (1, .ofAdd (cycleVertex (0, 0) i))))),
      fun k => congrArg (fun σ => phasePower ((underlying y).app (op ⦋4⦌) σ)) (hP.elim _ _)⟩
  have e3 : ∑ k : Fin 3 × Fin 4, (-1 : ℤ) ^ (k.2 : ℕ) • K = 0 :=
    sum_smul_eq_zero _ (fun _ => ()) (fun _ => K) (by decide)
  have e4 := (Finset.sum_congr rfl fun k _ => congrArg _ (e1 k)).symm.trans
    (e.symm.trans ((Finset.sum_congr rfl fun k _ => congrArg _ (e2 k)).trans e3))
  simp only [← map_zsmul, ← map_sum] at e4
  refine Eq.trans (congrArg χ ?_) e4
  decide +kernel

include hθ in
/-- There is a class that is not pulled back from a superspace with one simplex in each
dimension. -/
theorem exists_ne_mapπ₀ {P : Superspace.{0}} (hP : Subsingleton (P.X _⦋4⦌))
    (q : θ.superspace ⟶ P) [SSet.KanComplex supercohomologySpace.X] :
    ∃ x, ∀ y, SSet.mapπ₀ (Superspace.mapSpacePre q supercohomologySpace) y ≠ x := by
  obtain ⟨χ, hχ⟩ := exists_character
  exact ⟨_, mapπ₀_ne_productClass hθ hχ hP q⟩

end StatementNotions
