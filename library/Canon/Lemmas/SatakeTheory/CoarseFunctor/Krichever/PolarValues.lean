import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TupleSpan
import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# Values of functors of sections on a chart

On a chart the sections of a bundle with poles of bounded order at a point are a finite sum of
copies of the identity.  So the elements of the values of any additive functor on such sections, in
several variables, are determined by their coefficients, and these are spanned by products of the
coefficients of natural sections.

## Main definitions

* `SatakeTheory.CoarseFunctor.PolarFunctors.power`: sections in several variables.
* `SatakeTheory.CoarseFunctor.PolarFunctors.valueCoeffs`: the coefficients of elements of the values.

## Main results

* `SatakeTheory.CoarseFunctor.PolarFunctors.injective_valueCoeffs`: the coefficients determine them.
* `SatakeTheory.CoarseFunctor.PolarFunctors.range_valueCoeffs`: products of natural sections.
* `SatakeTheory.CoarseFunctor.PolarFunctors.mem_naturalCoeffs_iff`: natural sections over a ring.
-/

attribute [local instance 2000] HahnSeries.instAlgebra

universe w' w v u

open CategoryTheory LaurentSeries MonoidalCategory
open scoped TensorProduct IsMulCommutative

noncomputable section

namespace SatakeTheory.CoarseFunctor.PolarFunctors

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {D : Type v} [Category.{w} D]
  [Preadditive D] [Linear k D] {P : PolarFunctors k H D}
  {d : ℕ} {V : FDComod.{u, u} k H} {b : Module.Basis (Fin d) k V} {J : Fin d → Set ℤ} {M : ℕ}

variable (P b) in
/-- The coefficient of the sections with poles of order at most `n` along a basis vector. -/
abbrev coefAt (n : ℕ) (p : Fin d × ℤ) : P.obj V n ⟶ 𝟭 D := P.coef V n p.2 (b.coord p.1)

variable (b) in
/-- The coefficient of a natural section along a basis vector. -/
def sectionCoeff {n : ℕ} (s : 𝟭 D ⟶ P.obj V n) (p : Fin d × ℤ) : CatCenter D :=
  s ≫ P.coefAt b n p

variable (b J) in
/-- A natural section with one coefficient outside `J`. -/
def IsDualSection {n : ℕ} (s : 𝟭 D ⟶ P.obj V n) (p : Fin d × ℤ) : Prop :=
  p.2 ∉ J p.1 ∧ ∀ q : Fin d × ℤ, q.2 ∉ J q.1 →
    sectionCoeff b s q = Pi.single (M := fun _ => CatCenter D) p 1 q

/-- **On a chart the sections are a finite sum of copies of the identity**, by natural sections with
one coefficient outside `J`. -/
theorem exists_dual_sections (hJ : ∀ i m, (M : ℤ) ≤ m → m ∈ J i) {n : ℕ}
    (h : ∀ N, P.IsChartAt b J n N) :
    ∃ (F : Finset (Fin d × ℤ)) (r : Fin d × ℤ → (𝟭 D ⟶ P.obj V n)),
      (∀ p ∈ F, IsDualSection b J (r p) p) ∧
      ∀ N, ∑ p ∈ F, (P.coefAt b n p).app N ≫ (r p).app N = 𝟙 _ := by
  classical
  let F := (Finset.univ ×ˢ Finset.Icc (-n : ℤ) M).filter fun p : Fin d × ℤ => p.2 ∉ J p.1
  have hF (p : Fin d × ℤ) : p ∈ F ↔ -n ≤ p.2 ∧ p.2 ∉ J p.1 := by
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h' => ⟨⟨h'.1, (not_le.1 fun h'' => h'.2 (hJ _ _ h'')).le⟩, h'.2⟩⟩
  choose r hr using fun p => exists_coef_eq h fun q => Pi.single (M := fun _ => CatCenter D) p 1 q.1
  have hr' (p) (hp : p ∈ F) : IsDualSection b J (r p) p := ⟨((hF p).1 hp).2, fun q hq => by
    by_cases hqn : -n ≤ q.2
    · exact hr p ⟨q, hqn, hq⟩
    · rw [Pi.single_eq_of_ne (show q ≠ p from fun h' => hqn (h' ▸ ((hF p).1 hp).1)), sectionCoeff,
        coefAt, P.coef_eq_zero V n (not_le.1 hqn), LinearMap.zero_apply, Limits.comp_zero]⟩
  refine ⟨F, r, hr', fun N => (h N _).1 (funext fun q => ?_)⟩
  have h₀ (p) (hp : p ∈ F) :
      ((P.coefAt b n p).app N ≫ (r p).app N) ≫ (P.coefAt b n q.1).app N = (P.coefAt b n p).app N ≫
        (Pi.single (M := fun _ => CatCenter D) p 1 q.1 : CatCenter D).app N :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (NatTrans.congr_app ((hr' p hp).2 q.1 q.2.2) N))
  change (∑ p ∈ F, (P.coefAt b n p).app N ≫ (r p).app N) ≫ (P.coefAt b n q.1).app N =
    𝟙 _ ≫ (P.coefAt b n q.1).app N
  rw [Preadditive.sum_comp, Category.id_comp,
    Finset.sum_eq_single_of_mem q.1 ((hF _).2 q.2) fun p hp hpq => ?_]
  · rw [h₀ _ ((hF _).2 q.2), Pi.single_eq_same]
    exact Category.comp_id _
  · rw [h₀ _ hp, Pi.single_eq_of_ne hpq.symm]
    exact Limits.comp_zero

variable (P V) in
/-- Sections with poles in several variables, of orders at most `n a`. -/
def power : (l : ℕ) → (Fin l → ℕ) → (D ⥤ D)
  | 0, _ => 𝟭 D
  | l + 1, n => power l (Fin.tail n) ⋙ P.obj V (n 0)

variable (P b) in
/-- The coefficients of sections in several variables. -/
def powerCoef : (l : ℕ) → (n : Fin l → ℕ) → (Fin l → Fin d × ℤ) → (P.power V l n ⟶ 𝟭 D)
  | 0, _, _ => 𝟙 _
  | l + 1, n, p =>
    (Functor.whiskerLeft (P.power V l (Fin.tail n)) (P.coefAt b (n 0) (p 0)) :) ≫
      powerCoef l (Fin.tail n) (Fin.tail p)

variable (b) in
/-- The coefficients of a natural section in several variables. -/
def powerCoeff {l : ℕ} {n : Fin l → ℕ} (r : 𝟭 D ⟶ P.power V l n) (p : Fin l → Fin d × ℤ) :
    CatCenter D :=
  r ≫ P.powerCoef b l n p

/-- The coefficients of a product of natural sections. -/
theorem powerCoeff_succ {l : ℕ} {n : Fin (l + 1) → ℕ} (r : 𝟭 D ⟶ P.power V l (Fin.tail n))
    (s : 𝟭 D ⟶ P.obj V (n 0)) (p : Fin (l + 1) → Fin d × ℤ) :
    powerCoeff (n := n) b (r ≫ Functor.whiskerLeft (P.power V l (Fin.tail n)) s :) p =
      sectionCoeff b s (p 0) * powerCoeff b r (Fin.tail p) := by
  refine CatCenter.ext _ _ fun N => ?_
  change (r.app N ≫ s.app _) ≫ (P.coefAt b (n 0) (p 0)).app _ ≫ (P.powerCoef b l _ _).app N =
    (r.app N ≫ (P.powerCoef b l _ _).app N) ≫ (s ≫ P.coefAt b (n 0) (p 0)).app N
  rw [Category.assoc, Category.assoc]
  refine congrArg (r.app N ≫ ·) ?_
  rw [← Category.assoc]
  exact ((s ≫ P.coefAt b (n 0) (p 0)).naturality _).symm

/-- Products of natural sections. -/
theorem exists_power_section (l : ℕ) (n : Fin l → ℕ) (s : (a : Fin l) → (𝟭 D ⟶ P.obj V (n a))) :
    ∃ r : 𝟭 D ⟶ P.power V l n, ∀ p, powerCoeff b r p = ∏ a, sectionCoeff b (s a) (p a) := by
  induction l with
  | zero => exact ⟨𝟙 _, fun p => by rw [Fin.prod_univ_zero]; exact Category.id_comp _⟩
  | succ l ih =>
    obtain ⟨r, hr⟩ := ih (Fin.tail n) fun a => s a.succ
    refine ⟨r ≫ Functor.whiskerLeft (P.power V l (Fin.tail n)) (s 0), fun p => ?_⟩
    rw [Fin.prod_univ_succ]
    exact (powerCoeff_succ r (s 0) p).trans (congrArg (_ * ·) (hr (Fin.tail p)))

/-- A resolution of the identity between two maps. -/
theorem sum_comp_comp {ι : Type*} {F : Finset ι} {X Y Y' Z : D} {c : ι → (Y ⟶ Y')}
    {r : ι → (Y' ⟶ Y)} (h : ∑ p ∈ F, c p ≫ r p = 𝟙 Y) (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∑ p ∈ F, f ≫ (c p ≫ r p) ≫ g = f ≫ g := by
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, h, Category.id_comp]

/-- **On a chart the sections in several variables are a finite sum of copies of the identity**, by
products of natural sections with one coefficient outside `J`. -/
theorem exists_power_resolution (hJ : ∀ i m, (M : ℤ) ≤ m → m ∈ J i) (l : ℕ) (n : Fin l → ℕ)
    (h : ∀ a N, P.IsChartAt b J (n a) N) :
    ∃ (F : Finset (Fin l → Fin d × ℤ))
      (s : (Fin l → Fin d × ℤ) → (a : Fin l) → (𝟭 D ⟶ P.obj V (n a)))
      (r : (Fin l → Fin d × ℤ) → (𝟭 D ⟶ P.power V l n)),
      (∀ p ∈ F, ∀ a, IsDualSection b J (s p a) (p a)) ∧
      (∀ p q, powerCoeff b (r p) q = ∏ a, sectionCoeff b (s p a) (q a)) ∧
      ∀ N, ∑ p ∈ F, (P.powerCoef b l n p).app N ≫ (r p).app N = 𝟙 _ := by
  classical
  induction l with
  | zero =>
    refine ⟨{Fin.elim0}, fun _ a => a.elim0, fun _ => 𝟙 _, fun _ _ a => a.elim0, fun p q => ?_,
      fun N => ?_⟩
    · rw [Fin.prod_univ_zero]
      exact Category.id_comp _
    · rw [Finset.sum_singleton]
      exact Category.id_comp _
  | succ l ih =>
    obtain ⟨F', s', r', hs', hr', h'⟩ := ih (Fin.tail n) fun a => h a.succ
    obtain ⟨F₀, r₀, hr₀, h₀⟩ := exists_dual_sections hJ (h 0)
    let g (p : (Fin d × ℤ) × (Fin l → Fin d × ℤ)) : Fin (l + 1) → Fin d × ℤ :=
      Fin.cons (α := fun _ => Fin d × ℤ) p.1 p.2
    have hg : Function.Injective g := fun p q hpq =>
      Prod.ext (Fin.cons_injective2 hpq).1 (Fin.cons_injective2 hpq).2
    refine ⟨(F₀ ×ˢ F').image g, fun p => Fin.cons (r₀ (p 0)) (s' (Fin.tail p)),
      fun p => r' (Fin.tail p) ≫ Functor.whiskerLeft (P.power V l (Fin.tail n)) (r₀ (p 0)),
      fun p hp a => ?_, fun p q => ?_, fun N => ?_⟩
    · obtain ⟨⟨p₀, p'⟩, hp', rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp'
      exact Fin.cases (hr₀ _ h₁) (fun a => hs' _ h₂ a) a
    · rw [Fin.prod_univ_succ]
      exact (powerCoeff_succ _ _ q).trans (congrArg (_ * ·) (hr' _ (Fin.tail q)))
    · rw [Finset.sum_image hg.injOn, Finset.sum_product]
      refine (Finset.sum_congr rfl fun p₀ _ => ?_).trans (h₀ ((P.power V l (Fin.tail n)).obj N))
      have e (p') : (P.powerCoef b (l + 1) n (g (p₀, p'))).app N ≫
          (r' p' ≫ Functor.whiskerLeft (P.power V l (Fin.tail n)) (r₀ p₀)).app N =
          (P.coefAt b (n 0) p₀).app ((P.power V l (Fin.tail n)).obj N) ≫
            ((P.powerCoef b l (Fin.tail n) p').app N ≫ (r' p').app N) ≫ (r₀ p₀).app _ := by
        change ((P.coefAt b (n 0) p₀).app ((P.power V l (Fin.tail n)).obj N) ≫
          (P.powerCoef b l (Fin.tail n) p').app N) ≫ (r' p').app N ≫ (r₀ p₀).app _ = _
        simp only [Category.assoc]
      exact (Finset.sum_congr rfl fun p' _ => e p').trans (sum_comp_comp (h' N) _ _)

section Values

variable {R : Type*} [CommRing R] (κ : R →+* CatCenter D) (h : D ⥤ AddCommGrpCat.{w'}) [h.Additive]

/-- The values of an additive functor as a module over a ring over the centre. -/
@[reducible]
def valueModule (N : D) : Module R (h.obj N) where
  smul r m := h.map ((κ r).app N) m
  one_smul m := by
    change h.map ((κ 1).app N) m = m
    rw [map_one]
    exact congr($(h.map_id N) m)
  mul_smul r s m := by
    change h.map ((κ (r * s)).app N) m = h.map ((κ r).app N) (h.map ((κ s).app N) m)
    rw [map_mul, CatCenter.mul_app', h.map_comp]
    rfl
  smul_zero r := map_zero (h.map ((κ r).app N)).hom
  smul_add r := map_add (h.map ((κ r).app N)).hom
  add_smul r s m := by
    change h.map ((κ (r + s)).app N) m = h.map ((κ r).app N) m + h.map ((κ s).app N) m
    rw [map_add]
    exact congr($(h.map_add (f := (κ r).app N) (g := (κ s).app N)) m)
  zero_smul m := by
    change h.map ((κ 0).app N) m = 0
    rw [map_zero]
    exact congr($(h.map_zero N N) m)

variable (P b) in
/-- The coefficients over `R` of natural sections with poles of order at most `n`. -/
def naturalCoeffs (n : ℕ) : Submodule R (Fin d × ℤ → R) where
  carrier := {e | ∃ s : 𝟭 D ⟶ P.obj V n, ∀ q, κ (e q) = sectionCoeff b s q}
  add_mem' := by
    rintro e e' ⟨s, hs⟩ ⟨s', hs'⟩
    exact ⟨s + s', fun q => by
      rw [Pi.add_apply, map_add, hs, hs']
      exact (Preadditive.add_comp _ _ _ s s' _).symm⟩
  zero_mem' := ⟨0, fun q => by
    rw [Pi.zero_apply, map_zero]
    exact Limits.zero_comp.symm⟩
  smul_mem' := by
    rintro r e ⟨s, hs⟩
    refine ⟨(κ r : 𝟭 D ⟶ 𝟭 D) ≫ s, fun q => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, map_mul, hs]
    exact (Category.assoc (κ r : 𝟭 D ⟶ 𝟭 D) s _).symm

omit [Linear k D] in
/-- A resolution of the identity acts on the values of an additive functor. -/
theorem eq_sum_map {ι : Type*} {F : Finset ι} {X Y : D} {c : ι → (X ⟶ Y)} {r : ι → (Y ⟶ X)}
    (hr : ∑ p ∈ F, c p ≫ r p = 𝟙 X) (φ : h.obj X) :
    φ = ∑ p ∈ F, h.map (r p) (h.map (c p) φ) := by
  let g : (X ⟶ X) →+ h.obj X := AddMonoidHom.mk' (fun f => h.map f φ) fun f f' =>
    congr($(h.map_add (f := f) (g := f')) φ)
  have e : h.map (∑ p ∈ F, c p ≫ r p) φ = ∑ p ∈ F, h.map (c p ≫ r p) φ := map_sum g _ _
  rw [hr, h.map_id] at e
  refine Eq.trans e (Finset.sum_congr rfl fun p _ => ?_)
  rw [h.map_comp]
  rfl

variable (P b) in
/-- The coefficients of the elements of the values of sections. -/
def valueCoeffs (l : ℕ) (n : Fin l → ℕ) (N : D) :
    h.obj ((P.power V l n).obj N) →+ ((Fin l → Fin d × ℤ) → h.obj N) :=
  AddMonoidHom.pi fun q => (h.map ((P.powerCoef b l n q).app N)).hom

/-- **Elements of the values of sections are determined by their coefficients.** -/
theorem injective_valueCoeffs (hJ : ∀ i m, (M : ℤ) ≤ m → m ∈ J i) {l : ℕ} {n : Fin l → ℕ}
    (hn : ∀ a N, P.IsChartAt b J (n a) N) (N : D) :
    Function.Injective (P.valueCoeffs b h l n N) := by
  obtain ⟨F, s, r, -, -, hr⟩ := exists_power_resolution hJ l n hn
  intro φ φ' hφ
  rw [eq_sum_map h (hr N) φ, eq_sum_map h (hr N) φ']
  exact Finset.sum_congr rfl fun p _ => congrArg _ (congrFun hφ p)

/-- The coefficients of the value of a natural section. -/
theorem valueCoeffs_map {l : ℕ} {n : Fin l → ℕ} (r : 𝟭 D ⟶ P.power V l n) {N : D} (m : h.obj N)
    {e : (Fin l → Fin d × ℤ) → R} (he : ∀ q, κ (e q) = powerCoeff b r q) :
    P.valueCoeffs b h l n N (h.map (r.app N) m) = fun q => (valueModule κ h N).smul (e q) m := by
  refine funext fun q => ?_
  change h.map ((P.powerCoef b l n q).app N) (h.map (r.app N) m) = h.map ((κ (e q)).app N) m
  rw [he]
  exact congr($(h.map_comp (r.app N) ((P.powerCoef b l n q).app N)) m).symm

/-- **The coefficients of the values of sections** are spanned by products of coefficients of
natural sections: `R` contains the coefficients of the natural sections with one coefficient outside
`J`. -/
theorem range_valueCoeffs (hJ : ∀ i m, (M : ℤ) ≤ m → m ∈ J i) {l : ℕ} {n : Fin l → ℕ}
    (hn : ∀ a N, P.IsChartAt b J (n a) N)
    (hκ : ∀ a (s : 𝟭 D ⟶ P.obj V (n a)) p, IsDualSection b J s p → ∀ q,
      sectionCoeff b s q ∈ κ.range) (N : D) :
    letI := valueModule κ h N
    (P.valueCoeffs b h l n N).range =
      (tupleSpan (h.obj N) fun a => P.naturalCoeffs b κ (n a)).toAddSubgroup := by
  let _ := valueModule κ h N
  obtain ⟨F, s, r, hs, hr', hr⟩ := exists_power_resolution hJ l n hn
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨φ, rfl⟩
    rw [eq_sum_map h (hr N) φ, map_sum]
    refine sum_mem fun p hp => Submodule.subset_span ?_
    choose y hy using fun a => hκ a (s p a) (p a) (hs p hp a)
    refine ⟨y, fun a => ⟨s p a, hy a⟩, h.map ((P.powerCoef b l n p).app N) φ, ?_⟩
    exact valueCoeffs_map κ h (r p) _ fun q => by
      rw [map_prod, hr', Finset.prod_congr rfl fun a _ => hy a (q a)]
  · refine Submodule.span_induction (p := fun f _ => f ∈ (P.valueCoeffs b h l n N).range) ?_
      (zero_mem _) (fun _ _ _ _ => add_mem) ?_ hf
    · rintro _ ⟨e, he, m, rfl⟩
      choose s hs using he
      obtain ⟨r, hr⟩ := exists_power_section l n s
      exact ⟨_, valueCoeffs_map κ h r m fun q => by
        rw [map_prod, hr, Finset.prod_congr rfl fun a _ => hs a (q a)]⟩
    · rintro a _ _ ⟨φ, rfl⟩
      refine ⟨h.map ((κ a).app _) φ, funext fun q => ?_⟩
      change h.map ((P.powerCoef b l n q).app N) (h.map ((κ a).app _) φ) =
        h.map ((κ a).app N) (h.map ((P.powerCoef b l n q).app N) φ)
      have := (κ a).naturality ((P.powerCoef b l n q).app N)
      exact congr($(h.map_comp _ _) φ).symm.trans (congr($(congrArg h.map this) φ).symm.trans
        congr($(h.map_comp _ _) φ))

end Values

section Series

/-- A vector of series from its coordinates. -/
theorem pairing_sum_basis_tmul (v : Fin d → (CatCenter D)⸨X⸩) (j : Fin d) :
    pairing (CatCenter D)⸨X⸩ (b.coord j) (∑ i, b i ⊗ₜ v i) = v j := by
  classical
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_]
  · rw [pairing_tmul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, one_smul]
  · rw [pairing_tmul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hi.symm, zero_smul]

variable (hchart : ∀ n ≥ M, ∀ N, P.IsChartAt b J n N)
include hchart

/-- **The series of the sections with one coefficient outside `J`** do not depend on the bound for
the poles. -/
theorem exists_dual_series : ∃ χ : Fin d × ℤ → Fin d → (CatCenter D)⸨X⸩, ∀ n ≥ M,
    ∀ (s : 𝟭 D ⟶ P.obj V n) (p), IsDualSection b J s p → ∀ q,
      sectionCoeff b s q = (χ p q.1).coeff q.2 := by
  classical
  choose x hx hx' using fun p : Fin d × ℤ => exists_mem_sections_of_isChartAt hchart
    fun i => if p.1 = i then HahnSeries.single p.2 (1 : CatCenter D) else 0
  refine ⟨fun p i => pairing (CatCenter D)⸨X⸩ (b.coord i) (x p), fun n hn s p hs q => ?_⟩
  obtain ⟨y, hy⟩ := P.exists_isExpansion s
  have e : y - x p = 0 := eq_zero_of_isChartAt hchart (sub_mem ⟨n, s, hy⟩ (hx p)) fun i m hm => by
    rw [map_sub, HahnSeries.coeff_sub, hx' p i m hm, hy, sub_eq_zero]
    refine (hs.2 (i, m) hm).trans ?_
    obtain ⟨j, m'⟩ := p
    by_cases hi : j = i
    · subst hi
      rw [if_pos rfl]
      by_cases hm' : m = m'
      · subst hm'
        rw [Pi.single_eq_same, HahnSeries.coeff_single_same]
      · rw [HahnSeries.coeff_single_of_ne hm',
          Pi.single_eq_of_ne fun h => hm' (congrArg Prod.snd h)]
    · rw [if_neg hi, HahnSeries.coeff_zero,
        Pi.single_eq_of_ne fun h => hi (congrArg Prod.fst h).symm]
  exact (hy _ _).symm.trans (by rw [sub_eq_zero.1 e])

variable {R : Type*} [CommRing R] {κ : R →+* CatCenter D} (hκ : Function.Injective κ)
include hκ

/-- **The coefficients of natural sections over `R`** are those of the series over `R` that belong
to the system of sections and have poles of order at most `n`. -/
theorem mem_naturalCoeffs_iff (h1 : 1 ∈ P.functions) {n : ℕ} (hn : M ≤ n) {v : Fin d → R⸨X⸩} :
    (fun q : Fin d × ℤ => (v q.1).coeff q.2) ∈ P.naturalCoeffs b κ n ↔
      (fun i => (v i).map κ) ∈ (P.sectionSystem h1).columns b ∧
        ∀ i, ∀ m < (-n : ℤ), (v i).coeff m = 0 := by
  have hcol : (fun i => (v i).map κ) ∈ (P.sectionSystem h1).columns b ↔
      ∑ i, b i ⊗ₜ (v i).map κ ∈ P.sections V := by
    refine (congrArg (· ∈ P.sections V) ?_).to_iff
    rw [LinearMap.sum_apply]
    rfl
  have hv (i) (m) : (pairing (CatCenter D)⸨X⸩ (b.coord i) (∑ i, b i ⊗ₜ (v i).map κ)).coeff m =
      κ ((v i).coeff m) := by
    rw [pairing_sum_basis_tmul, HahnSeries.map_coeff]
  rw [hcol]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := P.exists_isExpansion s
    have e : ∑ i, b i ⊗ₜ (v i).map κ = x := by
      rw [← FDComod.sum_basis_tmul_coordTensor b x]
      exact Finset.sum_congr rfl fun i _ => congrArg (b i ⊗ₜ[k] ·)
        (HahnSeries.ext (funext fun m => (hs (i, m)).trans (hx _ _).symm))
    refine ⟨e ▸ ⟨n, s, hx⟩, fun i m hm => hκ ?_⟩
    rw [← hv, e, hx.coeff_eq_zero _ hm, map_zero]
  · rintro ⟨hx, h0⟩
    obtain ⟨s, hs⟩ := exists_coef_eq (hchart n hn) fun q => κ ((v q.1.1).coeff q.1.2)
    obtain ⟨y, hy⟩ := P.exists_isExpansion s
    have e : y - ∑ i, b i ⊗ₜ (v i).map κ = 0 :=
      eq_zero_of_isChartAt hchart (sub_mem ⟨n, s, hy⟩ hx) fun i m hm => by
        rw [map_sub, HahnSeries.coeff_sub, hv, sub_eq_zero]
        by_cases hmn : m < -n
        · rw [hy.coeff_eq_zero _ hmn, h0 i m hmn, map_zero]
        · exact (hy _ _).trans (hs ⟨(i, m), not_lt.1 hmn, hm⟩)
    exact ⟨s, fun q => (hv q.1 q.2).symm.trans (by rw [← sub_eq_zero.1 e]; exact hy _ _)⟩

end Series

end SatakeTheory.CoarseFunctor.PolarFunctors

end
