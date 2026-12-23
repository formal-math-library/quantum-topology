import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartRing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TrivialColour

/-!
# Charts for functors of sections with poles at a point

On a chart the sections of a bundle with poles of bounded order at a point correspond to some of
the coefficients of their expansions.  Then natural sections have arbitrary coefficients of this
kind, and these determine them.  If the trivial bundle has a chart given by the gaps of the curve,
its natural sections are the functions on the punctured curve with coefficients in the centre, and
the expansions of natural sections form a system of sections.

## Main definitions

* `SatakeTheory.CoarseFunctor.PolarFunctors.IsChartAt`: the chart condition at an object.
* `SatakeTheory.CoarseFunctor.PolarFunctors.sectionSystem`: the system of natural sections.

## Main results

* `SatakeTheory.CoarseFunctor.PolarFunctors.exists_mem_sections_of_isChartAt`: all classes of series.
* `SatakeTheory.CoarseFunctor.PolarFunctors.functions_eq_span`: the natural functions.
-/

attribute [local instance 2000] HahnSeries.instAlgebra

universe w v u

open CategoryTheory LaurentSeries MonoidalCategory
open scoped TensorProduct IsMulCommutative

noncomputable section

namespace SatakeTheory.CoarseFunctor.PolarFunctors

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {D : Type v} [Category.{w} D]
  [Preadditive D] [Linear k D] {P : PolarFunctors k H D}

variable (P) in
/-- **The chart condition at an object**: sections with poles of order at most `n` correspond to
their coefficients with exponents outside `J`. -/
def IsChartAt {d : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin d) k V) (J : Fin d → Set ℤ)
    (n : ℕ) (N : D) : Prop :=
  ∀ Y : D, Function.Bijective fun (f : Y ⟶ (P.obj V n).obj N)
    (p : {p : Fin d × ℤ // -n ≤ p.2 ∧ p.2 ∉ J p.1}) =>
      f ≫ (P.coef V n p.1.2 (b.coord p.1.1)).app N

section Chart

variable {d : ℕ} {V : FDComod.{u, u} k H} {b : Module.Basis (Fin d) k V} {J : Fin d → Set ℤ}
  {n : ℕ}

/-- On a chart natural sections have arbitrary coefficients outside `J`. -/
theorem exists_coef_eq (h : ∀ N, P.IsChartAt b J n N)
    (c : {p : Fin d × ℤ // -n ≤ p.2 ∧ p.2 ∉ J p.1} → CatCenter D) :
    ∃ s : 𝟭 D ⟶ P.obj V n, ∀ p, s ≫ P.coef V n p.1.2 (b.coord p.1.1) = (c p : 𝟭 D ⟶ 𝟭 D) := by
  choose s hs using fun N : D => (h N N).2 fun p => (c p).app N
  have hs' (N p) : s N ≫ (P.coef V n p.1.2 (b.coord p.1.1)).app N = (c p).app N := congrFun (hs N) p
  refine ⟨⟨s, fun N N' g => (h _ _).1 (funext fun p => ?_)⟩, fun p => NatTrans.ext (funext fun N =>
    hs' N p)⟩
  change (g ≫ s N') ≫ _ = (s N ≫ (P.obj V n).map g) ≫ _
  rw [Category.assoc, hs', Category.assoc, NatTrans.naturality, ← Category.assoc, hs']
  exact CatCenter.naturality (c p) g

variable {M : ℕ} (h : ∀ n ≥ M, ∀ N, P.IsChartAt b J n N)
include h

/-- **All classes modulo the series with exponents in `J`** are those of sections. -/
theorem exists_mem_sections_of_isChartAt (w : Fin d → (CatCenter D)⸨X⸩) :
    ∃ x ∈ P.sections V, ∀ i, ∀ m ∉ J i,
      (pairing (CatCenter D)⸨X⸩ (b.coord i) x).coeff m = (w i).coeff m := by
  let n := M + ∑ i, (-(w i).order).toNat
  have hw (i) (m : ℤ) (hm : m < -n) : (w i).coeff m = 0 := by
    refine HahnSeries.coeff_eq_zero_of_lt_order ?_
    have := Finset.single_le_sum (f := fun i => (-(w i).order).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  obtain ⟨s, hs⟩ := exists_coef_eq (h n (Nat.le_add_right _ _)) fun p => (w p.1.1).coeff p.1.2
  obtain ⟨x, hx⟩ := P.exists_isExpansion s
  refine ⟨x, ⟨n, s, hx⟩, fun i m hm => ?_⟩
  by_cases hmn : m < -n
  · rw [hx.coeff_eq_zero _ hmn, hw i m hmn]
  · exact (hx _ _).trans (hs ⟨(i, m), not_lt.1 hmn, hm⟩)

/-- **Sections are determined** modulo the series with exponents in `J`. -/
theorem eq_zero_of_isChartAt {x : V ⊗[k] (CatCenter D)⸨X⸩} (hx : x ∈ P.sections V)
    (h0 : ∀ i, ∀ m ∉ J i, (pairing (CatCenter D)⸨X⸩ (b.coord i) x).coeff m = 0) : x = 0 := by
  obtain ⟨n, s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hs.exists_incl (n.le_add_left M)
  have ht' : t = 0 := NatTrans.ext (funext fun N => (h _ (Nat.le_add_right _ _) _ _).1
    (funext fun p => (NatTrans.congr_app ((ht _ _).symm.trans (h0 p.1.1 p.1.2 p.2.2)) N).trans
      Limits.zero_comp.symm))
  exact ht.unique fun ξ i => by rw [ht', map_zero, HahnSeries.coeff_zero, Limits.zero_comp]

end Chart

section Functions

variable {A : Set k⸨X⸩} {J : Set ℤ} {M : ℕ}

/-- The basis of the trivial representation. -/
abbrev unitBasis (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] :
    Module.Basis (Fin 1) k (𝟙_ (FDComod.{u, u} k H) : FDComod.{u, u} k H) :=
  Module.Basis.singleton (Fin 1) k

/-- The coordinate of a function. -/
theorem pairing_unitBasis (z : (CatCenter D)⸨X⸩) :
    pairing (CatCenter D)⸨X⸩ ((unitBasis k H).coord 0) ((1 : k) ⊗ₜ z) = z :=
  (congrArg (· • z) (Module.Basis.singleton_repr (Fin 1) k 1 0)).trans (one_smul k z)

/-- A vector with one coordinate. -/
theorem eq_one_tmul (x : (𝟙_ (FDComod.{u, u} k H) : FDComod.{u, u} k H) ⊗[k] (CatCenter D)⸨X⸩) :
    x = (1 : k) ⊗ₜ pairing (CatCenter D)⸨X⸩ ((unitBasis k H).coord 0) x := by
  conv_lhs => rw [← FDComod.sum_basis_tmul_coordTensor (unitBasis k H) x, Fin.sum_univ_one]
  exact congrArg (· ⊗ₜ[k] _) (Module.Basis.singleton_apply (Fin 1) k 0)

variable (P) in
/-- The natural sections of the trivial bundle, as a module over the centre. -/
def functions : Submodule (CatCenter D) (CatCenter D)⸨X⸩ where
  carrier := {z | (1 : k) ⊗ₜ z ∈ P.sections (𝟙_ (FDComod.{u, u} k H))}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, TensorProduct.tmul_add]
    exact add_mem hx hy
  zero_mem' := by
    rw [Set.mem_ofPred_eq, TensorProduct.tmul_zero]
    exact zero_mem _
  smul_mem' r x hx := by
    rw [← HahnSeries.C_mul_eq_smul]
    exact mulLeft_C_mem_sections r hx

/-- The coordinate of a section of the trivial bundle is a function. -/
theorem pairing_mem_functions {x : (𝟙_ (FDComod.{u, u} k H) : FDComod.{u, u} k H) ⊗[k]
    (CatCenter D)⸨X⸩} (hx : x ∈ P.sections (𝟙_ (FDComod.{u, u} k H))) :
    pairing (CatCenter D)⸨X⸩ ((unitBasis k H).coord 0) x ∈ P.functions := by
  rw [eq_one_tmul x] at hx
  exact hx

/-- Products of functions are functions. -/
theorem mul_mem_functions {x y : (CatCenter D)⸨X⸩} (hx : x ∈ P.functions) (hy : y ∈ P.functions) :
    x * y ∈ P.functions := by
  obtain ⟨n, s, hs⟩ := hx
  obtain ⟨m, t, ht⟩ := hy
  obtain ⟨r, hr⟩ := hs.exists_mul ht
  obtain ⟨r', hr'⟩ := hr.exists_map (λ_ (𝟙_ (FDComod.{u, u} k H))).hom
  refine ⟨n + m, r', ?_⟩
  convert hr' using 1
  exact (congrArg (· ⊗ₜ[k] (x * y)) (one_smul k (1 : k))).symm

/-- On a chart for the trivial bundle functions are determined modulo the series with exponents in
`J`. -/
theorem eq_zero_of_mem_functions (h : ∀ n ≥ M, ∀ N, P.IsChartAt (unitBasis k H) (fun _ => J) n N)
    {z : (CatCenter D)⸨X⸩} (hz : z ∈ P.functions) (h0 : ∀ m ∉ J, z.coeff m = 0) : z = 0 := by
  have := eq_zero_of_isChartAt h hz fun i m hm => by
    rw [Subsingleton.elim i 0, pairing_unitBasis, h0 m hm]
  rw [← pairing_unitBasis (k := k) (H := H) z, this, map_zero]

/-- Functions on the punctured curve that act on the sections keep the natural functions. -/
theorem map_mul_mem_functions {f : k⸨X⸩} {e : ℕ} (he : ∀ i < (-e : ℤ), f.coeff i = 0)
    (hf : P.HasOperator (fun i j => f.coeff (i - j)) e) {z : (CatCenter D)⸨X⸩}
    (hz : z ∈ P.functions) : f.map (algebraMap k (CatCenter D)) * z ∈ P.functions := by
  refine hf.lTensor_mem_sections (f := LinearMap.mulLeft k (f.map (algebraMap k (CatCenter D))))
    (fun n x hx i => ?_) hz
  rw [LinearMap.mulLeft_apply, mul_comm, coeff_mul_of_bounds hx (b := -e) fun j hj => by
    rw [HahnSeries.map_coeff, he j hj, map_zero], sub_neg_eq_add]
  exact Finset.sum_congr rfl fun j _ => by
    rw [HahnSeries.map_coeff, Algebra.smul_def, mul_comm]

/-- **The natural functions are those of the curve**, with coefficients in the centre: `A` are the
expansions of the functions on the punctured curve, with a complement spanned by powers of the
coordinate. -/
theorem functions_eq_span (hJ : ∀ m, (M : ℤ) ≤ m → m ∈ J) (hJ' : ∀ m ∈ J, -(M : ℤ) ≤ m)
    (hgap : ∀ w : k⸨X⸩, ∃ f ∈ A, ∀ m ∉ J, f.coeff m = w.coeff m)
    (hres : ∀ b ∈ A, ∀ f ∈ A, (b * derivative k f).coeff (-1) = 0)
    (hdual : ∀ l : k⸨X⸩, (∀ m ∉ J, l.coeff m = 0) →
      (∀ b ∈ A, ∀ f ∈ A, (l * (b * derivative k f)).coeff (-1) = 0) → l = 0)
    (hchart : ∀ n ≥ M, ∀ N, P.IsChartAt (unitBasis k H) (fun _ => J) n N)
    (hop : ∀ f ∈ A, ∃ e : ℕ, (∀ i < (-e : ℤ), f.coeff i = 0) ∧
      P.HasOperator (fun i j => f.coeff (i - j)) e) :
    1 ∈ P.functions ∧ P.functions =
      Submodule.span (CatCenter D) ((fun f => f.map (algebraMap k (CatCenter D))) '' A) := by
  classical
  have hA (f) (hf : f ∈ A) (z) (hz : z ∈ P.functions) :
      f.map (algebraMap k (CatCenter D)) * z ∈ P.functions := by
    obtain ⟨e, he, hP⟩ := hop f hf
    exact map_mul_mem_functions he hP hz
  have h1 : 1 ∈ P.functions := by
    refine one_mem_of_mul_mem hJ hJ' hres hdual (fun w => ?_)
      (fun v hv h => eq_zero_of_mem_functions hchart hv h)
      (fun v hv w hw => mul_mem_functions hv hw) hA
    obtain ⟨x, hx, h⟩ := exists_mem_sections_of_isChartAt hchart fun _ => w
    exact ⟨_, pairing_mem_functions hx, h 0⟩
  refine ⟨h1, le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)⟩
  · choose g hgA hg using hgap
    let F := (Finset.Icc v.order M).filter (· ∉ J)
    let u := ∑ m ∈ F, v.coeff m • (g (HahnSeries.single m 1)).map (algebraMap k (CatCenter D))
    have hu : u ∈ Submodule.span (CatCenter D)
        ((fun f => f.map (algebraMap k (CatCenter D))) '' A) :=
      sum_mem fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hgA _, rfl⟩)
    have huv (m) (hm : m ∉ J) : (v - u).coeff m = 0 := by
      have h (m') : (v.coeff m' • (g (HahnSeries.single m' 1)).map
          (algebraMap k (CatCenter D))).coeff m = if m = m' then v.coeff m' else 0 := by
        rw [HahnSeries.coeff_smul, HahnSeries.map_coeff, hg _ _ hm, HahnSeries.coeff_single]
        split_ifs <;> simp
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_congr rfl fun m' _ => h m',
        Finset.sum_ite_eq, sub_eq_zero]
      split_ifs with hF
      · rfl
      · refine HahnSeries.coeff_eq_zero_of_lt_order (not_le.1 fun h' => hF ?_)
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h', (not_le.1 fun h => hm (hJ m h)).le⟩, hm⟩
    have hu' : u ∈ P.functions := sum_mem fun m _ => P.functions.smul_mem _ <| by
      have := hA _ (hgA (HahnSeries.single m 1)) 1 h1
      rwa [mul_one] at this
    rwa [sub_eq_zero.1 (eq_zero_of_mem_functions hchart (sub_mem hv hu') huv)]
  · rintro _ ⟨f, hf, rfl⟩
    have := hA f hf 1 h1
    rwa [mul_one] at this

variable (P) in
/-- **The system of natural sections**, if the constant function `1` is one of them. -/
def sectionSystem (h : 1 ∈ P.functions) : SectionSystem k H (CatCenter D)⸨X⸩ where
  sections := P.sections
  map_mem f := by
    rintro _ ⟨n, s, hs⟩
    exact ⟨n, hs.exists_map f⟩
  mul_mem := by
    rintro V W _ _ ⟨n, s, hs⟩ ⟨m, t, ht⟩
    exact ⟨n + m, hs.exists_mul ht⟩
  one_mem := h

end Functions

end SatakeTheory.CoarseFunctor.PolarFunctors

end
