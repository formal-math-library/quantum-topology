import Canon.Lemmas.ClassicalLanglands.Koszul.Peel
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.TorsionQuotient
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceOperators

/-!
# Koszul complexes of modules with an Euler operator

Let `D` be an Euler operator, with weights `μ` such that `ζ ^ μ = 1`.  It is not integral on a
module over the differential operators if the elements are killed by products of `D - ν` with
`ζ ^ ν ≠ 1`.  If moreover they are killed by powers of a coordinate, then the Koszul complex of the
derivations is exact, also after a twist along this coordinate: an operator like `D` acts as zero on
its cohomology, but it is invertible on the module.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.eulerOperator`: Euler operators.
* `SatakeTheory.CoarseFunctor.IsNotIntegral`: modules on which an Euler operator is not integral.
* `SatakeTheory.CoarseFunctor.isExactAt_of_isNotIntegral`: the Koszul complexes.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace Koszul

variable {n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {f : Fin n → Module.End R M}

open CochainComplex

/-- The operators multiplied with partners act on the cohomology like constants. -/
theorem deriv_comp_contract_add {g : Module.End R M} {i : Fin n}
    (hg : ∀ j x, f j (g x) = g (f j x) + if j = i then x else 0) (a : Finset (Fin n) → M)
    (t : Finset (Fin n)) : deriv f (fun u => g (contract (R := R) i a u)) t +
      g (contract (R := R) i (deriv f a) t) = g (f i (a t)) + if i ∈ t then a t else 0 := by
  have h : deriv f (fun u => g (contract (R := R) i a u)) t =
      g (deriv f (contract (R := R) i a) t) + if i ∈ t then a t else 0 := by
    simp only [deriv_apply, hg, smul_add, Finset.sum_add_distrib, map_sum, map_zsmul, smul_ite,
      smul_zero, Finset.sum_ite_eq']
    split_ifs with hi
    · rw [contract_of_notMem (Finset.notMem_erase i t), Finset.insert_erase hi, smul_smul,
        koszulSign_mul_self, one_smul]
    · rfl
  rw [h, ← deriv_contract_add f i a t, map_add]
  abel

/-- **Extensions of exact Koszul complexes.** -/
theorem exists_deriv_eq_of_exact {M' M'' : Type*} [AddCommGroup M'] [AddCommGroup M'']
    [Module R M'] [Module R M''] {f' : Fin n → Module.End R M'} {f'' : Fin n → Module.End R M''}
    (hf : ∀ i j, Commute (f i) (f j)) {g : M' →ₗ[R] M} {p : M →ₗ[R] M''}
    (hg : Function.Injective g) (hgp : Function.Exact g p) (hp : Function.Surjective p)
    (h' : ∀ j, f j ∘ₗ g = g ∘ₗ f' j) (h'' : ∀ j, f'' j ∘ₗ p = p ∘ₗ f j)
    (H' : ∀ a, deriv f' a = 0 → ∃ b, deriv f' b = a)
    (H'' : ∀ a, deriv f'' a = 0 → ∃ b, deriv f'' b = a) {a : Finset (Fin n) → M}
    (ha : deriv f a = 0) : ∃ b, deriv f b = a := by
  have h₁ (b : Finset (Fin n) → M') : deriv f (g ∘ b) = g ∘ deriv f' b :=
    funext fun t => (map_deriv (fun j _ => h' j) b).symm
  have h₂ (b : Finset (Fin n) → M) : deriv f'' (p ∘ b) = p ∘ deriv f b :=
    funext fun t => (map_deriv (fun j _ => h'' j) b).symm
  obtain ⟨b, hb⟩ := H'' (p ∘ a) (by rw [h₂, ha]; exact funext fun _ => map_zero p)
  obtain ⟨b, rfl⟩ := hp.comp_left b
  obtain ⟨e, he⟩ : ∃ e, g ∘ e = a - deriv f b := by
    choose e he using fun t => (hgp ((a - deriv f b) t)).1 (by
      rw [Pi.sub_apply, map_sub, sub_eq_zero]
      exact (congrFun ((h₂ b).symm.trans hb) t).symm)
    exact ⟨e, funext he⟩
  obtain ⟨e, rfl⟩ := H' e (hg.comp_left (by
    have h₃ := h₁ e
    rw [he, map_sub, ha, deriv_deriv hf, sub_zero] at h₃
    exact h₃.symm.trans (funext fun _ => (map_zero g).symm)))
  exact ⟨b + g ∘ e, by rw [map_add, h₁, he, add_sub_cancel]⟩

end Koszul

namespace SatakeTheory.CoarseFunctor

section Bijective

variable {D M : Type*} [Ring D] [AddCommGroup M] [Module D M]

/-- Let `P` and `Q` commute, and let products of `P - ν` kill the elements of `M`.  Then `a P + Q`
is bijective if the `a ν + Q` are. -/
theorem bijective_smul_of_forall_exists_prod {P Q : D} (h : Commute P Q) {a : ℤ} {s : Set ℤ}
    (hP : ∀ x : M, ∃ t : List ℤ, (∀ ν ∈ t, ν ∈ s) ∧
      (t.map fun ν : ℤ => P - (ν : D)).prod • x = 0)
    (hQ : ∀ ν ∈ s, Function.Bijective fun x : M => (a * (ν : D) + Q) • x) :
    Function.Bijective fun x : M => (a * P + Q) • x := by
  suffices H : ∀ x : M, ((a * P + Q) • x = 0 → x = 0) ∧ ∃ z : M, (a * P + Q) • z = x from
    ⟨(injective_iff_map_eq_zero (DistribSMul.toAddMonoidHom M (a * P + Q))).2 fun x => (H x).1,
      fun x => (H x).2⟩
  intro x
  obtain ⟨t, ht, hx⟩ := hP x
  induction t generalizing x with
  | nil =>
    obtain rfl : x = 0 := by simpa using hx
    exact ⟨fun _ => rfl, 0, smul_zero _⟩
  | cons ν t ih =>
    obtain ⟨hν, ht⟩ := List.forall_mem_cons.1 ht
    have h₁ : Commute (a * P + Q) (P - ν) :=
      (((Int.cast_commute a P).mul_left (.refl P)).add_left h.symm).sub_right (Int.commute_cast _ ν)
    have h₂ : Commute (a * (ν : D) + Q) (P - ν) :=
      (((Int.cast_commute a _).mul_left (Int.cast_commute ν _)).add_left
        (h.symm.sub_right (Int.commute_cast _ ν)))
    have h₃ : Commute (a * (ν : D) + Q) (a * P + Q) :=
      ((Int.cast_commute a _).mul_left (Int.cast_commute ν _)).add_left
        (((Int.commute_cast Q a).mul_right h.symm).add_right (.refl Q))
    have h₄ (y : M) : (a * P + Q) • y = a • (P - ν) • y + (a * (ν : D) + Q) • y := by
      rw [← Int.cast_smul_eq_zsmul D, ← mul_smul, ← add_smul]
      congr 1
      noncomm_ring
    have hx' : (t.map fun ν : ℤ => P - (ν : D)).prod • (P - ν) • x = 0 := by
      rw [← mul_smul, (Commute.list_prod_left _ _ (List.forall_mem_map.2 fun ν' _ =>
        ((Commute.refl P).sub_left (Int.cast_commute ν' P)).sub_right
          (Int.commute_cast _ ν))).eq, ← List.prod_cons]
      exact hx
    obtain ⟨h₅, z, hz⟩ := ih _ ht hx'
    refine ⟨fun h₀ => ?_, ?_⟩
    · have h₆ : (P - ν) • x = 0 := h₅ (by rw [← mul_smul, h₁.eq, mul_smul, h₀, smul_zero])
      exact (hQ ν hν).1 (by simpa [h₆, h₀] using (h₄ x).symm)
    · obtain ⟨u, rfl⟩ := (hQ ν hν).2 x
      obtain ⟨w, rfl⟩ := (hQ ν hν).2 z
      refine ⟨u - a • w, ?_⟩
      have h₆ : (P - ν) • u = (a * P + Q) • w := (hQ ν hν).1 (by
        simp only [← mul_smul] at hz ⊢
        rw [h₂.eq, h₃.eq, hz])
      rw [smul_sub, h₄ u, h₆, smul_comm, add_sub_cancel_left]

end Bijective

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

/-- The Euler operator of weights of the coordinates. -/
def eulerOperator (c : CoordinateSystem k A (Fin n)) (μ : Fin n → ℤ) : differentialOperators k A :=
  ∑ l, μ l • (mulOperator (k := k) (c.coord l) * c.derivOperator l)

/-- **The Euler operator is not integral** on a module: the elements are killed by products of
`D - ν` with `ζ ^ ν ≠ 1`. -/
def IsNotIntegral (c : CoordinateSystem k A (Fin n)) (μ : Fin n → ℤ) (ζ : kˣ)
    (M : ModuleCat.{u} (differentialOperators k A)) : Prop :=
  ∀ x : M, ∃ s : List ℤ, (∀ ν ∈ s, ζ ^ ν ≠ 1) ∧
    (s.map fun ν : ℤ => eulerOperator c μ - (ν : differentialOperators k A)).prod • x = 0

/-- Extensions of modules on which the Euler operator is not integral. -/
theorem IsNotIntegral.of_exact {c : CoordinateSystem k A (Fin n)} {μ : Fin n → ℤ} {ζ : kˣ}
    {M M' M'' : ModuleCat.{u} (differentialOperators k A)} {f : M' →ₗ[differentialOperators k A] M}
    {g : M →ₗ[differentialOperators k A] M''} (h : Function.Exact f g)
    (h' : IsNotIntegral c μ ζ M') (h'' : IsNotIntegral c μ ζ M'') : IsNotIntegral c μ ζ M := by
  intro x
  obtain ⟨s, hs, hx⟩ := h'' (g x)
  obtain ⟨y, hy⟩ := (h _).1 ((map_smul g _ x).trans hx)
  obtain ⟨t, ht, hy'⟩ := h' y
  refine ⟨t ++ s, fun ν hν => (List.mem_append.1 hν).elim (ht ν) (hs ν), ?_⟩
  rw [List.map_append, List.prod_append, mul_smul, ← hy, ← map_smul, hy', map_zero]

variable {c : CoordinateSystem k A (Fin n)} {M : ModuleCat.{u} (differentialOperators k A)}

/-- The Euler operator of one coordinate is integral on elements killed by its powers. -/
theorem exists_prod_smul_eq_zero {i : Fin n} {m : ℕ} {x : M}
    (hx : mulOperator (k := k) (c.coord i ^ m) • x = 0) : ∃ t : List ℤ,
      (t.map fun b : ℤ => mulOperator (c.coord i) * c.derivOperator i -
        (b : differentialOperators k A)).prod • x = 0 := by
  induction m generalizing x with
  | zero => exact ⟨[], by simpa using hx⟩
  | succ m ih =>
    have h : mulOperator (c.coord i ^ m) * (mulOperator (c.coord i) * c.derivOperator i -
        ((-(m + 1) : ℤ) : differentialOperators k A)) =
          c.derivOperator i * mulOperator (c.coord i ^ (m + 1)) := by
      refine Subtype.ext (LinearMap.ext fun a => ?_)
      have h₀ (ν : ℤ) : ((ν : differentialOperators k A) : Module.End k A) a = ν • a :=
        congrArg (· a) (map_intCast (differentialOperators k A).val ν)
      change c.coord i ^ m * (c.coord i * c.deriv i a - ((_ : differentialOperators k A) :
        Module.End k A) a) = c.deriv i (c.coord i ^ (m + 1) * a)
      rw [h₀, Derivation.leibniz, Derivation.leibniz_pow, c.deriv_coord, if_pos rfl]
      simp only [zsmul_eq_mul, nsmul_eq_mul, smul_eq_mul, add_tsub_cancel_right]
      push_cast
      ring
    obtain ⟨t, ht⟩ := ih ((mul_smul _ _ x).symm.trans ((congrArg (· • x) h).trans
      ((mul_smul _ _ x).trans ((congrArg _ hx).trans (smul_zero _)))))
    refine ⟨t ++ [-(m + 1 : ℤ)], ?_⟩
    rw [List.map_append, List.prod_append, mul_smul, List.map_singleton, List.prod_singleton]
    exact ht

/-- The Euler operators of two coordinates commute. -/
theorem commute_coord_mul_derivOperator (c : CoordinateSystem k A (Fin n)) (i j : Fin n) :
    Commute (mulOperator (k := k) (c.coord i) * c.derivOperator i)
      (mulOperator (k := k) (c.coord j) * c.derivOperator j) := by
  refine Subtype.ext (LinearMap.ext fun a => ?_)
  change c.coord i * c.deriv i (c.coord j * c.deriv j a) =
    c.coord j * c.deriv j (c.coord i * c.deriv i a)
  rw [Derivation.leibniz, Derivation.leibniz, c.deriv_commute i j, c.deriv_coord, c.deriv_coord]
  obtain rfl | h := eq_or_ne i j
  · rfl
  · rw [if_neg h, if_neg h.symm]
    simp only [smul_eq_mul]
    ring

/-- The derivations and the coordinates, up to constants. -/
theorem sliceOperator_mul_coord (v : Fin n → k) (j l : Fin n) :
    sliceOperator c Set.univ v j * mulOperator (c.coord l) =
      mulOperator (c.coord l) * sliceOperator c Set.univ v j + if j = l then 1 else 0 := by
  rw [sliceOperator_of_mem (Set.mem_univ j)]
  refine Subtype.ext (LinearMap.ext fun a => ?_)
  have h : ((if j = l then 1 else 0 : differentialOperators k A) : Module.End k A) a =
      if j = l then a else 0 := by
    split_ifs <;> rfl
  change c.deriv j (c.coord l * a) - v j • (c.coord l * a) =
    c.coord l * (c.deriv j a - v j • a) + ((_ : differentialOperators k A) : Module.End k A) a
  rw [h, Derivation.leibniz, c.deriv_coord, mul_sub, mul_smul_comm]
  split_ifs
  · simp only [smul_eq_mul, mul_one]
    ring
  · simp only [smul_eq_mul, mul_zero]
    ring

variable {μ : Fin n → ℤ} {ζ : kˣ} {v : Fin n → k}

/-- **Modules supported on the zeros of one coordinate.** -/
theorem exists_deriv_sliceEnd_eq [CharZero k] {i : Fin n} (hζ : ∀ l, ζ ^ μ l = 1)
    (hv : ∀ l ≠ i, μ l = 0 ∨ v l = 0) (hM : IsNotIntegral c μ ζ M)
    (hx : ∀ x : M, ∃ m : ℕ, mulOperator (k := k) (c.coord i ^ m) • x = 0)
    {a : Finset (Fin n) → M} (ha : Koszul.deriv (sliceEnd c Set.univ v M) a = 0) :
    ∃ b, Koszul.deriv (sliceEnd c Set.univ v M) b = a := by
  let d := Koszul.deriv (sliceEnd c Set.univ v M)
  let T := mulOperator (k := k) (c.coord i) * c.derivOperator i
  let κ (t : Finset (Fin n)) : ℤ := ∑ l ∈ t.erase i, μ l
  let W (t : Finset (Fin n)) : differentialOperators k A :=
    (1 : ℤ) * eulerOperator c μ + ((-μ i : ℤ) * T + (κ t : ℤ))
  let h (b : Finset (Fin n) → M) : Finset (Fin n) → M := ∑ l ∈ Finset.univ.erase i,
    μ l • fun t => Module.toModuleEnd ℤ M (mulOperator (k := k) (c.coord l))
      (Koszul.contract (R := ℤ) l b t)
  have hζ' (l : Fin n) : (orderOf ζ : ℤ) ∣ μ l := orderOf_dvd_iff_zpow_eq_one.2 (hζ l)
  have hT : Commute (eulerOperator c μ) T := Commute.sum_left (R := differentialOperators k A) _ _ _
    fun l _ => (commute_coord_mul_derivOperator c l i).smul_left _
  have hW (t : Finset (Fin n)) : Function.Bijective fun x : M => W t • x := by
    refine bijective_smul_of_forall_exists_prod (s := {ν | ζ ^ ν ≠ 1})
      (((Int.commute_cast _ _).mul_right hT).add_right (Int.commute_cast _ _)) hM fun ν hν => ?_
    have h₁ := bijective_smul_of_forall_exists_prod (M := M) (P := T) (a := -μ i) (s := Set.univ)
      (Int.commute_cast T (ν + κ t)) (fun x => by
        obtain ⟨m, hm⟩ := hx x
        exact (exists_prod_smul_eq_zero hm).imp fun s hs => ⟨fun _ _ => trivial, hs⟩) fun b _ => by
        have h₂ : -μ i * b + (ν + κ t) ≠ 0 := fun h₂ => hν (orderOf_dvd_iff_zpow_eq_one.1 (by
          rw [show ν = μ i * b - κ t by linarith]
          exact dvd_sub (Dvd.dvd.mul_right (hζ' i) b) (Finset.dvd_sum fun l _ => hζ' l)))
        have h₃ := ((IsUnit.mk0 _ (Int.cast_ne_zero.2 h₂)).map
          (algebraMap k (differentialOperators k A))).smul_bijective (β := M)
        rwa [map_intCast, Int.cast_add, Int.cast_mul] at h₃
    have h₂ : ((1 : ℤ) : differentialOperators k A) * ν + ((-μ i : ℤ) * T + (κ t : ℤ)) =
        (-μ i : ℤ) * T + (ν + κ t : ℤ) := by
      push_cast
      rw [one_mul]
      abel
    rwa [← h₂] at h₁
  have hd (b : Finset (Fin n) → M) (t : Finset (Fin n)) : d (h b) t + h (d b) t = W t • b t := by
    have h₁ (l : Fin n) := Koszul.deriv_comp_contract_add (f := sliceEnd c Set.univ v M)
      (g := Module.toModuleEnd ℤ M (mulOperator (k := k) (c.coord l))) (i := l) (fun j x => by
        refine (mul_smul _ _ x).symm.trans ((congrArg (· • x)
          (sliceOperator_mul_coord v j l)).trans ?_)
        rw [add_smul, mul_smul, ite_smul, one_smul, zero_smul]
        rfl) b t
    have h₂ : d (h b) t + h (d b) t = ∑ l ∈ Finset.univ.erase i,
        (μ l • (mulOperator (k := k) (c.coord l) * c.derivOperator l) • b t +
          if l ∈ t then μ l • b t else 0) := by
      simp only [h, d, map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply,
        ← Finset.sum_add_distrib, ← smul_add, h₁]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [smul_add, smul_ite, smul_zero]
      obtain h₀ | h₀ := hv l (Finset.ne_of_mem_erase hl)
      · simp only [h₀, zero_smul]
      · refine congrArg (μ l • · + _) ?_
        have h₃ : sliceOperator c Set.univ v l = c.derivOperator l := by
          rw [sliceOperator_of_mem (Set.mem_univ l), h₀, map_zero]
          exact sub_zero (c.derivOperator l)
        exact (congrArg (fun P => mulOperator (k := k) (c.coord l) • P • b t) h₃).trans
          (mul_smul _ _ _).symm
    rw [h₂, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.erase_inter, Finset.univ_inter,
      Finset.sum_erase_eq_sub (Finset.mem_univ i), ← Finset.sum_smul]
    have h₃ (m : ℤ) (P : differentialOperators k A) (x : M) : (m • P) • x = m • P • x :=
      (congrArg (· • x) (zsmul_eq_mul P m)).trans
        ((mul_smul _ P x).trans (Int.cast_smul_eq_zsmul _ m _))
    simp only [W, T, κ, eulerOperator, Int.cast_one, one_smul, add_smul, Finset.sum_smul,
      Int.cast_neg, neg_smul, mul_smul, Int.cast_smul_eq_zsmul, h₃]
    abel
  have h₀ : h 0 = 0 := funext fun t => by simp [h]
  have hdd (b : Finset (Fin n) → M) : d (d b) = 0 :=
    Koszul.deriv_deriv (fun i j => (commute_sliceOperator _ v i j).map (Module.toModuleEnd ℤ M)) b
  obtain ⟨b, rfl⟩ := (Function.Bijective.piMap hW).2 a
  have hb : Pi.map (fun t (x : M) => W t • x) b = d (h b) + h (d b) := funext fun t => (hd b t).symm
  have hb' : d b = 0 := (Function.Bijective.piMap hW).1 (funext fun t => by
    have h₁ := congrFun ha t
    rw [hb, map_add, hdd, zero_add] at h₁
    exact (hd (d b) t).symm.trans ((congrArg₂ (· + ·) h₁ (by rw [hdd, h₀]; rfl)).trans
      ((add_zero _).trans (smul_zero _).symm)))
  exact ⟨h b, by rw [hb, hb', h₀, add_zero]⟩

/-- **The Koszul complexes of modules with an Euler operator** are exact. -/
theorem isExactAt_of_isNotIntegral [CharZero k] [Algebra.Smooth k A] {r : ℕ} {ι : Fin r → Fin n}
    {μ : Fin r → Fin n → ℤ} (hζ : ∀ i l, ζ ^ μ i l = 1) (hμ : ∀ i j, i ≠ j → μ i (ι j) = 0)
    (hv : ∀ l ∉ Set.range ι, v l = 0) (hM : ∀ i, IsNotIntegral c (μ i) ζ M)
    (hx : ∀ x : M, ∃ m : ℕ, mulOperator (k := k) (∏ i, c.coord (ι i)) ^ m • x = 0) (p : ℕ) :
    Koszul.IsExactAt (sliceEnd c Set.univ v M) Finset.univ p := by
  suffices H : ∀ (s : Finset (Fin r)) (M : ModuleCat.{u} (differentialOperators k A)),
      (∀ i, IsNotIntegral c (μ i) ζ M) →
      (∀ x : M, ∃ m : ℕ, mulOperator (k := k) (∏ i ∈ s, c.coord (ι i)) ^ m • x = 0) →
      ∀ a, Koszul.deriv (sliceEnd c Set.univ v M) a = 0 →
        ∃ b, Koszul.deriv (sliceEnd c Set.univ v M) b = a from
    fun a _ ha => (H .univ M hM hx a (funext fun t => ha t t.subset_univ)).imp
      fun b hb t _ => congrFun hb t
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M _ hx a _
    refine ⟨0, (map_zero _).trans (funext fun t => ?_)⟩
    obtain ⟨m, hm⟩ := hx (a t)
    simpa using hm.symm
  | insert i s hi ih =>
    intro M hM hx a ha
    let N := SatakeTheory.MainEquivalence.torsionPart {c.coord (ι i)} M
    refine Koszul.exists_deriv_eq_of_exact (f' := sliceEnd c Set.univ v (.of _ N))
      (f'' := sliceEnd c Set.univ v (.of _ (M ⧸ N))) (g := N.subtype.toAddMonoidHom.toIntLinearMap)
      (p := N.mkQ.toAddMonoidHom.toIntLinearMap)
      (fun i j => (commute_sliceOperator _ v i j).map (Module.toModuleEnd ℤ M)) N.injective_subtype
      (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective (fun j => LinearMap.ext fun x => rfl)
      (fun j => LinearMap.ext fun x => rfl)
      (fun a ha => exists_deriv_sliceEnd_eq (i := ι i) (hζ i) (fun l hl => ?_)
        (.of_exact ((LinearMap.exact_zero_iff_injective M _).2 N.injective_subtype) (hM i) (hM i))
        (fun x => (x.2 _ (Finset.mem_singleton_self _)).imp fun q hq => Subtype.ext hq) ha)
      (ih (.of _ (M ⧸ N)) (fun i => .of_exact ((LinearMap.exact_zero_iff_surjective M _).2
        N.mkQ_surjective) (hM i) (hM i)) fun x => ?_) ha
    · by_cases h : l ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := h
        exact .inl (hμ i j fun h => hl (congrArg ι h.symm))
      · exact .inr (hv l h)
    · obtain ⟨x, rfl⟩ := N.mkQ_surjective x
      refine (hx x).imp fun m hm => (Submodule.Quotient.mk_eq_zero N).2 fun f hf => ⟨m, ?_⟩
      obtain rfl := Finset.mem_singleton.1 hf
      rw [Finset.prod_insert hi, ← map_pow, mul_pow, map_mul, mul_smul] at hm
      rwa [← map_pow]

end SatakeTheory.CoarseFunctor

end
