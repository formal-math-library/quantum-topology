/-
The De Concini–Kac form is free over the Laurent polynomials.
-/
import Canon.Lemmas.LinearAlgebra.FreeOfSeparatingDual
import Canon.Lemmas.QuantumGroup.DCK.Form
import Canon.Lemmas.QuantumGroup.DCK.IntegralCartan
import Canon.Lemmas.QuantumGroup.IntegralFormBaseChange
import Canon.Lemmas.Tame.Laurent
import Canon.QuantumGroup.DeConciniKacFormAlgebra
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The De Concini–Kac form `U_A` is free over `A = k[v, v⁻¹]`

For every Cartan datum with finitely many simple roots and every field, the form `U_A` of the root
lattice is a free `A`-module (`Uq.free_deConciniKacFormAlgebra`).

Every element of `U_A` is an `A`-combination of products `y h z` of a word `y` in the `F_i`, a
Cartan element `h` whose values at all weights are Laurent polynomials and a word `z` in the
`E_i` (`Uq.formSpan`, `Uq.mem_formSpan_of_mem_deConciniKacForm`).  So a functional that is
homogeneous on `U⁻` and on `U⁺` and evaluates the middle factor at a weight has, after one scalar,
values in `A` on `U_A`; these functionals separate, and `U_A` is countably generated.

* `Uq.free_deConciniKacForm`, `Uq.free_deConciniKacFormAlgebra`.
-/

noncomputable section

open Algebra AddMonoidAlgebra

open scoped TensorProduct

namespace QuantumGroup

/-- The Laurent polynomials inside the rational functions form a principal ideal ring. -/
theorem isPrincipalIdealRing_laurentSubalgebra (k : Type*) [Field k] :
    IsPrincipalIdealRing (laurentSubalgebra k k) := by
  have := Skein.isPrincipalIdealRing_laurentPolynomial k
  exact IsPrincipalIdealRing.of_surjective
    (laurentEquivAdjoin (genericParameter k) RatFunc.transcendental_X).toRingEquiv.toRingHom
    (laurentEquivAdjoin (genericParameter k) RatFunc.transcendental_X).surjective

/-- Finitely many rational functions have a common nonzero denominator among the Laurent
polynomials. -/
theorem exists_common_mul_mem_laurentSubalgebra {k : Type*} [Field k] {s : Set (RatFunc k)}
    (hs : s.Finite) :
    ∃ c ∈ laurentSubalgebra k k, c ≠ 0 ∧ ∀ x ∈ s, c * x ∈ laurentSubalgebra k k := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | @insert a t _ _ ih =>
    obtain ⟨c, hc, hc0, h⟩ := ih
    obtain ⟨d, hd0, e, he⟩ := exists_mul_mem_laurentSubalgebra k k a
    refine ⟨(d : RatFunc k) * c, mul_mem d.2 hc, mul_ne_zero hd0 hc0, ?_⟩
    rintro x (rfl | hx)
    · rw [mul_right_comm]
      exact mul_mem (he ▸ e.2) hc
    · rw [mul_assoc]
      exact mul_mem d.2 (h x hx)

/-- Products of separating families of functionals separate the tensor product. -/
theorem eq_zero_of_forall_mul_map_eq_zero {L V W : Type*} [Field L] [AddCommGroup V] [Module L V]
    [AddCommGroup W] [Module L W] {G : Set (V →ₗ[L] L)} {H : Set (W →ₗ[L] L)}
    (hG : ∀ v, (∀ g ∈ G, g v = 0) → v = 0) (hH : ∀ w, (∀ h ∈ H, h w = 0) → w = 0)
    {t : V ⊗[L] W}
    (ht : ∀ g ∈ G, ∀ h ∈ H, LinearMap.mul' L L (TensorProduct.map g h t) = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace L V
  have hE : ∀ g : V →ₗ[L] L, ∀ h : W →ₗ[L] L, LinearMap.mul' L L (TensorProduct.map g h t) =
      g ((TensorProduct.equivFinsuppOfBasisLeft b t).sum fun i w => h w • b i) := by
    intro g h
    obtain ⟨e, rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft b).symm.surjective t
    rw [LinearEquiv.apply_symm_apply]
    simp [Finsupp.sum, map_sum, mul_comm]
  have h1 : ∀ h ∈ H, ∀ i, h (TensorProduct.equivFinsuppOfBasisLeft b t i) = 0 := by
    intro h hh i
    have hv := hG ((TensorProduct.equivFinsuppOfBasisLeft b t).sum fun i w => h w • b i)
      fun g hg => (hE g h).symm.trans (ht g hg h hh)
    have hrepr := DFunLike.congr_fun (congrArg b.repr hv) i
    by_cases h0 : TensorProduct.equivFinsuppOfBasisLeft b t i = 0
    · rw [h0, map_zero]
    · simpa [map_finsuppSum, Finsupp.single_apply, Finsupp.sum, h0] using hrepr
  refine (TensorProduct.equivFinsuppOfBasisLeft b).map_eq_zero_iff.mp
    (Finsupp.ext fun i => hH _ fun h hh => h1 h hh i)

namespace Uq

universe u

variable {I : Type u} (k : Type*) [Field k] (C : CartanDatum I)

/-- The product of the `F_i` along a word. -/
def wordF (l : List I) : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) :=
  (l.map (F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))).prod

/-- The product of the `E_i` along a word. -/
def wordE (l : List I) : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) :=
  (l.map (E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))).prod

/-- The `A`-span of the products of a word in the `F_i`, a Laurent valued Cartan element and a
word in the `E_i`. -/
def formSpan : Submodule (laurentSubalgebra k k)
    (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) :=
  Submodule.span _ {x | ∃ (l : List I) (c : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)) (l' : List I),
    IsLaurentValued k C c ∧ x = wordF k C l * cartanAlgMap k C c * wordE k C l'}

variable {k C}

/-- A product of the three kinds lies in the span. -/
theorem mem_formSpan (l : List I) {c : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)}
    (hc : IsLaurentValued k C c) (l' : List I) :
    wordF k C l * cartanAlgMap k C c * wordE k C l' ∈ formSpan k C :=
  Submodule.subset_span ⟨l, c, l', hc, rfl⟩

/-- Left multiplication by an element that maps the products into the span preserves it. -/
theorem mul_mem_formSpan_of_forall
    {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : ∀ l c l', IsLaurentValued k C c →
      x * (wordF k C l * cartanAlgMap k C c * wordE k C l') ∈ formSpan k C)
    {w : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hw : w ∈ formSpan k C) : x * w ∈ formSpan k C := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, c, l', hc, rfl⟩ := hy
    exact hx l c l' hc
  | zero => simp [zero_mem]
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hb

/-- The span is stable under the `F_i`. -/
theorem F_mul_mem_formSpan (i : I)
    {w : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hw : w ∈ formSpan k C) :
    F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i * w ∈ formSpan k C := by
  refine mul_mem_formSpan_of_forall (fun l c l' hc => ?_) hw
  have h := mem_formSpan (i :: l) hc l'
  rwa [wordF, List.map_cons, List.prod_cons, mul_assoc, mul_assoc, ← mul_assoc _ (cartanAlgMap k C c),
    ← wordF] at h

/-- A Laurent valued Cartan element passes a word in the `F_i` to another one. -/
theorem exists_cartanAlgMap_mul_wordF {c : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)}
    (hc : IsLaurentValued k C c) (l : List I) :
    ∃ c', IsLaurentValued k C c' ∧
      cartanAlgMap k C c * wordF k C l = wordF k C l * cartanAlgMap k C c' := by
  induction l generalizing c with
  | nil => exact ⟨c, hc, by simp [wordF]⟩
  | cons i l ih =>
    obtain ⟨c', hc', he⟩ := ih (hc.twist fun j => -C.cartan j i)
    refine ⟨c', hc', ?_⟩
    have e : wordF k C (i :: l) =
        F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i * wordF k C l := by
      rw [wordF, List.map_cons, List.prod_cons, ← wordF]
    rw [e, ← mul_assoc, cartanAlgMap_mul_F, mul_assoc, he, ← mul_assoc]

/-- The span is stable under the Laurent valued Cartan elements. -/
theorem cartanAlgMap_mul_mem_formSpan {c₀ : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)}
    (hc₀ : IsLaurentValued k C c₀)
    {w : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hw : w ∈ formSpan k C) : cartanAlgMap k C c₀ * w ∈ formSpan k C := by
  refine mul_mem_formSpan_of_forall (fun l c l' hc => ?_) hw
  obtain ⟨c', hc', he⟩ := exists_cartanAlgMap_mul_wordF hc₀ l
  rw [← mul_assoc, ← mul_assoc, he, mul_assoc (wordF k C l), ← map_mul]
  exact mem_formSpan l (hc'.mul hc) l'

/-- The span is stable under the `E_i`. -/
theorem E_mul_mem_formSpan (i : I)
    {w : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hw : w ∈ formSpan k C) :
    E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i * w ∈ formSpan k C := by
  refine mul_mem_formSpan_of_forall (fun l c l' hc => ?_) hw
  induction l with
  | nil =>
    have h := mem_formSpan ([] : List I) (hc.twist fun j => -C.cartan j i) (i :: l')
    rw [wordF, List.map_nil, List.prod_nil, one_mul, wordE, List.map_cons, List.prod_cons,
      ← wordE, ← mul_assoc] at h
    rw [wordF, List.map_nil, List.prod_nil, one_mul, ← mul_assoc, E_mul_cartanAlgMap]
    exact h
  | cons j l ih =>
    have e : wordF k C (j :: l) * cartanAlgMap k C c * wordE k C l' =
        F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) j *
          (wordF k C l * cartanAlgMap k C c * wordE k C l') := by
      rw [wordF, List.map_cons, List.prod_cons, ← wordF]
      simp only [mul_assoc]
    rw [e, ← mul_assoc]
    by_cases hij : i = j
    · subst hij
      rw [E_mul_F_eq_cartanBracket, add_mul, mul_assoc]
      exact add_mem (F_mul_mem_formSpan i ih)
        (cartanAlgMap_mul_mem_formSpan (isLaurentValued_cartanBracket k C i) (mem_formSpan l hc l'))
    · rw [E_mul_F_comm hij, mul_assoc]
      exact F_mul_mem_formSpan j ih

/-- **The form lies in the span.** -/
theorem mem_formSpan_of_mem_deConciniKacForm
    {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : x ∈ deConciniKacForm k k (RootDatum.rootLattice C)) : x ∈ formSpan k C := by
  suffices h : ∀ w ∈ formSpan k C, x * w ∈ formSpan k C by
    have h1 := mem_formSpan ([] : List I) (isLaurentValued_one (k := k) (C := C)) List.nil
    rw [map_one, wordF, wordE, List.map_nil, List.map_nil, List.prod_nil, mul_one, mul_one] at h1
    simpa using h 1 h1
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · exact fun w => E_mul_mem_formSpan i
    · exact fun w => F_mul_mem_formSpan i
    · intro w hw
      have h := cartanAlgMap_mul_mem_formSpan (isLaurentValued_single (k := k) (C := C) μ) hw
      rwa [cartanAlgMap_single, one_smul] at h
  | algebraMap r =>
    intro w hw
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ r hw
  | add a b _ _ ha hb => exact fun w hw => by rw [add_mul]; exact add_mem (ha w hw) (hb w hw)
  | mul a b _ _ ha hb => exact fun w hw => by rw [mul_assoc]; exact ha _ (hb w hw)

/-- A homogeneous functional is bounded on the words with a generator of fixed degree `±α_i`. -/
theorem exists_mul_degreeProj_mem [Finite I] (ε : ℤ) (hε : ε ≠ 0)
    (X : I → Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
    (hX : ∀ i, X i ∈ gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
      (Finsupp.single i ε))
    (f : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) →ₗ[RatFunc k] RatFunc k)
    (γ : I →₀ ℤ) :
    ∃ c ∈ laurentSubalgebra k k, c ≠ 0 ∧ ∀ l : List I,
      c * f (degreeProj (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) γ
        (l.map X).prod) ∈ laurentSubalgebra k k := by
  classical
  have hgr : ∀ l : List I, (l.map X).prod ∈ gradedPart (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice C) (l.map fun i => Finsupp.single i ε).sum :=
    fun l => SetLike.list_prod_map_mem_graded l _ _ fun i _ => hX i
  have hlen : ∀ l : List I,
      Finsupp.degree (l.map fun i => Finsupp.single i ε).sum = (l.length : ℤ) * ε := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, map_add, ih, Finsupp.degree_single, List.length_cons]
      push_cast
      ring
  let n : ℕ := (Finsupp.degree γ / ε).toNat
  have hfin : {l : List I | l.length ≤ n}.Finite := List.finite_length_le I n
  obtain ⟨c, hc, hc0, h⟩ := exists_common_mul_mem_laurentSubalgebra (hfin.image fun l =>
    f (degreeProj (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) γ (l.map X).prod))
  refine ⟨c, hc, hc0, fun l => ?_⟩
  by_cases hl : (l.map fun i => Finsupp.single i ε).sum = γ
  · refine h _ ⟨l, ?_, rfl⟩
    have h1 := hlen l
    rw [hl] at h1
    show l.length ≤ n
    simp only [n, h1, Int.mul_ediv_cancel _ hε, Int.toNat_natCast]
    exact le_rfl
  · rw [degreeProj_of_mem _ _ _ (hgr l), if_neg hl, map_zero, mul_zero]
    exact zero_mem _

/-- An element all of whose homogeneous functionals vanish is zero. -/
theorem eq_zero_of_forall_degreeProj {Λ : Type*} [AddCommGroup Λ] {L : Type*} [Field L] {q : Lˣ}
    {R : LatticeDatum C Λ} {x : Uq L q R}
    (hx : ∀ (f : Uq L q R →ₗ[L] L) (γ : Λ), f (degreeProj L q R γ x) = 0) : x = 0 := by
  rw [← sum_coeff_degreeHom L q R x, Finsupp.sum]
  refine Finset.sum_eq_zero fun γ _ => ?_
  exact (Module.forall_dual_apply_eq_zero_iff L _).mp fun f => hx f γ

/-- **The functionals with values in `A` on the form separate it.** -/
theorem eq_zero_of_forall_dual_deConciniKacForm [Finite I]
    {x : deConciniKacForm k k (RootDatum.rootLattice C)}
    (hx : ∀ ψ : Module.Dual (laurentSubalgebra k k)
      (deConciniKacForm k k (RootDatum.rootLattice C)), ψ x = 0) : x = 0 := by
  classical
  let R := RootDatum.rootLattice C
  obtain ⟨φ, hφ⟩ := exists_triangular_equiv (RatFunc k) (genericParameter k) R
  let Un := Algebra.adjoin (RatFunc k) (Set.range (F (RatFunc k) (genericParameter k) R))
  let U0 := Algebra.adjoin (RatFunc k) (Set.range (K (RatFunc k) (genericParameter k) R))
  let Up := Algebra.adjoin (RatFunc k) (Set.range (E (RatFunc k) (genericParameter k) R))
  let e0 : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ) ≃ₐ[RatFunc k] U0 :=
    (AlgEquiv.ofInjective _ (cartanAlgMap_injective k C)).trans
      (Subalgebra.equivOfEq _ _ (range_cartanAlgMap k C))
  let hom := fun (f : Uq (RatFunc k) (genericParameter k) R →ₗ[RatFunc k] RatFunc k) (γ : I →₀ ℤ) =>
    f ∘ₗ degreeProj (RatFunc k) (genericParameter k) R γ
  let ev := fun m : I → ℤ => ((cartanEval k C m).comp e0.symm.toAlgHom).toLinearMap
  let Gn : Set (Un →ₗ[RatFunc k] RatFunc k) := {g | ∃ f γ, g = hom f γ ∘ₗ Un.val.toLinearMap}
  let Gp : Set (Up →ₗ[RatFunc k] RatFunc k) := {g | ∃ f γ, g = hom f γ ∘ₗ Up.val.toLinearMap}
  let G2 : Set ((Un ⊗[RatFunc k] U0) →ₗ[RatFunc k] RatFunc k) :=
    {g | ∃ gn ∈ Gn, ∃ m, g = LinearMap.mul' _ _ ∘ₗ TensorProduct.map gn (ev m)}
  have sepn : ∀ v : Un, (∀ g ∈ Gn, g v = 0) → v = 0 := fun v hv =>
    Subtype.ext (eq_zero_of_forall_degreeProj fun f γ => hv _ ⟨f, γ, rfl⟩)
  have sepp : ∀ v : Up, (∀ g ∈ Gp, g v = 0) → v = 0 := fun v hv =>
    Subtype.ext (eq_zero_of_forall_degreeProj fun f γ => hv _ ⟨f, γ, rfl⟩)
  have sep0 : ∀ v : U0, (∀ g ∈ Set.range ev, g v = 0) → v = 0 := fun v hv => by
    have h := eq_zero_of_cartanEval_eq_zero k C fun m => hv _ ⟨m, rfl⟩
    simpa using congrArg e0 h
  have sep2 : ∀ v, (∀ g ∈ G2, g v = 0) → v = 0 := fun v hv =>
    eq_zero_of_forall_mul_map_eq_zero sepn sep0 fun g hg h hh => by
      obtain ⟨m, rfl⟩ := hh
      exact hv _ ⟨g, hg, m, rfl⟩
  suffices ht : φ.symm (x : Uq (RatFunc k) (genericParameter k) R) = 0 by
    apply Subtype.ext
    exact (LinearEquiv.map_eq_zero_iff φ.symm).mp ht
  refine eq_zero_of_forall_mul_map_eq_zero sep2 sepp ?_
  rintro _ ⟨_, ⟨f, γ, rfl⟩, m, rfl⟩ _ ⟨f', γ', rfl⟩
  -- the functional on `U`
  let Φ : Uq (RatFunc k) (genericParameter k) R →ₗ[RatFunc k] RatFunc k :=
    LinearMap.mul' _ _ ∘ₗ TensorProduct.map
      (LinearMap.mul' _ _ ∘ₗ TensorProduct.map (hom f γ ∘ₗ Un.val.toLinearMap) (ev m))
      (hom f' γ' ∘ₗ Up.val.toLinearMap) ∘ₗ φ.symm.toLinearMap
  show Φ x = 0
  have hF : ∀ i, F (RatFunc k) (genericParameter k) R i ∈
      gradedPart (RatFunc k) (genericParameter k) R (Finsupp.single i (-1)) := fun i => by
    rw [Finsupp.single_neg]
    exact F_mem_gradedPart (RatFunc k) (genericParameter k) R i
  obtain ⟨cn, hcn, hcn0, hn⟩ := exists_mul_degreeProj_mem (-1) (by decide) _ hF f γ
  obtain ⟨cp, hcp, hcp0, hp⟩ := exists_mul_degreeProj_mem 1 one_ne_zero _
    (E_mem_gradedPart (RatFunc k) (genericParameter k) R) f' γ'
  have hΦ : ∀ l c l', Φ (wordF k C l * cartanAlgMap k C c * wordE k C l') =
      hom f γ (wordF k C l) * cartanEval k C m c * hom f' γ' (wordE k C l') := by
    intro l c l'
    have hl : wordF k C l ∈ Un := Subalgebra.list_prod_mem _ fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    have hl' : wordE k C l' ∈ Up := Subalgebra.list_prod_mem _ fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    have he : (e0 c : Uq (RatFunc k) (genericParameter k) R) = cartanAlgMap k C c := rfl
    rw [← he, ← hφ ⟨_, hl⟩ (e0 c) ⟨_, hl'⟩]
    simp [Φ, ev]
  have hmem : ∀ y ∈ formSpan k C, cn * cp * Φ y ∈ laurentSubalgebra k k := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, c, l', hc, rfl⟩ := hz
      rw [hΦ]
      have := mul_mem (mul_mem (hn l) (hc m)) (hp l')
      convert this using 1
      simp only [hom, LinearMap.comp_apply, wordF, wordE]
      ring
    | zero => simp [zero_mem]
    | add a b _ _ ha hb => rw [map_add, mul_add]; exact add_mem ha hb
    | smul a b _ hb =>
      rw [← IsScalarTower.algebraMap_smul (RatFunc k) a b, map_smul, smul_eq_mul, mul_left_comm]
      exact mul_mem a.2 hb
  let ψ : Module.Dual (laurentSubalgebra k k) (deConciniKacForm k k R) :=
    { toFun := fun y => ⟨cn * cp * Φ y, hmem _ (mem_formSpan_of_mem_deConciniKacForm y.2)⟩
      map_add' := fun a b => Subtype.ext (by simp [mul_add])
      map_smul' := fun a b => Subtype.ext (by
        show cn * cp * Φ ((a • b : deConciniKacForm k k R) :
          Uq (RatFunc k) (genericParameter k) R) = (a : RatFunc k) * (cn * cp * Φ b)
        rw [SetLike.val_smul, ← IsScalarTower.algebraMap_smul (RatFunc k) a, map_smul,
          smul_eq_mul, mul_left_comm]
        rfl) }
  have h0 : cn * cp * Φ x = 0 := congrArg Subtype.val (hx ψ)
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hcn0 hcp0)

/-- **The De Concini–Kac form is free over the Laurent polynomials.** -/
theorem free_deConciniKacForm [Finite I] :
    Module.Free (laurentSubalgebra k k) (deConciniKacForm k k (RootDatum.rootLattice C)) := by
  have := isPrincipalIdealRing_laurentSubalgebra k
  let g : I ⊕ I ⊕ (I →₀ ℤ) → Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) :=
    generator (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
  let s : Set (deConciniKacForm k k (RootDatum.rootLattice C)) :=
    Subtype.val ⁻¹' (Set.range fun l : List (I ⊕ I ⊕ (I →₀ ℤ)) => (l.map g).prod)
  have hs : s.Countable :=
    (Set.countable_range _).preimage Subtype.val_injective
  refine Module.Free.of_countable_span_of_separating_dual hs ?_
    fun x hx => eq_zero_of_forall_dual_deConciniKacForm hx
  have hgen : Set.range (E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∪
      Set.range (F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∪
      Set.range (K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ⊆ Set.range g := by
    rintro y ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (Sum.inl i), rfl⟩
    · exact ⟨Sum.inr (Sum.inr μ), rfl⟩
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Submodule.span (laurentSubalgebra k k)
      (Submonoid.closure (Set.range (E (RatFunc k) (genericParameter k)
        (RootDatum.rootLattice C)) ∪
      Set.range (F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∪
      Set.range (K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) : Set _) := by
    rw [← Algebra.adjoin_eq_span]
    exact hx
  rw [← Submodule.apply_mem_span_image_iff_mem_span
    (f := (deConciniKacForm k k (RootDatum.rootLattice C)).toSubmodule.subtype)
    Subtype.val_injective]
  refine Submodule.span_mono ?_ hx'
  intro y hy
  refine ⟨⟨y, ?_⟩, ?_, rfl⟩
  · refine (Submonoid.closure_le (S := (deConciniKacForm k k (RootDatum.rootLattice C)).toSubmonoid)).mpr ?_ hy
    exact Algebra.subset_adjoin
  · obtain ⟨ys, hys, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
    obtain ⟨l, rfl⟩ := (Set.range_list_map g).ge fun z hz => hgen (hys z hz)
    exact ⟨l, rfl⟩

/-- **The algebra `U_A` is free over the Laurent polynomials.** -/
theorem free_deConciniKacFormAlgebra [Finite I] :
    Module.Free (laurentSubalgebra k k)
      (DeConciniKacFormAlgebra k (RootDatum.rootLattice C)) :=
  free_deConciniKacForm

end Uq

end QuantumGroup
