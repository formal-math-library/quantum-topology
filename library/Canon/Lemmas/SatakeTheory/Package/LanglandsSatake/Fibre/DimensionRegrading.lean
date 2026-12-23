import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.Homology.ExtExternalTotal
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# Classes out of the structure module and the total pushforward to the point

For a smooth quasi-compact `X` the total pushforward `⊕_e ∏_n Ext^{n+e}(O_n, M)` to the point is
the total group `⊕_p Ext^p(O_X, M)`, regraded: the part of dimension `n` of a class of degree `p`
has degree `p - n`. This is natural in `M`, and the cup product by a class becomes composition
with it.

The comparison is made for an object of a linear abelian category that is a finite sum of parts.

## Main definitions

* `LanglandsSatake.classesEquiv`: the comparison.

## Main results

* `LanglandsSatake.classesEquiv_map`, `LanglandsSatake.classesEquiv_cup`: naturality and cup
  products.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Parts

universe w v u'

variable {k : Type w} [Field k] {C : Type u'} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {O : C} (P : ℕ → C)

/-- A class along a map, in a given integer degree. -/
def partOf {Q : C} (i : Q ⟶ O) (M : C) (p : ℕ) (j : ℤ) (h : (p : ℤ) = j) :
    Ext O M p →ₗ[k] IntExt Q M j :=
  LinearMap.pi fun m => (Ext.mk₀ i).precompOfLinear k M (show 0 + p = m.1 by have := m.2; omega)

/-- Composition with a class from the left in integer degrees. -/
def precompInDegree {a : ℕ} (c : Ext O O a) {i j : ℤ} (h : i + a = j) (M : C) :
    IntExt O M i →ₗ[k] IntExt O M j :=
  LinearMap.pi fun m =>
    if hm : a ≤ m.1 then
      c.precompOfLinear k M (Nat.add_sub_of_le hm) ∘ₗ
        LinearMap.proj (⟨m.1 - a, by have := m.2; omega⟩ : { l : ℕ // (l : ℤ) = i })
    else 0

/-- The composition in the degree where it lives. -/
theorem precompInDegree_apply {M : C} {a : ℕ} (c : Ext O O a) {i j : ℤ} (h : i + a = j)
    {h' : HasExt.{w} C} {L : IntExt O M i →ₗ[k] IntExt O M j}
    (hL : L = @precompInDegree k _ C _ _ _ h' O a c i j h M) (x : IntExt O M i) {p : ℕ}
    (hp : (p : ℤ) = i) :
    L x ⟨a + p, by push_cast; omega⟩ = c.comp (x ⟨p, hp⟩) rfl := by
  subst hL
  simp only [precompInDegree, LinearMap.pi_apply, dif_pos (Nat.le_add_right a p)]
  have : ∀ q (hq : q = p) (h : a + q = a + p),
      c.comp (x ⟨q, by rw [hq, hp]⟩) h = c.comp (x ⟨p, hp⟩) rfl := by
    rintro q rfl h
    rfl
  exact this _ (Nat.add_sub_cancel_left a p) (by omega)

/-- The classes out of a family of objects in all degrees, the class of degree `n + e` out of the
`n`-th object having degree `e`. -/
abbrev partsTotal : C ⥤ ModuleCat.{w} k :=
  Functor.integerSum fun e => moduleProduct fun n => IntExt.functor k (P n) ((n : ℤ) + e)

/-- The classes out of a zero object vanish. -/
theorem subsingleton_intExt_of_isZero {Q : C} (hQ : IsZero Q) (M : C) (j : ℤ) :
    Subsingleton (IntExt Q M j) :=
  subsingleton_of_forall_eq 0 fun φ => funext fun m =>
    (Ext.mk₀_id_comp (φ m)).symm.trans (by
      rw [(IsZero.iff_id_eq_zero _).1 hQ, Ext.mk₀_zero, Ext.zero_comp]
      rfl)

variable {P} {T : C ⥤ ModuleCat.{w} k} (hT : T = partsTotal P) (M : C)

/-- A family of classes as an element of the total. -/
def toTotal (y : ⨁ e : ℤ, ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) : T.obj M :=
  Eq.rec (motive := fun T' _ => T'.obj M) y hT.symm

/-- An element of one degree and one part. -/
def partAt (n : ℕ) (e : ℤ) : IntExt (P n) M ((n : ℤ) + e) →ₗ[k] T.obj M :=
  Eq.rec (motive := fun T' _ => IntExt (P n) M ((n : ℤ) + e) →ₗ[k] T'.obj M)
    (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e ∘ₗ
      LinearMap.single k (fun n : ℕ => IntExt (P n) M ((n : ℤ) + e)) n) hT.symm

/-- Elements in equal degrees. -/
theorem partAt_congr {n : ℕ} {e e' : ℤ} (he : e' = e) (x : IntExt (P n) M ((n : ℤ) + e))
    (y : IntExt (P n) M ((n : ℤ) + e')) (h : ∀ m, y m = x ⟨m.1, by rw [m.2, he]⟩) :
    partAt hT M n e' y = partAt hT M n e x := by
  subst he
  rw [show y = x from funext h]

/-- A homogeneous element is the sum of its parts. -/
theorem sum_partAt {S : Finset ℕ} (hS : ∀ n, n ∉ S → IsZero (P n)) (e : ℤ)
    (x : ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) {y : T.obj M}
    (hy : toTotal hT M (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e x) =
      y) :
    ∑ n ∈ S, partAt hT M n e (x n) = y := by
  subst hT
  subst hy
  refine ((map_sum (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e)
    (fun n => Pi.single n (x n)) _).symm).trans (congrArg _ ?_)
  funext m
  rw [Finset.sum_apply]
  by_cases hm : m ∈ S
  · exact (Finset.sum_eq_single m (fun n _ hn => Pi.single_eq_of_ne (Ne.symm hn) _)
      fun h => (h hm).elim).trans
      (Pi.single_eq_same (M := fun n : ℕ => IntExt (P n) M ((n : ℤ) + e)) m (x m))
  · have := subsingleton_intExt_of_isZero (hS m hm) M ((m : ℤ) + e)
    exact this.elim _ _

/-- Linear maps agree when they do on the elements of one degree and one part. -/
theorem linearMap_ext_partAt {S : Finset ℕ} (hS : ∀ n, n ∉ S → IsZero (P n)) {V : Type*}
    [AddCommGroup V] [Module k V] {f g : T.obj M →ₗ[k] V}
    (h : ∀ (n : ℕ) (e : ℤ) (p : ℕ), (p : ℤ) = n + e → ∀ x : IntExt (P n) M ((n : ℤ) + e),
      f (partAt hT M n e x) = g (partAt hT M n e x)) : f = g := by
  subst hT
  refine DirectSum.linearMap_ext k fun e => LinearMap.ext
    fun (x : ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) => ?_
  change f (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e x) =
    g (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e x)
  rw [← sum_partAt rfl M hS e x (y := DirectSum.lof k ℤ
    (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e x) rfl, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hne : 0 ≤ (n : ℤ) + e
  · exact h n e _ (Int.toNat_of_nonneg hne) _
  · have : IsEmpty { m : ℕ // (m : ℤ) = (n : ℤ) + e } := ⟨fun m => hne (by have := m.2; omega)⟩
    rw [Subsingleton.elim (x n) 0, map_zero, map_zero, map_zero]

/-- A class on a part as a class out of the sum. -/
def extendPart {Q : C} (r : O ⟶ Q) (j : ℤ) : IntExt Q M j →ₗ[k] ⨁ p, Ext O M p :=
  if h : 0 ≤ j then
    DirectSum.lof k ℕ (fun p => Ext O M p) j.toNat ∘ₗ
      (Ext.mk₀ r).precompOfLinear k M (zero_add _) ∘ₗ
        LinearMap.proj (⟨j.toNat, Int.toNat_of_nonneg h⟩ : { m : ℕ // (m : ℤ) = j })
  else 0

/-- `extendPart` in the degree where it lives. -/
theorem extendPart_apply {Q : C} (r : O ⟶ Q) {p : ℕ} {j : ℤ} (hp : (p : ℤ) = j) (x : IntExt Q M j) :
    extendPart (k := k) M r j x = DirectSum.lof k ℕ (fun p => Ext O M p) p
      ((Ext.mk₀ r).comp (x ⟨p, hp⟩) (zero_add p)) := by
  have h : 0 ≤ j := by omega
  obtain rfl : p = j.toNat := by omega
  rw [extendPart, dif_pos h]
  rfl

variable (i : ∀ n, P n ⟶ O) (r : ∀ n, O ⟶ P n) (S : Finset ℕ)

/-- The classes out of the sum in those out of the parts. -/
def totalOfClasses : (⨁ p, Ext O M p) →ₗ[k] T.obj M :=
  DirectSum.toModule k ℕ _ fun p => ∑ n ∈ S,
    partAt hT M n ((p : ℤ) - n) ∘ₗ partOf (i n) M p ((n : ℤ) + ((p : ℤ) - n)) (by omega)

/-- A class goes to the sum of its parts. -/
theorem totalOfClasses_lof (p : ℕ) (a : Ext O M p) :
    totalOfClasses hT M i S (DirectSum.lof k ℕ _ p a) = ∑ n ∈ S,
      partAt hT M n ((p : ℤ) - n)
        (partOf (k := k) (i n) M p ((n : ℤ) + ((p : ℤ) - n)) (by omega) a) := by
  rw [totalOfClasses, DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

/-- The classes out of the parts as classes out of the sum. -/
def classesOfTotal : T.obj M →ₗ[k] ⨁ p, Ext O M p :=
  Eq.rec (motive := fun T' _ => T'.obj M →ₗ[k] ⨁ p, Ext O M p)
    (DirectSum.toModule k ℤ _ fun e => ∑ n ∈ S, extendPart M (r n) ((n : ℤ) + e) ∘ₗ
      LinearMap.proj (φ := fun n : ℕ => IntExt (P n) M ((n : ℤ) + e)) n) hT.symm

variable {i r S}

/-- An element of one degree and one part, as a class. -/
theorem classesOfTotal_partAt (hS : ∀ n, n ∉ S → IsZero (P n)) (n : ℕ) (e : ℤ)
    (x : IntExt (P n) M ((n : ℤ) + e)) :
    classesOfTotal hT M r S (partAt hT M n e x) = extendPart (k := k) M (r n) ((n : ℤ) + e) x := by
  subst hT
  change DirectSum.toModule k ℤ (⨁ p, Ext O M p) (fun e => ∑ n ∈ S,
    extendPart (k := k) M (r n) ((n : ℤ) + e) ∘ₗ
      LinearMap.proj (φ := fun n : ℕ => IntExt (P n) M ((n : ℤ) + e)) n)
    (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e (Pi.single n x)) = _
  rw [DirectSum.toModule_lof, LinearMap.sum_apply]
  refine (Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_).trans ?_
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hm, map_zero]
  · have := subsingleton_intExt_of_isZero (hS n hn) M ((n : ℤ) + e)
    rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, Subsingleton.elim x 0,
      map_zero]
  · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]

/-- The class of an element of one part goes back to it. -/
theorem totalOfClasses_extendPart (hS : ∀ n, n ∉ S → IsZero (P n)) (hir : ∀ n, i n ≫ r n = 𝟙 _)
    (hne : ∀ m n, m ≠ n → i m ≫ r n = 0) (n : ℕ) (e : ℤ) (x : IntExt (P n) M ((n : ℤ) + e)) :
    totalOfClasses hT M i S (extendPart (k := k) M (r n) ((n : ℤ) + e) x) = partAt hT M n e x := by
  by_cases h : 0 ≤ (n : ℤ) + e
  swap
  · have : IsEmpty { m : ℕ // (m : ℤ) = (n : ℤ) + e } := ⟨fun m => h (by have := m.2; omega)⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = n + e := ⟨_, Int.toNat_of_nonneg h⟩
  rw [extendPart_apply M (r n) hp, totalOfClasses_lof]
  refine (Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_).trans ?_
  · have : partOf (k := k) (i m) M p ((m : ℤ) + ((p : ℤ) - m)) (by omega)
        ((Ext.mk₀ (r n)).comp (x ⟨p, hp⟩) (zero_add p)) = 0 := by
      funext l
      obtain ⟨l, hl⟩ := l
      obtain rfl : l = p := by omega
      simp [partOf, Ext.mk₀_comp_mk₀_assoc, hne m n hm]
    rw [this, map_zero]
  · have := subsingleton_intExt_of_isZero (hS n hn) M ((n : ℤ) + ((p : ℤ) - n))
    rw [Subsingleton.elim (partOf (k := k) (i n) M p _ _ _) 0, map_zero]
  · refine partAt_congr hT M (by omega) x _ fun l => ?_
    obtain ⟨l, hl⟩ := l
    obtain rfl : l = p := by omega
    simp [partOf, Ext.mk₀_comp_mk₀_assoc, hir]

/-- The total of the parts is a summand of the classes. -/
theorem totalOfClasses_classesOfTotal (hS : ∀ n, n ∉ S → IsZero (P n))
    (hir : ∀ n, i n ≫ r n = 𝟙 _) (hne : ∀ m n, m ≠ n → i m ≫ r n = 0) :
    totalOfClasses hT M i S ∘ₗ classesOfTotal hT M r S = LinearMap.id :=
  linearMap_ext_partAt hT M hS fun n e _ _ x =>
    (congrArg (totalOfClasses hT M i S) (classesOfTotal_partAt hT M hS n e x)).trans
      (totalOfClasses_extendPart hT M hS hir hne n e x)

/-- A class is the sum of its parts. -/
theorem classesOfTotal_totalOfClasses (hS : ∀ n, n ∉ S → IsZero (P n))
    (hsum : ∑ n ∈ S, r n ≫ i n = 𝟙 O) :
    classesOfTotal hT M r S ∘ₗ totalOfClasses hT M i S = LinearMap.id := by
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun a => ?_
  change classesOfTotal hT M r S (totalOfClasses hT M i S (DirectSum.lof k ℕ _ p a)) =
    DirectSum.lof k ℕ (fun p => Ext O M p) p a
  rw [totalOfClasses_lof, map_sum]
  refine Eq.trans ?_ ((map_sum (DirectSum.lof k ℕ (fun p => Ext O M p) p) _ S).symm.trans
    (congrArg _ (sum_mk₀_comp_eq S (fun n => r n ≫ i n) hsum a)))
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [classesOfTotal_partAt hT M hS, extendPart_apply M (r n) (p := p) (by omega)]
  simp [partOf, Ext.mk₀_comp_mk₀_assoc]

/-- **The total of the parts consists of the classes out of their sum.** -/
def partsEquiv (hS : ∀ n, n ∉ S → IsZero (P n)) (hir : ∀ n, i n ≫ r n = 𝟙 _)
    (hne : ∀ m n, m ≠ n → i m ≫ r n = 0) (hsum : ∑ n ∈ S, r n ≫ i n = 𝟙 O) :
    T.obj M ≃ₗ[k] ⨁ p, Ext O M p :=
  LinearEquiv.ofLinearMap (classesOfTotal hT M r S) (totalOfClasses hT M i S)
    (classesOfTotal_totalOfClasses hT M hS hsum) (totalOfClasses_classesOfTotal hT M hS hir hne)

variable {M}

section Named

/-! The same for the comparison and the elements under other names. -/

variable {A : ∀ (n : ℕ) (e : ℤ), IntExt (P n) M ((n : ℤ) + e) →ₗ[k] T.obj M}
  (hA : A = fun n e => partAt hT M n e) (hS : ∀ n, n ∉ S → IsZero (P n))
  (hir : ∀ n, i n ≫ r n = 𝟙 _)
  (hne : ∀ m n, m ≠ n → i m ≫ r n = 0) (hsum : ∑ n ∈ S, r n ≫ i n = 𝟙 O)
  {E : T.obj M ≃ₗ[k] ⨁ p, Ext O M p} (hE : E = partsEquiv hT M hS hir hne hsum)

include hA

/-- An element of one degree and one part, spelled out. -/
theorem part_eq_of_lof_eq (n : ℕ) (e : ℤ) (x : IntExt (P n) M ((n : ℤ) + e)) {y : T.obj M}
    (hy : toTotal hT M (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e
      (Pi.single n x)) = y) : A n e x = y := by
  subst hA hT
  exact hy

include hS in
/-- A homogeneous element is the sum of its parts. -/
theorem sum_part_eq_of_lof_eq (e : ℤ) (x : ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) {y : T.obj M}
    (hy : toTotal hT M (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) e x) =
      y) :
    ∑ n ∈ S, A n e (x n) = y := by
  subst hA
  exact sum_partAt hT M hS e x hy

include hS in
/-- Linear maps agree when they do on the elements of one degree and one part. -/
theorem linearMap_ext_of_parts {V : Type*} [AddCommGroup V] [Module k V] {f g : T.obj M →ₗ[k] V}
    (h : ∀ (n : ℕ) (e : ℤ) (p : ℕ), (p : ℤ) = n + e → ∀ x : IntExt (P n) M ((n : ℤ) + e),
      f (A n e x) = g (A n e x)) : f = g := by
  subst hA
  exact linearMap_ext_partAt hT M hS h

include hE

/-- An element of the total in the degree `e` and the part `n`. -/
theorem comparison_part {n p : ℕ} {e : ℤ} (hp : (p : ℤ) = n + e)
    (x : IntExt (P n) M ((n : ℤ) + e)) :
    E (A n e x) = DirectSum.lof k ℕ (fun p => Ext O M p) p
      ((Ext.mk₀ (r n)).comp (x ⟨p, hp⟩) (zero_add p)) := by
  subst hA hE
  exact (classesOfTotal_partAt hT M hS n e x).trans (extendPart_apply M (r n) hp x)

omit hA in
/-- The comparison is natural. -/
theorem comparison_map {N : C} {E' : T.obj N ≃ₗ[k] ⨁ p, Ext O N p}
    (hE' : E' = partsEquiv hT N hS hir hne hsum) (f : M ⟶ N) (z : T.obj M) :
    E' ((T.map f).hom z) =
      DirectSum.lmap (fun p => (Ext.mk₀ f).postcompOfLinear k _ (add_zero p)) (E z) := by
  suffices h : E'.toLinearMap ∘ₗ (T.map f).hom =
      DirectSum.lmap (fun p => (Ext.mk₀ f).postcompOfLinear k _ (add_zero p)) ∘ₗ
        E.toLinearMap from LinearMap.congr_fun h z
  refine linearMap_ext_partAt hT M hS fun n e p hp x => ?_
  have hmap : (T.map f).hom (partAt hT M n e x) =
      partAt hT N n e (IntExt.postcomp (k := k) _ f _ x) := by
    subst hT
    refine (DirectSum.lmap_lof (fun e => ((moduleProduct fun n =>
      IntExt.functor k (P n) ((n : ℤ) + e)).map f).hom) e _).trans
        (congrArg (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (P n) N ((n : ℤ) + e)) e) ?_)
    exact funext fun m => Pi.apply_single
      (fun n => IntExt.postcomp (k := k) (P n) f ((n : ℤ) + e)) (fun _ => map_zero _) n x m
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hmap,
    comparison_part hT rfl hS hir hne hsum hE hp, comparison_part hT rfl hS hir hne hsum hE' hp,
    DirectSum.lmap_lof]
  exact congrArg _ (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add p)).symm

omit hA in
/-- **A product with a class on the parts is composition with it.** -/
theorem comparison_cup {a : ℕ} (c : Ext O O a) (d : ∀ n, Ext (P n) (P n) a)
    (hd : ∀ n, (Ext.mk₀ (r n)).comp (d n) (zero_add a) = c.comp (Ext.mk₀ (r n)) (add_zero a))
    (ν : ∀ (e : ℤ) (n : ℕ), IntExt.functor k (P n) ((n : ℤ) + e) ⟶
      IntExt.functor k (P n) ((n : ℤ) + (e + a)))
    {η : T ⟶ T} (hη : HEq η (Functor.integerSumShift (a : ℤ) fun e => moduleProductMap (ν e)))
    (hν : ∀ (e : ℤ) (n p : ℕ) (hp : (p : ℤ) = n + e) (x : IntExt (P n) M ((n : ℤ) + e)),
      (((ν e n).app M).hom x : IntExt (P n) M ((n : ℤ) + (e + a))) ⟨a + p, by push_cast; omega⟩ =
        (d n).comp (x ⟨p, hp⟩) rfl)
    (z : T.obj M) :
    E ((η.app M).hom z) = ExtExternal.totalPrecomp k c M (E z) := by
  suffices h : E.toLinearMap ∘ₗ (η.app M).hom =
      ExtExternal.totalPrecomp k c M ∘ₗ E.toLinearMap from LinearMap.congr_fun h z
  refine linearMap_ext_partAt hT M hS fun n e p hp x => ?_
  have hcup : (η.app M).hom (partAt hT M n e x) =
      partAt hT M n (e + a) (((ν e n).app M).hom x) := by
    subst hT
    obtain rfl := eq_of_heq hη
    refine (Functor.integerSumShiftApp_lof _ _ M e _).trans (congrArg (DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (P n) M ((n : ℤ) + e)) (e + a)) ?_)
    exact funext fun m => Pi.apply_single (fun n => ((ν e n).app M).hom) (fun _ => map_zero _) n x m
  refine ((congrArg E hcup).trans
    (comparison_part hT rfl hS hir hne hsum hE (p := a + p) (by push_cast; omega) _)).trans
      (Eq.trans ?_ ((congrArg (ExtExternal.totalPrecomp k c M)
        (comparison_part hT rfl hS hir hne hsum hE hp x)).trans
          (ExtExternal.totalPrecomp_lof k c M _ rfl)).symm)
  refine congrArg _ ?_
  rw [hν e n p hp x, ← Ext.comp_assoc _ _ _ (zero_add a) rfl (show 0 + a + p = a + p by omega),
    hd, Ext.comp_assoc_of_second_deg_zero]

end Named

end Parts

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] in
/-- The parts of two different dimensions have no extensions. -/
theorem subsingleton_ext_parts {n m : ℕ} (h : n ≠ m) (j : ℕ) :
    Subsingleton (Ext (structureModuleOfDim X n) (structureModuleOfDim X m) j) := by
  obtain ⟨U, hd, hc⟩ := Semipurity.exists_opens_compl_dimensionLocus (X := X) m
  exact subsingleton_of_forall_eq 0 (ext_eq_zero_of_disjoint_stalks hd hc
    (fun x hx => isZero_stalkAb_sectionsSupportedIn _
      fun hx' => h (dimensionLocus_unique hx' hx)) j _
    fun x hx => isZero_stalkAb_sectionsSupportedIn _ hx)

/-- The total pushforward consists of the classes out of the parts of the structure module. -/
theorem totalPointPushforward_eq :
    totalPointPushforward X = partsTotal (C := SheafOfModules.{u} (differentialOperatorSheaf X))
      (structureModuleOfDim X) :=
  rfl

/-- The part of dimension `n` of a class of degree `p`. -/
def partClass (n p : ℕ) :
    Ext (structureModule X) M p →ₗ[k]
      IntExt (structureModuleOfDim X n) M ((n : ℤ) + ((p : ℤ) - n)) :=
  partOf (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) M p _ (by omega)

/-- An element of one degree and one dimension in the total pushforward. -/
def ofPart (n : ℕ) (e : ℤ) :
    IntExt (structureModuleOfDim X n) M ((n : ℤ) + e) →ₗ[k] (totalPointPushforward X).obj M :=
  partAt (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (totalPointPushforward_eq X) M n e

/-- An element of one degree and one dimension, spelled out. -/
theorem ofPart_apply (n : ℕ) (e : ℤ) (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    ofPart X M n e x = DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e (Pi.single n x) :=
  part_eq_of_lof_eq (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (totalPointPushforward_eq X) (A := ofPart X M) rfl n e x rfl

variable [QuasiCompact X.hom]

/-- A finite set of natural numbers containing the dimensions that occur. -/
def occurringDimensions : Finset ℕ :=
  (exists_dimensionLocus_le X).choose

omit [CharZero k] in
/-- Off it the parts are empty. -/
theorem dimensionLocus_eq_bot_of_notMem {n : ℕ} (h : n ∉ occurringDimensions X) :
    dimensionLocus X n = ⊥ :=
  (exists_dimensionLocus_le X).choose_spec n h

omit [CharZero k] in
/-- Off it the parts of the structure module vanish. -/
theorem isZero_structureModuleOfDim (n : ℕ) (h : n ∉ occurringDimensions X) :
    IsZero (structureModuleOfDim X n) :=
  isZero_sectionsSupportedIn _ (dimensionLocus_eq_bot_of_notMem X h)

omit [CharZero k] in
/-- The structure module is the sum of its parts. -/
theorem sum_retraction_comp :
    ∑ n ∈ occurringDimensions X, structureModuleRetraction X n ≫
      sectionsSupportedInι (structureModule X) (dimensionLocus X n) = 𝟙 (structureModule X) :=
  (Finset.sum_congr rfl fun n _ => structureModuleRetraction_sectionsSupportedInι n).trans
    (sum_dimensionProjection X fun _ => dimensionLocus_eq_bot_of_notMem X)

/-- **The total pushforward to the point consists of the classes out of the structure module.** -/
def classesEquiv :
    (totalPointPushforward X).obj M ≃ₗ[k] ⨁ p, Ext (structureModule X) M p :=
  partsEquiv (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (totalPointPushforward_eq X) M (isZero_structureModuleOfDim X)
    sectionsSupportedInι_retraction_self
    (fun _ _ h => sectionsSupportedInι_retraction_of_ne h) (sum_retraction_comp X)

/-- An element of the total pushforward in the degree `e` and the dimension `n`. -/
theorem classesEquiv_ofPart {n p : ℕ} {e : ℤ} (hp : (p : ℤ) = n + e)
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    classesEquiv X M (ofPart X M n e x) =
      DirectSum.lof k ℕ (fun p => Ext (structureModule X) M p) p
        ((Ext.mk₀ (structureModuleRetraction X n)).comp (x ⟨p, hp⟩) (zero_add p)) :=
  comparison_part (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (totalPointPushforward_eq X) (A := ofPart X M) rfl _ _ _ _ (E := classesEquiv X M) rfl hp x

variable {M}

/-- Linear maps out of the total pushforward agree when they do on the elements of one degree and
one dimension. -/
theorem totalPointPushforward_linearMap_ext {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (totalPointPushforward X).obj M →ₗ[k] V}
    (h : ∀ (n : ℕ) (e : ℤ) (p : ℕ), (p : ℤ) = n + e →
      ∀ x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e),
        f (ofPart X M n e x) =
          g (ofPart X M n e x)) : f = g :=
  linearMap_ext_of_parts (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (totalPointPushforward_eq X) (A := ofPart X M) rfl (isZero_structureModuleOfDim X) h

/-- The comparison is natural in the module. -/
theorem classesEquiv_map {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    (z : (totalPointPushforward X).obj M) :
    classesEquiv X N (((totalPointPushforward X).map f).hom z) =
      DirectSum.lmap (fun p => (Ext.mk₀ f).postcompOfLinear k _ (add_zero p))
        (classesEquiv X M z) :=
  comparison_map (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (totalPointPushforward_eq X) _ _ _ _ (E := classesEquiv X M) rfl
    (E' := classesEquiv X N) rfl f z

omit [CharZero k] in
/-- A class commutes with the retractions to the parts. -/
theorem classOfDim_retraction {a : ℕ} (c : Ext (structureModule X) (structureModule X) a) (n : ℕ) :
    (Ext.mk₀ (structureModuleRetraction X n)).comp (classOfDim X c n) (zero_add a) =
      c.comp (Ext.mk₀ (structureModuleRetraction X n)) (add_zero a) := by
  let w := c.comp (Ext.mk₀ (structureModuleRetraction X n)) (add_zero a)
  refine Eq.trans ?_ (sum_mk₀_comp_eq (occurringDimensions X) (dimensionProjection X)
    (sum_dimensionProjection X fun _ => dimensionLocus_eq_bot_of_notMem X) w)
  simp only [← structureModuleRetraction_sectionsSupportedInι (X := X), ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, classOfDim]
  rw [Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_]
  · have := subsingleton_ext_parts X hm a
    change Ext.comp _ ((Ext.mk₀ _).comp w (zero_add a)) _ = 0
    exact (congrArg (fun z => Ext.comp _ z _) (Subsingleton.elim _ 0)).trans
      (Ext.comp_zero _ _ _ _ _)
  · rw [(isZero_sectionsSupportedIn _ (dimensionLocus_eq_bot_of_notMem X hn)).eq_of_tgt
      (structureModuleRetraction X n) 0, Ext.mk₀_zero, Ext.zero_comp]

/-- **The cup product with a class is composition with it.** -/
theorem classesEquiv_cup {a : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (z : (totalPointPushforward X).obj M) :
    classesEquiv X M (((pointPushforwardCup X c).app M).hom z) =
      ExtExternal.totalPrecomp k c M (classesEquiv X M z) :=
  comparison_cup (C := SheafOfModules.{u} (differentialOperatorSheaf X))
    (totalPointPushforward_eq X) _ _ _ _ (E := classesEquiv X M) rfl c (classOfDim X c)
    (classOfDim_retraction X c) _ (η := pointPushforwardCup X c) HEq.rfl
    (fun e n _ hp x => precompInDegree_apply (C := SheafOfModules.{u} (differentialOperatorSheaf X))
      (classOfDim X c n) (by omega) (L := cupInDegree X (classOfDim X c n) ((n : ℤ) + e)
        ((n : ℤ) + (e + a)) (by omega) M) rfl x hp) z

end SatakePackage.LanglandsSatake
