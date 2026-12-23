import Canon.Lemmas.KashiwaraVergne.Subst
import Canon.Lemmas.WFoam.StrandMap.CoproductCable
import Canon.Lemmas.WFoam.Translate.Vertex
import Mathlib.RingTheory.Flat.Basic

/-!
# Arrow diagrams that are additive in each strand

A class of arrow diagrams on two strands is additive in a strand when cabling that strand gives
the sum of the classes on either copy. The coproduct of such a class is found by deleting strands
after cabling: the class is primitive, so it consists of trees and wheels. The trees vanish, and
the only wheel is the one with one spoke on each strand. This is why a homomorphic expansion has
little choice for the value of a twist.

## Main results

* `WFoamB.StrandWords.eq_zero_of_additive_one`: on one strand only `0` is additive.
* `WFoamB.StrandWords.mem_connected_of_additive`: on two strands they are primitive.
* `WFoamB.StrandWords.eq_zero_of_additive`: they vanish in the degrees `≥ 3`.
* `WFoamB.StrandWords.exists_eq_smul_wheelClass_of_additive`: in degree two they are wheels.
-/

open scoped TensorProduct
open FreeAlgebra (basisFreeMonoid gradedPart)

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

open ArrowAlgebra (cable placeHom)

variable {n m k : ℕ} {K : Type*} [Field K]

/-! ### Placing, deleting and the coproduct -/

/-- Placing commutes with the coproduct. -/
theorem comul_placeHom {f : Fin n → Fin m} (hf : Function.Injective f) (x : ArrowAlgebra K n) :
    comul K m (placeHom K f hf x) =
      Algebra.TensorProduct.map (placeHom K f hf) (placeHom K f hf) (comul K n x) := by
  rw [ArrowAlgebra.placeHom_apply, comul_reword]
  generalize comul K n x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, ArrowAlgebra.placeHom_apply,
      ArrowAlgebra.placeHom_apply]

/-- Cabling a class drawn on the strands to which all strands go. -/
theorem cable_placeHom_eq_cable {f : Fin n → Fin m} (hf : Function.Injective f)
    (g : Fin k → Fin m) (s : Fin k → Fin n) (hs : ∀ r, g r = f (s r)) (x : ArrowAlgebra K n) :
    cable K g (placeHom K f hf x) = cable K s x := by
  rw [ArrowAlgebra.cable_placeHom hf (h' := fun r => r) (fun _ _ h => h) g s hs
    (fun j _ _ => ⟨j, rfl⟩)]
  exact ArrowAlgebra.placeHom_id _ _

/-- Cabling a class drawn on strands that are all deleted. -/
theorem cable_placeHom_of_forall_ne {f : Fin n → Fin m} (hf : Function.Injective f)
    (g : Fin k → Fin m) (hg : ∀ r i, g r ≠ f i) (x : ArrowAlgebra K n) :
    cable K g (placeHom K f hf x) =
      placeHom K (Fin.elim0 : Fin 0 → Fin k) (fun r => r.elim0) (cable K Fin.elim0 x) :=
  ArrowAlgebra.cable_placeHom hf (fun r => r.elim0) g Fin.elim0 (fun r => r.elim0)
    (fun j i h => absurd h (hg j i)) x

/-- Two steps in the tensor square. -/
theorem map_map_tensor {A A' B B' C C' : Type*} [Semiring A] [Algebra K A] [Semiring A']
    [Algebra K A'] [Semiring B] [Algebra K B] [Semiring B'] [Algebra K B'] [Semiring C]
    [Algebra K C] [Semiring C'] [Algebra K C'] (g : B →ₐ[K] C) (g' : B' →ₐ[K] C')
    (f : A →ₐ[K] B) (f' : A' →ₐ[K] B') (z : A ⊗[K] A') :
    Algebra.TensorProduct.map g g' (Algebra.TensorProduct.map f f' z) =
      Algebra.TensorProduct.map (g.comp f) (g'.comp f') z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

variable [CharZero K]

/-- Classes of positive degree vanish when all strands are deleted. -/
theorem cable_empty_of_mem_degreePart (f : Fin 0 → Fin n) {d : ℕ} (hd : 1 ≤ d)
    {x : ArrowAlgebra K n} (hx : x ∈ ArrowAlgebra.degreePart K n d) : cable K f x = 0 := by
  refine (LinearMap.eqOn_span (f := (cable K f).toLinearMap) (g := 0) ?_)
    (degreePart_le_products K d hx)
  rintro _ ⟨l, hl, -, rfl⟩
  change cable K f (factorProd l) = 0
  rcases l with _ | ⟨e, l⟩
  · have h : 0 = d := hl.2.2
    omega
  · rw [factorProd_cons, map_mul, cable_empty_eq_zero f (connected_le_connected
      (fun i hi => absurd hi (Finset.notMem_empty i)) _ (hl.1 e (List.mem_cons_self ..))),
      zero_mul]

/-! ### Cabled polynomials -/

omit [CharZero K] in
/-- The coefficient of a word in a cabled polynomial is that of its image. -/
theorem repr_cablePoly (f : Fin m → Fin n) {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ gradedPart K (Fin n) d) (w : List (Fin m)) (hw : w.length = d) :
    (basisFreeMonoid K (Fin m)).repr (cablePoly K f p) (FreeMonoid.ofList w) =
      (basisFreeMonoid K (Fin n)).repr p (FreeMonoid.ofList (w.map f)) := by
  have hd : GradedCompletion.component (gradedPart K (Fin n)) d
      (FreeAlgebra.lift K KV.Ass.gen p) = p := by
    rw [KV.Ass.component_lift_gen_of_mem hp, if_pos rfl]
  have h := KV.Ass.coeff_subst_strandSum (fun j => some (f j))
    (FreeAlgebra.lift K KV.Ass.gen p : KV.Ass K (Fin n)) w
  rw [if_pos (show ∀ i ∈ w, (some (f i)).isSome = true from fun _ _ => rfl),
    show w.filterMap (fun j => some (f j)) = w.map f from congrFun List.filterMap_eq_map' w,
    KV.Ass.coeff_eq_repr_component, KV.Ass.coeff_eq_repr_component, List.length_map, hw,
    component_subst_strandSum, hd] at h
  exact h

omit [CharZero K] in
/-- A renamed polynomial has no word with another letter. -/
theorem repr_renameLetters_eq_zero (g : Fin n → Fin m) {d : ℕ} {p : FreeAlgebra K (Fin n)}
    (hp : p ∈ gradedPart K (Fin n) d) {w : List (Fin m)} {u : Fin m} (hu : u ∈ w)
    (hg : ∀ i, g i ≠ u) :
    (basisFreeMonoid K (Fin m)).repr (renameLetters K g p) (FreeMonoid.ofList w) = 0 := by
  rw [← AlgHom.toLinearMap_apply, map_eq_sum_repr _ hp, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [AlgHom.toLinearMap_apply, renameLetters_basis, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
  intro h
  rw [FreeMonoid.ofList.injective h] at hu
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hu
  exact hg i hi

/-- A wheel of a homogeneous polynomial through the sums over rotations of its coefficients. -/
theorem smul_wheelMap_eq {d : ℕ} {q : FreeAlgebra K (Fin n)} (hq : q ∈ gradedPart K (Fin n) d) :
    (d : K) • wheelMap K q = ∑ v : Fin d → Fin n, (∑ r ∈ Finset.range d,
      (basisFreeMonoid K (Fin n)).repr q (FreeMonoid.ofList ((List.ofFn v).rotate r))) •
        wheelClass K (List.ofFn v) := by
  have hr : ∀ r, ∑ v : Fin d → Fin n, (basisFreeMonoid K (Fin n)).repr q
      (FreeMonoid.ofList ((List.ofFn v).rotate r)) • wheelClass K (List.ofFn v) =
        wheelMap K q := fun r => by
    rw [map_eq_sum_repr _ hq]
    refine Fintype.sum_bijective (rotateWord r) (bijective_rotateWord r) _ _ fun v => ?_
    rw [wheelMap_basis, ofFn_rotateWord, wheelClass_rotate]
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ => hr r, Finset.sum_const, Finset.card_range,
    Nat.cast_smul_eq_nsmul]

omit [CharZero K] in
/-- If the wheels of a cabled polynomial are the sum of those on either copy, the sums over
rotations of its coefficients vanish at the words whose lift uses both copies. -/
theorem sum_rotate_eq_zero_of_two_le_count (f : Fin m → Fin n) (g g' : Fin n → Fin m)
    {i : Fin n} {u u' : Fin m} (hu' : f u' = i) (hgu : ∀ j, g' j ≠ u) (hgu' : ∀ j, g j ≠ u')
    (up : Fin n → Fin m) (hup : ∀ j, f (up j) = j) (hupi : up i = u) {d : ℕ} (hd : 2 ≤ d)
    {q : FreeAlgebra K (Fin n)} (hq : q ∈ gradedPart K (Fin n) d)
    (h : wheelMap K (cablePoly K f q - renameLetters K g q - renameLetters K g' q) = 0)
    (v : Fin d → Fin n) (hv : 2 ≤ (List.ofFn v).count i) :
    ∑ r ∈ Finset.range d,
      (basisFreeMonoid K (Fin n)).repr q (FreeMonoid.ofList ((List.ofFn v).rotate r)) = 0 := by
  obtain ⟨a, b, hab, ha⟩ : ∃ a b, List.ofFn v = a ++ i :: b ∧ i ∈ a := by
    obtain ⟨a, b, hab⟩ := List.append_of_mem (List.count_pos_iff.1 (show 0 < (List.ofFn v).count i
      by omega))
    by_cases ha : i ∈ a
    · exact ⟨a, b, hab, ha⟩
    · have hb : i ∈ b := List.count_pos_iff.1 (by
        rw [hab, List.count_append, List.count_eq_zero.2 ha, List.count_cons_self] at hv
        omega)
      obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem hb
      exact ⟨a ++ i :: b₁, b₂, by rw [hab]; simp, by simp⟩
  set w := a.map up ++ u' :: b.map up with hw
  have hwu : u ∈ w := List.mem_append_left _ (hupi ▸ List.mem_map_of_mem ha)
  have hwu' : u' ∈ w := List.mem_append_right _ (List.mem_cons_self ..)
  have hmap : w.map f = List.ofFn v := by
    rw [hab, hw, List.map_append, List.map_cons, List.map_map, List.map_map, hu']
    simp [Function.comp_def, hup]
  have hlen : w.length = d := by rw [← List.length_map (f := f), hmap, List.length_ofFn]
  subst hlen
  have h0 := ArrowAlgebra.sum_rotate_eq_zero_of_wheelMap_eq_zero hd
    (Submodule.sub_mem _ (Submodule.sub_mem _ (cablePoly_mem_gradedPart f hq)
      (renameLetters_mem_gradedPart g hq)) (renameLetters_mem_gradedPart g' hq)) h
    (fun j => w[(j : ℕ)])
  rw [List.ofFn_getElem] at h0
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h0
  rw [map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply,
    repr_renameLetters_eq_zero g hq (List.mem_rotate.2 hwu') hgu',
    repr_renameLetters_eq_zero g' hq (List.mem_rotate.2 hwu) hgu, sub_zero, sub_zero,
    repr_cablePoly f hq _ (List.length_rotate _ _), List.map_rotate, hmap]

omit [CharZero K] in
/-- The trees and wheels of two sides of an equation. -/
theorem trees_eq_and_wheels_eq {d : ℕ} (hd : 1 ≤ d) {a b : Fin n → FreeAlgebra K (Fin n)}
    {f g : FreeAlgebra K (Fin n)} (ha : ∀ j, a j ∈ gradedPart K (Fin n) d)
    (hb : ∀ j, b j ∈ gradedPart K (Fin n) d) (hf : f ∈ gradedPart K (Fin n) d)
    (hg : g ∈ gradedPart K (Fin n) d)
    (h : (∑ j, treeMap K j (a j)) + wheelMap K f = (∑ j, treeMap K j (b j)) + wheelMap K g) :
    a = b ∧ wheelMap K (f - g) = 0 := by
  have hne : (1 : FreeMonoid (Fin n)).length ≠ d := by
    rw [show (1 : FreeMonoid (Fin n)).length = 0 from rfl]
    omega
  have e : ∑ j, treeMap K j (a j - b j) + wheelMap K (f - g) = 0 := by
    simp only [map_sub, Finset.sum_sub_distrib]
    rw [sub_add_sub_comm, h, sub_self]
  have hj : ∀ j, a j - b j = 0 := ArrowAlgebra.eq_zero_of_sum_treeMap_add_wheelMap_eq_zero
    (fun j => FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Submodule.sub_mem _ (ha j) (hb j)) hne)
    (FreeAlgebra.repr_eq_zero_of_mem_gradedPart (Submodule.sub_mem _ hf hg) hne) e
  refine ⟨funext fun j => sub_eq_zero.1 (hj j), ?_⟩
  simpa [hj] using e

omit [CharZero K] in
/-- A homogeneous polynomial of positive degree vanishes at zero. -/
theorem lift_zero_eq_zero {A : Type*} [Ring A] [Algebra K A] {d : ℕ} (hd : 1 ≤ d)
    {p : FreeAlgebra K (Fin n)} (hp : p ∈ gradedPart K (Fin n) d) :
    FreeAlgebra.lift K (fun _ => (0 : A)) p = 0 := by
  rw [← AlgHom.toLinearMap_apply, map_eq_sum_repr _ hp]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [AlgHom.toLinearMap_apply, FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply,
    FreeMonoid.toList_ofList, map_list_prod, List.map_map]
  rcases d with _ | e
  · omega
  · rw [List.ofFn_succ, List.map_cons, List.prod_cons, Function.comp_apply,
      FreeAlgebra.lift_ι_apply, zero_mul, smul_zero]

/-! ### One strand -/

/-- An additive class of positive degree on one strand is primitive. -/
theorem mem_connected_of_additive_one {d : ℕ} {x : ArrowAlgebra K 1}
    (hx : x ∈ ArrowAlgebra.degreePart K 1 d)
    (h : cable K (![0, 0] : Fin 2 → Fin 1) x =
      placeHom K ![0] (by decide) x + placeHom K ![1] (by decide) x) :
    x ∈ connected K (∅ : Finset (Fin 1)) 0 d := by
  refine mem_connected_iff_comul.2 ⟨hx, ?_⟩
  set R : Fin 1 → Fin 2 := ![0]
  set R' : Fin 1 → Fin 2 := ![1]
  have hid : ∀ (g : Fin 1 → Fin 2), (cable K g).comp (cable K (![0, 0] : Fin 2 → Fin 1)) =
      AlgHom.id K (ArrowAlgebra K 1) := fun g => AlgHom.ext fun y => by
    rw [AlgHom.comp_apply, ArrowAlgebra.cable_cable,
      show (![0, 0] : Fin 2 → Fin 1) ∘ g = fun i => i from funext fun i => Subsingleton.elim _ _,
      ArrowAlgebra.cable_id]
    rfl
  have e := congrArg (fun z => Algebra.TensorProduct.map (cable K R) (cable K R') (comul K 2 z)) h
  simp only [comul_cable, comul_placeHom, map_add, map_map_tensor, hid] at e
  have h1 : (cable K R).comp (placeHom K (![0] : Fin 1 → Fin 2) (by decide)) =
      AlgHom.id K (ArrowAlgebra K 1) := AlgHom.ext fun y => by
    rw [AlgHom.comp_apply, cable_placeHom_eq_cable _ R (fun i => i) (by decide),
      ArrowAlgebra.cable_id]
    rfl
  have h2 : (cable K R').comp (placeHom K (![1] : Fin 1 → Fin 2) (by decide)) =
      AlgHom.id K (ArrowAlgebra K 1) := AlgHom.ext fun y => by
    rw [AlgHom.comp_apply, cable_placeHom_eq_cable _ R' (fun i => i) (by decide),
      ArrowAlgebra.cable_id]
    rfl
  have h3 : ∀ (g f : Fin 1 → Fin 2) (hf : Function.Injective f), (∀ r i, g r ≠ f i) →
      (cable K g).comp (placeHom K f hf) = (placeHom K (Fin.elim0 : Fin 0 → Fin 1)
        fun r => r.elim0).comp (cable K (Fin.elim0 : Fin 0 → Fin 1)) := fun g f hf hg =>
    AlgHom.ext fun y => cable_placeHom_of_forall_ne hf g hg y
  have hl : ∀ (φ : ArrowAlgebra K 0 →ₐ[K] ArrowAlgebra K 1) z,
      Algebra.TensorProduct.map (AlgHom.id K (ArrowAlgebra K 1))
        (φ.comp (cable K (Fin.elim0 : Fin 0 → Fin 1))) (comul K 1 z) =
          z ⊗ₜ[K] (1 : ArrowAlgebra K 1) := fun φ z => by
    rw [show Algebra.TensorProduct.map (AlgHom.id K (ArrowAlgebra K 1))
        (φ.comp (cable K (Fin.elim0 : Fin 0 → Fin 1))) (comul K 1 z) =
          Algebra.TensorProduct.map (AlgHom.id K (ArrowAlgebra K 1)) φ
            (Algebra.TensorProduct.map (AlgHom.id K (ArrowAlgebra K 1))
              (cable K (Fin.elim0 : Fin 0 → Fin 1)) (comul K 1 z)) by
        rw [map_map_tensor, AlgHom.id_comp], map_cable_empty_comul]
    simp
  have hr : ∀ (φ : ArrowAlgebra K 0 →ₐ[K] ArrowAlgebra K 1) z,
      Algebra.TensorProduct.map (φ.comp (cable K (Fin.elim0 : Fin 0 → Fin 1)))
        (AlgHom.id K (ArrowAlgebra K 1)) (comul K 1 z) =
          (1 : ArrowAlgebra K 1) ⊗ₜ[K] z := fun φ z => by
    rw [show Algebra.TensorProduct.map (φ.comp (cable K (Fin.elim0 : Fin 0 → Fin 1)))
        (AlgHom.id K (ArrowAlgebra K 1)) (comul K 1 z) =
          Algebra.TensorProduct.map φ (AlgHom.id K (ArrowAlgebra K 1))
            (Algebra.TensorProduct.map (cable K (Fin.elim0 : Fin 0 → Fin 1))
              (AlgHom.id K (ArrowAlgebra K 1)) (comul K 1 z)) by
        rw [map_map_tensor, AlgHom.id_comp], map_cable_empty_comul_left]
    simp
  rw [h1, h2, h3 R' ![0] (by decide) (by decide), h3 R ![1] (by decide) (by decide), hl, hr,
    Algebra.TensorProduct.map_id, AlgHom.id_apply] at e
  simpa using e

/-- An additive class of positive degree on one strand vanishes. -/
theorem eq_zero_of_additive_one_of_mem {d : ℕ} (hd : 1 ≤ d) {x : ArrowAlgebra K 1}
    (hx : x ∈ ArrowAlgebra.degreePart K 1 d)
    (h : cable K (![0, 0] : Fin 2 → Fin 1) x =
      placeHom K ![0] (by decide) x + placeHom K ![1] (by decide) x) : x = 0 := by
  obtain ⟨p, q, hp, hq, rfl⟩ := exists_treeMap_add_wheelMap (mem_connected_of_additive_one hx h)
  set f : Fin 2 → Fin 1 := ![0, 0]
  have hf : ∀ j, f j = 0 := fun j => Subsingleton.elim _ _
  rw [map_add, map_add, map_add, Fin.sum_univ_one, cable_treeMap f 0 (hp 0).1 (hp 0).2,
    cable_wheelMap, placeHom_treeMap (by decide), placeHom_treeMap (by decide),
    placeHom_wheelMap (by decide), placeHom_wheelMap (by decide), Finset.filter_true_of_mem
      (fun j _ => hf j), add_add_add_comm, ← map_add (wheelMap K)] at h
  have key := trees_eq_and_wheels_eq hd
    (a := fun _ => cablePoly K f (p 0))
    (b := ![renameLetters K ![0] (p 0), renameLetters K ![1] (p 0)])
    (fun _ => cablePoly_mem_gradedPart f (hp 0).2)
    (fun j => by fin_cases j <;> exact renameLetters_mem_gradedPart _ (hp 0).2)
    (cablePoly_mem_gradedPart f hq)
    (Submodule.add_mem _ (renameLetters_mem_gradedPart _ hq) (renameLetters_mem_gradedPart _ hq))
    (by simpa [Fin.sum_univ_two] using h)
  have hp0 : p 0 = 0 := by
    set φ : FreeAlgebra K (Fin 2) →ₐ[K] FreeAlgebra K (Fin 1) :=
      FreeAlgebra.lift K ![0, FreeAlgebra.ι K 0]
    have e := congrArg φ (congrFun key.1 0)
    have e1 : φ.comp (cablePoly K f) = AlgHom.id K (FreeAlgebra K (Fin 1)) :=
      FreeAlgebra.hom_ext (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp [φ, cablePoly_ι, Finset.filter_true_of_mem (fun j _ => hf j), Fin.sum_univ_two])
    have e2 : φ.comp (renameLetters K ![0]) = FreeAlgebra.lift K fun _ => 0 :=
      FreeAlgebra.hom_ext (funext fun i => by simp [φ, renameLetters])
    have f1 := AlgHom.congr_fun e1 (p 0)
    have f2 := AlgHom.congr_fun e2 (p 0)
    rw [AlgHom.comp_apply] at f1 f2
    rw [lift_zero_eq_zero hd (hp 0).2] at f2
    simp only [Matrix.cons_val_zero] at e
    rw [f1, f2] at e
    exact e
  rw [Fin.sum_univ_one, hp0, map_zero, zero_add]
  have hq0 : wheelMap K q = 0 := by
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · obtain rfl : d = 1 := by omega
      rw [map_eq_sum_repr _ hq]
      exact Finset.sum_eq_zero fun v _ => by
        rw [wheelMap_basis, List.ofFn_succ, List.ofFn_zero, wheelClass_singleton, smul_zero]
    · refine (smul_eq_zero.1 ((smul_wheelMap_eq hq).trans ?_)).resolve_left
        (Nat.cast_ne_zero.2 (by omega))
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [sum_rotate_eq_zero_of_two_le_count f ![0] ![1] (i := 0) (u := 0) (u' := 1) rfl
        (by decide) (by decide) ![0] (fun j => Subsingleton.elim _ _) rfl hd2 hq
        (by rw [sub_sub]; exact key.2) v, zero_smul]
      rw [show List.ofFn v = List.replicate d 0 from List.eq_replicate_iff.2
        ⟨List.length_ofFn, fun y _ => Subsingleton.elim _ _⟩, List.count_replicate_self]
      exact hd2
  exact hq0

omit [CharZero K] in
/-- A map that keeps the degree commutes with the projections to the degrees. -/
theorem degreeProj_map (φ : ArrowAlgebra K n →ₗ[K] ArrowAlgebra K m)
    (hφ : ∀ d, ∀ y ∈ ArrowAlgebra.degreePart K n d, φ y ∈ ArrowAlgebra.degreePart K m d)
    (p : ℕ) (x : ArrowAlgebra K n) :
    ArrowAlgebra.degreeProj K m p (φ x) = φ (ArrowAlgebra.degreeProj K n p x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    have hD : ArrowAlgebra.of K D ∈ ArrowAlgebra.degreePart K n D.degree :=
      Submodule.subset_span ⟨D, rfl, rfl⟩
    simp only [map_smul, ArrowAlgebra.degreeProj_of_mem hD,
      ArrowAlgebra.degreeProj_of_mem (hφ _ _ hD), apply_ite φ, map_zero]

omit [CharZero K] in
/-- A class all of whose terms vanish is zero. -/
theorem eq_zero_of_degreeProj {x : ArrowAlgebra K n}
    (h : ∀ p, ArrowAlgebra.degreeProj K n p x = 0) : x = 0 := by
  have key : ∀ y : ArrowAlgebra K n,
      ∃ N, ∀ M ≥ N, y = ∑ p ∈ Finset.range M, ArrowAlgebra.degreeProj K n p y := fun y => by
    induction y using ArrowAlgebra.induction_of with
    | h0 => exact ⟨0, fun M _ => by simp⟩
    | hadd a b ha hb =>
      obtain ⟨N, hN⟩ := ha
      obtain ⟨N', hN'⟩ := hb
      exact ⟨max N N', fun M hM => by
        simp only [map_add, Finset.sum_add_distrib, ← hN M (le_of_max_le_left hM),
          ← hN' M (le_of_max_le_right hM)]⟩
    | hof c D =>
      refine ⟨D.degree + 1, fun M hM => ?_⟩
      have hD : c • ArrowAlgebra.of K D ∈ ArrowAlgebra.degreePart K n D.degree :=
        Submodule.smul_mem _ c (Submodule.subset_span ⟨D, rfl, rfl⟩)
      simp only [ArrowAlgebra.degreeProj_of_mem hD, Finset.sum_ite_eq,
        Finset.mem_range, show D.degree < M by omega, if_true]
  obtain ⟨N, hN⟩ := key x
  rw [hN N le_rfl]
  exact Finset.sum_eq_zero fun p _ => h p

omit [CharZero K] in
/-- The term of a degree has this degree. -/
theorem degreeProj_mem (p : ℕ) (x : ArrowAlgebra K n) :
    ArrowAlgebra.degreeProj K n p x ∈ ArrowAlgebra.degreePart K n p := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hof c D =>
    have hD : c • ArrowAlgebra.of K D ∈ ArrowAlgebra.degreePart K n D.degree :=
      Submodule.smul_mem _ c (Submodule.subset_span ⟨D, rfl, rfl⟩)
    rw [ArrowAlgebra.degreeProj_of_mem hD]
    split_ifs with e
    exacts [e ▸ hD, Submodule.zero_mem _]

/-- **On one strand only `0` is additive.** -/
theorem eq_zero_of_additive_one {x : ArrowAlgebra K 1}
    (h : cable K (![0, 0] : Fin 2 → Fin 1) x =
      placeHom K ![0] (by decide) x + placeHom K ![1] (by decide) x) : x = 0 := by
  refine eq_zero_of_degreeProj fun p => ?_
  have hp : cable K (![0, 0] : Fin 2 → Fin 1) (ArrowAlgebra.degreeProj K 1 p x) =
      placeHom K ![0] (by decide) (ArrowAlgebra.degreeProj K 1 p x) +
        placeHom K ![1] (by decide) (ArrowAlgebra.degreeProj K 1 p x) := by
    have e := congrArg (ArrowAlgebra.degreeProj K 2 p) h
    rwa [map_add, ← AlgHom.toLinearMap_apply, ← AlgHom.toLinearMap_apply,
      ← AlgHom.toLinearMap_apply, degreeProj_map _ fun d y hy =>
        ArrowAlgebra.cable_mem_degreePart _ d hy, degreeProj_map _ fun d y hy =>
        ArrowAlgebra.placeHom_mem_degreePart ![0] (by decide) d y hy, degreeProj_map _ fun d y hy =>
        ArrowAlgebra.placeHom_mem_degreePart ![1] (by decide) d y hy] at e
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have e := mem_connected_of_additive_one (degreeProj_mem 0 x) hp
    rwa [connected_zero, Submodule.mem_bot] at e
  · exact eq_zero_of_additive_one_of_mem hp0 (degreeProj_mem p x) hp

/-! ### Two strands -/

section TwoStrands

variable {d : ℕ} {X : ArrowAlgebra K 2}
  (h₀ : cable K (![0, 0, 1] : Fin 3 → Fin 2) X =
    placeHom K ![0, 2] (by decide) X + placeHom K ![1, 2] (by decide) X)
  (h₁ : cable K (![0, 1, 1] : Fin 3 → Fin 2) X =
    placeHom K ![0, 1] (by decide) X + placeHom K ![0, 2] (by decide) X)

include h₀ h₁ in
omit [CharZero K] in
/-- Deleting one of the strands kills an additive class. -/
theorem cable_single_eq_zero_of_additive :
    cable K (![0] : Fin 1 → Fin 2) X = 0 ∧ cable K (![1] : Fin 1 → Fin 2) X = 0 := by
  constructor
  · have e := congrArg (cable K (![0] : Fin 1 → Fin 3)) h₁
    rw [map_add, ArrowAlgebra.cable_cable, cable_placeHom_eq_cable _ _ ![0] (by decide),
      cable_placeHom_eq_cable _ _ ![0] (by decide),
      show (![0, 1, 1] : Fin 3 → Fin 2) ∘ (![0] : Fin 1 → Fin 3) = ![0] by decide] at e
    exact left_eq_add.1 e
  · have e := congrArg (cable K (![2] : Fin 1 → Fin 3)) h₀
    rw [map_add, ArrowAlgebra.cable_cable, cable_placeHom_eq_cable _ _ ![1] (by decide),
      cable_placeHom_eq_cable _ _ ![1] (by decide),
      show (![0, 0, 1] : Fin 3 → Fin 2) ∘ (![2] : Fin 1 → Fin 3) = ![1] by decide] at e
    exact left_eq_add.1 e

omit [CharZero K] in
/-- Two cablings of the coproduct of a cabled class. -/
theorem map_cable_comul_cable {a b : ℕ} (f : Fin m → Fin n) (g : Fin a → Fin m)
    (g' : Fin b → Fin m) [CharZero K] (x : ArrowAlgebra K n) :
    Algebra.TensorProduct.map (cable K g) (cable K g') (comul K m (cable K f x)) =
      Algebra.TensorProduct.map (cable K (f ∘ g)) (cable K (f ∘ g')) (comul K n x) := by
  rw [comul_cable, map_map_tensor]
  congr 2 <;> exact AlgHom.ext fun y => ArrowAlgebra.cable_cable ..

omit [CharZero K] in
/-- Two cablings of the coproduct of a placed class. -/
theorem map_cable_comul_placeHom {a b a' b' : ℕ} {f : Fin n → Fin m} (hf : Function.Injective f)
    (g : Fin a → Fin m) (g' : Fin b → Fin m)
    {h : Fin a' → Fin a} (hh : Function.Injective h) (s : Fin a' → Fin n)
    {h' : Fin b' → Fin b} (hh' : Function.Injective h') (s' : Fin b' → Fin n)
    (c : ∀ r, g (h r) = f (s r)) (pb : ∀ j i, g j = f i → ∃ r, h r = j)
    (c' : ∀ r, g' (h' r) = f (s' r)) (pb' : ∀ j i, g' j = f i → ∃ r, h' r = j)
    (x : ArrowAlgebra K n) :
    Algebra.TensorProduct.map (cable K g) (cable K g') (comul K m (placeHom K f hf x)) =
      Algebra.TensorProduct.map (placeHom K h hh) (placeHom K h' hh')
        (Algebra.TensorProduct.map (cable K s) (cable K s') (comul K n x)) := by
  rw [comul_placeHom, map_map_tensor, map_map_tensor]
  congr 2
  · exact AlgHom.ext fun y => ArrowAlgebra.cable_placeHom hf hh g s c pb y
  · exact AlgHom.ext fun y => ArrowAlgebra.cable_placeHom hf hh' g' s' c' pb' y

omit [CharZero K] in
/-- Placing on all the strands in order changes nothing. -/
theorem placeHom_id_eq (h : Function.Injective fun i : Fin n => i) :
    placeHom K (fun i : Fin n => i) h = AlgHom.id K (ArrowAlgebra K n) :=
  AlgHom.ext fun y => ArrowAlgebra.placeHom_id h y

include h₀ in
/-- The parts of the coproduct that separate the two strands vanish, by additivity in the first
strand. -/
theorem map_cable_single_comul_eq_zero :
    Algebra.TensorProduct.map (cable K (![0] : Fin 1 → Fin 2)) (cable K (![1] : Fin 1 → Fin 2))
        (comul K 2 X) = 0 ∧
      Algebra.TensorProduct.map (cable K (![1] : Fin 1 → Fin 2)) (cable K (![0] : Fin 1 → Fin 2))
        (comul K 2 X) = 0 := by
  set L : ArrowAlgebra K 1 →ₗ[K] ArrowAlgebra K 2 :=
    (cable K (![0, 0] : Fin 2 → Fin 1)).toLinearMap -
      (placeHom K (![0] : Fin 1 → Fin 2) (by decide)).toLinearMap -
      (placeHom K (![1] : Fin 1 → Fin 2) (by decide)).toLinearMap with hL
  have hLi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun y hy =>
    eq_zero_of_additive_one (by
      rw [hL, LinearMap.sub_apply, LinearMap.sub_apply, sub_sub, sub_eq_zero] at hy
      exact hy)
  have hc00 : ∀ g : Fin 1 → Fin 2,
      (cable K (![0, 0] : Fin 2 → Fin 1)).comp (cable K g) = cable K (g ∘ ![0, 0]) := fun g =>
    AlgHom.ext fun y => ArrowAlgebra.cable_cable ..
  have hi : Function.Injective fun i : Fin 1 => i := fun _ _ h => h
  constructor
  · refine Module.Flat.rTensor_preserves_injective_linearMap L hLi ?_
    have e := congrArg (fun z => Algebra.TensorProduct.map (cable K (![0, 1] : Fin 2 → Fin 3))
      (cable K (![2] : Fin 1 → Fin 3)) (comul K 3 z)) h₀
    simp only [map_add] at e
    rw [map_cable_comul_cable,
      map_cable_comul_placeHom _ _ _ (h := ![0]) (by decide) ![0] hi ![1]
        (by decide) (by decide) (by decide) (by decide),
      map_cable_comul_placeHom _ _ _ (h := ![1]) (by decide) ![0] hi ![1]
        (by decide) (by decide) (by decide) (by decide),
      show (![0, 0, 1] : Fin 3 → Fin 2) ∘ (![0, 1] : Fin 2 → Fin 3) =
        (![0] : Fin 1 → Fin 2) ∘ ![0, 0] by decide,
      show (![0, 0, 1] : Fin 3 → Fin 2) ∘ (![2] : Fin 1 → Fin 3) = ![1] by decide,
      ← hc00, ← AlgHom.id_comp (cable K (![1] : Fin 1 → Fin 2)), ← map_map_tensor,
      placeHom_id_eq, AlgHom.id_comp] at e
    rw [map_zero, hL, LinearMap.rTensor_sub, LinearMap.rTensor_sub, LinearMap.sub_apply,
      LinearMap.sub_apply, sub_sub, sub_eq_zero]
    exact e
  · refine Module.Flat.lTensor_preserves_injective_linearMap L hLi ?_
    have e := congrArg (fun z => Algebra.TensorProduct.map (cable K (![2] : Fin 1 → Fin 3))
      (cable K (![0, 1] : Fin 2 → Fin 3)) (comul K 3 z)) h₀
    simp only [map_add] at e
    rw [map_cable_comul_cable,
      map_cable_comul_placeHom _ _ _ hi ![1] (h' := ![0]) (by decide) ![0]
        (by decide) (by decide) (by decide) (by decide),
      map_cable_comul_placeHom _ _ _ hi ![1] (h' := ![1]) (by decide) ![0]
        (by decide) (by decide) (by decide) (by decide),
      show (![0, 0, 1] : Fin 3 → Fin 2) ∘ (![0, 1] : Fin 2 → Fin 3) =
        (![0] : Fin 1 → Fin 2) ∘ ![0, 0] by decide,
      show (![0, 0, 1] : Fin 3 → Fin 2) ∘ (![2] : Fin 1 → Fin 3) = ![1] by decide,
      ← hc00, ← AlgHom.id_comp (cable K (![1] : Fin 1 → Fin 2)), ← map_map_tensor,
      placeHom_id_eq, AlgHom.id_comp] at e
    rw [map_zero, hL, LinearMap.lTensor_sub, LinearMap.lTensor_sub, LinearMap.sub_apply,
      LinearMap.sub_apply, sub_sub, sub_eq_zero]
    exact e

omit [CharZero K] in
/-- Deleting after placing the other strand deletes both. -/
theorem cable_single_comp_placeHom_single :
    (cable K (![0] : Fin 1 → Fin 2)).comp (placeHom K (![1] : Fin 1 → Fin 2) (by decide)) =
      (placeHom K (Fin.elim0 : Fin 0 → Fin 1) fun r => r.elim0).comp
        (cable K (Fin.elim0 : Fin 0 → Fin 1)) :=
  AlgHom.ext fun y =>
    cable_placeHom_of_forall_ne (f := ![1]) (by decide) (![0] : Fin 1 → Fin 2) (by decide) y

include h₀ h₁ in
/-- **An additive class is primitive.** -/
theorem mem_connected_of_additive (hX : X ∈ ArrowAlgebra.degreePart K 2 d) :
    X ∈ connected K (∅ : Finset (Fin 2)) 0 d := by
  refine mem_connected_iff_comul.2 ⟨hX, ?_⟩
  obtain ⟨z₁, z₂⟩ := map_cable_single_comul_eq_zero h₀
  set c₀ : ArrowAlgebra K 2 →ₐ[K] ArrowAlgebra K 1 := cable K ![0]
  set c₁ : ArrowAlgebra K 2 →ₐ[K] ArrowAlgebra K 1 := cable K ![1]
  set p₀ : ArrowAlgebra K 1 →ₐ[K] ArrowAlgebra K 2 := placeHom K ![0] (by decide)
  set p₁ : ArrowAlgebra K 1 →ₐ[K] ArrowAlgebra K 2 := placeHom K ![1] (by decide)
  set I := AlgHom.id K (ArrowAlgebra K 2)
  have hi : Function.Injective fun i : Fin 2 => i := fun _ _ h => h
  have hcid : cable K (fun i : Fin 2 => i) = I := AlgHom.ext ArrowAlgebra.cable_id
  have e₀ := congrArg (fun z => Algebra.TensorProduct.map (cable K (![0, 2] : Fin 2 → Fin 3))
      (cable K (![1, 2] : Fin 2 → Fin 3)) (comul K 3 z)) h₀
  simp only [map_add] at e₀
  rw [map_cable_comul_cable,
    map_cable_comul_placeHom _ _ _ hi (fun i => i) (h' := ![1]) (by decide) ![1]
      (by decide) (by decide) (by decide) (by decide),
    map_cable_comul_placeHom _ _ _ (h := ![1]) (by decide) ![1] hi (fun i => i)
      (by decide) (by decide) (by decide) (by decide),
    show (![0, 0, 1] : Fin 3 → Fin 2) ∘ (![0, 2] : Fin 2 → Fin 3) = fun i => i by decide,
    show (![0, 0, 1] : Fin 3 → Fin 2) ∘ (![1, 2] : Fin 2 → Fin 3) = fun i => i by decide,
    hcid, Algebra.TensorProduct.map_id, AlgHom.id_apply, placeHom_id_eq, map_map_tensor,
    map_map_tensor, AlgHom.id_comp] at e₀
  have e₁ := congrArg (fun z => Algebra.TensorProduct.map (cable K (![0, 1] : Fin 2 → Fin 3))
      (cable K (![0, 2] : Fin 2 → Fin 3)) (comul K 3 z)) h₁
  simp only [map_add] at e₁
  rw [map_cable_comul_cable,
    map_cable_comul_placeHom _ _ _ hi (fun i => i) (h' := ![0]) (by decide) ![0]
      (by decide) (by decide) (by decide) (by decide),
    map_cable_comul_placeHom _ _ _ (h := ![0]) (by decide) ![0] hi (fun i => i)
      (by decide) (by decide) (by decide) (by decide),
    show (![0, 1, 1] : Fin 3 → Fin 2) ∘ (![0, 1] : Fin 2 → Fin 3) = fun i => i by decide,
    show (![0, 1, 1] : Fin 3 → Fin 2) ∘ (![0, 2] : Fin 2 → Fin 3) = fun i => i by decide,
    hcid, Algebra.TensorProduct.map_id, AlgHom.id_apply, placeHom_id_eq, map_map_tensor,
    map_map_tensor, AlgHom.id_comp] at e₁
  -- deleting the first strand on either side of `e₀`
  have hε : (p₀.comp c₀).comp (p₁.comp c₁) =
      (placeHom K (Fin.elim0 : Fin 0 → Fin 2) fun r => r.elim0).comp
        (cable K (Fin.elim0 : Fin 0 → Fin 2)) := AlgHom.ext fun y => by
    simp only [AlgHom.comp_apply, p₀, p₁, c₀, c₁]
    rw [show cable K (![0] : Fin 1 → Fin 2) (placeHom K (![1] : Fin 1 → Fin 2) (by decide)
        (cable K ![1] y)) = _ from AlgHom.congr_fun cable_single_comp_placeHom_single _,
      AlgHom.comp_apply, ArrowAlgebra.cable_cable]
    refine (ArrowAlgebra.placeHom_placeHom (Fin.elim0 : Fin 0 → Fin 1) _ ![0] _ _).trans ?_
    rw [Subsingleton.elim ((![1] : Fin 1 → Fin 2) ∘ (Fin.elim0 : Fin 0 → Fin 1)) Fin.elim0]
    congr 2
    exact Subsingleton.elim _ _
  have hrl : Algebra.TensorProduct.map I ((placeHom K (Fin.elim0 : Fin 0 → Fin 2)
      fun r => r.elim0).comp (cable K (Fin.elim0 : Fin 0 → Fin 2))) (comul K 2 X) =
        X ⊗ₜ[K] (1 : ArrowAlgebra K 2) := by
    rw [← AlgHom.id_comp I, ← map_map_tensor, map_cable_empty_comul]
    simp
  have hlr : Algebra.TensorProduct.map ((placeHom K (Fin.elim0 : Fin 0 → Fin 2)
      fun r => r.elim0).comp (cable K (Fin.elim0 : Fin 0 → Fin 2))) I (comul K 2 X) =
        (1 : ArrowAlgebra K 2) ⊗ₜ[K] X := by
    rw [← AlgHom.id_comp I, ← map_map_tensor, map_cable_empty_comul_left]
    simp
  have h10 : Algebra.TensorProduct.map (p₁.comp c₁) (p₀.comp c₀) (comul K 2 X) = 0 := by
    rw [← map_map_tensor, z₂, map_zero]
  have h01 : Algebra.TensorProduct.map (p₀.comp c₀) (p₁.comp c₁) (comul K 2 X) = 0 := by
    rw [← map_map_tensor, z₁, map_zero]
  have a₁ := congrArg (Algebra.TensorProduct.map I (p₀.comp c₀)) e₀
  rw [map_add, map_map_tensor, map_map_tensor, AlgHom.id_comp, AlgHom.id_comp, hε,
    AlgHom.comp_id, hrl, h10, add_zero] at a₁
  have a₂ := congrArg (Algebra.TensorProduct.map (p₀.comp c₀) I) e₀
  rw [map_add, map_map_tensor, map_map_tensor, AlgHom.id_comp, AlgHom.id_comp, hε,
    AlgHom.comp_id, hlr, h01, zero_add] at a₂
  rw [e₁, a₁, a₂]

omit [CharZero K] in
/-- A Lie polynomial of degree at least two vanishes when one of two letters is sent to zero. -/
theorem lift_single_letter_eq_zero (hd : 2 ≤ d) {p : FreeAlgebra K (Fin 2)}
    (hl : p ∈ liePolynomials K 2) (hp : p ∈ gradedPart K (Fin 2) d) (i : Fin 2) :
    FreeAlgebra.lift K (fun j => if j = i then FreeAlgebra.ι K i else 0) p = 0 := by
  set ψ : FreeAlgebra K (Fin 2) →ₐ[K] FreeAlgebra K (Fin 2) :=
    FreeAlgebra.lift K fun j => if j = i then FreeAlgebra.ι K i else 0
  obtain ⟨c, hc⟩ : ∃ c : K, ψ p = c • FreeAlgebra.ι K i := by
    clear hp
    induction hl using LieSubalgebra.lieSpan_induction with
    | mem p hp =>
      obtain ⟨j, rfl⟩ := hp
      by_cases hj : j = i
      · exact ⟨1, by simp [ψ, hj]⟩
      · exact ⟨0, by simp [ψ, hj]⟩
    | zero => exact ⟨0, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨c, hc⟩ := hp
      obtain ⟨c', hc'⟩ := hq
      exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
    | smul a p _ hp =>
      obtain ⟨c, hc⟩ := hp
      exact ⟨a * c, by rw [map_smul, hc, smul_smul]⟩
    | lie p q _ _ hp hq =>
      obtain ⟨c, hc⟩ := hp
      obtain ⟨c', hc'⟩ := hq
      exact ⟨0, by
        rw [Ring.lie_def, map_sub, map_mul, map_mul, hc, hc', smul_mul_smul_comm,
          smul_mul_smul_comm, mul_comm c', sub_self, zero_smul]⟩
  have hmem : ψ p ∈ gradedPart K (Fin 2) d :=
    KV.lift_mem_of_mem_gradedPart (fun j => ⟨if j = i then FreeAlgebra.ι K i else 0, by
      split_ifs
      exacts [FreeAlgebra.ι_mem_gradedPart_one i, Submodule.zero_mem _]⟩) hp
  have hne : (FreeMonoid.ofList [i]).length ≠ d := by
    rw [show (FreeMonoid.ofList [i]).length = 1 from rfl]
    omega
  have h0 := FreeAlgebra.repr_eq_zero_of_mem_gradedPart hmem hne
  rw [hc, ← FreeMonoid.lift_eval_of (FreeAlgebra.ι K) i, ← FreeMonoid.ofList_singleton,
    ← FreeAlgebra.basisFreeMonoid_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h0
  rw [hc, h0, zero_smul]

include h₀ h₁ in
/-- An additive class of degree at least two is a wheel, whose sums over rotations vanish at
the words with a letter twice. -/
theorem exists_wheelMap_of_additive (hd : 2 ≤ d) (hX : X ∈ ArrowAlgebra.degreePart K 2 d) :
    ∃ q ∈ gradedPart K (Fin 2) d, X = wheelMap K q ∧ ∀ (i : Fin 2) (v : Fin d → Fin 2),
      2 ≤ (List.ofFn v).count i → ∑ r ∈ Finset.range d,
        (basisFreeMonoid K (Fin 2)).repr q
          (FreeMonoid.ofList ((List.ofFn v).rotate r)) = 0 := by
  obtain ⟨p, q, hp, hq, rfl⟩ :=
    exists_treeMap_add_wheelMap (mem_connected_of_additive h₀ h₁ hX)
  set f : Fin 3 → Fin 2 := ![0, 0, 1]
  set f' : Fin 3 → Fin 2 := ![0, 1, 1]
  set g01 : Fin 2 → Fin 3 := ![0, 1]
  set g02 : Fin 2 → Fin 3 := ![0, 2]
  set g12 : Fin 2 → Fin 3 := ![1, 2]
  have hc : ∀ j, (p j) ∈ liePolynomials K 2 ∧ p j ∈ gradedPart K (Fin 2) d := hp
  have hr : ∀ g : Fin 2 → Fin 3, renameLetters K g q ∈ gradedPart K (Fin 3) d := fun g =>
    renameLetters_mem_gradedPart g hq
  have e₀ := h₀
  have e₁ := h₁
  simp only [map_add, Fin.sum_univ_two, cable_treeMap _ _ (hp _).1 (hp _).2,
    cable_wheelMap, placeHom_treeMap (show Function.Injective (![0, 1] : Fin 2 → Fin 3) by decide),
    placeHom_treeMap (show Function.Injective (![0, 2] : Fin 2 → Fin 3) by decide),
    placeHom_treeMap (show Function.Injective (![1, 2] : Fin 2 → Fin 3) by decide),
    placeHom_wheelMap (show Function.Injective (![0, 1] : Fin 2 → Fin 3) by decide),
    placeHom_wheelMap (show Function.Injective (![0, 2] : Fin 2 → Fin 3) by decide),
    placeHom_wheelMap (show Function.Injective (![1, 2] : Fin 2 → Fin 3) by decide),
    show Finset.univ.filter (fun j => f j = 0) = ({0, 1} : Finset (Fin 3)) by decide,
    show Finset.univ.filter (fun j => f j = 1) = ({2} : Finset (Fin 3)) by decide,
    show Finset.univ.filter (fun j => f' j = 0) = ({0} : Finset (Fin 3)) by decide,
    show Finset.univ.filter (fun j => f' j = 1) = ({1, 2} : Finset (Fin 3)) by decide,
    Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide),
    Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide), Finset.sum_singleton] at e₀ e₁
  have k₀ := trees_eq_and_wheels_eq (K := K) (d := d) (by omega)
    (a := ![cablePoly K f (p 0), cablePoly K f (p 0), cablePoly K f (p 1)])
    (b := ![renameLetters K g02 (p 0), renameLetters K g12 (p 0),
      renameLetters K g02 (p 1) + renameLetters K g12 (p 1)])
    (fun j => by fin_cases j <;> exact cablePoly_mem_gradedPart f (hp _).2)
    (fun j => by
      fin_cases j
      · exact renameLetters_mem_gradedPart g02 (hp 0).2
      · exact renameLetters_mem_gradedPart g12 (hp 0).2
      · exact Submodule.add_mem _ (renameLetters_mem_gradedPart g02 (hp 1).2)
          (renameLetters_mem_gradedPart g12 (hp 1).2))
    (cablePoly_mem_gradedPart f hq) (Submodule.add_mem _ (hr g02) (hr g12))
    (by
      simp only [Fin.sum_univ_three, map_add, g02, g12, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e₀ ⊢
      rw [e₀]
      abel)
  have k₁ := trees_eq_and_wheels_eq (K := K) (d := d) (by omega)
    (a := ![cablePoly K f' (p 0), cablePoly K f' (p 1), cablePoly K f' (p 1)])
    (b := ![renameLetters K g01 (p 0) + renameLetters K g02 (p 0), renameLetters K g01 (p 1),
      renameLetters K g02 (p 1)])
    (fun j => by fin_cases j <;> exact cablePoly_mem_gradedPart f' (hp _).2)
    (fun j => by
      fin_cases j
      · exact Submodule.add_mem _ (renameLetters_mem_gradedPart g01 (hp 0).2)
          (renameLetters_mem_gradedPart g02 (hp 0).2)
      · exact renameLetters_mem_gradedPart g01 (hp 1).2
      · exact renameLetters_mem_gradedPart g02 (hp 1).2)
    (cablePoly_mem_gradedPart f' hq) (Submodule.add_mem _ (hr g01) (hr g02))
    (by
      simp only [Fin.sum_univ_three, map_add, g01, g02, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e₁ ⊢
      refine Eq.trans ?_ (e₁.trans ?_) <;> abel)
  have hp0 : p 0 = 0 := by
    set φ : FreeAlgebra K (Fin 3) →ₐ[K] FreeAlgebra K (Fin 2) :=
      FreeAlgebra.lift K ![0, FreeAlgebra.ι K 0, FreeAlgebra.ι K 1] with hφ
    have e := congrArg φ (congrFun k₀.1 0)
    have e1 : φ.comp (cablePoly K f) = AlgHom.id K (FreeAlgebra K (Fin 2)) :=
      FreeAlgebra.hom_ext (funext fun i => by
        fin_cases i <;> simp [φ, f, cablePoly_ι, Finset.sum_filter, Fin.sum_univ_three])
    have e2 : φ.comp (renameLetters K g02) =
        FreeAlgebra.lift K fun j => if j = (1 : Fin 2) then FreeAlgebra.ι K (1 : Fin 2) else 0 :=
      FreeAlgebra.hom_ext (funext fun i => by
        fin_cases i <;> simp [φ, g02, renameLetters])
    have f1 := AlgHom.congr_fun e1 (p 0)
    have f2 := AlgHom.congr_fun e2 (p 0)
    rw [AlgHom.comp_apply] at f1 f2
    simp only [Matrix.cons_val_zero] at e
    rw [f1, f2, lift_single_letter_eq_zero hd (hp 0).1 (hp 0).2 1] at e
    exact e
  have hp1 : p 1 = 0 := by
    set φ : FreeAlgebra K (Fin 3) →ₐ[K] FreeAlgebra K (Fin 2) :=
      FreeAlgebra.lift K ![FreeAlgebra.ι K 0, FreeAlgebra.ι K 1, 0] with hφ
    have e := congrArg φ (congrFun k₁.1 2)
    have e1 : φ.comp (cablePoly K f') = AlgHom.id K (FreeAlgebra K (Fin 2)) :=
      FreeAlgebra.hom_ext (funext fun i => by
        fin_cases i <;> simp [φ, f', cablePoly_ι, Finset.sum_filter, Fin.sum_univ_three])
    have e2 : φ.comp (renameLetters K g02) =
        FreeAlgebra.lift K fun j => if j = (0 : Fin 2) then FreeAlgebra.ι K (0 : Fin 2) else 0 :=
      FreeAlgebra.hom_ext (funext fun i => by
        fin_cases i <;> simp [φ, g02, renameLetters])
    have f1 := AlgHom.congr_fun e1 (p 1)
    have f2 := AlgHom.congr_fun e2 (p 1)
    rw [AlgHom.comp_apply] at f1 f2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e
    rw [f1, f2, lift_single_letter_eq_zero hd (hp 1).1 (hp 1).2 0] at e
    exact e
  refine ⟨q, hq, by simp [hp0, hp1], fun i v hv => ?_⟩
  fin_cases i
  · exact sum_rotate_eq_zero_of_two_le_count f g02 g12 (u := 0) (u' := 1) (by decide) (by decide)
      (by decide) ![0, 2] (by decide) (by decide) hd hq (by rw [sub_sub]; exact k₀.2) v hv
  · exact sum_rotate_eq_zero_of_two_le_count f' g02 g01 (u := 2) (u' := 1) (by decide)
      (by decide) (by decide) ![0, 2] (by decide) (by decide) hd hq
      (by rw [sub_sub, add_comm]; exact k₁.2) v hv

include h₀ h₁ in
/-- **An additive class of degree at least three vanishes.** -/
theorem eq_zero_of_additive (hd : 3 ≤ d) (hX : X ∈ ArrowAlgebra.degreePart K 2 d) : X = 0 := by
  obtain ⟨q, hq, rfl, hS⟩ := exists_wheelMap_of_additive h₀ h₁ (by omega) hX
  refine (smul_eq_zero.1 ((smul_wheelMap_eq hq).trans ?_)).resolve_left
    (Nat.cast_ne_zero.2 (by omega))
  refine Finset.sum_eq_zero fun v _ => ?_
  have hc : (List.ofFn v).count 0 + (List.ofFn v).count 1 = d := by
    have h : ∀ l : List (Fin 2), l.count 0 + l.count 1 = l.length := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => fin_cases a <;> simp <;> omega
    rw [h, List.length_ofFn]
  rcases Nat.lt_or_ge ((List.ofFn v).count 0) 2 with h | h
  · rw [hS 1 v (by omega), zero_smul]
  · rw [hS 0 v h, zero_smul]

include h₀ h₁ in
/-- **An additive class of degree two is the wheel with one spoke on each strand.** -/
theorem exists_eq_smul_wheelClass_of_additive (hX : X ∈ ArrowAlgebra.degreePart K 2 2) :
    ∃ c : K, X = c • wheelClass K [0, 1] := by
  obtain ⟨q, hq, rfl, hS⟩ := exists_wheelMap_of_additive h₀ h₁ le_rfl hX
  suffices h : (2 : K) • wheelMap K q ∈ Submodule.span K {wheelClass K ([0, 1] : List (Fin 2))} by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨2⁻¹ * c, by rw [mul_smul, hc, inv_smul_smul₀ (two_ne_zero' K)]⟩
  have h2q := smul_wheelMap_eq hq
  rw [Nat.cast_ofNat] at h2q
  rw [h2q]
  refine Submodule.sum_mem _ fun v _ => ?_
  have hv : List.ofFn v = [v 0, v 1] := by simp
  by_cases h : v 0 = v 1
  · rw [hS (v 0) v (by rw [hv, h]; simp), zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    have h2 : ∀ a b : Fin 2, a ≠ b →
        [a, b] = [0, 1] ∨ [a, b] = ([0, 1] : List (Fin 2)).rotate 1 := by
      decide
    rw [hv]
    rcases h2 _ _ h with e | e
    · rw [e]
      exact Submodule.mem_span_singleton_self _
    · rw [e, wheelClass_rotate]
      exact Submodule.mem_span_singleton_self _

end TwoStrands

end StrandWords

end WFoamB
