import Canon.Other.Proofs.Lemmas.FiniteType.Series.GroupLike
import Canon.Other.Proofs.Lemmas.FiniteType.Series.TangentialDerivation
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The Lie algebra of tangential derivations

Tangential derivations form a module and, by the commutator of derivations, a Lie algebra. A
tangential derivation is determined by the derivation of series it defines, the degree of its
coordinates bounds the degree it raises, and the simplicial and coproduct maps `pullback` are
homomorphisms of Lie algebras, intertwined by the substitution of sums of variables.

## Main results

* `Canon.TangentialDerivation.toEnd_injective`
* `Canon.TangentialDerivation.toEnd_lie`
* `Canon.TangentialDerivation.toEnd_pullback_mergeSeries`
* `Canon.TangentialDerivation.pullback_lie`
-/

namespace Canon

noncomputable section

open GradedCompletion FreeSeries Finset

attribute [local instance] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {X Y : Type*}

namespace FreeSeries

theorem lift_var_mem_degreeGE {k : ℕ} {a : FreeAlgebra R X} (ha : a ∈ freeGrading R X k) :
    FreeAlgebra.lift R (var : X → FreeSeries R X) a ∈ degreeGE k := fun m hm => by
  rw [component_lift_var ha, if_neg (by omega)]

/-- Linear maps of series that preserve the degree filtration agree when they agree on
polynomials. -/
theorem linearMap_ext_of_degreeGE {F G : FreeSeries R X →ₗ[R] FreeSeries R Y}
    (hF : ∀ k s, s ∈ degreeGE k → F s ∈ degreeGE k) (hG : ∀ k s, s ∈ degreeGE k → G s ∈ degreeGE k)
    (h : ∀ a, F (FreeAlgebra.lift R (var : X → FreeSeries R X) a) =
      G (FreeAlgebra.lift R (var : X → FreeSeries R X) a)) : F = G := by
  refine LinearMap.ext fun s => GradedCompletion.ext fun n => ?_
  have hp : F (truncation n s) = G (truncation n s) := by
    simp only [truncation, map_sum, h]
  have h1 := hF _ _ (sub_truncation_mem n s) n n.lt_succ_self
  have h2 := hG _ _ (sub_truncation_mem n s) n n.lt_succ_self
  rw [map_sub, map_sub, sub_eq_zero] at h1 h2
  rw [h1, h2, hp]

/-- Derivations along one homomorphism of algebras that preserve the degree filtration agree
when they agree at the variables. -/
theorem derivation_ext {F G : FreeSeries R X →ₗ[R] FreeSeries R Y}
    (φ : FreeSeries R X →ₐ[R] FreeSeries R Y)
    (hF : ∀ k s, s ∈ degreeGE k → F s ∈ degreeGE k) (hG : ∀ k s, s ∈ degreeGE k → G s ∈ degreeGE k)
    (hFm : ∀ a b, F (a * b) = φ a * F b + F a * φ b)
    (hGm : ∀ a b, G (a * b) = φ a * G b + G a * φ b) (h : ∀ i, F (var i) = G (var i)) : F = G := by
  have h1 : F 1 = G 1 := by
    have e1 := hFm 1 1
    have e2 := hGm 1 1
    simp only [mul_one, one_mul, map_one] at e1 e2
    rw [left_eq_add.mp e1, left_eq_add.mp e2]
  refine linearMap_ext_of_degreeGE hF hG fun a => ?_
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
  | grade1 i => simpa using h i
  | mul a b ha hb => rw [map_mul, hFm, hGm, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem component_zero_of_mem_lieSeries {a : FreeSeries R X} (ha : a ∈ lieSeries R X) :
    component 0 a = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : R, component 0 a = algebraMap R _ r := by
    have h := component_mem 0 a
    rw [freeGrading, Submodule.pow_zero] at h
    obtain ⟨r, hr⟩ := Submodule.mem_one.mp h
    exact ⟨r, hr.symm⟩
  have hz : ∀ b ∈ lieWords R X, FreeAlgebra.lift R (fun _ : X => (0 : R)) b = 0 := by
    intro b hb
    refine LieSubalgebra.lieSpan_induction
      (p := fun b _ => FreeAlgebra.lift R (fun _ : X => (0 : R)) b = 0) R ?_ ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨i, rfl⟩; simp
    · simp
    · intro _ _ _ _ h1 h2; simp [h1, h2]
    · intro r _ _ h1; simp [h1]
    · intro _ _ _ _ h1 h2; simp [LieRing.of_associative_ring_bracket, h1, h2]
  have h := hz _ (mem_lieSeries.mp ha 0)
  rw [hr, AlgHom.commutes] at h
  rw [hr, show r = 0 from h, map_zero]

theorem commutator_mem_lieSeries {a b : FreeSeries R X} (ha : a ∈ lieSeries R X)
    (hb : b ∈ lieSeries R X) : a * b - b * a ∈ lieSeries R X := by
  refine mem_lieSeries.mpr fun k => ?_
  rw [map_sub, component_mul, component_mul,
    ← Nat.sum_antidiagonal_swap (f := fun p => component p.1 b * component p.2 a),
    ← sum_sub_distrib]
  exact Submodule.sum_mem (lieWords R X).toSubmodule fun p _ =>
    lie_mem_lieWords (mem_lieSeries.mp ha _) (mem_lieSeries.mp hb _)

theorem coeff_cons_var_mul [Fintype X] (i : X) (w : List X) (a : FreeSeries R X) :
    coeff (i :: w) (var i * a) = coeff w a := by
  classical
  rw [coeff_mul, sum_eq_single 1]
  · simp [coeff_var]
  · intro j hj hne
    rw [coeff_var, if_neg, zero_mul]
    intro h
    have := congrArg List.length h
    simp at this hj
    omega
  · simp

/-- A Lie series has no coefficient at a power of a letter, apart from the letter itself. -/
theorem coeff_replicate_of_mem_lieSeries [Fintype X] {a : FreeSeries R X}
    (ha : a ∈ lieSeries R X) (i : X) {k : ℕ} (hk : k ≠ 1) :
    coeff (List.replicate k i) a = 0 := by
  classical
  let φ : FreeAlgebra R X →ₐ[R] Polynomial R :=
    FreeAlgebra.lift R fun j => if j = i then Polynomial.X else 0
  have hlie : ∀ b ∈ lieWords R X, ∀ m, m ≠ 1 → (φ b).coeff m = 0 := by
    intro b hb
    refine LieSubalgebra.lieSpan_induction (p := fun b _ => ∀ m, m ≠ 1 → (φ b).coeff m = 0)
      R ?_ ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨j, rfl⟩ m hm
      simp only [φ, FreeAlgebra.lift_ι_apply]
      split_ifs <;> simp [Polynomial.coeff_X, Ne.symm hm]
    · simp
    · intro _ _ _ _ h1 h2 m hm; simp [h1 m hm, h2 m hm]
    · intro r _ _ h1 m hm; simp [h1 m hm]
    · intro _ _ _ _ _ _ m _
      rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, mul_comm, sub_self]
      simp
  have hword : ∀ w : List X, φ (wordProd w) =
      if w = List.replicate w.length i then Polynomial.X ^ w.length else 0 := by
    intro w
    induction w with
    | nil => simp [wordProd]
    | cons j l ih =>
      have hx : (wordProd (j :: l) : FreeAlgebra R X) = FreeAlgebra.ι R j * wordProd l := by
        simp [wordProd]
      rw [hx, map_mul, ih]
      by_cases hj : j = i <;> simp [φ, hj, List.replicate_succ, pow_succ']
  have h := hlie _ (mem_lieSeries.mp ha k) k hk
  rw [component_eq_sum, map_sum, Polynomial.finsetSum_coeff, sum_eq_single fun _ => i] at h
  · simpa [hword, List.ofFn_const] using h
  · intro f _ hf
    rw [map_smul, hword, if_neg, smul_zero, Polynomial.coeff_zero]
    intro e
    refine hf (funext fun j => ?_)
    have := congrArg (fun l => l[(j : ℕ)]?) e
    simpa [List.getElem?_replicate, j.isLt] using this
  · simp

theorem eq_zero_of_var_mul_eq_mul_var [Fintype X] {a : FreeSeries R X}
    (ha : a ∈ lieSeries R X) {i : X} (hi : coeff [i] a = 0) (h : var i * a = a * var i) :
    a = 0 := by
  classical
  suffices key : ∀ (l : List X) (m : ℕ), coeff (List.replicate m i ++ l) a = 0 by
    exact ext_coeff fun w => by simpa using key w 0
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro m
    rw [List.append_nil]
    by_cases hm : m = 1
    · subst hm; simpa using hi
    · exact coeff_replicate_of_mem_lieSeries ha i hm
  | append_singleton l j ih =>
    intro m
    rw [← List.append_assoc]
    have e := congrArg (coeff (i :: (List.replicate m i ++ l) ++ [j])) h
    rw [coeff_append_singleton_mul_var, List.cons_append, coeff_cons_var_mul] at e
    rw [e]
    split_ifs
    · simpa [List.replicate_succ] using ih (m + 1)
    · rfl

end FreeSeries

namespace TangentialDerivation

variable {l m n : ℕ}

instance : Add (TangentialDerivation R n) :=
  ⟨fun u v => ⟨u.coord + v.coord, fun i => add_mem (u.coord_mem i) (v.coord_mem i), fun i => by
    simp [u.coeff_self, v.coeff_self]⟩⟩

instance : Neg (TangentialDerivation R n) :=
  ⟨fun u => ⟨-u.coord, fun i => neg_mem (u.coord_mem i), fun i => by simp [u.coeff_self]⟩⟩

instance : Sub (TangentialDerivation R n) :=
  ⟨fun u v => ⟨u.coord - v.coord, fun i => sub_mem (u.coord_mem i) (v.coord_mem i), fun i => by
    simp [u.coeff_self, v.coeff_self]⟩⟩

instance {S : Type*} [SMul S R] [SMul S (FreeSeries R (Fin n))]
    [IsScalarTower S R (FreeSeries R (Fin n))] : SMul S (TangentialDerivation R n) :=
  ⟨fun c u => ⟨c • u.coord, fun i => by
    rw [Pi.smul_apply, ← one_smul R (u.coord i), ← smul_assoc]
    exact Submodule.smul_mem _ _ (u.coord_mem i), fun i => by
    rw [Pi.smul_apply, ← one_smul R (u.coord i), ← smul_assoc, map_smul, u.coeff_self,
      smul_zero]⟩⟩

@[simp] theorem coord_zero : (0 : TangentialDerivation R n).coord = 0 := rfl

@[simp] theorem coord_add (u v : TangentialDerivation R n) :
    (u + v).coord = u.coord + v.coord := rfl

@[simp] theorem coord_neg (u : TangentialDerivation R n) : (-u).coord = -u.coord := rfl

@[simp] theorem coord_sub (u v : TangentialDerivation R n) :
    (u - v).coord = u.coord - v.coord := rfl

@[simp] theorem coord_smul {S : Type*} [SMul S R] [SMul S (FreeSeries R (Fin n))]
    [IsScalarTower S R (FreeSeries R (Fin n))] (c : S) (u : TangentialDerivation R n) :
    (c • u).coord = c • u.coord := rfl

theorem coord_injective :
    Function.Injective (coord : TangentialDerivation R n → Fin n → FreeSeries R (Fin n)) :=
  fun _ _ h => TangentialDerivation.ext h

instance : AddCommGroup (TangentialDerivation R n) :=
  coord_injective.addCommGroup _ coord_zero coord_add coord_neg coord_sub
    (fun u c => coord_smul c u) (fun u c => coord_smul c u)

/-- The coordinates of a tangential derivation, as an additive map. -/
def coordHom : TangentialDerivation R n →+ Fin n → FreeSeries R (Fin n) where
  toFun := coord
  map_zero' := coord_zero
  map_add' := coord_add

instance : Module R (TangentialDerivation R n) :=
  coord_injective.module R coordHom coord_smul

theorem toEnd_mem_degreeGE_self (u : TangentialDerivation R n) (k : ℕ)
    (s : FreeSeries R (Fin n)) (hs : s ∈ degreeGE k) : u.toEnd s ∈ degreeGE k :=
  fun i hi => u.raisesDegree_toEnd k s hs i (by omega)

@[simp]
theorem toEnd_add (u v : TangentialDerivation R n) : (u + v).toEnd = u.toEnd + v.toEnd :=
  derivation_ext (AlgHom.id R _) (fun k s => (u + v).toEnd_mem_degreeGE_self k s)
    (fun k s hs => add_mem (u.toEnd_mem_degreeGE_self k s hs) (v.toEnd_mem_degreeGE_self k s hs))
    (fun a b => (u + v).toEnd_mul a b)
    (fun a b => by simp [toEnd_mul, mul_add, add_mul]; abel)
    fun i => by simp [toEnd_var, mul_add, add_mul]; abel

@[simp]
theorem toEnd_smul (c : R) (u : TangentialDerivation R n) : (c • u).toEnd = c • u.toEnd :=
  derivation_ext (AlgHom.id R _) (fun k s => (c • u).toEnd_mem_degreeGE_self k s)
    (fun k s hs => Submodule.smul_mem _ c (u.toEnd_mem_degreeGE_self k s hs))
    (fun a b => (c • u).toEnd_mul a b)
    (fun a b => by simp [toEnd_mul, smul_add])
    fun i => by simp [toEnd_var, smul_sub]

/-- The derivation of series, as a linear map. -/
def toEndHom : TangentialDerivation R n →ₗ[R] Module.End R (FreeSeries R (Fin n)) where
  toFun := toEnd
  map_add' := toEnd_add
  map_smul' := toEnd_smul

@[simp]
theorem toEnd_zero : (0 : TangentialDerivation R n).toEnd = 0 :=
  toEndHom.map_zero

@[simp]
theorem toEnd_neg (u : TangentialDerivation R n) : (-u).toEnd = -u.toEnd :=
  map_neg (toEndHom (R := R) (n := n)) u

@[simp]
theorem toEnd_sub (u v : TangentialDerivation R n) : (u - v).toEnd = u.toEnd - v.toEnd :=
  map_sub (toEndHom (R := R) (n := n)) u v

theorem toEnd_injective :
    Function.Injective (toEnd : TangentialDerivation R n → Module.End R (FreeSeries R (Fin n))) :=
  fun u v h => by
    refine TangentialDerivation.ext (funext fun i => sub_eq_zero.mp ?_)
    have e : (u - v).toEnd (var i) = 0 := by simp [h]
    rw [toEnd_var, sub_eq_zero] at e
    exact eq_zero_of_var_mul_eq_mul_var ((u - v).coord_mem i) ((u - v).coeff_self i) e

theorem toEnd_mem_lieSeries (u : TangentialDerivation R n) {s : FreeSeries R (Fin n)}
    (hs : s ∈ lieSeries R (Fin n)) : u.toEnd s ∈ lieSeries R (Fin n) := by
  have key : ∀ a ∈ lieWords R (Fin n),
      FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) a ∈ lieSeries R (Fin n) ∧
        u.toEnd (FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) a) ∈
          lieSeries R (Fin n) := by
    intro a ha
    refine LieSubalgebra.lieSpan_induction (p := fun a _ =>
      FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) a ∈ lieSeries R (Fin n) ∧
        u.toEnd (FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) a) ∈
          lieSeries R (Fin n)) R ?_ ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩
      rw [FreeAlgebra.lift_ι_apply, toEnd_var]
      exact ⟨var_mem_lieSeries i,
        commutator_mem_lieSeries (var_mem_lieSeries i) (u.coord_mem i)⟩
    · simp
    · intro a b _ _ ha hb
      simp only [map_add]
      exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    · intro r a _ ha
      simp only [map_smul]
      exact ⟨Submodule.smul_mem _ r ha.1, Submodule.smul_mem _ r ha.2⟩
    · intro a b _ _ ha hb
      rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, map_sub, toEnd_mul,
        toEnd_mul]
      refine ⟨commutator_mem_lieSeries ha.1 hb.1, ?_⟩
      convert add_mem (commutator_mem_lieSeries ha.1 hb.2) (commutator_mem_lieSeries ha.2 hb.1)
        using 1
      abel
  refine mem_lieSeries.mpr fun k => ?_
  have h := u.toEnd_mem_degreeGE_self _ _ (sub_truncation_mem k s) k k.lt_succ_self
  rw [map_sub, map_sub, sub_eq_zero] at h
  rw [h, truncation, map_sum]
  exact mem_lieSeries.mp (Submodule.sum_mem _ fun j _ => (key _ (mem_lieSeries.mp hs j)).2) k

/-! ### The degree filtration -/

/-- The tangential derivations whose coordinates start in degree `k` or higher. -/
def filtration (k : ℕ) : Submodule R (TangentialDerivation R n) where
  carrier := {u | ∀ i, u.coord i ∈ degreeGE k}
  add_mem' hu hv i := add_mem (hu i) (hv i)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hu i := Submodule.smul_mem _ c (hu i)

theorem mem_filtration {k : ℕ} {u : TangentialDerivation R n} :
    u ∈ filtration k ↔ ∀ i, u.coord i ∈ degreeGE k := Iff.rfl

theorem filtration_antitone : Antitone (filtration (R := R) (n := n)) :=
  fun _ _ h _ hu i j hj => hu i j (hj.trans_le h)

theorem mem_filtration_one (u : TangentialDerivation R n) : u ∈ filtration 1 :=
  fun i => mem_degreeGE_one.mpr (component_zero_of_mem_lieSeries (u.coord_mem i))

theorem eq_zero_of_forall_mem_filtration {u : TangentialDerivation R n}
    (h : ∀ k, u ∈ filtration k) : u = 0 :=
  TangentialDerivation.ext (funext fun i => GradedCompletion.ext fun k => by
    simpa using h (k + 1) i k k.lt_succ_self)

/-- A derivation with coordinates of degree at least `k` raises the degree by `k`. -/
theorem toEnd_mem_degreeGE {k j : ℕ} {u : TangentialDerivation R n} (hu : u ∈ filtration k)
    {s : FreeSeries R (Fin n)} (hs : s ∈ degreeGE j) : u.toEnd s ∈ degreeGE (j + k) := by
  have hw : ∀ w : List (Fin n),
      u.toEnd (FreeAlgebra.lift R (var : Fin n → FreeSeries R (Fin n)) (wordProd w)) ∈
        degreeGE (w.length + k) := by
    intro w
    induction w with
    | nil =>
      have h1 : u.toEnd 1 = 0 := by simpa using u.toEnd_mul 1 1
      simp [wordProd, h1]
    | cons i l ih =>
      have hx : (wordProd (i :: l) : FreeAlgebra R (Fin n)) = FreeAlgebra.ι R i * wordProd l := by
        simp [wordProd]
      have hv : (var i : FreeSeries R (Fin n)) ∈ degreeGE 1 :=
        mem_degreeGE_one.mpr (component_zero_var i)
      have hl := lift_var_mem_degreeGE (R := R) (wordProd_mem l)
      rw [hx, map_mul, toEnd_mul, FreeAlgebra.lift_ι_apply, toEnd_var, List.length_cons]
      refine add_mem ?_ ?_
      · have := mul_mem_degreeGE hv ih
        rwa [show 1 + (l.length + k) = l.length + 1 + k by omega] at this
      · have h2 := mul_mem_degreeGE hv (hu i)
        have h3 := mul_mem_degreeGE (hu i) hv
        rw [add_comm k 1] at h3
        have := mul_mem_degreeGE (sub_mem h2 h3) hl
        rwa [show 1 + k + l.length = l.length + 1 + k by omega] at this
  intro d hd
  have h := u.toEnd_mem_degreeGE_self _ _ (sub_truncation_mem d s) d d.lt_succ_self
  rw [map_sub, map_sub, sub_eq_zero] at h
  rw [h, truncation, map_sum, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rcases lt_or_ge i j with hi | hi
  · simp [hs i hi]
  · have hc := component_mem i s
    rw [freeGrading_eq_span] at hc
    revert hc
    generalize component i s = a
    intro ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl, rfl⟩ := hy
      exact hw w d (by omega)
    | zero => simp
    | add y z _ _ hy hz => simp [hy, hz]
    | smul r y _ hy => simp [hy]

/-! ### The bracket -/

/-- The bracket, with coordinates `u(bᵢ) - v(aᵢ) + [aᵢ, bᵢ]`. -/
instance : Bracket (TangentialDerivation R n) (TangentialDerivation R n) :=
  ⟨fun u v =>
    { coord := fun i => u.toEnd (v.coord i) - v.toEnd (u.coord i) +
        (u.coord i * v.coord i - v.coord i * u.coord i)
      coord_mem := fun i => add_mem
        (sub_mem (u.toEnd_mem_lieSeries (v.coord_mem i)) (v.toEnd_mem_lieSeries (u.coord_mem i)))
        (commutator_mem_lieSeries (u.coord_mem i) (v.coord_mem i))
      coeff_self := fun i => by
        have hu := u.mem_filtration_one i
        have hv := v.mem_filtration_one i
        have e1 := u.raisesDegree_toEnd 1 _ hv 1 (by omega)
        have e2 := v.raisesDegree_toEnd 1 _ hu 1 (by omega)
        have e3 := mul_mem_degreeGE hu hv 1 (by omega)
        have e4 := mul_mem_degreeGE hv hu 1 (by omega)
        simp [coeff, map_sub, e1, e2, e3, e4] }⟩

theorem coord_lie (u v : TangentialDerivation R n) (i : Fin n) :
    ⁅u, v⁆.coord i = u.toEnd (v.coord i) - v.toEnd (u.coord i) +
      (u.coord i * v.coord i - v.coord i * u.coord i) := rfl

theorem toEnd_lie (u v : TangentialDerivation R n) :
    ⁅u, v⁆.toEnd = u.toEnd * v.toEnd - v.toEnd * u.toEnd := by
  refine derivation_ext (AlgHom.id R _) (fun k s => ⁅u, v⁆.toEnd_mem_degreeGE_self k s)
    (fun k s hs => sub_mem (u.toEnd_mem_degreeGE_self k _ (v.toEnd_mem_degreeGE_self k s hs))
      (v.toEnd_mem_degreeGE_self k _ (u.toEnd_mem_degreeGE_self k s hs)))
    (fun a b => ⁅u, v⁆.toEnd_mul a b) (fun a b => ?_) fun i => ?_
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, toEnd_mul, map_add, AlgHom.coe_id,
      id_eq, mul_sub, sub_mul]
    abel
  · simp only [LinearMap.sub_apply, Module.End.mul_apply, toEnd_var, map_sub, toEnd_mul,
      coord_lie, mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
    abel

instance : LieRing (TangentialDerivation R n) where
  add_lie u v w := toEnd_injective <| by simp [toEnd_lie, add_mul, mul_add]; abel
  lie_add u v w := toEnd_injective <| by simp [toEnd_lie, add_mul, mul_add]; abel
  lie_self u := toEnd_injective <| by
    rw [toEnd_lie, toEnd_zero]
    exact LinearMap.ext fun s => by simp
  leibniz_lie u v w := toEnd_injective <| by
    simp only [toEnd_add, toEnd_lie]
    refine LinearMap.ext fun s => ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_sub]
    abel

instance : LieAlgebra R (TangentialDerivation R n) where
  lie_smul c u v := toEnd_injective <| by
    refine LinearMap.ext fun s => ?_
    simp [toEnd_lie, smul_sub]

theorem lie_mem_filtration {j k : ℕ} {u v : TangentialDerivation R n} (hu : u ∈ filtration j)
    (hv : v ∈ filtration k) : ⁅u, v⁆ ∈ filtration (j + k) := fun i => by
  rw [coord_lie]
  refine add_mem (sub_mem ?_ (toEnd_mem_degreeGE hv (hu i)))
    (sub_mem (mul_mem_degreeGE (hu i) (hv i)) ?_)
  · rw [add_comm j k]; exact toEnd_mem_degreeGE hu (hv i)
  · rw [add_comm j k]; exact mul_mem_degreeGE (hv i) (hu i)

/-! ### Simplicial and coproduct maps -/

theorem mergeSeries_mem_degreeGE (f : Fin m → Option (Fin n)) (k : ℕ) (s : FreeSeries R (Fin n))
    (hs : s ∈ degreeGE k) : mergeSeries f s ∈ degreeGE k := fun j hj => by
  simp [mergeSeries, hs j hj]

theorem mergeSeries_var_eq_sum (f : Fin m → Option (Fin n)) (j : Fin n) :
    mergeSeries f (var j : FreeSeries R (Fin n)) = ∑ i with f i = some j, var i := by
  refine GradedCompletion.ext fun k => ?_
  rw [mergeSeries, component_map, component_var]
  split_ifs with h <;> simp [mergeHom, component_var, h]

theorem mergeSeries_mergeSeries (f : Fin m → Option (Fin n)) (g : Fin l → Option (Fin m))
    (s : FreeSeries R (Fin n)) :
    mergeSeries g (mergeSeries f s) = mergeSeries (fun i => (g i).bind f) s := by
  refine AlgHom.congr_fun (algHom_ext_of_degreeGE (F := (mergeSeries g).comp (mergeSeries f))
    (fun k a ha => mergeSeries_mem_degreeGE g k _ (mergeSeries_mem_degreeGE f k a ha))
    (fun k a ha => mergeSeries_mem_degreeGE _ k a ha) fun j => ?_) s
  simp only [AlgHom.comp_apply, mergeSeries_var_eq_sum, map_sum]
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Option.bind_eq_some_iff, and_comm]
  · intro a _ b _ hab
    simp only [Function.onFun, disjoint_left, mem_filter, mem_univ, true_and]
    exact fun i h1 h2 => hab (Option.some_inj.mp (h1.symm.trans h2))

theorem coord_pullback_of_some {f : Fin m → Option (Fin n)} (u : TangentialDerivation R n)
    {i : Fin m} {j : Fin n} (h : f i = some j) :
    (u.pullback f).coord i = mergeSeries f (u.coord j) := by
  simp [pullback, h]

theorem coord_pullback_of_none {f : Fin m → Option (Fin n)} (u : TangentialDerivation R n)
    {i : Fin m} (h : f i = none) : (u.pullback f).coord i = 0 := by
  simp [pullback, h]

theorem toEnd_pullback_mergeSeries (f : Fin m → Option (Fin n)) (u : TangentialDerivation R n)
    (s : FreeSeries R (Fin n)) :
    (u.pullback f).toEnd (mergeSeries f s) = mergeSeries f (u.toEnd s) := by
  have h := derivation_ext (mergeSeries f)
    (F := (u.pullback f).toEnd ∘ₗ (mergeSeries f).toLinearMap)
    (G := (mergeSeries f).toLinearMap ∘ₗ u.toEnd)
    (fun k a ha => (u.pullback f).toEnd_mem_degreeGE_self k _ (mergeSeries_mem_degreeGE f k a ha))
    (fun k a ha => mergeSeries_mem_degreeGE f k _ (u.toEnd_mem_degreeGE_self k a ha))
    (fun a b => by simp [toEnd_mul]) (fun a b => by simp [toEnd_mul]) fun j => ?_
  · exact LinearMap.congr_fun h s
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toEnd_var, map_sub, map_mul,
      mergeSeries_var_eq_sum, map_sum, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_filter] at hi
    rw [coord_pullback_of_some u hi.2]

theorem pullback_add (f : Fin m → Option (Fin n)) (u v : TangentialDerivation R n) :
    (u + v).pullback f = u.pullback f + v.pullback f :=
  TangentialDerivation.ext <| funext fun i => by
    cases h : f i <;> simp [pullback, h]

theorem pullback_smul (f : Fin m → Option (Fin n)) (c : R) (u : TangentialDerivation R n) :
    (c • u).pullback f = c • u.pullback f :=
  TangentialDerivation.ext <| funext fun i => by
    cases h : f i <;> simp [pullback, h]

theorem pullback_lie (f : Fin m → Option (Fin n)) (u v : TangentialDerivation R n) :
    ⁅u, v⁆.pullback f = ⁅u.pullback f, v.pullback f⁆ :=
  TangentialDerivation.ext <| funext fun i => by
    rw [coord_lie]
    cases h : f i with
    | none => simp [coord_pullback_of_none _ h]
    | some j =>
      simp only [coord_pullback_of_some _ h, coord_lie, map_add, map_sub, map_mul,
        toEnd_pullback_mergeSeries]

/-- A simplicial or coproduct map, as a homomorphism of Lie algebras. -/
def pullbackHom (f : Fin m → Option (Fin n)) :
    TangentialDerivation R n →ₗ⁅R⁆ TangentialDerivation R m where
  toFun := pullback f
  map_add' := pullback_add f
  map_smul' := pullback_smul f
  map_lie' {u v} := pullback_lie f u v

@[simp]
theorem pullbackHom_apply (f : Fin m → Option (Fin n)) (u : TangentialDerivation R n) :
    pullbackHom f u = u.pullback f := rfl

theorem pullback_mem_filtration (f : Fin m → Option (Fin n)) {k : ℕ}
    {u : TangentialDerivation R n} (hu : u ∈ filtration k) : u.pullback f ∈ filtration k :=
  fun i => by
    cases h : f i with
    | none => simp [coord_pullback_of_none _ h]
    | some j =>
      rw [coord_pullback_of_some _ h]
      exact mergeSeries_mem_degreeGE f k _ (hu j)

theorem pullback_pullback (f : Fin m → Option (Fin n)) (g : Fin l → Option (Fin m))
    (u : TangentialDerivation R n) :
    (u.pullback f).pullback g = u.pullback fun i => (g i).bind f :=
  TangentialDerivation.ext <| funext fun i => by
    cases hg : g i with
    | none => simp [pullback, hg]
    | some j =>
      cases hf : f j with
      | none => simp [pullback, hg, hf]
      | some a => simp [pullback, hg, hf, mergeSeries_mergeSeries]

end TangentialDerivation

end

end Canon
