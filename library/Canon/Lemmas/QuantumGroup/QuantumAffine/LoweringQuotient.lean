/-
The radical of the module of lowering words and the action of the quantum affine algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringWord
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumLoop.Serre
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The quantum affine algebra acts on the lowering words modulo the radical

The radical consists of the vectors all whose raising strings have no component at the empty word.
Modulo it all defining relations hold: the quadratic relation of the lowering modes commutes with
the raising modes, the Serre relation of the lowering modes follows from the block criterion, and
that of the raising modes holds on the words by the same criterion on the dual space.

## Main declarations

* `LoweringWord.radical`, `LoweringWord.preserving`, `LoweringWord.onQuotient`.
* `LoweringWord.toEnd`: the algebra map to the endomorphisms of the quotient.
-/

namespace QuantumGroup

namespace QuantumAffine

namespace LoweringWord

open Module

section preserving

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The operators that preserve a subspace. -/
def preserving (N : Submodule ℂ V) : Subalgebra ℂ (Module.End ℂ V) where
  carrier := {f | ∀ y ∈ N, f y ∈ N}
  mul_mem' hf hg y hy := hf _ (hg y hy)
  add_mem' hf hg y hy := N.add_mem (hf y hy) (hg y hy)
  algebraMap_mem' c y hy := by simpa using N.smul_mem c hy

/-- The operators that preserve a subspace act on the quotient. -/
noncomputable def onQuotient (N : Submodule ℂ V) :
    preserving N →ₐ[ℂ] Module.End ℂ (V ⧸ N) where
  toFun f := N.mapQ N f.1 fun y hy => f.2 y hy
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_mul' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_zero' := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_add' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  commutes' _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

/-- The action on classes. -/
@[simp]
theorem onQuotient_mk (N : Submodule ℂ V) (f : preserving N) (y : V) :
    onQuotient N f (Submodule.Quotient.mk y) = Submodule.Quotient.mk (f.1 y) :=
  rfl

/-- The transpose reverses products. -/
theorem dualMap_list_prod (L : List (Module.End ℂ V)) :
    (L.prod : Module.End ℂ V).dualMap = ((L.map LinearMap.dualMap).reverse).prod := by
  induction L with
  | nil => simp [Module.End.one_eq_id, LinearMap.dualMap_id]
  | cons f L ih =>
    rw [List.prod_cons, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      ← ih]
    rfl

end preserving

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (wt : I → ℤ) (η : I → ℤ → ℂ)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (e : Basis (List (I × ℤ)) ℂ V)

/-- The vectors all whose raising strings have no component at the empty word. -/
noncomputable def radical : Submodule ℂ V :=
  ⨅ s : List (I × ℤ),
    LinearMap.ker ((e.coord []).comp (QuantumLoop.raisingString (raise C q wt η e) s))

/-- The operators of the generators on the words. -/
noncomputable def gen : Gen I → Module.End ℂ V
  | .inl (s, i, r) => if s = 1 then raise C q wt η e i r else lower e i r
  | .inr (.inl (i, r)) => imag C q η e i r
  | .inr (.inr (.inl (s, i))) => kOp C q wt e s i
  | .inr (.inr (.inr _)) => 1

/-- The scalar `q_i ^ (-a_ij)` of the exchange relations. -/
noncomputable def exchangeScalar (i j : I) : ℂ :=
  ((qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ)

variable {C q wt η e}

/-- Membership in the radical. -/
theorem mem_radical {y : V} : y ∈ radical C q wt η e ↔
    ∀ s, e.coord [] (QuantumLoop.raisingString (raise C q wt η e) s y) = 0 := by
  simp [radical, Submodule.mem_iInf]

/-- The raising modes preserve the radical. -/
theorem raise_mem_preserving (p : I) (a : ℤ) :
    raise C q wt η e p a ∈ preserving (radical C q wt η e) := by
  intro y hy
  rw [mem_radical] at hy ⊢
  intro s
  simpa [QuantumLoop.raisingString, List.map_append, List.prod_append] using hy (s ++ [(p, a)])

omit [DecidableEq I] in
/-- The empty-word component of a lowered vector vanishes. -/
theorem coord_nil_lower (j : I) (l : ℤ) (y : V) : e.coord [] (lower e j l y) = 0 := by
  have h : (e.coord []).comp (lower e j l) = 0 := e.ext fun w => by simp [Basis.coord_apply]
  exact LinearMap.congr_fun h y

omit [DecidableEq I] in
/-- The empty-word component after a zero mode. -/
theorem coord_nil_kOp (s : ℤˣ) (i : I) (y : V) : e.coord [] (kOp C q wt e s i y) =
    ((qPow C q i ^ ((s : ℤ) * wt i) : ℂˣ) : ℂ) * e.coord [] y := by
  have h : (e.coord []).comp (kOp C q wt e s i) =
      ((qPow C q i ^ ((s : ℤ) * wt i) : ℂˣ) : ℂ) • e.coord [] := e.ext fun w => by
    rcases w with _ | ⟨x, w⟩ <;> simp [Basis.coord_apply]
  exact LinearMap.congr_fun h y

omit [DecidableEq I] in
/-- The empty-word component after `h_{i,r}`. -/
theorem coord_nil_imag (i : I) (r : ℤ) (y : V) :
    e.coord [] (imag C q η e i r y) = η i r * e.coord [] y := by
  have h : (e.coord []).comp (imag C q η e i r) = η i r • e.coord [] := e.ext fun w => by
    rcases w with _ | ⟨x, w⟩
    · simp [imag, imagWord, Basis.coord_apply]
    · have := coord_nil_lower (e := e) x.1 x.2 (imagWord C q η e i r w)
      simp [imag, imagWord, Basis.coord_apply] at this ⊢
      simp [this]
  exact LinearMap.congr_fun h y

/-- An operator that passes the raising modes up to shifts and scalars and acts at the empty-word
component by a scalar preserves the radical. -/
theorem mem_preserving_of_pass {f : Module.End ℂ V} {c : ℂ}
    (h0 : ∀ y, e.coord [] (f y) = c * e.coord [] y)
    (hpass : ∀ p a, ∃ (c₁ : ℂ) (c₂ : ℂ) (a' : ℤ), raise C q wt η e p a * f =
      c₁ • (f * raise C q wt η e p a) + c₂ • raise C q wt η e p a') :
    f ∈ preserving (radical C q wt η e) := by
  intro y hy
  rw [mem_radical]
  intro s
  induction s using List.reverseRecOn generalizing y with
  | nil => simpa [QuantumLoop.raisingString, h0] using Or.inr (mem_radical.1 hy [])
  | append_singleton s x ih =>
    obtain ⟨c₁, c₂, a', hx⟩ := hpass x.1 x.2
    have h1 := LinearMap.congr_fun hx y
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at h1
    rw [QuantumLoop.raisingString, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Module.End.mul_apply, h1, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul]
    rw [show e.coord [] ((s.map fun x => raise C q wt η e x.1 x.2).prod
        (f (raise C q wt η e x.1 x.2 y))) = 0 from ih _ (raise_mem_preserving _ _ y hy),
      show e.coord [] ((s.map fun x => raise C q wt η e x.1 x.2).prod
        (raise C q wt η e x.1 a' y)) = 0 from
          mem_radical.1 (raise_mem_preserving x.1 a' y hy) s]
    simp

/-- The zero modes preserve the radical. -/
theorem kOp_mem_preserving (s : ℤˣ) (i : I) :
    kOp C q wt e s i ∈ preserving (radical C q wt η e) :=
  mem_preserving_of_pass (fun y => coord_nil_kOp s i y) fun p a =>
    ⟨((qPow C q i ^ (-((s : ℤ) * C.cartan i p)) : ℂˣ) : ℂ), 0, a, by
      rw [zero_smul, add_zero, kOp_mul_raise, smul_smul, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, one_smul]⟩

/-- The `h`'s preserve the radical. -/
theorem imag_mem_preserving (i : I) (r : ℤ) :
    imag C q η e i r ∈ preserving (radical C q wt η e) :=
  mem_preserving_of_pass (fun y => coord_nil_imag i r y) fun p a =>
    ⟨1, -imagCoeff C q i p r, a + r, by rw [imag_mul_raise]; module⟩

/-- The `φ`'s preserve the radical. -/
theorem cartan_mem_preserving (s : ℤˣ) (i : I) (n : ℤ) :
    cartan C q wt η e s i n ∈ preserving (radical C q wt η e) :=
  cartan_mem_subalgebra _ kOp_mem_preserving imag_mem_preserving s i n

/-- The lowering modes preserve the radical. -/
theorem lower_mem_preserving (j : I) (l : ℤ) : lower e j l ∈ preserving (radical C q wt η e) := by
  intro y hy
  rw [mem_radical]
  intro s
  induction s using List.reverseRecOn generalizing y with
  | nil => simpa [QuantumLoop.raisingString] using coord_nil_lower (e := e) j l y
  | append_singleton s x ih =>
    have h := LinearMap.congr_fun (raise_mul_lower (C := C) (q := q) (wt := wt) (η := η) (e := e)
      x.1 j x.2 l) y
    simp only [Module.End.mul_apply, LinearMap.add_apply] at h
    rw [QuantumLoop.raisingString, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Module.End.mul_apply, h, map_add, map_add]
    rw [show e.coord [] ((s.map fun x => raise C q wt η e x.1 x.2).prod
      (lower e j l (raise C q wt η e x.1 x.2 y))) = 0 from ih _ (raise_mem_preserving _ _ y hy),
      zero_add]
    split_ifs
    · refine mem_radical.1 ((radical C q wt η e).smul_mem _ ?_) s
      exact (radical C q wt η e).sub_mem (cartan_mem_preserving 1 _ _ y hy)
        (cartan_mem_preserving (-1) _ _ y hy)
    · simp

/-- The generators preserve the radical. -/
theorem gen_mem_preserving (g : Gen I) :
    gen C q wt η e g ∈ preserving (radical C q wt η e) := by
  rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · simp only [gen]
    split_ifs
    exacts [raise_mem_preserving i r, lower_mem_preserving i r]
  exacts [imag_mem_preserving i r, kOp_mem_preserving s i, one_mem _]

/-- The powers of `c^{1/2}` act as the identity. -/
theorem lift_gen_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ (gen C q wt η e) (freeCPow n) = 1 := by
  unfold freeCPow
  split_ifs <;> simp [freeC, gen]

/-- The free `φ^s_{i,n}` acts as `φ^s_{i,n}`. -/
theorem lift_gen_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (gen C q wt η e) (freePhi C q s i n) = cartan C q wt η e s i n := by
  unfold freePhi cartan
  split_ifs
  · rw [map_mul, map_expCoeff]
    congr 1
    · simp [freeK, gen]
    · refine congrArg (fun G => QuantumLoop.expCoeff ℂ G _) (PowerSeries.ext fun m => ?_)
      by_cases hm : m = 0 <;> simp [imagSeries, hm, freeH, gen]
  · exact map_zero _

omit [DecidableEq I] in
/-- The exchange relation of `φ^s` with a lowering mode, as a move to the right. -/
theorem cartan_move_lower (i j : I) (m : ℕ) (l : ℤ) :
    cartan C q wt η e 1 i m * lower e j l = ∑ a ∈ Finset.range (m + 1),
        QuantumLoop.shiftCoeff (exchangeScalar C q i j) a •
          (lower e j (l + a) * cartan C q wt η e 1 i ((m - a : ℕ) : ℤ)) ∧
      cartan C q wt η e (-1) i (-(m : ℤ)) * lower e j l = ∑ a ∈ Finset.range (m + 1),
        QuantumLoop.shiftCoeff (exchangeScalar C q i j)⁻¹ a •
          (lower e j (l - a) * cartan C q wt η e (-1) i (-((m - a : ℕ) : ℤ))) := by
  constructor
  · exact QuantumLoop.move_of_exchange (φ := cartan C q wt η e 1 i) (x := lower e j)
      (fun n hn => if_neg (by simp; omega)) (fun n l => cartan_exchange_lower 1 i j n l) m l
  · have h := QuantumLoop.move_of_exchange (t := (exchangeScalar C q i j)⁻¹)
      (φ := fun n => cartan C q wt η e (-1) i (-n)) (x := fun n => lower e j (-n))
      (fun n hn => if_neg (by simp; omega)) (fun n k => ?_) m (-l)
    · simpa [sub_eq_add_neg, add_comm] using h
    have h := cartan_exchange_lower (C := C) (q := q) (wt := wt) (η := η) (e := e) (-1) i j
      (-n - 1) (-k - 1)
    rw [sub_add_cancel, sub_add_cancel] at h
    have hne : exchangeScalar C q i j ≠ 0 := Units.ne_zero _
    have h' := congrArg ((exchangeScalar C q i j)⁻¹ • ·) h
    simp only [exchangeScalar] at hne h' ⊢
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul] at h'
    rw [show -(k + 1) = -k - 1 by ring, show -(n + 1) = -n - 1 by ring]
    linear_combination (norm := module) -h'

omit [DecidableEq I] in
/-- The scalars of the exchange relations are symmetric. -/
theorem exchangeScalar_symm (i j : I) : exchangeScalar C q i j = exchangeScalar C q j i := by
  rw [exchangeScalar, exchangeScalar, zpow_neg, zpow_neg, qPow_zpow_cartan_symm]

/-- The transposed operators on the dual of the words satisfy the hypotheses of the block
criterion. -/
theorem isDetecting_dual :
    QuantumLoop.IsDetecting (exchangeScalar C q)
      (fun p => ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹)
      (fun j l => (lower e j l).dualMap) (fun p a => (raise C q wt η e p a).dualMap)
      (fun i m => (cartan C q wt η e 1 i m).dualMap)
      (fun i m => (cartan C q wt η e (-1) i (-(m : ℤ))).dualMap)
      (Dual.eval ℂ V (e [])) where
  B_symm := exchangeScalar_symm
  B_ne_zero _ _ := Units.ne_zero _
  θ_xm p a f := by simp [LinearMap.dualMap_apply]
  detect f hf := by
    refine e.ext fun w => ?_
    have key : ∀ s : List (I × ℤ),
        (QuantumLoop.raisingString (fun j l => (lower e j l).dualMap) s f : Dual ℂ V) (e []) =
          f (e s.reverse) := fun s => by
      induction s using List.reverseRecOn generalizing f with
      | nil => simp [QuantumLoop.raisingString]
      | append_singleton s x ih =>
        simp only [QuantumLoop.raisingString, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, Module.End.mul_apply, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        have h := ih ((lower e x.1 x.2).dualMap f) fun t => by
          have := hf (t ++ [x])
          simpa [QuantumLoop.raisingString, List.map_append, List.prod_append] using this
        simp only [QuantumLoop.raisingString] at h
        rw [h]
        simp [LinearMap.dualMap_apply]
    have h := hf w.reverse
    rw [Dual.eval_apply, key, List.reverse_reverse] at h
    simpa using h
  commutator i j a b := by
    have h := raise_mul_lower (C := C) (q := q) (wt := wt) (η := η) (e := e) j i b a
    refine LinearMap.ext fun f => LinearMap.ext fun y => ?_
    have hy := congrArg f (LinearMap.congr_fun h y)
    simp only [Module.End.mul_apply, LinearMap.add_apply, map_add] at hy
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.dualMap_apply]
    rw [hy, add_sub_cancel_left]
    rcases eq_or_ne j i with rfl | hij
    · simp only [if_true, LinearMap.smul_apply, map_smul, psi, LinearMap.sub_apply, map_sub,
        QuantumLoop.oneSided, add_comm a b, one_mul, neg_mul]
      congr 2
      · split_ifs with hn
        · rw [Int.toNat_of_nonneg hn]; rfl
        · simp [cartan, hn]
      · split_ifs with hn
        · rw [Int.toNat_of_nonneg hn, neg_neg]; rfl
        · rw [cartan, if_neg (by rw [Units.val_neg, Units.val_one]; omega)]
          simp
    · simp [hij, hij.symm]
  plus_move i j m l := by
    have h := QuantumLoop.move_of_exchange (t := exchangeScalar C q i j)
      (φ := fun n => (cartan C q wt η e 1 i n).dualMap)
      (x := fun l => (raise C q wt η e j l).dualMap)
      (fun n hn => LinearMap.ext fun f => by simp [cartan, not_le.2 hn, LinearMap.dualMap_apply']) (fun n k => ?_) m l
    · exact h
    have h := congrArg LinearMap.dualMap
      (cartan_exchange_raise (C := C) (q := q) (wt := wt) (η := η) (e := e) 1 i j n k)
    refine LinearMap.ext fun f => LinearMap.ext fun y => ?_
    have hy := congrArg (fun g : Module.End ℂ (Dual ℂ V) => (g f : Dual ℂ V) y) h
    have hne : ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    simp only [exchangeScalar, zpow_neg, Units.val_inv_eq_inv_val, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.mul_apply, LinearMap.dualMap_apply, map_sub, map_smul,
      smul_eq_mul] at hy ⊢
    field_simp
    linear_combination -hy
  minus_move i j m l := by
    have h := QuantumLoop.move_of_exchange (t := (exchangeScalar C q i j)⁻¹)
      (φ := fun n => (cartan C q wt η e (-1) i (-n)).dualMap)
      (x := fun l => (raise C q wt η e j (-l)).dualMap)
      (fun n hn => LinearMap.ext fun f => by simp [cartan, not_le.2 hn, LinearMap.dualMap_apply']) (fun n k => ?_) m (-l)
    · simpa [sub_eq_add_neg, add_comm] using h
    have h := cartan_exchange_raise (C := C) (q := q) (wt := wt) (η := η) (e := e) (-1) i j
      (-n - 1) (-k - 1)
    rw [sub_add_cancel, sub_add_cancel] at h
    refine LinearMap.ext fun f => LinearMap.ext fun y => ?_
    have hy := congrArg f (LinearMap.congr_fun h y)
    rw [show -(k + 1) = -k - 1 by ring, show -(n + 1) = -n - 1 by ring]
    simp only [exchangeScalar, zpow_neg, Units.val_inv_eq_inv_val, inv_inv, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.mul_apply, LinearMap.dualMap_apply, map_sub, map_smul,
      smul_eq_mul] at hy ⊢
    linear_combination hy


/-- The component at the empty word on the quotient. -/
noncomputable def coordBar : (V ⧸ radical C q wt η e) →ₗ[ℂ] ℂ :=
  (radical C q wt η e).liftQ (e.coord []) fun y hy => by
    simpa [QuantumLoop.raisingString] using mem_radical.1 hy []

/-- The operator of a generator on the quotient. -/
noncomputable def genBar (g : Gen I) : Module.End ℂ (V ⧸ radical C q wt η e) :=
  onQuotient _ ⟨gen C q wt η e g, gen_mem_preserving g⟩

/-- Polynomials in the generators preserve the radical. -/
theorem lift_gen_mem_preserving (u : FreeAlgebra ℂ (Gen I)) :
    FreeAlgebra.lift ℂ (gen C q wt η e) u ∈ preserving (radical C q wt η e) := by
  induction u using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 g => simpa using gen_mem_preserving g
  | mul a b ha hb => simpa using mul_mem ha hb
  | add a b ha hb => simpa using add_mem ha hb

/-- Polynomials in the generators act on classes through the words. -/
theorem lift_genBar (u : FreeAlgebra ℂ (Gen I)) :
    FreeAlgebra.lift ℂ (genBar (C := C) (q := q) (wt := wt) (η := η) (e := e)) u =
      onQuotient _ ⟨FreeAlgebra.lift ℂ (gen C q wt η e) u, lift_gen_mem_preserving u⟩ := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  simp only [Submodule.mkQ_apply, onQuotient_mk]
  induction u using FreeAlgebra.induction generalizing y with
  | grade0 c => simp
  | grade1 g => simp [genBar]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, hb, ha]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, hb, ha, Submodule.Quotient.mk_add]

/-- The raising strings on classes. -/
theorem raisingString_bar (s : List (I × ℤ)) (y : V) :
    QuantumLoop.raisingString (fun p a => onQuotient (radical C q wt η e)
      ⟨raise C q wt η e p a, raise_mem_preserving p a⟩) s (Submodule.mkQ _ y) =
    Submodule.mkQ _ (QuantumLoop.raisingString (raise C q wt η e) s y) := by
  induction s with
  | nil => simp [QuantumLoop.raisingString]
  | cons x s ih =>
    simp only [QuantumLoop.raisingString, Submodule.mkQ_apply] at ih
    simp [QuantumLoop.raisingString, ih]

/-- The quotient satisfies the hypotheses of the block criterion. -/
theorem isDetecting_bar :
    QuantumLoop.IsDetecting (exchangeScalar C q)
      (fun p => ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹)
      (fun p a => onQuotient _ ⟨raise C q wt η e p a, raise_mem_preserving p a⟩)
      (fun j l => onQuotient _ ⟨lower e j l, lower_mem_preserving j l⟩)
      (fun i m => onQuotient _ ⟨cartan C q wt η e 1 i m, cartan_mem_preserving 1 i m⟩)
      (fun i m => onQuotient _
        ⟨cartan C q wt η e (-1) i (-(m : ℤ)), cartan_mem_preserving (-1) i _⟩)
      (coordBar (C := C) (q := q) (wt := wt) (η := η) (e := e)) where
  B_symm := exchangeScalar_symm
  B_ne_zero _ _ := Units.ne_zero _
  θ_xm j l z := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    simpa [coordBar] using coord_nil_lower (e := e) j l y
  detect z hz := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_radical.2 fun s => ?_)
    have := hz s
    rwa [raisingString_bar] at this
  commutator i j a b := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    have hy := LinearMap.congr_fun (raise_mul_lower (C := C) (q := q) (wt := wt) (η := η) (e := e)
      i j a b) y
    simp only [Module.End.mul_apply, LinearMap.add_apply] at hy
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.mkQ_apply, onQuotient_mk,
      ← Submodule.Quotient.mk_sub]
    rw [hy, add_sub_cancel_left]
    rcases eq_or_ne i j with rfl | hij
    · simp only [if_true, LinearMap.smul_apply, LinearMap.sub_apply, psi,
        QuantumLoop.oneSided, one_mul, neg_mul, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_sub]
      congr 2
      · split_ifs with hn
        · simp [Int.toNat_of_nonneg hn]
        · simp [cartan, hn]
      · split_ifs with hn
        · simp only [Int.toNat_of_nonneg hn, neg_neg, onQuotient_mk]
        · rw [cartan, if_neg (by rw [Units.val_neg, Units.val_one]; omega)]
          simp
    · simp [hij]
  plus_move i j m l := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    have := congrArg (Submodule.mkQ (radical C q wt η e))
      (LinearMap.congr_fun (cartan_move_lower (C := C) (q := q) (wt := wt) (η := η) (e := e)
        i j m l).1 y)
    simpa [map_sum] using this
  minus_move i j m l := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    have := congrArg (Submodule.mkQ (radical C q wt η e))
      (LinearMap.congr_fun (cartan_move_lower (C := C) (q := q) (wt := wt) (η := η) (e := e)
        i j m l).2 y)
    simpa [map_sum] using this

/-- The quadratic relation of the lowering modes, as a combination. -/
theorem raise_comm_lower_quadratic (i j : I) (r l : ℤ) (p : I) (a : ℤ) :
    let E := lower e i (r + 1) * lower e j l -
      exchangeScalar C q i j • (lower e j l * lower e i (r + 1)) -
      (exchangeScalar C q i j • (lower e i r * lower e j (l + 1)) -
        lower e j (l + 1) * lower e i r)
    raise C q wt η e p a * E = E * raise C q wt η e p a := by
  intro E
  have key : ∀ (k k' : I) (u w : ℤ), raise C q wt η e p a * (lower e k u * lower e k' w) =
      lower e k u * lower e k' w * raise C q wt η e p a +
        lower e k u * (if p = k' then ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ •
          psi C q wt η e p (a + w) else 0) +
        (if p = k then ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ •
          psi C q wt η e p (a + u) else 0) * lower e k' w := fun k k' u w => by
    rw [← mul_assoc, raise_mul_lower, add_mul, mul_assoc, raise_mul_lower, mul_add, ← mul_assoc]
  simp only [E, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, key]
  have hexch : ∀ (k : I) (n w : ℤ), psi C q wt η e p (n + 1) * lower e k w -
      exchangeScalar C q p k • (psi C q wt η e p n * lower e k (w + 1)) =
        exchangeScalar C q p k • (lower e k w * psi C q wt η e p (n + 1)) -
          lower e k (w + 1) * psi C q wt η e p n := fun k n w => psi_exchange_lower p k n w
  rcases eq_or_ne p i with rfl | hpi <;> rcases eq_or_ne p j with rfl | hpj
  · have h1 := hexch p (a + r) l
    have h2 := hexch p (a + l) r
    simp only [if_true, mul_smul_comm, smul_mul_assoc, ← add_assoc]
    linear_combination (norm := module)
      ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ • h1 +
        ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ • h2
  · have h1 := hexch j (a + r) l
    simp only [if_true, if_neg hpj, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
      ← add_assoc]
    linear_combination (norm := module) ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ • h1
  · have h1 := hexch i (a + l) r
    rw [exchangeScalar_symm] at h1
    simp only [if_true, if_neg hpi, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul,
      ← add_assoc]
    linear_combination (norm := module) ((qPow C q p : ℂ) - ((qPow C q p)⁻¹ : ℂˣ))⁻¹ • h1
  · simp [hpi, hpj]

/-- The quadratic relation of the lowering modes maps into the radical. -/
theorem lower_quadratic_mem (i j : I) (r l : ℤ) (y : V) :
    (lower e i (r + 1) * lower e j l -
      exchangeScalar C q i j • (lower e j l * lower e i (r + 1)) -
      (exchangeScalar C q i j • (lower e i r * lower e j (l + 1)) -
        lower e j (l + 1) * lower e i r)) y ∈ radical C q wt η e := by
  rw [mem_radical]
  intro s
  induction s using List.reverseRecOn generalizing y with
  | nil => simp [QuantumLoop.raisingString, -Basis.coord_apply, coord_nil_lower]
  | append_singleton s x ih =>
    have h := LinearMap.congr_fun (raise_comm_lower_quadratic (C := C) (q := q) (wt := wt)
      (η := η) (e := e) i j r l x.1 x.2) y
    simp only [Module.End.mul_apply] at h
    rw [QuantumLoop.raisingString, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Module.End.mul_apply, h]
    exact ih _

omit [DecidableEq I] in
/-- For `i ≠ j` the scalar of the exchange is `q_i ^ (serreExp - 1)`. -/
theorem exchangeScalar_eq_pow {i j : I} (hij : i ≠ j) {n : ℕ} (hn : C.serreExp i j = n + 1) :
    exchangeScalar C q i j = (qPow C q i : ℂ) ^ n := by
  have h := C.cartan_nonpos i j hij
  rw [CartanDatum.serreExp] at hn
  rw [exchangeScalar, show -C.cartan i j = (n : ℤ) by omega, zpow_natCast, Units.val_pow_eq_pow_val]

omit [DecidableEq I] in
/-- The scalar of the exchange of one colour. -/
theorem exchangeScalar_self (i : I) :
    exchangeScalar C q i i = (((qPow C q i)⁻¹ : ℂˣ) : ℂ) ^ 2 := by
  rw [exchangeScalar, C.cartan_diag, zpow_neg, ← inv_zpow, ← Units.val_pow_eq_pow_val]
  rfl

/-- The Serre relation of the lowering modes holds modulo the radical. -/
theorem lift_genBar_serre_lower {i j : I} (hij : i ≠ j) (r : Fin (C.serreExp i j) → ℤ) (l : ℤ) :
    FreeAlgebra.lift ℂ (genBar (C := C) (q := q) (wt := wt) (η := η) (e := e))
      (freeSerre C q (-1) i j r l) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, C.serreExp i j = n + 1 := ⟨(-C.cartan i j).toNat, by
    have := C.cartan_nonpos i j hij; rw [CartanDatum.serreExp]; omega⟩
  have key : ∀ {m : ℕ} (_ : m = n + 1) (r : Fin m → ℤ),
      FreeAlgebra.lift ℂ (genBar (C := C) (q := q) (wt := wt) (η := η) (e := e))
        (freeSerre C q (-1) i j r l) = 0 := by
    rintro m rfl r
    simp only [freeSerre, map_sum, map_smul, map_mul, map_list_prod, List.map_take, List.map_drop,
      List.map_ofFn, Function.comp_def, freeX, FreeAlgebra.lift_ι_apply, genBar, gen,
      show ((-1 : ℤˣ) = 1) = False by decide, if_false]
    exact (isDetecting_bar (C := C) (q := q) (wt := wt) (η := η) (e := e)).serre_eq_zero n
      (exchangeScalar_self i) (exchangeScalar_eq_pow hij hn) r l
  exact key hn r

/-- The Serre relation of the raising modes holds on the words. -/
theorem lift_gen_serre_raise {i j : I} (hij : i ≠ j) (r : Fin (C.serreExp i j) → ℤ) (l : ℤ) :
    FreeAlgebra.lift ℂ (gen C q wt η e) (freeSerre C q 1 i j r l) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, C.serreExp i j = n + 1 := ⟨(-C.cartan i j).toNat, by
    have := C.cartan_nonpos i j hij; rw [CartanDatum.serreExp]; omega⟩
  have key : ∀ {m : ℕ} (_ : m = n + 1) (r : Fin m → ℤ),
      FreeAlgebra.lift ℂ (gen C q wt η e) (freeSerre C q 1 i j r l) = 0 := by
    rintro m rfl r
    simp only [freeSerre, map_sum, map_smul, map_mul, map_list_prod, List.map_take, List.map_drop,
      List.map_ofFn, Function.comp_def, freeX, FreeAlgebra.lift_ι_apply, gen, if_true]
    set F : Equiv.Perm (Fin (n + 1)) → ℕ → Module.End ℂ V := fun π t =>
      ((List.ofFn fun p => raise C q wt η e i (r (π p))).take t).prod * raise C q wt η e j l *
        ((List.ofFn fun p => raise C q wt η e i (r (π p))).drop t).prod with hF
    show ∑ π, ∑ t ∈ Finset.range (n + 2),
      ((-1 : ℂ) ^ t * qBinomial (qPow C q i : ℂˣ) (n + 1) t) • F π t = 0
    -- transpose, then reverse the places
    have hT := (isDetecting_dual (C := C) (q := q) (wt := wt) (η := η) (e := e)).serre_eq_zero n
      (exchangeScalar_self i) (exchangeScalar_eq_pow hij hn) r l
    suffices hz : Dual.transpose (∑ π, ∑ t ∈ Finset.range (n + 2),
        ((-1 : ℂ) ^ t * qBinomial (qPow C q i : ℂˣ) (n + 1) t) • F π t) = 0 by
      refine LinearMap.ext fun y => (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_
      exact LinearMap.congr_fun (LinearMap.congr_fun hz f) y
    rw [map_sum]
    have hterm : ∀ (π : Equiv.Perm (Fin (n + 1))), ∀ t ∈ Finset.range (n + 2),
        Dual.transpose (((-1 : ℂ) ^ t * qBinomial (qPow C q i : ℂˣ) (n + 1) t) • F π t) =
          (-1 : ℂ) ^ (n + 1) • ((-1 : ℂ) ^ (n + 1 - t) *
              qBinomial (qPow C q i : ℂˣ) (n + 1) (n + 1 - t)) •
            (((List.ofFn fun p => (raise C q wt η e i (r ((π * (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) p))).dualMap).take
                (n + 1 - t)).prod * (raise C q wt η e j l).dualMap *
              ((List.ofFn fun p => (raise C q wt η e i (r ((π * (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) p))).dualMap).drop
                (n + 1 - t)).prod) := by
      intro π t ht
      rw [Finset.mem_range] at ht
      have hrev : (List.ofFn fun p => (raise C q wt η e i (r ((π * (Fin.revPerm : Equiv.Perm (Fin (n + 1)))) p))).dualMap) =
          ((List.ofFn fun p => raise C q wt η e i (r (π p))).map LinearMap.dualMap).reverse := by
        rw [List.map_ofFn]
        refine List.ext_getElem (by simp) fun k hk _ => ?_
        simp only [List.length_ofFn] at hk
        simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply,
          Equiv.Perm.coe_mul, Fin.revPerm_apply]
        congr 4
        exact Fin.ext (by simp [Fin.rev])
      have hsign : (-1 : ℂ) ^ t = (-1) ^ (n + 1) * (-1) ^ (n + 1 - t) := by
        rw [← pow_add, show n + 1 + (n + 1 - t) = t + 2 * (n + 1 - t) by omega, pow_add, pow_mul]
        simp
      rw [map_smul, hsign, qBinomial_symm _ (by omega), smul_smul, mul_assoc, hrev,
        List.take_reverse, List.drop_reverse, List.length_map, List.length_ofFn,
        show n + 1 - (n + 1 - t) = t by omega, ← List.map_drop, ← List.map_take]
      congr 1
      rw [hF, ← LinearMap.dualMap_def, ← dualMap_list_prod, ← dualMap_list_prod]
      rfl
    rw [Finset.sum_congr rfl fun π _ => (map_sum _ _ _).trans (Finset.sum_congr rfl (hterm π))]
    simp only [← Finset.smul_sum]
    refine smul_eq_zero_of_right _ ?_
    rw [← hT]
    refine Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun π => ?_
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [show n + 1 - (n + 2 - 1 - t) = t by omega]
    rfl
  exact key hn r

/-- The generators on the quotient respect the defining relations. -/
theorem lift_genBar_eq_of_rel {u v : FreeAlgebra ℂ (Gen I)} (h : Rel C q u v) :
    FreeAlgebra.lift ℂ (genBar (C := C) (q := q) (wt := wt) (η := η) (e := e)) u =
      FreeAlgebra.lift ℂ (genBar (C := C) (q := q) (wt := wt) (η := η) (e := e)) v := by
  have exact_of : FreeAlgebra.lift ℂ (gen C q wt η e) u = FreeAlgebra.lift ℂ (gen C q wt η e) v →
      FreeAlgebra.lift ℂ (genBar (C := C) (q := q) (wt := wt) (η := η) (e := e)) u =
        FreeAlgebra.lift ℂ (genBar (C := C) (q := q) (wt := wt) (η := η) (e := e)) v := fun h => by
    simp only [lift_genBar, h]
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · exact exact_of (by simp [freeC, gen])
  · exact exact_of (by simp [freeC, gen])
  · exact exact_of (by simp [freeK, gen, kOp_mul_kOp_neg])
  · exact exact_of (by simp [freeK, gen, (kOp_comm 1 1 i j).eq])
  · exact exact_of (by simp [freeK, freeH, gen, (kOp_imag_comm 1 i j r.1).eq])
  · refine exact_of ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [freeK, freeX, gen, kOp_mul_raise]
    · simp [freeK, freeX, gen, kOp_mul_lower]
  · refine exact_of ?_
    rw [map_sub, map_mul, map_mul]
    split_ifs <;> simp [freeH, gen, lift_gen_freeCPow, (imag_comm i j r.1 t.1).eq]
  · refine exact_of ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [freeH, freeX, gen, lift_gen_freeCPow, imag_mul_raise, imagCoeff, add_comm l]
    · simp [freeH, freeX, gen, lift_gen_freeCPow, imag_mul_lower, imagCoeff, add_comm l]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · refine exact_of ?_
      simpa [freeX, gen] using raise_quadratic (C := C) (q := q) (wt := wt) (η := η) (e := e)
        i j r l
    · rw [← sub_eq_zero, ← map_sub, lift_genBar]
      refine LinearMap.ext fun z => ?_
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [Submodule.mkQ_apply, onQuotient_mk, LinearMap.zero_apply]
      refine (Submodule.Quotient.mk_eq_zero _).2 ?_
      convert lower_quadratic_mem (C := C) (q := q) (wt := wt) (η := η) (e := e) i j r l y using 2
      simp [freeX, gen, exchangeScalar]
  · refine exact_of ?_
    simp [freeX, gen, lift_gen_freeCPow, lift_gen_freePhi, raise_mul_lower, psi]
  · exact exact_of (by simp [freeX, gen, raise_mul_lower, hij])
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact exact_of (by rw [lift_gen_serre_raise hij, map_zero])
    · rw [lift_genBar_serre_lower hij, map_zero]

/-- The action of the quantum affine algebra on the quotient by the radical. -/
noncomputable def toEnd :
    QuantumAffine C q →ₐ[ℂ] Module.End ℂ (V ⧸ radical C q wt η e) :=
  lift (genBar (C := C) (q := q) (wt := wt) (η := η) (e := e)) fun _ _ h => lift_genBar_eq_of_rel h


end LoweringWord

end QuantumAffine

end QuantumGroup
