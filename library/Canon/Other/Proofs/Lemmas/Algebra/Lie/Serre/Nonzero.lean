import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Commutator
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Lift
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The generators of Serre's Lie algebra are not zero

The free algebra on the `f i` carries the operators of the Verma module of any highest weight.
The two-sided ideal of the Serre elements is stable under them and does not contain `1`, so the
quotient is a representation of Serre's algebra with a highest weight vector generating a free
summand. At the weight one on every simple coroot no `e i` and no `h i` acts as zero.
-/

noncomputable section

namespace Canon.SerreAlgebra.FreeVerma

attribute [local instance 100] LieRing.ofAssociativeRing

open FreeAlgebra

variable {I : Type*} [DecidableEq I] (D : CartanDatum I) (k : Type*) [CommRing k] (μ : I → k)

/-- Left multiplication by the letter `f_d` on a triple `(u, H_c u, E_c u)`. -/
def step (c d : I) :
    Module.End k (FreeAlgebra k I × FreeAlgebra k I × FreeAlgebra k I) where
  toFun x := (ι k d * x.1, ι k d * x.2.1 - D.a c d • (ι k d * x.1),
    ι k d * x.2.2 + if c = d then x.2.1 else 0)
  map_add' x y := by
    split_ifs <;> simp [mul_add] <;> (repeat' constructor) <;> abel
  map_smul' r x := by
    split_ifs <;> simp [smul_sub]

/-- The action of the free algebra on the triples. -/
def act (c : I) :
    FreeAlgebra k I →ₐ[k] Module.End k (FreeAlgebra k I × FreeAlgebra k I × FreeAlgebra k I) :=
  FreeAlgebra.lift k (step D k c)

/-- The triple `(u, H_c u, E_c u)`, for the highest weight `μ`. -/
def triple (c : I) :
    FreeAlgebra k I →ₗ[k] FreeAlgebra k I × FreeAlgebra k I × FreeAlgebra k I :=
  LinearMap.applyₗ (1, μ c • 1, 0) ∘ₗ (act D k c).toLinearMap

/-- The Cartan operator `H_c` on the free algebra. -/
def opH (c : I) : Module.End k (FreeAlgebra k I) :=
  LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _ ∘ₗ triple D k μ c

/-- The raising operator `E_c` on the free algebra. -/
def opE (c : I) : Module.End k (FreeAlgebra k I) :=
  LinearMap.snd k _ _ ∘ₗ LinearMap.snd k _ _ ∘ₗ triple D k μ c

/-- The lowering operator `F_c`, multiplication by `f_c` on the left. -/
def opF (c : I) : Module.End k (FreeAlgebra k I) := LinearMap.mulLeft k (ι k c)

/-- The first component of the action is multiplication. -/
theorem act_fst (c : I) (u : FreeAlgebra k I) :
    ∀ x, (act D k c u x).1 = u * x.1 := by
  induction u using FreeAlgebra.induction with
  | grade0 r => intro x; simp [Algebra.smul_def]
  | grade1 d => intro x; rw [act, FreeAlgebra.lift_ι_apply]; rfl
  | mul a b ha hb => intro x; simp [ha, hb, mul_assoc]
  | add a b ha hb => intro x; simp [ha, hb, add_mul]

/-- The commutation rules of the operators with the letters. -/
theorem op_ι_mul (c d : I) (u : FreeAlgebra k I) :
    opH D k μ c (ι k d * u) = ι k d * opH D k μ c u - D.a c d • (ι k d * u) ∧
      opE D k μ c (ι k d * u) = ι k d * opE D k μ c u + if c = d then opH D k μ c u else 0 := by
  have h := act_fst D k c u (1, μ c • 1, 0)
  have hd : act D k c (ι k d) = step D k c d := FreeAlgebra.lift_ι_apply _ _
  have e : triple D k μ c (ι k d * u) = step D k c d (triple D k μ c u) := by
    simp only [triple, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hd]
    rfl
  have h' : (triple D k μ c u).1 = u := h.trans (mul_one u)
  constructor
  · change (triple D k μ c (ι k d * u)).2.1 = _
    rw [e]
    change ι k d * _ - D.a c d • (ι k d * (triple D k μ c u).1) = _
    rw [h']
    rfl
  · change (triple D k μ c (ι k d * u)).2.2 = _
    rw [e]
    rfl

/-- The values of the operators at `1`. -/
theorem op_one (c : I) : opH D k μ c 1 = μ c • 1 ∧ opE D k μ c 1 = 0 := by
  simp [opH, opE, triple]

omit [DecidableEq I] in
/-- An operator that kills `1` and commutes with the letters vanishes. -/
theorem eq_zero_of_commute {T : Module.End k (FreeAlgebra k I)} (h1 : T 1 = 0)
    (hF : ∀ d : I, ⁅T, opF k d⁆ = 0) : T = 0 := by
  have hF' : ∀ d x, T (ι k d * x) = ι k d * T x := fun d x => by
    simpa [LieRing.of_associative_ring_bracket, opF, sub_eq_zero] using
      LinearMap.congr_fun (hF d) x
  have key : ∀ u x, T (u * x) = u * T x := fun u => by
    induction u using FreeAlgebra.induction with
    | grade0 r => intro x; simp [← Algebra.smul_def]
    | grade1 d => exact hF' d
    | mul a b ha hb => intro x; rw [mul_assoc, ha, hb, mul_assoc]
    | add a b ha hb => intro x; simp [add_mul, ha, hb]
  exact LinearMap.ext fun u => by simpa [h1] using key u 1

/-- The relations of the operators with the letters, as brackets. -/
theorem lie_op_opF (c d : I) :
    ⁅opH D k μ c, opF k d⁆ = -(D.a c d • opF k d) ∧
      ⁅opE D k μ c, opF k d⁆ = if c = d then opH D k μ c else 0 := by
  constructor <;> refine LinearMap.ext fun u => ?_
  · simp [LieRing.of_associative_ring_bracket, opF, (op_ι_mul D k μ c d u).1]
  · rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, opF, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
      (op_ι_mul D k μ c d u).2, add_sub_cancel_left]
    split_ifs <;> rfl

/-- The Cartan operators commute, and move the weight of a raising operator. -/
theorem lie_opH (c d : I) :
    ⁅opH D k μ c, opH D k μ d⁆ = 0 ∧ ⁅opH D k μ c, opE D k μ d⁆ = D.a c d • opE D k μ d := by
  constructor
  · refine eq_zero_of_commute k ?_ fun e => ?_
    · simp [LieRing.of_associative_ring_bracket, (op_one D k μ c).1, (op_one D k μ d).1,
        smul_comm (μ c) (μ d)]
    · rw [lie_lie, (lie_op_opF D k μ d e).1, (lie_op_opF D k μ c e).1, lie_neg, lie_neg, lie_zsmul,
        lie_zsmul, (lie_op_opF D k μ d e).1, (lie_op_opF D k μ c e).1, smul_neg, smul_neg,
        smul_smul, smul_smul, mul_comm, sub_self]
  · refine sub_eq_zero.1 (eq_zero_of_commute k ?_ fun e => ?_)
    · simp [LieRing.of_associative_ring_bracket, (op_one D k μ c).1,
        (op_one D k μ d).2]
    · rw [sub_lie, zsmul_lie, lie_lie, (lie_op_opF D k μ d e).2, (lie_op_opF D k μ c e).1, lie_neg,
        lie_zsmul, (lie_op_opF D k μ d e).2]
      split_ifs with h
      · subst h
        rw [← lie_skew]
        rcases eq_or_ne c d with rfl | hcd
        · simp
        · have := eq_zero_of_commute k (T := ⁅opH D k μ d, opH D k μ c⁆) ?_ fun e => ?_
          · simp [this]
          · simp [LieRing.of_associative_ring_bracket, (op_one D k μ c).1, (op_one D k μ d).1,
        smul_comm (μ c) (μ d)]
          · rw [lie_lie, (lie_op_opF D k μ d e).1, (lie_op_opF D k μ c e).1, lie_neg, lie_neg,
              lie_zsmul, lie_zsmul, (lie_op_opF D k μ d e).1, (lie_op_opF D k μ c e).1, smul_neg,
              smul_neg, smul_smul, smul_smul, mul_comm, sub_self]
      · simp

/-- The Serre elements in the raising operators act as zero. -/
theorem serre_opE {a b : I} (hab : a ≠ b) :
    (fun y => ⁅opE D k μ a, y⁆)^[(-D.a a b).toNat + 1] (opE D k μ b) = 0 := by
  have h1 : ∀ m, ((fun y => ⁅opE D k μ a, y⁆)^[m] (opE D k μ b)) 1 = 0 := fun m => by
    induction m with
    | zero => exact (op_one D k μ b).2
    | succ m ih =>
      rw [Function.iterate_succ_apply', LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
        Module.End.mul_apply, Module.End.mul_apply, ih, (op_one D k μ a).2, map_zero, map_zero,
        sub_zero]
  refine eq_zero_of_commute k (h1 _) fun c => ?_
  rw [← lie_skew, lie_E_serre D (H := fun i => -opH D k μ i) (E := opF k) (F := opE D k μ)
    (fun i j => by rw [neg_lie, (lie_opH D k μ i j).2]) (fun i => by
      rw [← lie_skew, (lie_op_opF D k μ i i).2, if_pos rfl]) (fun i j hij => by
      rw [← lie_skew, (lie_op_opF D k μ j i).2, if_neg hij.symm, neg_zero]) hab c, neg_zero]

/-- The Serre element in the letters. -/
def serreElement (a b : I) : FreeAlgebra k I :=
  (fun y => ⁅ι k a, y⁆)^[(-D.a a b).toNat + 1] (ι k b)

/-- The two-sided ideal of the Serre elements, as a submodule. -/
def serreIdeal : Submodule k (FreeAlgebra k I) :=
  Submodule.span k {z | ∃ a b, a ≠ b ∧ ∃ u v, z = u * serreElement D k a b * v}

omit [DecidableEq I] in
/-- Left multiplication by the Serre element is the Serre element of the lowering operators. -/
theorem mulLeft_serreElement (a b : I) :
    LinearMap.mulLeft k (serreElement D k a b) =
      (fun y => ⁅opF k a, y⁆)^[(-D.a a b).toNat + 1] (opF k b) :=
  map_iterate_lie ((Algebra.lmul k (FreeAlgebra k I)).toLieHom) (ι k a) (ι k b) _

omit [DecidableEq I] in
/-- The ideal is stable under left multiplication. -/
theorem mul_mem_serreIdeal (u : FreeAlgebra k I) {x : FreeAlgebra k I}
    (hx : x ∈ serreIdeal D k) : u * x ∈ serreIdeal D k := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, hab, v, w, rfl⟩ := hz
    exact Submodule.subset_span ⟨a, b, hab, u * v, w, by simp [mul_assoc]⟩
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy

/-- The ideal is stable under the operators. -/
theorem op_mem_serreIdeal (c : I) {x : FreeAlgebra k I} (hx : x ∈ serreIdeal D k) :
    opH D k μ c x ∈ serreIdeal D k ∧ opE D k μ c x ∈ serreIdeal D k := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add]; exact ⟨add_mem hy.1 hz.1, add_mem hy.2 hz.2⟩
  | smul r y _ hy =>
    simp only [map_smul]
    exact ⟨Submodule.smul_mem _ _ hy.1, Submodule.smul_mem _ _ hy.2⟩
  | mem z hz =>
    obtain ⟨a, b, hab, u, v, rfl⟩ := hz
    have hS : ∀ y, serreElement D k a b * y ∈ serreIdeal D k := fun y =>
      Submodule.subset_span ⟨a, b, hab, 1, y, by simp⟩
    have base : opH D k μ c (serreElement D k a b * v) ∈ serreIdeal D k ∧
        opE D k μ c (serreElement D k a b * v) ∈ serreIdeal D k ∧
          serreElement D k a b * v ∈ serreIdeal D k := by
      refine ⟨?_, ?_, hS v⟩
      · have h := LinearMap.congr_fun (lie_H_iterate D
          (fun i j => (lie_op_opF D k μ i j).1) c a b ((-D.a a b).toNat + 1)) v
        rw [← mulLeft_serreElement] at h
        simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
          Module.End.mul_apply, LinearMap.mulLeft_apply, sub_eq_iff_eq_add] at h
        rw [h]
        refine add_mem ?_ (hS _)
        simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply]
        exact neg_mem (zsmul_mem (hS v) _)
      · have h := LinearMap.congr_fun (lie_E_serre D
          (fun i j => (lie_op_opF D k μ i j).1)
          (fun i => by rw [(lie_op_opF D k μ i i).2, if_pos rfl])
          (fun i j hij => by rw [(lie_op_opF D k μ i j).2, if_neg hij]) hab c) v
        rw [← mulLeft_serreElement] at h
        simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
          Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, sub_eq_zero] at h
        rw [h]
        exact hS _
    have key : ∀ u x, (opH D k μ c x ∈ serreIdeal D k ∧ opE D k μ c x ∈ serreIdeal D k ∧
        x ∈ serreIdeal D k) → (opH D k μ c (u * x) ∈ serreIdeal D k ∧
          opE D k μ c (u * x) ∈ serreIdeal D k ∧ u * x ∈ serreIdeal D k) := by
      intro u
      induction u using FreeAlgebra.induction with
      | grade0 r =>
        intro x hx
        simp only [← Algebra.smul_def, map_smul]
        exact ⟨Submodule.smul_mem _ _ hx.1, Submodule.smul_mem _ _ hx.2.1,
          Submodule.smul_mem _ _ hx.2.2⟩
      | grade1 d =>
        intro x hx
        rw [(op_ι_mul D k μ c d x).1, (op_ι_mul D k μ c d x).2]
        refine ⟨sub_mem (mul_mem_serreIdeal D k _ hx.1)
          (zsmul_mem (mul_mem_serreIdeal D k _ hx.2.2) _),
          add_mem (mul_mem_serreIdeal D k _ hx.2.1) ?_, mul_mem_serreIdeal D k _ hx.2.2⟩
        split_ifs
        · exact hx.1
        · exact zero_mem _
      | mul p q hp hq => intro x hx; rw [mul_assoc]; exact hp _ (hq x hx)
      | add p q hp hq =>
        intro x hx
        simp only [add_mul, map_add]
        exact ⟨add_mem (hp x hx).1 (hq x hx).1, add_mem (hp x hx).2.1 (hq x hx).2.1,
          add_mem (hp x hx).2.2 (hq x hx).2.2⟩
    obtain ⟨h1, h2, -⟩ := key u _ base
    rw [mul_assoc]
    exact ⟨h1, h2⟩

/-- The quotient of the free algebra by the ideal. -/
abbrev Quot := FreeAlgebra k I ⧸ serreIdeal D k

/-- The Cartan operators on the quotient. -/
def quotH (c : I) : Module.End k (Quot D k) :=
  (serreIdeal D k).mapQ _ (opH D k μ c) fun _ hx => (op_mem_serreIdeal D k μ c hx).1

/-- The raising operators on the quotient. -/
def quotE (c : I) : Module.End k (Quot D k) :=
  (serreIdeal D k).mapQ _ (opE D k μ c) fun _ hx => (op_mem_serreIdeal D k μ c hx).2

/-- The lowering operators on the quotient. -/
def quotF (c : I) : Module.End k (Quot D k) :=
  (serreIdeal D k).mapQ _ (opF k c) fun _ hx => mul_mem_serreIdeal D k _ hx

/-- The quotient is a representation of Serre's algebra. -/
theorem isSerreFamily :
    IsSerreFamily (Matrix.of D.a) (Module.End k (Quot D k)) (quotH D k μ) (quotE D k μ)
      (quotF D k) := by
  have desc : ∀ {S T U : Module.End k (FreeAlgebra k I)} {S' T' U' : Module.End k (Quot D k)},
      S' ∘ₗ (serreIdeal D k).mkQ = (serreIdeal D k).mkQ ∘ₗ S →
      T' ∘ₗ (serreIdeal D k).mkQ = (serreIdeal D k).mkQ ∘ₗ T →
      U' ∘ₗ (serreIdeal D k).mkQ = (serreIdeal D k).mkQ ∘ₗ U →
      ⁅S, T⁆ = U → ⁅S', T'⁆ = U' := by
    intro S T U S' T' U' hS hT hU h
    refine Submodule.linearMap_qext _ (LinearMap.ext fun u => ?_)
    have h1 := fun y => LinearMap.congr_fun hS y
    have h2 := fun y => LinearMap.congr_fun hT y
    have h3 := fun y => LinearMap.congr_fun hU y
    simp only [LinearMap.comp_apply] at h1 h2 h3
    simp only [LinearMap.comp_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, h1, h2, h3, ← map_sub]
    rw [← h]
    rfl
  have iter : ∀ {S T : Module.End k (FreeAlgebra k I)} {S' T' : Module.End k (Quot D k)},
      S' ∘ₗ (serreIdeal D k).mkQ = (serreIdeal D k).mkQ ∘ₗ S →
      T' ∘ₗ (serreIdeal D k).mkQ = (serreIdeal D k).mkQ ∘ₗ T → ∀ m : ℕ,
      ((fun y => ⁅S', y⁆)^[m] T') ∘ₗ (serreIdeal D k).mkQ =
        (serreIdeal D k).mkQ ∘ₗ ((fun y => ⁅S, y⁆)^[m] T) := by
    intro S T S' T' hS hT m
    induction m with
    | zero => exact hT
    | succ m ih =>
      refine LinearMap.ext fun u => ?_
      have h1 := fun y => LinearMap.congr_fun hS y
      have h2 := fun y => LinearMap.congr_fun ih y
      simp only [LinearMap.comp_apply] at h1 h2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.mul_apply, h1, h2,
        map_sub]
  have eH : ∀ c, quotH D k μ c ∘ₗ (serreIdeal D k).mkQ = (serreIdeal D k).mkQ ∘ₗ opH D k μ c :=
    fun c => Submodule.mapQ_mkQ _ _ _
  have eE : ∀ c, quotE D k μ c ∘ₗ (serreIdeal D k).mkQ = (serreIdeal D k).mkQ ∘ₗ opE D k μ c :=
    fun c => Submodule.mapQ_mkQ _ _ _
  have eF : ∀ c, quotF D k c ∘ₗ (serreIdeal D k).mkQ = (serreIdeal D k).mkQ ∘ₗ opF k c :=
    fun c => Submodule.mapQ_mkQ _ _ _
  have e0 : (0 : Module.End k (Quot D k)) ∘ₗ (serreIdeal D k).mkQ =
      (serreIdeal D k).mkQ ∘ₗ (0 : Module.End k (FreeAlgebra k I)) := rfl
  refine ⟨fun i j => desc (eH i) (eH j) e0 (lie_opH D k μ i j).1,
    fun i => desc (eE i) (eF i) (eH i) (by rw [(lie_op_opF D k μ i i).2, if_pos rfl]),
    fun i j h => desc (eE i) (eF j) e0 (by rw [(lie_op_opF D k μ i j).2, if_neg h]),
    fun i j => desc (U := D.a i j • opE D k μ j) (eH i) (eE j) ?_ (lie_opH D k μ i j).2,
    fun i j => desc (U := -(D.a i j • opF k j)) (eH i) (eF j) ?_ (lie_op_opF D k μ i j).1,
    fun i j => ?_, fun i j => ?_⟩
  · refine LinearMap.ext fun u => ?_
    have := LinearMap.congr_fun (eE j) u
    simp only [LinearMap.comp_apply] at this
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul,
      Submodule.mkQ_apply] at this ⊢
    rw [this, Matrix.of_apply]
  · refine LinearMap.ext fun u => ?_
    have := LinearMap.congr_fun (eF j) u
    simp only [LinearMap.comp_apply] at this
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply, map_neg,
      map_zsmul, Submodule.mkQ_apply] at this ⊢
    rw [this, Matrix.of_apply]
  · rw [← Function.iterate_succ_apply (fun y => ⁅quotE D k μ i, y⁆)]
    rcases eq_or_ne i j with rfl | h
    · simp [D.a_self, show (-2 : ℤ).toNat = 0 from rfl]
    · refine Submodule.linearMap_qext _ ?_
      rw [iter (eE i) (eE j)]
      simp only [Matrix.of_apply, Nat.succ_eq_add_one, serre_opE D k μ h, e0]
  · rw [← Function.iterate_succ_apply (fun y => ⁅quotF D k i, y⁆)]
    rcases eq_or_ne i j with rfl | h
    · simp [D.a_self, show (-2 : ℤ).toNat = 0 from rfl]
    · refine Submodule.linearMap_qext _ ?_
      rw [iter (eF i) (eF j)]
      simp only [Matrix.of_apply, Nat.succ_eq_add_one, ← mulLeft_serreElement]
      refine LinearMap.ext fun u => (Submodule.Quotient.mk_eq_zero _).2 ?_
      exact Submodule.subset_span ⟨i, j, h, 1, u, by simp⟩

omit [DecidableEq I] in
/-- The coefficient of `1` vanishes on the ideal of the Serre elements. -/
theorem algebraMapInv_eq_zero_of_mem_serreIdeal {x : FreeAlgebra k I} (hx : x ∈ serreIdeal D k) :
    FreeAlgebra.algebraMapInv x = (0 : k) := by
  refine (Submodule.span_le (p := LinearMap.ker
    (FreeAlgebra.algebraMapInv : FreeAlgebra k I →ₐ[k] k).toLinearMap)).2 ?_ hx
  rintro z ⟨a, b, -, u, v, rfl⟩
  have h0 : ∀ m, FreeAlgebra.algebraMapInv
      ((fun y => ⁅ι k a, y⁆)^[m] (ι k b)) = (0 : k) := fun m => by
    induction m with
    | zero => simp [FreeAlgebra.algebraMapInv]
    | succ m ih =>
      rw [Function.iterate_succ_apply', LieRing.of_associative_ring_bracket, map_sub, map_mul,
        map_mul, ih, mul_zero, zero_mul, sub_zero]
  have hS : FreeAlgebra.algebraMapInv (serreElement D k a b) = (0 : k) := h0 _
  simp [hS]

omit [DecidableEq I] in
/-- The ideal of the Serre elements does not contain `1`. -/
theorem one_notMem_serreIdeal [Nontrivial k] : (1 : FreeAlgebra k I) ∉ serreIdeal D k := fun h =>
  one_ne_zero (α := k) (by simpa using algebraMapInv_eq_zero_of_mem_serreIdeal D k h)

end Canon.SerreAlgebra.FreeVerma

namespace Canon.SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (D : CartanDatum I) (k : Type*) [CommRing k] [Nontrivial k]

/-- No `h i` is zero in Serre's algebra. -/
theorem genH_ne_zero (i : I) : genH k (Matrix.of D.a) i ≠ 0 := by
  intro h
  have e := congrArg (lift (FreeVerma.isSerreFamily D k 1)) h
  rw [(lift_gen (FreeVerma.isSerreFamily D k 1) i).1, map_zero] at e
  have e1 := LinearMap.congr_fun e (Submodule.Quotient.mk 1)
  rw [LinearMap.zero_apply, FreeVerma.quotH, Submodule.mapQ_apply,
    (FreeVerma.op_one D k 1 i).1, Pi.one_apply, one_smul, Submodule.Quotient.mk_eq_zero] at e1
  exact FreeVerma.one_notMem_serreIdeal D k e1

/-- No `e i` is zero in Serre's algebra. -/
theorem genE_ne_zero (i : I) : genE k (Matrix.of D.a) i ≠ 0 := fun h =>
  genH_ne_zero D k i <| by
    rw [← (isSerreFamily_gen (k := k) (A := Matrix.of D.a)).lie_E_F_self i, h, zero_lie]

end Canon.SerreAlgebra
