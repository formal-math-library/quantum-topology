import Canon.Lemmas.WFoam.Unique.Append
import Canon.Lemmas.WFoam.Unique.PushCoproduct
import Canon.Lemmas.WFoam.Eval.CapPullOut
import Canon.Lemmas.WFoam.Translate.Solution
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Group-like arrow diagrams on a capped strand

On capped strands the combinations with a head at the top of a strand vanish and nothing else
does. On one strand these combinations form a two-sided ideal, as the trees and the wheels of one
strand commute, and the quotient keeps the coproduct. So a group-like value on the skeleton of
the cap is the exponential of wheels, as in Section 4.5 of Bar-Natan and Dancso, *Finite type
invariants of w-knotted objects II*.

## Main results

* `WFoamB.StrandWords.commute_arrowAlgebra_one`: the algebra of one strand is commutative.
* `WFoamB.ArrowSpace.strandsPlace_eq_zero_of_mem_capKilled`,
  `WFoamB.ArrowSpace.exists_mkQ_capKilled_comp_strandsPlace`: the kernel on capped strands.
* `WFoamB.ArrowSpace.IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum`: the value of a cap is
  the exponential of wheels.
-/

namespace WFoamB

open Diagram TensorProduct

namespace StrandWords

variable {K : Type*} [Field K]

/-- Polynomials in one letter commute. -/
theorem commute_freeAlgebra_one (p q : FreeAlgebra K (Fin 1)) : Commute p q := by
  induction p using FreeAlgebra.induction with
  | grade0 r => exact Algebra.commutes r q
  | grade1 x =>
    induction q using FreeAlgebra.induction with
    | grade0 r => exact (Algebra.commutes r _).symm
    | grade1 y => rw [Subsingleton.elim x y]
    | mul a b ha hb => exact ha.mul_right hb
    | add a b ha hb => exact ha.add_right hb
  | mul a b ha hb => exact ha.mul_left hb
  | add a b ha hb => exact ha.add_left hb

/-- A tangential derivation of one letter vanishes. -/
theorem polyTupleDer_one_letter (b : Fin 1 → FreeAlgebra K (Fin 1)) :
    KV.polyTupleDer b = 0 :=
  (KV.eq_polyTupleDer (φ := 0) (fun p q => by simp) fun x => by
    simp [(commute_freeAlgebra_one (FreeAlgebra.ι K x) (b x)).eq]).symm

variable [CharZero K]

open scoped Classical in
/-- Connected classes on one strand commute. -/
theorem commute_connected_one {R R' : Finset (Fin 1)} {μ μ' : Fin 1 → ℕ} {d e : ℕ}
    {x y : ArrowAlgebra K 1} (hx : x ∈ connected K R μ d) (hy : y ∈ connected K R' μ' e) :
    Commute x y := by
  obtain ⟨p, q, hp, -, rfl⟩ := exists_treeMap_add_wheelMap hx
  obtain ⟨p', q', hp', -, rfl⟩ := exists_treeMap_add_wheelMap hy
  have htt : Commute (treeMap K 0 (p 0)) (treeMap K 0 (p' 0)) := by
    rw [commute_iff_lie_eq, lie_treeMap_treeMap (mem_lieColour (hp 0).1 (hp 0).2)
      (mem_lieColour (hp' 0).1 (hp' 0).2) 0 0, if_pos rfl, polyTupleDer_one_letter,
      polyTupleDer_one_letter, commute_iff_lie_eq.1 (commute_freeAlgebra_one _ _)]
    simp
  have htw : ∀ {a : FreeAlgebra K (Fin 1)} {k : ℕ}, a ∈ liePolynomials K 1 →
      a ∈ FreeAlgebra.gradedPart K (Fin 1) k → ∀ b : FreeAlgebra K (Fin 1),
        Commute (treeMap K 0 a) (wheelMap K b) := fun ha hk b => by
    rw [commute_iff_lie_eq, lie_treeMap_wheelMap (mem_lieColour ha hk) 0 b,
      polyTupleDer_one_letter]
    simp
  simp only [Fin.sum_univ_one]
  exact ((htt.add_right (htw (hp 0).1 (hp 0).2 q')).add_left
    ((htw (hp' 0).1 (hp' 0).2 q).symm.add_right
      (commute_iff_lie_eq.2 (lie_wheelMap_wheelMap q q'))))

/-- The algebra of arrow diagrams on one strand is commutative. -/
theorem commute_arrowAlgebra_one (x y : ArrowAlgebra K 1) : Commute x y := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => exact Commute.zero_left y
  | hadd a b ha hb => exact ha.add_left hb
  | hof c D =>
    refine Commute.smul_left ?_ c
    induction y using ArrowAlgebra.induction_of with
    | h0 => exact Commute.zero_right _
    | hadd a b ha hb => exact ha.add_right hb
    | hof c' D' =>
      refine Commute.smul_right ?_ c'
      have hprod : ∀ {d r : ℕ} {a b : ArrowAlgebra K 1},
          a ∈ products K (∅ : Finset (Fin 1)) 0 d r →
          (∀ (f : Factor K 1), f.2.2 ∈ connected K ∅ f.1 f.2.1 → Commute f.2.2 b) →
            Commute a b := by
        intro d r a b ha hb
        induction ha using Submodule.span_induction with
        | zero => exact Commute.zero_left b
        | add u v _ _ hu hv => exact hu.add_left hv
        | smul c u _ hu => exact hu.smul_left c
        | mem u hu =>
          obtain ⟨l, hl, -, rfl⟩ := hu
          exact Commute.list_prod_left _ _ fun z hz => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hz
            exact hb f (hl.1 f hf)
      have hD : ∀ E : StrandDiagram 1, ArrowAlgebra.of K E ∈
          products K (∅ : Finset (Fin 1)) 0 E.degree E.degree := fun E =>
        degreePart_le_products K _ (Submodule.subset_span ⟨E, rfl, rfl⟩)
      exact hprod (hD D) fun f hf => (hprod (hD D') fun g hg =>
        commute_connected_one hg hf).symm

/-- What caps kill on one strand is absorbed on both sides. -/
theorem mul_mem_capKilled_one {x : ArrowAlgebra K 1} (hx : x ∈ ArrowAlgebra.capKilled K 1)
    (y : ArrowAlgebra K 1) : x * y ∈ ArrowAlgebra.capKilled K 1 := by
  rw [(commute_arrowAlgebra_one x y).eq]
  exact ArrowAlgebra.mul_mem_capKilled y hx

/-- The left ideal of the diagrams killed by a cap, on one strand. -/
noncomputable def capIdeal (K : Type*) [Field K] [CharZero K] :
    Ideal (ArrowAlgebra K 1) where
  carrier := ArrowAlgebra.capKilled K 1
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' y _ hx := ArrowAlgebra.mul_mem_capKilled y hx

instance : (capIdeal K).IsTwoSided := ⟨fun b h => mul_mem_capKilled_one h b⟩

omit [CharZero K] in
/-- The class of words one of which ends with a head is killed by caps. -/
theorem wordClass_mem_capKilled {n : ℕ} {w : Words n} {j : Fin n}
    {u : List (ℕ ⊕ ℕ)} {a : ℕ} (h : toLists w j = u ++ [Sum.inr a]) :
    wordClass K w ∈ ArrowAlgebra.capKilled K n := by
  unfold wordClass
  split_ifs with hc
  · refine Submodule.subset_span ⟨_, j, u.map (Sum.map (number w) (number w)), number w a, ?_, rfl⟩
    rw [StrandDiagram.ofWord_val (isValid_number hc)]
    simp [ArrowWord.rename, h]
  · exact Submodule.zero_mem _

/-- The multiplication after the coproduct keeps what caps kill on one strand. -/
theorem mulComul_mem_capKilled_one {x : ArrowAlgebra K 1}
    (hx : x ∈ ArrowAlgebra.capKilled K 1) :
    mulComul K 1 x ∈ ArrowAlgebra.capKilled K 1 := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨D, j, u, a, hD, rfl⟩ := hx
    rw [mulComul_apply, comul_of, map_sum]
    refine Submodule.sum_mem _ fun T _ => ?_
    rw [LinearMap.mul'_apply]
    have hk : ∀ P : ℕ → Bool, P a = true →
        wordClass K (keep P fun i => FreeMonoid.ofList (D.1 i)) ∈
          ArrowAlgebra.capKilled K 1 := fun P hP =>
      wordClass_mem_capKilled (j := j) (u := u.filter fun x => P (Sum.elim id id x)) (a := a) (by
        rw [toLists_keep]
        change (D.1 j).filter _ = _
        simp [hD, hP])
    by_cases h : inSet T a = true
    · exact mul_mem_capKilled_one (hk _ h) _
    · exact ArrowAlgebra.mul_mem_capKilled _ (hk _ (by simpa [inSet, outSet] using h))

/-- A class that the multiplication after the coproduct doubles modulo what caps kill is
connected modulo what caps kill. -/
theorem mem_connected_sup_capKilled {d : ℕ} (hd : d ≠ 0) {y : ArrowAlgebra K 1}
    (hy : y ∈ ArrowAlgebra.degreePart K 1 d)
    (h : mulComul K 1 y - (2 : K) • y ∈ ArrowAlgebra.capKilled K 1) :
    y ∈ connected K ∅ 0 d ⊔ ArrowAlgebra.capKilled K 1 := by
  set J := ArrowAlgebra.capKilled K 1
  have key : ∀ r, y ∈ products K (∅ : Finset (Fin 1)) 0 d (r + 1) ⊔ J →
      y ∈ products K (∅ : Finset (Fin 1)) 0 d 1 ⊔ J := by
    intro r
    induction r with
    | zero => exact id
    | succ r ih =>
      intro hr
      obtain ⟨a, ha, j, hj, rfl⟩ := Submodule.mem_sup.1 hr
      refine ih (Submodule.mem_sup.2 ?_)
      have e := mulComul_sub_mem (K := K) ha
      have h2 : mulComul K 1 a - (2 : K) • a ∈ J := by
        have := Submodule.sub_mem _ h
          (Submodule.sub_mem _ (mulComul_mem_capKilled_one hj) (J.smul_mem (2 : K) hj))
        convert this using 1
        rw [map_add, smul_add]
        abel
      have hne : ((2 : K) ^ (r + 1 + 1) - 2) ≠ 0 := two_pow_ne_two (by omega)
      refine ⟨((2 : K) ^ (r + 1 + 1) - 2)⁻¹ •
          ((2 : K) ^ (r + 1 + 1) • a - mulComul K 1 a), Submodule.smul_mem _ _ ?_,
        ((2 : K) ^ (r + 1 + 1) - 2)⁻¹ • (mulComul K 1 a - (2 : K) • a) + j,
        Submodule.add_mem _ (Submodule.smul_mem _ _ h2) hj, ?_⟩
      · rw [← neg_sub]
        exact Submodule.neg_mem _ e
      · rw [← add_assoc, ← smul_add, sub_add_sub_cancel, ← sub_smul, smul_smul,
          inv_mul_cancel₀ hne, one_smul]
  have h0 : y ∈ products K (∅ : Finset (Fin 1)) 0 d (d - 1 + 1) ⊔ J :=
    Submodule.mem_sup_left (by
      rw [show d - 1 + 1 = d by omega]
      exact degreePart_le_products K d hy)
  refine (sup_le_sup_right ?_ J) (key _ h0)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, hl, hlen, rfl⟩
  rcases l with _ | ⟨f, _ | ⟨g, l⟩⟩
  · exact absurd hl.2.2.symm hd
  · have e : f.2.1 = d := by simpa using hl.2.2
    rw [factorProd_cons, factorProd_nil, mul_one, ← e]
    exact connected_le_connected (fun i hi => absurd hi (Finset.notMem_empty i)) _
      (hl.1 f (List.mem_singleton_self f))
  · simp at hlen

end StrandWords

namespace ArrowSpace

open ArrowAlgebra StrandsPush

variable (K : Type*) [Field K] [CharZero K] (o : Bool) {n : ℕ}

omit [CharZero K] in
/-- A head at the top of a capped strand kills the placed diagram. -/
theorem strandsPlace_eq_zero_of_mem_capKilled {x : ArrowAlgebra K n}
    (hx : x ∈ capKilled K n) : strandsPlace K o n true x = 0 := by
  have hv : (parallel true n).skeleton.Valid := by
    rw [skeleton_parallel]
    exact valid_strands true n
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]
  | mem x hx =>
    obtain ⟨D, j, u, a, hD, rfl⟩ := hx
    have h0 : fill K o (parallel true n).frame (ArrowAlgebra.of K D) = 0 :=
      fill_eq_zero_of_mem_headAt K o ((parallel true n).isFrame_frame hv) (top := true) (j := j)
        (k := j.1) (s := (End.tangle j.1, [Mark.over j.1], End.cap j.1))
        (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩) (by simp)
        (Submodule.subset_span ⟨D, a, by simp [hD], rfl⟩)
    rw [fill_of K o ((parallel true n).isFrame_frame hv), fillIn_frame, skeleton_parallel] at h0
    rw [strandsPlace_of]
    exact h0

omit [CharZero K] in
/-- Modulo what caps kill, placing on capped strands has a left inverse. -/
theorem exists_mkQ_capKilled_comp_strandsPlace :
    ∃ Φ : Raw K o →ₗ[K] ArrowAlgebra K n ⧸ capKilled K n,
      ∀ x, Φ (strandsPlace K o n true x) = (capKilled K n).mkQ x := by
  obtain ⟨Φ, hΦ⟩ := exists_comp_placeMap_strands K o true (capKilled K n).mkQ
    fun _ D ⟨j, u, a, hD⟩ => (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span ⟨D, j, u, a, hD, rfl⟩)
  exact ⟨Φ, fun x => (hΦ n (Function.Embedding.refl _) x).trans
    (congrArg _ (placeHom_id (Function.Embedding.refl (Fin n)).injective x))⟩

variable {K o}

/-- **A group-like value on the skeleton of the cap is the exponential of wheels**, where the
arrow diagrams on the skeleton are placed on the capped strand. -/
theorem IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum_of_le {s : (foamSig o).Kind}
    (hs : ∀ m, part K o s m ≤ (degreePart K 1 m).map (strandsPlace K o 1 true))
    {y : ∀ m, ArrowSpace K o s m} (hg : IsGroupLike K o y) :
    ∃ g : KV.Ass K (Fin 1), IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1))
      (GradedCompletion.exp (wheelsOfTr (KV.tr.mk g))) fun m => (y m).1 := by
  choose X hX hXy using fun m => hs m (y m).2
  -- the quotient by what the cap kills, as a linear and as an algebra map
  let I := StrandWords.capIdeal K
  let q : ArrowAlgebra K 1 →ₐ[K] ArrowAlgebra K 1 ⧸ I := Ideal.Quotient.mkₐ K I
  have hq : ∀ {x}, q x = 0 ↔ x ∈ capKilled K 1 := Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨Φ, hΦ⟩ := exists_comp_placeMap_strands K o (n := 1) true q.toLinearMap
    fun _ D ⟨j, u, a, hD⟩ => hq.2 (Submodule.subset_span ⟨D, j, u, a, hD, rfl⟩)
  have hΦ' : ∀ x, Φ (strandsPlace K o 1 true x) = q.toLinearMap x := fun x =>
    (hΦ 1 (Function.Embedding.refl _) x).trans
      (congrArg _ (placeHom_id (Function.Embedding.refl (Fin 1)).injective x))
  obtain ⟨⟨d, hdv, hd0, hds, hy0⟩, z, hz, -, hsplit⟩ := hg
  have hcomul : ∀ m, TensorProduct.map q.toLinearMap q.toLinearMap
      (StrandWords.comul K 1 (X m)) =
        ∑ p ∈ Finset.range (m + 1), q (X p) ⊗ₜ[K] q (X (m - p)) := fun m => by
    rw [← map_split_eq_comul hΦ' (hX m) ((hz m).trans (hXy m).symm)]
    refine Finset.sum_congr rfl fun p hp => ?_
    have e := hsplit p (m - p)
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp))] at e
    rw [e, TensorProduct.map_tmul, ← hXy, ← hXy, hΦ', hΦ']
    rfl
  -- the term of degree zero is the skeleton
  have hone : strandsPlace K o 1 true 1 = of K o (strands true 1) := by
    rw [show (1 : ArrowAlgebra K 1) = ArrowAlgebra.of K (StrandDiagram.empty 1) from
      (map_one (ArrowAlgebra.mk K 1)).symm, strandsPlace_of]
    rfl
  have h1 : ((1 : ArrowAlgebra K 1 ⧸ I) ⊗ₜ[K] (1 : ArrowAlgebra K 1 ⧸ I)) ≠ 0 := fun h => by
    have h' := congrArg (LinearMap.mul' K (ArrowAlgebra K 1 ⧸ I)) h
    rw [LinearMap.mul'_apply, mul_one, map_zero, ← map_one q, hq] at h'
    have h'' := strandsPlace_eq_zero_of_mem_capKilled K o h'
    rw [hone] at h''
    exact of_ne_zero_of_chords_eq_nil K o (valid_strands true 1) rfl h''
  have hX0 : X 0 = 1 := by
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mem_degreePart_zero (hX 0)
    have hne : c ≠ 0 := fun h => by
      refine of_ne_zero_of_chords_eq_nil K o hdv hd0 ?_
      rw [← hy0, ← hXy 0, hc, h, zero_smul, map_zero]
    have e := hcomul 0
    rw [Finset.sum_range_one, Nat.sub_zero, hc, map_smul, map_smul, map_one,
      Algebra.TensorProduct.one_def, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one,
      map_smul, map_one, TensorProduct.smul_tmul_smul] at e
    have e' : c = c * c := smul_left_injective K h1 (by simpa using e)
    rw [hc, mul_right_cancel₀ hne ((one_mul c).trans e').symm, one_smul]
  -- the series and its logarithm
  let S : Series K 1 := GradedCompletion.mk _ fun m => ⟨X m, hX m⟩
  have hS0 : GradedCompletion.component (degreePart K 1) 0 S = 1 := by
    rw [GradedCompletion.component_mk]
    exact hX0
  have hℓ : ∀ m, GradedCompletion.component (degreePart K 1) m (GradedCompletion.log S) ∈
      StrandWords.connected K ∅ 0 m ⊔ capKilled K 1 := by
    let qq := Algebra.TensorProduct.map q q
    let P : ℕ → Submodule K ((ArrowAlgebra K 1 ⧸ I) ⊗[K] (ArrowAlgebra K 1 ⧸ I)) := fun _ => ⊤
    have : SetLike.GradedMonoid P :=
      { one_mem := Submodule.mem_top, mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top }
    let Δ : Series K 1 →ₐ[K] GradedCompletion P :=
      GradedCompletion.map (qq.comp (StrandWords.comul K 1)) fun _ _ _ => Submodule.mem_top
    let L : Series K 1 →ₐ[K] GradedCompletion P :=
      GradedCompletion.map (Algebra.TensorProduct.includeLeft.comp q) fun _ _ _ =>
        Submodule.mem_top
    let R : Series K 1 →ₐ[K] GradedCompletion P :=
      GradedCompletion.map (Algebra.TensorProduct.includeRight.comp q) fun _ _ _ =>
        Submodule.mem_top
    have hLR : Commute (L S) (R S) := by
      refine GradedCompletion.ext fun m => ?_
      rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
        ← Finset.Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [L, R, Prod.fst_swap, Prod.snd_swap, GradedCompletion.component_map,
        AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
    have hΔ : Δ S = L S * R S := by
      refine GradedCompletion.ext fun m => ?_
      rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Δ, L, R, GradedCompletion.component_map, GradedCompletion.component_mk,
        AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, S]
      exact hcomul m
    have h1 : ∀ φ : ArrowAlgebra K 1 →ₐ[K] (ArrowAlgebra K 1 ⧸ I) ⊗[K] (ArrowAlgebra K 1 ⧸ I),
        GradedCompletion.component P 0
          (GradedCompletion.map φ (fun _ _ _ => Submodule.mem_top) S) = 1 := fun φ => by
      rw [GradedCompletion.component_map, hS0, map_one]
    have hlog : Δ (GradedCompletion.log S) =
        L (GradedCompletion.log S) + R (GradedCompletion.log S) := by
      simp only [Δ, L, R, GradedCompletion.map_log]
      rw [show GradedCompletion.map _ _ S = L S * R S from hΔ,
        GradedCompletion.log_mul (h1 _) (h1 _) hLR]
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · rw [GradedCompletion.component_zero_log]
      exact Submodule.zero_mem _
    have hm' := congrArg (fun T => LinearMap.mul' K _ (GradedCompletion.component P m T)) hlog
    simp only [Δ, L, R, map_add, GradedCompletion.component_map, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      LinearMap.mul'_apply, mul_one, one_mul] at hm'
    have hmul : ∀ t : ArrowAlgebra K 1 ⊗[K] ArrowAlgebra K 1,
        LinearMap.mul' K _ (qq t) = q (LinearMap.mul' K _ t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [qq]
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [hmul, ← StrandWords.mulComul_apply, ← two_smul K] at hm'
    refine StrandWords.mem_connected_sup_capKilled hm (GradedCompletion.component_mem m _) ?_
    rw [← hq, map_sub, map_smul, hm', sub_self]
  -- the wheels
  choose a ha b hb hab using fun m => Submodule.mem_sup.1 (hℓ m)
  choose p w hp hw haw using fun m => StrandWords.exists_treeMap_add_wheelMap (ha m)
  refine ⟨GradedCompletion.mk _ fun m => ⟨w m, hw m⟩, fun m => ?_⟩
  let Q : ℕ → Submodule K (ArrowAlgebra K 1 ⧸ I) := fun _ => ⊤
  have : SetLike.GradedMonoid Q :=
    { one_mem := Submodule.mem_top, mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top }
  let qS : Series K 1 →ₐ[K] GradedCompletion Q := GradedCompletion.map q fun _ _ _ =>
    Submodule.mem_top
  have e : qS (GradedCompletion.log S) = qS (wheelsOfTr (KV.tr.mk
      (GradedCompletion.mk _ fun m => ⟨w m, hw m⟩))) := by
    refine GradedCompletion.ext fun k => ?_
    simp only [qS, GradedCompletion.component_map, StrandWords.component_wheelSum,
      GradedCompletion.component_mk]
    rw [← sub_eq_zero, ← map_sub, hq, ← hab k, haw k, Fin.sum_univ_one]
    have h0 : StrandWords.treeMap K 0 (p k 0) ∈ capKilled K 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have h : p 0 0 = 0 := by
          have h' := StrandWords.mem_lieColour (hp 0 0).1 (hp 0 0).2
          refine (Submodule.mem_bot K).1 ((Submodule.span_le.2 ?_) h')
          rintro _ ⟨T, c, Y, hT, hY, rfl⟩
          rw [hY.eq_zero_of_empty (Finset.card_eq_zero.1 hT), map_zero]
          exact Submodule.zero_mem _
        rw [h, map_zero]
        exact Submodule.zero_mem _
      · exact treeMap_mem_capKilled 0
          (FreeAlgebra.repr_eq_zero_of_mem_gradedPart (hp k 0).2 (by simpa using hk.ne))
    convert Submodule.add_mem _ h0 (hb k) using 1
    abel
  have e' := congrArg (GradedCompletion.component Q m) (congrArg GradedCompletion.exp e)
  simp only [qS] at e'
  rw [← GradedCompletion.map_exp, ← GradedCompletion.map_exp, GradedCompletion.exp_log hS0,
    GradedCompletion.component_map, GradedCompletion.component_map,
    GradedCompletion.component_mk] at e'
  rw [← sub_eq_zero, ← map_sub, hq] at e'
  have h := strandsPlace_eq_zero_of_mem_capKilled K o e'
  rw [map_sub, sub_eq_zero, hXy] at h
  exact h

/-- **A group-like value of orientable foams on the skeleton of the cap is the exponential of
wheels.** -/
theorem IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum {s : oSkeletonSig.Kind}
    (hs : IsOnSkeleton true s (strands true 1)) {y : ∀ m, ArrowSpace K true s m}
    (hg : IsGroupLike K true y) :
    ∃ g : KV.Ass K (Fin 1), IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
      (GradedCompletion.exp (wheelsOfTr (KV.tr.mk g))) fun m => (y m).1 :=
  hg.exists_isPlacedOnStrands_exp_wheelSum_of_le fun m => part_le_map_strandsPlace K hs m

end ArrowSpace

end WFoamB
