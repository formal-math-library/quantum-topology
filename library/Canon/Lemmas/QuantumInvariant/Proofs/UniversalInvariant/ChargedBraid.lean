/-
The coloured traces of a closed braid with charges on its components.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Core
import Canon.Bridge.Proofs.QuantumLie.ColouredTrace
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.ChargedAlgebra
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.ChargedTangle

/-!
# Charges on the components of a closed braid

Let `ev a : H' → H` be algebra maps of ribbon Hopf algebras, one for each charge `a`, which send the
R-matrix of `H'` to a multiple of that of `H` and the balanced element to the balanced element. The
value of a closed braid for a sum of traces, each seen with its own charge, is then the sum over the
colourings of the components of the traces for `H`, times the powers of these scalars to the linking
numbers and framings of the closure.

## Main results

* `QuantumInvariant.ChargedBraid.closedWordValue_eq_sum_trace`
* `QuantumInvariant.ChargedBraid.closedWordValue_eq_sum_colouredTrace`: for the quantum group modulo
  `ℏ ^ N` the traces are the coloured traces over power series.
-/

noncomputable section

open scoped TensorProduct Manifold
open ReshetikhinTuraev Braid

namespace QuantumInvariant.ChargedBraid

variable {n : ℕ}

section Count

variable {C : Type*} [DecidableEq C]

/-- The crossings between two labels, counted for the left and for the right strand. -/
theorem weightedExponent_add_comm (κ : Fin n → C) (c d : C) (w : List (Fin (n - 1) × Bool))
    (p : Equiv.Perm (Fin n)) :
    weightedExponent (fun x y => if x = c ∧ y = d then 1 else 0) w (κ ∘ p) +
        weightedExponent (fun x y => if x = d ∧ y = c then 1 else 0) w (κ ∘ p) =
      ∑ a, ∑ b, (if κ a = c then 1 else 0) * (if κ b = d then 1 else 0) * crossingAux w p a b := by
  induction w generalizing p with
  | nil => simp [weightedExponent_nil, crossingAux]
  | cons l w ih =>
    rw [sum_crossingAux_cons, ← ih, weightedExponent_cons, weightedExponent_cons,
      show (κ ∘ p) ∘ Braid.BraidGroup.adjSwap n l.1 = κ ∘ (p * Braid.BraidGroup.adjSwap n l.1)
        from rfl]
    obtain ⟨i, b⟩ := l
    simp only [Function.comp_apply]
    cases b <;> simp [← ite_and, and_comm] <;> ring

/-- The crossings between two components of a closed braid are twice their linking number. -/
theorem weightedExponent_add_comm_mk (w : List (Fin (n - 1) × Bool)) (c d : Component w) :
    weightedExponent (fun x y => if x = c ∧ y = d then 1 else 0) w (Component.mk w) +
        weightedExponent (fun x y => if x = d ∧ y = c then 1 else 0) w (Component.mk w) =
      2 * linkingMatrix w c d := by
  refine (weightedExponent_add_comm (Component.mk w) c d w 1).trans ?_
  rw [two_mul_linkingMatrix]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [crossing, ← ite_and, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero]
  split_ifs <;> simp_all

/-- **Symmetric weights of the crossings.** The product of symmetric weights over the crossings of a
closed braid is that over the entries of the linking matrix. -/
theorem prod_zpow_weightedExponent {A : Type*} [CommGroup A] (w : List (Fin (n - 1) × Bool))
    {b : Component w → Component w → A} (hb : ∀ c d, b c d = b d c) :
    ∏ c, ∏ d, b c d ^ weightedExponent (fun x y => if x = c ∧ y = d then 1 else 0) w
        (Component.mk w) =
      ∏ c, ∏ d, b c d ^ linkingMatrix w c d := by
  rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type', ← div_eq_one,
    ← Finset.prod_div_distrib]
  refine Finset.prod_involution (fun x _ => x.swap) (fun ⟨c, d⟩ _ => ?_) (fun ⟨c, d⟩ _ h e => h ?_)
    (fun _ _ => Finset.mem_univ _) fun _ _ => rfl
  · have h := weightedExponent_add_comm_mk w c d
    simp only [Prod.swap]
    rw [hb d c, linkingMatrix_apply_comm w d c, div_mul_div_comm, ← zpow_add, ← zpow_add, h,
      two_mul, div_self']
  · obtain rfl : d = c := congrArg Prod.fst e
    exact div_eq_one.2 (congrArg (b d d ^ ·) (mul_left_cancel₀ two_ne_zero
      ((two_mul _).trans (weightedExponent_add_comm_mk w d d))))

end Count

section Beads

open Canon.BraidBeads ChargedTangle

variable {k H H' G : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring H'] [HopfAlgebra k H']
  {R' : H' ⊗[k] H'} {v' : H'} (hv' : Canon.IsRibbonElement R' v') {R : H ⊗[k] H} {v : H}
  (hv : Canon.IsRibbonElement R v) {ev : G → H' →ₐ[k] H} {β : G → G → kˣ}
  (hR : ∀ a b, Algebra.TensorProduct.map (ev a) (ev b) R' = β a b • R)

include hR in
/-- The beads of a letter on strands with charges. -/
theorem powerMap_letterBeads {N : ℕ} (d : Fin N → G) (o : Bool) (p q : Fin N) :
    powerMap (fun i => ev (d i)) (letterBeads hv' o p q) =
      (if o then β (d p) (d q) else (β (d q) (d p))⁻¹) • letterBeads hv o p q := by
  have h : ∀ p q (u : kˣ) {x : H' ⊗[k] H'} {y : H ⊗[k] H},
      Algebra.TensorProduct.map (ev (d p)) (ev (d q)) x = u • y →
      powerMap (fun i => ev (d i)) (legs k p q x) = u • legs k p q y := fun p q u x y h =>
    (powerMap_place _ p q x).trans ((congrArg (legs k p q) h).trans (map_smul _ (u : k) y))
  cases o
  · refine h q p _ ?_
    have := map_inverse hR hv'.isUniversalRMatrix.isUnit (d q) (d p)
    rwa [← hv'.isUniversalRMatrix.isUnit.unit_spec, ← hv.isUniversalRMatrix.isUnit.unit_spec,
      Ring.inverse_unit, Ring.inverse_unit] at this
  · exact h p q _ (hR _ _)

include hR in
/-- The beads of a braid word on strands with charges, given by labels. -/
theorem powerMap_strandBeads {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C] (d : Fin N → G)
    (X : C → G) (w : Canon.BraidWord n) (lab : Fin n → C) (ν : ℕ → Fin N)
    (hν : ∀ q : Fin n, d (ν q) = X (lab q)) :
    powerMap (fun i => ev (d i)) (strandBeads hv' (Canon.CableFormula.natLetters w) ν) =
      (∏ x, ∏ y, β (X x) (X y) ^
          weightedExponent (fun a b => if a = x ∧ b = y then 1 else 0) w lab) •
        strandBeads hv (Canon.CableFormula.natLetters w) ν := by
  induction w generalizing lab ν with
  | nil => simp [Canon.CableFormula.natLetters, weightedExponent_nil]
  | cons a w ih =>
    change powerMap _ (strandBeads hv' (Canon.CableFormula.natLetters w)
      (ν ∘ Equiv.swap (a.1 : ℕ) (a.1 + 1)) * letterBeads hv' a.2 (ν a.1) (ν (a.1 + 1))) =
      _ • (strandBeads hv (Canon.CableFormula.natLetters w)
        (ν ∘ Equiv.swap (a.1 : ℕ) (a.1 + 1)) * letterBeads hv a.2 (ν a.1) (ν (a.1 + 1)))
    have hprod : ∀ s t : C, ∏ x, ∏ y, β (X x) (X y) ^ (if s = x ∧ t = y then (1 : ℤ) else 0) =
        β (X s) (X t) := fun s t => by
      rw [Finset.prod_eq_single s (fun x _ h => by simp [h.symm]) (by simp),
        Finset.prod_eq_single t (fun y _ h => by simp [h.symm]) (by simp)]
      simp
    rw [map_mul, powerMap_letterBeads hv' hv hR, ih (lab ∘ Braid.BraidGroup.adjSwap n a.1),
      smul_mul_smul_comm]
    · congr 1
      simp only [weightedExponent_cons, zpow_add, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      have h₁ := hν ⟨a.1, by omega⟩
      have h₂ := hν ⟨a.1 + 1, by omega⟩
      simp only at h₁ h₂
      rw [h₁, h₂]
      split_ifs
      · exact (hprod _ _).symm
      · simp only [zpow_neg, Finset.prod_inv_distrib, hprod]
    · intro q
      rw [Function.comp_apply, Function.comp_apply, ← hν]
      refine congrArg (fun q => d (ν q)) ?_
      simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl

variable {S : Type*} [Fintype S] [DecidableEq S] {ρ : H →ₐ[k] Matrix S S k}
  {ρ' : H' →ₐ[k] Matrix S S k} {J : Type*} {P : J → Matrix S S k} {c : J → G}
  (hρ : ∀ j x, ρ' x * P j = ρ (ev (c j) x) * P j)

include hρ in
/-- Beads cut down to the colours `f` of the strands. -/
theorem beadMatrix_mul_piKronecker {N : ℕ} (f : Fin N → J) (z : ⨂[k] _ : Fin N, H') :
    beadMatrix ρ' (Fin N) z *
        Canon.piKronecker k (fun _ : Fin N => S) (PiTensorProduct.tprod k fun p => P (f p)) =
      beadMatrix ρ (Fin N) (powerMap (fun p => ev (c (f p))) z) *
        Canon.piKronecker k (fun _ : Fin N => S) (PiTensorProduct.tprod k fun p => P (f p)) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul, smul_mul_assoc, powerMap_tprod, beadMatrix_tprod, ← map_mul,
      PiTensorProduct.tprod_mul_tprod]
    congr 3
    exact funext fun p => hρ _ _
  | add y z hy hz => simp only [map_add, add_mul, hy, hz]

variable (hg : ∀ a, ev a (Canon.balancedElement hv') = Canon.balancedElement hv)

include hg in
/-- The inverse of the balanced element. -/
theorem map_antipode_balancedElement (a : G) :
    ev a (HopfAlgebra.antipode k (Canon.balancedElement hv')) =
      HopfAlgebra.antipode k (Canon.balancedElement hv) := by
  have h' := (Canon.isPivotalElement_balancedElement hv').isGroupLikeElem
  have h := (Canon.isPivotalElement_balancedElement hv).isGroupLikeElem
  refine left_inv_eq_right_inv (a := Canon.balancedElement hv) ?_ h.mul_antipode_cancel
  rw [← hg a, ← map_mul, h'.antipode_mul_cancel, map_one]

include hR hρ hg in
/-- The matrices of the letters of a closed braid with charges on its strands. -/
theorem prod_letters_mul_piKronecker [NeZero n] {C : Type*} [Fintype C] [DecidableEq C]
    (w : Canon.BraidWord n) (l : Fin n → C) (f : C → J) :
    ((w.reverse : Canon.BraidWord n).map fun a =>
        positionPerm k S (Equiv.swap (Canon.BraidGroup.left a.1) (Canon.BraidGroup.right a.1)) *
          beadMatrix ρ' (Fin n) (letterBeads hv' a.2 (Canon.BraidGroup.left a.1)
            (Canon.BraidGroup.right a.1))).prod *
      Canon.piKronecker k (fun _ : Fin n => S) (PiTensorProduct.tprod k fun p =>
        ρ' (HopfAlgebra.antipode k (Canon.balancedElement hv')) * P (f (l p))) =
    (∏ x, ∏ y, β (c (f x)) (c (f y)) ^
        weightedExponent (fun a b => if a = x ∧ b = y then 1 else 0) w l) •
      (((w.reverse : Canon.BraidWord n).map fun a =>
          positionPerm k S (Equiv.swap (Canon.BraidGroup.left a.1) (Canon.BraidGroup.right a.1)) *
            beadMatrix ρ (Fin n) (letterBeads hv a.2 (Canon.BraidGroup.left a.1)
              (Canon.BraidGroup.right a.1))).prod *
        Canon.piKronecker k (fun _ : Fin n => S) (PiTensorProduct.tprod k fun p =>
          ρ (HopfAlgebra.antipode k (Canon.balancedElement hv)) * P (f (l p)))) := by
  set K := Canon.piKronecker k (fun _ : Fin n => S)
    (PiTensorProduct.tprod k fun p => P (f (l p))) with hK
  have h : ∀ M : Matrix S S k, Canon.piKronecker k (fun _ : Fin n => S)
      (PiTensorProduct.tprod k fun p => M * P (f (l p))) =
        Canon.piKronecker k (fun _ : Fin n => S) (PiTensorProduct.tprod k fun _ => M) * K :=
    fun M => by
      rw [hK, ← map_mul, PiTensorProduct.tprod_mul_tprod]
      rfl
  have hw := powerMap_strandBeads hv' hv hR (fun p => c (f (l p))) (fun x => c (f x)) w l topName
    fun q => by rw [topName_val]
  have hc : powerMap (fun p => ev (c (f (l p)))) (closingBeads hv' (Fin n)) =
      closingBeads hv (Fin n) := by
    rw [closingBeads, powerMap_tprod]
    simp only [map_antipode_balancedElement hv' hv hg]
    rfl
  rw [h, h, ← positionPerm_mul_beadMatrix_wordBeads, ← positionPerm_mul_beadMatrix_wordBeads,
    ← beadMatrix_tprod, ← beadMatrix_tprod, mul_assoc, mul_assoc, ← mul_assoc (beadMatrix ρ' _ _),
    ← mul_assoc (beadMatrix ρ _ _), ← map_mul, ← map_mul, beadMatrix_mul_piKronecker hρ, map_mul]
  refine (congrArg (fun z => _ * (beadMatrix ρ (Fin n) z * K)) (congrArg₂ (· * ·) hw hc)).trans ?_
  rw [smul_mul_assoc]
  simp only [Units.smul_def, map_smul, smul_mul_assoc, mul_smul_comm]
  rfl

end Beads

section Blocks

open Canon.BraidBeads Canon.FormalQuantumGroup ChargedTangle

variable {k H H' G : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring H'] [HopfAlgebra k H']
  {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}

/-- The sum of representations in matrices. -/
def blockRep (φ : ∀ j, H →ₐ[k] Matrix (Fin (size j)) (Fin (size j)) k) :
    H →ₐ[k] Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) k :=
  (blockHom k size).comp (AlgHom.pi φ)

variable (φ : ∀ j, H →ₐ[k] Matrix (Fin (size j)) (Fin (size j)) k)

theorem blockRep_apply (x : H) : blockRep φ x = Matrix.blockDiagonal' fun j => φ j x := rfl

omit [Fintype J] in
/-- The projection to a colour is the unit of its block. -/
theorem colourProjection_eq (j : J) :
    colourProjection (size := size) k j = Matrix.blockDiagonal' (Pi.single j 1) := by
  have h : (Pi.single j 1 : ∀ i, Matrix (Fin (size i)) (Fin (size i)) k) =
      fun i => Matrix.diagonal fun _ => if i = j then 1 else 0 := by
    funext i
    split_ifs with hi
    · subst hi
      simp
    · simp [hi]
  rw [h, Matrix.blockDiagonal'_diagonal]
  rfl

/-- Behind the projection to a colour only the representation of this colour is left. -/
theorem blockRep_mul_colourProjection (j : J) (x : H) :
    blockRep φ x * colourProjection k j = Matrix.blockDiagonal' (Pi.single j (φ j x)) := by
  rw [colourProjection_eq, blockRep_apply, ← Matrix.blockDiagonal'_mul]
  exact congrArg _ ((Pi.single_mul_right (f := fun i => φ i x) 1).symm.trans (by rw [mul_one]))

theorem trace_blockRep_mul_colourProjection (j : J) (x : H) :
    (blockRep φ x * colourProjection k j).trace = (φ j x).trace := by
  rw [blockRep_mul_colourProjection, Matrix.trace_blockDiagonal', Fintype.sum_eq_single j
    fun i hi => by rw [Pi.single_eq_of_ne hi, Matrix.trace_zero], Pi.single_eq_same]

theorem commute_blockRep_colourProjection (j : J) (x : H) :
    Commute (blockRep φ x) (colourProjection k j) := by
  refine (blockRep_mul_colourProjection φ j x).trans ?_
  rw [colourProjection_eq, blockRep_apply, ← Matrix.blockDiagonal'_mul]
  exact congrArg _ (.trans (by rw [one_mul]) (Pi.single_mul_left (f := fun i => φ i x) 1))

variable (ev : G → H' →ₐ[k] H) (c : J → G)

/-- On one colour a sum of representations with charges is the sum of the representations. -/
theorem blockRep_comp_mul_colourProjection (j : J) (x : H') :
    blockRep (fun j => (φ j).comp (ev (c j))) x * colourProjection k j =
      blockRep φ (ev (c j) x) * colourProjection k j := by
  rw [blockRep_mul_colourProjection, blockRep_mul_colourProjection]
  rfl

variable {R' : H' ⊗[k] H'} {v' : H'} (hv' : Canon.IsRibbonElement R' v') {R : H ⊗[k] H} {v : H}
  (hv : Canon.IsRibbonElement R v) {ev : G → H' →ₐ[k] H} {β : G → G → kˣ}
  (hR : ∀ a b, Algebra.TensorProduct.map (ev a) (ev b) R' = β a b • R)
  (hg : ∀ a, ev a (Canon.balancedElement hv') = Canon.balancedElement hv)
  (hβ : ∀ a b, β a b = β b a)

include hR hg hβ in
/-- **The value of a closed braid with charges.** For a sum of traces with charges it is the sum
over the colourings of the components of the traces of the matrices of the letters, times the
scalars to the power of the linking numbers and framings. -/
theorem closedWordValue_eq_sum_trace {χ : J → H →ₗ[k] k}
    (hχ : ∀ j x, χ j (HopfAlgebra.antipode k (Canon.balancedElement hv) * x) = (φ j x).trace)
    {n m : ℕ} [NeZero m]
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {u : List (Fin (m - 1) × Bool)} {e : Fin n → Component u} (hu : IsFramedClosure u L e) :
    closedWordValue hv' ((∑ j, χ j ∘ₗ (ev (c j)).toLinearMap) ∘ₗ
        LinearMap.mulLeft k (HopfAlgebra.antipode k (Canon.balancedElement hv'))) u =
      ∑ κ : Component u → J, ((∏ i, ∏ j, β (c (κ (e i))) (c (κ (e j))) ^
          L.toLink.linkingMatrix L.framing i j : kˣ) : k) *
        (((u.reverse : Canon.BraidWord m).map fun a =>
            positionPerm k (Σ j, Fin (size j))
                (Equiv.swap (Canon.BraidGroup.left a.1) (Canon.BraidGroup.right a.1)) *
              beadMatrix (blockRep φ) (Fin m) (letterBeads hv a.2 (Canon.BraidGroup.left a.1)
                (Canon.BraidGroup.right a.1))).prod *
          Canon.piKronecker k (fun _ : Fin m => Σ j, Fin (size j))
            (PiTensorProduct.tprod k fun p =>
              blockRep φ (HopfAlgebra.antipode k (Canon.balancedElement hv)) *
                colourProjection k (κ (Component.mk u p)))).trace := by
  set φ' := fun j => (φ j).comp (ev (c j))
  have hμ : (∑ j, χ j ∘ₗ (ev (c j)).toLinearMap) ∘ₗ
        LinearMap.mulLeft k (HopfAlgebra.antipode k (Canon.balancedElement hv')) =
      ∑ j, (1 : k) • (Matrix.traceLinearMap _ k k ∘ₗ
        LinearMap.mulRight k (colourProjection k j) ∘ₗ (blockRep φ').toLinearMap) :=
    LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, one_smul, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul,
        map_antipode_balancedElement hv' hv hg, hχ, Matrix.traceLinearMap_apply,
        trace_blockRep_mul_colourProjection]
      rfl
  rw [hμ, closedWordValue_sum_trace (blockRep φ') hv' (colourProjection k)
    (colourProjection_mul_self k) (commute_blockRep_colourProjection φ') (fun _ => 1) u
    (Component.mk_surjective u) fun p q => by rw [Component.mk_eq_mk_iff, inv_toPerm_ofWord]]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Finset.prod_const_one, one_mul, prod_letters_mul_piKronecker hv' hv hR
    (blockRep_comp_mul_colourProjection φ ev c) hg u (Component.mk u) κ,
    prod_zpow_weightedExponent u fun x y => hβ _ _, Units.smul_def, Matrix.trace_smul, smul_eq_mul]
  refine congrArg (fun z : kˣ => (z : k) * _) ?_
  rw [← hu.bijective.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hu.bijective.prod_comp]
  exact Finset.prod_congr rfl fun j _ => by rw [hu.linkingMatrix_apply]

end Blocks

section Lattices

open Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] {k : Type*} [Field k] [Algebra ℚ k] {D : Canon.CartanDatum I}
  {d : I → kˣ} {w₀ : List I} {N : ℕ}

/-- The balanced trace without its pivot. -/
theorem truncFunctional_balancedTrace_truncBalanced_mul {r : ℕ} (φ : MatrixRep D.a d r)
    (x : Truncation D.a d N) :
    truncFunctional (φ.balancedTrace w₀) (truncBalanced D d w₀ N (-1) * x) =
      (φ.truncRep x).trace := by
  have h : ∀ y, truncFunctional (φ.balancedTrace w₀) y =
      truncFunctional φ.plainTrace (truncBalanced D d w₀ N 1 * y) := fun y => by
    obtain ⟨y, rfl⟩ := truncMk_surjective y
    simp only [truncBalanced, ← map_mul, truncFunctional_truncMk]
    simp [MatrixRep.balancedTrace]
  rw [h, ← mul_assoc, truncBalanced_mul_neg, one_mul]
  obtain ⟨x, rfl⟩ := truncMk_surjective x
  rw [truncFunctional_truncMk, MatrixRep.plainTrace_apply, map_sum]
  rfl

variable [DecidableEq I] [CharZero k] [IsSymmetrisedCartan D.a d] (h : IsStandardData D d w₀)
  {J Γ : Type*} {size : J → ℕ} (Λ : ∀ j, LatticeRep D (1 : k) d (size j))
  (hΛ : ∀ j, ∃ (a : I → ℕ) (i : Fin (size j)), IsSimpleLattice (Λ j) (fun i => a i) i)
  [CommRing Γ] [Fintype Γ] [DecidableEq Γ] (ψ : AddChar Γ (TruncScalar k N)ˣ)
  [Fintype J] [DecidableEq J]

include hΛ in
/-- **Coloured traces with charges.** Modulo `ℏ ^ N` the value of a closed braid for the sum of the
quantum traces of the colours with charges `c` is the sum over the colourings of the components of
the coloured traces, times the numbers `ψ (c i * c j)` to the power of the linking numbers and
framings. -/
theorem closedWordValue_eq_sum_colouredTrace (c : J → Γ) {n m : ℕ} [NeZero m]
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {u : List (Fin (m - 1) × Bool)} {e : Fin n → Component u} (hu : IsFramedClosure u L e) :
    Canon.BraidBeads.closedWordValue (ChargedAlgebra.isRibbonElement_ribbon
        ((Units.coeHom _).compAddChar ψ) (isRibbonElement_truncRibbon (N := N) h))
      ((∑ j, truncFunctional (N := N) ((Λ j).toMatrixRep.balancedTrace w₀) ∘ₗ
          (ChargedAlgebra.ev (TruncScalar k N) (c j)).toLinearMap) ∘ₗ
        LinearMap.mulLeft (TruncScalar k N) (HopfAlgebra.antipode (TruncScalar k N)
          (Canon.balancedElement (ChargedAlgebra.isRibbonElement_ribbon
            ((Units.coeHom _).compAddChar ψ) (isRibbonElement_truncRibbon (N := N) h))))) u =
      ∑ κ : Component u → J, ((∏ i, ∏ j, ψ (c (κ (e i)) * c (κ (e j))) ^
          L.toLink.linkingMatrix L.framing i j : (TruncScalar k N)ˣ) : TruncScalar k N) *
        Ideal.Quotient.mk _ (colouredTrace Λ h (κ ∘ Component.mk u) u) := by
  choose a i hΛ using hΛ
  have hG := balancedElement_truncRibbon (N := N) h
  refine (closedWordValue_eq_sum_trace (fun j => (Λ j).toMatrixRep.truncRep) c _
    (isRibbonElement_truncRibbon h) (β := fun a b => ψ (a * b))
    (ChargedAlgebra.evPair_rMatrix ((Units.coeHom _).compAddChar ψ) _)
    (ChargedAlgebra.ev_balancedElement ((Units.coeHom _).compAddChar ψ) _)
    (fun a b => by rw [mul_comm]) (fun j x => ?_) hu).trans ?_
  · rw [hG, antipode_truncBalanced]
    exact truncFunctional_balancedTrace_truncBalanced_mul _ x
  · refine Finset.sum_congr rfl fun κ _ => congrArg _ ?_
    rw [← colouredTrace_reverse Λ h hΛ fun j i => Int.natCast_nonneg _]
    exact trace_beads_eq_colouredTrace Λ h (isRibbonElement_truncRibbon h) hG h.coe_scaling _ _

end Lattices

end QuantumInvariant.ChargedBraid
