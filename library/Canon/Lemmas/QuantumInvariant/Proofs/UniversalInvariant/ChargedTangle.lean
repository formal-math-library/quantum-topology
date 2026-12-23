/-
The universal invariant of a bottom tangle under algebra maps that change the R-matrix by scalars.
-/
import Canon.Lemmas.ComplementaryLemmas.QuantumLink.LegCount
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.UniversalInvariant

/-!
# Charges on the components of a bottom tangle

Let `ev a : H' → H` be algebra maps of Hopf algebras, one for each charge `a` in a group, which send
the R-matrix of `H'` to a multiple of that of `H` and the antipode to the antipode with the opposite
charge. On the components of a bottom tangle with charges they send the universal invariant for `H'`
to that for `H`, times the powers of these scalars to the linking numbers of the closure.

## Main result

* `QuantumInvariant.ChargedTangle.map_universalInvariant`
-/

open TensorProduct Diagram Diagram.Sliced
open scoped Manifold

namespace QuantumInvariant.ChargedTangle

open ComplementaryLemmas.QuantumLink (isAnti legSign legCount legCount_eq_linkingMatrix)
open Hopf (balancingElement balancingElement_eq_balancedElement beadMul beadSlots secondLegSlot
  slotElement slotMap tangleBeads_eq_bottomBeads universalInvariant)
open Published3.Links.BeadProduct

variable {k H H' : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring H'] [HopfAlgebra k H']

/-- The tensor product of algebra maps. -/
noncomputable def powerMap {N : ℕ} (f : Fin N → H' →ₐ[k] H) :
    (⨂[k] _ : Fin N, H') →ₐ[k] ⨂[k] _ : Fin N, H :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.tprod k).compLinearMap fun p => (f p).toLinearMap)
    (congrArg (PiTensorProduct.tprod k) (funext fun p => map_one (f p)))
    fun _ _ => (congrArg (PiTensorProduct.tprod k) (funext fun p => map_mul (f p) _ _)).trans
      (PiTensorProduct.tprod_mul_tprod _ _).symm

theorem powerMap_tprod {N : ℕ} (f : Fin N → H' →ₐ[k] H) (x : Fin N → H') :
    powerMap f (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k fun p => f p (x p) := by
  simp [powerMap, PiTensorProduct.liftAlgHom]

theorem toLinearMap_powerMap {N : ℕ} (f : Fin N → H' →ₐ[k] H) :
    (powerMap f).toLinearMap = PiTensorProduct.map fun p => (f p).toLinearMap :=
  PiTensorProduct.ext (MultilinearMap.ext fun x => by simp [powerMap_tprod])

theorem powerMap_single {N : ℕ} (f : Fin N → H' →ₐ[k] H) (p : Fin N) (x : H') :
    powerMap f (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => H') p x) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ => H) p (f p x) := by
  rw [PiTensorProduct.singleAlgHom_apply, powerMap_tprod, PiTensorProduct.singleAlgHom_apply]
  refine congrArg _ (funext fun q => ?_)
  rw [MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply]
  by_cases h : q = p
  · subst h; simp
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h, map_one]

variable {G : Type*} [AddCommGroup G] {ev : G → H' →ₐ[k] H}
  (hS : ∀ a x, ev a (HopfAlgebra.antipode k x) = HopfAlgebra.antipode k (ev (-a) x))

/-- The charge with which a bead is seen: opposite where the antipode is applied. -/
def beadCharge (c : ℕ → G) (s : ℕ × Bead) : G := if isAnti s.2 then -c s.1 else c s.1

include hS in
/-- The content of a slot. -/
theorem powerMap_slotMap (c : ℕ → G) {n i : ℕ} (hi : i < n) (b : Bead) (x : H') :
    powerMap (fun i : Fin n => ev (c i)) (slotMap k (HopfAlgebra.antipode k) n (some (i, b)) x) =
      slotMap k (HopfAlgebra.antipode k) n (some (i, b)) (ev (beadCharge c (i, b)) x) := by
  have h := powerMap_single (k := k) (fun i : Fin n => ev (c i)) ⟨i, hi⟩
  rcases b with ⟨_, _, _, _ | _⟩ | m
  · simpa [slotMap, hi, beadCharge, isAnti] using h x
  · simpa [slotMap, hi, beadCharge, isAnti, hS] using h (HopfAlgebra.antipode k x)
  · simpa [slotMap, hi, beadCharge, isAnti] using h x

include hS in
/-- The multiplication of the beads along the strands. -/
theorem powerMap_lift_beadMul (c : ℕ → G) {n : ℕ} {slots : List (ℕ × Bead)}
    (hc : ∀ s ∈ slots, s.1 < n) (x : ⨂[k] _ : Fin slots.length, H') :
    powerMap (fun i : Fin n => ev (c i)) (PiTensorProduct.lift
        (beadMul k (HopfAlgebra.antipode k) n slots.length slots) x) =
      PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots)
        (powerMap (fun p : Fin slots.length => ev (beadCharge c slots[p])) x) := by
  refine LinearMap.congr_fun (f := (powerMap fun i : Fin n => ev (c i)).toLinearMap ∘ₗ
    PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots))
    (g := PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots) ∘ₗ
      (powerMap fun p : Fin slots.length => ev (beadCharge c slots[p])).toLinearMap)
    (PiTensorProduct.ext (MultilinearMap.ext fun y => ?_)) x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    powerMap_tprod, PiTensorProduct.lift.tprod, beadMul, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun p => ?_))
  rw [Function.comp_apply, List.getElem?_eq_getElem p.isLt]
  exact powerMap_slotMap hS c (hc _ (List.getElem_mem p.isLt)) _ _

/-- A two-tensor in two slots. -/
theorem powerMap_place {N : ℕ} (f : Fin N → H' →ₐ[k] H) (p q : Fin N) (z : H' ⊗[k] H') :
    powerMap f (LinearMap.mul' k _ (TensorProduct.map
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => H') p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => H') q).toLinearMap z)) =
      LinearMap.mul' k _ (TensorProduct.map
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => H) p).toLinearMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => H) q).toLinearMap
          (Algebra.TensorProduct.map (f p) (f q) z)) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul, powerMap_single, powerMap_single,
      Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
    rfl

variable {R' : H' ⊗[k] H'} {R : H ⊗[k] H} {β : G → G → kˣ}
  (hβ₁ : ∀ a b, β (-a) b = (β a b)⁻¹) (hβ₂ : ∀ a b, β a (-b) = (β a b)⁻¹)
  (hR : ∀ a b, Algebra.TensorProduct.map (ev a) (ev b) R' = β a b • R) (hR' : IsUnit R')

omit [AddCommGroup G] in
include hR hR' in
/-- The inverse of the R-matrix. -/
theorem map_inverse (a b : G) :
    Algebra.TensorProduct.map (ev a) (ev b) (Ring.inverse R') = (β a b)⁻¹ • Ring.inverse R := by
  have h₁ := congrArg (Algebra.TensorProduct.map (ev a) (ev b)) (Ring.inverse_mul_cancel R' hR')
  rw [map_mul, map_one, hR, mul_smul_comm] at h₁
  have hu : IsUnit R := by
    have := (hR'.map (Algebra.TensorProduct.map (ev a) (ev b)))
    rw [hR] at this
    simpa using this
  rw [← mul_one (Algebra.TensorProduct.map (ev a) (ev b) (Ring.inverse R')),
    ← Ring.mul_inverse_cancel R hu, ← mul_assoc, eq_inv_smul_iff, ← smul_mul_assoc, h₁, one_mul]

include hβ₁ hβ₂ hR hR' in
/-- The two legs of a crossing, seen with their charges. -/
theorem map_legs (a b : G) (x : ℕ × ℕ) (inv s s' inv' : Bool) :
    Algebra.TensorProduct.map (ev (if s then -a else a)) (ev (if s' then -b else b))
        (if inv then Ring.inverse R' else R') =
      β a b ^ legSign (Sum.inl (x, false, inv, s)) (Sum.inl (x, true, inv', s')) •
        (if inv then Ring.inverse R else R) := by
  cases inv <;> cases s <;> cases s' <;>
    simp [legSign, hβ₁, hβ₂, hR, map_inverse hR hR']

/-- The element in the slot of the first leg of a crossing. -/
theorem slotElement_of_firstLeg (Z Z' : H ⊗[k] H) (g g' : H) {slots : List (ℕ × Bead)}
    {p q : Fin slots.length} {i : ℕ} {x : ℕ × ℕ} {inv a : Bool}
    (hp : slots[p] = (i, Sum.inl (x, false, inv, a))) (hq : secondLegSlot slots x = q) :
    slotElement k Z Z' g g' slots.length slots p = LinearMap.mul' k _ (TensorProduct.map
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => H) p).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => H) q).toLinearMap
        (if inv then Z' else Z)) := by
  have hp' : slots[p.val]? = some (i, Sum.inl (x, false, inv, a)) :=
    (List.getElem?_eq_getElem p.isLt).trans (congrArg some hp)
  simp only [slotElement, hp']
  rw [dif_pos (hq ▸ q.isLt)]
  simp only [hq]

variable {g' : H'} {g : H} (hg : ∀ a, ev a g' = g) (hg' : IsUnit g')

include hβ₁ hβ₂ hR hR' hg hg' in
/-- The element of a slot. -/
theorem powerMap_slotElement (c : ℕ → G) {slots : List (ℕ × Bead)}
    (hleg : ∀ i c s inv a, (i, Sum.inl (c, s, inv, a)) ∈ slots → slots.countP (isLeg c true) = 1)
    (p : Fin slots.length) :
    powerMap (fun p : Fin slots.length => ev (beadCharge c slots[p]))
        (slotElement k R' (Ring.inverse R') g' (Ring.inverse g') slots.length slots p) =
      (slots.map fun t => β (c slots[p].1) (c t.1) ^ legSign slots[p].2 t.2).prod •
        slotElement k R (Ring.inverse R) g (Ring.inverse g) slots.length slots p := by
  have hp : slots[p.val]? = some slots[p] := List.getElem?_eq_getElem p.isLt
  rcases hs : slots[p] with ⟨i, ⟨x, _ | _, inv, a⟩ | m⟩ <;> rw [hs] at hp
  · have hone := hleg i x false inv a (hs ▸ List.getElem_mem p.isLt)
    obtain ⟨q, j, inv', a', hq⟩ := exists_slot hone
    have hq' : slots[q] = (j, Sum.inl (x, true, inv', a')) := hq
    have hslot := secondLegSlot_eq hone (q := q) (by simp [hq, isLeg])
    have hprod : (slots.map fun t => β (c i) (c t.1) ^
        legSign (Sum.inl (x, false, inv, a)) t.2).prod =
        β (c i) (c j) ^ legSign (Sum.inl (x, false, inv, a)) (Sum.inl (x, true, inv', a')) := by
      rw [← Fin.prod_univ_fun_getElem slots, Finset.prod_eq_single q]
      · rw [hq]
      · intro r _ hr
        rcases ht : slots[r.val] with ⟨l, ⟨c', _ | _, inv'', a''⟩ | m⟩
        · exact zpow_zero _
        · refine (congrArg (β (c i) (c l) ^ ·) (if_neg fun h => hr ?_)).trans (zpow_zero _)
          exact Fin.ext (index_unique hone r.isLt q.isLt (by simp [ht, isLeg, h])
            (by simp [hq, isLeg]))
        · exact zpow_zero _
      · exact fun h => absurd (Finset.mem_univ q) h
    rw [slotElement_of_firstLeg _ _ _ _ hs hslot, slotElement_of_firstLeg _ _ _ _ hs hslot,
      powerMap_place, hs, hq', hprod]
    refine (congrArg _ (congrArg _ (map_legs hβ₁ hβ₂ hR hR' (c i) (c j) x inv a a' inv'))).trans ?_
    simp only [Units.smul_def, map_smul]
  · simp only [slotElement, hp]
    simp [legSign]
  · have hi : ∀ a, ev a (Ring.inverse g') = Ring.inverse g := fun a => by
      obtain ⟨u, rfl⟩ := hg'
      rw [← hg a, Ring.inverse_unit]
      exact (Ring.inverse_unit (Units.map (ev a).toMonoidHom u)).symm
    simp only [slotElement, hp]
    rw [powerMap_single]
    cases m <;> simp [legSign, hg, hi]

/-- A linear map on a product of multiples. -/
private theorem map_prod_ofFn_smul {A M : Type*} [Ring A] [Algebra k A] [AddCommGroup M]
    [Module k M] (f : A →ₗ[k] M) {N : ℕ} (u : Fin N → kˣ) (x : Fin N → A) :
    f (List.ofFn fun p => u p • x p).prod = (∏ p, u p) • f (List.ofFn x).prod := by
  have h : (List.ofFn fun p => u p • x p).prod = (∏ p, u p) • (List.ofFn x).prod := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ, ih,
        smul_mul_smul_comm]
  rw [h]
  exact map_smul f (Units.val _) _

include hS hβ₁ hβ₂ hR hR' in
/-- **Charges on a bottom tangle.** Charges `c` on the components of a bottom tangle multiply its
universal invariant by the numbers `β (c i) (c j)` to the power of the linking numbers and framings
of the closure. -/
theorem map_universalInvariant {v' : H'} {v : H}
    (hg : ∀ a, ev a (balancingElement k R' v') = balancingElement k R v)
    (hg' : IsUnit (balancingElement k R' v')) {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : IsClosureLink w n K) (c : Fin n → G) :
    PiTensorProduct.map (fun i => (ev (c i)).toLinearMap) (universalInvariant k R' v' w n) =
      (∏ i, ∏ j, β (c i) (c j) ^ K.toLink.linkingMatrix K.framing i j) •
        universalInvariant k R v w n := by
  let c' : ℕ → G := fun i => if h : i < n then c ⟨i, h⟩ else 0
  have hc : c = fun i : Fin n => c' i := funext fun i => by simp [c']
  rw [universalInvariant, universalInvariant, if_pos hw.1, if_pos hw.1,
    tangleBeads_eq_bottomBeads hw.1, ← toLinearMap_powerMap, AlgHom.toLinearMap_apply, hc,
    ← ComplementaryLemmas.QuantumLink.prod_zpow_legSign hw fun i j => β (c' i) (c' j)]
  refine (powerMap_lift_beadMul hS c'
    (fun _ => ComplementaryLemmas.QuantumLink.lt_of_mem_beadSlots) _).trans ?_
  have h := fun p => powerMap_slotElement hβ₁ hβ₂ hR hR' hg hg' c'
    (fun _ _ _ _ _ => ComplementaryLemmas.QuantumLink.countP_isLeg_of_mem_beadSlots hw.1) p
  rw [map_list_prod, List.map_ofFn, show _ ∘ _ = _ from funext h,
    ← Fin.prod_univ_fun_getElem (beadSlots (bottomBeads w n))]
  exact map_prod_ofFn_smul _ _ _

include hS hβ₁ hβ₂ hR in
/-- Linear forms on the components with charges, at the universal invariant of a bottom tangle. -/
theorem lift_universalInvariant {v' : H'} {v : H} (hv' : Canon.IsRibbonElement R' v')
    (hv : Canon.IsRibbonElement R v)
    (hg : ∀ a, ev a (Canon.balancedElement hv') = Canon.balancedElement hv)
    {w : List (List Elementary)} {n : ℕ}
    {K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : IsClosureLink w n K) (c : Fin n → G) (μ : Fin n → H →ₗ[k] k) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
        fun i => μ i ∘ₗ (ev (c i)).toLinearMap) (Canon.universalInvariant hv' hw.1.toDiagram) =
      (∏ i, ∏ j, β (c i) (c j) ^ K.toLink.linkingMatrix K.framing i j : kˣ) *
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap μ)
          (Canon.universalInvariant hv hw.1.toDiagram) := by
  have h' := SharedLemmasB.isRibbonElement_iff.1 hv'
  have h := SharedLemmasB.isRibbonElement_iff.1 hv
  have key := map_universalInvariant hS hβ₁ hβ₂ hR hv'.isUniversalRMatrix.isUnit
    (fun a => by
      rw [balancingElement_eq_balancedElement h', balancingElement_eq_balancedElement h]
      exact hg a) h'.isPivotalElem_balancingElement.isUnit hw c
  rw [h'.universalInvariant_toDiagram hw.1, h.universalInvariant_toDiagram hw.1]
  have e := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
    μ)) key
  rw [Units.smul_def, map_smul, smul_eq_mul] at e
  rw [← e]
  refine LinearMap.congr_fun (g := PiTensorProduct.lift _ ∘ₗ PiTensorProduct.map _)
    (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)) _
  simp

end QuantumInvariant.ChargedTangle
