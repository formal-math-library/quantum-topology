import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceSpokes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.TurnMixture
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.PushOff

/-!
# Sampled strips inside the surfaces over a layout

Along the polygons that the routes of an alternating code draw, continuous angles make a quarter
turn on each first and last step, forwards into the white surface and backwards into the black
one. For short spokes and fine meshes a piecewise affine homeomorphism that fixes the polygons
takes the surfaces over the white and the black regions onto sets that contain the two sampled
strips: the pushed creases hold the strips with halfway quarters, which are carried onto the
linear ones.

## Main definitions

* `Canon.UnorientedDiagram.Layout.IsValid.routeComponent`: the component that passes a slot.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.exists_sourceSampled`
-/

noncomputable section

open Set Filter Function Real
open scoped Topology

namespace Canon

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A unit normal turned against a level field, in coordinates. -/
private theorem angleField_levelNormal_unit {C : Space} (hC : C ≠ 0) (h2 : C 2 = 0) (A : ℝ) :
    angleField (levelNormal (‖C‖⁻¹ • C)) (‖C‖⁻¹ • C) A =
      ‖C‖⁻¹ • !₂[-(C 1) * cos A, C 0 * cos A, ‖C‖ * sin A] := by
  have hn : 0 < ‖C‖ := norm_pos_iff.2 hC
  have hsq : C 0 ^ 2 + C 1 ^ 2 = ‖C‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum, h2]
    ring
  obtain ⟨c0, c1, c2⟩ := normalVector_apply (‖C‖⁻¹ • C) (levelNormal (‖C‖⁻¹ • C))
  rw [levelNormal_smul (inv_pos.2 hn)] at c0 c1 c2 ⊢
  ext i
  rw [angleField_apply]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, c0, c1, c2] <;>
    simp [levelNormal, hsq, sqrt_sq hn.le, h2] <;> field_simp
  linear_combination sin A * hsq

namespace UnorientedDiagram.Layout.IsValid

open LinkDiagram.PathDrawing

variable {D : UnorientedDiagram} {P : D.Layout} (hP : P.IsValid)
  {E : LinkDiagram} (e : Fin E.numCrossings ≃ Fin D.numCrossings) (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))

/-- A sector is white just if its slot is an upper one. -/
private theorem exists_sectorSquare_eq (x : Fin D.numCrossings × Fin 4) :
    ∃ k, P.sectorSquare x =
      if (x.2 : ℕ) % 2 = 1 then P.whiteSquare k else P.blackSquare k := by
  obtain ⟨c, s⟩ := x
  fin_cases s
  exacts [⟨(c, false), by simp [blackSquare]⟩, ⟨(c, true), by simp [whiteSquare]⟩,
    ⟨(c, true), by simp [blackSquare]⟩, ⟨(c, false), by simp [whiteSquare]⟩]

include hP hedge in
/-- The component of the drawing on which the edge at a slot runs. -/
def routeComponent (x : Fin D.numCrossings × Fin 4) :
    Fin (hP.routeDrawing e r hedge).numPolygons :=
  let z := (slotEquiv (D := E.toUnorientedDiagram) e r).symm x
  (hP.routeDrawing e r hedge).cycle.symm (Quotient.mk _
    ((hP.routeDrawing e r hedge).atVisit (E.slotVisit (if E.isOutgoing z then z else E.edge z))))

include hP in
/-- An edge runs on one component, that of the places of its route. -/
theorem routeComponent_spec :
    (∀ x, hP.routeComponent e r hedge (D.edge x) = hP.routeComponent e r hedge x) ∧
      ∀ i n, hP.routeComponent e r hedge (slotEquiv (D := E.toUnorientedDiagram) e r
        (E.visitOut ((hP.routeDrawing e r hedge).place i n).1)) = i := by
  refine ⟨fun x => ?_, fun i n => ?_⟩
  · obtain ⟨z, rfl⟩ := (slotEquiv (D := E.toUnorientedDiagram) e r).surjective x
    simp only [routeComponent, ← hedge, Equiv.symm_apply_apply, E.isOutgoing_edge]
    cases E.isOutgoing z <;> simp [E.edge_edge]
  · simp only [routeComponent, Equiv.symm_apply_apply, E.isOutgoing_visitOut, if_true,
      LinkDiagram.slotVisit_visitOut]
    rw [mk_atVisit, (hP.routeDrawing e r hedge).mk_place, Equiv.symm_apply_apply]

section Nodes

variable {a : Fin (hP.routeDrawing e r hedge).numPolygons → ℕ}
  (ha : ∀ i, (((hP.routeDrawing e r hedge).place i (a i)).2 : ℕ) ≠ 0)
  {lam : ℝ} {N : ℕ} [NeZero N] (halt : D.IsAlternating)

include hP ha halt

omit [NeZero N] in
/-- The nodes and the halfway spokes on one step are those of the route there. -/
theorem sampled_zero_eq {i : Fin (hP.routeDrawing e r hedge).numPolygons} {q : ℕ} (hq : 0 < q)
    (hN : N = 2 * q * (hP.routeDrawing e r hedge).size i) (j : ℤ) {l : ℕ} (hl : l ≤ 2 * q)
    (c : Bool) :
    let Q := hP.routeDrawing e r hedge
    let K := a i + (j % (Q.size i : ℤ)).toNat
    let x := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut (Q.place i K).1)
    let k := ((Q.place i K).2 : ℕ) * (2 * q) + l
    sampled N (Q.shiftedCurve a) i (j * (2 * q : ℕ) + l) = P.stripNode q x k ∧
      Q.mixSpokes N lam a (fun i => hP.surfaceTurn e r hedge true (Q.place i (a i))) 0 c i
          (j * (2 * q : ℕ) + l) =
        if ((x.2 : ℕ) % 2 = 1 ↔ c = false) then P.stripSpoke lam q x k
        else flipLevel (P.stripSpoke lam q x k) := by
  intro Q K x k
  have hn : 2 ≤ 2 * q := by omega
  have hn0 : (0 : ℝ) < (2 * q : ℕ) := by exact_mod_cast (show 0 < 2 * q by omega)
  have hm : (0 : ℝ) < Q.size i := Nat.cast_pos.2 (Q.size_pos i)
  set τ := (l : ℝ) / (2 * q : ℕ) with hτdef
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hl)⟩
  have hnode : ((j * (2 * q : ℕ) + l : ℤ) : ℝ) / N = (j + τ) / Q.size i :=
    node_div (P := Q) hn hN j l
  obtain ⟨hF1, hC1⟩ := shifted_eq (P := Q) (a := a) i j hτ
  obtain ⟨w₀, b, hb⟩ : ∃ (w₀ : _) (b : Fin (Q.length w₀)), Q.place i K = ⟨w₀, b⟩ := ⟨_, _, rfl⟩
  have hx1 : x = slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut w₀) := by simp [x, hb]
  have hk : k = (b : ℕ) * (2 * q) + l := by
    show ((Q.place i K).2 : ℕ) * (2 * q) + l = _
    rw [hb]
  have hb' : (b : ℕ) < P.routeLength x := by rw [hx1]; exact b.2
  refine ⟨?_, ?_⟩
  · rw [sampled, hnode, hF1, hk, stripNode_eq hq _ _ hl, LinkDiagram.PathDrawing.polygon,
      LinkDiagram.PathDrawing.polygon, Q.place_succ, Q.point_next, hb, hx1]
    rfl
  obtain ⟨S₀, hS₀⟩ := hP.exists_isQuarterTurning_surface e r hedge halt true
  rw [if_pos rfl] at hS₀
  obtain ⟨s, -, hse, hsv⟩ := exists_progress_step (P := Q) (ha i) j
  obtain ⟨-, hmean⟩ := hsv τ hτ
  obtain ⟨hsum, hsum'⟩ := hP.levelSum_routeDrawing e r hedge i hb
  have hturn : (Q.turnStep (Q.place i K) : ℝ) =
      (if (b : ℕ) = 0 then 1 else 0) + if (b : ℕ) + 1 = P.routeLength x then 1 else 0 := by
    rw [hb, LinkDiagram.PathDrawing.turnStep]
    have hnext : ((Q.next ⟨w₀, b⟩).2 : ℕ) = 0 ↔ (b : ℕ) + 1 = P.routeLength x := by
      show ((Q.nextFun ⟨w₀, b⟩).2 : ℕ) = 0 ↔ _
      have hb2 : (b : ℕ) + 1 ≤ Q.length w₀ := b.2
      have hlen : Q.length w₀ = P.routeLength x := by rw [hx1]; rfl
      rw [← hlen]
      by_cases h : (b : ℕ) + 1 < Q.length w₀
      · rw [show Q.nextFun ⟨w₀, b⟩ = ⟨w₀, ⟨b + 1, h⟩⟩ from dif_pos h]
        simp [h.ne]
      · rw [show Q.nextFun ⟨w₀, b⟩ = Q.atVisit (E.visitPerm w₀) from dif_neg h]
        simpa [LinkDiagram.PathDrawing.atVisit] using le_antisymm hb2 (not_lt.1 h)
    simp only [hnext]
    split_ifs <;> norm_num
  set d : ℝ := (if τ = 0 then 0 else if τ = 1 then 1 else 1 / 2) *
    ((if (b : ℕ) = 0 then 1 else 0) + if (b : ℕ) + 1 = P.routeLength x then 1 else 0) with hd
  set e' : ℤ := if (b : ℕ) = 0 then (if (x.2 : ℕ) % 2 = 1 then 3 else 1)
    else if (x.2 : ℕ) % 2 = 1 then 0 else 2 with he'
  obtain ⟨z, hz⟩ := Int.modEq_iff_add_fac.1 (hse hS₀)
  rw [show hP.surfaceTurn e r hedge true (Q.place i K) = e' by
    rw [hb, surfaceTurn, he', hx1]
    simp only [startsOver]
    split_ifs <;> simp_all] at hz
  have key := hP.stripSpoke_eq_turned halt (κ := lam) hq x hb' hl hτdef hd he'
  set A := π / 2 * (e' + d)
  set q₀ := hP.surfaceTurn e r hedge true (Q.place i (a i))
  obtain ⟨c', hc'⟩ : ∃ c', q₀ = 2 * c' := by
    simp only [q₀, surfaceTurn]
    split_ifs with h1
    exacts [absurd h1 (ha i), absurd h1 (ha i), ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hA : π / 2 * (q₀ + Q.turnMean i (a i) ((j + τ) / Q.size i)) = A + z * (2 * π) := by
    rw [hmean, hturn, ← hd]
    have hz' : ((q₀ : ℤ) : ℝ) + s = e' + 4 * z := by exact_mod_cast hz
    simp only [A]
    linear_combination (π / 2) * hz'
  have hsq : sin (π * Q.turnMean i (a i) ((j + τ) / Q.size i)) ^ 2 = sin (π * d) ^ 2 := by
    rw [hmean, hturn, ← hd, mul_add, add_comm, mul_comm π (s : ℝ), sin_add_int_mul_pi, mul_pow,
      ← sq_abs ((-1 : ℝ) ^ s), abs_zpow]
    simp
  have hC2 : Q.shiftedSum a i ((j + τ) / Q.size i) =
      (1 - τ) • P.routeSum x b + τ • P.routeSum x (b + 1) := by
    rw [hC1, hsum, hsum', hx1]
  have hflip : ∀ S : Space, (if ((x.2 : ℕ) % 2 = 1 ↔ c = false) then S else flipLevel S) =
      bif c then flipLevel (if (x.2 : ℕ) % 2 = 1 then S else flipLevel S)
      else if (x.2 : ℕ) % 2 = 1 then S else flipLevel S := fun S => by
    cases c <;> by_cases hx : (x.2 : ℕ) % 2 = 1 <;> simp [hx, flipLevel_flipLevel]
  obtain ⟨h20, hpos, -⟩ := shiftedSum_spec (P := Q) (a := a) i ((j + τ) / Q.size i)
  rw [hflip, hk, key]
  simp only [mixSpokes, nodeSpokes, turnMix, mixLength, hnode, sub_zero, one_mul, zero_mul,
    add_zero, hsq]
  rw [shiftedField_eq, angleField_levelNormal_unit (norm_pos_iff.1 hpos) h20, smul_smul]
  have hscale : lam / N * (√(1 + sin (π * d) ^ 2) *
      ((Q.size i : ℝ) / 2 * ‖Q.shiftedSum a i ((j + τ) / Q.size i)‖)) *
        ‖Q.shiftedSum a i ((j + τ) / Q.size i)‖⁻¹ =
      lam / (2 * q : ℕ) * (1 / 2) * √(1 + sin (π * d) ^ 2) := by
    rw [show (N : ℝ) = ((2 * q : ℕ) : ℝ) * Q.size i by exact_mod_cast hN]
    field_simp
  rw [hscale, hC2]
  cases c <;> simp only [cond_false, cond_true]
  · rw [hA, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · rw [show π / 2 * ((q₀ : ℝ) + Q.turnMean i (a i) ((j + τ) / Q.size i)) -
        (π * Q.turnMean i (a i) ((j + τ) / Q.size i) - π) =
          π - A + ((c' - z : ℤ) : ℝ) * (2 * π) by
      have : ((q₀ : ℤ) : ℝ) = 2 * c' := by exact_mod_cast hc'
      push_cast
      linear_combination π * this - hA,
      cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_pi_sub, sin_pi_sub, flipLevel_smul]
    congr 1
    ext n
    fin_cases n <;> simp [flipLevel]

/-- The halfway triangles lie in the pushed surfaces of their colours. -/
theorem triangle_zero_subset (hEven : Even N)
    {q : Fin (hP.routeDrawing e r hedge).numPolygons → ℕ} (hq : ∀ i, 0 < q i)
    (hN : ∀ i, N = 2 * q i * (hP.routeDrawing e r hedge).size i)
    {Z : Finset (Fin (hP.routeDrawing e r hedge).numPolygons × Fin N)} {R : ℕ} {δ : ℝ}
    (H : IsStripLayout Z (sampled N ((hP.routeDrawing e r hedge).shiftedCurve a))
      ((hP.routeDrawing e r hedge).mixSpokes N lam a
        (fun i => hP.surfaceTurn e r hedge true ((hP.routeDrawing e r hedge).place i (a i))) 0)
      (sampled N ((hP.routeDrawing e r hedge).shiftedField a)) R δ)
    {G : Space ≃ₜ Space}
    (hG : ∀ x e' o, Even e' → (o = e' + 1 ∨ e' = o + 1) →
      e' ≤ P.routeLength x * (2 * q (hP.routeComponent e r hedge x)) →
      o ≤ P.routeLength x * (2 * q (hP.routeComponent e r hedge x)) →
      let m := q (hP.routeComponent e r hedge x)
      convexHull ℝ {P.stripNode m x o, P.stripNode m x e',
          P.stripNode m x o + P.stripSpoke lam m x o} ∪
        convexHull ℝ {P.stripNode m x e', P.stripNode m x e' + P.stripSpoke lam m x e',
          P.stripNode m x o + P.stripSpoke lam m x o} ⊆
        G '' P.regionSpace (P.sectorSquare x))
    (c t : Bool) (x : Fin (hP.routeDrawing e r hedge).numPolygons × Fin N) :
    convexHull ℝ (stripVertices Z (sampled N ((hP.routeDrawing e r hedge).shiftedCurve a))
        ((hP.routeDrawing e r hedge).mixSpokes N lam a
          (fun i => hP.surfaceTurn e r hedge true ((hP.routeDrawing e r hedge).place i (a i))) 0) ''
          stripTriangle Z c t x) ⊆
      G '' ⋃ k, P.regionSpace (bif c then P.blackSquare k else P.whiteSquare k) := by
  obtain ⟨i, m⟩ := x
  let Q := hP.routeDrawing e r hedge
  set q₀ := fun i => hP.surfaceTurn e r hedge true ((hP.routeDrawing e r hedge).place i (a i))
  set n := 2 * q i with hn
  obtain ⟨j, l, hl, hjl⟩ := exists_step_decomp (n := n) (Nat.mul_pos two_pos (hq i)) ((m : ℕ) : ℤ)
  set K := a i + (j % (Q.size i : ℤ)).toNat
  set y := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut (Q.place i K).1) with hy
  set b := ((Q.place i K).2 : ℕ)
  have hb : b < P.routeLength y := (Q.place i K).2.2
  obtain ⟨le, lo, hle, hlo, heven', hoe, he, ho⟩ : ∃ le lo : ℕ, le ≤ n ∧ lo ≤ n ∧ Even le ∧
      (lo = le + 1 ∨ le = lo + 1) ∧ evenNode ((m : ℕ) : ℤ) = j * (n : ℕ) + le ∧
      oddNode ((m : ℕ) : ℤ) = j * (n : ℕ) + lo := by
    have hn' : Even (j * (n : ℕ) : ℤ) := by simp [n]
    rcases Nat.even_or_odd l with hev | hodd
    · have hyes : Even (j * (n : ℕ) + (l : ℤ)) := hn'.add ((Int.even_coe_nat _).2 hev)
      refine ⟨l, l + 1, hl.le, hl, hev, .inl rfl, ?_, ?_⟩ <;>
        simp [evenNode, oddNode, hjl, hyes, add_assoc]
    · have hnot : ¬Even (j * (n : ℕ) + (l : ℤ)) := by
        simp [Int.even_add, hn', Nat.not_even_iff_odd.2 hodd]
      refine ⟨l + 1, l, hl, hl.le, hodd.add_one, .inr rfl, ?_, ?_⟩ <;>
        simp [evenNode, oddNode, hjl, hnot, add_assoc]
  -- the slot whose left region has the colour of the strip
  obtain ⟨y', ⟨k, hk⟩, hy'⟩ : ∃ y', (∃ k, P.sectorSquare y' =
      bif c then P.blackSquare k else P.whiteSquare k) ∧
      ((y' = y ∧ ((y.2 : ℕ) % 2 = 1 ↔ c = false)) ∨
        (y' = D.edge y ∧ ¬((y.2 : ℕ) % 2 = 1 ↔ c = false))) := by
    have hpar := halt y
    by_cases hyc : ((y.2 : ℕ) % 2 = 1 ↔ c = false)
    · obtain ⟨k, hk⟩ := exists_sectorSquare_eq (P := P) y
      refine ⟨y, ⟨k, ?_⟩, .inl ⟨rfl, hyc⟩⟩
      rw [hk]
      cases c <;> simp_all
    · obtain ⟨k, hk⟩ := exists_sectorSquare_eq (P := P) (D.edge y)
      refine ⟨D.edge y, ⟨k, ?_⟩, .inr ⟨rfl, hyc⟩⟩
      rw [hk]
      rcases Nat.mod_two_eq_zero_or_one (y.2 : ℕ) with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one ((D.edge y).2 : ℕ) with h2 | h2 <;>
        cases c <;> simp_all
  refine Subset.trans ?_ (image_mono (subset_iUnion
    (fun k => P.regionSpace (bif c then P.blackSquare k else P.whiteSquare k)) k))
  rw [← hk]
  have hval : ∀ l' ≤ n, sampled N (Q.shiftedCurve a) i (j * (n : ℕ) + l') =
        P.stripNode (q i) y (b * n + l') ∧
      Q.mixSpokes N lam a q₀ 0 c i (j * (n : ℕ) + l') =
        if ((y.2 : ℕ) % 2 = 1 ↔ c = false) then P.stripSpoke lam (q i) y (b * n + l')
        else flipLevel (P.stripSpoke lam (q i) y (b * n + l')) := fun l' h =>
    hP.sampled_zero_eq e r hedge ha halt (hq i) (hN i) j h c
  have himg : stripVertices Z (sampled N (Q.shiftedCurve a)) (Q.mixSpokes N lam a q₀ 0) ''
      stripTriangle Z c t (i, m) ⊆
      (if t then {P.stripNode (q i) y (b * n + le),
          P.stripNode (q i) y (b * n + le) + Q.mixSpokes N lam a q₀ 0 c i (j * (n : ℕ) + le),
          P.stripNode (q i) y (b * n + lo) + Q.mixSpokes N lam a q₀ 0 c i (j * (n : ℕ) + lo)}
      else {P.stripNode (q i) y (b * n + lo), P.stripNode (q i) y (b * n + le),
          P.stripNode (q i) y (b * n + lo) +
            Q.mixSpokes N lam a q₀ 0 c i (j * (n : ℕ) + lo)} : Set Space) := by
    obtain ⟨ho', he''⟩ := stripEnd_nodeOfInt hEven i ((m : ℕ) : ℤ)
    rw [← (hval le hle).1, ← (hval lo hlo).1, ← he, ← ho,
      show stripTriangle Z c t (i, m) = stripTriangle Z c t (i, nodeOfInt N ((m : ℕ) : ℤ)) by
        rw [nodeOfInt_natCast]]
    cases t <;>
      simp only [Q, stripTriangle, cond_true, cond_false, ho', he'', Finset.coe_insert,
        Finset.coe_singleton, image_insert_eq, image_singleton, H.stripVertices_node,
        H.stripVertices_tip, Bool.false_eq_true, if_false, if_true, subset_refl]
  refine (convexHull_mono himg).trans ?_
  rw [(hval le hle).2, (hval lo hlo).2]
  have hcomp := (hP.routeComponent_spec e r hedge).2 i K
  rw [← hy] at hcomp
  have bound : ∀ l' ≤ n, b * n + l' ≤ P.routeLength y * n := fun l' h => by
    calc b * n + l' ≤ (b + 1) * n := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right n hb
  have hbn : Even (b * n) := Nat.even_mul.2 (.inr ⟨q i, by omega⟩)
  rcases hy' with ⟨rfl, hyc⟩ | ⟨rfl, hyc⟩
  · have hL := hG y (b * n + le) (b * n + lo) (hbn.add heven') (by omega)
      (by rw [hcomp]; exact bound le hle) (by rw [hcomp]; exact bound lo hlo)
    simp only [hcomp] at hL
    simp only [if_pos hyc]
    cases t <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact subset_union_left.trans hL
    · exact subset_union_right.trans hL
  · have hedge' := (hP.routeComponent_spec e r hedge).1 y
    rw [hcomp] at hedge'
    have hLn := hP.routeLength_edge y
    have b1 := bound le hle
    have b2 := bound lo hlo
    have hL := hG (D.edge y) (P.routeLength y * n - (b * n + le))
      (P.routeLength y * n - (b * n + lo))
      ((Nat.even_sub b1).2 (iff_of_true (Nat.even_mul.2 (.inr (even_two_mul _))) (hbn.add heven')))
      (by omega) (by rw [hedge', hLn]; exact Nat.sub_le _ _)
      (by rw [hedge', hLn]; exact Nat.sub_le _ _)
    simp only [hedge', n, (hP.stripSpoke_edge (κ := lam) (hq i) y b1).1,
      (hP.stripSpoke_edge (κ := lam) (hq i) y b1).2, (hP.stripSpoke_edge (κ := lam) (hq i) y b2).1,
      (hP.stripSpoke_edge (κ := lam) (hq i) y b2).2] at hL
    simp only [if_neg hyc]
    cases t <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact subset_union_left.trans hL
    · exact subset_union_right.trans hL

end Nodes

include hP in
/-- **Sampled strips inside the surfaces.** Level directions, shifts of the time to places that
are no visits, continuous angles `β` with half as many turns as visits and `ρ` lifting twists just
at the visits, and periodic lengths, such that for short spokes and fine meshes a piecewise affine
homeomorphism fixes the polygons and takes the white surface onto a set with the strip at `β` in
it (`c = false`), the black one onto one with that at `β - ρ` (`c = true`). -/
theorem exists_sourceSampled (halt : D.IsAlternating) :
    let Q := hP.routeDrawing e r hedge
    let F := fun i => Polygon.curve (Q.size i) (Q.polygon i) (Polygon.uniformTime (Q.size i))
      (max · 0)
    ∃ (a : Fin Q.numPolygons → ℕ) (v : Fin Q.numPolygons → ℝ → EuclideanSpace ℝ (Fin 3))
      (β ρ ℓ : Fin Q.numPolygons → ℝ → ℝ) (k : Fin Q.numPolygons → ℕ)
      (z : Fin Q.numPolygons → ℕ → ℚ),
      (∀ i, Polygon.IsLevelDirection (Q.size i) (Q.polygon i) (v i)) ∧
      (∀ i, ((Q.place i (a i)).2 : ℕ) ≠ 0 ∧ 0 < k i ∧ 2 * k i = Q.visitCount i ∧
        (∀ l ≤ 2 * k i - 1, z i l ∈ Ioo (0 : ℚ) 1 ∧ ∃ j : ℕ, z i l = j / Q.size i) ∧
        (∀ l < 2 * k i - 1, z i l < z i (l + 1)) ∧
        (∀ j < Q.size i, ((Q.place i (a i + j)).2 : ℕ) = 0 ↔
          ∃ l ≤ 2 * k i - 1, z i l = j / Q.size i) ∧
        Continuous (β i) ∧ (∀ t, β i (t + 1) = β i t + 2 * π * k i) ∧
        Flyping.IsTwistLift (2 * k i - 1) (fun l => (z i l : ℝ)) (ρ i) ∧
        Continuous (ℓ i) ∧ Periodic (ℓ i) 1 ∧ ∀ t, 0 < ℓ i t) ∧
      ∃ lam₀ > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
        (∀ i, 2 * Q.size i ∣ N) →
        let Z := sharedNodes N ρ
        ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
          IsPiecewiseAffineOn g univ ∧ IsPiecewiseAffineOn g.symm univ ∧
          (∃ R : ℝ, ∀ x, R < ‖x‖ → g x = x) ∧
          (∀ x ∈ ⋃ i, Polygon.pointSet (Q.size i) (Q.polygon i), g x = x) ∧
          ∀ (c t : Bool) x, convexHull ℝ (stripVertices Z
              (sampled N fun i t => F i (t + (a i : ℝ) / Q.size i))
              (stripSpokes N lam (fun i t => levelNormal (v i (t + (a i : ℝ) / Q.size i)))
                (fun i t => v i (t + (a i : ℝ) / Q.size i)) β ρ ℓ) ''
              (stripTriangle Z c t x : Set (StripVertex Z))) ⊆
            g '' ⋃ q, P.regionSpace (bif c then P.blackSquare q else P.whiteSquare q) := by
  intro Q F
  set a : Fin Q.numPolygons → ℕ := fun i => if ((Q.place i 0).2 : ℕ) = 0 then 1 else 0
  have ha : ∀ i, ((Q.place i (a i)).2 : ℕ) ≠ 0 := fun i => by
    by_cases h : ((Q.place i 0).2 : ℕ) = 0
    · rw [show a i = 0 + 1 from if_pos h, Q.place_succ,
        show Q.next (Q.place i 0) = Q.nextFun (Q.place i 0) from rfl,
        LinkDiagram.PathDrawing.nextFun,
        dif_pos (by have := Q.two_le_length (Q.place i 0).1; omega)]
      simp
    · rwa [show a i = 0 from if_neg h]
  have heven : ∀ i, ∃ c, Q.visitCount i = 2 * c := fun i => by
    obtain ⟨S, hS⟩ := hP.exists_isQuarterTurning_surface e r hedge halt true
    obtain ⟨c, hc⟩ := hS.even_visitCount i
    exact ⟨c, hc.trans (two_mul c).symm⟩
  choose k hk using heven
  set q₀ := fun i => hP.surfaceTurn e r hedge true (Q.place i (a i))
  refine ⟨a, fun i => Polygon.levelField (Q.size i) (Q.polygon i),
    fun i t => π / 2 * (q₀ i + Q.turnProgress i (a i) t),
    fun i t => π * Q.turnProgress i (a i) t - π,
    fun i t => (Q.size i : ℝ) / 2 * ‖Q.shiftedSum a i t‖, k,
    fun i l => (Q.visitTime i (a i) l : ℚ) / Q.size i, Q.isLevelDirection_levelField,
    fun i => ?_, ?_⟩
  · have hk0 : 0 < k i := by have := visitCount_pos (P := Q) (i := i); rw [hk] at this; omega
    have hz := fun l (hl : l ≤ 2 * k i - 1) => visitTime_spec (ha i) (l := l)
      (by rw [hk]; omega)
    have hmq : (0 : ℚ) < Q.size i := Nat.cast_pos.2 (Q.size_pos i)
    have hprog := continuous_turnProgress Q i (a i)
    have hc : Continuous (Q.shiftedSum a i) :=
      (Polygon.isTimed_uniformTime (Q.size_pos i)
        (by simpa using Polygon.levelSum_add (Q.size i) (Q.polygon i) 0)).continuous_curve.comp
        (continuous_id.add continuous_const)
    refine ⟨ha i, hk0, (hk i).symm, fun l hl => ⟨?_, _, rfl⟩,
      fun l hl => (div_lt_div_iff_of_pos_right hmq).2 ?_, fun j hj => ?_,
      continuous_const.mul (continuous_const.add hprog), fun t => ?_,
      hk i ▸ isTwistLift_turnProgress (ha i), continuous_const.mul hc.norm,
      fun t => by simp only [shiftedSum, add_right_comm t 1, Polygon.curve_periodic _ _],
      fun t => mul_pos (by have := Q.size_pos i; positivity) (shiftedSum_spec i t).2.1⟩
    · exact ⟨div_pos (Nat.cast_pos.2 (hz l hl).1) hmq,
        (div_lt_one hmq).2 (Nat.cast_lt.2 (hz l hl).2.1)⟩
    · exact_mod_cast visitTime_lt (ha i) (l := l) (by rw [hk]; omega)
    · rw [exists_visitTime_eq (ha i) hj, hk]
      simp only [div_left_inj' hmq.ne', Nat.cast_inj,
        Nat.le_sub_one_iff_lt (by omega : 0 < 2 * k i)]
    · simp only [turnProgress_add_one, hk i]
      push_cast
      ring
  obtain ⟨lam₁, hlam₁, hcar⟩ := exists_eventually_mixCarries ha q₀ hk
  refine ⟨min lam₁ (1 / 2), lt_min hlam₁ (by norm_num), fun lam hlam => ?_⟩
  filter_upwards [hcar lam ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩,
    eventually_ge_atTop (8 * ∑ i, Q.size i)] with N hN hN8 hN0 hdvd
  rcases isEmpty_or_nonempty (Fin Q.numPolygons) with hι | ⟨⟨i₀⟩⟩
  · refine ⟨Homeomorph.refl _,
      isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _,
      isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _,
      ⟨0, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ x => hι.elim x.1⟩
  have hEven : Even N := even_iff_two_dvd.2 ((dvd_mul_right 2 (Q.size i₀)).trans (hdvd i₀))
  obtain ⟨⟨R, δ, H⟩, g₁, hg₁, hg₁', ⟨R₁, hR₁⟩, hfix, hsub⟩ := hN hN0 hEven hdvd
  choose q hq using hdvd
  have hNq : ∀ i, N = 2 * q i * Q.size i := fun i => by rw [hq i]; ring
  have hq4 : ∀ i, 4 ≤ q i := fun i => by
    have h1 := Finset.single_le_sum (f := Q.size) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h3 := Q.size_pos i
    have h2 := hq i
    by_contra h4
    have : 2 * Q.size i * q i ≤ 2 * Q.size i * 3 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨G, hG, hG', ⟨R₀, hR₀⟩, hGfix, hGstrip⟩ := hP.exists_sourceStrips hlam.1
    (hlam.2.le.trans (min_le_right _ _)) (m := fun x => q (hP.routeComponent e r hedge x))
    (fun x => hq4 _) fun x => by rw [(hP.routeComponent_spec e r hedge).1]
  refine ⟨G.trans g₁, hg₁.comp hG (mapsTo_univ _ _), hG'.comp hg₁' (mapsTo_univ _ _),
    ⟨max R₀ R₁, fun x hx => ?_⟩, fun x hx => ?_, fun c t x => ?_⟩
  · show g₁ (G x) = x
    rw [hR₀ x ((le_max_left _ _).trans_lt hx), hR₁ x ((le_max_right _ _).trans_lt hx)]
  · show g₁ (G x) = x
    have hx' := hx
    rw [hP.iUnion_pointSet_routeDrawing e r hedge] at hx'
    simp only [mem_iUnion, mem_Iio, exists_prop] at hx'
    obtain ⟨y, n, hn, hxy⟩ := hx'
    rw [hGfix y n hn x hxy]
    exact hfix x hx
  · have hone : ∀ i t, Q.turnMix i (a i) 1 t = Q.turnProgress i (a i) t := fun i t => by
      simp [turnMix]
    have hstrip : Q.mixSpokes N lam a q₀ 1 = stripSpokes N lam
        (fun i s => levelNormal (Q.shiftedField a i s)) (Q.shiftedField a)
        (fun i t => π / 2 * (q₀ i + Q.turnProgress i (a i) t))
        (fun i t => π * Q.turnProgress i (a i) t - π)
        (fun i t => (Q.size i : ℝ) / 2 * ‖Q.shiftedSum a i t‖) := by
      simp only [mixSpokes, stripSpokes, hone, mixLength, sub_self, zero_mul, zero_add, one_mul]
      rfl
    have h1 := hsub c t x
    rw [hstrip] at h1
    refine h1.trans ?_
    rw [show ⇑(G.trans g₁) = g₁ ∘ G from rfl, image_comp]
    exact image_mono (hP.triangle_zero_subset e r hedge ha halt hEven
      (fun i => by have := hq4 i; omega) hNq H hGstrip c t x)

end UnorientedDiagram.Layout.IsValid

end Canon
