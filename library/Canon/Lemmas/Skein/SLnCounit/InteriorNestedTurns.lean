/-
The entries of nested turns of the colour of all strands.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlugWord
import Canon.Lemmas.SLnSkein.FlipVertex
import Canon.Lemmas.Skein.SLnCounit.InteriorTurnDiagram
import Canon.Lemmas.Skein.SLnCounit.ValuesRow

/-!
# Nested turns and their entries

The word of nested turns is the word of nested caps, so the entries of their value are products
of entries of the cap matrix.  Nested turns of the number of strands at a vertex turn a sink next
to a source into two sinks: their entries are the products of the weights of the two vertices.

## Main results

* `Skein.SLnCounit.entry_capsMap`: the entries of nested caps.
* `Skein.SLnCounit.exists_nestedTurns`: the figure and the entries of nested turns.
* `Skein.SLnCounit.sum_entry_vertexPair_capMat`: a sink next to a source under nested turns.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous Autonomous.WordCat
open TangleB.RibbonCat (signedObj sig)

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-! ### Words of nested caps -/

/-- The word of nested caps of equal letters: the innermost cap first. -/
theorem capsWord_replicate_succ {V : Type*} [Category V] [Preadditive V] [MonoidalCategory V]
    [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] (x : V × Bool) :
    ∀ (j : ℕ) (L R : List Bool), capsWord (List.replicate (j + 1) x) L R =
      ⟨L ++ List.replicate j (!x.2), Gen.cap x.2, List.replicate j x.2 ++ R⟩ ::
        capsWord (List.replicate j x) L R
  | 0, L, R => by simp [capsWord]
  | j + 1, L, R => by
    have hmid : ∀ (a : Bool) (l : List Bool),
        List.replicate j a ++ a :: l = a :: (List.replicate j a ++ l) := fun a l => by
      rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ']
      simp
    rw [List.replicate_succ, capsWord, capsWord_replicate_succ x j]
    simp [List.replicate_succ, capsWord, List.append_assoc, hmid]

/-- An up end followed by a down end occurs only in the middle. -/
theorem eq_of_append_pair_eq {K : ℕ} {b : Bool} {L R : List Bool}
    (e : L ++ [!b, b] ++ R = List.replicate (K + 1) true ++ List.replicate (K + 1) false) :
    b = false ∧ L = List.replicate K true ∧ R = List.replicate K false := by
  have h0 := congrArg (fun l => l[L.length]?) e
  have h1 := congrArg (fun l => l[L.length + 1]?) e
  simp [List.getElem?_append, List.getElem?_replicate] at h0 h1
  have hL : L.length = K ∧ b = false := by
    split_ifs at h0 h1 <;> cases b <;> simp_all <;> omega
  obtain ⟨hL, rfl⟩ := hL
  have e' : L ++ ([true, false] ++ R) =
      List.replicate K true ++ ([true, false] ++ List.replicate K false) := by
    rw [List.replicate_succ' (a := true), List.replicate_succ (a := false)] at e
    simpa [List.append_assoc] using e
  obtain ⟨hLe, hR⟩ := List.append_inj e' (by simp [hL])
  exact ⟨rfl, hLe, List.append_cancel_left hR⟩

/-- A word of caps that empties a row of up ends followed by as many down ends is the word of
nested caps. -/
theorem eq_capsWord_of_isPath {V : Type*} [Category V] [Preadditive V] [MonoidalCategory V]
    [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] (c : V) :
    ∀ (K : ℕ) (W : List (Slab sig)), W.length = K → (∀ s ∈ W, ∃ b, s.gen = Gen.cap b) →
      IsPath (List.replicate K true ++ List.replicate K false) W [] →
      W = capsWord (List.replicate K (c, false)) [] []
  | 0, W, hl, _, _ => by
    rw [List.length_eq_zero_iff.1 hl]
    rfl
  | K + 1, [], hl, _, _ => by simp at hl
  | K + 1, ⟨L, g, R⟩ :: W, hl, hg, hp => by
    obtain ⟨b, rfl⟩ : ∃ b, g = Gen.cap b := hg _ List.mem_cons_self
    obtain ⟨hsrc, hp'⟩ := hp
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_append_pair_eq (L := L) (R := R) (b := b) (K := K)
      (by simpa [Slab.src, Gen.dom, List.append_assoc] using hsrc.symm)
    rw [capsWord_replicate_succ, eq_capsWord_of_isPath c K W (by simpa using hl)
      (fun s hs => hg s (List.mem_cons_of_mem _ hs))
      (by simpa [Slab.tgt, Gen.cod] using hp')]
    simp

/-! ### The entries of nested caps -/

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

/-- A transport along an equality of words keeps the states. -/
theorem Preserves.castIso {S : Type*} (o : S → VectorCat R n v) {X Y : List S} (h : X = Y) :
    Preserves (Autonomous.castIso o h).hom :=
  Preserves.eqToHom (congrArg (listObj o) h)

/-- The comparison of the product of a concatenation keeps the states. -/
theorem Preserves.appIso {S : Type*} (o : S → VectorCat R n v) :
    ∀ X Y : List S, Preserves (Autonomous.appIso o X Y).hom
  | [], _ => Preserves.inv (e := λ_ _) (Preserves.leftUnitor _)
  | _ :: X, Y => ((Preserves.appIso o X Y).whiskerLeft _).comp
      (Preserves.inv (e := α_ _ _ _) (Preserves.associator _ _ _))

variable (v)

/-- A letter of the colour of all strands has one strand. -/
theorem strandCount_signedObj (b : Bool) :
    strandCount (signedObj ((colour v, b) : VectorCat R n v × Bool)).word = 1 := by
  cases b <;> rfl

/-- Equal letters have one strand each. -/
theorem strandCount_listObj_replicate (b : Bool) : ∀ k,
    strandCount (listObj signedObj
      (List.replicate k ((colour v, b) : VectorCat R n v × Bool))).word = k
  | 0 => rfl
  | k + 1 => by
    show strandCount (signedObj ((colour v, b) : VectorCat R n v × Bool)).word +
      strandCount (listObj signedObj (List.replicate k ((colour v, b) : _ × Bool))).word = k + 1
    rw [strandCount_signedObj, strandCount_listObj_replicate b k, Nat.add_comm]

/-- The entries of the cap of a pair beside strands that pass. -/
theorem entry_cap_beside (b c : Fin n) {k : ℕ} (r r' : List (Fin n))
    (hr : r.length = k) :
    entry ((Autonomous.appIso signedObj [(colour v, true), ((colour v, false) : _ × Bool)]
        (List.replicate k (colour v, false))).hom ≫
      (signedObj ((colour v, true) : VectorCat R n v × Bool) ◁
          (ρ_ (signedObj (colour v, false))).hom ≫
        (letterPairing (VectorCat.twist R n v) (colour v, false)).evaluation') ▷
          listObj signedObj (List.replicate k (colour v, false)) ≫ (λ_ _).hom)
      ([b, c] ++ r) r' = if r = r' then capMat v (b, c) PUnit.unit else 0 := by
  rw [(Preserves.appIso _ _ _).entry_comp_left,
    entry_whiskerRight_comp _ _ (a := [b, c]) ?_ _ _ ?_]
  · refine (Finset.sum_eq_single PUnit.unit (fun q _ hq => absurd rfl hq) (by simp)).trans ?_
    have hcap : entry (signedObj ((colour v, true) : VectorCat R n v × Bool) ◁
          (ρ_ (signedObj (colour v, false))).hom ≫
        (letterPairing (VectorCat.twist R n v) (colour v, false)).evaluation') [b, c] [] =
        capMat v (b, c) PUnit.unit := entry_valuation_cap v false false b c
    show entry _ [b, c] [] * entry (λ_ _).hom ([] ++ r) r' = _
    rw [hcap, (Preserves.leftUnitor _).2, List.nil_append]
    have hk : r.length = strandCount (𝟙_ (VectorCat R n v) ⊗ listObj signedObj
        (List.replicate k ((colour v, false) : _ × Bool))).word := by
      show r.length = 0 + _
      rw [Nat.zero_add, strandCount_listObj_replicate, hr]
    simp [hk]
  · show 2 = strandCount (signedObj ((colour v, true) : VectorCat R n v × Bool)).word +
      (strandCount (signedObj ((colour v, false) : VectorCat R n v × Bool)).word + 0)
    rw [strandCount_signedObj, strandCount_signedObj]
  · rw [strandCount_listObj_replicate, hr]

/-- **The entries of nested caps**, beside strands that pass. -/
theorem entry_capsMap :
    ∀ (j k : ℕ) (m g : Fin j → Fin n) (r r' : List (Fin n)), r.length = k →
      entry (capsMap (VectorCat.twist R n v)
          (List.replicate j ((colour v, false) : VectorCat R n v × Bool))
          (List.replicate k (colour v, false)))
        (List.ofFn m ++ (List.ofFn g ++ r)) r' =
        if r = r' then ∏ p, capMat v (m p, g p.rev) PUnit.unit else 0
  | 0, k, m, g, r, r', hr => by
    rw [show List.replicate 0 ((colour v, false) : VectorCat R n v × Bool) = [] from rfl,
      capsMap_nil]
    refine (entry_id _ _).trans ?_
    simp [strandCount_listObj_replicate, hr, flipWord]
  | j + 1, k, m, g, r, r', hr => by
    have e : flipWord (((colour v, false) : VectorCat R n v × Bool) :: List.replicate j
          (colour v, false)) ++ ((((colour v, false) : VectorCat R n v × Bool) ::
            List.replicate j (colour v, false)).reverse ++ List.replicate k (colour v, false)) =
        (colour v, !false) :: (flipWord (List.replicate j (colour v, false)) ++
          ((List.replicate j (colour v, false)).reverse ++
            (colour v, false) :: List.replicate k (colour v, false))) := by
      simp [flipWord]
    have hl : List.ofFn m ++ (List.ofFn g ++ r) =
        [m 0] ++ (List.ofFn (fun p => m p.succ) ++
          (List.ofFn (fun p => g p.castSucc) ++ (g (Fin.last j) :: r))) := by
      rw [List.ofFn_succ, List.ofFn_succ' g]
      simp [List.append_assoc]
    rw [List.replicate_succ, capsMap_cons _ _ _ _ e, (Preserves.castIso _ _).entry_comp_left, hl]
    refine (entry_whiskerLeft_comp _ _ (a := [m 0])
      (strandCount_signedObj v true).symm _ _).trans ?_
    obtain ⟨q, hq⟩ := exists_stateList_eq v
      (listObj signedObj (List.replicate (k + 1) ((colour v, false) : VectorCat R n v × Bool))).word
      (g (Fin.last j) :: r) (by rw [strandCount_listObj_replicate, List.length_cons, hr])
    have ih := fun r'' => entry_capsMap j (k + 1) (fun p => m p.succ) (fun p => g p.castSucc)
      (g (Fin.last j) :: r) r'' (by rw [List.length_cons, hr])
    refine (Finset.sum_eq_single q (fun p _ hp => ?_) (by simp)).trans ?_
    · erw [ih, if_neg fun h => hp (stateList_injective _ (h.symm.trans hq.symm)), zero_mul]
    · erw [ih, if_pos hq.symm, hq,
        entry_cap_beside v (m 0) (g (Fin.last j)) r r' hr]
      rw [Fin.prod_univ_succ, Fin.rev_zero, mul_ite, mul_zero, mul_comm]
      simp only [Fin.rev_succ]

/-! ### Nested turns -/

variable {K : ℕ} {d : ℝ} {x h : Fin K → ℝ} (hN : IsNestedTurns d x h)

/-- The colours of the ends of nested turns. -/
theorem colWord_turnBoundary :
    (turnBoundary v hN).colWord =
      List.replicate K ((colour v, true) : VectorCat R n v × Bool) ++
        List.replicate K (colour v, false) := by
  rw [Boundary.colWord, pointList_endRow, List.map_ofFn, ← List.ofFn_const, ← List.ofFn_const,
    ← List.ofFn_fin_append]
  refine congrArg List.ofFn (funext fun p => ?_)
  induction p using Fin.addCases with
  | left i => simp [turnDir]
  | right i => simp only [turnDir, Function.comp_apply, Fin.append_right]

/-- **The entries of nested turns.** -/
theorem entry_presentedVal_nestedTurns (m g : Fin K → Fin n) :
    entry ((nestedTurns (R := R) v hN).presentedVal (VectorCat.isRibbon_twist v)
        isCentred_endRow Boundary.isCentred_empty) (List.ofFn m ++ List.ofFn g) [] =
      ∏ p, capMat v (m p, g p.rev) PUnit.unit := by
  set hθ := VectorCat.isRibbon_twist (R := R) (n := n) v
  set D := nestedTurns (R := R) (n := n) v hN with hD
  have hann : ∀ r, D.graph.annular r = false := fun _ => rfl
  have h0 : D.graph.coupons = 0 := rfl
  have hA : (turnBoundary (R := R) (n := n) v hN).IsCentred := isCentred_endRow
  obtain ⟨W, hW, hlen, hcap⟩ :=
    exists_isMorseWord_nestedTurns v hN h0 hA Boundary.isCentred_empty
  obtain ⟨hp, hcl⟩ := (inCentrePlane_nestedTurns v hN).exists_tangleClass_eq_wordClass h0 hA
    Boundary.isCentred_empty hann hW
  have hc := D.noCircles_tangleClass h0 hA Boundary.isCentred_empty hann
  have hsA : (turnBoundary (R := R) (n := n) v hN).signs =
      List.replicate K true ++ List.replicate K false := by
    rw [hA.signs_eq, colWord_turnBoundary]
    simp
  have hsB : (Boundary.empty : Boundary (VectorCat R n v)).signs = [] := by
    rw [(Boundary.isCentred_empty (C := VectorCat R n v)).signs_eq, Boundary.colWord_empty]
    rfl
  obtain rfl : W = capsWord (List.replicate K ((colour v, false) : VectorCat R n v × Bool)) [] [] :=
    eq_capsWord_of_isPath _ K W hlen hcap (hsA ▸ hsB ▸ hp)
  rw [hcl] at hc
  rw [Diagram.presentedVal_eq_val hθ _ _ hann, Diagram.val_eq_freeVal hθ h0, Diagram.freeVal,
    hcl, (Preserves.evalObjIso _).entry_comp_left,
    (Preserves.inv (Preserves.evalObjIso _)).entry_comp_right]
  have eb : (turnBoundary (R := R) (n := n) v hN).colWord =
      [] ++ (flipWord (List.replicate K ((colour v, false) : VectorCat R n v × Bool)) ++
        ((List.replicate K ((colour v, false) : VectorCat R n v × Bool)).reverse ++ [])) := by
    rw [colWord_turnBoundary]
    simp [flipWord]
  have et : (Boundary.empty : Boundary (VectorCat R n v)).colWord = [] ++ [] :=
    Boundary.colWord_empty
  rw [TangleB.FramedHom.cval_castIso hθ _ eb et, (Preserves.castIso _ _).entry_comp_left,
    (Preserves.castIso _ _).entry_comp_right]
  erw [cval_wordClass_capsWord hθ _ [] [] rfl rfl hp ?_ hc]
  · have h' := entry_capsMap v K 0 m g [] [] rfl
    rw [List.append_nil, if_pos rfl] at h'
    exact h'
  · rw [← eb, ← hA.signs_eq]

/-- **Nested turns**: there is a diagram from a centred row of the ends to nothing whose figure
is made of the turns and whose entries are products of entries of the cap matrix. -/
theorem exists_nestedTurns :
    ∃ E : Diagram (turnBoundary (R := R) (n := n) v hN) Boundary.empty,
      E.strandFigure =
        ⋃ i, (curveFigure (fun s => ((1 / 2 : ℝ),
          turnCurve d (x i) (1 - x i) (h i) (2 * h i * s)))
          (fun _ => (1, 0, 0)) 1 (colour v : VectorCat R n v)).1 ∧
      E.couponFigure = ∅ ∧ ∀ m g : Fin K → Fin n,
        entry (E.presentedVal (VectorCat.isRibbon_twist v) isCentred_endRow
          Boundary.isCentred_empty) (List.ofFn m ++ List.ofFn g) [] =
          ∏ p, capMat v (m p, g p.rev) PUnit.unit :=
  ⟨nestedTurns v hN, strandFigure_nestedTurns v hN, couponFigure_nestedTurns v hN,
    entry_presentedVal_nestedTurns v hN⟩

/-! ### A sink next to a source under nested turns -/

/-- The caps keep the conjugate word read backwards. -/
theorem sum_mul_prod_capMat (f : Fin n → Fin n) (F : (Fin n → Fin n) → R) :
    ∑ m : Fin n → Fin n, F m * ∏ p, capMat v (m p, f p.rev) PUnit.unit =
      F (revWord f) * ∏ p, (↑(wallConst v (f p))⁻¹ : R) := by
  rw [Finset.sum_eq_single (revWord f) ?_ (by simp)]
  · refine congrArg _ ((Fintype.prod_congr _ _ fun p => ?_).trans
      (Equiv.prod_comp Fin.revPerm fun p => (↑(wallConst v (f p))⁻¹ : R)))
    exact if_pos rfl
  · intro m _ hm
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hm
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp), mul_zero]

/-- **A sink next to a source under nested turns** has the entries of two sinks. -/
theorem sum_entry_vertexPair_capMat {X : Boundary (VectorCat R n v)}
    (e : X.evalObj = tensorList (List.replicate n (colour v))) (g f : Fin n → Fin n) :
    ∑ m : Fin n → Fin n,
      entry (eqToHom e ≫ (listPowIso n v false n).hom ≫
          (VectorCat.vertexInHom v false ≫ VectorCat.vertexOutHom v false) ≫
            (listPowIso n v false n).inv ≫ eqToHom e.symm) (List.ofFn g) (List.ofFn m) *
        ∏ p, capMat v (m p, f p.rev) PUnit.unit =
      vertexOut v g * vertexOut v f := by
  have key : ∀ m, entry (eqToHom e ≫ (listPowIso n v false n).hom ≫
      (VectorCat.vertexInHom v false ≫ VectorCat.vertexOutHom v false) ≫
        (listPowIso n v false n).inv ≫ eqToHom e.symm) (List.ofFn g) (List.ofFn m) =
      vertexIn v g * vertexOut v m := fun m => by
    rw [(Preserves.eqToHom e).entry_comp_left]
    refine ((Preserves.listPowIso v false n).entry_comp_left _ _ _).trans ?_
    refine (((Preserves.inv (Preserves.listPowIso v false n)).comp
      (Preserves.eqToHom e.symm)).entry_comp_right _ _ _).trans ?_
    rw [entry_comp]
    refine (Finset.sum_eq_single PUnit.unit (fun q _ hq => absurd rfl hq) (by simp)).trans ?_
    have h1 := entry_stateList (VectorCat.vertexInHom (R := R) (n := n) v false)
      ((powStates v false n).symm g) PUnit.unit
    have h2 := entry_stateList (VectorCat.vertexOutHom (R := R) (n := n) v false)
      PUnit.unit ((powStates v false n).symm m)
    rw [stateList_genPow, Equiv.apply_symm_apply] at h1 h2
    refine (congrArg₂ (· * ·) h1 h2).trans ?_
    show vertexIn v (powStates v false n ((powStates v false n).symm g)) *
      vertexOut v (powStates v false n ((powStates v false n).symm m)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp only [key, mul_assoc, ← Finset.mul_sum]
  rw [sum_mul_prod_capMat v f fun m => vertexOut v m]
  have hrev : (vertexOut v (revWord f) : R) = vertexOut v f := by
    simp only [vertexOut, signCoeff_revWord]
  rw [hrev]
  by_cases hf : Function.Injective f
  · have hprod : ∏ p, (↑(wallConst v (f p))⁻¹ : R) = (↑(∏ i : Fin n, wallConst v i)⁻¹ : R) := by
      rw [(Finite.injective_iff_bijective.1 hf).prod_comp fun q => (↑(wallConst v q)⁻¹ : R),
        ← Units.coe_prod, Finset.prod_inv_distrib]
    rw [hprod, vertexIn, ← Units.coe_prod]
    linear_combination (vertexOut v g * vertexOut v f) * Units.mul_inv (∏ i : Fin n, wallConst v i)
  · have h0 : (vertexOut v f : R) = 0 := by
      rw [vertexOut, QuantumGroup.FRT.signCoeff_of_not_injective _ hf, mul_zero]
    rw [h0]
    ring

end Skein.SLnCounit

end
