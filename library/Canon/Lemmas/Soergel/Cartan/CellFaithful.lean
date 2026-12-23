import Canon.Lemmas.Braid.Anchor.Criterion
import Canon.Lemmas.RepresentationTheory.CellAction.Peel
import Canon.Lemmas.RootSystem.ArtinFraction
import Canon.Lemmas.Soergel.Cartan.BraidRelation
import Canon.Lemmas.Soergel.Cartan.CellBridge
import Canon.Lemmas.Soergel.Cartan.Exponent
import Canon.Lemmas.Soergel.Cartan.Summands
import Canon.Lemmas.Soergel.Cartan.Words
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Cells make the Rouquier complexes faithful

The anchors of the complexes `F_w ⊗ X₀`, for a complex `X₀` whose highest anchors are at level
zero, obey the rules of `Anchor.System` as soon as linked cells have enough paths. A word whose
complex is equivalent to `R` is then a trivial braid.

* `Soergel.CellModel`: linked cells with enough paths and a base complex.
* `Soergel.CellModel.mk_eq_one`: faithfulness from such a model.
-/

open CellAction

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

variable (k) in
/-- Linked cells for a Cartan datum, with a path through every vertex for every pair of letters
and a complex whose anchors start at level zero. -/
structure CellModel (C : QuantumGroup.CartanDatum (Fin n)) where
  /-- The vertices. -/
  V : Type
  /-- The cells. -/
  cells : Cells (cartanWeights k C) V
  /-- The links. -/
  links : Links cells
  /-- The base complex. -/
  base : BimoduleComplex k n
  surjective : Function.Surjective cells.π
  exists_path : ∀ v i, i ≠ cells.π v →
    ∃ (P : Path links (cells.π v) i (C.coxeterMatrix i (cells.π v))) (p : ℤ),
      1 ≤ p ∧ p < C.coxeterMatrix i (cells.π v) ∧ P.place p = v
  anchor_base : ∀ v, CellComplex.Anchor cells (cellComplex C base) v 0
  anchor_base_le : ∀ v l, CellComplex.Anchor cells (cellComplex C base) v l → l ≤ 0

namespace CellModel

variable {C : QuantumGroup.CartanDatum (Fin n)}

variable (k) in
/-- The complex of a word on the base complex. -/
def act (ℳ : CellModel k C) (w : List (Fin n × Bool)) : BimoduleComplex k n :=
  (rouquierCartan k (C.rootRealization k) w).tensor ℳ.base

/-- The anchors of the complex of a braid. -/
def IsAnchor (ℳ : CellModel k C) (g : PresentedGroup C.coxeterMatrix.braidRelationsSet)
    (v : ℳ.V) (l : ℤ) : Prop :=
  ∃ w, PresentedGroup.mk _ (FreeGroup.mk w) = g ∧
    CellComplex.Anchor ℳ.cells (cellComplex C (ℳ.act k w)) v l

variable (ℳ : CellModel k C)

theorem isAnchor_iff {g : PresentedGroup C.coxeterMatrix.braidRelationsSet}
    {w : List (Fin n × Bool)} (hw : PresentedGroup.mk _ (FreeGroup.mk w) = g) {v : ℳ.V}
    {l : ℤ} :
    ℳ.IsAnchor g v l ↔ CellComplex.Anchor ℳ.cells (cellComplex C (ℳ.act k w)) v l := by
  refine ⟨fun ⟨w', hw', hA⟩ => ?_, fun hA => ⟨w, hw, hA⟩⟩
  exact (anchor_congr ((rouquierCartan_htpyEquiv_of_mk_eq k C
    (htpyEquiv_rouquierCartan_braid k C) (hw'.trans hw.symm)).tensor (HtpyEquiv.refl _))).1 hA

theorem exists_word (g : PresentedGroup C.coxeterMatrix.braidRelationsSet) :
    ∃ w, PresentedGroup.mk _ (FreeGroup.mk w) = g := by
  obtain ⟨f, rfl⟩ := PresentedGroup.mk_surjective _ g
  exact ⟨FreeGroup.toWord f, by rw [FreeGroup.mk_toWord]⟩

/-- The inverse of the generator at `i`, which acts by a twist. -/
def inverseLetter (i : Fin n) : PresentedGroup C.coxeterMatrix.braidRelationsSet :=
  (PresentedGroup.of i)⁻¹

omit [CharZero k] in
theorem mk_cons (i : Fin n) (w : List (Fin n × Bool)) :
    (PresentedGroup.mk _ (FreeGroup.mk ((i, false) :: w)) :
        PresentedGroup C.coxeterMatrix.braidRelationsSet) =
      inverseLetter i * PresentedGroup.mk _ (FreeGroup.mk w) := by
  rw [inverseLetter, PresentedGroup.of, ← map_inv, ← map_mul]
  rfl

theorem act_cons (i : Fin n) (w : List (Fin n × Bool)) :
    HtpyEquiv (ℳ.act k ((i, false) :: w)) (CFm C i (ℳ.act k w)) :=
  (HtpyEquiv.assoc _ _ _).trans (cartanNegative_tensor k C i _)

variable (hfin : C.cartan.IsFiniteTypeCartan)

include hfin in
omit [CharZero k] in
theorem two_le_coxeterMatrix {i u : Fin n} (h : i ≠ u) : 2 ≤ C.coxeterMatrix i u := by
  have hlt := (QuantumGroup.CartanDatum.isFiniteType_of_isFiniteTypeCartan
    hfin).cartan_mul_cartan_lt_four h
  have hnn : 0 ≤ C.cartan i u * C.cartan u i :=
    mul_nonneg_of_nonpos_of_nonpos (C.cartan_nonpos _ _ h) (C.cartan_nonpos _ _ h.symm)
  simp only [QuantumGroup.CartanDatum.coxeterMatrix, Matrix.of_apply, if_neg h]
  split_ifs <;> omega

include hfin in
theorem rootMatrix_det_ne_zero : (rootMatrix k C).det ≠ 0 := by
  have h := hfin.2 Finset.univ
  rw [show (C.cartan.submatrix (fun i : (Finset.univ : Finset (Fin n)) => (i : Fin n))
      fun i : (Finset.univ : Finset (Fin n)) => (i : Fin n)).det = C.cartan.det from
    Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) C.cartan] at h
  have e : rootMatrix k C = (Int.castRingHom k).mapMatrix C.cartan := rfl
  rw [e, ← RingHom.map_det]
  exact Int.cast_ne_zero.2 h.ne'

omit [CharZero k] in
theorem alt_eq_alternatingWord (a b : Fin n) : ∀ m, Anchor.alt a b m =
    if Even m then CoxeterSystem.alternatingWord a b m
    else CoxeterSystem.alternatingWord b a m
  | 0 => by simp [Anchor.alt, CoxeterSystem.alternatingWord]
  | m + 1 => by
    rw [Anchor.alt, alt_eq_alternatingWord b a m, CoxeterSystem.alternatingWord_succ',
      CoxeterSystem.alternatingWord_succ']
    by_cases hm : Even m <;> simp [hm, parity_simps]

omit [CharZero k] in
theorem reverse_alternatingWord (a b : Fin n) : ∀ m,
    (CoxeterSystem.alternatingWord a b m).reverse = Anchor.alt b a m
  | 0 => rfl
  | m + 1 => by
    rw [CoxeterSystem.alternatingWord, List.concat_eq_append, List.reverse_append,
      reverse_alternatingWord b a m]
    rfl

omit [CharZero k] in
theorem posProd_inverseLetter (l : List (Fin n)) :
    Anchor.posProd (inverseLetter (C := C)) l =
      ((l.reverse.map PresentedGroup.of).prod)⁻¹ := by
  induction l with
  | nil => simp [Anchor.posProd]
  | cons i l ih =>
    rw [Anchor.posProd_cons, ih, List.reverse_cons, List.map_append, List.prod_append]
    simp [inverseLetter]

omit [CharZero k] in
theorem posProd_alt (a b : Fin n) (m : ℕ) :
    Anchor.posProd (inverseLetter (C := C)) (Anchor.alt a b m) =
      (((CoxeterSystem.alternatingWord b a m).map PresentedGroup.of).prod)⁻¹ := by
  rw [posProd_inverseLetter, ← reverse_alternatingWord b a m, List.reverse_reverse]

omit [CharZero k] in
theorem relation (a b : Fin n) :
    Anchor.posProd (inverseLetter (C := C)) (Anchor.alt a b (C.coxeterMatrix a b)) =
      Anchor.posProd inverseLetter (Anchor.alt b a (C.coxeterMatrix a b)) := by
  rw [posProd_alt, posProd_alt]
  have h := C.coxeterMatrix.braidGenerator_braidWord b a
  simp only [CoxeterSystem.braidWord, C.coxeterMatrix.symmetric a b] at h ⊢
  exact congrArg Inv.inv h

omit [CharZero k] in
theorem braidRelationsHold : C.coxeterMatrix.BraidRelationsHold (inverseLetter (C := C)) := by
  intro a b
  have h := relation (C := C) a b
  simp only [CoxeterSystem.braidWord, C.coxeterMatrix.symmetric b a]
  rw [alt_eq_alternatingWord, alt_eq_alternatingWord] at h
  split_ifs at h
  exacts [h, h.symm]

theorem isAnchor_inverseLetter_mul {g : PresentedGroup C.coxeterMatrix.braidRelationsSet}
    {w : List (Fin n × Bool)} (hw : PresentedGroup.mk _ (FreeGroup.mk w) = g) (i : Fin n)
    (v : ℳ.V) (l : ℤ) :
    ℳ.IsAnchor (inverseLetter i * g) v l ↔
      CellComplex.Anchor ℳ.cells (cellComplex C (CFm C i (ℳ.act k w))) v l :=
  (ℳ.isAnchor_iff ((mk_cons i w).trans (by rw [hw]))).trans (anchor_congr (ℳ.act_cons i w))

/-- The complex on `X` of the twists at the first `p` terms of a sequence. -/
def iterTwist (t : ℕ → Fin n) (X : BimoduleComplex k n) : ℕ → BimoduleComplex k n
  | 0 => X
  | p + 1 => CFm C (t p) (iterTwist t X p)

theorem anchor_iterTwist {g : PresentedGroup C.coxeterMatrix.braidRelationsSet}
    {w : List (Fin n × Bool)} (hw : PresentedGroup.mk _ (FreeGroup.mk w) = g) (t : ℕ → Fin n)
    (p : ℕ) (v : ℳ.V) (l : ℤ) :
    ℳ.IsAnchor (Anchor.posProd inverseLetter ((List.range p).reverse.map t) * g) v l ↔
      CellComplex.Anchor ℳ.cells (cellComplex C (iterTwist (C := C) t (ℳ.act k w) p)) v l := by
  suffices ∀ p, ∃ w', PresentedGroup.mk _ (FreeGroup.mk w') =
      Anchor.posProd inverseLetter ((List.range p).reverse.map t) * g ∧
      HtpyEquiv (ℳ.act k w') (iterTwist (C := C) t (ℳ.act k w) p) by
    obtain ⟨w', h1, h2⟩ := this p
    exact (ℳ.isAnchor_iff h1).trans (anchor_congr h2)
  intro p
  induction p with
  | zero => exact ⟨w, by simp [hw], HtpyEquiv.refl _⟩
  | succ p ih =>
    obtain ⟨w', h1, h2⟩ := ih
    refine ⟨(t p, false) :: w', ?_, ?_⟩
    · rw [mk_cons, h1, List.range_succ, List.reverse_append, List.map_append, ← mul_assoc]
      rfl
    · refine ((HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor h2)).trans ?_
      exact cartanNegative_tensor k C (t p) _

include hfin in
theorem system : Anchor.System (inverseLetter (C := C)) ℳ.cells.π
    (fun i u => C.coxeterMatrix i u) ℳ.IsAnchor := by
  have hdet := rootMatrix_det_ne_zero (k := k) hfin
  have h1 : ∀ {v l}, ℳ.IsAnchor 1 v l ↔
      CellComplex.Anchor ℳ.cells (cellComplex C ℳ.base) v l := fun {v l} =>
    (ℳ.isAnchor_iff (w := []) (map_one _)).trans (anchor_congr (HtpyEquiv.leftUnit _))
  refine
    { surjective := ℳ.surjective
      two_le := fun i u h => two_le_coxeterMatrix hfin h
      relation := fun a b _ => relation a b
      base := fun v => h1.2 (ℳ.anchor_base v)
      base_le := fun v l h => ℳ.anchor_base_le v l (h1.1 h)
      self := ?_, other := ?_, persist := ?_, peel := ?_ }
  · intro g v l
    obtain ⟨w, hw⟩ := exists_word g
    rw [ℳ.isAnchor_inverseLetter_mul hw, ℳ.isAnchor_iff hw]
    exact (cfmTwistCone C hdet _ _).anchor_self rfl l
  · intro g i v l hv hA
    obtain ⟨w, hw⟩ := exists_word g
    rw [ℳ.isAnchor_inverseLetter_mul hw] at hA
    exact ((cfmTwistCone C hdet _ _).anchor_other ℳ.links hv hA).imp (ℳ.isAnchor_iff hw).2
      fun ⟨x, hx, hxA⟩ => ⟨x, ℳ.links.π_eq hx, (ℳ.isAnchor_iff hw).2 hxA⟩
  · intro g i v l hv hA
    obtain ⟨w, hw⟩ := exists_word g
    rw [ℳ.isAnchor_iff hw] at hA
    exact ((cfmTwistCone C hdet _ _).anchor_persist ℳ.links hv hA).imp
      (ℳ.isAnchor_inverseLetter_mul hw i v l).2
      fun ⟨x, hx, hxA⟩ =>
        ⟨x, ℳ.links.π_eq hx, (ℳ.isAnchor_inverseLetter_mul hw i x l).2 hxA⟩
  · intro g i v j l hne hj2 hj hA
    obtain ⟨w, hw⟩ := exists_word g
    by_contra hno
    -- the letter at the stage `p`, the last twist being at `i`
    let t : ℕ → Fin n := fun p => if Even (p + j) then ℳ.cells.π v else i
    have hlist : ∀ d c, c + d = j → (List.range c).reverse.map t =
        if Even d then Anchor.alt i (ℳ.cells.π v) c else Anchor.alt (ℳ.cells.π v) i c := by
      intro d c
      induction c generalizing d with
      | zero => intro _; split_ifs <;> rfl
      | succ c ih =>
        intro hcd
        rw [List.range_succ, List.reverse_append, List.map_append, ih (d + 1) (by omega)]
        have he : Even (c + j) ↔ ¬Even d := by
          rw [← hcd, Nat.even_iff, Nat.even_iff]; omega
        have htc : t c = if Even d then i else ℳ.cells.π v := by
          simp only [t, he]; by_cases hd : Even d <;> simp [hd]
        by_cases hd : Even d <;> simp [htc, hd, parity_simps, Anchor.alt]
    have hA' := (ℳ.anchor_iterTwist hw t j v l).1 (by
      rw [hlist 0 j rfl, if_pos (by simp)]; exact hA)
    obtain ⟨P, q, hq1, hq, hqv⟩ := ℳ.exists_path v i hne
    have ht : Alternates t := ⟨fun p => by simp [t, parity_simps], by
      by_cases he : Even j <;> simp [t, he, parity_simps, hne, hne.symm]⟩
    have h01 : t 0 = ℳ.cells.π v ∧ t 1 = i ∨ t 0 = i ∧ t 1 = ℳ.cells.π v := by
      by_cases he : Even j
      · exact Or.inl ⟨by simp [t, he], by simp [t, he, parity_simps]⟩
      · exact Or.inr ⟨by simp [t, he], by simp [t, he, parity_simps]⟩
    let P' : Path ℳ.links (t 0) (t 1) (C.coxeterMatrix i (ℳ.cells.π v)) :=
      { place := P.place
        injective := P.injective
        letter := fun {p} h h' => by
          rcases h01 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1]
          exacts [P.letter h h', (P.letter h h').symm]
        mem_targets := fun {p t' w'} h h' ht' hne' => P.mem_targets h h' (by
          rcases h01 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [e0, e1] at ht'
          exacts [ht', ht'.symm]) hne' }
    refine P'.not_anchor (fun p => cellComplex C (iterTwist (C := C) t (ℳ.act k w) p))
      (fun p => cfmTwistCone C hdet (t p) _) ht
      (fun p hp hpm hpA => hno ⟨P.place p, ?_, (ℳ.isAnchor_iff hw).2 hpA⟩) j
      (by exact_mod_cast hj) q ⟨hq1, hq, ?_⟩ (hqv.symm ▸ hA')
    · exact (P.letter hp hpm).symm
    · simp [P', t, hqv]

include ℳ hfin in
/-- A word whose complex is homotopy equivalent to `R` is a trivial braid. -/
theorem mk_eq_one {w : List (Fin n × Bool)}
    (h : HtpyEquiv (rouquierCartan k (C.rootRealization k) w) (regular k n)) :
    PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) = 1 := by
  set β := PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) with hβ
  have hfix : ∀ g, ℳ.IsAnchor (g * β) = ℳ.IsAnchor g := fun g => by
    obtain ⟨u, hu⟩ := exists_word g
    ext v l
    rw [ℳ.isAnchor_iff (w := u ++ w) (by rw [← FreeGroup.mul_mk, map_mul, hu]),
      ℳ.isAnchor_iff hu]
    exact anchor_congr ((((htpyEquiv_rouquierCartan_append k C u w).trans
      ((HtpyEquiv.refl _).tensor h)).trans (HtpyEquiv.rightUnit _)).tensor (HtpyEquiv.refl _))
  have hmem : β ∈ Subgroup.closure (Set.range (inverseLetter (C := C))) := by
    have : Set.range (inverseLetter (C := C)) = (Set.range PresentedGroup.of)⁻¹ :=
      Set.inv_range.symm
    rw [this, Subgroup.closure_inv, PresentedGroup.closure_range_of]
    trivial
  rcases isEmpty_or_nonempty ℳ.V with hV | hV
  · have : IsEmpty (Fin n) := ⟨fun i => hV.elim (ℳ.surjective i).choose⟩
    rwa [Set.range_eq_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hmem
  obtain ⟨a, b, hab⟩ := QuantumGroup.CartanDatum.exists_inv_mul_of_mem_closure
    (QuantumGroup.CartanDatum.isFiniteType_of_isFiniteTypeCartan hfin) braidRelationsHold hmem
  exact (ℳ.system hfin).eq_one_of_fraction hfix a b hab

end CellModel

variable {C : QuantumGroup.CartanDatum (Fin n)}

omit [CharZero k] in
theorem mk_invRev (w : List (Fin n × Bool)) :
    (PresentedGroup.mk _ (FreeGroup.mk (FreeGroup.invRev w)) :
      PresentedGroup C.coxeterMatrix.braidRelationsSet) =
      (PresentedGroup.mk _ (FreeGroup.mk w))⁻¹ := by
  rw [← FreeGroup.inv_mk, map_inv]

/-- With a cell model, the Rouquier complexes are a faithful model of the braid group. -/
theorem rouquierCartan_faithful_of_cellModel (ℳ : CellModel k C)
    (hfin : C.cartan.IsFiniteTypeCartan) :
    (∀ w, IsSoergelComplex k (C.rootRealization k) (rouquierCartan k (C.rootRealization k) w)) ∧
    (∀ w w', (rouquierCartan k (C.rootRealization k) (w ++ w')).HomotopyEquivalent
      ((rouquierCartan k (C.rootRealization k) w).tensor
          (rouquierCartan k (C.rootRealization k) w'))) ∧
    (∀ w w', (rouquierCartan k (C.rootRealization k) w).HomotopyEquivalent
        (rouquierCartan k (C.rootRealization k) w') ↔
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) ∧
    (∀ w, (rouquierCartan k (C.rootRealization k) w).HomotopyEquivalent (regular k n) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) = 1) ∧
    (∀ w w', (∀ M, IsSoergelComplex k (C.rootRealization k) M →
        ((rouquierCartan k (C.rootRealization k) w).tensor M).HomotopyEquivalent
          ((rouquierCartan k (C.rootRealization k) w').tensor M)) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) := by
  have hbraid := htpyEquiv_rouquierCartan_braid k C
  have one : ∀ {w}, HtpyEquiv (rouquierCartan k (C.rootRealization k) w) (regular k n) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) = 1 :=
    fun h => ℳ.mk_eq_one hfin h
  have inj : ∀ w w', HtpyEquiv (rouquierCartan k (C.rootRealization k) w)
      (rouquierCartan k (C.rootRealization k) w') →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w') := fun w w' h => by
    refine mul_inv_eq_one.1 ?_
    rw [← mk_invRev, ← map_mul, FreeGroup.mul_mk]
    exact one (((htpyEquiv_rouquierCartan_append k C w _).trans
      (h.tensor (HtpyEquiv.refl _))).trans
        ((htpyEquiv_rouquierCartan_append k C w' _).symm.trans
          (rouquierCartan_htpyEquiv_of_mk_eq k C hbraid (w' := [])
            (by rw [← FreeGroup.mul_mk, map_mul, mk_invRev, mul_inv_cancel]; rfl))))
  refine ⟨isSoergelComplex_rouquierCartan k C,
    fun w w' => (htpyEquiv_rouquierCartan_append k C w w').homotopyEquivalent,
    fun w w' => ⟨fun h => inj w w' (htpyEquiv_iff_homotopyEquivalent.2 h),
      fun h => (rouquierCartan_htpyEquiv_of_mk_eq k C hbraid h).homotopyEquivalent⟩,
    fun w h => one (htpyEquiv_iff_homotopyEquivalent.2 h), fun w w' h => inj w w' ?_⟩
  exact ((HtpyEquiv.rightUnit _).symm.trans
    (htpyEquiv_iff_homotopyEquivalent.2 (h _ isSoergelComplex_regular))).trans
    (HtpyEquiv.rightUnit _)

/-- With a cell model, the Rouquier complexes lowered by the exponent sum are a faithful model of
the braid group. -/
theorem rouquierCartanShift_faithful_of_cellModel (ℳ : CellModel k C)
    (hfin : C.cartan.IsFiniteTypeCartan) :
    let Φ : List (Fin n × Bool) → BimoduleComplex k n := fun w =>
      (rouquierCartan k (C.rootRealization k) w).shift 0
        (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum)
    (∀ w, IsSoergelComplex k (C.rootRealization k) (Φ w)) ∧
    (∀ w w', (Φ (w ++ w')).HomotopyEquivalent ((Φ w).tensor (Φ w'))) ∧
    (∀ w w', (Φ w).HomotopyEquivalent (Φ w') ↔
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) ∧
    (∀ w, (Φ w).HomotopyEquivalent (regular k n) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) = 1) ∧
    (∀ w w', (∀ M, IsSoergelComplex k (C.rootRealization k) M →
        ((Φ w).tensor M).HomotopyEquivalent ((Φ w').tensor M)) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w')) := by
  intro Φ
  have hbraid := htpyEquiv_rouquierCartan_braid k C
  have one : ∀ {w}, HtpyEquiv (Φ w) (regular k n) →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) = 1 := fun {w} h => by
    have h' : HtpyEquiv
        ((rouquierCartan k (C.rootRealization k) w).shift 0 (-wordExponent w)) (regular k n) := h
    rw [wordExponent_eq_zero h', neg_zero] at h'
    exact ℳ.mk_eq_one hfin ((HtpyEquiv.shift_zero _).symm.trans h')
  have inj : ∀ w w', HtpyEquiv (Φ w) (Φ w') →
      PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w) =
        PresentedGroup.mk C.coxeterMatrix.braidRelationsSet (FreeGroup.mk w') := fun w w' h => by
    refine mul_inv_eq_one.1 ?_
    rw [← mk_invRev, ← map_mul, FreeGroup.mul_mk]
    refine one (((htpyEquiv_rouquierCartan_shift_append k C w _).trans
      (h.tensor (HtpyEquiv.refl _))).trans
        (((htpyEquiv_rouquierCartan_shift_append k C w' _).symm.trans
          (rouquierCartan_shift_of_mk_eq k C hbraid (w' := [])
            (by rw [← FreeGroup.mul_mk, map_mul, mk_invRev, mul_inv_cancel]; rfl))).trans ?_))
    simpa [wordExponent, rouquierCartan] using HtpyEquiv.shift_zero (regular k n)
  refine ⟨fun w => (isSoergelComplex_rouquierCartan k C w).shift _ _,
    fun w w' => (htpyEquiv_rouquierCartan_shift_append k C w w').homotopyEquivalent,
    fun w w' => ⟨fun h => inj w w' (htpyEquiv_iff_homotopyEquivalent.2 h),
      fun h => (rouquierCartan_shift_of_mk_eq k C hbraid h).homotopyEquivalent⟩,
    fun w h => one (htpyEquiv_iff_homotopyEquivalent.2 h), fun w w' h => inj w w' ?_⟩
  exact ((HtpyEquiv.rightUnit _).symm.trans
    (htpyEquiv_iff_homotopyEquivalent.2 (h _ isSoergelComplex_regular))).trans
    (HtpyEquiv.rightUnit _)

end Soergel
