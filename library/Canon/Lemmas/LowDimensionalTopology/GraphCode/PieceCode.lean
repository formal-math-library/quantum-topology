/-
Codes of pieces: marked codes with parities, mirrors and fibres.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.MarkedGlue
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers

/-!
# Codes of pieces

A code of a piece is a marked code, the parities of the generators of its presentation and, for
each vertex, the words of the mirrors, the fibre with its coordinates at the ends and whether the
vertex is small.  The test asks that the parities respect the relators, that a small vertex has
one end, glued to a rigid vertex, and that the fibres across each glued pair are independent.

## Main definitions

* `LowDimensionalTopology.PieceCode`, `LowDimensionalTopology.PieceCode.isStandard`.
* `LowDimensionalTopology.PieceCode.markedVertex`, `LowDimensionalTopology.PieceCode.gluedVertex`,
  `LowDimensionalTopology.PieceCode.HasKindData`.

## Main results

* `LowDimensionalTopology.PieceCode.exists_parityHom`, `LowDimensionalTopology.PieceCode.primrec_isStandard`.
-/

open NormalSurfaces.Conjugacy (GenWord)
open DihedralGroup LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

/-- The mirrors of a vertex, its fibre with the coordinates at the ends, and whether it is small,
of Klein type or not. -/
abbrev KindData : Type := List GenWord × Option (GenWord × List (ℤ × ℤ)) × Option Bool

/-- A marked code, the parities of the generators and the data of the kinds. -/
abbrev PieceCode : Type := MarkedCode × List Bool × List KindData

/-- An element of the parities. -/
def parityVal (b : Bool) : Multiplicative (ZMod 2) := bif b then Multiplicative.ofAdd 1 else 1

/-- The parity of a word. -/
def wordParity (n : ℕ) (bits : List Bool) (w : GenWord) : Bool :=
  w.foldl (fun s p => xor s (decide (p.1 < n) && bits.getD p.1 false)) false

/-- The matrix applied to a pair. -/
def applyConst (g : Constants) (p : ℤ × ℤ) : ℤ × ℤ :=
  (g.1.1 * p.1 + g.1.2 * p.2, g.2.1 * p.1 + g.2.2 * p.2)

/-- The element with given coordinates at a marked end: translations only. -/
def coordVal {G : Type*} [Group G] : MarkedEnd G → ℤ × ℤ → G
  | .inl m, p => m (Multiplicative.ofAdd ![p.1, p.2])
  | .inr m, p => m (Multiplicative.ofAdd p.1, r (show ZMod 0 from p.2))

namespace PieceCode

variable (c : PieceCode)

/-- The data of the kind of a vertex. -/
def kind (v : ℕ) : KindData := c.2.2.getD v ([], none, none)

/-- The vertex is small. -/
def isSmall (v : ℕ) : Bool := (c.kind v).2.2.isSome

/-- The coordinates of the fibre of a vertex at one of its ends. -/
def fibreCoord (e : ℕ × ℕ) : ℤ × ℤ :=
  (((c.kind e.1).2.1.getD ([], [])).2).getD e.2 (0, 0)

/-- The number of the mirrors below a vertex. -/
def mirrorOffset (v : ℕ) : ℕ := ((List.range v).map fun u => (c.kind u).1.length).sum

/-- The glued pairs in both directions. -/
def darts : List MarkedGlue :=
  c.1.2.flatMap fun d => [d, ((d.1.2, d.1.1), constantsInv d.2)]

/-- The fibres across a dart are independent. -/
def dartTest (d : MarkedGlue) : Bool :=
  bif (c.kind d.1.1.1).2.1.isNone then true
  else bif c.isSmall d.1.1.1 then true
  else bif c.isSmall d.1.2.1 then
    decide ((c.kind d.1.2.1).2.2 = some true) && !(c.1.endWords d.1.2).1 &&
      decide ((applyConst d.2 (c.fibreCoord d.1.1)).1 ≠ 0) &&
      decide ((applyConst d.2 (c.fibreCoord d.1.1)).2 ≠ 0)
  else bif (c.kind d.1.2.1).2.1.isNone then true
  else decide ((applyConst d.2 (c.fibreCoord d.1.1)).1 * (c.fibreCoord d.1.2).2 -
    (applyConst d.2 (c.fibreCoord d.1.1)).2 * (c.fibreCoord d.1.2).1 ≠ 0)

/-- A small vertex has one end, glued to a vertex that is not small. -/
def smallTest (v : ℕ) : Bool :=
  !c.isSmall v || decide (c.1.numEnds v = 1) &&
    (List.range c.darts.length).any fun k =>
      decide ((c.darts.getD k (((0, 0), (0, 0)), (0, 0), (0, 0))).1.1.1 = v) &&
        !c.isSmall (c.darts.getD k (((0, 0), (0, 0)), (0, 0), (0, 0))).1.2.1

/-- The parities respect the relators. -/
def parityTest : Bool :=
  (List.range c.1.toGraphCode.presentation.2.length).all fun k =>
    !wordParity c.1.toGraphCode.presentation.1 c.2.1 (c.1.toGraphCode.presentation.2.getD k [])

/-- **The test of a code of a piece.** -/
def isStandard : Bool :=
  c.1.isWellFormed && c.parityTest &&
    ((List.range c.1.1.length).all c.smallTest) &&
    (List.range c.darts.length).all fun k =>
      c.dartTest (c.darts.getD k (((0, 0), (0, 0)), (0, 0), (0, 0)))

variable {c}

/-- The conditions of the test. -/
theorem isStandard_iff : c.isStandard = true ↔
    c.1.isWellFormed = true ∧ c.parityTest = true ∧
      (∀ v < c.1.1.length, c.smallTest v = true) ∧ ∀ d ∈ c.darts, c.dartTest d = true := by
  simp only [isStandard, Bool.and_eq_true, List.all_eq_true, List.mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h d hd => ?_, fun h k hk => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    simpa [hk] using h k hk
  · rw [List.getD_eq_getElem _ _ hk]
    exact h _ (List.getElem_mem hk)

/-- The value of the parity of a word. -/
theorem lift_parityVal (n : ℕ) (bits : List Bool) (w : GenWord) :
    FreeGroup.lift (fun k => parityVal (decide (k < n) && bits.getD k false)) (FreeGroup.mk w) =
      parityVal (wordParity n bits w) := by
  let f : ℕ → Bool := fun k => decide (k < n) && bits.getD k false
  have key : ∀ s, parityVal (w.foldl (fun s p => xor s (f p.1)) s) =
      parityVal s * FreeGroup.lift (fun k => parityVal (f k)) (FreeGroup.mk w) := by
    induction w with
    | nil => simp
    | cons p t ih =>
      intro s
      rw [List.foldl_cons, ih, show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
        (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul, ← mul_assoc]
      congr 1
      obtain ⟨k, b⟩ := p
      simp only [FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one]
      generalize f k = x
      cases b <;> cases x <;> cases s <;> decide
  have h := key false
  rw [show parityVal false = 1 from rfl, one_mul] at h
  exact h.symm

/-- **The parities give a homomorphism.** -/
theorem exists_parityHom (h : c.parityTest = true) :
    ∃ χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2), ∀ w,
      χ (listedVal _ w) = parityVal (wordParity c.1.toGraphCode.presentation.1 c.2.1 w) := by
  let f : ℕ → Multiplicative (ZMod 2) := fun k =>
    parityVal (decide (k < c.1.toGraphCode.presentation.1) && c.2.1.getD k false)
  have hrel : ∀ r ∈ relations c.1.toGraphCode.presentation, FreeGroup.lift f r = 1 := by
    rintro _ (hm | ⟨k, hk, rfl⟩)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      simp only [parityTest, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
      have h1 := h i hi
      rw [List.getD_eq_getElem _ _ hi] at h1
      rw [lift_parityVal, h1]
      rfl
    · simp [f, Nat.not_lt.2 hk, parityVal]
  have hcomp : (PresentedGroup.toGroup hrel).comp (PresentedGroup.mk _) = FreeGroup.lift f :=
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact PresentedGroup.toGroup.of _
  exact ⟨PresentedGroup.toGroup hrel, fun w =>
    (DFunLike.congr_fun hcomp (FreeGroup.mk w)).trans (lift_parityVal _ _ w)⟩

variable (c) in
/-- **The marked vertex of a vertex**, with ends and mirrors numbered over the graph. -/
def markedVertex (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    (v : Fin c.1.toGraphCode.numVertices) :
    MarkedVertex (listedGroup (c.1.toGraphCode.vertex v)) where
  parity := χ.comp (c.1.toGraphCode.incl v)
  mark e := m (v, e - c.1.endNumber (v, 0))
  ends := (List.range (c.1.numEnds v)).map fun i => c.1.endNumber (v, i)
  mirror j := listedVal _ ((c.kind v).1.getD (j - c.mirrorOffset v) [])
  mirrors := (List.range (c.kind v).1.length).map fun i => c.mirrorOffset v + i
  fibre := listedVal _ ((c.kind v).2.1.getD ([], [])).1

variable (c) in
/-- The marked vertex with only the glued ends. -/
def gluedVertex (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    (v : Fin c.1.toGraphCode.numVertices) :
    MarkedVertex (listedGroup (c.1.toGraphCode.vertex v)) :=
  { c.markedVertex χ m v with
    ends := (c.markedVertex χ m v).ends.filter fun e => decide (e ∈ c.1.gluedEnds) }

/-- The mark of a numbered end. -/
theorem mark_endNumber {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
    (v : Fin c.1.toGraphCode.numVertices) (i : ℕ) :
    (c.markedVertex χ m v).mark (c.1.endNumber (v, i)) = m (v, i) := by
  have h : c.1.endNumber ((v : ℕ), i) - c.1.endNumber (v, 0) = i := by
    simp [MarkedCode.endNumber]
  show m (v, _) = _
  rw [h]

variable (c) in
/-- The fibre has the listed coordinates at the ends, and outside elements of a small vertex of
Klein type negate the first coordinate. -/
def HasKindData (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    (v : Fin c.1.toGraphCode.numVertices) : Prop :=
  (∀ f ∈ (c.kind v).2.1, ∀ i < c.1.numEnds v,
      coordVal (m ((v : ℕ), i)) (c.fibreCoord (v, i)) = listedVal _ f.1) ∧
    ((c.kind v).2.2 = some true → ∀ g, g ∉ (m ((v : ℕ), 0)).range → ∀ x y,
      g * coordVal (m ((v : ℕ), 0)) (x, y) * g⁻¹ = coordVal (m ((v : ℕ), 0)) (-x, y))

/-- The element with the coordinates times an integer is the power. -/
theorem coordVal_zpow {G : Type*} [Group G] (m : MarkedEnd G) (p : ℤ × ℤ) (n : ℤ) :
    coordVal m p ^ n = coordVal m (n * p.1, n * p.2) := by
  rcases m with m | m <;> simp only [coordVal, ← map_zpow]
  · congr 1
    rw [← ofAdd_zsmul]
    congr 1
    ext i
    fin_cases i <;> simp
  · congr 1
    refine Prod.ext (by simp [← ofAdd_zsmul]) ?_
    rw [Prod.pow_snd]
    generalize p.2 = q
    obtain hq : (r (show ZMod 0 from q) : DihedralGroup 0) = r 1 ^ q := (r_one_zpow q).symm
    rw [hq, ← zpow_mul, mul_comm, r_one_zpow]
    rfl

/-- Coordinates are read off an injective mark. -/
theorem coordVal_injective {G : Type*} [Group G] {m : MarkedEnd G} (hm : m.Injective) :
    Function.Injective (coordVal m) := by
  rcases m with m | m <;> intro p q h <;> have h' := hm h
  · exact Prod.ext (congrFun (Multiplicative.ofAdd.injective h') 0)
      (congrFun (Multiplicative.ofAdd.injective h') 1)
  · exact Prod.ext (Multiplicative.ofAdd.injective (congrArg Prod.fst h' :))
      (DihedralGroup.r.inj (congrArg Prod.snd h'))

/-- The coordinates lie in the end. -/
theorem coordVal_mem_range {G : Type*} [Group G] (m : MarkedEnd G) (p : ℤ × ℤ) :
    coordVal m p ∈ m.range := by
  rcases m with m | m <;> exact ⟨_, rfl⟩

/-- A gluing maps coordinates by its matrix. -/
theorem apply_coordVal {P Q : Presentation} {g : Constants} {m : MarkedEnd (listedGroup P)}
    {m' : MarkedEnd (listedGroup Q)} {R : listedGroup P → listedGroup Q → Prop}
    (h : MarkedCode.IsGluedMap g m m' R) (hdet : IsUnit (const g).det)
    (hoff : m.isRight → g.1.2 = 0 ∧ g.2.1 = 0) (p : ℤ × ℤ) :
    R (coordVal m p) (coordVal m' (applyConst g p)) := by
  rcases m with m | m <;> rcases m' with m' | m'
  · have e : coordVal (Sum.inl m') (applyConst g p) =
        m' (torusMap (const g) (Multiplicative.ofAdd ![p.1, p.2])) := by
      refine congrArg m' (Multiplicative.toAdd.injective (funext fun i => ?_))
      fin_cases i <;> simp [applyConst, torusMap_apply, const] <;> ring
    rw [e]
    exact h _
  · exact h.elim
  · exact h.elim
  · obtain ⟨s, d, rfl, hM⟩ := MarkedCode.exists_signMatrix hdet (hoff rfl)
    have e : coordVal (Sum.inr m') (applyConst (((s : ℤ), 0), (0, (d : ℤ))) p) =
        m' (annulusMatrixMap (const (((s : ℤ), 0), (0, (d : ℤ))))
          (Multiplicative.ofAdd p.1, r (show ZMod 0 from p.2))) := by
      rw [hM, annulusMatrixMap_signMatrix, annulusMap_apply]
      refine congrArg m' (Prod.ext (by simp [applyConst, ← ofAdd_zsmul]) ?_)
      rcases Int.units_eq_one_or d with rfl | rfl <;> simp [applyConst, pairMap]
      rfl
    rw [e]
    exact h _

section Computability

open Primrec NormalSurfaces.Conjugacy

/-- The data of the kinds are found primitive recursively. -/
theorem primrec_kind : Primrec₂ kind :=
  ((list_getD ([], none, none)).comp (snd.comp (snd.comp fst)) snd).to₂

/-- The glued pairs in both directions are primitive recursive. -/
theorem primrec_darts : Primrec darts :=
  list_flatMap (snd.comp fst) (list_cons.comp snd (list_cons.comp
    (((snd.comp (fst.comp snd)).pair (fst.comp (fst.comp snd))).pair
      (MarkedCode.primrec_constantsInv.comp (snd.comp snd))) (const []))).to₂

/-- The parity of a word is primitive recursive. -/
theorem primrec_wordParity :
    Primrec fun q : ℕ × List Bool × GenWord => wordParity q.1 q.2.1 q.2.2 :=
  list_foldl (snd.comp snd) (const false)
    ((Primrec.dom_bool₂ xor).comp (fst.comp snd) (Primrec.and.comp
      (Primrec.nat_lt.comp (fst.comp (snd.comp snd)) (fst.comp fst)).decide
      ((list_getD false).comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))))).to₂

/-- **The test of a code of a piece is primitive recursive.** -/
theorem primrec_isStandard : Primrec isStandard := by
  have hsmall : Primrec₂ isSmall :=
    (option_isSome.comp (snd.comp (snd.comp (primrec_kind.comp fst snd)))).to₂
  have hcoord : Primrec₂ fibreCoord :=
    ((list_getD (0, 0)).comp (snd.comp ((option_getD.comp
      (fst.comp (snd.comp (primrec_kind.comp fst (fst.comp snd)))) (const ([], [])))))
      (snd.comp snd)).to₂
  have happ : Primrec₂ applyConst :=
    ((int_add.comp (primrec_int_mul.comp (fst.comp (fst.comp fst)) (fst.comp snd))
        (primrec_int_mul.comp (snd.comp (fst.comp fst)) (snd.comp snd))).pair
      (int_add.comp (primrec_int_mul.comp (fst.comp (snd.comp fst)) (fst.comp snd))
        (primrec_int_mul.comp (snd.comp (snd.comp fst)) (snd.comp snd)))).to₂
  have hdart : Primrec₂ dartTest := by
    have ha : Primrec fun p : PieceCode × MarkedGlue => p.2.1.1 := fst.comp (fst.comp snd)
    have hb : Primrec fun p : PieceCode × MarkedGlue => p.2.1.2 := snd.comp (fst.comp snd)
    have hp : Primrec fun p : PieceCode × MarkedGlue =>
        applyConst p.2.2 (p.1.fibreCoord p.2.1.1) :=
      happ.comp (snd.comp snd) (hcoord.comp fst ha)
    have hnone : ∀ {e : PieceCode × MarkedGlue → ℕ × ℕ}, Primrec e →
        Primrec fun p : PieceCode × MarkedGlue => (p.1.kind (e p).1).2.1.isNone := fun he =>
      (Primrec.not.comp (option_isSome.comp (fst.comp (snd.comp
        (primrec_kind.comp fst (fst.comp he)))))).of_eq fun p => Option.not_isSome _
    have hne : ∀ {f : PieceCode × MarkedGlue → ℤ}, Primrec f →
        Primrec fun p => decide (f p ≠ 0) := fun hf =>
      ((Primrec.eq.comp hf (const 0)).not).decide
    exact (Primrec.cond (hnone ha) (const true) (Primrec.cond (hsmall.comp fst (fst.comp ha))
      (const true) (Primrec.cond (hsmall.comp fst (fst.comp hb))
        (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
          (Primrec.eq.comp (snd.comp (snd.comp (primrec_kind.comp fst (fst.comp hb))))
            (const (some true))).decide
          (Primrec.not.comp (fst.comp (MarkedCode.primrec_endWords.comp (fst.comp fst) hb))))
          (hne (fst.comp hp))) (hne (snd.comp hp)))
        (Primrec.cond (hnone hb) (const true)
          (hne (int_sub.comp (primrec_int_mul.comp (fst.comp hp) (snd.comp (hcoord.comp fst hb)))
            (primrec_int_mul.comp (snd.comp hp) (fst.comp (hcoord.comp fst hb))))))))).to₂
  have hsmallTest : Primrec₂ smallTest := by
    have hd : Primrec fun p : (PieceCode × ℕ) × ℕ =>
        p.1.1.darts.getD p.2 (((0, 0), (0, 0)), (0, 0), (0, 0)) :=
      (list_getD _).comp (primrec_darts.comp (fst.comp fst)) snd
    have hbody : Primrec₂ fun (p : PieceCode × ℕ) (k : ℕ) =>
        decide ((p.1.darts.getD k (((0, 0), (0, 0)), (0, 0), (0, 0))).1.1.1 = p.2) &&
          !p.1.isSmall (p.1.darts.getD k (((0, 0), (0, 0)), (0, 0), (0, 0))).1.2.1 :=
      (Primrec.and.comp (Primrec.eq.comp (fst.comp (fst.comp (fst.comp hd))) (snd.comp fst)).decide
        (Primrec.not.comp (hsmall.comp (fst.comp fst) (fst.comp (snd.comp (fst.comp hd)))))).to₂
    have hany : Primrec fun p : PieceCode × ℕ => (List.range p.1.darts.length).any fun k =>
        decide ((p.1.darts.getD k (((0, 0), (0, 0)), (0, 0), (0, 0))).1.1.1 = p.2) &&
          !p.1.isSmall (p.1.darts.getD k (((0, 0), (0, 0)), (0, 0), (0, 0))).1.2.1 :=
      (Primrec.not.comp (primrec_all_range (list_length.comp (primrec_darts.comp fst))
        (Primrec.not.comp hbody).to₂)).of_eq fun p => by simp [List.all_eq_not_any_not]
    exact (Primrec.or.comp (Primrec.not.comp (hsmall.comp fst snd)) (Primrec.and.comp
      (Primrec.eq.comp (MarkedCode.primrec_numEnds.comp (fst.comp fst) snd) (const 1)).decide
      hany)).to₂
  have hpres : Primrec fun c : PieceCode => c.1.toGraphCode.presentation :=
    GraphCode.primrec_presentation.comp (MarkedCode.primrec_toGraphCode.comp fst)
  refine Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (MarkedCode.primrec_isWellFormed.comp fst)
    (primrec_all_range (list_length.comp (snd.comp hpres))
      (Primrec.not.comp (primrec_wordParity.comp ((fst.comp (hpres.comp fst)).pair
        ((fst.comp (snd.comp fst)).pair
          ((list_getD []).comp (snd.comp (hpres.comp fst)) snd))))).to₂))
    (primrec_all_range (list_length.comp (fst.comp fst)) hsmallTest))
    (primrec_all_range (list_length.comp primrec_darts) ?_)
  exact (hdart.comp fst ((list_getD _).comp (primrec_darts.comp fst) snd)).to₂

end Computability

end PieceCode

end LowDimensionalTopology
