import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ProbeMatrixLeading
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TensorIdealClassification

/-!
# Matchings of a row as diagrams between the two parts of the row

A matching of a row of `a + b` points is a diagram from `a` to `b` points, the row being read
round the boundary of the diagram in either sense. The loops of two matchings of the row are the
circles of the closure of one diagram stacked with the reflection of the other, so the Gram matrix
of the row is the matrix of the trace pairing of these diagrams. At a root of unity it is
invertible below the first negligible Jones–Wenzl idempotent, and the entry of its inverse at the
nested matching is the inverse of the trace of the idempotent.

## Main results

* `Canon.TL.isUnit_det_gramMatrix_of_isPrimitiveRoot_sq`
* `Canon.TL.closureTrace_jonesWenzl_mul_gramMatrix_inv`
-/

noncomputable section

open Function Sum
open scoped Matrix

namespace Canon

/-- Loops are kept under a relabelling of the points. -/
theorem Gluing.loops_conj {V W : Type*} (e : V ≃ W) {p q : V → V} {p' q' : W → W}
    (hp : ∀ a, p' (e a) = e (p a)) (hq : ∀ a, q' (e a) = e (q a)) :
    Gluing.loops p' q' = Gluing.loops p q := by
  refine (Nat.card_congr (Quotient.congr e fun a b => ⟨fun h => ?_, fun h => ?_⟩)).symm
  · exact Setoid.eqvGen_le (s := Setoid.comap e (Relation.EqvGen.setoid
        fun a b => p' a = b ∨ q' a = b))
      (fun x y hxy => .rel _ _ (hxy.imp (fun h => (hp x).trans (congrArg e h))
        fun h => (hq x).trans (congrArg e h))) h
  · have := Setoid.eqvGen_le
      (s := Setoid.comap e.symm (Relation.EqvGen.setoid fun a b => p a = b ∨ q a = b))
      (fun x y hxy => .rel _ _ (hxy.imp
        (fun h => e.injective (by rw [← hp, e.apply_symm_apply, h, e.apply_symm_apply]))
        fun h => e.injective (by rw [← hq, e.apply_symm_apply, h, e.apply_symm_apply]))) h
    change (Relation.EqvGen.setoid fun a b => p a = b ∨ q a = b).r (e.symm (e a)) (e.symm (e b))
      at this
    rwa [e.symm_apply_apply, e.symm_apply_apply] at this

namespace PlanarMatching

variable {a b n : ℕ}

/-- Diagrams are matchings of a row along a numbering of the boundary which keeps noncrossing
pairings. -/
def rowEquiv (e : Fin a ⊕ Fin b ≃ Fin n)
    (he : ∀ D : PlanarMatching a b,
      Noncrossing (Sum.elim Fin.elim0 fun r => inr (e (D.partner (e.symm r))) :
        Fin 0 ⊕ Fin n → Fin 0 ⊕ Fin n))
    (he' : ∀ E : PlanarMatching 0 n, Noncrossing fun x => e.symm (rowMap E (e x))) :
    PlanarMatching a b ≃ PlanarMatching 0 n where
  toFun D :=
    { partner := Sum.elim Fin.elim0 fun r => inr (e (D.partner (e.symm r)))
      partner_involutive := by
        rintro (i | r)
        · exact i.elim0
        · simp
      partner_ne := by
        rintro (i | r)
        · exact i.elim0
        · simp only [Sum.elim_inr, ne_eq, inr.injEq]
          exact fun h => D.partner_ne (e.symm r) (e.injective (by rw [h, e.apply_symm_apply]))
      noncrossing := he D }
  invFun E :=
    { partner := fun x => e.symm (rowMap E (e x))
      partner_involutive := fun x => by simp [rowMap_involutive E _]
      partner_ne := fun x h => rowMap_ne E (e x) ((Equiv.symm_apply_eq e).1 h)
      noncrossing := he' E }
  left_inv D := PlanarMatching.ext <| funext fun x => by
    refine (Equiv.symm_apply_eq e).2 ?_
    apply inr_injective (α := Fin 0)
    rw [← partner_inr_eq]
    simp
  right_inv E := rowMap_injective <| funext fun r => by
    apply inr_injective (α := Fin 0)
    rw [← partner_inr_eq, ← partner_inr_eq]
    simp [partner_inr_eq]

theorem rowMap_rowEquiv {e : Fin a ⊕ Fin b ≃ Fin n} {he he'} (D : PlanarMatching a b)
    (x : Fin a ⊕ Fin b) : rowMap (rowEquiv e he he' D) (e x) = e (D.partner x) := by
  apply inr_injective (α := Fin 0)
  rw [← partner_inr_eq]
  simp [rowEquiv]

/-- The place of a boundary point when the row starts at the first bottom point. -/
def rightPlace (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  Equiv.ofBijective bentPoint
    ⟨fun _ _ h => boundaryPosition_injective (congrArg Fin.val h), bentPoint_surjective⟩

theorem rightPlace_inl (i : Fin a) : (rightPlace a b (inl i) : ℕ) = i := rfl

theorem rightPlace_inr (k : Fin b) : (rightPlace a b (inr k) : ℕ) = a + (b - 1 - k) := rfl

/-- The place of a boundary point when the bottom points come first in reverse order, then the top
points. -/
def leftPlace (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv

theorem leftPlace_inl (i : Fin a) : (leftPlace a b (inl i) : ℕ) = a - 1 - i := by
  simp [leftPlace, Fin.val_rev]
  omega

theorem leftPlace_inr (k : Fin b) : (leftPlace a b (inr k) : ℕ) = a + k := by
  simp [leftPlace]

/-- A diagram as a matching of the row that starts at its first bottom point and goes round. -/
def rightBend : PlanarMatching a b ≃ PlanarMatching 0 (a + b) :=
  rowEquiv (rightPlace a b)
    (fun D => by
      rintro (i | r) (i' | r') <;> try exact i.elim0
      · exact i'.elim0
      obtain ⟨x, rfl⟩ := (rightPlace a b).surjective r
      obtain ⟨y, rfl⟩ := (rightPlace a b).surjective r'
      have key : ∀ z, (rightPlace a b z : ℕ) = boundaryPosition z := fun _ => rfl
      have hlt : ∀ z : Fin a ⊕ Fin b, boundaryPosition z < a + b := fun z =>
        key z ▸ (rightPlace a b z).isLt
      have h := D.noncrossing (D.partner y) (D.partner x)
      have := hlt x; have := hlt y; have := hlt (D.partner x); have := hlt (D.partner y)
      simp only [partner_partner] at h
      simp only [Sum.elim_inr, Equiv.symm_apply_apply, boundaryPosition_inr, key]
      omega)
    (fun E => by
      intro x y
      obtain ⟨r, rfl⟩ := (rightPlace a b).symm.surjective x
      obtain ⟨r', rfl⟩ := (rightPlace a b).symm.surjective y
      have key : ∀ z, boundaryPosition ((rightPlace a b).symm z) = (z : ℕ) := fun z =>
        congrArg Fin.val ((rightPlace a b).apply_symm_apply z)
      have h := E.noncrossing (inr (rowMap E r')) (inr (rowMap E r))
      simp only [partner_inr_eq, rowMap_involutive E _, boundaryPosition_inr] at h
      simp only [Equiv.apply_symm_apply, key]
      omega)

/-- A cyclic renumbering backwards keeps a crossing a crossing. -/
private theorem crossing_of_backwards {n s X Y Z W X' Y' Z' W' : ℕ}
    (hX : X < n ∧ ((X < s ∧ X' = s - 1 - X) ∨ (s ≤ X ∧ X' = s + (n - 1 - X))))
    (hY : Y < n ∧ ((Y < s ∧ Y' = s - 1 - Y) ∨ (s ≤ Y ∧ Y' = s + (n - 1 - Y))))
    (hZ : Z < n ∧ ((Z < s ∧ Z' = s - 1 - Z) ∨ (s ≤ Z ∧ Z' = s + (n - 1 - Z))))
    (hW : W < n ∧ ((W < s ∧ W' = s - 1 - W) ∨ (s ≤ W ∧ W' = s + (n - 1 - W))))
    (h : X' < Y' ∧ Y' < Z' ∧ Z' < W') :
    (W < Z ∧ Z < Y ∧ Y < X) ∨ (Z < Y ∧ Y < X ∧ X < W) ∨ (Y < X ∧ X < W ∧ W < Z) ∨
      (X < W ∧ W < Z ∧ Z < Y) := by
  omega

/-- A diagram as a matching of the row of its bottom points in reverse order and its top
points. -/
def leftBend : PlanarMatching a b ≃ PlanarMatching 0 (a + b) :=
  rowEquiv (leftPlace a b)
    (fun D => by
      rintro (i | r) (i' | r') <;> try exact i.elim0
      · exact i'.elim0
      obtain ⟨x, rfl⟩ := (leftPlace a b).surjective r
      obtain ⟨y, rfl⟩ := (leftPlace a b).surjective r'
      have key : ∀ z : Fin a ⊕ Fin b, boundaryPosition z < a + b ∧
          ((boundaryPosition z < a ∧
            a + b - 1 - (leftPlace a b z : ℕ) = b + boundaryPosition z) ∨
          (a ≤ boundaryPosition z ∧
            a + b - 1 - (leftPlace a b z : ℕ) = boundaryPosition z - a)) := by
        rintro (i | k) <;> simp [leftPlace_inl, leftPlace_inr] <;> omega
      simp only [Sum.elim_inr, Equiv.symm_apply_apply, boundaryPosition_inr]
      rintro ⟨h₁, h₂, h₃⟩
      have := key x; have := key y; have := key (D.partner x); have := key (D.partner y)
      have := D.noncrossing x y
      have := D.noncrossing y (D.partner x)
      have := D.noncrossing (D.partner x) (D.partner y)
      have := D.noncrossing (D.partner y) x
      simp only [partner_partner] at *
      omega)
    (fun E => by
      intro x y
      obtain ⟨r, rfl⟩ := (leftPlace a b).symm.surjective x
      obtain ⟨r', rfl⟩ := (leftPlace a b).symm.surjective y
      have key : ∀ z : Fin (a + b), (z : ℕ) < a + b ∧ (((z : ℕ) < a ∧
          boundaryPosition ((leftPlace a b).symm z) = a - 1 - z) ∨ (a ≤ (z : ℕ) ∧
          boundaryPosition ((leftPlace a b).symm z) = a + (a + b - 1 - z))) := by
        intro z
        obtain ⟨i | k, rfl⟩ := (leftPlace a b).surjective z <;>
          simp [leftPlace_inl, leftPlace_inr] <;> omega
      simp only [Equiv.apply_symm_apply]
      intro h
      have hc := crossing_of_backwards (key r) (key r') (key (rowMap E r)) (key (rowMap E r')) h
      have := E.noncrossing (inr r) (inr r')
      have := E.noncrossing (inr r') (inr (rowMap E r))
      have := E.noncrossing (inr (rowMap E r)) (inr (rowMap E r'))
      have := E.noncrossing (inr (rowMap E r')) (inr r)
      have := r.isLt; have := r'.isLt; have := (rowMap E r).isLt; have := (rowMap E r').isLt
      simp only [partner_inr_eq, rowMap_involutive E _, boundaryPosition_inr] at *
      omega)

theorem rowMap_rightBend (D : PlanarMatching a b) (x : Fin a ⊕ Fin b) :
    rowMap (rightBend D) (rightPlace a b x) = rightPlace a b (D.partner x) :=
  rowMap_rowEquiv D x

theorem rowMap_leftBend (D : PlanarMatching a b) (x : Fin a ⊕ Fin b) :
    rowMap (leftBend D) (leftPlace a b x) = leftPlace a b (D.partner x) :=
  rowMap_rowEquiv D x

/-- The straight strands give the nested matching on either side. -/
theorem leftBend_id (n : ℕ) : leftBend (PlanarMatching.id n) = rightBend (PlanarMatching.id n) := by
  refine rowMap_injective (funext fun r => ?_)
  obtain ⟨x, rfl⟩ := (rightPlace n n).surjective r
  rw [rowMap_rightBend]
  obtain ⟨y, hy⟩ := (leftPlace n n).surjective (rightPlace n n x)
  rw [← hy, rowMap_leftBend]
  refine Fin.ext ?_
  have := congrArg Fin.val hy
  rcases x with i | i <;> rcases y with j | j <;>
    simp [leftPlace_inl, leftPlace_inr, rightPlace_inl, rightPlace_inr] at this ⊢ <;> omega

/-- The loops of two bent diagrams are those of the pairings of their boundaries. -/
theorem loops_rowMap_rightBend (D E : PlanarMatching a b) :
    Gluing.loops (rowMap (rightBend D)) (rowMap (rightBend E)) =
      Gluing.loops D.partner E.partner :=
  Gluing.loops_conj _ (rowMap_rightBend D) (rowMap_rightBend E)

/-- Colourings constant on the arcs of two pairings are counted by their loops. -/
theorem card_colouring_eq_two_pow {V : Type*} [Fintype V] [DecidableEq V] (p q : V → V) :
    Nat.card {f : V → Bool // ∀ x, f (p x) = f x ∧ f (q x) = f x} = 2 ^ Gluing.loops p q := by
  classical
  let s := Relation.EqvGen.setoid fun a b => p a = b ∨ q a = b
  let e : {f : V → Bool // ∀ x, f (p x) = f x ∧ f (q x) = f x} ≃ (Quotient s → Bool) :=
    { toFun := fun f => Quotient.lift f.1 fun u v huv => by
        refine (Setoid.eqvGen_le (s := Setoid.ker f.1) ?_) huv
        rintro u _ (rfl | rfl)
        exacts [(f.2 u).1.symm, (f.2 u).2.symm]
      invFun := fun g => ⟨fun x => g (Quotient.mk s x), fun x =>
        ⟨congrArg g (Quotient.sound (.symm _ _ (.rel _ _ (.inl rfl)))),
          congrArg g (Quotient.sound (.symm _ _ (.rel _ _ (.inr rfl))))⟩⟩
      left_inv := fun f => rfl
      right_inv := fun g => funext fun c => Quotient.inductionOn c fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  rfl

/-- A diagram stacked with a reflection closes up to the loops of the two pairings. -/
theorem loopCount_reflect_add_closureCount (D E : PlanarMatching a b) :
    D.loopCount E.reflect + (D.comp E.reflect).closureCount =
      Gluing.loops D.partner E.partner := by
  classical
  refine Nat.pow_right_injective le_rfl ?_
  simp only [pow_add, ← trace_colourMatrix, ← card_colouring_eq_two_pow]
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← colourMatrix_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, colourMatrix_apply, ite_zero_mul_ite_zero,
    mul_one]
  rw [← Fintype.sum_prod_type', Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype,
    Nat.card_eq_fintype_card]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.sumArrowEquivProdArrow _ _ _).symm ?_)
  rintro ⟨f, g⟩
  have hswap : ∀ z : Fin a ⊕ Fin b, Sum.elim g f z.swap = Sum.elim f g z := by
    rintro (z | z) <;> rfl
  change (D.IsColouring f g ∧ E.reflect.IsColouring g f) ↔
    ∀ x, Sum.elim f g (D.partner x) = Sum.elim f g x ∧ Sum.elim f g (E.partner x) = Sum.elim f g x
  refine ⟨fun h x => ⟨h.1 x, ?_⟩, fun h => ⟨fun x => (h x).1, fun x => ?_⟩⟩
  · simpa [hswap] using h.2 x.swap
  · rw [reflect_partner, hswap, (h x.swap).2]
    rcases x with x | x <;> rfl

end PlanarMatching

namespace TL

open CategoryTheory PlanarMatching Polynomial

variable {K : Type*} [Field K] {δ : K} {a b n : ℕ}

/-- The Gram matrix of a row is that of the trace pairing of the diagrams between its parts. -/
theorem closureTrace_diagram_comp_reflect (D E : PlanarMatching a b) :
    closureTrace (diagram δ D ≫ diagram δ E.reflect) =
      gramMatrix δ (a + b) (rightBend D) (rightBend E) := by
  rw [diagram_comp, map_smul, closureTrace_diagram, smul_eq_mul, ← pow_add, gramMatrix,
    Matrix.of_apply, loops_rowMap_rightBend, loopCount_reflect_add_closureCount]

/-- The trace of a morphism stacked with the reflection of a diagram is a row of the Gram
matrix. -/
theorem closureTrace_comp_diagram_reflect (f : TLCat.of δ a ⟶ TLCat.of δ b)
    (E : PlanarMatching a b) :
    closureTrace (f ≫ diagram δ E.reflect) =
      ∑ D, (basis δ a b).repr f D * gramMatrix δ (a + b) (rightBend D) (rightBend E) := by
  conv_lhs => rw [← (basis δ a b).sum_repr f, Preadditive.sum_comp, map_sum]
  simp [Linear.smul_comp, closureTrace_diagram_comp_reflect]

variable [CharZero K] {q : Kˣ} {m : ℕ}

/-- At a root of unity the Gram matrices of rows of fewer than `2 (m - 1)` points are
invertible. -/
theorem isUnit_det_gramMatrix_of_isPrimitiveRoot_sq (hm : 2 ≤ m)
    (hq : IsPrimitiveRoot ((q : K) ^ 2) m) (hδ : δ = q + ((q⁻¹ : Kˣ) : K))
    (hn : n < 2 * (m - 1)) : IsUnit (gramMatrix δ n).det := by
  classical
  rcases n.even_or_odd with ⟨c, rfl⟩ | hodd
  swap
  · have : IsEmpty (PlanarMatching 0 n) :=
      ⟨fun D => Nat.not_even_iff_odd.2 hodd (by simpa using even_add_of_planarMatching D)⟩
    rw [Matrix.det_isEmpty]
    exact isUnit_one
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hvG⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  let e : PlanarMatching c c ≃ PlanarMatching 0 (c + c) := rightBend
  set f : TLCat.of δ c ⟶ TLCat.of δ c := ∑ D, v (e D) • diagram δ D with hf
  have hrepr : ∀ D, (basis δ c c).repr f D = v (e D) := fun D => by
    rw [hf, map_sum]
    simp [← basis_apply, Finsupp.single_apply]
  have hneg : IsNegligible f := fun g => by
    rw [closureTrace_comp_comm]
    induction g using hom_induction with
    | h0 => simp
    | hadd g₁ g₂ h₁ h₂ => simp [Preadditive.comp_add, h₁, h₂]
    | hsingle D r =>
      rw [Linear.comp_smul, map_smul, ← reflect_reflect D, closureTrace_comp_diagram_reflect]
      refine smul_eq_zero_of_right _ ?_
      rw [show (∑ E, _ * _) = (v ᵥ* gramMatrix δ (c + c)) (e D.reflect) from ?_, hvG]
      · rfl
      simp only [hrepr, Matrix.vecMul, dotProduct]
      exact e.sum_comp fun E => v E * gramMatrix δ (c + c) E (e D.reflect)
  have hzero : f = 0 := by_contra fun hne => bendHom_ne_zero hne
    (isTensorIdeal_negligible.eq_zero_of_lt (I := _) (fun _ _ _ h => h) hm hq hδ (c + c) hn _
      (isTensorIdeal_negligible.bendHom_mem (a := f) hneg))
  refine hv (funext fun E => ?_)
  obtain ⟨D, rfl⟩ := e.surjective E
  rw [← hrepr, hzero, map_zero]
  rfl

omit [CharZero K] in
/-- The entry of the inverse Gram matrix at the nested matchings is the inverse of the trace of the
Jones–Wenzl idempotent. -/
theorem closureTrace_jonesWenzl_mul_gramMatrix_inv {a : ℕ}
    (hP : IsJonesWenzl (jonesWenzl δ a)) (hG : IsUnit (gramMatrix δ (a + a)).det) :
    closureTrace (jonesWenzl δ a).asHom *
      (gramMatrix δ (a + a))⁻¹ (rightBend (PlanarMatching.id a))
        (leftBend (PlanarMatching.id a)) = 1 := by
  classical
  set f := (jonesWenzl δ a).asHom
  set G := gramMatrix δ (a + a)
  set N := rightBend (PlanarMatching.id a)
  set u : PlanarMatching 0 (a + a) → K := fun E => (basis δ a a).repr f (rightBend.symm E)
  have hu : u ᵥ* G = Pi.single N (closureTrace f) := funext fun E => by
    obtain ⟨E, rfl⟩ := rightBend.surjective E
    have h1 : (u ᵥ* G) (rightBend E) = closureTrace (f ≫ diagram δ E.reflect) := by
      rw [closureTrace_comp_diagram_reflect]
      refine (rightBend.sum_comp fun D => u D * G D (rightBend E)).symm.trans ?_
      simp [u]
      rfl
    rw [h1, Pi.single_apply]
    split_ifs with h
    · rw [rightBend.injective h, reflect_id, diagram_id, Category.comp_id]
    · have hne : E.reflect ≠ PlanarMatching.id a := fun e => h (by
        rw [← reflect_reflect E, e, reflect_id])
      rw [show f ≫ diagram δ E.reflect = 0 from ?_, map_zero]
      have := hP.isInternalClasp.mul_eq' (End.of (diagram δ E.reflect))
      change f ≫ diagram δ E.reflect = _ at this
      rw [this, show idCoeff (End.of (diagram δ E.reflect)) = 0 from ?_, zero_smul]
      simp [idCoeff, ← basis_apply, hne]
  have huN : u N = 1 := by
    simp only [u, N, Equiv.symm_apply_apply]
    exact hP.idCoeff_eq_one
  rw [leftBend_id, ← huN]
  have h2 := congrArg (fun w => (w ᵥ* G⁻¹) N) hu
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv G hG, Matrix.vecMul_one,
    Matrix.single_vecMul] at h2
  rw [h2]
  rfl

end TL

end Canon

end
