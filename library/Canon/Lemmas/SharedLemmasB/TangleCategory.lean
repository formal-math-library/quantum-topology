import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Canon.Lemmas.GJS.Null
import Canon.Lemmas.GJS.Zigzag
import Canon.Lemmas.PlanarAlgebra.HalfTurn
import Canon.Lemmas.TensorCat.BraidingTranspose
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The pivotal category of tangles of a planar algebra

A presentation of a planar algebra evaluates the closed tangles with boxes labelled by its
generators. The tangles between lines with even numbers of points, with complex coefficients, taken
up to isotopy and with every closed tangle replaced by its value, are the morphisms of a pivotal
category: tangles are composed by stacking and multiplied by putting them side by side, and nested
cups and caps make every object its own dual.

## Main definitions

* `SharedLemmasB.tangleRelations`: isotopy and the values of closed tangles, as relations between
  combinations of lists of slices.
* `SharedLemmasB.PlanarTangleHom`, `SharedLemmasB.PlanarTangleCat`: the morphisms and the category of
  tangles, with its structures of a preadditive, a monoidal, a left rigid and a pivotal category.

## Main results

* `SharedLemmasB.PlanarTangleCat.leftAdjointMate_mk`: the dual of a morphism is the morphism turned
  half-way.
-/

open CategoryTheory MonoidalCategory PlanarAlgebraB PlanarAlgebraB.GJS PlanarAlgebraB.WordCalc

namespace SharedLemmasB

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}

/-- Isotopic lists of slices stay isotopic with more strings on the right. -/
theorem isotopic_add_right {s : Bool} {a b : ℕ} {t t' : List (Slice L)} (h : IsotopicB s a b t t')
    (r : ℕ) : IsotopicB s (a + r) (b + r) t t' := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.add_one

/-- Isotopic lists of slices stay isotopic with an even number of strings more on the left. -/
theorem isotopic_map_shift {s : Bool} {a b d : ℕ} (hd : Even d) {t t' : List (Slice L)}
    (h : IsotopicB s a b t t') :
    IsotopicB s (d + a) (d + b) (t.map (Slice.shift d)) (t'.map (Slice.shift d)) := by
  induction h with
  | rel x y h =>
    exact IsotopicB.of_step (valid_shift_even hd h.1) (valid_shift_even hd h.2.1)
      (h.2.2.map_shift d)
  | refl x => exact IsotopicB.refl _ _ _ _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The combinations of lists of slices from `p` points to `q` points that vanish when isotopic
lists are identified and a closed list of slices is replaced by its value. -/
noncomputable def tangleRelations (Φ : Presentation ℂ L P incl) (p q : ℕ) :
    Submodule ℂ (V L) :=
  Submodule.span ℂ
    ({x | ∃ w w' : List (Slice L), Valid false p w q ∧ IsotopicB false p q w w' ∧
        x = wd w - wd w'} ∪
      {x | ∃ (c i : ℕ) (a n b : List (Slice L)), Valid false p a (2 * i + c) ∧
        Valid false 0 n 0 ∧ Valid false (2 * i + c) b q ∧
        x = wd (a ++ n.map (Slice.shift (2 * i)) ++ b) - tau Φ n • wd (a ++ b)})

variable {Φ : Presentation ℂ L P incl}

/-- The difference of two isotopic lists of slices is a relation. -/
theorem sub_mem_tangleRelations {p q : ℕ} {w w' : List (Slice L)} (hw : Valid false p w q)
    (h : IsotopicB false p q w w') : (wd w - wd w' : V L) ∈ tangleRelations Φ p q :=
  Submodule.subset_span (Or.inl ⟨w, w', hw, h, rfl⟩)

/-- A closed list of slices between two lists may be replaced by its value. -/
theorem closed_sub_mem_tangleRelations {p q c i : ℕ} {a n b : List (Slice L)}
    (ha : Valid false p a (2 * i + c)) (hn : Valid false 0 n 0)
    (hb : Valid false (2 * i + c) b q) :
    (wd (a ++ n.map (Slice.shift (2 * i)) ++ b) - tau Φ n • wd (a ++ b) : V L) ∈
      tangleRelations Φ p q :=
  Submodule.subset_span (Or.inr ⟨c, i, a, n, b, ha, hn, hb, rfl⟩)

/-- A linear map sends relations to relations if it does so for the two kinds of relations. -/
theorem map_mem_tangleRelations {p q : ℕ} {F : V L →ₗ[ℂ] V L} {S : Submodule ℂ (V L)}
    (h₁ : ∀ w w' : List (Slice L), Valid false p w q → IsotopicB false p q w w' →
      F (wd w) - F (wd w') ∈ S)
    (h₂ : ∀ (c i : ℕ) (a n b : List (Slice L)), Valid false p a (2 * i + c) → Valid false 0 n 0 →
      Valid false (2 * i + c) b q →
      F (wd (a ++ n.map (Slice.shift (2 * i)) ++ b)) - tau Φ n • F (wd (a ++ b)) ∈ S)
    {x : V L} (hx : x ∈ tangleRelations Φ p q) : F x ∈ S := by
  have h : tangleRelations Φ p q ≤ S.comap F := by
    refine Submodule.span_le.2 ?_
    rintro _ (⟨w, w', hw, hi, rfl⟩ | ⟨c, i, a, n, b, ha, hn, hb, rfl⟩)
    · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub]
      exact h₁ w w' hw hi
    · rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_smul]
      exact h₂ c i a n b ha hn hb
  exact h hx

/-- Relations stay relations above a combination of lists of slices. -/
theorem tangleRelations_mul_right {p q r : ℕ} {x y : V L} (hx : x ∈ tangleRelations Φ p q)
    (hy : y ∈ GJS.Hom q r) : x * y ∈ tangleRelations Φ p r := by
  refine hom_induction (C := fun y => x * y ∈ tangleRelations Φ p r) hy (fun v hv => ?_) ?_
    (fun y y' hy hy' => ?_) (fun c y hy => ?_)
  · refine map_mem_tangleRelations (F := LinearMap.mulRight ℂ (wd v)) (fun w w' hw hi => ?_)
      (fun c i a n b ha hn hb => ?_) hx
    · rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, ← wd_append, ← wd_append]
      exact sub_mem_tangleRelations (hw.append hv) (hi.append_right hv)
    · rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, ← wd_append, ← wd_append,
        List.append_assoc _ b v, List.append_assoc a b v]
      exact closed_sub_mem_tangleRelations ha hn (hb.append hv)
  · rw [mul_zero]
    exact zero_mem _
  · rw [mul_add]
    exact add_mem hy hy'
  · rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hy

/-- Relations stay relations below a combination of lists of slices. -/
theorem tangleRelations_mul_left {p q r : ℕ} {x y : V L} (hy : y ∈ GJS.Hom r p)
    (hx : x ∈ tangleRelations Φ p q) : y * x ∈ tangleRelations Φ r q := by
  refine hom_induction (C := fun y => y * x ∈ tangleRelations Φ r q) hy (fun v hv => ?_) ?_
    (fun y y' hy hy' => ?_) (fun c y hy => ?_)
  · refine map_mem_tangleRelations (F := LinearMap.mulLeft ℂ (wd v)) (fun w w' hw hi => ?_)
      (fun c i a n b ha hn hb => ?_) hx
    · rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← wd_append, ← wd_append]
      exact sub_mem_tangleRelations (hv.append hw) (hi.append_left hv)
    · rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← wd_append, ← wd_append,
        ← List.append_assoc v, ← List.append_assoc v, ← List.append_assoc v]
      exact closed_sub_mem_tangleRelations (hv.append ha) hn hb
  · rw [zero_mul]
    exact zero_mem _
  · rw [add_mul]
    exact add_mem hy hy'
  · rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hy

/-- Relations stay relations with more strings on the right. -/
theorem tangleRelations_le_add (p q r : ℕ) :
    tangleRelations Φ p q ≤ tangleRelations Φ (p + r) (q + r) := fun x hx => by
  refine map_mem_tangleRelations (F := LinearMap.id) (fun w w' hw hi => ?_)
    (fun c i a n b ha hn hb => ?_) hx
  · exact sub_mem_tangleRelations (hw.add_right r) (isotopic_add_right hi r)
  · have ha' := ha.add_right r
    have hb' := hb.add_right r
    rw [Nat.add_assoc] at ha' hb'
    exact closed_sub_mem_tangleRelations ha' hn hb'

/-- Relations stay relations with an even number of strings more on the left. -/
theorem shiftL_mem_tangleRelations (d : ℕ) {p q : ℕ} {x : V L} (hx : x ∈ tangleRelations Φ p q) :
    shiftL (2 * d) x ∈ tangleRelations Φ (2 * d + p) (2 * d + q) := by
  refine map_mem_tangleRelations (F := shiftL (2 * d)) (fun w w' hw hi => ?_)
    (fun c i a n b ha hn hb => ?_) hx
  · rw [shiftL_wd, shiftL_wd]
    exact sub_mem_tangleRelations (valid_shift_even (even_two_mul d) hw)
      (isotopic_map_shift (even_two_mul d) hi)
  · have ha' := valid_shift_even (even_two_mul d) ha
    have hb' := valid_shift_even (even_two_mul d) hb
    rw [← Nat.add_assoc, ← Nat.mul_add] at ha' hb'
    rw [shiftL_wd, shiftL_wd, List.map_append, List.map_append, List.map_append,
      map_shift_map_shift, ← Nat.mul_add]
    exact closed_sub_mem_tangleRelations ha' hn hb'

variable (Φ) in
/-- The morphisms of tangles from `p` points to `q` points: the combinations of lists of slices,
modulo isotopy and the values of closed lists. -/
abbrev PlanarTangleHom (p q : ℕ) : Type u :=
  ↥(GJS.Hom (L := L) p q) ⧸ (tangleRelations Φ p q).submoduleOf (GJS.Hom p q)

namespace PlanarTangleHom

variable {p q r p' q' : ℕ}

/-- Two combinations are equivalent when their difference is a relation. -/
private theorem equiv_iff {x y : ↥(GJS.Hom (L := L) p q)} :
    ((tangleRelations Φ p q).submoduleOf (GJS.Hom p q)).quotientRel x y ↔
      x.1 - y.1 ∈ tangleRelations Φ p q :=
  Submodule.quotientRel_def _

variable (Φ) in
/-- The morphism of tangles given by a combination of lists of slices. -/
noncomputable def mk (x : V L) (hx : x ∈ GJS.Hom p q) : PlanarTangleHom Φ p q :=
  Submodule.Quotient.mk ⟨x, hx⟩

/-- Two combinations of lists of slices give the same morphism of tangles exactly when their
difference is a relation. -/
theorem mk_eq_mk {x y : V L} {hx : x ∈ GJS.Hom p q} {hy : y ∈ GJS.Hom p q} :
    mk Φ x hx = mk Φ y hy ↔ x - y ∈ tangleRelations Φ p q :=
  Submodule.Quotient.eq _

/-- Equal combinations of lists of slices give equal morphisms of tangles. -/
theorem mk_congr {x y : V L} {hx : x ∈ GJS.Hom p q} {hy : y ∈ GJS.Hom p q} (h : x = y) :
    mk Φ x hx = mk Φ y hy := by
  subst h
  rfl

/-- Every morphism of tangles is given by a combination of lists of slices. -/
theorem exists_mk (f : PlanarTangleHom Φ p q) :
    ∃ (x : V L) (hx : x ∈ GJS.Hom p q), mk Φ x hx = f := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  exact ⟨x, hx, rfl⟩

variable (Φ) in
/-- The identification of `p` points with `q` points, for equal numbers `p` and `q`. -/
noncomputable def ofEq (h : p = q) : PlanarTangleHom Φ p q :=
  mk Φ 1 (h ▸ one_mem_hom p)

/-- The composite of two morphisms of tangles: the first above the second. -/
noncomputable def comp (f : PlanarTangleHom Φ p q) (g : PlanarTangleHom Φ q r) :
    PlanarTangleHom Φ p r :=
  Quotient.map₂ (fun x y => (⟨x.1 * y.1, mul_mem_hom x.2 y.2⟩ : ↥(GJS.Hom (L := L) p r)))
    (fun x x' hx y y' hy => equiv_iff.2 (by
      have e : x.1 * y.1 - x'.1 * y'.1 = (x.1 - x'.1) * y.1 + x'.1 * (y.1 - y'.1) := by
        noncomm_ring
      show x.1 * y.1 - x'.1 * y'.1 ∈ tangleRelations Φ p r
      rw [e]
      exact add_mem (tangleRelations_mul_right (equiv_iff.1 hx) y.2)
        (tangleRelations_mul_left x'.2 (equiv_iff.1 hy)))) f g

/-- The composite of the morphisms given by two combinations is given by their product. -/
theorem mk_comp_mk {x y : V L} (hx : x ∈ GJS.Hom p q) (hy : y ∈ GJS.Hom q r) :
    (mk Φ x hx).comp (mk Φ y hy) = mk Φ (x * y) (mul_mem_hom hx hy) :=
  rfl

/-- A morphism of tangles with `r` straight strings on its right. -/
noncomputable def addRight (r : ℕ) (hp : p' = p + r) (hq : q' = q + r)
    (f : PlanarTangleHom Φ p q) : PlanarTangleHom Φ p' q' :=
  Quotient.map (fun x => (⟨x.1, hp ▸ hq ▸ hom_le_add p q r x.2⟩ : ↥(GJS.Hom (L := L) p' q')))
    (fun x x' hx => equiv_iff.2 (by
      subst hp hq
      exact tangleRelations_le_add p q r (equiv_iff.1 hx))) f

/-- A morphism of tangles with `2 * d` straight strings on its left. -/
noncomputable def addLeft (d : ℕ) (hp : p' = 2 * d + p) (hq : q' = 2 * d + q)
    (f : PlanarTangleHom Φ p q) : PlanarTangleHom Φ p' q' :=
  Quotient.map (fun x => (⟨shiftL (2 * d) x.1, hp ▸ hq ▸ shiftL_mem_hom (even_two_mul d) x.2⟩ :
      ↥(GJS.Hom (L := L) p' q')))
    (fun x x' hx => equiv_iff.2 (by
      show shiftL (2 * d) x.1 - shiftL (2 * d) x'.1 ∈ tangleRelations Φ p' q'
      subst hp hq
      rw [← map_sub]
      exact shiftL_mem_tangleRelations d (equiv_iff.1 hx))) f

end PlanarTangleHom

/-- The category of tangles of a planar algebra: the object `n` stands for a line with `2 * n`
points, and the morphisms are the combinations of tangles with labelled boxes, in which a closed
tangle is a number. -/
structure PlanarTangleCat (Φ : Presentation ℂ L P incl) where
  /-- Half the number of points. -/
  half : ℕ

namespace PlanarTangleCat

open PlanarTangleHom

noncomputable instance : Category (PlanarTangleCat Φ) where
  Hom X Y := PlanarTangleHom Φ (2 * X.half) (2 * Y.half)
  id X := PlanarTangleHom.mk Φ 1 (one_mem_hom _)
  comp f g := f.comp g
  id_comp f := by
    obtain ⟨x, hx, rfl⟩ := f.exists_mk
    exact mk_congr (one_mul x)
  comp_id f := by
    obtain ⟨x, hx, rfl⟩ := f.exists_mk
    exact mk_congr (mul_one x)
  assoc f g h := by
    obtain ⟨x, hx, rfl⟩ := f.exists_mk
    obtain ⟨y, hy, rfl⟩ := g.exists_mk
    obtain ⟨z, hz, rfl⟩ := h.exists_mk
    exact mk_congr (mul_assoc x y z)

noncomputable instance : Preadditive (PlanarTangleCat Φ) where
  homGroup X Y := inferInstanceAs (AddCommGroup (PlanarTangleHom Φ (2 * X.half) (2 * Y.half)))
  add_comp X Y Z f f' g := by
    obtain ⟨x, hx, rfl⟩ := f.exists_mk
    obtain ⟨x', hx', rfl⟩ := f'.exists_mk
    obtain ⟨y, hy, rfl⟩ := g.exists_mk
    exact mk_congr (add_mul x x' y)
  comp_add X Y Z f g g' := by
    obtain ⟨x, hx, rfl⟩ := f.exists_mk
    obtain ⟨y, hy, rfl⟩ := g.exists_mk
    obtain ⟨y', hy', rfl⟩ := g'.exists_mk
    exact mk_congr (mul_add x y y')

/-- Two objects with the same number of points are isomorphic. -/
noncomputable def isoOfEq {X Y : PlanarTangleCat Φ} (h : X.half = Y.half) : X ≅ Y where
  hom := ofEq Φ (congrArg (2 * ·) h)
  inv := ofEq Φ (congrArg (2 * ·) h.symm)
  hom_inv_id := mk_congr (one_mul 1)
  inv_hom_id := mk_congr (one_mul 1)

noncomputable instance : MonoidalCategoryStruct (PlanarTangleCat Φ) where
  tensorObj X Y := ⟨X.half + Y.half⟩
  whiskerLeft X _ _ f := f.addLeft X.half (Nat.mul_add _ _ _) (Nat.mul_add _ _ _)
  whiskerRight f Z := f.addRight (2 * Z.half) (Nat.mul_add _ _ _) (Nat.mul_add _ _ _)
  tensorHom {_ Y₁ X₂ _} f g :=
    (f.addRight (2 * X₂.half) (Nat.mul_add _ _ _) (Nat.mul_add _ _ _)).comp
      (g.addLeft Y₁.half (Nat.mul_add _ _ _) (Nat.mul_add _ _ _))
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoOfEq (Nat.add_assoc _ _ _)
  leftUnitor _ := isoOfEq (Nat.zero_add _)
  rightUnitor _ := isoOfEq (Nat.add_zero _)

/-- A combination of lists of slices on the left of another one may exchange heights with it. -/
theorem mul_shiftL_sub_mem_tangleRelations {p q r s : ℕ} (hq : Even q) {x y : V L}
    (hx : x ∈ GJS.Hom p q) (hy : y ∈ GJS.Hom r s) :
    x * shiftL q y - shiftL p y * x ∈ tangleRelations Φ (p + r) (q + s) := by
  refine hom_induction (C := fun x => x * shiftL q y - shiftL p y * x ∈
    tangleRelations Φ (p + r) (q + s)) hx (fun t ht => ?_) ?_ (fun x x' hx hx' => ?_)
    (fun c x hx => ?_)
  · refine hom_induction (C := fun y => wd t * shiftL q y - shiftL p y * wd t ∈
      tangleRelations Φ (p + r) (q + s)) hy (fun w hw => ?_) ?_ (fun y y' hy hy' => ?_)
      (fun c y hy => ?_)
    · rw [shiftL_wd, shiftL_wd, ← wd_append, ← wd_append]
      refine sub_mem_tangleRelations ((ht.add_right r).append (valid_shift_even hq hw))
        (isotopic_shift_comm ht ?_)
      rwa [shade_of_even false hq]
    · simp
    · have e : wd t * shiftL q (y + y') - shiftL p (y + y') * wd t =
          (wd t * shiftL q y - shiftL p y * wd t) + (wd t * shiftL q y' - shiftL p y' * wd t) := by
        rw [map_add, map_add]
        noncomm_ring
      rw [e]
      exact add_mem hy hy'
    · rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ c hy
  · simp
  · have e : (x + x') * shiftL q y - shiftL p y * (x + x') =
        (x * shiftL q y - shiftL p y * x) + (x' * shiftL q y - shiftL p y * x') := by
      noncomm_ring
    rw [e]
    exact add_mem hx hx'
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

/-- The empty list of slices moved to the right. -/
private theorem shiftL_one (d : ℕ) : shiftL d (1 : V L) = 1 :=
  shiftL_wd d []

noncomputable instance : MonoidalCategory (PlanarTangleCat Φ) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := mk_congr (show 1 * shiftL (2 * X.half) 1 = 1 by rw [shiftL_one, one_mul])
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    obtain ⟨x₁, hx₁, rfl⟩ := f₁.exists_mk
    obtain ⟨x₂, hx₂, rfl⟩ := f₂.exists_mk
    obtain ⟨y₁, hy₁, rfl⟩ := g₁.exists_mk
    obtain ⟨y₂, hy₂, rfl⟩ := g₂.exists_mk
    refine mk_eq_mk.2 ?_
    show x₁ * shiftL (2 * Y₁.half) x₂ * (y₁ * shiftL (2 * Z₁.half) y₂) -
      x₁ * y₁ * shiftL (2 * Z₁.half) (x₂ * y₂) ∈
        tangleRelations Φ (2 * (X₁.half + X₂.half)) (2 * (Z₁.half + Z₂.half))
    have h₁ : x₁ ∈ GJS.Hom (L := L) (2 * X₁.half + 2 * X₂.half) (2 * Y₁.half + 2 * X₂.half) :=
      hom_le_add _ _ _ hx₁
    have h₂ : shiftL (2 * Z₁.half) y₂ ∈ GJS.Hom (L := L) (2 * Z₁.half + 2 * Y₂.half)
        (2 * Z₁.half + 2 * Z₂.half) := shiftL_mem_hom (even_two_mul _) hy₂
    have key := neg_mem (tangleRelations_mul_left h₁ (tangleRelations_mul_right
      (mul_shiftL_sub_mem_tangleRelations (Φ := Φ) (even_two_mul Z₁.half) hy₁ hx₂) h₂))
    rw [← Nat.mul_add, ← Nat.mul_add] at key
    rwa [shiftL_mul, ← neg_sub, show x₁ * y₁ * (shiftL (2 * Z₁.half) x₂ * shiftL (2 * Z₁.half) y₂) -
      x₁ * shiftL (2 * Y₁.half) x₂ * (y₁ * shiftL (2 * Z₁.half) y₂) =
        x₁ * ((y₁ * shiftL (2 * Z₁.half) x₂ - shiftL (2 * Y₁.half) x₂ * y₁) *
          shiftL (2 * Z₁.half) y₂) by simp only [mul_assoc, sub_mul, mul_sub]]
  whiskerLeft_id X Y := mk_congr (shiftL_one _)
  id_whiskerRight X Y := rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    obtain ⟨x₁, hx₁, rfl⟩ := f₁.exists_mk
    obtain ⟨x₂, hx₂, rfl⟩ := f₂.exists_mk
    obtain ⟨x₃, hx₃, rfl⟩ := f₃.exists_mk
    refine mk_congr ?_
    show x₁ * shiftL (2 * Y₁.half) x₂ * shiftL (2 * (Y₁.half + Y₂.half)) x₃ * 1 =
      1 * (x₁ * shiftL (2 * Y₁.half) (x₂ * shiftL (2 * Y₂.half) x₃))
    rw [shiftL_mul, shiftL_shiftL, Nat.mul_add, mul_one, one_mul, mul_assoc]
  leftUnitor_naturality f := by
    obtain ⟨x, hx, rfl⟩ := f.exists_mk
    refine mk_congr ?_
    show shiftL 0 x * 1 = 1 * x
    rw [shiftL_zero, mul_one, one_mul]
  rightUnitor_naturality f := by
    obtain ⟨x, hx, rfl⟩ := f.exists_mk
    refine mk_congr ?_
    show x * 1 = 1 * x
    rw [mul_one, one_mul]
  pentagon W X Y Z := mk_congr (by
    show 1 * (1 * shiftL (2 * W.half) 1) = 1 * 1
    rw [shiftL_one, one_mul])
  triangle X Y := mk_congr (by
    show 1 * shiftL (2 * X.half) 1 = 1
    rw [shiftL_one, one_mul])

/-- A list of slices isotopic to the empty one gives an identification of equal numbers of
points. -/
theorem mk_eq_ofEq {p q c : ℕ} {x : V L} {hx : x ∈ GJS.Hom p q} {w : List (Slice L)}
    (ex : x = wd w) (hp : c = p) (hq : c = q) (h : IsotopicB false c c w []) :
    PlanarTangleHom.mk Φ x hx = PlanarTangleHom.ofEq Φ (hp.symm.trans hq) := by
  subst ex hp hq
  exact mk_eq_mk.2 (sub_mem_tangleRelations ((IsotopicB.valid_iff h).2 rfl) h)

/-- The composite of two identifications of equal numbers of points. -/
theorem ofEq_comp_ofEq {p q r : ℕ} (h : p = q) (h' : q = r) :
    (PlanarTangleHom.ofEq Φ h).comp (PlanarTangleHom.ofEq Φ h') =
      PlanarTangleHom.ofEq Φ (h.trans h') :=
  mk_congr (one_mul 1)

/-- Nested cups moved to the right. -/
private theorem map_shift_cupsN (d p m : ℕ) :
    ((cupsN p m).map (Slice.shift d) : List (Slice L)) = cupsN (d + p) m := by
  simp only [cupsN, List.map_map]
  apply List.map_congr_left
  intro j _
  show Slice.cup (d + (p + j)) = Slice.cup (d + p + j)
  rw [Nat.add_assoc]

/-- Nested caps and nested cups make every line its own dual. -/
@[instance_reducible]
noncomputable def exactPairing (X : PlanarTangleCat Φ) : ExactPairing X X where
  coevaluation' := PlanarTangleHom.mk Φ (wd (capsN 0 (2 * X.half)))
    (wd_mem_hom ((valid_capsN false 0 (2 * X.half) 0).cast rfl (by
      show 0 + 0 + 2 * (2 * X.half) = 2 * (X.half + X.half)
      omega)))
  evaluation' := PlanarTangleHom.mk Φ (wd (cupsN 0 (2 * X.half)))
    (wd_mem_hom ((valid_cupsN false 0 (2 * X.half) 0).cast (by
      show 0 + 0 + 2 * (2 * X.half) = 2 * (X.half + X.half)
      omega) rfl))
  coevaluation_evaluation' := by
    refine (mk_eq_ofEq (w := capsN (0 + 2 * X.half) (2 * X.half) ++ cupsN 0 (2 * X.half)) ?_ rfl
      (congrArg (2 * ·) (Nat.zero_add _)).symm
      (isotopic_capsN_cupsN_left (2 * X.half) 0 (Nat.zero_add _).le)).trans
        (ofEq_comp_ofEq (q := 2 * X.half) rfl (congrArg (2 * ·) (Nat.zero_add _)).symm).symm
    show shiftL (2 * X.half) (wd (capsN 0 (2 * X.half))) * (1 * wd (cupsN 0 (2 * X.half))) = _
    rw [one_mul, shiftL_wd, map_shift_capsN, ← wd_append, Nat.add_comm 0]
  evaluation_coevaluation' := by
    refine (mk_eq_ofEq (w := capsN 0 (2 * X.half) ++ List.map (Slice.shift (2 * (2 * X.half))) [] ++
      cupsN (2 * X.half) (2 * X.half)) ?_ (congrArg (2 * ·) (Nat.zero_add _)).symm rfl
      (isotopic_zigzag_left rfl le_rfl)).trans
        (ofEq_comp_ofEq (q := 2 * X.half) (congrArg (2 * ·) (Nat.zero_add _)) rfl).symm
    show wd (capsN 0 (2 * X.half)) * (1 * shiftL (2 * X.half) (wd (cupsN 0 (2 * X.half)))) = _
    rw [one_mul, shiftL_wd, map_shift_cupsN, ← wd_append, List.map_nil, List.append_nil,
      Nat.add_zero]

noncomputable instance : LeftRigidCategory (PlanarTangleCat Φ) where
  leftDual X := { leftDual := X, exact := exactPairing X }

/-- Nested cups, the inner ones split off. -/
private theorem cupsN_add (m n : ℕ) :
    (cupsN 0 (m + n) : List (Slice L)) = cupsN m n ++ cupsN 0 m := by
  induction n with
  | zero => simp [cupsN]
  | succ n ih => rw [← Nat.add_assoc, cupsN_succ, ih, cupsN_succ, Nat.zero_add, List.cons_append]

/-- The comparison of the dual of a tensor product with the tensor product of the duals only
renumbers the points. -/
theorem leftDualTensorIso_eq (X Y : PlanarTangleCat Φ) :
    leftDualTensorIso X Y = isoOfEq (Nat.add_comm _ _) := by
  refine Iso.ext_inv (TensorCat.hom_ext_whiskerLeft_comp_evaluation ?_)
  rw [TensorCat.leftDualTensorIso_inv_comp_evaluation]
  simp only [monoidalComp, MonoidalCoherence.refl_iso, Iso.refl_trans, Iso.symm_hom,
    MonoidalCoherence.whiskerRight_iso, MonoidalCoherence.assoc_iso, MonoidalCoherence.assoc'_iso,
    MonoidalCoherence.whiskerLeft_iso, MonoidalCoherence.left_iso, whiskerRightIso_refl,
    Iso.trans_refl, Iso.trans_hom, whiskerLeftIso_hom]
  refine mk_congr ?_
  show 1 * ((1 * shiftL (2 * X.half) 1) * (shiftL (2 * X.half) (wd (cupsN 0 (2 * Y.half))) *
    (shiftL (2 * X.half) 1 * wd (cupsN 0 (2 * X.half))))) =
      shiftL (2 * (X.half + Y.half)) 1 * wd (cupsN 0 (2 * (X.half + Y.half)))
  rw [shiftL_one, shiftL_one, one_mul, one_mul, one_mul, one_mul, one_mul, shiftL_wd,
    map_shift_cupsN, Nat.mul_add, cupsN_add, ← wd_append, Nat.add_zero]

/-- The dual of a renumbering of points is a renumbering. -/
theorem leftAdjointMate_isoOfEq {X Y : PlanarTangleCat Φ} (h : X.half = Y.half) :
    leftAdjointMate (isoOfEq h).hom = (isoOfEq h.symm).hom := by
  obtain ⟨x⟩ := X
  obtain ⟨y⟩ := Y
  obtain rfl : x = y := h
  exact leftAdjointMate_id

/-- A list of slices from `a` to `b` points turned half-way: its upper points are led around the
left and its lower points around the right. -/
def leftTurn (a b : ℕ) (t : List (Slice L)) : List (Slice L) :=
  capsN 0 a ++ t.map (Slice.shift a) ++ cupsN a b

/-- The turned list fits the other way round. -/
theorem valid_leftTurn {a b : ℕ} (ha : Even a) {t : List (Slice L)} (h : Valid false a t b) :
    Valid false b (leftTurn a b t) a := by
  have h₁ : Valid (L := L) false b (capsN 0 a) (a + a + b) :=
    (valid_capsN false 0 a b).cast (by omega) (by omega)
  have h₃ : Valid (L := L) false (a + b + b) (cupsN a b) a :=
    (valid_cupsN false a b 0).cast (by omega) (by omega)
  exact (h₁.append ((valid_shift_even ha h).add_right b)).append h₃

/-- Turning a list half-way respects isotopy. -/
theorem isotopic_leftTurn {a b : ℕ} (ha : Even a) {t t' : List (Slice L)}
    (h : IsotopicB false a b t t') : IsotopicB false b a (leftTurn a b t) (leftTurn a b t') := by
  have h₁ : Valid (L := L) false b (capsN 0 a) (a + a + b) :=
    (valid_capsN false 0 a b).cast (by omega) (by omega)
  have h₃ : Valid (L := L) false (a + b + b) (cupsN a b) a :=
    (valid_cupsN false a b 0).cast (by omega) (by omega)
  exact ((isotopic_add_right (isotopic_map_shift ha h) b).append_left h₁).append_right h₃

/-- The two ways of turning a list half-way undo each other. -/
theorem isotopic_leftTurn_halfTurnWord {a b : ℕ} {t : List (Slice L)} (h : Valid false a t b) :
    IsotopicB false a b (leftTurn b a (halfTurnWord a b t)) t := by
  have hc : Valid (L := L) false a (capsN 0 a) (a + 2 * a) :=
    (valid_capsN false 0 a a).cast (by omega) (by omega)
  have hu : Valid (L := L) false (b + 2 * a) (cupsN b a) b := valid_cupsN false b a 0
  have ht : Valid false a (capsN 0 a ++ t) (b + 2 * a) := hc.append (h.add_right (2 * a))
  have e₁ : leftTurn b a (halfTurnWord a b t) =
      capsN 0 b ++ (capsN 0 a ++ t).map (Slice.shift (2 * b)) ++ cupsN b b ++ cupsN b a := by
    rw [leftTurn, halfTurnWord, ← capsN_zero, ← cupsN_zero, List.map_append, List.map_append,
      map_shift_cupsN, map_shift_map_shift, map_shift_map_shift, Nat.two_mul, List.map_append,
      Nat.add_zero]
    simp only [List.append_assoc]
  have h₁ := (isotopic_zigzag_left ht (by omega : b ≤ b + 2 * a)).append_right hu
  have hr : Valid (L := L) (shade false b) (2 * a) (cupsN 0 a) 0 :=
    (valid_cupsN _ 0 a 0).cast (by omega) rfl
  have h₂ := (isotopic_shift_comm h hr).append_left hc
  rw [map_shift_cupsN, map_shift_cupsN, Nat.add_zero, Nat.add_zero, ← List.append_assoc,
    ← List.append_assoc] at h₂
  have hv := (IsotopicB.valid_iff h₂).1 (ht.append hu)
  have h₃ := isotopic_capsN_cupsN_right (s := false) (a := a) (b := b) a 0 [] t (by
    rwa [Nat.zero_add, List.nil_append])
  rw [Nat.zero_add, List.nil_append, List.nil_append] at h₃
  rw [e₁]
  exact h₁.trans (h₂.trans h₃)

/-- A list of slices turned half-way twice around the left is isotopic to itself. -/
theorem isotopic_leftTurn_leftTurn {a b : ℕ} (ha : Even a) (hb : Even b) {t : List (Slice L)}
    (h : Valid false a t b) : IsotopicB false a b (leftTurn b a (leftTurn a b t)) t := by
  have hH := valid_halfTurnWord h
  have h₁ := isotopic_leftTurn ha (IsotopicB.turn_eq h).symm
  rw [shade_of_even _ hb] at hH
  exact (isotopic_leftTurn hb (h₁.trans (isotopic_leftTurn_halfTurnWord hH))).trans
    (isotopic_leftTurn_halfTurnWord h)

/-- A combination of lists of slices turned half-way around the left. -/
noncomputable def leftTurnL (a b : ℕ) : V L →ₗ[ℂ] V L :=
  (LinearMap.mulRight ℂ (wd (cupsN a b))).comp
    ((LinearMap.mulLeft ℂ (wd (capsN 0 a))).comp (shiftL a))

/-- A turned list of slices, as a combination. -/
theorem leftTurnL_wd (a b : ℕ) (t : List (Slice L)) :
    leftTurnL a b (wd t : V L) = wd (leftTurn a b t) := by
  rw [leftTurnL, leftTurn, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, shiftL_wd, wd_append, wd_append]

/-- A turned combination fits the other way round. -/
theorem leftTurnL_mem_hom {a b : ℕ} (ha : Even a) {x : V L} (hx : x ∈ GJS.Hom a b) :
    leftTurnL a b x ∈ GJS.Hom b a := by
  refine hom_induction (C := fun x => leftTurnL a b x ∈ GJS.Hom b a) hx (fun t ht => ?_) ?_
    (fun x x' hx hx' => ?_) (fun c x hx => ?_)
  · rw [leftTurnL_wd]
    exact wd_mem_hom (valid_leftTurn ha ht)
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hx hx'
  · rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- A combination turned half-way twice differs from itself by a relation. -/
theorem leftTurnL_leftTurnL_sub_mem {a b : ℕ} (ha : Even a) (hb : Even b) {x : V L}
    (hx : x ∈ GJS.Hom a b) : leftTurnL b a (leftTurnL a b x) - x ∈ tangleRelations Φ a b := by
  refine hom_induction (C := fun x => leftTurnL b a (leftTurnL a b x) - x ∈
    tangleRelations Φ a b) hx (fun t ht => ?_) ?_ (fun x x' hx hx' => ?_) (fun c x hx => ?_)
  · rw [leftTurnL_wd, leftTurnL_wd]
    exact sub_mem_tangleRelations (valid_leftTurn hb (valid_leftTurn ha ht))
      (isotopic_leftTurn_leftTurn ha hb ht)
  · rw [map_zero, map_zero, sub_zero]
    exact zero_mem _
  · rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hx hx'
  · rw [map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hx

/-- The dual of a morphism of tangles is the morphism turned half-way. -/
theorem leftAdjointMate_mk {X Y : PlanarTangleCat Φ} {x : V L}
    (hx : x ∈ GJS.Hom (2 * X.half) (2 * Y.half)) :
    leftAdjointMate (X := X) (Y := Y) (PlanarTangleHom.mk Φ x hx) =
      PlanarTangleHom.mk Φ (leftTurnL (2 * X.half) (2 * Y.half) x)
        (leftTurnL_mem_hom (even_two_mul _) hx) := by
  refine mk_congr ?_
  show 1 * (wd (capsN 0 (2 * X.half)) * (shiftL (2 * X.half) x * (1 *
    (shiftL (2 * X.half) (wd (cupsN 0 (2 * Y.half))) * 1)))) =
      wd (capsN 0 (2 * X.half)) * shiftL (2 * X.half) x * wd (cupsN (2 * X.half) (2 * Y.half))
  rw [one_mul, one_mul, mul_one, shiftL_wd, map_shift_cupsN, Nat.add_zero, mul_assoc]

noncomputable instance : PivotalCategory (PlanarTangleCat Φ) where
  pivot X := Iso.refl X
  pivot_naturality {X Y} f := by
    obtain ⟨x, hx, rfl⟩ := f.exists_mk
    refine (Category.comp_id (X := X) (Y := Y) _).trans (.trans ?_
      (Category.id_comp (X := X) (Y := Y) _).symm)
    have h₁ := leftAdjointMate_mk (Φ := Φ) (X := X) (Y := Y) hx
    have h₂ := leftAdjointMate_mk (Φ := Φ) (X := Y) (Y := X) (leftTurnL_mem_hom (even_two_mul _) hx)
    refine .trans (mk_eq_mk.2 ?_) ((congrArg _ h₁).trans h₂).symm
    rw [← neg_sub]
    exact neg_mem (leftTurnL_leftTurnL_sub_mem (even_two_mul _) (even_two_mul _) hx)
  pivot_tensor X Y := by
    rw [leftDualTensorIso_eq, leftDualTensorIso_eq, leftAdjointMate_isoOfEq]
    refine mk_congr ?_
    show 1 = 1 * shiftL (2 * X.half) 1 * (1 * 1)
    rw [shiftL_one, one_mul, one_mul]

end PlanarTangleCat

end SharedLemmasB
