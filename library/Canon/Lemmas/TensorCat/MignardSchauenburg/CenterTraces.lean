/-
Traces, twists and a completeness criterion in the centre of `Vec_G^ω`.
-/
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.MignardSchauenburg.ShiftEntries
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.TensorCat.Modular

/-!
# The numerical data of the centre of `Vec_G^ω` from the matrices at lines

For objects `X`, `Y` of the centre with matrices `M_X g`, `M_Y g` at the line of degree `g`, and
the twist of the inherited pivotal structure:

* `ribbonScalarDim_center`: the dimension is the number of basis vectors;
* `endScalar_sPairing_center`: the entry of the S-matrix is
  `∑ M_X(deg y) i i * M_Y(deg i) y y`;
* `twistScalar_mul_card`: for scalar endomorphisms, the twist times the dimension is
  `∑ M_X(deg i) i i`;
* `bijective_simpleClass_mk`: pairwise non-isomorphic simple objects whose squared dimensions add
  up to the square of the order of `G` exhaust the classes of simple objects.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The twist of the pivotal structure that the centre of `Vec_G^ω` inherits. -/
noncomputable abbrev centerTwist (k : Type u) [Field k] {G : Type v} [Group G]
    (ω : mulCocycles₃ G kˣ) : 𝟭 (DrinfeldCenter (VecG k ω)) ≅ 𝟭 (DrinfeldCenter (VecG k ω)) :=
  pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality

/-- A central object with a basis vector is not zero. -/
theorem center_id_ne_zero {X : DrinfeldCenter (VecG k ω)} (i : centerι X) : 𝟙 X ≠ 0 := by
  intro h
  have h' : mat ((forget (VecG k ω)).map (𝟙 X)) i i =
      mat ((forget (VecG k ω)).map (0 : X ⟶ X)) i i := by rw [h]
  rw [CategoryTheory.Functor.map_id, mat_id, Matrix.one_apply_eq,
    Functor.map_zero, mat_zero] at h'
  exact one_ne_zero h'

/-- The scalar of a multiple of the identity of the unit of the centre. -/
theorem endScalar_smul_id_centerUnit (c : k) :
    endScalar k (c • 𝟙 (𝟙_ (DrinfeldCenter (VecG k ω)))) = c :=
  endScalar_smul_id k
    (center_id_ne_zero (X := 𝟙_ (DrinfeldCenter (VecG k ω))) PUnit.unit) c

/-- The scalar of a trace is the trace of the matrix. -/
theorem endScalar_ribbonTrace_center {X : DrinfeldCenter (VecG k ω)} (f : X ⟶ X) :
    endScalar k (ribbonTrace (centerTwist k ω) f) = (centerMat f).trace := by
  rw [ribbonTrace_pivotalTwist_drinfeldCenter, endScalar_smul_id_centerUnit]

/-- The dimension of a central object is the number of its basis vectors. -/
theorem ribbonScalarDim_center (X : DrinfeldCenter (VecG k ω)) :
    ribbonScalarDim k (centerTwist k ω) X = (Fintype.card (centerι X) : k) := by
  rw [ribbonScalarDim, ribbonDim, endScalar_ribbonTrace_center, centerMat,
    CategoryTheory.Functor.map_id, mat_id, Matrix.trace_one]

/-- The scalar of the pairing of two central objects is the trace of their double braiding. -/
theorem endScalar_sPairing_center (X Y : DrinfeldCenter (VecG k ω)) :
    endScalar k (sPairing (centerTwist k ω) X Y) =
      ∑ i, ∑ y, centerLineMat X (centerDeg Y y) i i * centerLineMat Y (centerDeg X i) y y := by
  rw [sPairing, endScalar_ribbonTrace_center]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun y _ => ?_)
  exact centerMat_doubleBraiding X Y i i y y

open scoped Classical in
/-- The trace of the braiding of a central object with itself. -/
theorem trace_centerMat_braiding (X : DrinfeldCenter (VecG k ω)) :
    (centerMat (β_ X X).hom).trace = ∑ i, centerLineMat X (centerDeg X i) i i := by
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (Fintype.sum_eq_single i fun y hy => ?_).trans ?_
  · exact (centerMat_braiding X X i y i y).trans (if_neg hy)
  · exact (centerMat_braiding X X i i i i).trans (if_pos rfl)

/-- The trace of the matrix of a multiple of the identity. -/
theorem trace_centerMat_smul_id (X : DrinfeldCenter (VecG k ω)) (c : k) :
    (centerMat (c • 𝟙 X)).trace = c * (Fintype.card (centerι X) : k) := by
  rw [centerMat, forget_map_smul, CategoryTheory.Functor.map_id, mat_smul, Matrix.trace_smul,
    mat_id, Matrix.trace_one, smul_eq_mul]

/-- The twist of a central object with scalar endomorphisms, times its dimension. -/
theorem twistScalar_mul_card {X : DrinfeldCenter (VecG k ω)}
    (hX : Function.Bijective (algebraMap k (End X))) :
    twistScalar k (centerTwist k ω) X * (Fintype.card (centerι X) : k) =
      ∑ i, centerLineMat X (centerDeg X i) i i := by
  rw [← trace_centerMat_braiding, ← endScalar_ribbonTrace_center,
    ReshetikhinTuraev.ribbonTrace_braiding_self (centerTwist k ω) (isTwist_pivotalTwist _),
    endScalar_ribbonTrace_center, ← twistScalar_smul_id k (centerTwist k ω) hX]
  exact (trace_centerMat_smul_id X _).symm

/-- The twist of a central object all of whose diagonal entries at the own degree are `c`. -/
theorem twistScalar_eq_of_diag [CharZero k] {X : DrinfeldCenter (VecG k ω)}
    (hX : Function.Bijective (algebraMap k (End X))) (i₀ : centerι X) {c : k}
    (h : ∀ i, centerLineMat X (centerDeg X i) i i = c) :
    twistScalar k (centerTwist k ω) X = c := by
  have : Nonempty (centerι X) := ⟨i₀⟩
  refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := centerι X))) ?_
  rw [twistScalar_mul_card hX, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- A simple central object has a basis vector. -/
theorem nonempty_centerι_of_simple (X : DrinfeldCenter (VecG k ω)) [Simple X] :
    Nonempty (centerι X) := by
  by_contra h
  exact id_nonzero X (DrinfeldCenter.hom_ext (hom_ext fun i _ => (h ⟨i⟩).elim))

section Complete

variable [IsAlgClosed k] [CharZero k] [Finite G]

/-- The sum of the squares of the numbers of basis vectors of the chosen simple objects is the
square of the order of `G`. -/
theorem finsum_card_centerι_sq :
    ∑ᶠ a : SimpleClass (DrinfeldCenter (VecG k ω)), (Fintype.card (centerι a.out) : k) ^ 2 =
      (Nat.card G : k) ^ 2 := by
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [← categoryDim_drinfeldCenter k ω hG, ← premodularDimAux_pivotalTwist_eq_categoryDim]
  exact finsum_congr fun a => by rw [← ribbonScalarDim_center a.out]

omit [IsAlgClosed k] [Finite G] in
/-- Isomorphic central objects have equally many basis vectors. -/
theorem card_centerι_eq_of_iso {X Y : DrinfeldCenter (VecG k ω)} (e : X ≅ Y) :
    Fintype.card (centerι X) = Fintype.card (centerι Y) := by
  refine Nat.cast_injective (R := k) ?_
  rw [← ribbonScalarDim_center, ← ribbonScalarDim_center, ribbonScalarDim_pivotalTwist,
    ribbonScalarDim_pivotalTwist]
  exact PivotalCategoryB.scalarDim_eq_of_iso k e

/-- Pairwise non-isomorphic simple central objects whose squared dimensions add up to the
square of the order of `G` are all the simple objects. -/
theorem bijective_simpleClass_mk {α : Type*} [Fintype α] (f : α → DrinfeldCenter (VecG k ω))
    (hf : ∀ a, Simple (f a)) (hinj : ∀ a b, Nonempty (f a ≅ f b) → a = b)
    (hcard : ∑ a, Fintype.card (centerι (f a)) ^ 2 = Nat.card G ^ 2) :
    Function.Bijective fun a => @SimpleClass.mk _ _ _ (f a) (hf a) := by
  classical
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨-, hfin, -⟩ := isModular_pivotalTwist_drinfeldCenter k ω hG
  let _ : Fintype (SimpleClass (DrinfeldCenter (VecG k ω))) := Fintype.ofFinite _
  let d : SimpleClass (DrinfeldCenter (VecG k ω)) → ℕ :=
    fun c => Fintype.card (centerι c.out) ^ 2
  let g : α → SimpleClass (DrinfeldCenter (VecG k ω)) := fun a =>
    @SimpleClass.mk _ _ _ (f a) (hf a)
  have hg : Function.Injective g := fun a b hab => hinj a b (Quotient.exact hab)
  have hd : ∀ a, d (g a) = Fintype.card (centerι (f a)) ^ 2 := fun a =>
    congrArg (· ^ 2) (card_centerι_eq_of_iso (@SimpleClass.nonempty_out_mk_iso _ _ _ (f a)
      (hf a)).some)
  refine ⟨hg, fun b => ?_⟩
  by_contra hb
  have htot : ∑ c, d c = Nat.card G ^ 2 := by
    refine Nat.cast_injective (R := k) ?_
    rw [Nat.cast_sum, Nat.cast_pow, ← finsum_card_centerι_sq (k := k) (ω := ω),
      finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun c _ => Nat.cast_pow _ _
  have himg : ∑ c ∈ Finset.univ.image g, d c = Nat.card G ^ 2 := by
    rw [Finset.sum_image hg.injOn, ← hcard]
    exact Finset.sum_congr rfl fun a _ => hd a
  have hbimg : b ∉ Finset.univ.image g := fun h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    exact hb ⟨a, ha⟩
  have hlt : ∑ c ∈ Finset.univ.image g, d c < ∑ c, d c :=
    Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ b) hbimg
      (pow_pos (Fintype.card_pos_iff.2 (nonempty_centerι_of_simple b.out)) 2)
      (fun _ _ _ => Nat.zero_le _)
  omega

end Complete

end VecG

end TensorCat
