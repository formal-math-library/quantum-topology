/-
The semi-simplicial resolution of a union of smooth varieties by their intersections.
-/
import Canon.AlgebraicGeometry.Grassmannian.PairVariety.Sanity
import Canon.Lemmas.FurtherTheory.Grassmannian.Jacobian
import Canon.Lemmas.FurtherTheory.Grassmannian.NonsingularUnion
import Canon.Lemmas.FurtherTheory.Grassmannian.RegularMap

/-!
# The resolution of a union of smooth varieties

Let `Z_1, …, Z_m` be smooth closed subvarieties of a Grassmannian all of whose intersections are
smooth, such as the components of a divisor with normal crossings.  The intersections of `p + 1` of
them, over all choices or over those in increasing order, make up the level `p` of a semi-simplicial
smooth projective variety over any variety that contains them.  A label, a point of a projective
space, keeps the intersections in one level apart.

## Main definitions

* `FurtherTheory.coverLevel Z lab C p`: the disjoint union of the intersections of `p + 1` of the
  varieties, over the choices in `C`.
* `FurtherTheory.coverTruncation`: the truncated semi-simplicial variety.

-/

open Module MvPolynomial Module.Grassmannian Set Topology

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

variable {n a b m : ℕ}

/-- A finite union of closed sets is closed. -/
theorem isZariskiClosedPair_iUnion {ι : Type*} [Finite ι]
    {S : ι → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : ∀ i, IsZariskiClosedPair (S i)) : IsZariskiClosedPair (⋃ i, S i) := by
  rw [← biUnion_univ]
  refine finite_univ.induction_on_subset (motive := fun s _ => IsZariskiClosedPair (⋃ i ∈ s, S i))
    univ ?_ fun {i s} _ _ _ h => ?_
  · simpa using PairVarietySanity.isZariskiClosedPair_empty
  · rw [biUnion_insert]
    exact PairVarietySanity.isZariskiClosedPair_union (hS i) h

/-- Finitely many disjoint closed nonsingular varieties have a nonsingular union. -/
theorem isNonsingularPair_iUnion {ι : Type*} [Finite ι]
    {S : ι → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : ∀ i, IsZariskiClosedPair (S i)) (hS' : ∀ i, IsNonsingularPair (S i))
    (hd : Pairwise (Function.onFun Disjoint S)) : IsNonsingularPair (⋃ i, S i) := by
  rw [← biUnion_univ]
  refine finite_univ.induction_on_subset (motive := fun s _ => IsNonsingularPair (⋃ i ∈ s, S i))
    univ ?_ fun {i s} _ _ hi h => ?_
  · rw [biUnion_empty]
    exact fun _ ⟨_, hW, _⟩ => hW.elim
  · rw [biUnion_insert]
    refine isNonsingularPair_union (hS' i) h (hS i) ?_ ?_
    · rw [biUnion_eq_iUnion]
      exact isZariskiClosedPair_iUnion fun j => hS j
    · rw [disjoint_iUnion₂_right]
      exact fun j hj => hd fun hij => hi (hij ▸ hj)

/-- The whole of `ℂ^n`, the only subspace of codimension zero. -/
noncomputable def wholeSpace (n : ℕ) : Grassmannian ℂ (Fin n → ℂ) 0 :=
  (exists_isCoframe_rowForm (f := fun i : Fin 0 => i.elim0) linearIndependent_empty_type).choose

/-- A product of closed sets is closed. -/
theorem isZariskiClosedPair_prod {S : Set (Grassmannian ℂ (Fin n → ℂ) a)}
    {T : Set (Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsZariskiClosedPair (S ×ˢ (univ : Set (Grassmannian ℂ (Fin n → ℂ) 0))))
    (hT : IsZariskiClosedPair (T ×ˢ (univ : Set (Grassmannian ℂ (Fin n → ℂ) 0)))) :
    IsZariskiClosedPair (S ×ˢ T) := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨bind₁ (Sum.elim (fun v => X (Sum.inl v)) fun _ => 1) '' P ∪
    bind₁ (Sum.elim (fun w => X (Sum.inr w)) fun _ => 1) '' Q, fun W φ ψ hφ hψ => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_isCoframe (wholeSpace n)
  have hP' := hP (W.1, wholeSpace n) φ χ hφ hχ
  have hQ' := hQ (W.2, wholeSpace n) ψ χ hψ hχ
  have he : ∀ {c : ℕ} (ξ : Fin c → Dual ℂ (Fin n → ℂ))
      (f : (Fin c → Fin n → ℂ) → (Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ))
      (_ : ∀ v, pairCoord φ ψ (f v) = pluckerCoord ξ v)
      (p : MvPolynomial ((Fin c → Fin n → ℂ) ⊕ (Fin 0 → Fin n → ℂ)) ℂ),
      eval (pairCoord φ ψ) (bind₁ (Sum.elim (fun v => X (f v)) fun _ => 1) p) =
        eval (pairCoord ξ χ) p := fun ξ f hf p => by
    refine (eval₂Hom_bind₁ _ _ _ p).trans ?_
    refine congrArg (fun g => eval g p) (funext fun s => ?_)
    rcases s with s | s
    · simp [pairCoord, ← hf]
    · simp [pairCoord, pluckerCoord]
  simp only [mem_prod, mem_univ, and_true] at hP' hQ'
  rw [mem_prod, hP', hQ']
  simp only [mem_union, or_imp, forall_and, forall_mem_image, he φ Sum.inl fun _ => rfl,
    he ψ Sum.inr fun _ => rfl]

/-- Any number of labels can be found among the hyperplanes of `ℂ^n`. -/
theorem exists_labels (hn : 2 ≤ n) (ι : Type*) [Countable ι] :
    ∃ lab : ι → Grassmannian ℂ (Fin n → ℂ) 1, Function.Injective lab := by
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let row : ι → Fin 1 → Fin n → ℂ := fun i _ j => if j.1 = 0 then 1 else if j.1 = 1 then f i else 0
  have h0 : ∀ i, row i 0 ⟨0, by omega⟩ = 1 := fun i => if_pos rfl
  have h1 : ∀ i, row i 0 ⟨1, by omega⟩ = f i := fun i => by simp [row]
  choose lab hlab using fun i => exists_isCoframe_rowForm (f := row i)
    (linearIndependent_rowForm_iff.2 (linearIndependent_unique_iff.2 fun h => one_ne_zero
      ((h0 i).symm.trans (congrFun h ⟨0, by omega⟩))))
  refine ⟨lab, fun i j hij => hf ?_⟩
  obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul (hlab i) (hij ▸ hlab j)
  rw [homogeneousCoord_rowForm, homogeneousCoord_rowForm] at hc
  have hc0 := congrFun hc ⟨0, by omega⟩
  have hc1 := congrFun hc ⟨1, by omega⟩
  rw [Pi.smul_apply, h0, h0, smul_eq_mul, mul_one] at hc0
  rw [Pi.smul_apply, h1, h1, ← hc0, one_smul] at hc1
  exact_mod_cast hc1.symm

theorem eq_wholeSpace (W : Grassmannian ℂ (Fin n → ℂ) 0) : W = wholeSpace n := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe W
  obtain ⟨ψ, hψ⟩ := exists_isCoframe (wholeSpace n)
  exact PairVarietySanity.eq_of_isCoframe hφ (Subsingleton.elim ψ φ ▸ hψ)

section Cover

variable (Z : Fin m → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0))
  (lab : ∀ p : ℕ, (Fin (p + 1) → Fin m) → Grassmannian ℂ (Fin n → ℂ) 1)
  (C : ∀ p : ℕ, Set (Fin (p + 1) → Fin m))

/-- The common points of the varieties in `Z` at the indices `I`, with the label of `I`. -/
def coverPiece {p : ℕ} (I : Fin (p + 1) → Fin m) :
    Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 1) :=
  {W | ∀ k, (W, wholeSpace n) ∈ Z (I k)} ×ˢ {lab p I}

/-- The disjoint union of the intersections of `p + 1` of the varieties, over the choices in `C`. -/
def coverLevel (p : ℕ) : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 1) :=
  ⋃ I : C p, coverPiece Z lab I.1

variable {Z lab C}

theorem isZariskiClosedPair_coverPiece (hZ : ∀ i, IsZariskiClosedPair (Z i)) {p : ℕ}
    (I : Fin (p + 1) → Fin m) : IsZariskiClosedPair (coverPiece Z lab I) := by
  refine isZariskiClosedPair_prod ?_ ?_
  · convert PairVarietySanity.isZariskiClosedPair_iInter fun k => hZ (I k) using 1
    ext W
    obtain ⟨W, W'⟩ := W
    rw [eq_wholeSpace W']
    simp
  · convert PairVarietySanity.isZariskiClosedPair_singleton (lab p I, wholeSpace n) using 1
    ext W
    obtain ⟨W, W'⟩ := W
    rw [eq_wholeSpace W']
    simp

theorem isNonsingularPair_coverPiece {p : ℕ} {I : Fin (p + 1) → Fin m}
    (hZ : IsNonsingularPair (⋂ k, Z (I k))) : IsNonsingularPair (coverPiece Z lab I) := by
  refine isNonsingularPair_prod ?_ ?_
  · convert hZ using 1
    ext W
    obtain ⟨W, W'⟩ := W
    rw [eq_wholeSpace W']
    simp
  · convert isNonsingularPair_singleton (lab p I, wholeSpace n) using 1
    ext W
    obtain ⟨W, W'⟩ := W
    rw [eq_wholeSpace W']
    simp

/-- The choice of varieties at a point of a level. -/
noncomputable def coverIndex {p : ℕ} (W : coverLevel Z lab C p) : C p :=
  (mem_iUnion.1 W.2).choose

theorem mem_coverPiece_coverIndex {p : ℕ} (W : coverLevel Z lab C p) :
    W.1 ∈ coverPiece Z lab (coverIndex W).1 :=
  (mem_iUnion.1 W.2).choose_spec

theorem coverIndex_eq (hlab : ∀ p, Function.Injective (lab p)) {p : ℕ} {W : coverLevel Z lab C p}
    {I : Fin (p + 1) → Fin m} (h : W.1.2 = lab p I) : (coverIndex W).1 = I :=
  hlab p ((mem_coverPiece_coverIndex W).2.symm.trans h)

/-- The level `p` as a smooth projective variety. -/
noncomputable def coverVariety (hZ : ∀ i, IsZariskiClosedPair (Z i))
    (hZ' : ∀ p, ∀ I ∈ C p, IsNonsingularPair (⋂ k, Z (I k)))
    (hlab : ∀ p, Function.Injective (lab p)) (p : ℕ) : SmoothProjectiveVariety :=
  { dim := n
    codimFst := a
    codimSnd := 1
    points := coverLevel Z lab C p
    isZariskiClosed := isZariskiClosedPair_iUnion fun _ => isZariskiClosedPair_coverPiece hZ _
    isNonsingular := isNonsingularPair_iUnion (fun _ => isZariskiClosedPair_coverPiece hZ _)
      (fun I => isNonsingularPair_coverPiece (hZ' p I.1 I.2)) fun _ _ hIJ =>
        disjoint_left.2 fun _ hI hJ => hIJ (Subtype.ext (hlab p (hI.2.symm.trans hJ.2))) }

/-- Leaving out two indices in either order. -/
theorem succAbove_succAbove_of_le {p : ℕ} {i j : Fin (p + 2)} (hij : i ≤ j) (k : Fin (p + 1)) :
    j.succ.succAbove (i.succAbove k) = i.castSucc.succAbove (j.succAbove k) := by
  have h : i.1 ≤ j.1 := hij
  simp only [Fin.succAbove, Fin.lt_def, Fin.ext_iff]
  split_ifs <;> simp at * <;> omega

variable (hC : ∀ (p : ℕ) (i : Fin (p + 2)), ∀ I ∈ C (p + 1), I ∘ i.succAbove ∈ C p)
include hC

/-- A face forgets one of the varieties. -/
noncomputable def coverFace (p : ℕ) (i : Fin (p + 2)) (W : coverLevel Z lab C (p + 1)) :
    coverLevel Z lab C p :=
  ⟨(W.1.1, lab p ((coverIndex W).1 ∘ i.succAbove)),
    mem_iUnion.2 ⟨⟨_, hC p i _ (coverIndex W).2⟩,
      fun k => (mem_coverPiece_coverIndex W).1 (i.succAbove k), rfl⟩⟩

theorem fst_coverFace (p : ℕ) (i : Fin (p + 2)) (W : coverLevel Z lab C (p + 1)) :
    (coverFace hC p i W).1.1 = W.1.1 :=
  rfl

theorem coverIndex_coverFace (hlab : ∀ p, Function.Injective (lab p)) (p : ℕ) (i : Fin (p + 2))
    (W : coverLevel Z lab C (p + 1)) :
    (coverIndex (coverFace hC p i W)).1 = (coverIndex W).1 ∘ i.succAbove :=
  coverIndex_eq hlab rfl

theorem coverFace_coverFace (hlab : ∀ p, Function.Injective (lab p)) (p : ℕ) (i j : Fin (p + 2))
    (hij : i ≤ j) (W : coverLevel Z lab C (p + 2)) :
    coverFace hC p i (coverFace hC (p + 1) j.succ W) =
      coverFace hC p j (coverFace hC (p + 1) i.castSucc W) := by
  refine Subtype.ext (Prod.ext ?_ (congrArg (lab p) ?_))
  · rw [fst_coverFace, fst_coverFace, fst_coverFace, fst_coverFace]
  rw [coverIndex_coverFace hC hlab, coverIndex_coverFace hC hlab]
  exact funext fun k => congrArg (coverIndex W).1 (succAbove_succAbove_of_le hij k)

omit hC in
theorem isRegularPairMap_inclusion
    {S T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} (h : S ⊆ T) :
    IsRegularPairMap S T (inclusion h) :=
  isRegularPairMap_of_comap _ LinearMap.id (fun _ => (Submodule.comap_id _).symm)
    fun _ => (Submodule.comap_id _).symm

theorem isRegularPairMap_coverFace (hZ : ∀ i, IsZariskiClosedPair (Z i))
    (hlab : ∀ p, Function.Injective (lab p)) (p : ℕ) (i : Fin (p + 2)) :
    IsRegularPairMap (coverLevel Z lab C (p + 1)) (coverLevel Z lab C p) (coverFace hC p i) := by
  refine isRegularPairMap_of_locally fun x => ⟨coverPiece Z lab (coverIndex x).1,
    ⋃ J : {J : C (p + 1) // J ≠ coverIndex x}, coverPiece Z lab J.1.1,
    fun W => ⟨(W.1.1, lab p ((coverIndex x).1 ∘ i.succAbove)),
      mem_iUnion.2 ⟨⟨_, hC p i _ (coverIndex x).2⟩, fun k => W.2.1 (i.succAbove k), rfl⟩⟩,
    isZariskiClosedPair_iUnion fun J => isZariskiClosedPair_coverPiece hZ J.1.1, fun hx => ?_,
    fun W hW => ?_, ?_, fun y hy _ => ?_⟩
  · obtain ⟨J, hJ⟩ := mem_iUnion.1 hx
    exact J.2 (Subtype.ext (coverIndex_eq hlab hJ.2).symm)
  · obtain ⟨J, hJ⟩ := mem_iUnion.1 hW
    by_cases h : J = coverIndex x
    · exact Or.inl (h ▸ hJ)
    · exact Or.inr (mem_iUnion.2 ⟨⟨J, h⟩, hJ⟩)
  · exact isRegularPairMap_pair (isRegularPairMap_inclusion (subset_univ _))
      (PairVarietySanity.isRegularPairMap_const _ univ
        ⟨(wholeSpace n, lab p ((coverIndex x).1 ∘ i.succAbove)), mem_univ _⟩)
      (fun _ => rfl) fun _ => rfl
  · refine Subtype.ext (Prod.ext rfl (congrArg (fun I => lab p (I ∘ i.succAbove)) ?_))
    exact coverIndex_eq hlab hy.2

omit hC

/-- The map of a level to a variety that contains the given ones forgets the label. -/
noncomputable def coverBase {T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)}
    (hT : ∀ i, Z i ⊆ T) (p : ℕ) (W : coverLevel Z lab C p) : T :=
  ⟨(W.1.1, wholeSpace n), hT _ ((mem_coverPiece_coverIndex W).1 0)⟩

theorem isRegularPairMap_coverBase
    {T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)} (hT : ∀ i, Z i ⊆ T)
    (p : ℕ) : IsRegularPairMap (coverLevel Z lab C p) T (coverBase hT p) :=
  isRegularPairMap_pair (isRegularPairMap_inclusion (subset_univ _))
    (PairVarietySanity.isRegularPairMap_const _ univ ⟨(wholeSpace n, wholeSpace n), mem_univ _⟩)
    (fun _ => rfl) fun _ => rfl

/-- The level `0` covers the union. -/
theorem exists_coverBase_eq
    {T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)} (hT : ∀ i, Z i ⊆ T)
    {y : T} {i : Fin m} (hi : (fun _ => i) ∈ C 0) (hy : y.1 ∈ Z i) :
    ∃ W : coverLevel Z lab C 0, coverBase hT 0 W = y := by
  have hy' : y.1 = (y.1.1, wholeSpace n) := Prod.ext rfl (eq_wholeSpace _)
  exact ⟨⟨(y.1.1, lab 0 fun _ => i), mem_iUnion.2 ⟨⟨_, hi⟩, fun _ => by rwa [hy'] at hy, rfl⟩⟩,
    Subtype.ext hy'.symm⟩

/-- The faces of a point that comes from different varieties are apart. -/
theorem coverFace_ne (hC : ∀ (p : ℕ) (i : Fin (p + 2)), ∀ I ∈ C (p + 1), I ∘ i.succAbove ∈ C p)
    (hlab : ∀ p, Function.Injective (lab p)) (p : ℕ) {i j : Fin (p + 2)} (hij : i ≠ j)
    {W : coverLevel Z lab C (p + 1)} (hW : Function.Injective (coverIndex W).1) :
    coverFace hC p i W ≠ coverFace hC p j W := fun h => by
  have h' := congrArg (fun W => (coverIndex W).1) h
  simp only [coverIndex_coverFace hC hlab] at h'
  exact hij (Fin.succAbove_left_injective (funext fun k => hW (congrFun h' k)))

/-- **The resolution of a union of smooth varieties by their intersections.** -/
noncomputable def coverTruncation (hZ : ∀ i, IsZariskiClosedPair (Z i))
    (hZ' : ∀ p, ∀ I ∈ C p, IsNonsingularPair (⋂ k, Z (I k)))
    (hC : ∀ (p : ℕ) (i : Fin (p + 2)), ∀ I ∈ C (p + 1), I ∘ i.succAbove ∈ C p)
    (hlab : ∀ p, Function.Injective (lab p))
    {T : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)}
    (hT : ∀ i, Z i ⊆ T) (r : ℕ) : SmoothTruncation T r where
  obj p := coverVariety hZ hZ' hlab p
  face p _ i := coverFace hC p i
  isRegular_face p _ i := isRegularPairMap_coverFace hC hZ hlab p i
  continuous_face p _ i := continuous_of_isRegularPairMap
    (isRegularPairMap_coverFace hC hZ hlab p i)
  face_face p _ i j hij W := coverFace_coverFace hC hlab p i j hij W
  toBase p := coverBase hT p
  isRegular_toBase p := isRegularPairMap_coverBase hT p
  continuous_toBase p := continuous_of_isRegularPairMap (isRegularPairMap_coverBase hT p)
  toBase_face _ _ _ _ := rfl

/-- The points of a level are those of the intersections of `p + 1` of the varieties. -/
noncomputable def coverEquiv (hlab : ∀ p, Function.Injective (lab p)) (p : ℕ) :
    coverLevel Z lab C p ≃ Σ I : C p, ↥(⋂ k, Z (I.1 k)) where
  toFun W := ⟨coverIndex W, (W.1.1, wholeSpace n), mem_iInter.2 (mem_coverPiece_coverIndex W).1⟩
  invFun x := ⟨(x.2.1.1, lab p x.1), mem_iUnion.2 ⟨x.1, fun k => by
    have h := mem_iInter.1 x.2.2 k
    rwa [← eq_wholeSpace x.2.1.2], rfl⟩⟩
  left_inv W := Subtype.ext (Prod.ext rfl (mem_coverPiece_coverIndex W).2.symm)
  right_inv x := by
    obtain ⟨I, ⟨W, W'⟩, hW⟩ := x
    obtain rfl := eq_wholeSpace W'
    have key : ∀ (J : C p) (hJ : (W, wholeSpace n) ∈ ⋂ k, Z (J.1 k)), J = I →
        (⟨J, _, hJ⟩ : Σ I : C p, ↥(⋂ k, Z (I.1 k))) = ⟨I, _, hW⟩ := by
      rintro _ _ rfl
      rfl
    exact key _ _ (Subtype.ext (coverIndex_eq hlab rfl))

end Cover

end FurtherTheory
