/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.AdaptedBases
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FrameBasic
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleRange

/-!
# Good chains and framed chains are constructible

A member of the periodic chain of a tuple is the column space of a power of the matrix of `x`
times a component of the coordinates of the tuple.  So inclusions of members, their dimensions and
the existence of adapted families with affine conditions are constructible, and the families are
rational on pieces.  The chain of a frame has the least dimensions, as its index is small against
the window, so the chains with a frame of a given pair have rational frames on pieces.

## Main definitions

* `SkeinStructure.PlaneCurve.chainMatrix`: a member of the periodic chain, by columns.

## Main results

* `SkeinStructure.PlaneCurve.isConstructible_goodChains`.
* `SkeinStructure.PlaneCurve.exists_rational_frame_pieces`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {L n D : ℕ} {σ : Type}

/-- Finitely many conditions that are constructible on a set define a constructible set. -/
theorem isConstructible_sep_forall {ι : Type*} [Fintype ι] {Y : Set (σ → ℝ)}
    (hY : IsConstructible Y) {P : ι → (σ → ℝ) → Prop}
    (h : ∀ i, IsConstructible {x ∈ Y | P i x}) : IsConstructible {x ∈ Y | ∀ i, P i x} := by
  convert hY.diff
    (IsConstructible.iUnion_finset Finset.univ fun i _ => hY.diff (h i)) using 1
  ext x
  simp +contextual

/-- A linear map applied to affine conditions gives affine conditions. -/
theorem isAffineOn_linearMap {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {X : Set (σ → ℝ)} (T : (ι → ℂ) →ₗ[ℂ] ι → ℂ) {v : (σ → ℝ) → (κ → ℂ) → ι → ℂ}
    (hv : ∀ q, IsAffineOn (fun x g => v x g q) X) (q : ι) :
    IsAffineOn (fun x g => T (v x g) q) X := by
  have h : (fun x g => T (v x g) q) =
      fun x g => ∑ k, LinearMap.toMatrix' T q k * v x g k := by
    funext x g
    rw [← LinearMap.toMatrix'_mulVec]
    rfl
  rw [h]
  exact IsAffineOn.sum _ fun k _ => (hv k).rational_mul (IsRationalOn.const _ X)

/-- The member at `u` of the periodic chain in the coordinates of a tuple, by columns. -/
def chainMatrix (L n D : ℕ) (u : ℕ)
    (x : (Fin D × Fin L × Fin n) × (Fin D × Fin L × Fin n) × Bool → ℝ) :
    Matrix (Fin L × Fin n) (Fin L × Fin n) ℂ :=
  if h : 0 < D then
    LinearMap.toMatrix' (mulX L n ^ (u / D)) * componentMatrix ⟨u % D, Nat.mod_lt u h⟩ x
  else 0

/-- The entries of a member by columns are rational. -/
theorem isRationalOn_chainMatrix (u : ℕ)
    (X : Set ((Fin D × Fin L × Fin n) × (Fin D × Fin L × Fin n) × Bool → ℝ))
    (i k : Fin L × Fin n) : IsRationalOn (fun x => chainMatrix L n D u x i k) X := by
  by_cases h : 0 < D
  · simp only [chainMatrix, dif_pos h, Matrix.mul_apply]
    exact IsRationalOn.sum _ fun j _ =>
      (IsRationalOn.const _ X).mul (isRationalOn_componentMatrix _ j k)
  · simp only [chainMatrix, dif_neg h]
    exact IsRationalOn.const 0 X

/-- The column space of a member is the member of the periodic chain. -/
theorem range_chainMatrix (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) (u : ℕ) :
    (chainMatrix L n D u (subspaceCoord (tupleSubspace F))).mulVecLin.range =
      periodic L n D F u := by
  unfold chainMatrix periodic
  split_ifs with h
  · rw [componentMatrix_subspaceCoord, Matrix.mulVecLin_mul, LinearMap.range_comp]
    congr 1
    · exact Matrix.toLin'_toMatrix' _
    · refine le_antisymm ?_ fun v hv =>
        ⟨v, (toMatrix_subspaceCoord_mulVec_eq_self_iff _ v).2 hv⟩
      rintro _ ⟨w, rfl⟩
      exact toMatrix_subspaceCoord_mulVec_mem _ w
  · simp

/-- The rank of a member by columns is its dimension. -/
theorem finrank_range_chainMatrix (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) (u : ℕ) :
    finrank ℂ (chainMatrix L n D u (subspaceCoord (tupleSubspace F))).mulVecLin.range =
      finrank ℂ (periodic L n D F u) := by
  rw [range_chainMatrix]

/-- The column space of an image of a member. -/
theorem range_toMatrix'_mul_chainMatrix (T : End ℂ (Fin L × Fin n → ℂ))
    (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) (u : ℕ) :
    (LinearMap.toMatrix' T *
        chainMatrix L n D u (subspaceCoord (tupleSubspace F))).mulVecLin.range =
      (periodic L n D F u).map T := by
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp, range_chainMatrix]
  congr 1
  exact Matrix.toLin'_toMatrix' _

/-- A coordinate functional vanishes on a component exactly when its row does. -/
theorem forall_mem_apply_eq_zero_iff (F : Fin D → Submodule ℂ (Fin L × Fin n → ℂ)) (u : Fin D)
    (q : Fin L × Fin n) :
    (∀ v ∈ F u, v q = 0) ↔
      ∀ k, componentMatrix u (subspaceCoord (tupleSubspace F)) q k = 0 := by
  simp only [componentMatrix_subspaceCoord]
  refine ⟨fun h k => ?_, fun h v hv => ?_⟩
  · simpa using h _ (toMatrix_subspaceCoord_mulVec_mem (F u) (Pi.single k 1))
  · rw [← (toMatrix_subspaceCoord_mulVec_eq_self_iff (F u) v).2 hv]
    refine Finset.sum_eq_zero fun k _ => ?_
    show toMatrix (subspaceCoord (F u)) q k * v k = 0
    exact mul_eq_zero_of_left (h k) _

variable (f : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram) (D J l : ℕ)

/-- A family read off the unknowns. -/
abbrev familyOf (g : μ.cells × ChainWindow f l → ℂ) (p : μ.cells) : ChainWindow f l → ℂ :=
  fun q => g (p, q)

/-- The vector which a good chain asks of an adapted family. -/
def goodRelation (p : μ.cells) (g : μ.cells × ChainWindow f l → ℂ) : ChainWindow f l → ℂ :=
  let L := chainBound f.natDegree l
  (mulX L f.natDegree * mulY f L f.natDegree) (familyOf f μ l g p) -
    (mulX L f.natDegree ^ ((cellResidue D J p.1 + J) / D)) (goodNext μ (familyOf f μ l g) p)

/-- The values which a good chain asks of an adapted family. -/
def goodValue (s : μ.cells × ChainWindow f l) (g : μ.cells × ChainWindow f l → ℂ) : ℂ :=
  if cellResidue D J s.1.1 = 0 ∧ (s.2.1 : ℕ) + 1 = f.natDegree ∧ (s.2.2 : ℕ) + 1 = f.natDegree then
    g s - diagValue s.1.1
  else 0

/-- The coordinates of the tuples of the index `l` whose members decrease. -/
def indexSet : Set ((Fin D × ChainWindow f l) × (Fin D × ChainWindow f l) × Bool → ℝ) :=
  let L := chainBound f.natDegree l
  {x ∈ range fun F : Fin D → Submodule ℂ (ChainWindow f l → ℂ) =>
      subspaceCoord (tupleSubspace F) |
    (∀ u : Fin D, (chainMatrix L f.natDegree D ((u : ℕ) + 1) x).mulVecLin.range ≤
      (chainMatrix L f.natDegree D u x).mulVecLin.range) ∧
    ((chainMatrix L f.natDegree D 0 x).rank : ℤ) + l + (f.natDegree.choose 2 : ℕ) +
      cellShift μ D J = L * f.natDegree}

/-- The tuples of a given index form a constructible set. -/
theorem isConstructible_indexSet : IsConstructible (indexSet f μ D J l) := by
  set Y := range fun F : Fin D → Submodule ℂ (ChainWindow f l → ℂ) =>
    subspaceCoord (tupleSubspace F)
  have hY : IsConstructible Y := isConstructible_range_tupleSubspace
  have hM : ∀ (u : ℕ) i k,
      IsRationalOn (fun x => chainMatrix (chainBound f.natDegree l) f.natDegree D u x i k) Y :=
    fun u i k => isRationalOn_chainMatrix u Y i k
  have h1 := isConstructible_sep_forall hY fun u : Fin D =>
    isConstructible_setOf_range_le hY (hM ((u : ℕ) + 1)) (hM u)
  have h2 := isConstructible_setOf_ranks hY
    (M := fun _ : Unit => chainMatrix (chainBound f.natDegree l) f.natDegree D 0) (fun _ => hM 0)
    fun ρ => (ρ () : ℤ) + l + (f.natDegree.choose 2 : ℕ) + cellShift μ D J =
      chainBound f.natDegree l * f.natDegree
  convert h1.inter h2 using 1
  ext x
  exact ⟨fun ⟨hx, ha, hb⟩ => ⟨⟨hx, ha⟩, hx, hb⟩, fun ⟨⟨hx, ha⟩, _, hb⟩ => ⟨hx, ha, hb⟩⟩

/-- The coordinates of the tuples that satisfy the conditions of a good chain without a family. -/
def chainSet : Set ((Fin D × ChainWindow f l) × (Fin D × ChainWindow f l) × Bool → ℝ) :=
  let L := chainBound f.natDegree l
  {x ∈ indexSet f μ D J l |
    (∀ u : Fin D, (LinearMap.toMatrix' (mulX L f.natDegree * mulY f L f.natDegree) *
        chainMatrix L f.natDegree D u x).mulVecLin.range ≤
      (chainMatrix L f.natDegree D ((u : ℕ) + J) x).mulVecLin.range) ∧
    ∀ (u : Fin D) (q : ChainWindow f l) (k : ChainWindow f l), (q.2 : ℕ) + 1 = f.natDegree ∧
      (q.1 : ℕ) + 1 < f.natDegree + (if (u : ℕ) = 0 then 0 else 1) → componentMatrix u x q k = 0}

/-- The conditions without a family are constructible. -/
theorem isConstructible_chainSet : IsConstructible (chainSet f μ D J l) := by
  set Y := indexSet f μ D J l
  have hY : IsConstructible Y := isConstructible_indexSet f μ D J l
  set L := chainBound f.natDegree l
  have hM : ∀ (u : ℕ) i k, IsRationalOn (fun x => chainMatrix L f.natDegree D u x i k) Y :=
    fun u i k => isRationalOn_chainMatrix u Y i k
  have h1 := isConstructible_sep_forall hY fun u : Fin D =>
    isConstructible_setOf_range_le hY
      (A := fun x => LinearMap.toMatrix' (mulX L f.natDegree * mulY f L f.natDegree) *
        chainMatrix L f.natDegree D u x)
      (fun i k => by
        simp only [Matrix.mul_apply]
        exact IsRationalOn.sum _ fun j _ => (IsRationalOn.const _ Y).mul (hM u j k))
      (hM ((u : ℕ) + J))
  have h2 := isConstructible_sep_forall hY fun u : Fin D =>
    isConstructible_sep_forall hY fun q : ChainWindow f l =>
      isConstructible_sep_forall hY fun k : ChainWindow f l =>
        show IsConstructible {x ∈ Y | (q.2 : ℕ) + 1 = f.natDegree ∧
            (q.1 : ℕ) + 1 < f.natDegree + (if (u : ℕ) = 0 then 0 else 1) →
              componentMatrix u x q k = 0} by
          by_cases hc : (q.2 : ℕ) + 1 = f.natDegree ∧
              (q.1 : ℕ) + 1 < f.natDegree + (if (u : ℕ) = 0 then 0 else 1)
          · convert (isRationalOn_componentMatrix u q k).isConstructible_zeros hY using 1
            ext x
            simp [hc]
          · simpa [hc] using hY
  convert h1.inter h2 using 1
  ext x
  exact ⟨fun ⟨hx, ha, hb⟩ => ⟨⟨hx, ha⟩, hx, hb⟩, fun ⟨⟨hx, ha⟩, _, hb⟩ => ⟨hx, ha, hb⟩⟩

/-- The next vectors of a family are affine in the unknowns. -/
theorem isAffineOn_goodNext (X : Set (σ → ℝ)) (p : μ.cells) (q : ChainWindow f l) :
    IsAffineOn (fun _ g => goodNext μ (familyOf f μ l g) p q) X := by
  unfold goodNext
  split_ifs with h
  · exact isAffineOn_unknown _ X
  · exact (IsRationalOn.const 0 X).isAffineOn

/-- The adapted families of good chains. -/
theorem isAdapted_goodChain_iff (F : Fin D → Submodule ℂ (ChainWindow f l → ℂ))
    (g : μ.cells × ChainWindow f l → ℂ) :
    IsAdapted (fun u => chainMatrix (chainBound f.natDegree l) f.natDegree D u
        (subspaceCoord (tupleSubspace F)))
        D (fun p : μ.cells => cellResidue D J p.1) (goodRelation f μ D J l)
        (fun p => cellResidue D J p.1 + J + 1) (goodValue f μ D J l) g ↔
      let L := chainBound f.natDegree l
      let E := periodic L f.natDegree D F
      let b := familyOf f μ l g
      (∀ p : μ.cells, b p ∈ E (cellResidue D J p.1)) ∧
      (∀ u < D, E u =
        Submodule.span ℂ (b '' {p | cellResidue D J p.1 = u}) ⊔ E (u + 1) ∧
          finrank ℂ (E u) = finrank ℂ (E (u + 1)) +
            (μ.cells.filter fun p => cellResidue D J p = u).card) ∧
      (∀ p : μ.cells, (mulX L f.natDegree * mulY f L f.natDegree) (b p) -
          (mulX L f.natDegree ^ ((cellResidue D J p.1 + J) / D)) (goodNext μ b p) ∈
        E (cellResidue D J p.1 + J + 1)) ∧
      ∀ p : μ.cells, cellResidue D J p.1 = 0 → ∀ q : ChainWindow f l,
        (q.1 : ℕ) + 1 = f.natDegree → (q.2 : ℕ) + 1 = f.natDegree → b p q = diagValue p.1 := by
  have hcard : ∀ u, ((Finset.univ : Finset μ.cells).filter fun p => cellResidue D J p.1 = u).card =
      (μ.cells.filter fun p => cellResidue D J p = u).card := fun u => by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext p
    simp [and_comm]
  unfold IsAdapted
  simp only [finrank_range_chainMatrix, range_chainMatrix, hcard]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  simp only [goodValue, ite_eq_right_iff, sub_eq_zero, and_imp]
  exact ⟨fun h p hp q hq hq' => h (p, q) hp hq hq', fun h s hp hq hq' => h s.1 hp s.2 hq hq'⟩

/-- **The good chains form a constructible set.** -/
theorem isConstructible_goodChains : IsConstructible (subspaceCoord '' goodChains f μ D J l) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rcases (subspaceCoord '' goodChains f μ 0 J l).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact isConstructible_empty
    · have : Subsingleton ((Fin 0 × ChainWindow f l) × (Fin 0 × ChainWindow f l) × Bool → ℝ) :=
        ⟨fun a b => funext fun t => t.1.1.elim0⟩
      rw [show subspaceCoord '' goodChains f μ 0 J l = univ from
        eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx]
      exact isConstructible_univ
  have h := isConstructible_setOf_exists_adapted (isConstructible_chainSet f μ D J l)
    (fun u i k => isRationalOn_chainMatrix u _ i k)
    (N := chainMatrix (chainBound f.natDegree l) f.natDegree D)
    (r := fun p : μ.cells => cellResidue D J p.1) (fun p => cellResidue_lt hD p.1)
    (fun x hx u hu => hx.1.2.1 ⟨u, hu⟩) (w := fun p _ => goodRelation f μ D J l p)
    (t := fun p => cellResidue D J p.1 + J + 1) (φ := fun s _ => goodValue f μ D J l s)
    (fun p q => by
      simp only [goodRelation, Pi.sub_apply]
      exact (isAffineOn_linearMap _ (fun q => isAffineOn_unknown (p, q) _) q).sub
        (isAffineOn_linearMap _ (isAffineOn_goodNext f μ l _ p) q))
    fun s => by
      unfold goodValue
      split_ifs
      · exact (isAffineOn_unknown s _).sub (IsRationalOn.const _ _).isAffineOn
      · exact (IsRationalOn.const 0 _).isAffineOn
  convert h using 1
  ext x
  constructor
  · rintro ⟨_, ⟨F, rfl, h1, h2, h3, h4, b, hb⟩, rfl⟩
    refine ⟨⟨⟨⟨F, rfl⟩, fun u => ?_, ?_⟩, fun u => ?_, fun u q k hq => ?_⟩,
      fun s => b s.1 s.2, (isAdapted_goodChain_iff f μ D J l F _).2 hb⟩
    · rw [range_chainMatrix, range_chainMatrix]
      exact h1 u u.2
    · rw [Matrix.rank, finrank_range_chainMatrix]
      exact h4
    · rw [range_toMatrix'_mul_chainMatrix, range_chainMatrix]
      exact h2 u u.2
    · exact (forall_mem_apply_eq_zero_iff F u q).1 (fun v hv => h3 u v hv q hq.1 hq.2) k
  · rintro ⟨⟨⟨⟨F, rfl⟩, h1, h4⟩, h2, h3⟩, g, hg⟩
    refine ⟨_, ⟨F, rfl, fun u hu => ?_, fun u hu => ?_, fun u v hv q hq hq' => ?_, ?_, _,
      (isAdapted_goodChain_iff f μ D J l F g).1 hg⟩, rfl⟩
    · have := h1 ⟨u, hu⟩
      rwa [range_chainMatrix, range_chainMatrix] at this
    · have := h2 ⟨u, hu⟩
      rwa [range_toMatrix'_mul_chainMatrix, range_chainMatrix] at this
    · exact (forall_mem_apply_eq_zero_iff F u q).2 (fun k => h3 u q k ⟨hq, hq'⟩) v hv
    · rw [Matrix.rank, finrank_range_chainMatrix] at h4
      exact h4

/-- The chain of a family with positions below the period is periodic. -/
theorem periodic_frameSpan (hD : 0 < D) (b : μ.cells → ChainWindow f l → ℂ) (u : ℕ) :
    periodic (chainBound f.natDegree l) f.natDegree D
        (fun v => frameSpan f μ D J l b ((v : ℕ) : ℤ)) u = frameSpan f μ D J l b u :=
  periodic_chainSpan hD (fun p => (cellResidue_bounds hD p).2) u

variable {f μ D J l}

/-- A frame is adapted to its chain. -/
theorem IsFrame.frameSpan_eq_sup {b : μ.cells → ChainWindow f l → ℂ} (hb : IsFrame f μ D J l b)
    (hμ : μ.cells.card = f.natDegree) (hD : 0 < D) (hJ : J ≤ D) {u : ℕ} (hu : u < D) :
    frameSpan f μ D J l b u =
        Submodule.span ℂ (b '' {p | cellResidue D J p.1 = u}) ⊔
          frameSpan f μ D J l b ((u + 1 : ℕ) : ℤ) ∧
      finrank ℂ (frameSpan f μ D J l b u) =
        finrank ℂ (frameSpan f μ D J l b ((u + 1 : ℕ) : ℤ)) +
          ((Finset.univ : Finset μ.cells).filter fun p => cellResidue D J p.1 = u).card := by
  classical
  have hr : ∀ p : μ.cells, _ := fun p => cellResidue_bounds (J := J) hD p
  have hu0 : (u : ℤ) ≤ D := by exact_mod_cast hu.le
  have hu1 : ((u + 1 : ℕ) : ℤ) ≤ D := by exact_mod_cast hu
  unfold frameSpan
  constructor
  · rw [chainSpan_eq_span_sup (fun p => (hr p).1) hu0,
      chainSpan_eq_span_sup (fun p => (hr p).1) hu1, ← sup_assoc, ← Submodule.span_union,
      ← Set.image_union]
    congr 3
    ext p
    simp only [Set.mem_ofPred_eq, mem_union, Nat.cast_le, Nat.succ_le_iff]
    omega
  · have hker := ker_pow_le_of_index (q := 1) (i := 1) hD hJ hμ hr (by omega) hb.index
    rw [pow_one, Nat.cast_one, one_mul] at hker
    have hcard := fun v => finrank_chainSpan_eq_add_card (chainBound_pos f.natDegree l)
      ((Fintype.card_coe μ.cells).trans hμ) hr hker (u := v)
    rw [hcard _ hu0, hcard _ hu1, add_assoc, add_right_inj,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h h' => by omega),
      ← Finset.filter_or]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_le]
    omega

variable (f μ D J l) (a : End ℂ (μ.cells → ℂ)) (η : Dual ℂ (μ.cells → ℂ))

/-- The two relations asked of a frame of the pair `(a, η)`. -/
def frameRelation : μ.cells ⊕ μ.cells → (μ.cells × ChainWindow f l → ℂ) → ChainWindow f l → ℂ :=
  let L := chainBound f.natDegree l
  Sum.elim (fun p g => mulX L f.natDegree (mulY f L f.natDegree (familyOf f μ l g p))) fun p g =>
    mulX L f.natDegree (mulY f L f.natDegree (familyOf f μ l g p)) -
      (mulX L f.natDegree ^ ((cellResidue D J p.1 + J) / D))
        (Fintype.linearCombination ℂ (familyOf f μ l g) (a (Pi.single p 1)))

/-- The members in which the relations of a frame lie. -/
def frameIndex : μ.cells ⊕ μ.cells → ℕ :=
  Sum.elim (fun p => cellResidue D J p.1 + J) fun p => cellResidue D J p.1 + J + 1

open scoped Classical in
/-- The values asked of a frame of the pair `(a, η)`. -/
def frameValue : (μ.cells × ChainWindow f l) ⊕ (μ.cells × ChainWindow f l) →
    (μ.cells × ChainWindow f l → ℂ) → ℂ :=
  Sum.elim
    (fun s g => if (s.2.2 : ℕ) + 1 = f.natDegree ∧
      (s.2.1 : ℕ) + 1 < f.natDegree + (if cellResidue D J s.1.1 = 0 then 0 else 1) then g s else 0)
    fun s g => if (s.2.1 : ℕ) + 1 = f.natDegree ∧ (s.2.2 : ℕ) + 1 = f.natDegree then
      (if cellResidue D J s.1.1 = 0 then g s else 0) - η (Pi.single s.1 1)
    else 0

/-- The coordinates of the frames of a pair are the adapted families. -/
theorem isAdapted_frame_iff (hμ : μ.cells.card = f.natDegree) (hD : 0 < D) (hJ : J ≤ D)
    (ha : ∀ r, (gradePiece (frameDegree μ D J) r).map a ≤
      gradePiece (frameDegree μ D J) (r + J))
    (x : (Fin D × ChainWindow f l) × (Fin D × ChainWindow f l) × Bool → ℝ)
    (g : μ.cells × ChainWindow f l → ℂ) :
    (x ∈ indexSet f μ D J l ∧ IsAdapted
        (fun u => chainMatrix (chainBound f.natDegree l) f.natDegree D u x) D
        (fun p : μ.cells => cellResidue D J p.1) (frameRelation f μ D J l a)
        (frameIndex μ D J) (frameValue f μ D J l η) g) ↔
      IsFrame f μ D J l (familyOf f μ l g) ∧ IsFramePair f μ D J l (familyOf f μ l g) a η ∧
        x = subspaceCoord (frameChain f μ D J l (familyOf f μ l g)) := by
  set b := familyOf f μ l g
  constructor
  · rintro ⟨⟨⟨F, rfl⟩, -, h4⟩, hmem, hstep, hw, hφ⟩
    rw [Matrix.rank, finrank_range_chainMatrix] at h4
    simp only [range_chainMatrix] at hw
    have hstep' : ∀ u < D, periodic (chainBound f.natDegree l) f.natDegree D F u =
        Submodule.span ℂ (b '' {p | cellResidue D J p.1 = u}) ⊔
          periodic (chainBound f.natDegree l) f.natDegree D F (u + 1) := fun u hu => by
      have h := (hstep u hu).1
      simp only [range_chainMatrix] at h
      exact h
    have hEeq := eq_chainSpan_of_periodic (β := b) (s := fun p : μ.cells => cellResidue D J p.1)
      (fun p => cellResidue_lt hD p.1)
      (by simp [periodic, hD, Module.End.one_eq_id]) hstep'
    have hF : F = fun v : Fin D => frameSpan f μ D J l b ((v : ℕ) : ℤ) := funext fun v => by
      have h := hEeq v v.2.le
      simp only [periodic, dif_pos hD, Nat.div_eq_of_lt v.2, pow_zero, Module.End.one_eq_id,
        Submodule.map_id] at h
      rw [frameSpan, ← h]
      exact congrArg F (Fin.ext (Nat.mod_eq_of_lt v.2).symm)
    have hE : ∀ u : ℕ, periodic (chainBound f.natDegree l) f.natDegree D F u =
        frameSpan f μ D J l b u := fun u => by
      rw [hF]
      exact periodic_frameSpan f μ D J l hD b u
    refine ⟨⟨fun p => ?_, fun p q hq hq' => ?_, ?_⟩, ⟨ha, fun p => ?_, fun p q hq hq' => ?_⟩, ?_⟩
    · rw [← hE]
      exact hw (Sum.inl p)
    · simpa [frameValue, hq, hq'] using hφ (Sum.inl (p, q))
    · rw [hE 0] at h4
      simpa using h4
    · rw [← hE]
      exact hw (Sum.inr p)
    · have h := hφ (Sum.inr (p, q))
      simp only [frameValue, Sum.elim_inr, hq, hq', and_self, if_true] at h
      exact (sub_eq_zero.1 h).symm
    · rw [frameChain, hF]
  · rintro ⟨hb, hpair, rfl⟩
    have hE : ∀ u : ℕ, (chainMatrix (chainBound f.natDegree l) f.natDegree D u
        (subspaceCoord (frameChain f μ D J l b))).mulVecLin.range = frameSpan f μ D J l b u :=
      fun u => by
        rw [frameChain, range_chainMatrix]
        exact periodic_frameSpan f μ D J l hD b u
    have hfin : ∀ u : ℕ, finrank ℂ (chainMatrix (chainBound f.natDegree l) f.natDegree D u
        (subspaceCoord (frameChain f μ D J l b))).mulVecLin.range =
          finrank ℂ (frameSpan f μ D J l b u) := fun u => by rw [hE]
    refine ⟨⟨⟨_, rfl⟩, fun u => ?_, ?_⟩, fun p => ?_, fun u hu => ?_, fun p => ?_, fun s => ?_⟩
    · rw [hE, hE]
      exact chainSpan_anti (by push_cast; omega)
    · rw [Matrix.rank, hfin]
      simpa using hb.index
    · simp only [hE]
      exact mem_chainSpan p le_rfl
    · simp only [hfin]
      rw [hE, hE]
      exact hb.frameSpan_eq_sup hμ hD hJ hu
    · simp only [hE]
      rcases p with p | p
      · exact hb.map_mem p
      · exact hpair.sub_mem p
    · rcases s with ⟨p, q⟩ | ⟨p, q⟩ <;> simp only [frameValue, Sum.elim_inl, Sum.elim_inr]
      · exact ite_eq_right_iff.2 fun h => hb.top_eq_zero p q h.1 h.2
      · refine ite_eq_right_iff.2 fun h => ?_
        rw [hpair.covector_apply p q h.1 h.2]
        exact sub_self _

/-- **Rational frames on pieces.**  The chains with a frame of the pair `(a, η)` are finitely
many constructible pieces on which such a frame is rational. -/
theorem exists_rational_frame_pieces (hμ : μ.cells.card = f.natDegree) (hD : 0 < D) (hJ : J ≤ D) :
    ∃ (K : ℕ)
      (S : Fin K → Set ((Fin D × ChainWindow f l) × (Fin D × ChainWindow f l) × Bool → ℝ))
      (b : Fin K → ((Fin D × ChainWindow f l) × (Fin D × ChainWindow f l) × Bool → ℝ) →
        μ.cells → ChainWindow f l → ℂ),
      (∀ k, IsConstructible (S k)) ∧ (Pairwise fun k k' => Disjoint (S k) (S k')) ∧
      subspaceCoord '' {P | ∃ b, IsFrame f μ D J l b ∧ IsFramePair f μ D J l b a η ∧
        P = frameChain f μ D J l b} = ⋃ k, S k ∧
      (∀ k p q, IsRationalOn (fun x => b k x p q) (S k)) ∧
      ∀ k, ∀ x ∈ S k, IsFrame f μ D J l (b k x) ∧ IsFramePair f μ D J l (b k x) a η ∧
        x = subspaceCoord (frameChain f μ D J l (b k x)) := by
  by_cases ha : ∀ r, (gradePiece (frameDegree μ D J) r).map a ≤
      gradePiece (frameDegree μ D J) (r + J)
  swap
  · refine ⟨0, fun _ => ∅, fun _ _ _ _ => 0, fun k => k.elim0, fun k => k.elim0, ?_,
      fun k => k.elim0, fun k => k.elim0⟩
    rw [iUnion_of_empty, image_eq_empty, eq_empty_iff_forall_notMem]
    exact fun P ⟨b, _, hb, _⟩ => ha hb.map_gradePiece
  obtain ⟨K, S, g, hS, hd, hU, hg, hsol⟩ :=
    exists_rational_adapted_pieces (isConstructible_indexSet f μ D J l)
      (fun u i k => isRationalOn_chainMatrix u _ i k)
      (N := chainMatrix (chainBound f.natDegree l) f.natDegree D)
      (r := fun p : μ.cells => cellResidue D J p.1) (fun p => cellResidue_lt hD p.1)
      (fun x hx u hu => hx.2.1 ⟨u, hu⟩) (w := fun p _ => frameRelation f μ D J l a p)
      (t := frameIndex μ D J) (φ := fun s _ => frameValue f μ D J l η s)
      (fun p q => by
        rcases p with p | p <;> simp only [frameRelation, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply]
        · exact isAffineOn_linearMap _
            (isAffineOn_linearMap _ fun q => isAffineOn_unknown (p, q) _) q
        · refine (isAffineOn_linearMap _
            (isAffineOn_linearMap _ fun q => isAffineOn_unknown (p, q) _) q).sub
              (isAffineOn_linearMap _ (fun q => ?_) q)
          simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact IsAffineOn.sum _ fun c _ =>
            (isAffineOn_unknown (c, q) _).rational_mul (IsRationalOn.const _ _))
      fun s => by
        rcases s with s | s <;> simp only [frameValue, Sum.elim_inl, Sum.elim_inr] <;> split_ifs
        all_goals first
          | exact isAffineOn_unknown s _
          | exact (IsRationalOn.const 0 _).isAffineOn
          | exact (isAffineOn_unknown s _).sub (IsRationalOn.const _ _).isAffineOn
          | exact ((IsRationalOn.const 0 _).sub (IsRationalOn.const _ _)).isAffineOn
  have hiff := isAdapted_frame_iff f μ D J l a η hμ hD hJ ha
  have hsub : ∀ k, S k ⊆ indexSet f μ D J l := fun k x hx =>
    ((Set.ext_iff.1 hU x).2 (mem_iUnion.2 ⟨k, hx⟩)).1
  refine ⟨K, S, fun k x => familyOf f μ l (g k x), hS, hd, ?_, fun k p q => hg k (p, q),
    fun k x hx => (hiff x _).1 ⟨hsub k hx, hsol k x hx⟩⟩
  rw [← hU]
  ext x
  constructor
  · rintro ⟨_, ⟨b, hb, hpair, rfl⟩, rfl⟩
    obtain ⟨hx, hadapt⟩ := (hiff _ fun s => b s.1 s.2).2 ⟨hb, hpair, rfl⟩
    exact ⟨hx, _, hadapt⟩
  · rintro ⟨hx, g', hg'⟩
    obtain ⟨hb, hpair, rfl⟩ := (hiff x g').1 ⟨hx, hg'⟩
    exact ⟨_, ⟨_, hb, hpair, rfl⟩, rfl⟩

end SkeinStructure.PlaneCurve
