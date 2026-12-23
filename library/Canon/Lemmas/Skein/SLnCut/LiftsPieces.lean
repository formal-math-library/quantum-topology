/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.FamilyDivide
import Canon.Lemmas.Skein.Cut.SeamGlueMatched
import Canon.Lemmas.Skein.SLnCut.LiftsDrawing
import Canon.Lemmas.Skein.SLnCut.LiftsTransverseDefs

/-!
# The pieces of a drawing with crossings

A drawing of a web that crosses `A` from side to side, as a transverse one does, with its crossing
times and the coefficients that turn the framing vertical at the crossings, is divided at the
crossings into pieces.  The circles without crossings and these pieces form a drawing cut along
`A` with the same oriented framed points and, away from `A`, the same vertices.

## Main statements

* `Skein.IsCrossingDrawing`: drawings that cross from side to side.
* `Skein.IsCrossingData.isCutDrawing`: the pieces form a cut drawing.
* `Skein.IsCrossingData.webFrames_pieces`, `Skein.IsCrossingData.webVertices_pieces`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

/-- A point between the first and the last of increasing division points lies between two
consecutive ones. -/
theorem exists_mem_Icc_of_division : ∀ {N : ℕ} {D : Fin (N + 1) → ℝ}, 0 < N → ∀ {x : ℝ},
    x ∈ Icc (D 0) (D (Fin.last N)) → ∃ k : Fin N, x ∈ Icc (D k.castSucc) (D k.succ)
  | 0, _, h, _, _ => absurd h (lt_irrefl 0)
  | 1, D, _, x, hx => ⟨0, by simpa using hx⟩
  | N + 2, D, _, x, hx => by
    by_cases h : x ≤ D (Fin.last (N + 1)).castSucc
    · obtain ⟨k, hk⟩ := exists_mem_Icc_of_division (D := fun i => D i.castSucc)
        (Nat.succ_pos N) (x := x) ⟨hx.1, h⟩
      exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last (N + 1), (not_le.1 h).le, by rw [Fin.succ_last]; exact hx.2⟩

/-- Near an end of `[0, 1]` a shifted increasing change of parameter approaches from the inner
side. -/
theorem tendsto_affineTime_side {lo hi T sh : ℝ} {b : Bool} (h : lo < hi)
    (hT : T + sh = affineTime lo hi (endTime b)) :
    Tendsto (fun t => affineTime lo hi t - sh) (𝓝[Ioo 0 1] endTime b)
      (if b then 𝓝[<] T else 𝓝[>] T) := by
  have hTe : T = affineTime lo hi (endTime b) - sh := by linarith
  have hc : Tendsto (fun t => affineTime lo hi t - sh) (𝓝[Ioo 0 1] endTime b) (𝓝 T) := by
    rw [hTe]
    exact ((by unfold affineTime; fun_prop : Continuous fun t => affineTime lo hi t - sh)
      |>.tendsto _).mono_left nhdsWithin_le_nhds
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc
      (eventually_of_mem self_mem_nhdsWithin fun t ht => ?_) <;>
    simp only [mem_Ioi, mem_Iio, hTe, affineTime, endTime] <;>
    nlinarith [ht.1, ht.2, h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a periodic curve is periodic. -/
theorem curveVelocity_add_period {F : ℝ → TangentBundle J M} {p : ℝ}
    (hF : MDifferentiable 𝓘(ℝ, ℝ) J fun t => (F t).proj) (hp : ∀ t, F (t + p) = F t) (t : ℝ) :
    @Eq E (curveVelocity F univ (t + p)) (curveVelocity F univ t) := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => r + p) t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).add_const p).hasMFDerivAt
  have h2 := (hF (t + p)).hasMFDerivAt.comp t hd
  have h3 : ((fun t => (F t).proj) ∘ fun r : ℝ => r + p) = fun t => (F t).proj :=
    funext fun r => congrArg Bundle.TotalSpace.proj (hp r)
  rw [h3] at h2
  unfold curveVelocity
  rw [mfderivWithin_univ]
  exact (congrArg (fun L : ℝ →L[ℝ] E => L 1) h2.mfderiv).symm

/-- The part between the times `lo` and `hi` of a framed curve, run through at constant speed,
with the framing changed by the multiple of the velocity that is linear between `α` and `β`. -/
def cutPiece (F : ℝ → TangentBundle J M) (s : Set ℝ) (lo hi α β : ℝ) (t : ℝ) : TangentBundle J M :=
  ⟨(F (affineTime lo hi t)).proj,
    (F (affineTime lo hi t)).2 -
      ((1 - t) * α + t * β) • curveVelocity F s (affineTime lo hi t)⟩

section Piece

variable {F : ℝ → TangentBundle J M} {s : Set ℝ} {lo hi α β t : ℝ}

/-- The velocity of a piece. -/
theorem curveVelocity_cutPiece (h : lo < hi) (ht : t ∈ Icc (0 : ℝ) 1) (hsub : Icc lo hi ⊆ s)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s (affineTime lo hi t)) :
    @Eq E (curveVelocity (cutPiece F s lo hi α β) (Icc 0 1) t)
      ((hi - lo) • (show E from curveVelocity F s (affineTime lo hi t))) :=
  (curveVelocity_congr (F := fun r => F (affineTime lo hi r)) ht fun _ _ => rfl).trans
    (curveVelocity_comp_affine h ht hsub hF)

/-- The oriented framed points of a piece. -/
theorem framedPoints_cutPiece (h : lo < hi) (hsub : Icc lo hi ⊆ s)
    (hF : ∀ r ∈ Icc lo hi, MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s r) :
    framedPoints (cutPiece F s lo hi α β) (Icc 0 1) =
      {x | ∃ r ∈ Icc lo hi, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        x = ⟨(F r).proj, a • curveVelocity F s r, b • (F r).2 + c • curveVelocity F s r⟩} := by
  rw [← framedPoints_comp_affine h hsub hF]
  refine framedPoints_eq_of_framing (a := fun r => -(((1 - r) * α + r * β) / (hi - lo)))
    (b := fun _ => 1) (fun _ _ => one_pos) (fun _ _ => rfl) fun r hr => ?_
  have hv := curveVelocity_comp_affine h hr hsub (F := F)
    (hF _ (image_affineTime h ▸ mem_image_of_mem _ hr))
  have key : ∀ (L : ℝ) (w v : E), w - L • v = (1 : ℝ) • w + -(L / (hi - lo)) • ((hi - lo) • v) :=
    fun L w v => by
      rw [one_smul, smul_smul, neg_mul, div_mul_cancel₀ L (sub_ne_zero.2 h.ne'), neg_smul,
        sub_eq_add_neg]
  exact (key _ _ _).trans (congrArg (fun v : E => (1 : ℝ) • (show E from
    (F (affineTime lo hi r)).2) + -(((1 - r) * α + r * β) / (hi - lo)) • v) hv.symm)

end Piece

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

/-- The circles `c` and edges `e` cross `A` as a web with lifts does: no end is over `A`; where a
circle or an edge is over `A` it changes sides and its framing is an upward vertical vector plus a
multiple of the velocity; two points over one component of `A` at one height are equal. -/
structure IsCrossingDrawing (A : Set S) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  end_notMem : ∀ x, (endFrame e x).proj.1 ∉ A
  circle : ∀ i t, (c i t).proj.1 ∈ A → IsCrossingAtB A (fun t => (c i t).proj.1) t ∧
    ∃ a r : ℝ, 0 < r ∧
      @Eq (E × ℝ) (c i t).2 (a • (show E × ℝ from curveVelocity (c i) univ t) + ((0 : E), r))
  edge : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj.1 ∈ A →
    IsCrossingAtB A (fun t => (e j t).proj.1) t ∧
    ∃ a r : ℝ, 0 < r ∧
      @Eq (E × ℝ) (e j t).2 (a • (show E × ℝ from curveVelocity (e j) (Icc 0 1) t) + ((0 : E), r))
  heights : ∀ p ∈ Sigma.fst '' webFrames c e, ∀ q ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → q.1 ∈ A →
    connectedComponentIn A p.1 = connectedComponentIn A q.1 → p.2 = q.2 → p = q

omit [IsManifold I ∞ S] in
/-- A transverse drawing is a drawing with crossings. -/
theorem IsTransverseDrawing.isCrossingDrawing {A : Set S}
    {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsTransverseDrawing A c e) :
    IsCrossingDrawing A c e :=
  ⟨h.end_notMem, fun i t ht => ⟨(h.circle i t ht).1.isCrossingAtB ht, (h.circle i t ht).2⟩,
    fun j t ht hA => ⟨(h.edge j t ht hA).1.isCrossingAtB hA, (h.edge j t ht hA).2⟩, h.heights⟩

/-- The crossings of a drawing `c`, `e` with `A`: the edge `j` meets `A` exactly at
the increasing times `τE j k` in the open interval, the circle `i`, in the period from `s₀ i`,
exactly at the times `s₀ i + τC i k`, and there the framing less the velocity times the given
coefficient is upward vertical. -/
structure IsCrossingData (A : Set S) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (rC : Fin nC → ℕ)
    (rE : Fin nE → ℕ) (s₀ : Fin nC → ℝ) (τC αC : ∀ i, Fin (rC i) → ℝ)
    (τE αE : ∀ j, Fin (rE j) → ℝ) : Prop where
  edge_mono : ∀ j, StrictMono (τE j)
  edge_mem : ∀ j k, τE j k ∈ Ioo (0 : ℝ) 1
  edge_iff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ((e j t).proj.1 ∈ A ↔ ∃ k, t = τE j k)
  edge_coeff : ∀ j k, ∃ r : ℝ, 0 < r ∧ @Eq (E × ℝ) (e j (τE j k)).2
    (αE j k • (show E × ℝ from curveVelocity (e j) (Icc 0 1) (τE j k)) + ((0 : E), r))
  circle_mono : ∀ i, StrictMono (τC i)
  circle_mem : ∀ i k, τC i k ∈ Ioo (0 : ℝ) 1
  circle_iff : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ((c i (s₀ i + t)).proj.1 ∈ A ↔ ∃ k, t = τC i k)
  circle_coeff : ∀ i k, ∃ r : ℝ, 0 < r ∧ @Eq (E × ℝ) (c i (s₀ i + τC i k)).2
    (αC i k • (show E × ℝ from curveVelocity (c i) univ (s₀ i + τC i k)) + ((0 : E), r))

/-- The curves that are divided: all edges, and the circles with crossings. -/
abbrev CutCurve (rC : Fin nC → ℕ) (nE : ℕ) : Type :=
  Fin nE ⊕ {i : Fin nC // rC i ≠ 0}

namespace CutCurve

variable {rC : Fin nC → ℕ} {rE : Fin nE → ℕ}

/-- The number of pieces of a curve. -/
abbrev count (rE : Fin nE → ℕ) : CutCurve rC nE → ℕ
  | Sum.inl j => rE j + 1
  | Sum.inr i => rC i.1

/-- The times at which a curve is divided. -/
def times (s₀ : Fin nC → ℝ) (τC : ∀ i, Fin (rC i) → ℝ) (τE : ∀ j, Fin (rE j) → ℝ) :
    ∀ β : CutCurve rC nE, Fin (count rE β + 1) → ℝ
  | Sum.inl j => arcDivision (τE j)
  | Sum.inr i => Fin.snoc (fun k => s₀ i.1 + τC i.1 k)
      (s₀ i.1 + τC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ + 1)

/-- The coefficients of the velocity at the times of division. -/
def coeff (αC : ∀ i, Fin (rC i) → ℝ) (αE : ∀ j, Fin (rE j) → ℝ) :
    ∀ β : CutCurve rC nE, Fin (count rE β + 1) → ℝ
  | Sum.inl j => Fin.cons 0 (Fin.snoc (αE j) 0)
  | Sum.inr i => Fin.snoc (αC i.1) (αC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩)

/-- The set of times of a curve. -/
def domain : CutCurve rC nE → Set ℝ
  | Sum.inl _ => Icc 0 1
  | Sum.inr _ => univ

/-- The framed curve. -/
def curve (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    CutCurve rC nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)
  | Sum.inl j => e j
  | Sum.inr i => c i.1

/-- The number of pieces, all told. -/
abbrev pieceNumber (rC : Fin nC → ℕ) (rE : Fin nE → ℕ) : ℕ :=
  Fintype.card (Σ β : CutCurve rC nE, Fin (count rE β))

/-- The curve and the piece with a given index. -/
def pieceIndex (rC : Fin nC → ℕ) (rE : Fin nE → ℕ) :
    Fin (pieceNumber rC rE) ≃ Σ β : CutCurve rC nE, Fin (count rE β) :=
  (Fintype.equivFin _).symm

/-- The pieces. -/
def pieces (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s₀ : Fin nC → ℝ)
    (τC αC : ∀ i, Fin (rC i) → ℝ) (τE αE : ∀ j, Fin (rE j) → ℝ) (p : Fin (pieceNumber rC rE)) :
    ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  cutPiece (curve c e (pieceIndex rC rE p).1) (domain (pieceIndex rC rE p).1)
    (times s₀ τC τE _ (pieceIndex rC rE p).2.castSucc)
    (times s₀ τC τE _ (pieceIndex rC rE p).2.succ)
    (coeff αC αE _ (pieceIndex rC rE p).2.castSucc)
    (coeff αC αE _ (pieceIndex rC rE p).2.succ)

/-- The number of circles without crossings. -/
abbrev freeNumber (rC : Fin nC → ℕ) : ℕ :=
  Fintype.card {i : Fin nC // rC i = 0}

/-- The circles without crossings. -/
def freeCircles (rC : Fin nC → ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (i : Fin (freeNumber rC)) : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  c ((Fintype.equivFin {i : Fin nC // rC i = 0}).symm i).1

/-- The index of the time of an end of a piece. -/
def endIndex {N : ℕ} (k : Fin N) : Bool → Fin (N + 1)
  | false => k.castSucc
  | true => k.succ

/-- Two ends of pieces of one curve at one time with one direction are one end. -/
theorem eq_of_endIndex_eq {N : ℕ} {k k' : Fin N} {b : Bool}
    (h : endIndex k b = endIndex k' b) : k = k' := by
  cases b
  · exact Fin.castSucc_injective _ h
  · exact Fin.succ_injective _ h

end CutCurve

open CutCurve

namespace IsCrossingData

variable {A : Set S} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {rC : Fin nC → ℕ}
  {rE : Fin nE → ℕ} {s₀ : Fin nC → ℝ} {τC αC : ∀ i, Fin (rC i) → ℝ}
  {τE αE : ∀ j, Fin (rE j) → ℝ}

/-- A curve has at least one piece. -/
theorem count_pos (β : CutCurve rC nE) : 0 < count rE β := by
  rcases β with j | i
  · exact Nat.succ_pos _
  · exact Nat.pos_of_ne_zero i.2

/-- A time of division of a circle before the last. -/
theorem times_inr_castSucc (i : {i : Fin nC // rC i ≠ 0}) (k : Fin (rC i.1)) :
    times s₀ τC τE (Sum.inr i) k.castSucc = s₀ i.1 + τC i.1 k :=
  Fin.snoc_castSucc (α := fun _ => ℝ) (s₀ i.1 + τC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ + 1)
    (fun k => s₀ i.1 + τC i.1 k) k

/-- The last time of division of a circle. -/
theorem times_inr_last (i : {i : Fin nC // rC i ≠ 0}) :
    times s₀ τC τE (Sum.inr i) (Fin.last _) =
      s₀ i.1 + τC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ + 1 :=
  Fin.snoc_last (α := fun _ => ℝ) (s₀ i.1 + τC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ + 1)
    (fun k => s₀ i.1 + τC i.1 k)

/-- The first time of division of a circle. -/
theorem times_inr_zero (i : {i : Fin nC // rC i ≠ 0}) :
    times s₀ τC τE (Sum.inr i) 0 = s₀ i.1 + τC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ :=
  times_inr_castSucc (τE := τE) i ⟨0, Nat.pos_of_ne_zero i.2⟩

/-- The coefficient at a time of division of a circle before the last. -/
theorem coeff_inr_castSucc (i : {i : Fin nC // rC i ≠ 0}) (k : Fin (rC i.1)) :
    coeff αC αE (Sum.inr i) k.castSucc = αC i.1 k :=
  Fin.snoc_castSucc (α := fun _ => ℝ) (αC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩) (αC i.1) k

/-- The coefficient at the last time of division of a circle. -/
theorem coeff_inr_last (i : {i : Fin nC // rC i ≠ 0}) :
    coeff αC αE (Sum.inr i) (Fin.last _) = αC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ :=
  Fin.snoc_last (α := fun _ => ℝ) (αC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩) (αC i.1)

/-- The last time of a divided circle is one period after the first. -/
theorem times_last_circle (i : {i : Fin nC // rC i ≠ 0}) :
    times s₀ τC τE (Sum.inr i) (Fin.last _) = times s₀ τC τE (Sum.inr i) 0 + 1 := by
  rw [times_inr_last, times_inr_zero]

/-- The division lies in the times of the curve. -/
theorem times_subset (β : CutCurve rC nE) :
    Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)) ⊆ domain β := by
  rcases β with j | i
  · intro x hx
    show x ∈ Icc (0 : ℝ) 1
    simpa [times] using hx
  · exact subset_univ _

variable (h : IsCrossingData A c e rC rE s₀ τC αC τE αE)
include h

omit [IsManifold I ∞ S] in
/-- The times of division increase. -/
theorem times_mono (β : CutCurve rC nE) : StrictMono (times s₀ τC τE β) := by
  rcases β with j | i
  · exact strictMono_arcDivision (h.edge_mono j) (h.edge_mem j)
  · show StrictMono (Fin.snoc (α := fun _ => ℝ) (fun k => s₀ i.1 + τC i.1 k)
      (s₀ i.1 + τC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ + 1))
    refine strictMono_snoc (fun k k' hk => ?_) fun k => ?_
    · exact add_lt_add_of_le_of_lt le_rfl (h.circle_mono i.1 hk)
    · linarith [(h.circle_mem i.1 k).2, (h.circle_mem i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩).1]

omit [IsManifold I ∞ S] in
/-- A piece lies in the times of the curve. -/
theorem piece_subset (β : CutCurve rC nE) (k : Fin (count rE β)) :
    Icc (times s₀ τC τE β k.castSucc) (times s₀ τC τE β k.succ) ⊆
      Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)) :=
  Icc_subset_Icc ((h.times_mono β).monotone (Fin.zero_le _))
    ((h.times_mono β).monotone (Fin.le_last _))

omit [IsManifold I ∞ S] in
/-- A piece has positive length. -/
theorem times_lt (β : CutCurve rC nE) (k : Fin (count rE β)) :
    times s₀ τC τE β k.castSucc < times s₀ τC τE β k.succ :=
  h.times_mono β (Fin.castSucc_lt_succ (i := k))

/-- Between the first and last time a curve is over `A` exactly at the times of division, except
at the two ends of an edge. -/
theorem mem_iff (hp : IsWebParam n c e) (β : CutCurve rC nE)
    {T : ℝ} (hx : T ∈ Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _))) :
    (curve c e β T).proj.1 ∈ A ↔ T ∈ range (times s₀ τC τE β) ∧
      ∀ j, β = Sum.inl j → T ≠ 0 ∧ T ≠ 1 := by
  rcases β with j | i
  · replace hx : T ∈ Icc (0 : ℝ) 1 := times_subset (Sum.inl j) hx
    show (e j T).proj.1 ∈ A ↔ T ∈ range (arcDivision (τE j)) ∧ _
    rw [mem_range_arcDivision]
    constructor
    · intro hA
      obtain ⟨k, rfl⟩ := (h.edge_iff j T hx).1 hA
      exact ⟨Or.inl ⟨k, rfl⟩, fun _ _ => ⟨(h.edge_mem j k).1.ne', (h.edge_mem j k).2.ne⟩⟩
    · rintro ⟨hr, hne⟩
      obtain ⟨k, rfl⟩ := hr.resolve_right (not_or.2 ⟨(hne j rfl).1, (hne j rfl).2⟩)
      exact (h.edge_iff j _ hx).2 ⟨k, rfl⟩
  · set k₀ : Fin (rC i.1) := ⟨0, Nat.pos_of_ne_zero i.2⟩ with hk₀
    have hper : Function.Periodic (c i.1) 1 := (hp.1 i.1).2.1
    have hA0 : (c i.1 (s₀ i.1 + τC i.1 k₀)).proj.1 ∈ A :=
      (h.circle_iff i.1 _ (Ioo_subset_Icc_self (h.circle_mem i.1 k₀))).2 ⟨k₀, rfl⟩
    have hT0 : times s₀ τC τE (Sum.inr i) 0 = s₀ i.1 + τC i.1 k₀ := times_inr_zero i
    rw [times_last_circle, hT0] at hx
    constructor
    · intro hA
      refine ⟨?_, fun j hj => nomatch hj⟩
      by_cases hle : T ≤ s₀ i.1 + 1
      · obtain ⟨k, hk⟩ := (h.circle_iff i.1 (T - s₀ i.1)
          ⟨by linarith [hx.1, (h.circle_mem i.1 k₀).1], by linarith⟩).1 (by
            rw [add_sub_cancel]; exact hA)
        refine ⟨k.castSucc, ?_⟩
        rw [times_inr_castSucc]
        linarith
      · obtain ⟨k, hk⟩ := (h.circle_iff i.1 (T - s₀ i.1 - 1)
          ⟨by linarith [not_le.1 hle], by linarith [hx.2, (h.circle_mem i.1 k₀).2]⟩).1 (by
            rw [show s₀ i.1 + (T - s₀ i.1 - 1) = T - 1 by ring, hper.sub_eq]; exact hA)
        refine ⟨Fin.last _, ?_⟩
        rw [times_last_circle, hT0]
        have hge : τC i.1 k₀ ≤ τC i.1 k :=
          (h.circle_mono i.1).monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
        linarith [hx.2]
    · rintro ⟨⟨k, rfl⟩, -⟩
      show (c i.1 (times s₀ τC τE (Sum.inr i) k)).proj.1 ∈ A
      induction k using Fin.lastCases with
      | last => rw [times_inr_last, hper]; exact hA0
      | cast k =>
        rw [times_inr_castSucc]
        exact (h.circle_iff i.1 _ (Ioo_subset_Icc_self (h.circle_mem i.1 k))).2 ⟨k, rfl⟩

/-- A point of a divided curve which is not at a time of division is off `A`, in the interior. -/
theorem notMem_of_notMem_range (hp : IsWebParam n c e) (β : CutCurve rC nE) {T : ℝ}
    (hx : T ∈ Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)))
    (hr : T ∉ range (times s₀ τC τE β)) :
    (curve c e β T).proj.1 ∈ I.interior S ∧ (curve c e β T).proj.1 ∉ A := by
  refine ⟨?_, fun hA => hr ((h.mem_iff hp β hx).1 hA).1⟩
  rcases β with j | i
  · have h01 : T ∈ Icc (0 : ℝ) 1 := times_subset (Sum.inl j) hx
    have hr' : T ∉ range (arcDivision (τE j)) := hr
    rw [mem_range_arcDivision, not_or, not_or] at hr'
    exact (hp.2.1 j).2 T ⟨lt_of_le_of_ne h01.1 (Ne.symm hr'.2.1), lt_of_le_of_ne h01.2 hr'.2.2⟩
  · exact (hp.1 i.1).2.2 T

omit h in
/-- Two times of divided curves give one point only if they are one time, or the two ends of a
divided circle, or two ends of edges off `A`. -/
theorem eq_of_proj_eq (hp : IsWebParam n c e) (hT : IsCrossingDrawing A c e)
    {β β' : CutCurve rC nE} {T T' : ℝ}
    (hx : T ∈ Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)))
    (hx' : T' ∈ Icc (times s₀ τC τE β' 0) (times s₀ τC τE β' (Fin.last _)))
    (he : (curve c e β T).proj = (curve c e β' T').proj) :
    (β = β' ∧ T = T') ∨
    (∃ i, β = Sum.inr i ∧ β' = Sum.inr i ∧
      (T = times s₀ τC τE (Sum.inr i) 0 ∧ T' = times s₀ τC τE (Sum.inr i) (Fin.last _) ∨
        T = times s₀ τC τE (Sum.inr i) (Fin.last _) ∧ T' = times s₀ τC τE (Sum.inr i) 0)) ∨
    ((T = times s₀ τC τE β 0 ∨ T = times s₀ τC τE β (Fin.last _)) ∧
      (T' = times s₀ τC τE β' 0 ∨ T' = times s₀ τC τE β' (Fin.last _)) ∧
      (curve c e β T).proj.1 ∈ I.interior S ∧ (curve c e β T).proj.1 ∉ A) := by
  rcases β with j | i <;> rcases β' with j' | i'
  · have h01 : T ∈ Icc (0 : ℝ) 1 := times_subset (Sum.inl j) hx
    have h01' : T' ∈ Icc (0 : ℝ) 1 := times_subset (Sum.inl j') hx'
    rcases hp.2.2.2.2.1 j j' T h01 T' h01' he with ⟨rfl, rfl⟩ | ⟨h0, h0', hi⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr (Or.inr ⟨?_, ?_, hi, ?_⟩)
      · simpa [times] using h0
      · simpa [times] using h0'
      · rcases h0 with rfl | rfl
        · exact hT.end_notMem (j, false)
        · exact hT.end_notMem (j, true)
  · exact absurd he.symm (hp.2.2.2.1 i'.1 j T' T (times_subset (Sum.inl j) hx))
  · exact absurd he (hp.2.2.2.1 i.1 j' T T' (times_subset (Sum.inl j') hx'))
  · obtain ⟨hii, k, hk⟩ := hp.2.2.1 i.1 i'.1 T T' he
    obtain rfl := Subtype.ext hii
    rw [times_last_circle] at hx hx'
    have h1 : ((k : ℝ)) ≤ 1 := by linarith [hx.1, hx'.2]
    have h2 : (-1 : ℝ) ≤ k := by linarith [hx.2, hx'.1]
    have h1' : k ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ k := by exact_mod_cast h2
    interval_cases k
    · refine Or.inr (Or.inl ⟨i, rfl, rfl, Or.inr ⟨?_, ?_⟩⟩) <;>
        push_cast at hk <;>
        linarith [hx.2, hx'.1, times_last_circle (s₀ := s₀) (τC := τC) (τE := τE) i]
    · refine Or.inl ⟨rfl, ?_⟩
      simpa using hk.symm
    · refine Or.inr (Or.inl ⟨i, rfl, rfl, Or.inl ⟨?_, ?_⟩⟩) <;>
        push_cast at hk <;>
        linarith [hx.1, hx'.2, times_last_circle (s₀ := s₀) (τC := τC) (τE := τE) i]

/-- The ends of pieces: points, framings and velocities. -/
theorem endFrame_pieces (hp : IsWebParam n c e) (x : Fin (pieceNumber rC rE) × Bool) :
    let β := (pieceIndex rC rE x.1).1
    let d := endIndex (pieceIndex rC rE x.1).2 x.2
    (endFrame (pieces c e s₀ τC αC τE αE) x).proj = (curve c e β (times s₀ τC τE β d)).proj ∧
    endFraming (pieces c e s₀ τC αC τE αE) x =
      (show E × ℝ from (curve c e β (times s₀ τC τE β d)).2) -
        coeff αC αE β d •
          (show E × ℝ from curveVelocity (curve c e β) (domain β) (times s₀ τC τE β d)) ∧
    endVelocity (pieces c e s₀ τC αC τE αE) x =
      (times s₀ τC τE β (pieceIndex rC rE x.1).2.succ -
          times s₀ τC τE β (pieceIndex rC rE x.1).2.castSucc) •
        (show E × ℝ from curveVelocity (curve c e β) (domain β) (times s₀ τC τE β d)) := by
  obtain ⟨p, b⟩ := x
  set β := (pieceIndex rC rE p).1
  set k := (pieceIndex rC rE p).2
  have haff : affineTime (times s₀ τC τE β k.castSucc) (times s₀ τC τE β k.succ) (endTime b) =
      times s₀ τC τE β (endIndex k b) := by
    cases b <;> simp [affineTime, endTime, endIndex]
  have hF0 : ∀ β : CutCurve rC nE,
      ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (curve c e β t).proj) (domain β) := by
    rintro (j | i)
    · exact (hp.2.1 j).1.1
    · exact (hp.1 i.1).1.1
  have hF := hF0 β
  have hsub := (h.piece_subset β k).trans (times_subset β)
  have hm : times s₀ τC τE β (endIndex k b) ∈ domain β := by
    refine hsub ⟨?_, ?_⟩ <;> cases b <;> simp [endIndex, (h.times_lt β k).le]
  have hL : (1 - endTime b) * coeff αC αE β k.castSucc + endTime b * coeff αC αE β k.succ =
      coeff αC αE β (endIndex k b) := by
    cases b <;> simp [endTime, endIndex]
  refine ⟨?_, ?_, ?_⟩
  · show (curve c e β _).proj = _
    rw [haff]
  · show (show E × ℝ from (curve c e β (affineTime (times s₀ τC τE β k.castSucc)
      (times s₀ τC τE β k.succ) (endTime b))).2) - ((1 - endTime b) * _ + endTime b * _) •
        (show E × ℝ from curveVelocity (curve c e β) (domain β) _) = _
    rw [haff, hL]
  · have hv := curveVelocity_cutPiece (F := curve c e β) (s := domain β)
      (α := coeff αC αE β k.castSucc) (β := coeff αC αE β k.succ) (h.times_lt β k)
      (endTime_mem_Icc b) hsub ((hF _ (by rw [haff]; exact hm)).mdifferentiableWithinAt (by simp))
    rw [haff] at hv
    exact hv

/-- Every end of a piece is at an end of an edge or over `A`. -/
theorem outer_or_mem (hp : IsWebParam n c e)
    (x : Fin (pieceNumber rC rE) × Bool) :
    (∃ j, (pieceIndex rC rE x.1).1 = Sum.inl j ∧
      (x.2 = false ∧ ((pieceIndex rC rE x.1).2 : ℕ) = 0 ∨
        x.2 = true ∧ ((pieceIndex rC rE x.1).2 : ℕ) = rE j)) ∨
      (endFrame (pieces c e s₀ τC αC τE αE) x).proj.1 ∈ A := by
  have h1 := (h.endFrame_pieces hp x).1
  rw [h1]
  generalize (pieceIndex rC rE x.1) = q
  obtain ⟨β, k⟩ := q
  set d := endIndex k x.2 with hd
  have hmem : times s₀ τC τE β d ∈ Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)) :=
    ⟨(h.times_mono β).monotone (Fin.zero_le _), (h.times_mono β).monotone (Fin.le_last _)⟩
  rcases β with j | i
  · by_cases hex : (x.2 = false ∧ (k : ℕ) = 0) ∨ (x.2 = true ∧ (k : ℕ) = rE j)
    · exact Or.inl ⟨j, rfl, hex⟩
    · refine Or.inr ((h.mem_iff hp _ hmem).2 ⟨⟨d, rfl⟩, fun j' _ => ⟨?_, ?_⟩⟩)
      · intro h0
        have hd0 : d = 0 :=
          (h.times_mono (Sum.inl j)).injective (h0.trans (arcDivision_zero _).symm)
        have hv : (d : ℕ) = 0 := congrArg Fin.val hd0
        cases hb : x.2 <;> simp [hd, hb, endIndex] at hv hex ⊢
        exact hex hv
      · intro h0
        have hd0 : d = Fin.last _ :=
          (h.times_mono (Sum.inl j)).injective (h0.trans (arcDivision_last _).symm)
        have hv : (d : ℕ) = rE j + 1 := (congrArg Fin.val hd0).trans (Fin.val_last _)
        have hk : (k : ℕ) < rE j + 1 := k.isLt
        cases hb : x.2 <;> simp [hd, hb, endIndex] at hv hex ⊢
        · omega
        · exact hex hv
  · exact Or.inr ((h.mem_iff hp _ hmem).2 ⟨⟨d, rfl⟩, fun j' hj => nomatch hj⟩)

/-- Two ends of pieces over `A` at one point with one direction are one end. -/
theorem eq_of_same_side (hp : IsWebParam n c e) (hT : IsCrossingDrawing A c e)
    {x y : Fin (pieceNumber rC rE) × Bool} (hb : x.2 = y.2)
    (hA : (endFrame (pieces c e s₀ τC αC τE αE) x).proj.1 ∈ A)
    (he : (endFrame (pieces c e s₀ τC αC τE αE) x).proj =
      (endFrame (pieces c e s₀ τC αC τE αE) y).proj) : x = y := by
  obtain ⟨p, b⟩ := x
  obtain ⟨p', b'⟩ := y
  obtain rfl : b = b' := hb
  have h1 := (h.endFrame_pieces hp (p, b)).1
  have h2 := (h.endFrame_pieces hp (p', b)).1
  rw [h1] at hA
  rw [h1, h2] at he
  refine Prod.ext ((pieceIndex rC rE).injective ?_) rfl
  simp only at hA he
  generalize pieceIndex rC rE p = q at hA he
  generalize pieceIndex rC rE p' = q' at he
  obtain ⟨β, k⟩ := q
  obtain ⟨β', k'⟩ := q'
  have hm : ∀ (β : CutCurve rC nE) d, times s₀ τC τE β d ∈
      Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)) := fun β d =>
    ⟨(h.times_mono β).monotone (Fin.zero_le _), (h.times_mono β).monotone (Fin.le_last _)⟩
  rcases eq_of_proj_eq hp hT (hm β _) (hm β' _) he with ⟨rfl, ht⟩ | ⟨i, rfl, rfl, ht⟩ |
    ⟨-, -, -, hn⟩
  · exact congrArg (Sigma.mk β) (eq_of_endIndex_eq ((h.times_mono β).injective ht))
  · exfalso
    have hk : ∀ (k : Fin (rC i.1)) (b : Bool), (endIndex k b = 0 → b = false) ∧
        (endIndex k b = Fin.last _ → b = true) := by
      intro k b
      cases b
      · exact ⟨fun _ => rfl, fun h => absurd h (Fin.castSucc_lt_last k).ne⟩
      · exact ⟨fun h => absurd h (Fin.succ_ne_zero k), fun _ => rfl⟩
    rcases ht with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      have hl' := (h.times_mono _).injective hl <;>
      have hr' := (h.times_mono _).injective hr
    · exact Bool.false_ne_true (((hk k b).1 hl').symm.trans ((hk k' b).2 hr'))
    · exact Bool.false_ne_true (((hk k' b).1 hr').symm.trans ((hk k b).2 hl'))
  · exact absurd hA hn

/-- Every end of a piece over `A` goes on to the end of a piece with the opposite direction. -/
theorem exists_next (hp : IsWebParam n c e)
    {x : Fin (pieceNumber rC rE) × Bool}
    (hA : (endFrame (pieces c e s₀ τC αC τE αE) x).proj.1 ∈ A) :
    ∃ (y : Fin (pieceNumber rC rE) × Bool) (s : ℝ), y.2 = !x.2 ∧
      (pieceIndex rC rE y.1).1 = (pieceIndex rC rE x.1).1 ∧
      times s₀ τC τE _ (endIndex (pieceIndex rC rE y.1).2 y.2) =
        times s₀ τC τE _ (endIndex (pieceIndex rC rE x.1).2 x.2) + s ∧
      (∀ t, curve c e (pieceIndex rC rE x.1).1 (t + s) = curve c e (pieceIndex rC rE x.1).1 t) ∧
      (s = 0 ∨ domain (pieceIndex rC rE x.1).1 = univ) := by
  obtain ⟨p, b⟩ := x
  rw [(h.endFrame_pieces hp (p, b)).1] at hA
  simp only at hA ⊢
  suffices H : ∀ (q : Σ β : CutCurve rC nE, Fin (count rE β)),
      (curve c e q.1 (times s₀ τC τE q.1 (endIndex q.2 b))).proj.1 ∈ A →
      ∃ (k' : Fin (count rE q.1)) (s : ℝ),
        times s₀ τC τE q.1 (endIndex k' (!b)) = times s₀ τC τE q.1 (endIndex q.2 b) + s ∧
        (∀ t, curve c e q.1 (t + s) = curve c e q.1 t) ∧ (s = 0 ∨ domain q.1 = univ) by
    obtain ⟨k', s, h1, h2, h3⟩ := H _ hA
    refine ⟨((pieceIndex rC rE).symm ⟨_, k'⟩, !b), s, rfl, by simp, ?_, h2, h3⟩
    rw [show pieceIndex rC rE ((pieceIndex rC rE).symm ⟨_, k'⟩) = ⟨_, k'⟩ from
      Equiv.apply_symm_apply _ _]
    exact h1
  clear hA
  rintro ⟨β, k⟩ hA
  simp only at hA ⊢
  have hm : times s₀ τC τE β (endIndex k b) ∈
      Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)) :=
    ⟨(h.times_mono β).monotone (Fin.zero_le _), (h.times_mono β).monotone (Fin.le_last _)⟩
  have hiff := (h.mem_iff hp β hm).1 hA
  cases b
  · by_cases h0 : (k : ℕ) = 0
    · rcases β with j | i
      · exact absurd (by rw [show k = 0 from Fin.ext h0]; exact arcDivision_zero _)
          (hiff.2 j rfl).1
      · refine ⟨⟨rC i.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero i.2) one_pos⟩, 1, ?_,
          (hp.1 i.1).2.1, Or.inr rfl⟩
        have hl : endIndex (N := count rE (Sum.inr i : CutCurve rC nE))
            ⟨rC i.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero i.2) one_pos⟩ true = Fin.last _ :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero i.2))
        have hf : endIndex k false = 0 := Fin.ext h0
        rw [Bool.not_false, hl, hf, times_last_circle]
    · refine ⟨⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, 0, ?_, fun t => by rw [add_zero],
        Or.inl rfl⟩
      rw [add_zero]
      exact congrArg _ (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)))
  · by_cases hl : (k : ℕ) + 1 = count rE β
    · have hk : endIndex k true = Fin.last _ := Fin.ext hl
      rcases β with j | i
      · exact absurd (by rw [hk]; exact arcDivision_last _) (hiff.2 j rfl).2
      · refine ⟨⟨0, Nat.pos_of_ne_zero i.2⟩, -1, ?_,
          fun t => by rw [← sub_eq_add_neg]; exact Function.Periodic.sub_eq (hp.1 i.1).2.1 t,
          Or.inr rfl⟩
        rw [Bool.not_true, hk, times_last_circle, add_neg_cancel_right]
        rfl
    · refine ⟨⟨k + 1, lt_of_le_of_ne k.isLt hl⟩, 0, ?_, fun t => by rw [add_zero], Or.inl rfl⟩
      rw [add_zero]
      rfl

/-- The ends of edges are ends of pieces, with the same framing and the same direction. -/
theorem exists_outer (hp : IsWebParam n c e) :
    ∃ f : Fin nE × Bool → Fin (pieceNumber rC rE) × Bool, Function.Injective f ∧
      (∀ x, (f x).2 = x.2 ∧
        (endFrame (pieces c e s₀ τC αC τE αE) (f x)).proj = (endFrame e x).proj ∧
        endFraming (pieces c e s₀ τC αC τE αE) (f x) = endFraming e x ∧
        ∃ a : ℝ, 0 < a ∧ endVelocity (pieces c e s₀ τC αC τE αE) (f x) = a • endVelocity e x) ∧
      ∀ (p : Fin (pieceNumber rC rE)) (b : Bool) (j : Fin nE),
        (pieceIndex rC rE p).1 = Sum.inl j →
        (b = false ∧ ((pieceIndex rC rE p).2 : ℕ) = 0 ∨
          b = true ∧ ((pieceIndex rC rE p).2 : ℕ) = rE j) → f (j, b) = (p, b) := by
  let g : Fin nE × Bool → Σ β : CutCurve rC nE, Fin (count rE β) := fun x =>
    ⟨Sum.inl x.1, bif x.2 then Fin.last _ else 0⟩
  refine ⟨fun x => ((pieceIndex rC rE).symm (g x), x.2), fun x y hxy => ?_, fun x => ⟨rfl, ?_⟩,
    fun p b j hj hb => ?_⟩
  · have h2 : x.2 = y.2 := congrArg (fun z => z.2) hxy
    have h3 := congrArg Sigma.fst ((pieceIndex rC rE).symm.injective (congrArg Prod.fst hxy))
    exact Prod.ext (Sum.inl_injective h3) h2
  · obtain ⟨j, b⟩ := x
    have hpc := h.endFrame_pieces hp ((pieceIndex rC rE).symm (g (j, b)), b)
    rw [Equiv.apply_symm_apply] at hpc
    have ht : times s₀ τC τE (Sum.inl j) (endIndex (g (j, b)).2 b) = endTime b := by
      cases b
      · rfl
      · exact arcDivision_last _
    have hc0 : coeff αC αE (Sum.inl j) (endIndex (g (j, b)).2 b) = 0 := by
      cases b
      · rfl
      · show (Fin.cons 0 (Fin.snoc (αE j) 0) : Fin (rE j + 1 + 1) → ℝ) (Fin.last _).succ = 0
        rw [Fin.cons_succ, Fin.snoc_last]
    obtain ⟨h1, h2, h3⟩ := hpc
    simp only [g] at ht hc0 h1 h2 h3
    rw [ht] at h1 h2 h3
    rw [hc0] at h2
    replace h2 := h2.trans ((congrArg (fun v : E × ℝ =>
      (show E × ℝ from (curve c e (Sum.inl j : CutCurve rC nE) (endTime b)).2) - v)
        (zero_smul ℝ _)).trans (sub_zero _))
    exact ⟨h1, h2, _, sub_pos.2 (h.times_lt _ _), h3⟩
  · refine Prod.ext ((pieceIndex rC rE).injective ?_) rfl
    simp only [Equiv.apply_symm_apply]
    revert hj hb
    generalize pieceIndex rC rE p = q
    obtain ⟨β, k⟩ := q
    rintro (rfl : β = Sum.inl j) hb
    rcases hb with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · exact congrArg (Sigma.mk _) (Fin.ext hk.symm)
    · exact congrArg (Sigma.mk _) (Fin.ext (by simpa using hk.symm))

/-- The oriented framed points of the free circles and the pieces are those of the drawing. -/
theorem webFrames_pieces (hp : IsWebParam n c e) :
    webFrames (freeCircles rC c) (pieces c e s₀ τC αC τE αE) = webFrames c e := by
  have hF : ∀ β : CutCurve rC nE,
      ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (curve c e β t).proj) (domain β) := by
    rintro (j | i)
    · exact (hp.2.1 j).1.1
    · exact (hp.1 i.1).1.1
  have hpiece : ∀ p, framedPoints (pieces c e s₀ τC αC τE αE p) (Icc 0 1) =
      {x | ∃ r ∈ Icc (times s₀ τC τE _ (pieceIndex rC rE p).2.castSucc)
          (times s₀ τC τE _ (pieceIndex rC rE p).2.succ), ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧
        x = ⟨(curve c e (pieceIndex rC rE p).1 r).proj,
          a • curveVelocity (curve c e (pieceIndex rC rE p).1) (domain (pieceIndex rC rE p).1) r,
          b • (curve c e (pieceIndex rC rE p).1 r).2 +
            d • curveVelocity (curve c e (pieceIndex rC rE p).1) (domain (pieceIndex rC rE p).1)
              r⟩} := fun p =>
    framedPoints_cutPiece (h.times_lt _ _) ((h.piece_subset _ _).trans (times_subset _))
      fun r hr => (hF _ r ((h.piece_subset _ _).trans (times_subset _) hr)).mdifferentiableWithinAt
        (by simp)
  apply Subset.antisymm
  · rintro z (hz | hz)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact Or.inl (mem_iUnion.2 ⟨_, hi⟩)
    · obtain ⟨p, hz⟩ := mem_iUnion.1 hz
      rw [hpiece] at hz
      obtain ⟨r, hr, hz⟩ := hz
      have hr' := (h.piece_subset _ _).trans (times_subset _) hr
      revert hz hr'
      generalize pieceIndex rC rE p = q
      obtain ⟨β, k⟩ := q
      rcases β with j | i
      · exact fun hz hr' => Or.inr (mem_iUnion.2 ⟨j, r, hr', hz⟩)
      · exact fun hz _ => Or.inl (mem_iUnion.2 ⟨i.1, r, mem_univ r, hz⟩)
  · rintro z (hz | hz)
    · obtain ⟨i, t, -, hz⟩ := mem_iUnion.1 hz
      by_cases hi : rC i = 0
      · refine Or.inl (mem_iUnion.2 ⟨Fintype.equivFin _ ⟨i, hi⟩, ?_⟩)
        unfold freeCircles
        rw [Equiv.symm_apply_apply]
        exact ⟨t, mem_univ t, hz⟩
      · set β : CutCurve rC nE := Sum.inr ⟨i, hi⟩
        set T₀ := times s₀ τC τE β 0
        set r := T₀ + Int.fract (t - T₀) with hrdef
        have hr : r ∈ Icc T₀ (times s₀ τC τE β (Fin.last _)) := by
          rw [times_last_circle]
          exact ⟨by linarith [Int.fract_nonneg (t - T₀)],
            by linarith [Int.fract_lt_one (t - T₀)]⟩
        obtain ⟨k, hk⟩ := exists_mem_Icc_of_division (D := times s₀ τC τE β)
          (count_pos (rE := rE) β) hr
        refine Or.inr (mem_iUnion.2 ⟨(pieceIndex rC rE).symm ⟨β, k⟩, ?_⟩)
        rw [hpiece, Equiv.apply_symm_apply]
        obtain ⟨a, b, d, ha, hb, rfl⟩ := hz
        refine ⟨r, hk, a, b, d, ha, hb, ?_⟩
        have hper : Function.Periodic (c i) ((⌊t - T₀⌋ : ℤ) : ℝ) := by
          have hone : Function.Periodic (c i) 1 := (hp.1 i).2.1
          simpa using hone.int_mul ⌊t - T₀⌋
        have ht : t = r + ((⌊t - T₀⌋ : ℤ) : ℝ) := by rw [hrdef, Int.fract]; ring
        have hcr : c i t = c i r := by rw [ht]; exact hper r
        have hvr : @Eq (E × ℝ) (curveVelocity (c i) univ t) (curveVelocity (c i) univ r) := by
          conv_lhs => rw [ht]
          exact curveVelocity_add_period
            ((contMDiffOn_univ.1 (hp.1 i).1.1).mdifferentiable (by simp)) hper r
        refine tangentPair_ext (congrArg Bundle.TotalSpace.proj hcr) ?_ ?_
        · exact congrArg (a • · : E × ℝ → E × ℝ) hvr
        · exact congrArg₂ (fun v w : E × ℝ => b • v + d • w)
            (congrArg (fun z => (z.2 : E × ℝ)) hcr) hvr
    · obtain ⟨j, t, ht, hz⟩ := mem_iUnion.1 hz
      have hr : t ∈ Icc (times s₀ τC τE (Sum.inl j) 0)
          (times s₀ τC τE (Sum.inl j) (Fin.last _)) := by
        simpa [times] using ht
      obtain ⟨k, hk⟩ := exists_mem_Icc_of_division (count_pos (rE := rE) (rC := rC) (Sum.inl j)) hr
      refine Or.inr (mem_iUnion.2 ⟨(pieceIndex rC rE).symm ⟨Sum.inl j, k⟩, ?_⟩)
      rw [hpiece, Equiv.apply_symm_apply]
      exact ⟨t, hk, hz⟩

/-- The vertices of the pieces off `A` are those of the drawing. -/
theorem webVertices_pieces (hp : IsWebParam n c e) (hT : IsCrossingDrawing A c e) :
    {q ∈ webVertices (pieces c e s₀ τC αC τE αE) | q.1 ∉ A} = webVertices e := by
  obtain ⟨f, -, hf, hfr⟩ := h.exists_outer hp
  ext q
  constructor
  · rintro ⟨⟨hi, x, rfl⟩, hA⟩
    rcases h.outer_or_mem hp x with ⟨j, hj, hb⟩ | hA'
    · refine ⟨hi, (j, x.2), ?_⟩
      rw [← (hf (j, x.2)).2.1, hfr x.1 x.2 j hj hb]
    · exact absurd hA' hA
  · rintro ⟨hi, x, rfl⟩
    exact ⟨⟨hi, f x, (hf x).2.1⟩, hT.end_notMem x⟩

/-- **The partner of an end over `A`.**  An end of a piece over `A` shares its point with exactly
one other, which continues it in the same direction on the other side of `A`. -/
theorem exists_partner (hp : IsWebParam n c e) (hT : IsCrossingDrawing A c e)
    {x : Fin (pieceNumber rC rE) × Bool}
    (hxA : (endFrame (pieces c e s₀ τC αC τE αE) x).proj.1 ∈ A) :
    ∃ y, y ≠ x ∧
    (∀ z, (endFrame (pieces c e s₀ τC αC τE αE) z).proj =
      (endFrame (pieces c e s₀ τC αC τE αE) x).proj ↔ z = x ∨ z = y) ∧
    (∃ a : ℝ, 0 < a ∧ endVelocity (pieces c e s₀ τC αC τE αE) y =
      a • endVelocity (pieces c e s₀ τC αC τE αE) x) ∧
    ∃ U ∈ 𝓝 (endFrame (pieces c e s₀ τC αC τE αE) x).proj.1, ∃ φ : S → ℝ, ContinuousOn φ U ∧
      A ∩ U = {z ∈ U | φ z = 0} ∧
      ((∀ᶠ t in 𝓝[Ioo 0 1] endTime x.2, 0 < φ (pieces c e s₀ τC αC τE αE x.1 t).proj.1) ∧
          (∀ᶠ t in 𝓝[Ioo 0 1] endTime y.2, φ (pieces c e s₀ τC αC τE αE y.1 t).proj.1 < 0) ∨
        (∀ᶠ t in 𝓝[Ioo 0 1] endTime x.2, φ (pieces c e s₀ τC αC τE αE x.1 t).proj.1 < 0) ∧
          ∀ᶠ t in 𝓝[Ioo 0 1] endTime y.2, 0 < φ (pieces c e s₀ τC αC τE αE y.1 t).proj.1) := by
  have hm : ∀ (β : CutCurve rC nE) d, times s₀ τC τE β d ∈
      Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)) := fun β d =>
    ⟨(h.times_mono β).monotone (Fin.zero_le _), (h.times_mono β).monotone (Fin.le_last _)⟩
  obtain ⟨y, s, hyb, hyβ, hyt, hys, hsd⟩ := h.exists_next hp hxA
  obtain ⟨hx1, hx2, hx3⟩ := h.endFrame_pieces hp x
  obtain ⟨hy1, hy2, hy3⟩ := h.endFrame_pieces hp y
  set β := (pieceIndex rC rE x.1).1 with hβ
  set T := times s₀ τC τE β (endIndex (pieceIndex rC rE x.1).2 x.2) with hTdef
  have hyb' : y ≠ x := by
    intro h'
    rw [h'] at hyb
    cases hb : x.2 <;> simp [hb] at hyb
  -- the data of the second piece are those of the first curve at the time `T + s`
  obtain ⟨hy1', a', ha', hy3'⟩ : (endFrame (pieces c e s₀ τC αC τE αE) y).proj =
      (curve c e β (T + s)).proj ∧ ∃ a' : ℝ, 0 < a' ∧
      endVelocity (pieces c e s₀ τC αC τE αE) y =
        a' • (show E × ℝ from curveVelocity (curve c e β) (domain β) (T + s)) := by
    revert hy1 hy3 hyt
    generalize pieceIndex rC rE y.1 = q at hyβ
    obtain ⟨β', k'⟩ := q
    simp only at hyβ
    subst hyβ
    intro hy1 hy3 hyt
    simp only at hyt hy1 hy3
    exact ⟨hy1.trans (congrArg (fun r => (curve c e β r).proj) hyt), _,
      sub_pos.2 (h.times_lt _ k'), hy3.trans (congrArg (fun r =>
        (times s₀ τC τE β k'.succ - times s₀ τC τE β k'.castSucc) •
          (show E × ℝ from curveVelocity (curve c e β) (domain β) r)) hyt)⟩
  have hproj : (endFrame (pieces c e s₀ τC αC τE αE) y).proj =
      (endFrame (pieces c e s₀ τC αC τE αE) x).proj := by
    rw [hy1', hx1, hys]
  have hvT : (show E × ℝ from curveVelocity (curve c e β) (domain β) (T + s)) =
      (show E × ℝ from curveVelocity (curve c e β) (domain β) T) := by
    rcases hsd with rfl | hd
    · rw [add_zero]
    · have hmd : ∀ β' : CutCurve rC nE, domain β' = univ →
          MDifferentiable 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) fun t => (curve c e β' t).proj := by
        rintro (j | i) hd'
        · have h2 : (2 : ℝ) ≤ 1 := (hd'.ge (mem_univ (2 : ℝ))).2
          linarith
        · exact (contMDiffOn_univ.1 (hp.1 i.1).1.1).mdifferentiable (by simp)
      have hv' := curveVelocity_add_period (hmd _ hd) hys T
      rw [hd]
      exact hv'
  refine ⟨y, hyb', fun z => ⟨fun hz => ?_, ?_⟩,
    ⟨a' / _, div_pos ha' (sub_pos.2 (h.times_lt β (pieceIndex rC rE x.1).2)), ?_⟩, ?_⟩
  · by_cases hb : z.2 = x.2
    · exact Or.inl (h.eq_of_same_side hp hT hb (by rw [hz]; exact hxA) hz)
    · refine Or.inr (h.eq_of_same_side hp hT ?_ (by rw [hz]; exact hxA) (hz.trans hproj.symm))
      rw [hyb]
      cases hbz : z.2 <;> cases hbx : x.2 <;> simp_all
  · rintro (rfl | rfl)
    · rfl
    · exact hproj
  · rw [hy3', hx3, hvT, smul_smul, div_mul_cancel₀]
    exact (sub_pos.2 (h.times_lt β _)).ne'
  · -- the two sides
    have hTA : (curve c e β T).proj.1 ∈ A := by rw [← hx1]; exact hxA
    have htr : IsCrossingAtB A (fun t => (curve c e β t).proj.1) T := by
      have key : ∀ (β' : CutCurve rC nE) (d : Fin (count rE β' + 1)),
          (curve c e β' (times s₀ τC τE β' d)).proj.1 ∈ A →
          IsCrossingAtB A (fun t => (curve c e β' t).proj.1) (times s₀ τC τE β' d) := by
        rintro (j | i) d hd
        · obtain ⟨h0, h1⟩ := ((h.mem_iff hp _ (hm _ d)).1 hd).2 j rfl
          have hd' : times s₀ τC τE (Sum.inl j) d ∈ Icc (0 : ℝ) 1 :=
            times_subset (Sum.inl j) (hm _ d)
          exact (hT.edge j _ ⟨lt_of_le_of_ne hd'.1 (Ne.symm h0), lt_of_le_of_ne hd'.2 h1⟩ hd).1
        · exact (hT.circle i.1 _ hd).1
      exact key β _ hTA
    obtain ⟨U, hU, φ, hφ, hAU, hsides⟩ := htr
    refine ⟨U, by rw [hx1]; exact hU, φ, hφ, hAU, ?_⟩
    have hL : ∀ (z : Fin (pieceNumber rC rE) × Bool) (P : ℝ → Prop),
        (z = x ∨ z = y) →
        (∀ᶠ r in if z.2 then 𝓝[<] T else 𝓝[>] T, P (φ (curve c e β r).proj.1)) →
        ∀ᶠ t in 𝓝[Ioo 0 1] endTime z.2,
          P (φ (pieces c e s₀ τC αC τE αE z.1 t).proj.1) := by
      intro z P hz hP
      obtain ⟨lo, hi, sh, hlh, hTz, hper, hev⟩ : ∃ lo hi sh : ℝ, lo < hi ∧
          T + sh = affineTime lo hi (endTime z.2) ∧ (∀ t, curve c e β (t + sh) = curve c e β t) ∧
          ∀ t, (pieces c e s₀ τC αC τE αE z.1 t).proj =
            (curve c e β (affineTime lo hi t)).proj := by
        rcases hz with rfl | rfl
        · exact ⟨_, _, 0, h.times_lt β (pieceIndex rC rE z.1).2,
            by cases hb : z.2 <;> simp [hTdef, affineTime, endTime, endIndex, hb],
            fun t => by rw [add_zero], fun t => rfl⟩
        · show ∃ lo hi sh : ℝ, lo < hi ∧ _ ∧ _ ∧
            ∀ t, (curve c e (pieceIndex rC rE z.1).1 _).proj = _
          revert hyt
          generalize pieceIndex rC rE z.1 = q at hyβ
          obtain ⟨β', k'⟩ := q
          simp only at hyβ
          subst hyβ
          intro hyt
          refine ⟨_, _, s, h.times_lt _ k', ?_, hys, fun t => rfl⟩
          rw [← hyt]
          cases z.2 <;> simp [affineTime, endTime, endIndex]
      have htend := tendsto_affineTime_side hlh hTz
      filter_upwards [htend.eventually hP] with t ht
      rw [hev t, ← sub_add_cancel (affineTime lo hi t) sh, hper]
      exact ht
    rcases hsides with ⟨hL', hR⟩ | ⟨hL', hR⟩ <;>
      cases hb : x.2
    · exact Or.inl ⟨hb ▸ hL x (0 < ·) (Or.inl rfl) (by simpa [hb] using hR),
        hL y (· < 0) (Or.inr rfl) (by simpa [hyb, hb] using hL')⟩
    · exact Or.inr ⟨hb ▸ hL x (· < 0) (Or.inl rfl) (by simpa [hb] using hL'),
        hL y (0 < ·) (Or.inr rfl) (by simpa [hyb, hb] using hR)⟩
    · exact Or.inr ⟨hb ▸ hL x (· < 0) (Or.inl rfl) (by simpa [hb] using hR),
        hL y (0 < ·) (Or.inr rfl) (by simpa [hyb, hb] using hL')⟩
    · exact Or.inl ⟨hb ▸ hL x (0 < ·) (Or.inl rfl) (by simpa [hb] using hL'),
        hL y (· < 0) (Or.inr rfl) (by simpa [hyb, hb] using hR)⟩

/-- **The pieces of a transverse drawing form a cut drawing.** -/
theorem isCutDrawing (hp : IsWebParam n c e) (hT : IsCrossingDrawing A c e)
    (hAi : A ⊆ I.interior S)
    (hfr : ∀ p, IsFramedCurve (pieces c e s₀ τC αC τE αE p) (Icc 0 1)) :
    IsCutDrawing A n (freeCircles rC c) (pieces c e s₀ τC αC τE αE) := by
  classical
  obtain ⟨f, hfinj, hf, hfout⟩ := h.exists_outer hp
  have hfree : ∀ i : Fin (freeNumber rC), ∀ t,
      (freeCircles rC c i t).proj.1 ∉ A := by
    intro i t hA
    set i' := (Fintype.equivFin {i : Fin nC // rC i = 0}).symm i
    have hper : Function.Periodic (c i'.1) 1 := (hp.1 i'.1).2.1
    have e1 : c i'.1 t = c i'.1 (s₀ i'.1 + Int.fract (t - s₀ i'.1)) := by
      conv_lhs => rw [show t = s₀ i'.1 + Int.fract (t - s₀ i'.1) +
        ((⌊t - s₀ i'.1⌋ : ℤ) : ℝ) * 1 by rw [Int.fract]; ring]
      exact hper.int_mul _ _
    have hA' : (c i'.1 t).proj.1 ∈ A := hA
    rw [e1] at hA'
    obtain ⟨k, -⟩ := (h.circle_iff i'.1 _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1 hA'
    exact (i'.2 ▸ k).elim0
  have hm : ∀ (β : CutCurve rC nE) d, times s₀ τC τE β d ∈
      Icc (times s₀ τC τE β 0) (times s₀ τC τE β (Fin.last _)) := fun β d =>
    ⟨(h.times_mono β).monotone (Fin.zero_le _), (h.times_mono β).monotone (Fin.le_last _)⟩
  have hmem : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      affineTime (times s₀ τC τE _ (pieceIndex rC rE p).2.castSucc)
      (times s₀ τC τE _ (pieceIndex rC rE p).2.succ) t ∈
      Icc (times s₀ τC τE _ (pieceIndex rC rE p).2.castSucc)
        (times s₀ τC τE _ (pieceIndex rC rE p).2.succ) := fun p t ht =>
    image_affineTime (h.times_lt _ _) ▸ mem_image_of_mem _ ht
  -- a time of division in a piece is one of its ends
  have hend : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      affineTime (times s₀ τC τE _ (pieceIndex rC rE p).2.castSucc)
        (times s₀ τC τE _ (pieceIndex rC rE p).2.succ) t ∈
        range (times s₀ τC τE (pieceIndex rC rE p).1) →
      t = 0 ∨ t = 1 := by
    intro p t ht hr
    have hpos := sub_pos.2 (h.times_lt _ (pieceIndex rC rE p).2)
    rcases eq_castSucc_or_eq_succ_of_mem_range (h.times_mono _) (hmem p t ht) hr with h' | h'
    · refine Or.inl ?_
      simp only [affineTime, add_eq_left, mul_eq_zero] at h'
      exact h'.resolve_right hpos.ne'
    · refine Or.inr (mul_right_cancel₀ hpos.ne' ?_)
      simp only [affineTime] at h'
      linarith
  have hcoef : ∀ β d, (curve c e β (times s₀ τC τE β d)).proj.1 ∈ A → ∃ r : ℝ, 0 < r ∧
      (show E × ℝ from (curve c e β (times s₀ τC τE β d)).2) - coeff αC αE β d •
        (show E × ℝ from curveVelocity (curve c e β) (domain β) (times s₀ τC τE β d)) =
          ((0 : E), r) := by
    have key : ∀ (w v : E × ℝ) (a r : ℝ), w = a • v + ((0 : E), r) → w - a • v = ((0 : E), r) :=
      fun w v a r hw => by rw [hw, add_sub_cancel_left]
    -- read the claim at a time with a known coefficient
    have main : ∀ β d (T a : ℝ), times s₀ τC τE β d = T → coeff αC αE β d = a →
        ∀ r : ℝ, @Eq (E × ℝ) (curve c e β T).2
          (a • (show E × ℝ from curveVelocity (curve c e β) (domain β) T) + ((0 : E), r)) →
        (show E × ℝ from (curve c e β (times s₀ τC τE β d)).2) - coeff αC αE β d •
          (show E × ℝ from curveVelocity (curve c e β) (domain β) (times s₀ τC τE β d)) =
            ((0 : E), r) := by
      rintro β d T a rfl rfl r hr
      exact key _ _ _ _ hr
    rintro (j | i) d hA
    · induction d using Fin.cases with
      | zero => exact absurd rfl (((h.mem_iff hp _ (hm _ _)).1 hA).2 j rfl).1
      | succ d =>
        induction d using Fin.lastCases with
        | last => exact absurd (arcDivision_last _) (((h.mem_iff hp _ (hm _ _)).1 hA).2 j rfl).2
        | cast k =>
          obtain ⟨r, hr, hr'⟩ := h.edge_coeff j k
          refine ⟨r, hr, main _ _ (τE j k) (αE j k) ?_ ?_ r hr'⟩
          · simp [times, arcDivision]
          · simp [coeff]
    · induction d using Fin.lastCases with
      | last =>
        obtain ⟨r, hr, hr'⟩ := h.circle_coeff i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩
        refine ⟨r, hr, main _ _ _ _ (times_inr_last i) (coeff_inr_last i) r ?_⟩
        refine ((congrArg (fun z => (z.2 : E × ℝ)) ((hp.1 i.1).2.1 _)).trans hr').trans ?_
        exact congrArg (fun v : E × ℝ => αC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩ • v + ((0 : E), r))
          (curveVelocity_add_period ((contMDiffOn_univ.1 (hp.1 i.1).1.1).mdifferentiable (by simp))
            (hp.1 i.1).2.1 _).symm
      | cast k =>
        obtain ⟨r, hr, hr'⟩ := h.circle_coeff i.1 k
        exact ⟨r, hr, main _ _ _ _ (times_inr_castSucc i k) (coeff_inr_castSucc i k) r hr'⟩
  have hcarrier : ∀ x, (endFrame (pieces c e s₀ τC αC τE αE) x).proj ∈
      Sigma.fst '' webFrames c e := by
    intro x
    rw [← h.webFrames_pieces hp]
    exact ⟨_, Or.inr (mem_iUnion.2 ⟨x.1, endTime x.2, endTime_mem_Icc x.2, 1, 1, 0, one_pos,
      one_pos, rfl⟩), rfl⟩
  have hoff : ∀ x, (endFrame (pieces c e s₀ τC αC τE αE) x).proj.1 ∉ A → ∃ j, f (j, x.2) = x :=
    fun x hx => by
      obtain ⟨j, hj, hb⟩ := (h.outer_or_mem hp x).resolve_right hx
      exact ⟨j, hfout x.1 x.2 j hj hb⟩
  have hdis := Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S))
  refine ⟨fun i => ⟨(hp.1 _).1, (hp.1 _).2.1, fun t => ⟨(hp.1 _).2.2 t, hfree i t⟩⟩,
    fun p => ⟨hfr p, fun t ht => ?_⟩, fun i i' t t' ht => ?_, fun i p t t' ht' he => ?_,
    fun p p' t ht t' ht' he => ?_, fun x hx => ?_, fun x y hx hy hc hh => ?_,
    fun x y hx hy hc hh => hT.heights _ (hcarrier x) _ (hcarrier y) hx hy hc hh,
    fun x hxi hxA => ?_, fun x hxA => ?_⟩
  · refine h.notMem_of_notMem_range hp _ (h.piece_subset _ _ (hmem p t (Ioo_subset_Icc_self ht)))
      fun hr => ?_
    rcases hend p t (Ioo_subset_Icc_self ht) hr with h0 | h0
    · exact ht.1.ne' h0
    · exact ht.2.ne h0
  · obtain ⟨hii, hk⟩ := hp.2.2.1 _ _ t t' ht
    exact ⟨(Fintype.equivFin _).symm.injective (Subtype.ext hii), hk⟩
  · have h1 := hmem p t' ht'
    have h2 := (h.piece_subset _ _).trans (times_subset _) h1
    revert he h1 h2
    show (freeCircles rC c i t).proj = (curve c e (pieceIndex rC rE p).1 _).proj → _
    generalize pieceIndex rC rE p = q
    obtain ⟨β, k⟩ := q
    rcases β with j | i'
    · exact fun he _ h2 => hp.2.2.2.1 _ j t _ h2 he
    · intro he _ _
      obtain ⟨hii, -⟩ := hp.2.2.1 _ _ t _ he
      exact i'.2 (hii ▸ ((Fintype.equivFin {i : Fin nC // rC i = 0}).symm i).2)
  · rcases eq_of_proj_eq hp hT (h.piece_subset _ _ (hmem p t ht))
      (h.piece_subset _ _ (hmem p' t' ht')) he with ⟨hβ, hTT⟩ | ⟨i, hi, hi', hTT⟩ |
      ⟨h0, h0', hint, -⟩
    · by_cases hpp : p = p'
      · subst hpp
        refine Or.inl ⟨rfl, ?_⟩
        simp only [affineTime, add_right_inj] at hTT
        exact mul_right_cancel₀ (sub_pos.2 (h.times_lt _ _)).ne' hTT
      · refine Or.inr ?_
        have hne : pieceIndex rC rE p ≠ pieceIndex rC rE p' := fun h' =>
          hpp ((pieceIndex rC rE).injective h')
        have e1 := hend p t ht
        have e2 := hend p' t' ht'
        have m1 := hmem p t ht
        have m2 := hmem p' t' ht'
        show (t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧ (curve c e _ _).proj.1 ∈ I.interior S
        revert hne e1 e2 m1 m2 hβ hTT
        generalize pieceIndex rC rE p = q
        generalize pieceIndex rC rE p' = q'
        obtain ⟨β, k⟩ := q
        obtain ⟨β', k'⟩ := q'
        rintro (rfl : β = β') hTT hne e1 e2 m1 m2
        simp only at hTT hne e1 e2 m1 m2 ⊢
        rw [← hTT] at m2 e2
        have hkk : k ≠ k' := fun h' => hne (h' ▸ rfl)
        obtain ⟨d, hd, hd0, hdl⟩ : ∃ d, _ = times s₀ τC τE β d ∧ d ≠ 0 ∧ d ≠ Fin.last _ := by
          rcases hkk.lt_or_gt with hlt | hlt
          · obtain ⟨g1, g2⟩ := succ_eq_castSucc_of_mem_Icc (h.times_mono β) hlt m1 m2
            exact ⟨k.succ, g1, Fin.succ_ne_zero _, g2 ▸ (Fin.castSucc_lt_last k').ne⟩
          · obtain ⟨g1, g2⟩ := succ_eq_castSucc_of_mem_Icc (h.times_mono β) hlt m2 m1
            exact ⟨k'.succ, g1, Fin.succ_ne_zero _, g2 ▸ (Fin.castSucc_lt_last k).ne⟩
        refine ⟨e1 (hd ▸ mem_range_self d), e2 (hd ▸ mem_range_self d), hAi ?_⟩
        rw [hd]
        refine (h.mem_iff hp β (hm β d)).2 ⟨mem_range_self d, ?_⟩
        rintro j rfl
        exact ⟨fun h' => hd0 ((h.times_mono _).injective (h'.trans (arcDivision_zero _).symm)),
          fun h' => hdl ((h.times_mono _).injective (h'.trans (arcDivision_last _).symm))⟩
    · refine Or.inr ⟨hend p t ht ?_, hend p' t' ht' ?_, (?_ : (curve c e _ _).proj.1 ∈ _)⟩
      · revert hi hTT
        generalize (pieceIndex rC rE p) = q
        obtain ⟨β, k⟩ := q
        rintro (rfl : β = Sum.inr i) hTT
        rcases hTT with ⟨g, -⟩ | ⟨g, -⟩ <;> exact ⟨_, g.symm⟩
      · revert hi' hTT
        generalize (pieceIndex rC rE p') = q
        obtain ⟨β, k⟩ := q
        rintro (rfl : β = Sum.inr i) hTT
        rcases hTT with ⟨-, g⟩ | ⟨-, g⟩ <;> exact ⟨_, g.symm⟩
      · revert hi
        generalize affineTime _ _ t = T
        intro hi
        rw [hi]
        exact (hp.1 i.1).2.2 T
    · exact Or.inr ⟨hend p t ht (by rcases h0 with g | g <;> exact ⟨_, g.symm⟩),
        hend p' t' ht' (by rcases h0' with g | g <;> exact ⟨_, g.symm⟩), hint⟩
  · rcases hx with hx | hx
    · obtain ⟨j, hj⟩ := hoff x fun hA => hdis (hAi hA) hx
      obtain ⟨-, h1, h2, -⟩ := hf (j, x.2)
      rw [hj] at h1 h2
      rw [h1] at hx
      obtain ⟨r, hr, hr'⟩ := hp.2.2.2.2.2.1 (j, x.2) hx
      exact ⟨r, hr, h2.trans hr'⟩
    · obtain ⟨h1, h2, -⟩ := h.endFrame_pieces hp x
      rw [h1] at hx
      obtain ⟨r, hr, hr'⟩ := hcoef _ _ hx
      exact ⟨r, hr, h2.trans hr'⟩
  · obtain ⟨j, hj⟩ := hoff x fun hA => hdis (hAi hA) hx
    obtain ⟨j', hj'⟩ := hoff y fun hA => hdis (hAi hA) hy
    generalize (j, x.2) = x₀ at hj
    generalize (j', y.2) = y₀ at hj'
    subst hj hj'
    simp only [(hf _).2.1] at hx hy hc hh
    rw [hp.2.2.2.2.2.2.1 _ _ hx hy hc hh]
  · obtain ⟨j, hj⟩ := hoff x hxA
    set x₀ : Fin nE × Bool := (j, x.2)
    rw [← hj, (hf _).2.1] at hxi hxA
    obtain ⟨hcard, hv⟩ := hp.2.2.2.2.2.2.2 x₀ hxi
    have hset : {y | (endFrame (pieces c e s₀ τC αC τE αE) y).proj =
        (endFrame (pieces c e s₀ τC αC τE αE) x).proj} =
        f '' {y | (endFrame e y).proj = (endFrame e x₀).proj} := by
      ext y
      rw [← hj]
      constructor
      · intro hy
        replace hy : (endFrame (pieces c e s₀ τC αC τE αE) y).proj = (endFrame e x₀).proj :=
          hy.trans (hf x₀).2.1
        obtain ⟨j', hj'⟩ := hoff y (by rw [hy]; exact hxA)
        refine ⟨(j', y.2), ?_, hj'⟩
        show (endFrame e (j', y.2)).proj = _
        rw [← (hf _).2.1, hj', hy]
      · rintro ⟨y', hy', rfl⟩
        exact (hf y').2.1.trans (hy'.trans (hf x₀).2.1.symm)
    refine ⟨by rw [hset, Set.ncard_image_of_injective _ hfinj]; exact hcard, fun y hy => ?_⟩
    obtain ⟨y', hy', rfl⟩ := hset.le hy
    obtain ⟨hb, hfy, hvel⟩ := hv y' hy'
    obtain ⟨hy2, hyp, hyf, ay, hay, hyv⟩ := hf y'
    obtain ⟨hx2, hxp, hxf, ax, hax, hxv⟩ := hf x₀
    rw [hj] at hx2 hxp hxf hxv
    refine ⟨hy2.trans hb, tangentBundle_ext hy ?_, ?_⟩
    · exact hyf.trans ((congrArg (fun z => (z.2 : E × ℝ)) hfy).trans hxf.symm)
    · rcases hvel with rfl | hvel
      · exact Or.inl hj
      · refine Or.inr fun a r ha hcon => hvel (a * ax / ay) (r / ay)
          (div_pos (mul_pos ha hax) hay) ?_
        rw [hyv, hxv, hxf, smul_smul] at hcon
        have := congrArg (fun v : E × ℝ => (1 / ay) • v) hcon
        simp only [smul_add, smul_smul, one_div_mul_cancel hay.ne', one_smul] at this
        rw [this]
        congr 1 <;> ring_nf
  · exact h.exists_partner hp hT hxA

end IsCrossingData

end Skein
