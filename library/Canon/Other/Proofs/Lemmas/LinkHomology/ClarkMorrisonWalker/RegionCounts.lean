import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BoundaryCurves
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SwitchCount

/-!
# Region degrees summed over sets of points

The seams of a surface between two states may be counted among its links, so that their sides
stay within the classes of points. Weights that give each class its degree then sum over a union
of classes to eight times its classes, less four times its boundary curves and its cut points.

## Main results

* `Canon.ClarkMorrisonWalker.stateSurface_seamJoin`,
  `Canon.ClarkMorrisonWalker.sum_weight_eq`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan LinkHomology Function Sum Relation DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {join : EndPoint D D' → EndPoint D D' → Prop}
  {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}

/-- The links and the two sides of each seam. -/
def seamJoin (mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B')
    (join : EndPoint D D' → EndPoint D D' → Prop) : EndPoint D D' → EndPoint D D' → Prop :=
  fun z z' => join z z' ∨ ∃ s, z = sidePoint (B := B) (B' := B') s ∧ z' = sidePoint (mate s.1, s.2)

theorem regionPoints_seam
    (s : BoundarySide (disorientedSmoothing D B) (disorientedSmoothing D' B')) :
    regionPoints B B' (seamJoin mate join) (sidePoint s) (sidePoint (mate s.1, s.2)) :=
  .rel _ _ (.inr (.inr ⟨_, _, isEndAt_iff.2 rfl, isEndAt_iff.2 rfl, .inr ⟨s, rfl, rfl⟩⟩))

/-- The classes are the least with edges, uncut oriented arcs and links. -/
theorem regionPoints_le_iff {t : Setoid (EndPoint D D')} :
    regionPoints B B' join ≤ t ↔
      ((∀ x, t (inl (.inl x)) (inl (.inl (D.edge x)))) ∧
        ∀ x, ¬IsDisorientedAt D B x.1 → t (inl (.inl x)) (inl (.inl (orientedPartner D x)))) ∧
      ((∀ x, t (inr (.inl x)) (inr (.inl (D'.edge x)))) ∧
        ∀ x, ¬IsDisorientedAt D' B' x.1 → t (inr (.inl x)) (inr (.inl (orientedPartner D' x)))) ∧
      ∀ z z', join z z' → t z z' := by
  have hl : ∀ {P Q}, cutSetoid D (IsDisorientedAt D B) P Q →
      regionPoints B B' join (inl P) (inl Q) := fun h =>
    .rel _ _ (.inl ⟨_, _, rfl, rfl, h⟩)
  have hr : ∀ {P Q}, cutSetoid D' (IsDisorientedAt D' B') P Q →
      regionPoints B B' join (inr P) (inr Q) := fun h =>
    .rel _ _ (.inr (.inl ⟨_, _, rfl, rfl, h⟩))
  refine ⟨fun h => ⟨⟨fun x => h (hl (cutSetoid_edge x)),
      fun x hx => h (hl (cutSetoid_orientedPartner hx))⟩,
    ⟨fun x => h (hr (cutSetoid_edge x)), fun x hx => h (hr (cutSetoid_orientedPartner hx))⟩,
    fun z z' hzz => h (.rel _ _ (.inr (.inr ⟨z, z', isEndAt_iff.2 rfl, isEndAt_iff.2 rfl, hzz⟩)))⟩,
    fun ⟨h₁, h₂, h₃⟩ e e' hee => ?_⟩
  induction hee with
  | rel e e' hee =>
    rcases hee with ⟨P, Q, hP, hQ, hc⟩ | ⟨P, Q, hP, hQ, hc⟩ | ⟨z, z', hz, hz', hc⟩
    · obtain rfl : e = inl P := by rcases e with e | e <;> simp_all [lowerEnd]
      obtain rfl : e' = inl Q := by rcases e' with e' | e' <;> simp_all [lowerEnd]
      exact ((cutSetoid_le_iff (s := Setoid.comap inl t)).2 h₁) hc
    · obtain rfl : e = inr P := by rcases e with e | e <;> simp_all [upperEnd]
      obtain rfl : e' = inr Q := by rcases e' with e' | e' <;> simp_all [upperEnd]
      exact ((cutSetoid_le_iff (s := Setoid.comap inr t)).2 h₂) hc
    · obtain rfl := isEndAt_iff.1 hz
      obtain rfl := isEndAt_iff.1 hz'
      exact h₃ _ _ hc
  | refl e => exact t.refl e
  | symm e e' _ ih => exact t.symm ih
  | trans e e' e'' _ _ ih ih' => exact t.trans ih ih'

/-- The curves are the least classes with edges, uncut oriented arcs and the sides of seams. -/
theorem curvePoints_le_iff
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    {t : Setoid (EndPoint D D')} :
    curvePoints B B' mate ≤ t ↔
      ((∀ x, t (inl (.inl x)) (inl (.inl (D.edge x)))) ∧
        ∀ x, ¬IsDisorientedAt D B x.1 → t (inl (.inl x)) (inl (.inl (orientedPartner D x)))) ∧
      ((∀ x, t (inr (.inl x)) (inr (.inl (D'.edge x)))) ∧
        ∀ x, ¬IsDisorientedAt D' B' x.1 → t (inr (.inl x)) (inr (.inl (orientedPartner D' x)))) ∧
      ∀ s, t (sidePoint (B := B) (B' := B') s) (sidePoint (mate s.1, s.2)) := by
  refine ⟨fun ht => ⟨⟨fun x => ht (.rel _ _ (.inl (cutSetoid_edge x))),
      fun x hx => ht (.rel _ _ (.inl (cutSetoid_orientedPartner hx)))⟩,
    ⟨fun x => ht (.rel _ _ (.inl (cutSetoid_edge x))),
      fun x hx => ht (.rel _ _ (.inl (cutSetoid_orientedPartner hx)))⟩,
    fun s => ht (curvePoints_mate h s)⟩, fun ⟨h₁, h₂, h₃⟩ e e' hee => ?_⟩
  induction hee with
  | rel e e' hee =>
    rcases e with P | P <;> rcases e' with Q | Q
    · rcases hee with hc | ⟨m, m', b, e, rfl, rfl⟩
      · exact ((cutSetoid_le_iff (s := Setoid.comap inl t)).2 h₁) hc
      · exact (congrArg (fun o => t (sidePoint (inl m, b)) (sidePoint (o, b))) e).mp
          (h₃ (inl m, b))
    · obtain ⟨m, m', b, e, rfl, rfl⟩ := hee
      exact (congrArg (fun o => t (sidePoint (inl m, b)) (sidePoint (o, b))) e).mp (h₃ (inl m, b))
    · exact hee.elim
    · rcases hee with hc | ⟨m, m', b, e, rfl, rfl⟩
      · exact ((cutSetoid_le_iff (s := Setoid.comap inr t)).2 h₂) hc
      · exact (congrArg (fun o => t (sidePoint (inr m, b)) (sidePoint (o, b))) e).mp
          (h₃ (inr m, b))
  | refl e => exact t.refl e
  | symm e e' _ ih => exact t.symm ih
  | trans e e' e'' _ _ ih ih' => exact t.trans ih ih'

variable (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
include h

theorem curvePoints_le_regionPoints :
    curvePoints B B' mate ≤ regionPoints B B' (seamJoin mate join) :=
  (curvePoints_le_iff h).2 ⟨(regionPoints_le_iff.1 le_rfl).1, (regionPoints_le_iff.1 le_rfl).2.1,
    regionPoints_seam⟩

/-- Counting the seams among the links changes no surface. -/
theorem stateSurface_seamJoin : stateSurface h (seamJoin mate join) = stateSurface h join := by
  unfold stateSurface DisorientedSurface.ofLinks
  congr 1
  funext u
  ext v
  simp only [DisorientedSurface.linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro huv
  · induction huv with
    | rel u v huv =>
      rcases huv with huv | ⟨p, q, a, b, hpq, ha, hb, rfl, rfl⟩
      · exact .rel _ _ (.inl huv)
      rcases hpq with hpq | ⟨s, rfl, rfl⟩
      · exact .rel _ _ (.inr ⟨p, q, a, b, hpq, ha, hb, rfl, rfl⟩)
      · exact EqvGen.mono (fun _ _ => Or.inl) _ _
          ((curvePoints_iff h ha hb).1 (curvePoints_mate h s))
    | refl u => exact .refl u
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'
  · refine EqvGen.mono (fun u v huv => ?_) _ _ huv
    exact huv.imp id fun ⟨p, q, a, b, hpq, hab⟩ => ⟨p, q, a, b, .inl hpq, hab⟩

/-- A slot at a cut crossing of either end. -/
def IsCutPoint (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    EndPoint D D' → Prop :=
  Sum.elim (Sum.elim (fun x => IsDisorientedAt D B x.1) fun _ => False)
    (Sum.elim (fun x => IsDisorientedAt D' B' x.1) fun _ => False)

omit h in
theorem sidePoint_injective : Injective (sidePoint (B := B) (B' := B')) := by
  rintro ⟨m | m, b⟩ ⟨m' | m', b'⟩ e <;> simp only [sidePoint, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at e
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (markSlot_injective (a₁ := (m, b)) (a₂ := (m', b')) e)
    rfl

omit h in
theorem exists_sidePoint_iff {z : EndPoint D D'} :
    (∃ s, sidePoint (B := B) (B' := B') s = z) ↔ IsCutPoint B B' z := by
  constructor
  · rintro ⟨⟨m | m, b⟩, rfl⟩ <;> exact m.1.2
  · rcases z with (x | i) | (x | i) <;> intro hz
    · obtain ⟨⟨m, b⟩, e⟩ := exists_markSlot hz
      exact ⟨(inl m, b), congrArg (fun v => Sum.inl (Sum.inl v)) e⟩
    · exact hz.elim
    · obtain ⟨⟨m, b⟩, e⟩ := exists_markSlot hz
      exact ⟨(inr m, b), congrArg (fun v => Sum.inr (Sum.inl v)) e⟩
    · exact hz.elim

/-- Weights that give each class its degree, summed over a union of classes. -/
theorem sum_weight_eq {w : EndPoint D D' → ℤ}
    (hw : ∀ K, classWeight (regionPoints B B' (seamJoin mate join)) w K =
      regionDegree (mate := mate) (seamJoin mate join) K)
    {S : Finset (EndPoint D D')}
    (hS : ∀ u v, regionPoints B B' (seamJoin mate join) u v → u ∈ S → v ∈ S) :
    ∑ e ∈ S, w e = 8 * (classCount (regionPoints B B' (seamJoin mate join)) S : ℤ) -
      4 * classCount (curvePoints B B' mate) S - (S.filter (IsCutPoint B B')).card := by
  set J := regionPoints B B' (seamJoin mate join)
  set C := curvePoints B B' mate
  set Q := S.image (Quotient.mk J)
  have hfib : ∀ K ∈ Q, S.filter (fun e => Quotient.mk J e = K) =
      Finset.univ.filter fun e => Quotient.mk J e = K := fun K hK => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hK
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun he => ⟨hS u e (J.symm (Quotient.exact he)) hu, he⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk J) (t := Q)
    fun e he => Finset.mem_image_of_mem _ he]
  rw [Finset.sum_congr rfl fun K hK => (congrArg (fun X => Finset.sum X w) (hfib K hK)).trans
    (hw K)]
  have hC : ∑ K ∈ Q, ((Finset.univ.filter fun z => Quotient.mk J z = K).image
      (Quotient.mk C)).card = classCount C S := by
    rw [classCount, Finset.card_eq_sum_card_fiberwise (t := Q)
      (f := Quotient.map' id fun _ _ hzz => curvePoints_le_regionPoints h hzz)
      (fun c hc => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
        exact Finset.mem_image_of_mem _ hu)]
    refine Finset.sum_congr rfl fun K hK => congrArg Finset.card (Finset.ext fun c => ?_)
    rw [← hfib K hK]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hK⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, hK⟩
    · rintro ⟨⟨u, hu, rfl⟩, hK⟩
      exact ⟨u, ⟨hu, hK⟩, rfl⟩
  have hP : ∑ K ∈ Q, (Finset.univ.filter fun s : BoundarySide (disorientedSmoothing D B)
      (disorientedSmoothing D' B') => Quotient.mk J (sidePoint s) = K).card =
      (S.filter (IsCutPoint B B')).card := by
    have hmem : ∀ s, Quotient.mk J (sidePoint (B := B) (B' := B') s) ∈ Q ↔
        sidePoint (B := B) (B' := B') s ∈ S := fun s => by
      refine ⟨fun hs => ?_, Finset.mem_image_of_mem _⟩
      obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hs
      exact hS u _ (Quotient.exact e) hu
    have himg : (Finset.univ.filter fun s : BoundarySide (disorientedSmoothing D B)
        (disorientedSmoothing D' B') => sidePoint s ∈ S).image sidePoint =
        S.filter (IsCutPoint B B') := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        ← exists_sidePoint_iff]
      exact ⟨fun ⟨s, hs, e⟩ => ⟨e ▸ hs, s, e⟩, fun ⟨hz, s, e⟩ => ⟨s, e.symm ▸ hz, e⟩⟩
    rw [← himg, Finset.card_image_of_injective _ sidePoint_injective,
      Finset.card_eq_sum_card_fiberwise (t := Q) (f := fun s => Quotient.mk J (sidePoint s))
        fun s hs => (hmem s).2 (Finset.mem_filter.1 hs).2]
    refine Finset.sum_congr rfl fun K hK => congrArg Finset.card (Finset.ext fun s => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => ⟨(hmem s).1 (e ▸ hK), e⟩, And.right⟩
  unfold regionDegree
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    ← Nat.cast_sum, ← Nat.cast_sum, hC, hP, nsmul_eq_mul]
  show 4 * ((classCount J S : ℤ) * 2 - classCount C S) - _ = _
  ring

end Canon.ClarkMorrisonWalker
