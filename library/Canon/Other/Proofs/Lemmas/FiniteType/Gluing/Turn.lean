import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapGlue
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CircleSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal

/-!
# The glued value respects the relations of caps and cups

Where the circle turns from an upward strand to a downward one, horizontal chord combinations
killed by the cap give zero in the unframed glued value, in front of any chord diagrams.
Likewise at a cup.

## Main results

* `Canon.FiniteType.ChordSum.glueUnframed_cap_eq_zero`
* `Canon.FiniteType.ChordSum.glueUnframed_cup_eq_zero`
* `Canon.FiniteType.ChordSeries.glueUnframed_capEq`, `glueUnframed_cupEq`
-/

noncomputable section

namespace Canon.FiniteType

open Gluing HorizontalChordAlgebra StrandBlocks

variable {R : Type*} [CommRing R] {m i j n : ℕ} {p : Fin 1 → List (Fin m × Bool)}
  {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

namespace FramedChordSpace

/-- The product of the classes of two families of words is the class of their juxtaposition. -/
theorem stack_classOf' {v : (Skeleton.strands m).Component → List α}
    {v' : (Skeleton.strands m).Component → List β} (hi : Fintype.card α = i)
    (hj : Fintype.card β = j) (hv : ∀ a, ∑ c, (v c).count a = 2)
    (hv' : ∀ a, ∑ c, (v' c).count a = 2) :
    stack (ChordWord.classOf R i v) (ChordWord.classOf R j v') =
      ChordWord.classOf R (i + j) fun c => (v' c).map .inr ++ (v c).map (.inl : α → α ⊕ β) := by
  have ea : ChordWord.classOf R i v =
      ChordWord.classOf R i fun c => (v c).map (Fintype.equivFinOfCardEq hi) :=
    ChordWord.classOf_congr _ fun c => .refl _
  have eb : ChordWord.classOf R j v' =
      ChordWord.classOf R j fun c => (v' c).map (Fintype.equivFinOfCardEq hj) :=
    ChordWord.classOf_congr _ fun c => .refl _
  rw [ea, eb]
  refine (stack_classOf
    ((⟨v, hv⟩ : ChordWord _ α).relabel (Fintype.equivFinOfCardEq hi)).count_eq_two
    ((⟨v', hv'⟩ : ChordWord _ β).relabel (Fintype.equivFinOfCardEq hj)).count_eq_two).trans ?_
  exact (ChordWord.classOf_congr ((Fintype.equivFinOfCardEq hi).sumCongr
    (Fintype.equivFinOfCardEq hj)) fun c => .of_eq (by simp [List.map_map, Function.comp_def])).symm

end FramedChordSpace

namespace Gluing

/-- The circle runs up the strand `b` and then down the strand `a`. -/
def IsCircleCap (p : Fin 1 → List (Fin m × Bool)) (b a : Fin m) : Prop :=
  ∃ Q, p 0 ~r (b, true) :: (a, false) :: Q

/-- The circle runs down the strand `a` and then up the strand `b`. -/
def IsCircleCup (p : Fin 1 → List (Fin m × Bool)) (a b : Fin m) : Prop :=
  ∃ Q, p 0 ~r (a, false) :: (b, true) :: Q

/-- Families of words that differ only at a turn, where they read the same, have classes with
signs given by their numbers of ends on the downward strand. -/
theorem glueClass_turn (hp : IsGluing p) {s t : Fin m} {bs bt : Bool} {Q : List (Fin m × Bool)}
    (h : p 0 ~r (s, bs) :: (t, bt) :: Q) (v v' : (Skeleton.strands m).Component → List α)
    (hoff : ∀ r, r ≠ s → r ≠ t → v (.inr r) = v' (.inr r))
    (hturn : piece v (s, bs) ++ piece v (t, bt) = piece v' (s, bs) ++ piece v' (t, bt))
    (hsign : ((if bs then 1 else (-1) ^ (v (.inr s)).length) *
        (if bt then 1 else (-1) ^ (v (.inr t)).length) : ℤ) =
      -((if bs then 1 else (-1) ^ (v' (.inr s)).length) *
        (if bt then 1 else (-1) ^ (v' (.inr t)).length))) :
    glueClass R n p v + glueClass R n p v' = 0 := by
  have hnd : (((s, bs) :: (t, bt) :: Q).map Prod.fst).Nodup :=
    (h.perm.map Prod.fst).nodup_iff.1 (hp.nodup 0)
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨-, hs⟩, ht, -⟩ := hnd
  have hQ : ∀ z ∈ Q, v (.inr z.1) = v' (.inr z.1) := fun z hz => hoff _
    (fun e => hs (e ▸ List.mem_map_of_mem hz)) fun e => ht (e ▸ List.mem_map_of_mem hz)
  have hflat : Q.flatMap (piece v) = Q.flatMap (piece v') :=
    List.flatMap_congr fun z hz => by simp [piece, hQ z hz]
  have hs' : glueSign p v = -glueSign p v' := by
    rw [glueSign_circle, glueSign_circle, (h.perm.map _).prod_eq, (h.perm.map _).prod_eq]
    simp only [List.map_cons, List.prod_cons]
    rw [List.map_congr_left (l := Q) (f := fun z => if z.2 then (1 : ℤ) else
      (-1) ^ (v (.inr z.1)).length) fun z hz => by rw [hQ z hz]]
    rw [← mul_assoc, ← mul_assoc, hsign, neg_mul]
  have hw : ChordWord.classOf R n
        (fun _ : Skeleton.circle.Component => (p 0).flatMap (piece v)) =
      ChordWord.classOf R n fun _ : Skeleton.circle.Component => (p 0).flatMap (piece v') := by
    refine ChordWord.classOf_congr_order fun c => ?_
    rcases c with c | c
    · refine (isRotated_flatMap h _).trans (List.IsRotated.trans ?_ (isRotated_flatMap h _).symm)
      simp only [List.flatMap_cons, hflat, ← List.append_assoc, hturn]
      rfl
    · exact c.elim0
  rw [glueClass_circle, glueClass_circle, hs', hw, neg_smul, neg_add_cancel]

/-- A chord whose two ends meet at a turn gives zero without framing. -/
theorem toCircle_glueClass_eq_zero {s t : Fin m} {bs bt : Bool} {Q : List (Fin m × Bool)}
    (h : p 0 ~r (s, bs) :: (t, bt) :: Q) (v : (Skeleton.strands m).Component → List α) (q : α)
    (A B : List α) (hs : piece v (s, bs) = A ++ [q]) (ht : piece v (t, bt) = q :: B) :
    StrandLoop.toCircle n (glueClass R n p v) = 0 := by
  rw [glueClass_circle, map_zsmul, StrandLoop.toCircle_classOf_cons_cons n q
    (r := B ++ Q.flatMap (piece v) ++ A) ((isRotated_flatMap h _).trans (by
      simp only [List.flatMap_cons, hs, ht]
      simpa using List.isRotated_append (l := A)
        (l' := q :: q :: (B ++ Q.flatMap (piece v))))), smul_zero]

end Gluing

namespace ChordSum

open FramedChordSpace ChordWord

/-- A horizontal chord between two strands as a diagram. -/
theorem toChordAlgebra_chord {a b : Fin m} (h : a ≠ b) :
    toChordAlgebra (chord a b : HorizontalChordAlgebra R m) =
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) 1
        (classOf R 1 (ChordWord.singleChord a b).word) := by
  rw [toChordAlgebra, lift_chord, horizontalChord, ChordSeries.chordFamily, if_neg h,
    ← ChordSeries.lof_component, ChordSeries.component_singleChord, classOf_word_fin]

/-- Products of horizontal chords avoiding two strands are zero or diagrams without ends on
them. -/
theorem exists_word_of_avoiding {a b : Fin m} {u : List (Fin m × Fin m)}
    (hu : ∀ e ∈ u, e.1 ∈ avoiding a b ∧ e.2 ∈ avoiding a b) :
    toChordAlgebra (chordWordProd R u) = 0 ∨ ∃ (i : ℕ) (w : ChordWord (Skeleton.strands m) (Fin i)),
      w.word (.inr a) = [] ∧ w.word (.inr b) = [] ∧
        toChordAlgebra (chordWordProd R u) =
          DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) i (classOf R i w.word) := by
  induction u with
  | nil =>
    refine .inr ⟨0, ChordWord.empty _, rfl, rfl, ?_⟩
    rw [chordWordProd, List.map_nil, List.prod_nil, map_one, classOf_word_fin]
    rfl
  | cons e u ih =>
    obtain ⟨he, hu⟩ := List.forall_mem_cons.1 hu
    rw [chordWordProd, List.map_cons, List.prod_cons, map_mul, ← chordWordProd]
    rcases ih hu with h0 | ⟨i, w, ha, hb, hw⟩
    · exact .inl (by rw [h0, mul_zero])
    rcases eq_or_ne e.1 e.2 with heq | heq
    · exact .inl (by rw [heq, chord_self, map_zero, zero_mul])
    refine .inr ⟨1 + i, ((ChordWord.singleChord e.1 e.2).stack w).relabel finSumFinEquiv,
      ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := he
      rw [mem_avoiding] at h1 h2
      simp [ChordWord.relabel, ChordWord.stack, ChordWord.singleChord, ha, h1.1.symm, h2.1.symm]
    · obtain ⟨h1, h2⟩ := he
      rw [mem_avoiding] at h1 h2
      simp [ChordWord.relabel, ChordWord.stack, ChordWord.singleChord, hb, h1.2.symm, h2.2.symm]
    · rw [toChordAlgebra_chord heq, hw, classOf_word_fin, classOf_word_fin, classOf_word_fin]
      refine (DirectSum.of_mul_of _ _).trans ?_
      show DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) (1 + i) (stack _ _) = _
      rw [stack_ofDiagram, ChordDiagram.stack_mk, ChordWord.diagram_eq_mk _ _ finSumFinEquiv]

end ChordSum

namespace ChordSum

open FramedChordSpace ChordWord

variable {a b : Fin m}

/-- The value of three diagrams one above the other. -/
theorem glueUnframed_triple (hp : IsGluing p) {u x : ℕ}
    (U : ChordWord (Skeleton.strands m) (Fin u)) (s t : Fin m)
    (X : ChordWord (Skeleton.strands m) (Fin x)) :
    glueUnframed (R := R) hp
      (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) u (classOf R u U.word) *
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) 1
          (classOf R 1 (singleChord s t).word) *
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) x (classOf R x X.word)) =
      StrandLoop.toCircle (u + 1 + x) (glueClass R (u + 1 + x) p fun c =>
        (X.word c).map (Sum.inr : Fin x → (Fin u ⊕ Fin 1) ⊕ Fin x) ++
          (((singleChord s t).word c).map Sum.inr ++ (U.word c).map Sum.inl).map Sum.inl) := by
  rw [show DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) u (classOf R u U.word) *
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) 1
        (classOf R 1 (singleChord s t).word) =
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) (u + 1)
        (stack (classOf R u U.word) (classOf R 1 (singleChord s t).word)) from
    DirectSum.of_mul_of _ _]
  refine (congrArg (glueUnframed hp)
    (DirectSum.of_mul_of (A := fun n => FramedChordSpace R (Skeleton.strands m) n) _ _)).trans
    ((glueUnframed_lof hp _).trans ?_)
  refine congrArg _ ?_
  have hC := (singleChord (m := m) s t).count_eq_two
  rw [show (GradedMonoid.GMul.mul (stack (classOf R u U.word)
      (classOf R 1 (singleChord s t).word)) (classOf R x X.word) :
      FramedChordSpace R (Skeleton.strands m) (u + 1 + x)) =
      stack (stack (classOf R u U.word) (classOf R 1 (singleChord s t).word))
        (classOf R x X.word) from rfl,
    stack_classOf' (Fintype.card_fin _) (Fintype.card_fin _) U.count_eq_two hC]
  refine (congrArg (glue hp) (stack_classOf' (by simp) (Fintype.card_fin _)
    (U.stack (singleChord s t)).count_eq_two X.count_eq_two)).trans ?_
  exact glue_classOf hp _ (by simp) ((U.stack (singleChord s t)).stack X).count_eq_two

/-- A statement linear in a chord series needs only be shown on diagrams. -/
theorem linearMap_eq_zero {M : Type*} [AddCommGroup M] [Module R M] (f : ChordSum R m →ₗ[R] M)
    (h : ∀ (i : ℕ) (w : ChordWord (Skeleton.strands m) (Fin i)),
      f (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) i (classOf R i w.word)) = 0) :
    f = 0 := by
  refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [LinearMap.comp_apply, ← classOf_word_fin, h i w]
    rfl
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

/-- At a cap, combinations killed by the cap give zero below chords that avoid it. -/
theorem glueUnframed_cap_eq_zero (hp : IsGluing p) (h : IsCircleCap p b a)
    {z : HorizontalChordAlgebra R m} (hz : z ∈ capSubmodule (R := R) a b) (y : ChordSum R m) :
    glueUnframed hp (toChordAlgebra z * y) = 0 := by
  obtain ⟨Q, hQ⟩ := h
  have hab : a ≠ b := fun e => by
    have := (hQ.perm.map Prod.fst).nodup_iff.1 (hp.nodup 0)
    simp [e] at this
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨q, hq, c, hc, w, rfl⟩ := hz
    rw [map_mul toChordAlgebra, map_mul toChordAlgebra, mul_assoc _ (toChordAlgebra w) y]
    generalize toChordAlgebra w * y = X
    refine chordsInside_induction (glueUnframed hp ∘ₗ LinearMap.mulRight R X ∘ₗ
      LinearMap.mulRight R (toChordAlgebra c) ∘ₗ toChordAlgebra.toLinearMap) 0 (fun u hu => ?_) hq
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, LinearMap.zero_apply]
    rcases exists_word_of_avoiding (R := R) hu with h0 | ⟨i, U, hUa, hUb, hU⟩
    · simp [h0]
    rw [hU]
    refine LinearMap.congr_fun (linearMap_eq_zero (glueUnframed hp ∘ₗ LinearMap.mulLeft R
      (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) i (classOf R i U.word) *
        toChordAlgebra c))
      fun x W => ?_) X
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rcases hc with rfl | ⟨k, hk, rfl⟩
    · rw [toChordAlgebra_chord hab, glueUnframed_triple]
      refine toCircle_glueClass_eq_zero hQ _ (.inl (.inr 0)) ((W.word (.inr b)).map .inr)
        ((W.word (.inr a)).map .inr).reverse ?_ ?_ <;>
        simp [piece, singleChord, hUa, hUb, hab, hab.symm]
    · rw [mem_avoiding] at hk
      rw [map_add, mul_add, add_mul, map_add, toChordAlgebra_chord hk.1, toChordAlgebra_chord hk.2,
        glueUnframed_triple, glueUnframed_triple, ← map_add]
      rw [glueClass_turn hp hQ _ _ (fun r hrb hra => by simp [singleChord, hrb, hra])
        (by simp [piece, singleChord, hUa, hUb, hab, hab.symm, hk.1.symm, hk.2.symm])
        (by simp [singleChord, hUa, hab, hk.1.symm, pow_succ])]
      exact map_zero _
  | zero => simp
  | add u v _ _ hu hv => simp [add_mul, hu, hv]
  | smul r u _ hu => simp [hu]

/-- At a cup, combinations killed by the cup give zero above chords and diagrams that avoid
it. -/
theorem glueUnframed_cup_eq_zero (hp : IsGluing p) (h : IsCircleCup p a b)
    {z : HorizontalChordAlgebra R m} (hz : z ∈ cupSubmodule (R := R) a b) (y : ChordSum R m)
    {k : ℕ} (W : ChordWord (Skeleton.strands m) (Fin k)) (hWa : W.word (.inr a) = [])
    (hWb : W.word (.inr b) = []) :
    glueUnframed hp (y * toChordAlgebra z *
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) k (classOf R k W.word)) = 0 := by
  obtain ⟨Q, hQ⟩ := h
  have hab : a ≠ b := fun e => by
    have := (hQ.perm.map Prod.fst).nodup_iff.1 (hp.nodup 0)
    simp [e] at this
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨q, hq, c, hc, w, rfl⟩ := hz
    rw [map_mul toChordAlgebra, map_mul toChordAlgebra, ← mul_assoc y, ← mul_assoc y]
    generalize y * toChordAlgebra w = X
    refine chordsInside_induction (glueUnframed hp ∘ₗ LinearMap.mulRight R
      (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) k (classOf R k W.word)) ∘ₗ
      LinearMap.mulLeft R (X * toChordAlgebra c) ∘ₗ toChordAlgebra.toLinearMap) 0
      (fun u hu => ?_) hq
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply]
    rcases exists_word_of_avoiding (R := R) hu with h0 | ⟨i, U, hUa, hUb, hU⟩
    · simp [h0]
    obtain ⟨V, hVa, hVb, hV⟩ : ∃ V : ChordWord (Skeleton.strands m) (Fin (i + k)),
        V.word (.inr a) = [] ∧ V.word (.inr b) = [] ∧
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) i (classOf R i U.word) *
          DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) k (classOf R k W.word) =
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) (i + k)
          (classOf R (i + k) V.word) := by
      refine ⟨(U.stack W).relabel finSumFinEquiv, ?_, ?_, ?_⟩
      · simp [ChordWord.relabel, ChordWord.stack, hUa, hWa]
      · simp [ChordWord.relabel, ChordWord.stack, hUb, hWb]
      · rw [classOf_word_fin, classOf_word_fin, classOf_word_fin]
        refine (DirectSum.of_mul_of _ _).trans ?_
        show DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) (i + k) (stack _ _) = _
        rw [stack_ofDiagram, ChordDiagram.stack_mk, ChordWord.diagram_eq_mk _ _ finSumFinEquiv]
    rw [hU, mul_assoc, hV]
    refine LinearMap.congr_fun (linearMap_eq_zero (glueUnframed hp ∘ₗ LinearMap.mulRight R
      (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) (i + k)
        (classOf R (i + k) V.word)) ∘ₗ LinearMap.mulRight R (toChordAlgebra c)) fun x X => ?_) X
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rcases hc with rfl | ⟨r, hr, rfl⟩
    · rw [toChordAlgebra_chord hab, glueUnframed_triple]
      refine toCircle_glueClass_eq_zero hQ _ (.inl (.inr 0))
        ((X.word (.inr a)).map fun q => .inl (.inl q)).reverse
        ((X.word (.inr b)).map fun q => .inl (.inl q)) ?_ ?_ <;>
        simp [piece, singleChord, hVa, hVb, hab, hab.symm]
    · rw [mem_avoiding] at hr
      rw [map_add, mul_add, add_mul, map_add, toChordAlgebra_chord hr.1, toChordAlgebra_chord hr.2,
        glueUnframed_triple, glueUnframed_triple, ← map_add]
      rw [glueClass_turn hp hQ _ _ (fun r hrb hra => by simp [singleChord, hrb, hra])
        (by simp [piece, singleChord, hVa, hVb, hab, hab.symm, hr.1.symm, hr.2.symm])
        (by simp [singleChord, hVa, hab, hr.1.symm, pow_succ])]
      exact map_zero _
  | zero => simp
  | add u v _ _ hu hv => simp [mul_add, add_mul, hu, hv]
  | smul r u _ hu => simp [hu]

end ChordSum

namespace ChordSeries

variable {a b : Fin m}

/-- Series congruent at a cap give the same glued value in front of any series. -/
theorem glueUnframed_capEq (hp : IsGluing p) (h : IsCircleCap p b a)
    {u v : gradedCompletion (degree R m)} (huv : CapEq a b u v) (y : ChordSeries R m) :
    glueUnframed hp (toChordSeries u * y) = glueUnframed hp (toChordSeries v * y) := by
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_glueUnframed, gradedComponent_glueUnframed, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, toChordSeries, GradedCompletion.component_map,
    GradedCompletion.component_map, ← map_sub]
  exact ChordSum.glueUnframed_cap_eq_zero hp h (huv _) _

/-- Series congruent at a cup give the same glued value behind any series and in front of those
on strands that avoid the cup. -/
theorem glueUnframed_cupEq (hp : IsGluing p) (h : IsCircleCup p a b) {k : ℕ} (ι : Fin k ↪ Fin m)
    (ha : ∀ i, ι i ≠ a) (hb : ∀ i, ι i ≠ b) {u v : gradedCompletion (degree R m)}
    (huv : CupEq a b u v) (y : ChordSeries R m) (w : ChordSeries R k) :
    glueUnframed hp (y * toChordSeries u * extendStrands ι w) =
      glueUnframed hp (y * toChordSeries v * extendStrands ι w) := by
  refine GradedCompletion.ext fun n => ?_
  rw [gradedComponent_glueUnframed, gradedComponent_glueUnframed, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul, Finset.sum_mul,
    Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← mul_sub, toChordSeries,
    GradedCompletion.component_map, GradedCompletion.component_map, ← map_sub,
    ← lof_component (extendStrands ι w), component_extendStrands]
  induction component R k r.2 w using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨W, rfl⟩ := ChordDiagram.mk_surjective D
    rw [FramedChordSpace.extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
      ← ChordWord.classOf_word_fin]
    refine ChordSum.glueUnframed_cup_eq_zero hp h (huv _) _ _ ?_ ?_
    · simp [ChordWord.extendStrands, ChordWord.extendWord, ha]
    · simp [ChordWord.extendStrands, ChordWord.extendWord, hb]
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, mul_add, map_add, hx, hy, add_zero]
  | smul c x hx => rw [map_smul, map_smul, mul_smul_comm, map_smul, hx, smul_zero]

end ChordSeries

end Canon.FiniteType
