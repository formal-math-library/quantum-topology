import Canon.Other.Proofs.DiagramAlgebra.KLR.Projective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerreClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.DiagramSummand
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.KLRStrands
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ProjectiveClass
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandBlocks

/-!
# Sequences of divided powers on strands satisfying the KLR relations

The algebra map from `R(ν)` to strands satisfying the KLR relations carries the idempotent of a
sequence of divided powers to the horizontal composite of the idempotents of its blocks, so the
class of its projective goes to the product of the classes of the blocks.

## Main definitions

* `Canon.TwoPresentation.KLRStrands.seqSummand`: the summand of a sequence of divided powers.

## Main statements

* `Canon.TwoPresentation.KLRStrands.toPathRing_reflectedSeqIdempotent`: the idempotent.
* `Canon.TwoPresentation.KLRStrands.projectiveClass_seqModule`: the class of the projective.
* `Canon.TwoPresentation.KLRStrands.of_seqSummand_cons`: the first block splits off as a factor.
* `Canon.TwoPresentation.KLRStrands.of_seqSummand_singleton`: one block is a divided power.
-/

noncomputable section

namespace Canon

universe w

variable {I X L k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}

namespace KLR

variable {P : KLRParameters D k}

/-- The product of the idempotents of the blocks of a sequence of divided powers starting in
position `c`. -/
def seqBlockProduct (P : KLRParameters D k) (ν : I →₀ ℕ) : List (I × ℕ) → ℕ → KLRAlgebra P ν
  | [], _ => 1
  | p :: w, c => blockIdempotent P ν c p.2 * seqBlockProduct P ν w (c + p.2)

/-- The colours of a sequence of divided powers. -/
def seqColours (w : List (I × ℕ)) : List I := w.flatMap fun p => List.replicate p.2 p.1

@[simp] lemma seqColours_nil : seqColours ([] : List (I × ℕ)) = [] := rfl

@[simp] lemma seqColours_cons (p : I × ℕ) (w : List (I × ℕ)) :
    seqColours (p :: w) = List.replicate p.2 p.1 ++ seqColours w := rfl

lemma juxtapose_mul_seqBlockProduct {ν μ : I →₀ ℕ} (z : KLRAlgebra P ν) :
    ∀ (w : List (I × ℕ)) (c : ℕ) (u : KLRAlgebra P μ),
      juxtapose P ν μ (z ⊗ₜ (seqBlockProduct P μ w c * u)) =
        seqBlockProduct P (ν + μ) w (size ν + c) * juxtapose P ν μ (z ⊗ₜ u)
  | [], c, u => by simp [seqBlockProduct]
  | p :: w, c, u => by
    rw [seqBlockProduct, mul_assoc, juxtapose_mul_blockIdempotent,
      juxtapose_mul_seqBlockProduct z w, ← mul_assoc, seqBlockProduct, add_assoc]

/-- The idempotent of a sequence of divided powers is the product of those of its blocks. -/
lemma exists_reflectedSeqIdempotent_eq (P : KLRParameters D k) :
    ∀ w : List (I × ℕ), ∃ s : Seq (seqWeight w), s.1 = seqColours w ∧
      reflectedSeqIdempotent P w = seqBlockProduct P (seqWeight w) w 0 * e P s
  | [] => ⟨⟨[], (map_zero Finsupp.toMultiset).symm⟩, rfl, by
      rw [seqBlockProduct, one_mul]
      exact (sum_e P).symm.trans (Fintype.sum_eq_single _ fun u hu =>
        absurd (Seq.eq_of_weight_zero rfl u _) hu)⟩
  | p :: w => by
    obtain ⟨s, hs, hw⟩ := exists_reflectedSeqIdempotent_eq P w
    refine ⟨(Seq.const p.1 p.2).append s, by simp [hs, Seq.const], ?_⟩
    show juxtapose P _ _ (dividedPowerIdempotent P p.1 p.2 ⊗ₜ reflectedSeqIdempotent P w) = _
    rw [← mul_one (dividedPowerIdempotent P p.1 p.2), juxtapose_dividedPowerIdempotent_mul, hw,
      ← e_const P (i := p.1) (m := p.2), juxtapose_mul_seqBlockProduct, juxtapose_e, size_single,
      add_zero, ← mul_assoc, seqBlockProduct, zero_add]
    rfl

end KLR

namespace TwoPresentation

open KLR CategoryTheory
open GradedTwoQuiver hiding degree source target

namespace KLRStrands

variable {S : TwoPresentation.{w} k L X ℤ} {P : KLRParameters D k} (K : S.KLRStrands P) {lam : X}
  {ν : I →₀ ℕ}

/-- The strands of one colour satisfy the nilHecke relations. -/
lemma isNilHeckeStrand (i : I) : S.IsNilHeckeStrand (K.letter i) (K.dot i) (K.cross i i) where
  source_dot := K.source_dot i
  target_dot := K.target_dot i
  source_cross := K.source_cross i i
  target_cross := K.target_cross i i
  sq x := by simpa [P.Q_self] using K.crossSquare x i i
  braid x := K.braid x i i i fun _ => rfl
  dot_cross x := K.nilHeckeLeft x i
  cross_dot x := K.nilHeckeRight x i

/-- The longest word followed by the staircase on `m` strands of colour `i`. -/
def powerIdempotent (i : I) (m : ℕ) : S.quiver.DiagramAlgebra k :=
  longestWord (S.quiver.onStrands k (K.letter i) (K.cross i i) 2 m) m *
    staircase (S.quiver.onStrands k (K.letter i) (K.dot i) 1 m) m

/-- The horizontal composite of the idempotents of the blocks of a sequence of divided powers. -/
def seqDiagram : List (I × ℕ) → S.quiver.DiagramAlgebra k
  | [] => 1
  | p :: w => S.quiver.whisker k [] ((seqColours w).map K.letter) (K.powerIdempotent p.1 p.2) *
      S.quiver.whisker k ((List.replicate p.2 p.1).map K.letter) [] (seqDiagram w)

open scoped Classical in
variable (lam) in
/-- The pairs of an element `r` of `R(ν)` and a combination of diagrams on the sequence `s` that
is the only entry of the image of `r * e s`. -/
def loops (s : Seq ν) : Subalgebra k (KLRAlgebra P ν × S.endDiagrams (K.sequence s)) where
  carrier := {p | K.toPathRing lam ν (p.1 * e P s) = K.strandHom s s p.2.1 p.2.2}
  mul_mem' {p q} hp hq := by
    have h : K.toPathRing lam ν (e P s) * K.strandHom s s q.2.1 q.2.2 =
        K.strandHom (lam := lam) s s q.2.1 q.2.2 := by
      rw [K.toPathRing_e]
      exact (K.strandHom_mul _ q.2.2 rfl).trans
        (K.strandHom_congr rfl rfl (Congr.of_eq (one_mul _)))
    show K.toPathRing lam ν (p.1 * q.1 * e P s) = _
    calc K.toPathRing lam ν (p.1 * q.1 * e P s)
        = K.toPathRing lam ν p.1 * K.toPathRing lam ν (q.1 * e P s) := by rw [← map_mul, mul_assoc]
      _ = K.toPathRing lam ν p.1 * K.strandHom s s q.2.1 q.2.2 := congrArg _ hq
      _ = K.toPathRing lam ν (p.1 * e P s) * K.strandHom s s q.2.1 q.2.2 := by
        rw [map_mul, mul_assoc, h]
      _ = K.strandHom s s p.2.1 p.2.2 * K.strandHom s s q.2.1 q.2.2 := congrArg (· * _) hp
      _ = _ := K.strandHom_mul p.2.2 q.2.2 rfl
  one_mem' := by
    show K.toPathRing lam ν (1 * e P s) = _
    rw [one_mul, K.toPathRing_e]
    rfl
  add_mem' {p q} hp hq := by
    show K.toPathRing lam ν ((p.1 + q.1) * e P s) = _
    rw [add_mul, map_add, hp, hq]
    exact ((map_add PathRing.mk _ _).symm).trans
      (congrArg PathRing.mk (Subtype.ext (Matrix.single_add s s _ _).symm))
  zero_mem' := by
    show K.toPathRing lam ν (0 * e P s) = _
    rw [zero_mul, map_zero]
    exact (K.strandHom_zero s s).symm
  algebraMap_mem' c := by
    show K.toPathRing lam ν (algebraMap k _ c * e P s) = _
    rw [← Algebra.smul_def, map_smul, K.toPathRing_e]
    refine (map_smul PathRing.mk _ _).symm.trans (congrArg PathRing.mk (Subtype.ext ?_))
    show c • Matrix.single s s (1 : S.quiver.DiagramAlgebra k) = Matrix.single s s _
    rw [Matrix.smul_single, ← Algebra.algebraMap_eq_smul_one]
    rfl

/-- A block of one colour carries the nilHecke idempotent of its strands. -/
lemma blockIdempotent_mem_loops {s : Seq ν} {l₁ l₂ : List I} {i : I} {m : ℕ}
    (hs : s.1 = l₁ ++ (List.replicate m i ++ l₂))
    (hm : S.quiver.whisker k (l₁.map K.letter) (l₂.map K.letter) (K.powerIdempotent i m) ∈
      S.endDiagrams (K.sequence s)) :
    ((blockIdempotent P ν l₁.length m, ⟨_, hm⟩) :
      KLRAlgebra P ν × S.endDiagrams (K.sequence s)) ∈ K.loops lam s := by
  classical
  set A := KLRAlgebra P ν × S.endDiagrams (K.sequence s)
  set W := S.quiver.whisker k (l₁.map K.letter) (l₂.map K.letter)
  have hWend : ∀ a ∈ S.endDiagrams (List.replicate m (K.letter i)),
      W a ∈ S.endDiagrams (K.sequence s) := fun a ha => by
    show _ ∈ S.quiver.diagrams k (s.1.map K.letter) (s.1.map K.letter)
    rw [hs, List.map_append, List.map_append, List.map_replicate, ← List.append_assoc]
    exact whisker_mem_diagrams _ _ ha
  let τ : ℕ → A := fun p => (tau P ν (l₁.length + p),
    ⟨_, hWend _ (onStrands_mem (n := 2) (g := K.cross i i)
      (by simp [K.source_cross, List.replicate_succ])
      (by simp [K.target_cross, List.replicate_succ]) m p)⟩)
  let y : ℕ → A := fun p => (x P ν (l₁.length + p),
    ⟨_, hWend _ (onStrands_mem (n := 1) (g := K.dot i) (by simp [K.source_dot])
      (by simp [K.target_dot]) m p)⟩)
  have hτ : ∀ p, p + 1 < m → τ p ∈ K.loops lam s := fun p hp => by
    show K.toPathRing lam ν (tau P ν (l₁.length + p) * e P s) = _
    obtain ⟨q, rfl⟩ : ∃ q, m = p + 2 + q := ⟨m - (p + 2), by omega⟩
    have hl : s.1 = (l₁ ++ List.replicate p i) ++ i :: i :: (List.replicate q i ++ l₂) := by
      rw [hs, List.replicate_add, List.replicate_add]
      simp [List.replicate_succ]
    have hsw : s.swap (l₁.length + p) = s :=
      Seq.ext ((Seq.swap_val_append hl (by simp)).trans hl.symm)
    rw [K.toPathRing_tau_mul_e]
    refine K.strandHom_congr hsw rfl (Congr.of_eq ?_)
    rw [hsw, hl, K.strandCrossing_append _ _ _ _ (by simp)]
    show _ = W (S.quiver.onStrands k (K.letter i) (K.cross i i) 2 (p + 2 + q) p)
    rw [GradedTwoQuiver.onStrands, if_pos (by omega), show p + 2 + q - 2 - p = q by omega,
      show W (S.quiver.slice k (List.replicate p (K.letter i)) (K.cross i i)
        (List.replicate q (K.letter i))) = _ from GradedTwoQuiver.whisker_slice _ _ _ _ _]
    simp
  have hy : ∀ p < m, y p ∈ K.loops lam s := fun p hp => by
    show K.toPathRing lam ν (x P ν (l₁.length + p) * e P s) = _
    obtain ⟨q, rfl⟩ : ∃ q, m = p + 1 + q := ⟨m - (p + 1), by omega⟩
    have hl : s.1 = (l₁ ++ List.replicate p i) ++ i :: (List.replicate q i ++ l₂) := by
      rw [hs, List.replicate_add, List.replicate_add]
      simp [List.replicate_succ]
    rw [K.toPathRing_x_mul_e]
    refine K.strandHom_congr rfl rfl (Congr.of_eq ?_)
    rw [hl, K.strandDot_append _ _ _ (by simp)]
    show _ = W (S.quiver.onStrands k (K.letter i) (K.dot i) 1 (p + 1 + q) p)
    rw [GradedTwoQuiver.onStrands, if_pos (by omega), show p + 1 + q - 1 - p = q by omega,
      show W (S.quiver.slice k (List.replicate p (K.letter i)) (K.dot i)
        (List.replicate q (K.letter i))) = _ from GradedTwoQuiver.whisker_slice _ _ _ _ _]
    simp
  have hd : ∀ j, (∀ p, p < j → τ p ∈ K.loops lam s) → descendingWord τ j ∈ K.loops lam s :=
    fun j => by
    induction j with
    | zero => exact fun _ => one_mem _
    | succ j ih => exact fun h => mul_mem (h j (by omega)) (ih fun p hp => h p (by omega))
  have hL : ∀ j ≤ m, longestWord τ j ∈ K.loops lam s := fun j => by
    induction j with
    | zero => exact fun _ => one_mem _
    | succ j ih => exact fun hj => mul_mem (ih (by omega)) (hd j fun p hp => hτ p (by omega))
  have hI : ∀ j ≤ m, initialProduct y j ∈ K.loops lam s := fun j => by
    induction j with
    | zero => exact fun _ => one_mem _
    | succ j ih => exact fun hj => mul_mem (ih (by omega)) (hy j (by omega))
  have hS : ∀ j ≤ m, staircase y j ∈ K.loops lam s := fun j => by
    induction j with
    | zero => exact fun _ => one_mem _
    | succ j ih => exact fun hj => mul_mem (hI j (by omega)) (ih (by omega))
  convert mul_mem (hL m le_rfl) (hS m le_rfl) using 1
  let π₂ := (S.endDiagrams (K.sequence s)).val.toRingHom.comp
    (RingHom.snd (KLRAlgebra P ν) (S.endDiagrams (K.sequence s)))
  refine Prod.ext ?_ (Subtype.ext ?_)
  · exact ((map_mul (RingHom.fst _ _) _ _).trans (congrArg₂ (· * ·)
      (map_longestWord (RingHom.fst _ _) τ m) (map_staircase (RingHom.fst _ _) y m))).symm
  · show W (K.powerIdempotent i m) = π₂ (longestWord τ m * staircase y m)
    rw [map_mul, map_longestWord, map_staircase, powerIdempotent, map_mul]
    exact congrArg₂ (· * ·) (map_longestWord W.toRingHom _ m) (map_staircase W.toRingHom _ m)

/-- The label path of a sequence of divided powers. -/
abbrev seqPath (w : List (I × ℕ)) : List L := (seqColours w).map K.letter

lemma onStrands_mem_homogeneous (i : I) {g : S.quiver.Gen} {n : ℕ} {δ : ℤ}
    (hg : ∀ μ, S.quiver.degree μ g = δ)
    (hs : S.quiver.source g = List.replicate n (K.letter i))
    (ht : S.quiver.target g = List.replicate n (K.letter i)) (lam : X) (m a : ℕ) :
    S.quiver.onStrands k (K.letter i) g n m a ∈ S.quiver.homogeneousDiagrams k lam
      (List.replicate m (K.letter i)) (List.replicate m (K.letter i)) δ := by
  unfold GradedTwoQuiver.onStrands
  split
  · refine slice_mem_homogeneousDiagrams _ _ _ ?_ ?_ (hg _)
    · rw [hs, List.replicate_append_replicate, List.replicate_append_replicate,
        show a + n + (m - n - a) = m by omega]
    · rw [ht, List.replicate_append_replicate, List.replicate_append_replicate,
        show a + n + (m - n - a) = m by omega]
  · exact zero_mem _

lemma powerIdempotent_mem_homogeneous (lam : X) (i : I) (m : ℕ) :
    K.powerIdempotent i m ∈ S.quiver.homogeneousDiagrams k lam
      (List.replicate m (K.letter i)) (List.replicate m (K.letter i)) 0 := by
  have hK := K.isNilHeckeStrand i
  exact mul_mem_homogeneousDiagrams
    (longestWord_mem_degree (δ := D.dot i i) (K.onStrands_mem_homogeneous i
      (n := 2) (fun μ => K.degree_cross μ i i) hK.source_cross hK.target_cross lam m) m)
    (staircase_mem_degree (K.onStrands_mem_homogeneous i
      (n := 1) (fun μ => K.degree_dot μ i) hK.source_dot hK.target_dot lam m) m)
    (by simp)

lemma seqDiagram_mem_homogeneous : ∀ (lam : X) (w : List (I × ℕ)),
    K.seqDiagram w ∈ S.quiver.homogeneousDiagrams k lam (K.seqPath w) (K.seqPath w) 0
  | lam, [] => one_mem_homogeneousDiagrams lam _
  | lam, p :: w => by
    refine mul_mem_homogeneousDiagrams
      (y := List.replicate p.2 (K.letter p.1) ++ K.seqPath w) ?_ ?_ (zero_add 0)
    · simpa [seqPath] using whisker_mem_homogeneousDiagrams (k := k) (Q := S.quiver) (lam := lam)
        [] ((seqColours w).map K.letter) rfl (K.powerIdempotent_mem_homogeneous _ p.1 p.2)
    · simpa [seqPath] using whisker_mem_homogeneousDiagrams (k := k) (Q := S.quiver) (lam := lam)
        ((List.replicate p.2 p.1).map K.letter) [] rfl (seqDiagram_mem_homogeneous _ w)

/-- The blocks of a sequence of divided powers carry the horizontal composite of their
idempotents. -/
lemma seqBlockProduct_mem_loops {s : Seq ν} : ∀ (w : List (I × ℕ)) (l₁ : List I),
    s.1 = l₁ ++ seqColours w →
      ∃ hm : S.quiver.whisker k (l₁.map K.letter) [] (K.seqDiagram w) ∈
          S.endDiagrams (K.sequence s),
        ((seqBlockProduct P ν w l₁.length, ⟨_, hm⟩) :
          KLRAlgebra P ν × S.endDiagrams (K.sequence s)) ∈ K.loops lam s
  | [], l₁, _ => by
    refine ⟨by simp only [seqDiagram, map_one]; exact one_mem _, ?_⟩
    convert one_mem (K.loops lam s) using 1
    exact Prod.ext rfl (Subtype.ext (map_one _))
  | p :: w, l₁, hs => by
    have hs' : s.1 = (l₁ ++ List.replicate p.2 p.1) ++ seqColours w := by simp [hs]
    obtain ⟨hm, hw⟩ := seqBlockProduct_mem_loops w (l₁ ++ List.replicate p.2 p.1) hs'
    have hb : S.quiver.whisker k (l₁.map K.letter) ((seqColours w).map K.letter)
        (K.powerIdempotent p.1 p.2) ∈ S.endDiagrams (K.sequence s) := by
      show _ ∈ S.quiver.diagrams k (s.1.map K.letter) (s.1.map K.letter)
      simpa [hs] using whisker_mem_diagrams (k := k) (l₁.map K.letter)
        ((seqColours w).map K.letter) (homogeneousDiagrams_le (0 : X) _ _ _
          (K.powerIdempotent_mem_homogeneous 0 p.1 p.2))
    have e : S.quiver.whisker k (l₁.map K.letter) [] (K.seqDiagram (p :: w)) =
        S.quiver.whisker k (l₁.map K.letter) ((seqColours w).map K.letter)
            (K.powerIdempotent p.1 p.2) *
          S.quiver.whisker k ((l₁ ++ List.replicate p.2 p.1).map K.letter) []
            (K.seqDiagram w) := by
      simp [seqDiagram, whisker_whisker]
    refine ⟨e ▸ mul_mem hb hm, ?_⟩
    convert mul_mem (K.blockIdempotent_mem_loops (lam := lam) hs hb) hw using 1
    refine Prod.ext ?_ (Subtype.ext e)
    show seqBlockProduct P ν (p :: w) l₁.length = blockIdempotent P ν l₁.length p.2 *
      seqBlockProduct P ν w (l₁ ++ List.replicate p.2 p.1).length
    rw [seqBlockProduct, List.length_append, List.length_replicate]

/-- The idempotent of a sequence of divided powers has one entry, the horizontal composite of
those of its blocks. -/
theorem toPathRing_reflectedSeqIdempotent (w : List (I × ℕ)) :
    ∃ (s : Seq (seqWeight w)) (_ : s.1 = seqColours w)
      (hm : K.seqDiagram w ∈ S.quiver.diagrams k (K.sequence s) (K.sequence s)),
      K.toPathRing lam (seqWeight w) (reflectedSeqIdempotent P w) =
        K.strandHom s s (K.seqDiagram w) hm := by
  obtain ⟨s, hs, h⟩ := exists_reflectedSeqIdempotent_eq P w
  obtain ⟨hm, hl⟩ := K.seqBlockProduct_mem_loops (lam := lam) (s := s) w [] (by simpa using hs)
  refine ⟨s, hs, (show K.seqDiagram w ∈ S.endDiagrams (K.sequence s) by simpa using hm), ?_⟩
  rw [h]
  exact hl.trans (K.strandHom_congr rfl rfl (Congr.of_eq (by simp)))

variable (lam) in
lemma congr_seqDiagram_mul_self (w : List (I × ℕ)) :
    S.Congr lam (K.seqPath w) (K.seqPath w) (K.seqDiagram w * K.seqDiagram w)
      (K.seqDiagram w) := by
  obtain ⟨s, hs, hm, h⟩ := K.toPathRing_reflectedSeqIdempotent (lam := lam) w
  have h' := congrArg (K.toPathRing lam _) (reflectedSeqIdempotent_mul_self P w)
  rw [map_mul, h, K.strandHom_mul _ _ rfl, strandHom_eq_iff] at h'
  simpa [sequence, seqPath, hs] using h'

/-- The summand, with shift `a`, of the path of a sequence of divided powers. -/
def seqSummand {mu : X} (w : List (I × ℕ)) (h : lam + S.quiver.pathWeight (K.seqPath w) = mu)
    (a : ℤ) : Completion S lam mu :=
  pathSummand
    (ShiftedPath.homMk (M := (⟨K.seqPath w, h, a⟩ : S.ShiftedPath lam mu))
      (N := ⟨K.seqPath w, h, a⟩) (K.seqDiagram w)
      (by rw [sub_self]; exact K.seqDiagram_mem_homogeneous lam w))
    ((ShiftedPath.homMk_comp _ _ _ _).trans
      (ShiftedPath.homMk_eq _ _ (K.congr_seqDiagram_mul_self lam w)))

/-- The first block of a sequence of divided powers splits off as a factor. -/
lemma of_seqSummand_cons {mu nu : X} (p : I × ℕ) (w : List (I × ℕ)) {a b c : ℤ} (hc : a + b = c)
    (ha : mu + S.quiver.pathWeight (K.seqPath [p]) = nu)
    (hb : lam + S.quiver.pathWeight (K.seqPath w) = mu)
    (h : lam + S.quiver.pathWeight (K.seqPath (p :: w)) = nu) :
    K0.of (K.seqSummand (p :: w) h c) =
      K0.mul (S := S) lam mu nu (K0.of (K.seqSummand [p] ha a)) (K0.of (K.seqSummand w hb b)) := by
  have e : S.quiver.whisker k [] (K.seqPath w) (K.seqDiagram [p]) *
      S.quiver.whisker k (K.seqPath [p]) [] (K.seqDiagram w) = K.seqDiagram (p :: w) := by
    simp [seqDiagram, seqPath]
  refine (of_pathSummand_homMk (N := ShiftedPath.hcomp
      (⟨K.seqPath [p], ha, a⟩ : S.ShiftedPath mu nu) ⟨K.seqPath w, hb, b⟩)
    (hN := by
      rw [sub_self]
      simpa [ShiftedPath.hcomp, seqPath] using K.seqDiagram_mem_homogeneous lam (p :: w))
    (hNN := (ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _ (by
      simpa [ShiftedPath.hcomp, seqPath, Congr] using K.congr_seqDiagram_mul_self lam (p :: w))))
    (ShiftedPath.ext' (by simp [ShiftedPath.hcomp, seqPath]) hc.symm)).trans
    ((congrArg K0.of ?_).trans ((K0.mul_of_of _ _).trans (of_hcomp_pathSummand _ _)).symm)
  congr 1
  exact (ShiftedPath.homMk_eq _ _ (Congr.of_eq e)).symm

/-- One block is the summand cut out by the staircase followed by the longest word, shifted up by
the degree of the staircase. -/
lemma of_seqSummand_singleton {mu : X} (i : I) (m : ℕ) {a b : ℤ}
    (hb : b - a = m.choose 2 • D.dot i i)
    (h : lam + S.quiver.pathWeight (K.seqPath [(i, m)]) = mu)
    (h' : lam + S.quiver.pathWeight (List.replicate m (K.letter i)) = mu)
    (hm : S.quiver.staircaseLongest k (K.letter i) (K.dot i) (K.cross i i) m ∈
      S.quiver.homogeneousDiagrams k lam (List.replicate m (K.letter i))
        (List.replicate m (K.letter i)) (b - b)) :
    K0.of (K.seqSummand [(i, m)] h a) =
      K0.of (pathSummand (ShiftedPath.homMk (M := (⟨_, h', b⟩ : S.ShiftedPath lam mu))
        (N := ⟨_, h', b⟩) (S.quiver.staircaseLongest k (K.letter i) (K.dot i) (K.cross i i) m) hm)
        ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _
          ((K.isNilHeckeStrand i).isIdempotent_staircaseLongest lam m)))) := by
  have hK := K.isNilHeckeStrand i
  let τ : ℕ → S.endDiagrams (List.replicate m (K.letter i)) := fun p => ⟨_, hK.cross_mem m p⟩
  let y : ℕ → S.endDiagrams (List.replicate m (K.letter i)) := fun p => ⟨_, hK.dot_mem m p⟩
  have hN := hK.nilHeckeRelations lam m
  have hτ : ∀ p, (τ p : S.quiver.DiagramAlgebra k) ∈ S.quiver.homogeneousDiagrams k lam
      (List.replicate m (K.letter i)) (List.replicate m (K.letter i)) (-D.dot i i) :=
    K.onStrands_mem_homogeneous i (n := 2) (fun μ => K.degree_cross μ i i)
      hK.source_cross hK.target_cross
      lam m
  have hy : ∀ p, (y p : S.quiver.DiagramAlgebra k) ∈ S.quiver.homogeneousDiagrams k lam
      (List.replicate m (K.letter i)) (List.replicate m (K.letter i)) (D.dot i i) :=
    K.onStrands_mem_homogeneous i (n := 1) (fun μ => K.degree_dot μ i)
      hK.source_dot hK.target_dot lam m
  have iM : endVal (S := S) _ (staircase y m * longestWord τ m) =
      S.quiver.staircaseLongest k (K.letter i) (K.dot i) (K.cross i i) m :=
    hK.endVal_staircaseLongest m
  have hm' : endVal (S := S) _ (staircase y m * longestWord τ m) ∈
      S.quiver.homogeneousDiagrams k lam (List.replicate m (K.letter i))
        (List.replicate m (K.letter i)) (b - b) := by rwa [iM]
  refine Eq.trans ?_ ((of_strandIdempotent_eq_swap h' hN hτ hy (s := a) hb hm'
    (pathHom_comp_eq h' _ _ _ ((toEndRing_eq_iff _).2 (by
      show S.Congr lam _ _ (endVal (S := S) _ (staircase y m * longestWord τ m *
        (staircase y m * longestWord τ m))) (endVal (S := S) _ (staircase y m * longestWord τ m))
      rw [map_mul, iM]
      exact hK.isIdempotent_staircaseLongest lam m)))).trans (congrArg K0.of ?_))
  · have e : endVal (S := S) _ (nilHeckeIdempotent τ y m) = K.seqDiagram [(i, m)] := by
      rw [map_nilHeckeIdempotent']
      simp [seqDiagram, powerIdempotent, nilHeckeIdempotent]
      rfl
    refine Eq.trans (congrArg K0.of ?_) (of_pathSummand_homMk
      (hM := by rw [sub_self]; exact e ▸ K.seqDiagram_mem_homogeneous lam [(i, m)])
      (hMM := (ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _ (by
        rw [e]; exact K.congr_seqDiagram_mul_self lam [(i, m)])))
      (M := ⟨K.seqPath [(i, m)], h, a⟩) (N := ⟨List.replicate m (K.letter i), h', a⟩)
      (ShiftedPath.ext' (by simp [seqPath]) rfl))
    simp only [seqSummand]
    congr 1
    exact ShiftedPath.homMk_eq _ _ (Congr.of_eq e.symm)
  · congr 1
    exact ShiftedPath.homMk_eq _ _ (Congr.of_eq iM)

/-- The class of the projective of a sequence of divided powers is that of its summand. -/
theorem projectiveClass_seqModule {mu : X} (w : List (I × ℕ))
    (hw : ∀ s : Seq (seqWeight w), lam + S.quiver.pathWeight (K.sequence s) = mu)
    (h : lam + S.quiver.pathWeight (K.seqPath w) = mu) :
    open scoped Classical in
    projectiveClass hw (K.toPathRing lam _) (K.toPathRing_mem_homogeneous lam)
        (GradedProjective.K0.of (seqModule P w)) =
      K0.of (K.seqSummand w h (-seqShift D w)) := by
  classical
  obtain ⟨s, hs, hm, e⟩ := K.toPathRing_reflectedSeqIdempotent (lam := lam) w
  have hp : K.sequence s = K.seqPath w := by simp [sequence, seqPath, hs]
  rw [projectiveClass_of]
  have hb : K.seqDiagram w ∈ S.quiver.homogeneousDiagrams k lam (K.sequence s) (K.sequence s)
      (-seqShift D w - -seqShift D w) := by
    rw [sub_self, hp]
    exact K.seqDiagram_mem_homogeneous lam w
  refine (SplitK0.of_eq_of_iso (projectiveSummandIso hw _ _ (reflectedSeqIdempotent_mem_degreePiece
    P w) (reflectedSeqIdempotent_mul_self P w) s (-seqShift D w) hb e
    ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _ (by
      show S.Congr lam (K.sequence s) (K.sequence s) _ _
      rw [hp]; exact K.congr_seqDiagram_mul_self lam w))))).trans ?_
  exact of_pathSummand_homMk (M := ⟨K.sequence s, hw s, _⟩) (N := ⟨K.seqPath w, h, _⟩)
    (ShiftedPath.ext' hp rfl)

end KLRStrands

end TwoPresentation

end Canon
