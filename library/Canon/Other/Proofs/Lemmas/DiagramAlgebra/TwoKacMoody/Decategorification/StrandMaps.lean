import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody.DividedPower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.DualPaths
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.LetterMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.QuiverHecke.Rotation

/-!
# The quiver Hecke category on upward and on downward strands

The quiver Hecke category maps to a 2-Kac–Moody algebra on upward strands, with the same dots and
crossings, and on downward strands, with their mates, the crossings of equal colours changing sign.
Words keep their order: the letter `i` goes to `E i`, respectively to `F i`.

## Main definitions

* `Canon.TwoKacMoody.upwardMap`, `Canon.TwoKacMoody.downwardMap`: the two maps.

## Main statements

* `Canon.TwoKacMoody.respects_upwardMap`, `Canon.TwoKacMoody.respects_downwardMap`: they send
  relations to relations.
* `Canon.TwoKacMoody.isStrandGrading_zero`, `Canon.TwoKacMoody.isStrandGrading_degree`: the
  ungraded and the graded algebra qualify.
-/

noncomputable section

namespace Canon

universe u

variable {I : Type u} {X k Γ : Type*} [AddCommGroup X] [CommRing k] [AddCommGroup Γ]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C X}
  {deg : X → TwoKacMoody.Generator I → Γ} {degB : QuiverHecke.Generator I → Γ}
  {Q : I → I → MvPolynomial (Fin 2) k}

namespace TwoKacMoody

open Generator SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

/-- The generator on upward strands of a generator of the quiver Hecke category. -/
def upGenerator : QuiverHecke.Generator I → Generator I
  | .dot i => dot i
  | .cross i j => cross i j

lemma source_upGenerator (g : QuiverHecke.Generator I) :
    (upGenerator g).source = (QuiverHecke.Generator.source g).map pos := by
  cases g <;> rfl

lemma target_upGenerator (g : QuiverHecke.Generator I) :
    (upGenerator g).target = (QuiverHecke.Generator.target g).map pos := by
  cases g <;> rfl

/-- Degrees under which upward strands have the degrees of the quiver Hecke category and the
nested units of two colours have one degree in both orders. -/
structure IsStrandGrading (R : GeneralizedRootDatum C X) (deg : X → Generator I → Γ)
    (degB : QuiverHecke.Generator I → Γ) : Prop where
  balanced : IsBalanced R deg
  degree_upGenerator : ∀ μ g, deg μ (upGenerator g) = degB g
  unit_swap : ∀ μ i j, deg μ (unit j) + deg (μ + R.root j) (unit i) =
    deg μ (unit i) + deg (μ + R.root i) (unit j)

lemma isStrandGrading_zero : IsStrandGrading R (fun _ _ => (0 : Γ)) fun _ => 0 :=
  ⟨isBalanced_zero, fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma isStrandGrading_degree [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I}
    (R : RootDatum D X) :
    IsStrandGrading R.toGeneralized (Generator.degree R) (QuiverHecke.Generator.degree D) where
  balanced := isBalanced_degree R
  degree_upGenerator μ g := by cases g <;> rfl
  unit_swap μ i j := by
    have hs := D.symmetrizable i j
    show (D.d j : ℤ) * (1 + R.coroot j μ) + D.d i * (1 + R.coroot i (μ + R.root j)) =
      D.d i * (1 + R.coroot i μ) + D.d j * (1 + R.coroot j (μ + R.root i))
    rw [map_add, map_add, R.coroot_root, R.coroot_root]
    linear_combination hs

/-- Every upward strand with the downward strand of its colour as right dual. -/
def strandDuals (hdeg : IsBalanced R deg) : (presentation R deg Q).StrandDuals I where
  letter := pos
  dual := neg
  unit i := (quiver R deg).slice k [] (unit i) []
  counit i := (quiver R deg).slice k [] (counit i) []
  isDualPair_strand i := isDualPair_single hdeg i

variable (h : IsStrandGrading R deg degB)

variable (Q) in
/-- The quiver Hecke category on upward strands. -/
def upwardMap : LetterMap (QuiverHecke.presentation degB Q) (presentation R deg Q) where
  obj := 0
  letter := pos
  degree := AddMonoidHom.id Γ
  obj_pathWeight _ := Subsingleton.elim _ _
  map _ g := (quiver R deg).slice k [] (upGenerator g) []
  map_mem x g := by
    refine slice_mem_homogeneous _ _ _ _ _ _ ?_ ?_ (h.degree_upGenerator _ g)
    · simp [source_upGenerator]
    · simp [target_upGenerator]

/-- The mate of the upward image of a generator has the degree of the generator. -/
lemma mate_upGenerator_mem (x : X) (g : QuiverHecke.Generator I) :
    (strandDuals (k := k) (Q := Q) h.balanced).mate (QuiverHecke.Generator.source g)
        (QuiverHecke.Generator.target g) ((quiver R deg).slice k [] (upGenerator g) []) ∈
      (quiver R deg).homogeneousDiagrams k x ((QuiverHecke.Generator.source g).map neg)
        ((QuiverHecke.Generator.target g).map neg) (degB g) := by
  cases g with
  | dot i =>
    exact ((strandDuals (k := k) (Q := Q) h.balanced).isDualPair [i]).mate_mem_homogeneous
      (slice_mem_homogeneous _ _ _ _ _ _ rfl rfl (h.degree_upGenerator _ _))
  | cross i j =>
    have hsgn : ∀ (μ : X) (l : I), deg μ (counit l) = -deg (μ - R.root l) (unit l) := fun μ l =>
      eq_neg_of_add_eq_zero_right (h.balanced.1 l μ)
    have := (strandDuals (k := k) (Q := Q) h.balanced).mate_mem_homogeneous (lam := x)
      (x := [i, j]) (y := [j, i]) (n := degB (.cross i j))
      (m := deg (x - R.root i - R.root j) (unit j) + deg (x - R.root i) (unit i))
      (a := (quiver R deg).slice k [] (cross i j) []) ?_ ?_ ?_
    · simpa [strandDuals, StrandDuals.dualPath, QuiverHecke.Generator.source,
        QuiverHecke.Generator.target, upGenerator] using this
    · simp only [strandDuals, StrandDuals.pathUnit, StrandDuals.dualPath, List.map_nil,
        List.reverse_nil, List.reverse_cons, List.nil_append, List.map_cons, one_mul,
        GradedTwoQuiver.whisker_slice, List.append_nil,
        List.cons_append]
      refine mul_mem_homogeneousDiagrams
        (slice_mem_homogeneous _ _ _ _ _ _ rfl rfl rfl)
        (slice_mem_homogeneous _ _ _ _ _ _ rfl rfl rfl) ?_
      simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    · simp only [strandDuals, StrandDuals.pathCounit, StrandDuals.dualPath, List.map_nil,
        List.reverse_nil, List.reverse_cons, List.nil_append, List.map_cons, one_mul, map_one,
        GradedTwoQuiver.whisker_slice, List.append_nil, List.cons_append]
      refine mul_mem_homogeneousDiagrams
        (slice_mem_homogeneous _ _ _ _ _ _ rfl rfl (hsgn _ _))
        (slice_mem_homogeneous _ _ _ _ _ _ rfl rfl (hsgn _ _)) ?_
      have := h.unit_swap (x - R.root i - R.root j) i j
      simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] at this ⊢
      exact ((neg_add _ _).symm.trans (congrArg Neg.neg this.symm)).trans (neg_add _ _)
    · exact slice_mem_homogeneous _ _ _ _ _ _ rfl rfl (h.degree_upGenerator _ (.cross i j))

variable (Q) in
/-- The quiver Hecke category on downward strands: a generator goes to the mate of its upward
image, with the sign of the half turn. -/
def downwardMap : LetterMap (QuiverHecke.presentation degB Q) (presentation R deg Q) where
  obj := 0
  letter := neg
  degree := AddMonoidHom.id Γ
  obj_pathWeight _ := Subsingleton.elim _ _
  map _ g := QuiverHecke.rotationSign k g •
    (strandDuals (k := k) (Q := Q) h.balanced).mate (QuiverHecke.Generator.source g)
      (QuiverHecke.Generator.target g) ((quiver R deg).slice k [] (upGenerator g) [])
  map_mem x g := Submodule.smul_mem _ _ (mate_upGenerator_mem h x g)

/-- The upward image of a slice. -/
@[simp] lemma upwardMap_slice (lam : X) (l : List I) (g : QuiverHecke.Generator I) (r : List I) :
    (upwardMap Q h).onDiagrams lam ((QuiverHecke.quiver degB).slice k l g r) =
      (quiver R deg).slice k (l.map pos) (upGenerator g) (r.map pos) := by
  refine (LetterMap.onDiagrams_slice _ _ _ _ _).trans ?_
  simp [upwardMap, GradedTwoQuiver.whisker_slice]

/-- The downward image of a slice. -/
@[simp] lemma downwardMap_slice (lam : X) (l : List I) (g : QuiverHecke.Generator I)
    (r : List I) :
    (downwardMap Q h).onDiagrams lam ((QuiverHecke.quiver degB).slice k l g r) =
      QuiverHecke.rotationSign k g • (quiver R deg).whisker k (l.map neg) (r.map neg)
        ((strandDuals (k := k) (Q := Q) h.balanced).mate (QuiverHecke.Generator.source g)
          (QuiverHecke.Generator.target g) ((quiver R deg).slice k [] (upGenerator g) [])) := by
  refine (LetterMap.onDiagrams_slice _ _ _ _ _).trans ?_
  exact map_smul _ _ _

/-- The upward map does not depend on the object to the right. -/
lemma upwardMap_onDiagrams (lam mu : X) :
    (upwardMap Q h).onDiagrams lam = (upwardMap Q h).onDiagrams mu := by
  refine MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun s => ?_) (by ext)
  show (upwardMap Q h).onDiagrams lam ((QuiverHecke.quiver degB).slice k s.left s.gen s.right) =
    (upwardMap Q h).onDiagrams mu ((QuiverHecke.quiver degB).slice k s.left s.gen s.right)
  exact (upwardMap_slice h lam _ _ _).trans (upwardMap_slice h mu _ _ _).symm

/-- The upward map sends relations to relations. -/
theorem respects_upwardMap : (upwardMap Q h).Respects := by
  intro x s t r hr
  have key : ∀ {s t : SignedSequence I} {r' : (quiver R deg).DiagramAlgebra k},
      Relation R deg Q x s t r' → r' ∈ (presentation R deg Q).relations x s t := fun h =>
    Congr.of_relation (S := presentation R deg Q) h
  cases hr with
  | nilHeckeLeft i =>
    unfold QuiverHecke.dotAt QuiverHecke.crossAt
    simp only [map_sub, map_mul, map_one]
    simp only [upwardMap_slice (Q := Q) h x]
    simpa [upwardMap, upGenerator, dotAt] using key (Relation.nilHeckeLeft x i)
  | nilHeckeRight i =>
    unfold QuiverHecke.dotAt QuiverHecke.crossAt
    simp only [map_sub, map_mul, map_one]
    simp only [upwardMap_slice (Q := Q) h x]
    simpa [upwardMap, upGenerator, dotAt] using key (Relation.nilHeckeRight x i)
  | @dotSlideLeft i j hij =>
    unfold QuiverHecke.dotAt QuiverHecke.crossAt
    simp only [map_sub, map_mul]
    simp only [upwardMap_slice (Q := Q) h x]
    simpa [upwardMap, upGenerator, dotAt] using key (Relation.dotSlideLeft x hij)
  | @dotSlideRight i j hij =>
    unfold QuiverHecke.dotAt QuiverHecke.crossAt
    simp only [map_sub, map_mul]
    simp only [upwardMap_slice (Q := Q) h x]
    simpa [upwardMap, upGenerator, dotAt] using key (Relation.dotSlideRight x hij)
  | crossSquare i j =>
    unfold QuiverHecke.dotAt QuiverHecke.crossAt
    simp only [map_sub, map_mul, KLR.map_evalPair]
    simp only [upwardMap_slice (Q := Q) h x]
    simpa [upwardMap, upGenerator, dotAt] using key (Relation.crossSquare x i j)
  | braid i j l hil =>
    unfold QuiverHecke.crossAt
    simp only [map_sub, map_mul]
    simp only [upwardMap_slice (Q := Q) h x]
    simpa [upwardMap, upGenerator, dotAt] using key (Relation.braid x i j l hil)
  | @braidDifference i j hij =>
    unfold QuiverHecke.dotAt QuiverHecke.crossAt
    simp only [map_sub, map_mul, KLR.map_dividedDiff]
    simp only [upwardMap_slice (Q := Q) h x]
    simpa [upwardMap, upGenerator, dotAt] using key (Relation.braidDifference x hij)

/-- The downward image of a combination is the mate of the upward image of its half turn. -/
theorem downwardMap_onDiagrams {lam : X} {x y : List I}
    {a : (QuiverHecke.quiver degB).DiagramAlgebra k}
    (ha : a ∈ (QuiverHecke.quiver degB).diagrams k x y) :
    (presentation R deg Q).Congr lam (x.map neg) (y.map neg)
      ((downwardMap Q h).onDiagrams lam a)
      ((strandDuals (k := k) (Q := Q) h.balanced).mate y.reverse x.reverse
        ((upwardMap Q h).onDiagrams lam (QuiverHecke.rotate k degB a))) := by
  set D := strandDuals (k := k) (Q := Q) h.balanced
  have hU : ∀ {x y : List I} {a : (QuiverHecke.quiver degB).DiagramAlgebra k},
      a ∈ (QuiverHecke.quiver degB).diagrams k x y →
      (upwardMap Q h).onDiagrams lam (QuiverHecke.rotate k degB a) ∈
        (quiver R deg).diagrams k (y.reverse.map pos) (x.reverse.map pos) := fun ha =>
    LetterMap.onDiagrams_mem _ (QuiverHecke.rotate_mem ha)
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    revert hp
    suffices ∀ (q : List (QuiverHecke.quiver degB).Slice) (x : List I), IsDiagram x q y →
        (presentation R deg Q).Congr lam (x.map neg) (y.map neg)
          ((downwardMap Q h).onDiagrams lam (MonoidAlgebra.single (FreeMonoid.ofList q) 1))
          (D.mate y.reverse x.reverse ((upwardMap Q h).onDiagrams lam
            (QuiverHecke.rotate k degB (MonoidAlgebra.single (FreeMonoid.ofList q) 1)))) by
      intro hp
      simpa using this (FreeMonoid.toList p) x hp
    intro q
    induction q with
    | nil =>
      intro x hx
      cases hx
      rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, map_one, QuiverHecke.rotate_one,
        map_one]
      simpa [D, strandDuals, StrandDuals.dualPath] using (D.mate_one y.reverse lam).symm
    | cons s q ih =>
      intro x hx
      obtain ⟨rfl, hq⟩ := hx
      obtain ⟨l, g, r⟩ := s
      have hs : (QuiverHecke.quiver degB).slice k l g r ∈
          (QuiverHecke.quiver degB).diagrams k (l ++ QuiverHecke.Generator.source g ++ r)
            (l ++ QuiverHecke.Generator.target g ++ r) := slice_mem_diagrams l g r
      have hq' : MonoidAlgebra.single (FreeMonoid.ofList q) 1 ∈
          (QuiverHecke.quiver degB).diagrams k (l ++ QuiverHecke.Generator.target g ++ r) y := by
        rw [diagrams, MonoidAlgebra.supported_eq_span_single]
        exact Submodule.subset_span ⟨_, by simpa [Slice.target] using hq, rfl⟩
      have hgen : (presentation R deg Q).Congr lam
          ((l ++ QuiverHecke.Generator.source g ++ r).map neg)
          ((l ++ QuiverHecke.Generator.target g ++ r).map neg)
          ((downwardMap Q h).onDiagrams lam ((QuiverHecke.quiver degB).slice k l g r))
          (D.mate (l ++ QuiverHecke.Generator.target g ++ r).reverse
            (l ++ QuiverHecke.Generator.source g ++ r).reverse
            ((upwardMap Q h).onDiagrams lam
              (QuiverHecke.rotate k degB ((QuiverHecke.quiver degB).slice k l g r)))) := by
        have hw := D.mate_whisker (lam := lam) r.reverse l.reverse
          (x := QuiverHecke.Generator.source g) (y := QuiverHecke.Generator.target g)
          (a := (quiver R deg).slice k [] (upGenerator g) [])
          (slice_mem_diagrams_of_eq _ _ _ (by simp [D, strandDuals, source_upGenerator])
            (by simp [D, strandDuals, target_upGenerator]))
        have hw' := Submodule.smul_mem _ (QuiverHecke.rotationSign k g) hw.symm
        rw [smul_sub] at hw'
        show _ - _ ∈ _
        rw [downwardMap_slice h lam, QuiverHecke.rotate_slice, map_smul, map_smul,
          upwardMap_slice h lam]
        simpa [Congr, D, strandDuals,
          StrandDuals.dualPath, GradedTwoQuiver.whisker_slice, List.map_reverse,
          ← QuiverHecke.reverse_source] using hw'
      have h₂ := ih _ hq
      simp only [Slice.target, Slice.source] at h₂ ⊢
      have hdq : (downwardMap Q h).onDiagrams lam (MonoidAlgebra.single (FreeMonoid.ofList q) 1) ∈
          (quiver R deg).diagrams k ((l ++ QuiverHecke.Generator.target g ++ r).map neg)
            (y.map neg) :=
        LetterMap.onDiagrams_mem (F := downwardMap Q h) hq'
      have hd : ∀ v : List I, D.dualPath v.reverse = v.map neg := fun v => by
        simp [D, strandDuals, StrandDuals.dualPath]
      have hm := D.mate_mem (hU hs)
      have hmm := D.mate_mul (lam := lam) (hU hq') (hU hs)
      rw [hd, hd] at hm hmm
      rw [single_cons, map_mul, QuiverHecke.rotate_mul, map_mul]
      exact ((hgen.mul_right hdq).trans (Congr.mul_left hm h₂)).trans hmm
  | zero => simp [Congr.refl]
  | add e e' _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | smul c e _ h₁ =>
    simp only [map_smul]
    show _ - _ ∈ _
    rw [← smul_sub]
    exact Submodule.smul_mem _ c h₁

/-- The downward map sends relations to relations, as `Q j i (u, v) = Q i j (v, u)`. -/
theorem respects_downwardMap
    (hQ : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) :
    (downwardMap Q h).Respects := by
  intro x s t r hr
  set D := strandDuals (k := k) (Q := Q) h.balanced
  have hrot : (QuiverHecke.presentation degB Q).Congr PUnit.unit t.reverse s.reverse
      (QuiverHecke.rotate k degB r) 0 := by
    simpa [Congr] using QuiverHecke.rotate_relation hQ hr
  have hup : (presentation R deg Q).Congr (x + (quiver R deg).pathWeight (D.dualPath s.reverse))
      (t.reverse.map D.letter) (s.reverse.map D.letter)
      ((upwardMap Q h).onDiagrams x (QuiverHecke.rotate k degB r)) 0 := by
    rw [upwardMap_onDiagrams h x (x + (quiver R deg).pathWeight (D.dualPath s.reverse))]
    simpa [D, strandDuals, upwardMap] using (respects_upwardMap h).congr hrot
  have hm := D.mate_congr hup
  rw [map_zero] at hm
  have hd := downwardMap_onDiagrams (Q := Q) (lam := x) h (hr.mem_diagrams ..)
  have := hd.trans (by simpa [D, strandDuals, StrandDuals.dualPath] using hm)
  simp only [Congr, sub_zero] at this
  exact this

end TwoKacMoody

end Canon
