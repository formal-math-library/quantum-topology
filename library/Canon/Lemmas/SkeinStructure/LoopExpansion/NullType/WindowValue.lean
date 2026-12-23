/-
The value on edges of a product of series on windows between two series.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.AxisEdges
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingIteration
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Closure
import Canon.Lemmas.StrandChord.ClosedPlat.Blocks
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GroupLikeSeries

/-!
# The windows split off

Let the series on some edges that lie on different closed curves, one series for each window,
stand between two series on all edges.  Each edge has a part above, a part in and a part below
the windows, and every closed curve can be cut where it leaves its window.  So the value on
circles is that of the product of one series, which does not depend on the series in the windows,
with one series for each window, on one strand for every closed curve.

## Main definitions

* `SkeinStructure.NullType.edgePart j`: an edge as one of its three parts.

## Main results

* `SkeinStructure.NullType.exists_edgesValue_windows`: the product.
-/

noncomputable section

open StrandChord GradedCompletion
open SkeinStructure.LoopExpansion (supportedOn_list_prod)

namespace SkeinStructure.NullType

variable {ι : Type} [DecidableEq ι]

/-- An edge as its part `j`, the upper, middle or lower one for `j = 0, 1, 2`. -/
def edgePart (j : Fin 3) (a : ι × Fin 3) : Option ι :=
  if a.2 = j then some a.1 else none

omit [DecidableEq ι] in
/-- It inverts the part. -/
theorem edgePart_eq_some (j : Fin 3) (a : ι × Fin 3) (e : ι) :
    edgePart j a = some e ↔ (e, j) = a := by
  obtain ⟨e', j'⟩ := a
  simp [edgePart, eq_comm, and_comm]

omit [DecidableEq ι] in
/-- A part that is in use is the part `j`. -/
theorem eq_of_edgePart_ne_none {j : Fin 3} {a : ι × Fin 3} (h : edgePart j a ≠ none) :
    a.2 = j := by
  by_contra h'
  exact h (if_neg h')

/-- A list can be rotated so that its only entry with a property is the last one. -/
theorem exists_isRotated_last {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    {P : α → Prop} (hP : ∀ a ∈ L, ∀ b ∈ L, P a → P b → a = b) :
    ∃ L', L.IsRotated L' ∧ ∀ a ∈ L', ∀ z ∈ L', ¬ P a → P z → L'.idxOf a < L'.idxOf z := by
  by_cases h : ∃ z ∈ L, P z
  · obtain ⟨z, hz, hPz⟩ := h
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hz
    refine ⟨l₂ ++ (l₁ ++ [z]), ?_, fun a ha b hb hna hPb => ?_⟩
    · have h' := List.isRotated_append (l := l₁ ++ [z]) (l' := l₂)
      simpa using h'
    · have hrot : (l₁ ++ z :: l₂).IsRotated (l₂ ++ (l₁ ++ [z])) := by
        simpa using List.isRotated_append (l := l₁ ++ [z]) (l' := l₂)
      obtain rfl : b = z := hP b (hrot.mem_iff.2 hb) z hz hPb hPz
      have hne : a ≠ b := fun e => hna (e ▸ hPb)
      have hnd := hrot.nodup_iff.1 hL
      rw [← List.append_assoc] at ha hnd ⊢
      have hab : a ∈ l₂ ++ l₁ := by
        rcases List.mem_append.1 ha with h | h
        · exact h
        · exact absurd (List.mem_singleton.1 h) hne
      have hbn : b ∉ l₂ ++ l₁ := fun h =>
        (List.nodup_append.1 hnd).2.2 b h b (List.mem_singleton_self b) rfl
      rw [List.idxOf_append_of_mem hab, List.idxOf_append_of_notMem hbn]
      exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hab) (Nat.le_add_right _ _)
  · exact ⟨L, List.IsRotated.refl L, fun a ha b hb _ hPb => absurd ⟨b, hb, hPb⟩ h⟩

section chord

variable {R : Type*} [CommRing R] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
/-- Gluing keeps the beginning with one. -/
theorem component_zero_glue_eq_one {κ : Type} [DecidableEq κ] {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) {x : CompletedChordAlgebra R ι}
    (hx : component (ChordAlgebra.degreePart R ι) 0 x = 1) :
    component (ChordAlgebra.degreePart R κ) 0 (CompletedChordAlgebra.glue R p r x) = 1 := by
  rw [CompletedChordAlgebra.component_glue, hx, ChordAlgebra.glue_one hp r]

/-- Gluing turns a product of factors on pieces of different strands into the product. -/
theorem glue_list_prod_of_disjoint {κ : Type} [DecidableEq κ] {M : Type*} {p : ι → κ × ℕ}
    (hp : Function.Injective p) {r : ι → Bool} (S : M → Set ι)
    (x : M → CompletedChordAlgebra R ι) (hx : ∀ i, CompletedChordAlgebra.SupportedOn R (S i) (x i))
    {l : List M} (hl : l.Pairwise fun i j => ∀ a ∈ S i, ∀ b ∈ S j, (p a).1 ≠ (p b).1) :
    CompletedChordAlgebra.glue R p r (l.map x).prod =
      (l.map fun i => CompletedChordAlgebra.glue R p r (x i)).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, CompletedChordAlgebra.glue_one hp r]
  | cons i l ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    rw [CompletedChordAlgebra.glue_mul_of_supportedOn hp (S' := {b | ∃ j ∈ l, b ∈ S j})
      (fun a ha b ⟨j, hj, hb⟩ e => absurd e (hl.1 j hj a ha b hb)) (hx i) ?_, ih hl.2]
    refine supportedOn_list_prod fun X hX => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hX
    exact (hx j).mono fun b hb => show ∃ j' ∈ l, b ∈ S j' from ⟨j, hj, hb⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The parts of the edges stacked from the top down are different pieces. -/
theorem injective_stackParts :
    Function.Injective fun a : ι × Fin 3 => ((a.1, 2 - a.2.val) : ι × ℕ) := by
  intro a a' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (Fin.ext (by have := a.2.isLt; have := a'.2.isLt; omega))

omit [DecidableEq ι] in
/-- A cabling to the parts `j` has no ends elsewhere. -/
theorem supportedOn_pull_edgePart [DecidableEq ι] (j : Fin 3) (X : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.SupportedOn R {a : ι × Fin 3 | a.2 = j}
      (CompletedChordAlgebra.pull R (edgePart j) X) :=
  (CompletedChordAlgebra.supportedOn_pull _ X).mono fun _ ha => eq_of_edgePart_ne_none ha

/-- A cabling to the parts `j` of a series on some edges has its ends on their parts. -/
theorem supportedOn_pull_edgePart_of_supportedOn (j : Fin 3) {S : Set ι}
    {X : CompletedChordAlgebra R ι} (hX : CompletedChordAlgebra.SupportedOn R S X) :
    CompletedChordAlgebra.SupportedOn R {a : ι × Fin 3 | a.2 = j ∧ a.1 ∈ S}
      (CompletedChordAlgebra.pull R (edgePart j) X) := fun d => by
  rw [CompletedChordAlgebra.component_pull, ChordAlgebra.pull_eq_glue_of_injective
    (e := fun e => (e, j)) (fun a e => edgePart_eq_some j a e)]
  refine ChordAlgebra.supportedOn_mono ?_ (ChordAlgebra.glue_mem_supportedOn
    (fun a b h => congrArg Prod.fst (congrArg Prod.fst h)) _ (hX d))
  rintro _ ⟨e, he, rfl⟩
  exact ⟨rfl, he⟩

/-- Three factors stacked on the parts of the edges are the product. -/
theorem glue_edgeParts (A W B : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.glue R (fun a : ι × Fin 3 => (a.1, 2 - a.2.val)) (fun _ => false)
        (CompletedChordAlgebra.pull R (edgePart 0) A *
          (CompletedChordAlgebra.pull R (edgePart 1) W *
            CompletedChordAlgebra.pull R (edgePart 2) B)) = A * W * B := by
  have hp := injective_stackParts (ι := ι)
  have he : ∀ (j : Fin 3) (X : CompletedChordAlgebra R ι),
      CompletedChordAlgebra.glue R (fun a : ι × Fin 3 => (a.1, 2 - a.2.val)) (fun _ => false)
        (CompletedChordAlgebra.pull R (edgePart j) X) = X := fun j X => by
    rw [CompletedChordAlgebra.glue_pull_of_injective (e := fun e => (e, j))
      (fun a e => edgePart_eq_some j a e) hp]
    exact CompletedChordAlgebra.glue_self R (fun _ => 2 - j.val) X
  have h12 : CompletedChordAlgebra.SupportedOn R {a : ι × Fin 3 | a.2 ≠ 0}
      (CompletedChordAlgebra.pull R (edgePart 1) W *
        CompletedChordAlgebra.pull R (edgePart 2) B) := by
    refine ((supportedOn_pull_edgePart 1 W).mono ?_).mul ((supportedOn_pull_edgePart 2 B).mono ?_)
    all_goals intro a ha h0; rw [Set.mem_ofPred_eq, h0] at ha; exact absurd ha (by decide)
  rw [CompletedChordAlgebra.glue_mul_of_supportedOn hp ?_ (supportedOn_pull_edgePart 0 A) h12,
    CompletedChordAlgebra.glue_mul_of_supportedOn hp ?_ (supportedOn_pull_edgePart 1 W)
      (supportedOn_pull_edgePart 2 B), he, he, he, mul_assoc]
  · rintro a (ha : a.2 = 1) b (hb : b.2 = 2) -
    exact Or.inl (by simp [ha, hb])
  · rintro a (ha : a.2 = 0) b (hb : b.2 ≠ 0) -
    refine Or.inl ?_
    simp only [ha, Fin.val_zero]
    have := b.2.isLt
    have : b.2.val ≠ 0 := fun e => hb (Fin.ext e)
    omega

/-- **The windows split off, in the chord algebra.** -/
theorem exists_closures_windows {m : ℕ} (u : ι → Bool) {comp : ι → Fin n} {o : Fin n → List ι}
    (ho : ∀ e i, e ∈ o i ↔ comp e = i) (hnd : ∀ i, (o i).Nodup) (E : Fin m → Set ι)
    (hE : ∀ i j, ∀ e ∈ E i, ∀ f ∈ E j, comp e = comp f → i = j ∧ e = f)
    (A B : CompletedChordAlgebra R ι)
    (hA0 : component (ChordAlgebra.degreePart R ι) 0 A = 1)
    (hB0 : component (ChordAlgebra.degreePart R ι) 0 B = 1)
    (hA : CompletedChordAlgebra.IsComulSquare R A) (hB : CompletedChordAlgebra.IsComulSquare R B)
    (w : Fin m → Bool → CompletedChordAlgebra R ι)
    (hw0 : ∀ i b, component (ChordAlgebra.degreePart R ι) 0 (w i b) = 1)
    (hw : ∀ i b, CompletedChordAlgebra.IsComulSquare R (w i b))
    (hw1 : ∀ i, component (ChordAlgebra.degreePart R ι) 1 (w i true) =
      component (ChordAlgebra.degreePart R ι) 1 (w i false))
    (hwE : ∀ i b, CompletedChordAlgebra.SupportedOn R (E i) (w i b)) :
    ∃ (G : CompletedChordAlgebra R (Fin n)) (W : Fin m → Bool → CompletedChordAlgebra R (Fin n)),
      component (ChordAlgebra.degreePart R (Fin n)) 0 G = 1 ∧
      CompletedChordAlgebra.IsComulSquare R G ∧
      (∀ i b, component (ChordAlgebra.degreePart R (Fin n)) 0 (W i b) = 1) ∧
      (∀ i b, CompletedChordAlgebra.IsComulSquare R (W i b)) ∧
      (∀ i, component (ChordAlgebra.degreePart R (Fin n)) 1 (W i true) =
        component (ChordAlgebra.degreePart R (Fin n)) 1 (W i false)) ∧
      (∀ i b, CompletedChordAlgebra.SupportedOn R (comp '' E i) (W i b)) ∧
      ∀ (b : Fin m → Bool) (d : ℕ),
        ChordAlgebra.closures R comp o (component (ChordAlgebra.degreePart R ι) d
          (CompletedChordAlgebra.glue R (fun a => (a, 0)) u
            (A * (List.ofFn fun i => w i (b i)).prod * B))) =
        ChordAlgebra.closures R (id : Fin n → Fin n) (fun i => [i])
          (component (ChordAlgebra.degreePart R (Fin n)) d
            (G * (List.ofFn fun i => W i (b i)).prod)) := by
  classical
  -- the parts of the edges, turned as the edges, from the top
  let q : ι × Fin 3 → ι × ℕ := fun a => (a.1, if u a.1 then a.2.val else 2 - a.2.val)
  have hq : Function.Injective q := fun a a' h => by
    obtain ⟨h1, h⟩ := Prod.mk.inj h
    refine Prod.ext h1 (Fin.ext ?_)
    rw [← h1] at h
    have := a.2.isLt
    have := a'.2.isLt
    split_ifs at h <;> omega
  let g : ι → List (ι × Fin 3) := fun e =>
    if u e then [(e, 2), (e, 1), (e, 0)] else [(e, 0), (e, 1), (e, 2)]
  have hg : ∀ a c, a ∈ g c ↔ (q a).1 = c := by
    rintro ⟨e, j⟩ c
    constructor
    · intro ha
      simp only [g] at ha
      split_ifs at ha <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha <;>
        rcases ha with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ <;> exact he
    · rintro (rfl : e = c)
      simp only [g]
      split_ifs <;> fin_cases j <;> simp
  have hdec : ∀ c, (g c).Pairwise fun a b => (q b).2 < (q a).2 := fun c => by
    by_cases h : u c <;> simp [g, h, q]
  obtain ⟨hmem, hnd'⟩ := ChordAlgebra.flatMap_lists (fun s i => ho s i) hnd g hg hdec
  let P : ι × Fin 3 → Prop := fun a => a.2 = 1 ∧ ∃ i, a.1 ∈ E i
  have hP : ∀ i, ∀ a ∈ (o i).flatMap g, ∀ b ∈ (o i).flatMap g, P a → P b → a = b := by
    rintro i a ha b hb ⟨ha2, s, hs⟩ ⟨hb2, t, ht⟩
    refine Prod.ext (hE s t a.1 hs b.1 ht ?_).2 (ha2.trans hb2.symm)
    exact ((hmem a i).1 ha).trans ((hmem b i).1 hb).symm
  choose o' hrot hlast using fun i => exists_isRotated_last (hnd' i) (hP i)
  let comp' : ι × Fin 3 → Fin n := fun a => comp a.1
  have ho' : ∀ a, a ∈ o' (comp' a) := fun a =>
    (hrot _).mem_iff.1 ((hmem a _).2 rfl)
  let π : ι × Fin 3 → Fin n × ℕ := ChordAlgebra.circlePiece comp' o'
  have hπ : Function.Injective π := ChordAlgebra.circlePiece_injective ho'
  let r : ι × Fin 3 → Bool := fun a => u a.1
  let rest := CompletedChordAlgebra.pull R (edgePart 0) A *
    CompletedChordAlgebra.pull R (edgePart 2) B
  have hs := fun j X => supportedOn_pull_edgePart (R := R) (ι := ι) j X
  have hsw := fun i b => supportedOn_pull_edgePart_of_supportedOn 1 (hwE i b)
  refine ⟨CompletedChordAlgebra.glue R π r rest,
    fun i b => CompletedChordAlgebra.glue R π r (CompletedChordAlgebra.pull R (edgePart 1) (w i b)),
    component_zero_glue_eq_one hπ r ?_, ((hA.pull _).mul (hB.pull _)).glue _ _,
    fun i b => component_zero_glue_eq_one hπ r
      (CompletedChordAlgebra.component_zero_pull_eq_one R _ (hw0 i b)),
    fun i b => ((hw i b).pull _).glue _ _, fun i => ?_, fun i b d => ?_, fun b d => ?_⟩
  · rw [component_zero_mul, CompletedChordAlgebra.component_zero_pull_eq_one R _ hA0,
      CompletedChordAlgebra.component_zero_pull_eq_one R _ hB0, one_mul]
  · simp only [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_pull, hw1 i]
  · rw [CompletedChordAlgebra.component_glue]
    refine ChordAlgebra.supportedOn_mono ?_
      (ChordAlgebra.glue_mem_supportedOn hπ r (hsw i b d))
    rintro _ ⟨a, ⟨-, ha⟩, rfl⟩
    exact ⟨a.1, ha, rfl⟩
  -- the product on the parts
  have hmid : CompletedChordAlgebra.pull R (edgePart 1) (List.ofFn fun i => w i (b i)).prod =
      ((List.finRange m).map fun i =>
        CompletedChordAlgebra.pull R (edgePart 1) (w i (b i))).prod := by
    rw [map_list_prod, List.ofFn_eq_map, List.map_map]
    rfl
  have hwin : CompletedChordAlgebra.SupportedOn R {a : ι × Fin 3 | P a}
      (CompletedChordAlgebra.pull R (edgePart 1) (List.ofFn fun i => w i (b i)).prod) := by
    rw [hmid]
    refine supportedOn_list_prod fun X hX => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hX
    exact (hsw i (b i)).mono fun a ha => show P a from ⟨ha.1, i, ha.2⟩
  have hX : A * (List.ofFn fun i => w i (b i)).prod * B =
      CompletedChordAlgebra.glue R (fun a : ι × Fin 3 => (a.1, 2 - a.2.val)) (fun _ => false)
        (rest * CompletedChordAlgebra.pull R (edgePart 1) (List.ofFn fun i => w i (b i)).prod) := by
    have hd : Disjoint {a : ι × Fin 3 | a.2 = 1} {a : ι × Fin 3 | a.2 = 2} :=
      Set.disjoint_left.2 fun a ha ha' => absurd (ha.symm.trans ha') (by decide)
    rw [← glue_edgeParts A (List.ofFn fun i => w i (b i)).prod B, mul_assoc,
      (CompletedChordAlgebra.commute_of_supportedOn_of_disjoint hd (hs 1 _) (hs 2 B)).eq]
  have hpl := injective_stackParts (ι := ι)
  have hid : Function.Injective fun a : ι => (a, 0) := fun a b h => (Prod.mk.inj h).1
  rw [hX, CompletedChordAlgebra.glue_glue R hpl hid _ _ hq (t := r) (fun _ => rfl)
    (fun a c (hac : a.1 = c.1) hlt => Or.inr ⟨hac, ?_⟩) (fun a => (Bool.false_xor _).symm),
    CompletedChordAlgebra.component_glue]
  swap
  · simp only [q, ← hac] at hlt ⊢
    have := a.2.isLt
    have := c.2.isLt
    cases hu : u a.1 <;> simp only [hu, if_true, if_false, Bool.false_eq_true] at hlt ⊢ <;> omega
  rw [ChordAlgebra.closures_glue_flatMap R (fun s i => ho s i) hnd hq r g hg hdec,
    ← ChordAlgebra.closures_of_isRotated R hmem hnd' hrot,
    ← ChordAlgebra.closures_glue_circlePiece R ho' r]
  congr 1
  rw [← CompletedChordAlgebra.component_glue,
    CompletedChordAlgebra.glue_mul_of_supportedOn hπ (S := {a | ¬ P a}) ?_ ?_ hwin, hmid,
    glue_list_prod_of_disjoint hπ (fun i => {a : ι × Fin 3 | a.2 = 1 ∧ a.1 ∈ E i})
      (fun i => CompletedChordAlgebra.pull R (edgePart 1) (w i (b i))) (fun i => hsw i (b i))
      ((List.nodup_finRange m).imp fun {i j} hij x hx y hy e =>
        hij (hE i j x.1 hx.2 y.1 hy.2 e).1), List.ofFn_eq_map]
  · intro a (ha : ¬ P a) z (hz : P z) (e : comp' a = comp' z)
    refine Or.inl ?_
    have h1 := hlast _ a (ho' a) z (e ▸ ho' z) ha hz
    have h2 := @List.idxOf_lt_length_of_mem _ z instBEqOfDecidableEq inferInstance _
      (e ▸ ho' z : z ∈ o' (comp' a))
    simp only [π, ChordAlgebra.circlePiece, ← e]
    omega
  · refine ((hs 0 A).mono ?_).mul ((hs 2 B).mono ?_)
    all_goals intro a ha hPa; exact absurd (ha.symm.trans hPa.1) (by decide)

end chord

variable [Fintype ι] {k : Type*} [Field k] {n m : ℕ}

/-- The sites are joined one by one. -/
theorem isJoining_singletons (n : ℕ) : Jacobi.IsJoining (fun _ : Fin n => Jacobi.SiteKind.interval)
    (fun _ : Fin n => Jacobi.SiteKind.circle) fun i => [i] := by
  refine ⟨⟨fun i => List.nodup_singleton i, fun i j hij => ?_,
    fun t => ⟨t, List.mem_singleton_self t⟩⟩, fun i => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  simpa [eq_comm] using hij

/-- **The windows split off.** -/
theorem exists_edgesValue_windows (u : ι → Bool) {comp : ι → Fin n} {o : Fin n → List ι}
    (ho : ∀ e i, e ∈ o i ↔ comp e = i) (hnd : ∀ i, (o i).Nodup) (E : Fin m → Set ι)
    (hE : ∀ i j, ∀ e ∈ E i, ∀ f ∈ E j, comp e = comp f → i = j ∧ e = f)
    (A B : CompletedChordAlgebra k ι)
    (hA0 : component (ChordAlgebra.degreePart k ι) 0 A = 1)
    (hB0 : component (ChordAlgebra.degreePart k ι) 0 B = 1)
    (hA : CompletedChordAlgebra.IsComulSquare k A) (hB : CompletedChordAlgebra.IsComulSquare k B)
    (w : Fin m → Bool → CompletedChordAlgebra k ι)
    (hw0 : ∀ i b, component (ChordAlgebra.degreePart k ι) 0 (w i b) = 1)
    (hw : ∀ i b, CompletedChordAlgebra.IsComulSquare k (w i b))
    (hw1 : ∀ i, component (ChordAlgebra.degreePart k ι) 1 (w i true) =
      component (ChordAlgebra.degreePart k ι) 1 (w i false))
    (hwE : ∀ i b, CompletedChordAlgebra.SupportedOn k (E i) (w i b)) :
    ∃ (G : CompletedChordAlgebra k (Fin n)) (W : Fin m → Bool → CompletedChordAlgebra k (Fin n)),
      component (ChordAlgebra.degreePart k (Fin n)) 0 G = 1 ∧
      CompletedChordAlgebra.IsComulSquare k G ∧
      (∀ i b, component (ChordAlgebra.degreePart k (Fin n)) 0 (W i b) = 1) ∧
      (∀ i b, CompletedChordAlgebra.IsComulSquare k (W i b)) ∧
      (∀ i, component (ChordAlgebra.degreePart k (Fin n)) 1 (W i true) =
        component (ChordAlgebra.degreePart k (Fin n)) 1 (W i false)) ∧
      (∀ i b, CompletedChordAlgebra.SupportedOn k (comp '' E i) (W i b)) ∧
      ∀ (b : Fin m → Bool) (d : ℕ),
        LoopExpansion.edgesValue u comp o d (A * (List.ofFn fun i => w i (b i)).prod * B) =
          Jacobi.TangleSpace.join k _ _ _ (isJoining_singletons n)
            (LoopExpansion.strandClassHom k (Fin n)
              (component (ChordAlgebra.degreePart k (Fin n)) d
                (G * (List.ofFn fun i => W i (b i)).prod))) := by
  obtain ⟨G, W, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_closures_windows u ho hnd E hE A B hA0 hB0 hA hB w hw0 hw hw1 hwE
  refine ⟨G, W, h1, h2, h3, h4, h5, h6, fun b d => ?_⟩
  simp only [LoopExpansion.edgesValue, LinearMap.comp_apply]
  rw [h7 b d]
  exact LoopExpansion.circleClass_closures (isJoining_singletons n).toIsCutting
    (fun i => List.mem_singleton_self i) (isJoining_singletons n) _

end SkeinStructure.NullType

end
