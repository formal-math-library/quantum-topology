import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Degree
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TwoBlock.Factor
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TwoBlock.StrandWords

/-!
# Diagrams on two blocks of strands side by side

A combination on each of the two blocks gives one on both, compatibly with the relations and the
degrees.

## Main definitions

* `Canon.CategorifiedQuantumGroup.blockTensor`: a combination on each block, side by side.
* `Canon.CategorifiedQuantumGroup.blockIdempotent`: the idempotent of the two divided powers.
* `Canon.CategorifiedQuantumGroup.blockPositive`: the combinations of degree above the difference
  of the shifts of two products of divided powers, and the idempotent, modulo the relations.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {lam : X} {s : SignedIndex I} {a b c d m : ℕ} {x y z : SignedSequence I}
  {f g A A' B B' : (quiver R).DiagramAlgebra k}

/-! ### Products of spans modulo the relations -/

/-- A bilinear operation that preserves the relations sends spans modulo relations where it sends
their generators. -/
lemma map₂_mem_of_mem_sup {x' y' : SignedSequence I} {μ μ' : X}
    (F : (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k →ₗ[k]
      (quiver R).DiagramAlgebra k)
    {SA SB : Set ((quiver R).DiagramAlgebra k)} {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (hA : A ∈ Submodule.span k SA ⊔ (presentation R P).relations μ x y)
    (hB : B ∈ Submodule.span k SB ⊔ (presentation R P).relations μ' x' y')
    (hSA : SA ⊆ (quiver R).diagrams k x y) (hSB : SB ⊆ (quiver R).diagrams k x' y')
    (hl : ∀ r ∈ (presentation R P).relations μ x y, ∀ q ∈ (quiver R).diagrams k x' y', F r q ∈ M)
    (hr : ∀ p ∈ (quiver R).diagrams k x y, ∀ r ∈ (presentation R P).relations μ' x' y', F p r ∈ M)
    (h : ∀ p ∈ SA, ∀ q ∈ SB, F p q ∈ M) : F A B ∈ M := by
  obtain ⟨p, hp, r, hr', rfl⟩ := Submodule.mem_sup.1 hA
  obtain ⟨q, hq, r', hr'', rfl⟩ := Submodule.mem_sup.1 hB
  have hq' : q ∈ (quiver R).diagrams k x' y' := Submodule.span_le.2 hSB hq
  have hp' : p ∈ (quiver R).diagrams k x y := Submodule.span_le.2 hSA hp
  rw [map_add F, LinearMap.add_apply]
  refine add_mem ?_ (hl r hr' _ (add_mem hq' (relations_le_diagrams _ _ _ hr'')))
  rw [map_add]
  refine add_mem ?_ (hr p hp' r' hr'')
  have h₁ : ∀ p₁ ∈ SA, F p₁ q ∈ M := fun p₁ h₁ =>
    Submodule.span_le (p := M.comap (F p₁)).2 (fun q₁ h₂ => h p₁ h₁ q₁ h₂) hq
  exact Submodule.span_le (p := M.comap (F.flip q)).2 h₁ hp

/-- Products of spans modulo relations. -/
lemma mul_mem_of_mem_sup {SA SB : Set ((quiver R).DiagramAlgebra k)}
    {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (hA : A ∈ Submodule.span k SA ⊔ (presentation R P).relations lam x y)
    (hB : B ∈ Submodule.span k SB ⊔ (presentation R P).relations lam y z)
    (hSA : SA ⊆ (quiver R).diagrams k x y) (hSB : SB ⊆ (quiver R).diagrams k y z)
    (hM : (presentation R P).relations lam x z ≤ M)
    (h : ∀ p ∈ SA, ∀ q ∈ SB, p * q ∈ M) : A * B ∈ M :=
  map₂_mem_of_mem_sup (LinearMap.mul k _) hA hB hSA hSB
    (fun _ hr _ hq => hM (mul_mem_relations_right (S := presentation R P) hr hq))
    (fun _ hp _ hr => hM (mul_mem_relations_left (S := presentation R P) hp hr)) h

/-- A span modulo relations between two fixed factors. -/
lemma mul_mul_mem_of_mem_sup {w : SignedSequence I} {SF : Set ((quiver R).DiagramAlgebra k)}
    {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (hf : f ∈ Submodule.span k SF ⊔ (presentation R P).relations lam y z)
    (hA : A ∈ (quiver R).diagrams k x y) (hB : B ∈ (quiver R).diagrams k z w)
    (hM : (presentation R P).relations lam x w ≤ M) (h : ∀ q ∈ SF, A * q * B ∈ M) :
    A * f * B ∈ M := by
  obtain ⟨q, hq, r, hr, rfl⟩ := Submodule.mem_sup.1 hf
  rw [mul_add, add_mul]
  refine add_mem ?_ (hM (mul_mem_relations_right (S := presentation R P)
    (mul_mem_relations_left (S := presentation R P) hA hr) hB))
  clear hf
  induction hq using Submodule.span_induction with
  | mem q hq => exact h q hq
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add q q' _ _ hq hq' => rw [mul_add, add_mul]; exact add_mem hq hq'
  | smul c q _ hq => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hq

/-- Membership passes along congruences above the relations. -/
lemma mem_of_congr {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (hM : (presentation R P).relations lam x y ≤ M)
    (h : (presentation R P).Congr lam x y f g) (hg : g ∈ M) : f ∈ M := by
  simpa using add_mem (hM h) hg

variable (R P) in
/-- The span, modulo the relations, of the homogeneous combinations of degree at least `n`. -/
def atLeast (lam : X) (x y : SignedSequence I) (n : ℤ) :
    Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {a | ∃ j, n ≤ j ∧ a ∈ (quiver R).homogeneousDiagrams k lam x y j} ⊔
    (presentation R P).relations lam x y

lemma mem_atLeast {n j : ℤ} (h : n ≤ j)
    (ha : f ∈ (quiver R).homogeneousDiagrams k lam x y j) : f ∈ atLeast R P lam x y n :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨j, h, ha⟩)

lemma atLeast_subset_diagrams {n : ℤ} :
    {a | ∃ j, n ≤ j ∧ a ∈ (quiver R).homogeneousDiagrams k lam x y j} ⊆
      ((quiver R).diagrams k x y : Set ((quiver R).DiagramAlgebra k)) :=
  fun _ ⟨_, _, ha⟩ => homogeneousDiagrams_le _ _ _ _ ha

lemma mul_mem_atLeast {n n' p : ℤ} (hp : p ≤ n + n') (hA : A ∈ atLeast R P lam x y n)
    (hB : B ∈ atLeast R P lam y z n') : A * B ∈ atLeast R P lam x z p := by
  refine mul_mem_of_mem_sup hA hB atLeast_subset_diagrams atLeast_subset_diagrams (by exact
    le_sup_right) ?_
  rintro u ⟨j, hj, hu⟩ v ⟨j', hj', hv⟩
  exact mem_atLeast (by omega) (mul_mem_homogeneousDiagrams hu hv rfl)

/-! ### The tensor of a diagram on each block -/

variable (k R) in
/-- A combination on each of two blocks of strands, side by side. -/
def blockTensor (s : SignedIndex I) (a b : ℕ) :
    (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k →ₗ[k]
      (quiver R).DiagramAlgebra k :=
  (LinearMap.mul k _).compl₁₂
    ((quiver R).whisker k [] (List.replicate b s.swap)).toLinearMap
    ((quiver R).whisker k (List.replicate a s) []).toLinearMap

lemma blockTensor_apply (A B : (quiver R).DiagramAlgebra k) :
    blockTensor k R s a b A B = (quiver R).whisker k [] (List.replicate b s.swap) A *
      (quiver R).whisker k (List.replicate a s) [] B :=
  rfl

@[simp] lemma blockTensor_one : blockTensor k R s a b 1 1 = 1 := by simp [blockTensor_apply]

lemma blockTensor_mem (hA : A ∈ (quiver R).diagrams k (List.replicate a s) (List.replicate a s))
    (hB : B ∈ (quiver R).diagrams k (List.replicate b s.swap) (List.replicate b s.swap)) :
    blockTensor k R s a b A B ∈ (quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) := by
  refine mul_mem_diagrams (y := twoBlock s a b) ?_ ?_
  · simpa [twoBlock] using whisker_mem_diagrams [] (List.replicate b s.swap) hA
  · simpa [twoBlock] using whisker_mem_diagrams (List.replicate a s) [] hB

lemma blockTensor_mem_homogeneous {p q : ℤ}
    (hA : A ∈ (quiver R).homogeneousDiagrams k (lam + R.seqWeight (List.replicate b s.swap))
      (List.replicate a s) (List.replicate a s) p)
    (hB : B ∈ (quiver R).homogeneousDiagrams k lam (List.replicate b s.swap)
      (List.replicate b s.swap) q) :
    blockTensor k R s a b A B ∈
      (quiver R).homogeneousDiagrams k lam (twoBlock s a b) (twoBlock s a b) (p + q) := by
  refine mul_mem_homogeneousDiagrams (y := twoBlock s a b) ?_ ?_ rfl
  · simpa [twoBlock] using whisker_mem_homogeneousDiagrams [] (List.replicate b s.swap)
      (by simp) hA
  · simpa [twoBlock] using whisker_mem_homogeneousDiagrams (List.replicate a s) []
      (by simp) hB

lemma blockTensor_mem_relations_left
    (hA : A ∈ (presentation R P).relations (lam + R.seqWeight (List.replicate b s.swap))
      (List.replicate a s) (List.replicate a s))
    (hB : B ∈ (quiver R).diagrams k (List.replicate b s.swap) (List.replicate b s.swap)) :
    blockTensor k R s a b A B ∈
      (presentation R P).relations lam (twoBlock s a b) (twoBlock s a b) := by
  refine mul_mem_relations_right (S := presentation R P) (y := twoBlock s a b) ?_ ?_
  · simpa [twoBlock] using whisker_mem_relations (S := presentation R P) []
      (List.replicate b s.swap) (by simp) hA
  · simpa [twoBlock] using whisker_mem_diagrams (List.replicate a s) [] hB

lemma blockTensor_mem_relations_right
    (hA : A ∈ (quiver R).diagrams k (List.replicate a s) (List.replicate a s))
    (hB : B ∈ (presentation R P).relations lam (List.replicate b s.swap)
      (List.replicate b s.swap)) :
    blockTensor k R s a b A B ∈
      (presentation R P).relations lam (twoBlock s a b) (twoBlock s a b) := by
  refine mul_mem_relations_left (S := presentation R P) (y := twoBlock s a b) ?_ ?_
  · simpa [twoBlock] using whisker_mem_diagrams [] (List.replicate b s.swap) hA
  · simpa [twoBlock] using whisker_mem_relations (S := presentation R P) (List.replicate a s) []
      (by simp) hB

/-- Spans on each block, side by side. -/
lemma blockTensor_mem_of_mem_sup {SA SB : Set ((quiver R).DiagramAlgebra k)}
    {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (hA : A ∈ Submodule.span k SA ⊔ (presentation R P).relations
      (lam + R.seqWeight (List.replicate b s.swap)) (List.replicate a s) (List.replicate a s))
    (hB : B ∈ Submodule.span k SB ⊔ (presentation R P).relations lam
      (List.replicate b s.swap) (List.replicate b s.swap))
    (hSA : SA ⊆ (quiver R).diagrams k (List.replicate a s) (List.replicate a s))
    (hSB : SB ⊆ (quiver R).diagrams k (List.replicate b s.swap) (List.replicate b s.swap))
    (hM : (presentation R P).relations lam (twoBlock s a b) (twoBlock s a b) ≤ M)
    (h : ∀ p ∈ SA, ∀ q ∈ SB, blockTensor k R s a b p q ∈ M) :
    blockTensor k R s a b A B ∈ M :=
  map₂_mem_of_mem_sup (blockTensor k R s a b) hA hB hSA hSB
    (fun _ hr _ hq => hM (blockTensor_mem_relations_left hr hq))
    (fun _ hp _ hr => hM (blockTensor_mem_relations_right hp hr)) h

lemma blockTensor_mem_atLeast {p q r : ℤ} (hr : r ≤ p + q)
    (hA : A ∈ atLeast R P (lam + R.seqWeight (List.replicate b s.swap))
      (List.replicate a s) (List.replicate a s) p)
    (hB : B ∈ atLeast R P lam (List.replicate b s.swap) (List.replicate b s.swap) q) :
    blockTensor k R s a b A B ∈ atLeast R P lam (twoBlock s a b) (twoBlock s a b) r := by
  refine blockTensor_mem_of_mem_sup hA hB atLeast_subset_diagrams atLeast_subset_diagrams
    (by exact le_sup_right) ?_
  rintro u ⟨j, hj, hu⟩ v ⟨j', hj', hv⟩
  exact mem_atLeast (by omega) (blockTensor_mem_homogeneous hu hv)

/-- Diagrams on different blocks commute. -/
lemma blockTensor_mul
    (hA : A ∈ (quiver R).diagrams k (List.replicate a s) (List.replicate a s))
    (hA' : A' ∈ (quiver R).diagrams k (List.replicate a s) (List.replicate a s))
    (hB : B ∈ (quiver R).diagrams k (List.replicate b s.swap) (List.replicate b s.swap))
    (hB' : B' ∈ (quiver R).diagrams k (List.replicate b s.swap) (List.replicate b s.swap)) :
    (presentation R P).Congr lam (twoBlock s a b) (twoBlock s a b)
      (blockTensor k R s a b A B * blockTensor k R s a b A' B')
      (blockTensor k R s a b (A * A') (B * B')) := by
  have hs : (presentation R P).Congr lam (twoBlock s a b) (twoBlock s a b)
      ((quiver R).whisker k (List.replicate a s) [] B *
        (quiver R).whisker k [] (List.replicate b s.swap) A')
      ((quiver R).whisker k [] (List.replicate b s.swap) A' *
        (quiver R).whisker k (List.replicate a s) [] B) := by
    simpa [twoBlock] using
      (slide (S := presentation R P) (lam := lam) (u := []) (m := []) (v := []) hA' hB).symm
  have hl : (quiver R).whisker k [] (List.replicate b s.swap) A ∈
      (quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) := by
    simpa [twoBlock] using whisker_mem_diagrams [] (List.replicate b s.swap) hA
  have hr : (quiver R).whisker k (List.replicate a s) [] B' ∈
      (quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) := by
    simpa [twoBlock] using whisker_mem_diagrams (List.replicate a s) [] hB'
  refine (Congr.of_eq (S := presentation R P) ?_).trans
    (((Congr.mul_left (S := presentation R P) hl hs).mul_right hr).trans (Congr.of_eq (S :=
      presentation R P) ?_))
  · simp only [blockTensor_apply, mul_assoc]
  · simp only [blockTensor_apply, map_mul, mul_assoc]

lemma blockTensor_congr
    (hA : A ∈ (quiver R).diagrams k (List.replicate a s) (List.replicate a s))
    (hB' : B' ∈ (quiver R).diagrams k (List.replicate b s.swap) (List.replicate b s.swap))
    (h : (presentation R P).Congr (lam + R.seqWeight (List.replicate b s.swap))
      (List.replicate a s) (List.replicate a s) A A')
    (h' : (presentation R P).Congr lam (List.replicate b s.swap) (List.replicate b s.swap) B B') :
    (presentation R P).Congr lam (twoBlock s a b) (twoBlock s a b)
      (blockTensor k R s a b A B) (blockTensor k R s a b A' B') := by
  have h₁ := blockTensor_mem_relations_left (P := P) h hB'
  have h₂ := blockTensor_mem_relations_right (P := P) hA h'
  simp only [map_sub, LinearMap.sub_apply] at h₁ h₂
  simpa [Congr] using add_mem h₂ h₁

/-! ### The idempotent and the words of two blocks -/

variable (k R) in
/-- The idempotent of the product of the two divided powers. -/
def blockIdempotent (s : SignedIndex I) (a b : ℕ) : (quiver R).DiagramAlgebra k :=
  blockTensor k R s a b (dividedIdempotentDiagram k R s a) (dividedIdempotentDiagram k R s.swap b)

lemma dividedIdempotentDiagram_mem_diagrams (s : SignedIndex I) (m : ℕ) :
    dividedIdempotentDiagram k R s m ∈
      (quiver R).diagrams k (List.replicate m s) (List.replicate m s) :=
  homogeneousDiagrams_le _ _ _ _ (dividedIdempotentDiagram_mem R (0 : X) s m)

lemma blockIdempotent_mem_homogeneous :
    blockIdempotent k R s a b ∈
      (quiver R).homogeneousDiagrams k lam (twoBlock s a b) (twoBlock s a b) 0 := by
  simpa [blockIdempotent] using blockTensor_mem_homogeneous
    (dividedIdempotentDiagram_mem (k := k) R (lam + R.seqWeight (List.replicate b s.swap)) s a)
    (dividedIdempotentDiagram_mem (k := k) R lam s.swap b)

lemma blockIdempotent_mem :
    blockIdempotent k R s a b ∈ (quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) :=
  homogeneousDiagrams_le _ _ _ _ (blockIdempotent_mem_homogeneous (lam := (0 : X)))

variable (R P) in
lemma blockIdempotent_mul_self (lam : X) (s : SignedIndex I) (a b : ℕ) :
    (presentation R P).Congr lam (twoBlock s a b) (twoBlock s a b)
      (blockIdempotent k R s a b * blockIdempotent k R s a b) (blockIdempotent k R s a b) :=
  (blockTensor_mul (dividedIdempotentDiagram_mem_diagrams s a)
    (dividedIdempotentDiagram_mem_diagrams s a)
    (dividedIdempotentDiagram_mem_diagrams s.swap b)
    (dividedIdempotentDiagram_mem_diagrams s.swap b)).trans
    (blockTensor_congr
      (mul_mem_diagrams (dividedIdempotentDiagram_mem_diagrams s a)
        (dividedIdempotentDiagram_mem_diagrams s a))
      (dividedIdempotentDiagram_mem_diagrams s.swap b)
      (isIdempotent_dividedIdempotentDiagram R P _ s a)
      (isIdempotent_dividedIdempotentDiagram R P lam s.swap b))

variable (R P) in
/-- The tensors of a word in dots and crossings on each block. -/
def blockWordTensors (s : SignedIndex I) (a b : ℕ) : Set ((quiver R).DiagramAlgebra k) :=
  {w | ∃ p ∈ strandWords R P s a, ∃ q ∈ strandWords R P s.swap b,
    w = blockTensor k R s a b p q}

lemma blockWordTensors_subset : blockWordTensors R P s a b ⊆
    ((quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) :
      Set ((quiver R).DiagramAlgebra k)) := by
  rintro _ ⟨p, -, q, -, rfl⟩
  exact blockTensor_mem p.2 q.2

lemma one_mem_blockWordTensors : (1 : (quiver R).DiagramAlgebra k) ∈ blockWordTensors R P s a b :=
  ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-! ### Positive spans -/

/-- The difference of the shifts of the products of divided powers on two pairs of blocks. -/
def shiftGap (D : CartanDatum I) (s : SignedIndex I) (a b c d : ℕ) : ℤ :=
  D.d s.index * ((c.choose 2 + d.choose 2 : ℤ) - (a.choose 2 + b.choose 2))

variable (k R) in
/-- The combinations of degree above the gap of the shifts, and the idempotent. -/
def positiveSet (lam : X) (s : SignedIndex I) (a b c d : ℕ) :
    Set ((quiver R).DiagramAlgebra k) :=
  {f | ∃ n, shiftGap D s a b c d < n ∧
      f ∈ (quiver R).homogeneousDiagrams k lam (twoBlock s a b) (twoBlock s c d) n} ∪
    {f | a = c ∧ b = d ∧ f = blockIdempotent k R s a b}

variable (R P) in
/-- The span of the combinations of degree above the gap of the shifts and the idempotent, modulo
the relations. -/
def blockPositive (lam : X) (s : SignedIndex I) (a b c d : ℕ) :
    Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k (positiveSet k R lam s a b c d) ⊔
    (presentation R P).relations lam (twoBlock s a b) (twoBlock s c d)

lemma positiveSet_subset : positiveSet k R lam s a b c d ⊆
    ((quiver R).diagrams k (twoBlock s a b) (twoBlock s c d) :
      Set ((quiver R).DiagramAlgebra k)) := by
  rintro f (⟨n, -, hn⟩ | ⟨rfl, rfl, rfl⟩)
  exacts [homogeneousDiagrams_le _ _ _ _ hn, blockIdempotent_mem]

lemma atLeast_le_blockPositive {n : ℤ} (h : shiftGap D s a b c d < n) :
    atLeast R P lam (twoBlock s a b) (twoBlock s c d) n ≤ blockPositive R P lam s a b c d := by
  refine sup_le_sup_right (Submodule.span_mono ?_) _
  rintro f ⟨j, hj, hf⟩
  exact Or.inl ⟨j, h.trans_le hj, hf⟩

lemma blockPositive_subset_diagrams : blockPositive R P lam s a b c d ≤
    (quiver R).diagrams k (twoBlock s a b) (twoBlock s c d) :=
  sup_le (Submodule.span_le.2 positiveSet_subset) (relations_le_diagrams _ _ _)

/-- Positive spans compose. -/
lemma mul_mem_blockPositive {c' d' : ℕ} (hf : f ∈ blockPositive R P lam s a b c d)
    (hg : g ∈ blockPositive R P lam s c d c' d') :
    f * g ∈ blockPositive R P lam s a b c' d' := by
  refine mul_mem_of_mem_sup hf hg positiveSet_subset positiveSet_subset (by exact le_sup_right) ?_
  rintro u (⟨n, hn, hu⟩ | ⟨rfl, rfl, rfl⟩) v (⟨n', hn', hv⟩ | ⟨rfl, rfl, rfl⟩)
  · refine Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨n + n', ?_,
      mul_mem_homogeneousDiagrams hu hv rfl⟩))
    simp only [shiftGap, mul_sub, mul_add] at hn hn' ⊢
    linarith
  · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl
      ⟨n, hn, mul_mem_homogeneousDiagrams hu blockIdempotent_mem_homogeneous (add_zero n)⟩))
  · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl
      ⟨n', hn', mul_mem_homogeneousDiagrams blockIdempotent_mem_homogeneous hv (zero_add n')⟩))
  · exact mem_of_congr (by exact le_sup_right) (blockIdempotent_mul_self R P lam s a b)
      (Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨rfl, rfl, rfl⟩)))

end CategorifiedQuantumGroup

end Canon

end
