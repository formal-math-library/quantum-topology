import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.Circles
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Degree

/-!
# Dots times circles next to one strand

The combinations of products of dots on a strand and circles on one fixed side of it are closed
under products. Bubbles, fake ones included, lie in the span of the circles.

## Main results

* `Canon.CategorifiedQuantumGroup.rightSpan`, `leftSpan`: circles right, left of a strand.
* `Canon.CategorifiedQuantumGroup.mul_mem_rightSpan`, `mul_mem_leftSpan`: closure under products.
* `Canon.CategorifiedQuantumGroup.whisker_mem_rightSpan`, `whisker_mem_leftSpan`: bubbles.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable {lam : X} {s : SignedIndex I}
  {a b x : (quiver R).DiagramAlgebra k}

variable (R P) in
/-- The combinations of products of circles, modulo the relations. -/
def circleSpan (lam : X) : Submodule k ((quiver R).DiagramAlgebra k) :=
  (circles k R).toSubmodule ⊔ (presentation R P).relations lam [] []

variable (R P) in
/-- Dots on a strand times circles right of it, modulo the relations. -/
def rightSpan (lam : X) (s : SignedIndex I) : Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {e | ∃ (i : ℕ), ∃ b ∈ circles k R,
      e = dotAt k R [] s [] ^ i * (quiver R).whisker k [s] [] b} ⊔
    (presentation R P).relations lam [s] [s]

variable (R P) in
/-- Dots on a strand times circles left of it, modulo the relations. -/
def leftSpan (lam : X) (s : SignedIndex I) : Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {e | ∃ (i : ℕ), ∃ b ∈ circles k R,
      e = dotAt k R [] s [] ^ i * (quiver R).whisker k [] [s] b} ⊔
    (presentation R P).relations lam [s] [s]

lemma circle_mem_diagrams (u : SignedIndex I) (m : ℕ) :
    circle k R u m ∈ (quiver R).diagrams k [] [] :=
  mul_mem_diagrams (mul_mem_diagrams (generator_mem_diagrams [] (cup u) [])
    (pow_dotAt_mem_diagrams [] u [u.swap] m)) (generator_mem_diagrams [] (cap u) [])

lemma circles_le_diagrams (hb : b ∈ circles k R) : b ∈ (quiver R).diagrams k [] [] := by
  induction hb using Algebra.adjoin_induction with
  | mem e he => obtain ⟨p, rfl⟩ := he; exact circle_mem_diagrams p.1 p.2
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_diagrams [])
  | add e e' _ _ he he' => exact add_mem he he'
  | mul e e' _ _ he he' => exact mul_mem_diagrams he he'

/-! ### The span of the circles -/

lemma circles_le_circleSpan (hb : b ∈ circles k R) : b ∈ circleSpan R P lam :=
  Submodule.mem_sup_left hb

lemma mem_circleSpan_of_congr (ha : a ∈ circleSpan R P lam)
    (h : (presentation R P).Congr lam [] [] b a) : b ∈ circleSpan R P lam := by
  simpa [circleSpan] using add_mem ((le_sup_right : _ ≤ circleSpan R P lam) h) ha

lemma circleSpan_le_diagrams : circleSpan R P lam ≤ (quiver R).diagrams k [] [] :=
  sup_le (fun _ h => circles_le_diagrams h) (relations_le_diagrams lam [] [])

lemma mul_mem_circleSpan (ha : a ∈ circleSpan R P lam) (hb : b ∈ circleSpan R P lam) :
    a * b ∈ circleSpan R P lam := by
  have hb' := circleSpan_le_diagrams hb
  obtain ⟨a₁, ha₁, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b₁, hb₁, r', hr', rfl⟩ := Submodule.mem_sup.1 hb
  rw [add_mul, mul_add]
  exact add_mem (add_mem (circles_le_circleSpan (mul_mem ha₁ hb₁))
    (Submodule.mem_sup_right (mul_mem_relations_left (circles_le_diagrams ha₁) hr')))
    (Submodule.mem_sup_right (relations_mul_mem hr hb'))

lemma clockwiseCircle_mem_circleSpan (i : I) (m : ℕ) :
    clockwiseCircle k R i m ∈ circleSpan R P lam :=
  circles_le_circleSpan (circle_mem_circles (pos i) m)

lemma counterclockwiseCircle_mem_circleSpan (i : I) (m : ℕ) :
    counterclockwiseCircle k R i m ∈ circleSpan R P lam :=
  mem_circleSpan_of_congr (circles_le_circleSpan (circle_mem_circles (neg i) m))
    (circle_neg_congr R P lam i m).symm

lemma adjoin_le_circleSpan {f : ℕ → (quiver R).DiagramAlgebra k}
    (hf : ∀ m, f m ∈ circleSpan R P lam) (ha : a ∈ Algebra.adjoin k (Set.range f)) :
    a ∈ circleSpan R P lam := by
  induction ha using Algebra.adjoin_induction with
  | mem e he => obtain ⟨m, rfl⟩ := he; exact hf m
  | algebraMap c => exact circles_le_circleSpan (Subalgebra.algebraMap_mem _ c)
  | add e e' _ _ he he' => exact add_mem he he'
  | mul e e' _ _ he he' => exact mul_mem_circleSpan he he'

lemma clockwiseBubble_mem_circleSpan (i : I) (w : X) (j : ℕ) :
    clockwiseBubble k R i w j ∈ circleSpan R P lam := by
  rw [clockwiseBubble]
  split_ifs with h
  · exact clockwiseCircle_mem_circleSpan i _
  · exact adjoin_le_circleSpan (counterclockwiseCircle_mem_circleSpan i)
      (fakeClockwiseBubble_mem_adjoin i w j)

lemma counterclockwiseBubble_mem_circleSpan (i : I) (w : X) (j : ℕ) :
    counterclockwiseBubble k R i w j ∈ circleSpan R P lam := by
  rw [counterclockwiseBubble]
  split_ifs with h
  · exact counterclockwiseCircle_mem_circleSpan i _
  · exact adjoin_le_circleSpan (clockwiseCircle_mem_circleSpan i)
      (fakeCounterclockwiseBubble_mem_adjoin i w j)

/-! ### The two spans of a strand -/

/-- The span of dots times the image of the circles under a map to one side of the strand is
closed under products. -/
private lemma mul_mem_side {M : Submodule k ((quiver R).DiagramAlgebra k)}
    {φ : (quiver R).DiagramAlgebra k →ₐ[k] (quiver R).DiagramAlgebra k}
    (hM : M = Submodule.span k {e | ∃ (i : ℕ), ∃ b ∈ circles k R,
      e = dotAt k R [] s [] ^ i * φ b} ⊔ (presentation R P).relations lam [s] [s])
    (hφ : ∀ b ∈ circles k R, φ b ∈ (quiver R).diagrams k [s] [s] ∧ ∀ p : ℕ,
      (presentation R P).Congr lam [s] [s] (φ b * dotAt k R [] s [] ^ p)
        (dotAt k R [] s [] ^ p * φ b))
    (ha : a ∈ M) (hb : b ∈ M) : a * b ∈ M := by
  set S := {e | ∃ (i : ℕ), ∃ b ∈ circles k R, e = dotAt k R [] s [] ^ i * φ b} with hS
  have hd : ∀ p : ℕ, dotAt k R [] s [] ^ p ∈ (quiver R).diagrams k [s] [s] := fun p =>
    pow_dotAt_mem_diagrams [] s [] p
  have hgen : ∀ e ∈ S, e ∈ (quiver R).diagrams k [s] [s] := by
    rintro _ ⟨p, c, hc, rfl⟩
    exact mul_mem_diagrams (hd p) (hφ c hc).1
  have hspan : Submodule.span k S ≤ (quiver R).diagrams k [s] [s] := Submodule.span_le.2 hgen
  have hb' : b ∈ (quiver R).diagrams k [s] [s] :=
    sup_le hspan (relations_le_diagrams lam [s] [s]) (hM ▸ hb)
  subst hM
  obtain ⟨a₁, ha₁, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b₁, hb₁, r', hr', rfl⟩ := Submodule.mem_sup.1 hb
  rw [add_mul, mul_add]
  refine add_mem (add_mem ?_ (Submodule.mem_sup_right (mul_mem_relations_left (hspan ha₁) hr')))
    (Submodule.mem_sup_right (relations_mul_mem hr hb'))
  have key : ∀ e ∈ S, ∀ e' ∈ S,
      e * e' ∈ Submodule.span k S ⊔ (presentation R P).relations lam [s] [s] := by
    rintro _ ⟨p, c, hc, rfl⟩ _ ⟨q, c', hc', rfl⟩
    have h : (presentation R P).Congr lam [s] [s]
        (dotAt k R [] s [] ^ p * φ c * (dotAt k R [] s [] ^ q * φ c'))
        (dotAt k R [] s [] ^ (p + q) * φ (c * c')) := by
      refine (Congr.of_eq (by simp [mul_assoc])).trans ((((Congr.mul_left (S := presentation R P)
        (hd p) ((hφ c hc).2 q)).mul_right (hφ c' hc').1)).trans (Congr.of_eq ?_))
      simp [pow_add, mul_assoc]
    have h' : dotAt k R [] s [] ^ (p + q) * φ (c * c') ∈ Submodule.span k S :=
      Submodule.subset_span ⟨p + q, c * c', mul_mem hc hc', rfl⟩
    simpa using add_mem ((le_sup_right : _ ≤ Submodule.span k S ⊔ _) h)
      (Submodule.mem_sup_left h')
  have h₁ : ∀ e ∈ S, e * b₁ ∈ Submodule.span k S ⊔ (presentation R P).relations lam [s] [s] := by
    intro e he
    exact (Submodule.span_le (p := (Submodule.span k S ⊔
      (presentation R P).relations lam [s] [s]).comap (LinearMap.mulLeft k e))).2 (key e he) hb₁
  exact (Submodule.span_le (p := (Submodule.span k S ⊔
    (presentation R P).relations lam [s] [s]).comap (LinearMap.mulRight k b₁))).2 h₁ ha₁

lemma mul_mem_rightSpan (ha : a ∈ rightSpan R P lam s) (hb : b ∈ rightSpan R P lam s) :
    a * b ∈ rightSpan R P lam s := by
  refine mul_mem_side (φ := (quiver R).whisker k [s] []) rfl (fun c hc => ⟨?_, fun p => ?_⟩) ha hb
  · simpa using whisker_mem_diagrams [s] [] (circles_le_diagrams hc)
  · simpa [map_pow, whisker_slice, dotAt] using
      (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] s [] p) (circles_le_diagrams hc)).symm

lemma mul_mem_leftSpan (ha : a ∈ leftSpan R P lam s) (hb : b ∈ leftSpan R P lam s) :
    a * b ∈ leftSpan R P lam s := by
  refine mul_mem_side (φ := (quiver R).whisker k [] [s]) rfl (fun c hc => ⟨?_, fun p => ?_⟩) ha hb
  · simpa using whisker_mem_diagrams [] [s] (circles_le_diagrams hc)
  · simpa [map_pow, whisker_slice, dotAt] using
      slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
        (circles_le_diagrams hc) (pow_dotAt_mem_diagrams (k := k) (R := R) [] s [] p)

lemma relations_le_rightSpan :
    (presentation R P).relations lam [s] [s] ≤ rightSpan R P lam s :=
  le_sup_right

lemma relations_le_leftSpan :
    (presentation R P).relations lam [s] [s] ≤ leftSpan R P lam s :=
  le_sup_right

lemma mem_rightSpan_of_congr (ha : a ∈ rightSpan R P lam s)
    (h : (presentation R P).Congr lam [s] [s] b a) : b ∈ rightSpan R P lam s := by
  simpa using add_mem (relations_le_rightSpan h) ha

lemma mem_leftSpan_of_congr (ha : a ∈ leftSpan R P lam s)
    (h : (presentation R P).Congr lam [s] [s] b a) : b ∈ leftSpan R P lam s := by
  simpa using add_mem (relations_le_leftSpan h) ha

lemma pow_mem_rightSpan (p : ℕ) : dotAt k R [] s [] ^ p ∈ rightSpan R P lam s :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨p, 1, one_mem _, by simp⟩)

lemma pow_mem_leftSpan (p : ℕ) : dotAt k R [] s [] ^ p ∈ leftSpan R P lam s :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨p, 1, one_mem _, by simp⟩)

/-- Bubbles right of the strand are in the right span. -/
lemma whisker_mem_rightSpan (hb : b ∈ circleSpan R P lam) :
    (quiver R).whisker k [s] [] b ∈ rightSpan R P lam s := by
  obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.1 hb
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨0, c, hc, by simp⟩))
    (relations_le_rightSpan ?_)
  simpa using whisker_mem_relations (S := presentation R P) (mu := lam) [s] [] (by simp) hr

/-- Bubbles left of the strand are in the left span. -/
lemma whisker_mem_leftSpan (hb : b ∈ circleSpan R P (lam + R.seqWeight [s])) :
    (quiver R).whisker k [] [s] b ∈ leftSpan R P lam s := by
  obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.1 hb
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨0, c, hc, by simp⟩))
    (relations_le_leftSpan ?_)
  simpa using whisker_mem_relations (S := presentation R P) [] [s] rfl hr

/-- Products of closed diagrams whose images lie in a set closed under products. -/
private lemma orientedSpan_map_mem {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (h1 : (1 : (quiver R).DiagramAlgebra k) ∈ M) (hmul : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M)
    {φ : (quiver R).DiagramAlgebra k →ₐ[k] (quiver R).DiagramAlgebra k}
    {f : ℕ → (quiver R).DiagramAlgebra k} (hf : ∀ m, φ (f m) ∈ M) {w : X}
    (hr : ∀ r ∈ (presentation R P).relations w [] [], φ r ∈ M)
    (hx : x ∈ orientedSpan R P w f) : φ x ∈ M := by
  obtain ⟨c, hc, r, hr', rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem ?_ (hr r hr')
  clear hx
  induction hc using Algebra.adjoin_induction with
  | mem e he => obtain ⟨m, rfl⟩ := he; exact hf m
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c h1
  | add e e' _ _ he he' => rw [map_add]; exact add_mem he he'
  | mul e e' _ _ he he' => rw [map_mul]; exact hmul _ he _ he'

/-- If the circles of one orientation left of the strand are in the right span, then so is
everything they generate. -/
lemma orientedSpan_left_mem_rightSpan {f : ℕ → (quiver R).DiagramAlgebra k}
    (hf : ∀ m, (quiver R).whisker k [] [s] (f m) ∈ rightSpan R P lam s)
    (hx : x ∈ orientedSpan R P (lam + R.seqWeight [s]) f) :
    (quiver R).whisker k [] [s] x ∈ rightSpan R P lam s := by
  refine orientedSpan_map_mem
    (by simpa using pow_mem_rightSpan (R := R) (P := P) (lam := lam) (s := s) 0)
    (fun _ ha _ hb => mul_mem_rightSpan ha hb) hf (fun r hr => relations_le_rightSpan ?_) hx
  simpa using whisker_mem_relations (S := presentation R P) [] [s] rfl hr

/-- If the circles of one orientation right of the strand are in the left span, then so is
everything they generate. -/
lemma orientedSpan_right_mem_leftSpan {f : ℕ → (quiver R).DiagramAlgebra k}
    (hf : ∀ m, (quiver R).whisker k [s] [] (f m) ∈ leftSpan R P lam s)
    (hx : x ∈ orientedSpan R P lam f) :
    (quiver R).whisker k [s] [] x ∈ leftSpan R P lam s := by
  refine orientedSpan_map_mem
    (by simpa using pow_mem_leftSpan (R := R) (P := P) (lam := lam) (s := s) 0)
    (fun _ ha _ hb => mul_mem_leftSpan ha hb) hf (fun r hr => relations_le_leftSpan ?_) hx
  simpa using whisker_mem_relations (S := presentation R P) (mu := lam) [s] [] (by simp) hr

end CategorifiedQuantumGroup

end Canon
