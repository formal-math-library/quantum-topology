import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Sl2
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TwoBlock.Degree
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Square

/-!
# Morphisms between products of two divided powers

A morphism between composites of two summands is the class of a diagram between their juxtaposed
idempotents. So the bound on the degrees of diagrams between two blocks gives the morphisms between
the shifts of `E^(a) F^(b) 1_n`, and of `F^(b) E^(a) 1_n`, in degrees at most zero.

## Main statements

* `Canon.CategorifiedQuantumGroup.divEF_hom_eq_zero`, `divFE_hom_eq_zero`
* `Canon.CategorifiedQuantumGroup.divEF_end_eq_smul`, `divFE_end_eq_smul`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

namespace TwoPresentation.Completion

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam mu : X} {Y Z : Completion S lam mu}

/-- A morphism between objects with one entry is fixed by the two idempotents. -/
lemma apply_eq_of_unique (f : Y ⟶ Z) {i : Y.X.ι} {j : Z.X.ι} (hi : ∀ x, x = i)
    (hj : ∀ x, x = j) :
    f.f i j = Y.p i i ≫ f.f i j ≫ Z.p j j := by
  conv_lhs => rw [← f.comm]
  rw [Mat_.comp_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun x _ hx => absurd (hi x) hx),
    Mat_.comp_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun x _ hx => absurd (hj x) hx)]

/-- Morphisms between objects with one entry are equal when their entries are. -/
lemma hom_ext_of_unique {f g : Y ⟶ Z} {i : Y.X.ι} {j : Z.X.ι} (hi : ∀ x, x = i)
    (hj : ∀ x, x = j) (h : f.f i j = g.f i j) : f = g :=
  Karoubi.hom_ext _ _ (funext fun x => funext fun y => by rw [hi x, hj y]; exact h)

end TwoPresentation.Completion

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I} {R : RootDatum D X}
  {P : KLRParameters D k} {lam nu nu' mu : X} {v w v' w' : SignedSequence I}

variable (h : lam + R.seqWeight v = nu) (h' : nu + R.seqWeight w = mu) (t t' : ℤ)
  {a b : (quiver R).DiagramAlgebra k}
  (ha : a ∈ (quiver R).homogeneousDiagrams k nu w w 0)
  (ha' : (presentation R P).Congr nu w w (a * a) a)
  (hb : b ∈ (quiver R).homogeneousDiagrams k lam v v 0)
  (hb' : (presentation R P).Congr lam v v (b * b) b)

include ha ha' hb hb'

/-- A morphism into a shifted composite of two summands vanishes when every diagram of its degree
between the juxtaposed idempotents lies in the relations. -/
theorem eq_zero_of_juxtapose_mem_relations (g : lam + R.seqWeight v' = nu')
    (g' : nu' + R.seqWeight w' = mu) (u u' z : ℤ) {c d : (quiver R).DiagramAlgebra k}
    (hc : c ∈ (quiver R).homogeneousDiagrams k nu' w' w' 0)
    (hc' : (presentation R P).Congr nu' w' w' (c * c) c)
    (hd : d ∈ (quiver R).homogeneousDiagrams k lam v' v' 0)
    (hd' : (presentation R P).Congr lam v' v' (d * d) d)
    (H : ∀ e ∈ (quiver R).homogeneousDiagrams k lam (w ++ v) (w' ++ v') (t + t' - (u + u' + z)),
      ((quiver R).whisker k [] v a * (quiver R).whisker k w [] b) * (e *
        ((quiver R).whisker k [] v' c * (quiver R).whisker k w' [] d)) ∈
        (presentation R P).relations lam (w ++ v) (w' ++ v'))
    (f : Completion.hcomp (summand (R := R) (P := P) h' t a ha ha') (summand h t' b hb hb') ⟶
      (Completion.hcomp (summand g' u c hc hc') (summand g u' d hd hd')).shiftBy z) : f = 0 := by
  refine Completion.hom_ext_of_unique (i := (PUnit.unit, PUnit.unit))
    (j := (PUnit.unit, PUnit.unit)) (fun _ => rfl) (fun _ => rfl) ?_
  obtain ⟨⟨e, he⟩, hfe⟩ :=
    Submodule.Quotient.mk_surjective _ (f.f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
  refine (Completion.apply_eq_of_unique f (fun _ => rfl) (fun _ => rfl)).trans ?_
  rw [← hfe]
  exact (Submodule.Quotient.mk_eq_zero _).2 (H e he)

/-- An endomorphism of a composite of two summands is a multiple of the identity when every
diagram of degree zero between the juxtaposed idempotents is one of them. -/
theorem eq_smul_id_of_juxtapose_congr
    (H : ∀ e ∈ (quiver R).homogeneousDiagrams k lam (w ++ v) (w ++ v) 0, ∃ n : k,
      (presentation R P).Congr lam (w ++ v) (w ++ v)
        (((quiver R).whisker k [] v a * (quiver R).whisker k w [] b) * (e *
          ((quiver R).whisker k [] v a * (quiver R).whisker k w [] b)))
        (n • ((quiver R).whisker k [] v a * (quiver R).whisker k w [] b)))
    (f : Completion.hcomp (summand (R := R) (P := P) h' t a ha ha') (summand h t' b hb hb') ⟶
      Completion.hcomp (summand h' t a ha ha') (summand h t' b hb hb')) :
    ∃ n : k, f = n • 𝟙 _ := by
  obtain ⟨⟨e, he⟩, hfe⟩ :=
    Submodule.Quotient.mk_surjective _ (f.f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
  obtain ⟨n, hn⟩ := H e (sub_self (t + t') ▸ he)
  refine ⟨n, Completion.hom_ext_of_unique (i := (PUnit.unit, PUnit.unit))
    (j := (PUnit.unit, PUnit.unit)) (fun _ => rfl) (fun _ => rfl) ?_⟩
  refine (Completion.apply_eq_of_unique f (fun _ => rfl) (fun _ => rfl)).trans ?_
  rw [← hfe]
  refine Eq.trans ?_ ((Submodule.mkQ _).map_smul n _)
  exact (Submodule.Quotient.eq _).2 hn

omit ha ha' hb hb'

/-- A morphism into a shift of another product of two divided powers of opposite signs vanishes
in degrees at most zero, unless both products are the same and the shift is zero. -/
theorem dividedPower_hom_eq_zero [P.IsCyclic] {s : SignedIndex I} {a b c d : ℕ}
    (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a)
    (h : lam + R.seqWeight (List.replicate b s.swap) = nu)
    (h' : nu + R.seqWeight (List.replicate a s) = mu)
    (g : lam + R.seqWeight (List.replicate d s.swap) = nu')
    (g' : nu' + R.seqWeight (List.replicate c s) = mu) {t : ℤ} (ht : 0 ≤ t)
    (hne : (a, b) ≠ (c, d) ∨ 0 < t)
    (f : Completion.hcomp (dividedPower R P s a h') (dividedPower R P s.swap b h) ⟶
      (Completion.hcomp (dividedPower R P s c g') (dividedPower R P s.swap d g)).shiftBy t) :
    f = 0 := by
  have hd : s.swap.index = s.index := by cases s <;> rfl
  refine eq_zero_of_juxtapose_mem_relations h h' _ _ (dividedIdempotentDiagram_mem R nu s a)
    (isIdempotent_dividedIdempotentDiagram R P nu s a) (dividedIdempotentDiagram_mem R lam s.swap b)
    (isIdempotent_dividedIdempotentDiagram R P lam s.swap b) g g' _ _ t
    (dividedIdempotentDiagram_mem R nu' s c)
    (isIdempotent_dividedIdempotentDiagram R P nu' s c)
    (dividedIdempotentDiagram_mem R lam s.swap d)
    (isIdempotent_dividedIdempotentDiagram R P lam s.swap d) (fun e he => ?_) f
  rw [← mul_assoc]
  refine sandwich_mem_relations hlam he ?_ ?_
  · simp only [shiftGap, hd]; linarith
  · rcases hne with hne | hlt
    · by_contra! hcon
      exact hne (by rw [hcon.1, hcon.2.1])
    · refine Or.inr (Or.inr ?_)
      simp only [shiftGap, hd]; linarith

/-- The endomorphisms of a product of two divided powers of opposite signs are the scalar
multiples of the identity. -/
theorem dividedPower_end_eq_smul [P.IsCyclic] {s : SignedIndex I}
    {a b : ℕ}
    (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a)
    (h : lam + R.seqWeight (List.replicate b s.swap) = nu)
    (h' : nu + R.seqWeight (List.replicate a s) = mu)
    (f : Completion.hcomp (dividedPower R P s a h') (dividedPower R P s.swap b h) ⟶
      Completion.hcomp (dividedPower R P s a h') (dividedPower R P s.swap b h)) :
    ∃ n : k, f = n • 𝟙 _ := by
  refine eq_smul_id_of_juxtapose_congr h h' _ _ (dividedIdempotentDiagram_mem R nu s a)
    (isIdempotent_dividedIdempotentDiagram R P nu s a) (dividedIdempotentDiagram_mem R lam s.swap b)
    (isIdempotent_dividedIdempotentDiagram R P lam s.swap b) (fun e he => ?_) f
  obtain ⟨c, hc⟩ := exists_sandwich_congr_smul (P := P) hlam he
  exact ⟨c, by rw [← mul_assoc]; exact hc⟩

section sl2

variable {P : KLRParameters (CartanDatum.typeA 1) k} [P.IsCyclic] {n m : ℤ} {a b c d : ℕ}

/-- For `n ≤ b - a` a map from `E^(a) F^(b) 1_n` to a nonnegative shift of another such product
vanishes, unless the products are the same and the shift is zero. -/
theorem divEF_hom_eq_zero (h : n + 2 * a - 2 * b = m) (h' : n + 2 * c - 2 * d = m)
    (hn : n ≤ (b : ℤ) - a) {t : ℤ} (hne : (a, b) ≠ (c, d) ∨ 0 < t) (ht : 0 ≤ t)
    (f : divEF P a b h ⟶ (divEF P c d h').shiftBy t) : f = 0 :=
  dividedPower_hom_eq_zero (s := SignedIndex.pos (0 : Fin 1))
    (by simpa [SignedIndex.sign] using hn) _ _ _ _ ht hne f

/-- For `b - a ≤ n` a map from `F^(b) E^(a) 1_n` to a nonnegative shift of another such product
vanishes, unless the products are the same and the shift is zero. -/
theorem divFE_hom_eq_zero (h : n + 2 * a - 2 * b = m) (h' : n + 2 * c - 2 * d = m)
    (hn : (b : ℤ) - a ≤ n) {t : ℤ} (hne : (a, b) ≠ (c, d) ∨ 0 < t) (ht : 0 ≤ t)
    (f : divFE P a b h ⟶ (divFE P c d h').shiftBy t) : f = 0 :=
  dividedPower_hom_eq_zero (s := SignedIndex.neg (0 : Fin 1))
    (by simp [SignedIndex.sign]; omega) _ _ _ _ ht
    (hne.imp_left fun hh he => hh (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))) f

/-- For `n ≤ b - a` the endomorphisms of `E^(a) F^(b) 1_n` are scalar multiples of the
identity. -/
theorem divEF_end_eq_smul (h : n + 2 * a - 2 * b = m) (hn : n ≤ (b : ℤ) - a)
    (f : divEF P a b h ⟶ divEF P a b h) : ∃ e : k, f = e • 𝟙 _ :=
  dividedPower_end_eq_smul (s := SignedIndex.pos (0 : Fin 1))
    (by simpa [SignedIndex.sign] using hn) _ _ f

/-- For `b - a ≤ n` the endomorphisms of `F^(b) E^(a) 1_n` are scalar multiples of the
identity. -/
theorem divFE_end_eq_smul (h : n + 2 * a - 2 * b = m) (hn : (b : ℤ) - a ≤ n)
    (f : divFE P a b h ⟶ divFE P a b h) : ∃ e : k, f = e • 𝟙 _ :=
  dividedPower_end_eq_smul (s := SignedIndex.neg (0 : Fin 1))
    (by simp [SignedIndex.sign]; omega) _ _ f

end sl2

end CategorifiedQuantumGroup

end Canon
