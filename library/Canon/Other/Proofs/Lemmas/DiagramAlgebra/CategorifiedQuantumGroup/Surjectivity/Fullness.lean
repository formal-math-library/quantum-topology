import Canon.Other.Proofs.Lemmas.Category.FactorsThroughMat
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.SortedImage

/-!
# The sorted functor is full modulo shorter sequences

If sorted words span the diagrams between sorted sequences modulo shorter sequences, then every
2-arrow between the 1-arrows of two projective modules over `R(ν) ⊗ R(ν') ⊗` closed diagrams is
the image of a map of modules up to 2-arrows through shorter sequences.

## Main statements

* `Canon.CategorifiedQuantumGroup.exists_map_sub_mem_factorsThrough`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents TensorProduct

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [Field k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu : X}

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex MonoidAlgebra
open GradedTwoQuiver hiding degree source target

open scoped Classical

/-- The shifted sequences with fewer than `n` entries. -/
def ShortPath (n : ℕ) (M : (presentation R P).ShiftedPath lam mu) : Prop := M.path.length < n

/-- The products of homogeneous diagrams through short sequences. -/
def shortProducts (lam : X) (n : ℕ) (x y : SignedSequence I) (d : ℤ) :
    Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {e | ∃ z : SignedSequence I, z.length < n ∧ ∃ i : ℤ,
    ∃ a ∈ (quiver R).homogeneousDiagrams k lam x z i,
    ∃ b ∈ (quiver R).homogeneousDiagrams k lam z y (d - i), e = a * b}

lemma shortProducts_le (n : ℕ) (x y : SignedSequence I) (d : ℤ) :
    shortProducts (k := k) (R := R) lam n x y d ≤
      (quiver R).homogeneousDiagrams k lam x y d := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨z, -, i, a, ha, b, hb, rfl⟩
  exact mul_mem_homogeneousDiagrams ha hb (add_sub_cancel i d)

/-- The homogeneous parts of a product through a short sequence are such products. -/
lemma homogeneousPart_mul_mem_shortProducts {n : ℕ} {x y z : SignedSequence I}
    (hz : z.length < n) {d : ℤ}
    {p q : (quiver R).DiagramAlgebra k} (hp : p ∈ (quiver R).diagrams k x z)
    (hq : q ∈ (quiver R).diagrams k z y) :
    (quiver R).homogeneousPart k lam d (p * q) ∈ shortProducts lam n x y d := by
  rw [diagrams, supported_eq_span_single] at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨q', hq', rfl⟩ := hq
    have hqh : (single q' 1 : (quiver R).DiagramAlgebra k) ∈
        (quiver R).homogeneousDiagrams k lam z y (diagramDegree lam (FreeMonoid.toList q')) := by
      rw [homogeneousDiagrams, supported_eq_span_single]
      exact Submodule.subset_span ⟨q', ⟨hq', rfl⟩, rfl⟩
    rw [homogeneousPart_mul hp hqh]
    exact Submodule.subset_span ⟨z, hz, _, _, homogeneousPart_mem hp, _,
      by rwa [sub_sub_cancel], rfl⟩
  | zero => simp
  | add q q' _ _ hq hq' => rw [mul_add, map_add]; exact add_mem hq hq'
  | smul c q _ hq => rw [mul_smul_comm, map_smul]; exact Submodule.smul_mem _ c hq

/-- A homogeneous combination through short sequences is one of homogeneous such products, modulo
the relations. -/
lemma mem_shortProducts {n : ℕ} {x y : SignedSequence I} {d : ℤ}
    {a : (quiver R).DiagramAlgebra k} (ha : a ∈ (quiver R).homogeneousDiagrams k lam x y d)
    (h : a ∈ shortSpan R P lam n x y) :
    a ∈ shortProducts lam n x y d ⊔ (presentation R P).relations lam x y := by
  refine SetLike.le_def.1 (sup_le_sup_right ?_ _)
    (mem_map_homogeneousPart_sup_relations (S := presentation R P) relation_homogeneous _ ha h)
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨z, hz, p, hp, q, hq, rfl⟩, rfl⟩
  exact homogeneousPart_mul_mem_shortProducts hz hp hq

/-- There are no diagrams between paths of different weights. -/
lemma diagrams_eq_bot {x y : SignedSequence I} (h : R.seqWeight x ≠ R.seqWeight y) :
    (quiver R).diagrams k x y = ⊥ := by
  rw [diagrams, supported_eq_span_single, Submodule.span_eq_bot]
  rintro _ ⟨p, hp, rfl⟩
  exact absurd (by simpa using IsDiagram.pathWeight_eq hp) h

/-- A 2-arrow given by a combination through short sequences is a sum of maps through them. -/
lemma homMk_mem_factorsThrough {M N : (presentation R P).ShiftedPath lam mu} {n : ℕ}
    {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (h : a ∈ shortSpan R P lam n M.path N.path) :
    ShiftedPath.homMk (M := M) (N := N) a ha ∈ factorsThrough (ShortPath n) M N := by
  obtain ⟨b, hb, r, hr, hbr⟩ := Submodule.mem_sup.1 (mem_shortProducts ha h)
  suffices key : ∀ (c : k) (hc : c • b ∈ (quiver R).homogeneousDiagrams k lam M.path N.path
      (M.shift - N.shift)), ShiftedPath.homMk (M := M) (N := N) (c • b) hc ∈
        factorsThrough (ShortPath n) M N by
    have hb' : (1 : k) • b ∈ (quiver R).homogeneousDiagrams k lam M.path N.path
        (M.shift - N.shift) := by
      rw [one_smul]; exact shortProducts_le _ _ _ _ hb
    rw [ShiftedPath.homMk_eq (M := M) (N := N) (b := (1 : k) • b) ha hb'
      (by show a - (1 : k) • b ∈ _; rw [one_smul, ← hbr, add_sub_cancel_left]; exact hr)]
    exact key 1 hb'
  clear ha h hbr
  induction hb using Submodule.span_induction with
  | mem e he =>
    intro c hc
    obtain ⟨z, hz, i, p, hp, q, hq, rfl⟩ := he
    by_cases hw : R.seqWeight M.path = R.seqWeight z
    swap
    · have hp0 : p = 0 := by
        have := homogeneousDiagrams_le _ _ _ _ hp
        rwa [diagrams_eq_bot hw, Submodule.mem_bot] at this
      rw [ShiftedPath.homMk_eq (M := M) (N := N) (b := 0) hc (Submodule.zero_mem _)
        (Congr.of_eq (by simp [hp0]))]
      exact zero_mem _
    have hzw : lam + (presentation R P).quiver.pathWeight z = mu := by
      have := M.weight_eq
      simp only [quiver_pathWeight] at this ⊢
      rwa [← hw]
    let Z : (presentation R P).ShiftedPath lam mu := ⟨z, hzw, M.shift - i⟩
    have hp' : c • p ∈ (quiver R).homogeneousDiagrams k lam M.path Z.path
        (M.shift - Z.shift) := by
      simpa [Z] using Submodule.smul_mem _ c hp
    have hq' : q ∈ (quiver R).homogeneousDiagrams k lam Z.path N.path (Z.shift - N.shift) := by
      simpa [Z, sub_right_comm] using hq
    refine AddSubgroup.subset_closure ⟨Z, ShiftedPath.homMk (M := M) (N := Z) (c • p) hp',
      ShiftedPath.homMk (M := Z) (N := N) q hq', hz, ?_⟩
    refine (ShiftedPath.homMk_comp (M := M) (N := Z) (M' := N) _ _ hp' hq').trans
      (ShiftedPath.homMk_eq (M := M) (N := N) _ hc (Congr.of_eq (smul_mul_assoc c p q)))
  | zero =>
    intro c hc
    rw [ShiftedPath.homMk_eq (M := M) (N := N) (b := 0) hc (Submodule.zero_mem _)
      (Congr.of_eq (smul_zero c))]
    exact zero_mem _
  | add b b' hb₁ hb₂ h₁ h₂ =>
    intro c hc
    have h₁' := Submodule.smul_mem _ c (shortProducts_le _ _ _ _ hb₁)
    have h₂' := Submodule.smul_mem _ c (shortProducts_le _ _ _ _ hb₂)
    rw [ShiftedPath.homMk_eq (M := M) (N := N) (b := c • b + c • b') hc (add_mem h₁' h₂')
      (Congr.of_eq (smul_add c b b'))]
    exact add_mem (h₁ c h₁') (h₂ c h₂')
  | smul r' b hb₁ h₁ =>
    intro c hc
    have h' : (c * r') • b ∈ (quiver R).homogeneousDiagrams k lam M.path N.path
        (M.shift - N.shift) := by rw [← smul_smul]; exact hc
    rw [ShiftedPath.homMk_eq (M := M) (N := N) (b := (c * r') • b) hc h'
      (Congr.of_eq (smul_smul c r' b))]
    exact h₁ _ h'

variable {ν ν' : I →₀ ℕ}

variable (R P lam) in
/-- The combinations of one degree between two sorted sequences that are the only entry of the
image of some element. -/
def sortedImage (s t : Seq ν × (Seq ν' × Unit)) (d : ℤ) :
    Submodule k ((quiver R).DiagramAlgebra k) where
  carrier := {b | ∃ (hb : b ∈ (quiver R).homogeneousDiagrams k lam (sortedPaths ν ν' s)
      (sortedPaths ν ν' t) d), ∃ c ∈ sortedPiece R P lam ν ν' d, sortedMap R P lam ν ν' c =
      PathRing.mk (PathRing.single s t b (homogeneousDiagrams_le _ _ _ _ hb))}
  add_mem' := by
    rintro b b' ⟨hb, c, hc, e⟩ ⟨hb', c', hc', e'⟩
    refine ⟨add_mem hb hb', c + c', add_mem hc hc', ?_⟩
    rw [map_add, e, e', ← map_add]
    exact congrArg _ (Subtype.ext (Matrix.single_add s t b b').symm)
  zero_mem' := ⟨Submodule.zero_mem _, 0, Submodule.zero_mem _, by
    rw [map_zero, ← map_zero PathRing.mk]
    exact congrArg _ (Subtype.ext (Matrix.single_zero s t).symm)⟩
  smul_mem' := by
    rintro r b ⟨hb, c, hc, e⟩
    refine ⟨Submodule.smul_mem _ r hb, r • c, Submodule.smul_mem _ r hc, ?_⟩
    rw [map_smul, e, ← map_smul]
    exact congrArg _ (Subtype.ext (Matrix.smul_single r s t b))

variable [P.IsCyclic] (htop : SortedSpanning R P lam)

include htop in
/-- A homogeneous combination between sorted sequences is the image of a homogeneous element
whose image has no other entries, modulo shorter sequences. -/
lemma exists_sub_mem_shortSpan (s t : Seq ν × (Seq ν' × Unit)) {d : ℤ}
    {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam (sortedPaths ν ν' s) (sortedPaths ν ν' t) d) :
    ∃ (c : SortedAlgebra R P lam ν ν') (b : (quiver R).DiagramAlgebra k)
      (hb : b ∈ (quiver R).homogeneousDiagrams k lam (sortedPaths ν ν' s) (sortedPaths ν ν' t) d),
      c ∈ sortedPiece R P lam ν ν' d ∧
      sortedMap R P lam ν ν' c =
        PathRing.mk (PathRing.single s t b (homogeneousDiagrams_le _ _ _ _ hb)) ∧
      a - b ∈ shortSpan R P lam (size ν + size ν') (sortedPaths ν ν' s) (sortedPaths ν ν' t) := by
  have hlen : s.1.1.length + s.2.1.1.reverse.length = size ν + size ν' := by
    rw [List.length_reverse, Seq.length_eq, Seq.length_eq]
  have h₁ := htop s.1.1 s.2.1.1.reverse t.1.1 t.2.1.1.reverse
    (Multiset.coe_eq_coe.1 (s.1.2.trans t.1.2.symm))
    ((List.reverse_perm _).trans ((Multiset.coe_eq_coe.1 (s.2.1.2.trans t.2.1.2.symm)).trans
      (List.reverse_perm _).symm))
  rw [← sortedPaths_eq, ← sortedPaths_eq, hlen] at h₁
  have h₂ : a ∈ sortedImage R P lam s t d ⊔
      shortSpan R P lam (size ν + size ν') (sortedPaths ν ν' s)
      (sortedPaths ν ν' t) := by
    obtain ⟨b, hb, r, hr, rfl⟩ := Submodule.mem_sup.1 (h₁ (homogeneousDiagrams_le _ _ _ _ ha))
    have e := homogeneousPart_of_mem (n := d) ha
    rw [if_pos rfl] at e
    rw [← e, map_add]
    refine Submodule.add_mem_sup ?_ ?_
    · refine SetLike.le_def.1 ?_ (Submodule.mem_map_of_mem hb)
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t', ht', m, c, hw', hc, he⟩ :=
        exists_sortedMap_eq_single (P := P) (lam := lam) hw s rfl
      obtain rfl : t' = t := by
        obtain ⟨t₁, t₂, ⟨⟩⟩ := t'
        obtain ⟨u₁, u₂, ⟨⟩⟩ := t
        rw [sortedPaths_eq, sortedPaths_eq] at ht'
        obtain ⟨h, h'⟩ := sortedSequence_inj ht'
        obtain rfl := (Seq.ext h : t₁ = u₁)
        obtain rfl := (Seq.ext (List.reverse_injective h') : t₂ = u₂)
        rfl
      rw [homogeneousPart_of_mem hw']
      split
      case isTrue h => subst h; exact ⟨hw', c, hc, he⟩
      case isFalse => exact Submodule.zero_mem _
    · refine shortSpan_le (M := (shortSpan R P lam (size ν + size ν') (sortedPaths ν ν' s)
        (sortedPaths ν ν' t)).comap ((quiver R).homogeneousPart k lam d)) (fun z p q hz hp hq => ?_)
        (fun e he => relations_le_shortSpan
          (homogeneousPart_mem_relations (S := presentation R P) relation_homogeneous d he)) hr
      show (quiver R).homogeneousPart k lam d (p * q) ∈ shortSpan R P lam _ _ _
      refine SetLike.le_def.1 ?_ (homogeneousPart_mul_mem_shortProducts (lam := lam) hz hp hq)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, i, p, hp, q, hq, rfl⟩
      exact mul_mem_shortSpan hz (homogeneousDiagrams_le _ _ _ _ hp)
        (homogeneousDiagrams_le _ _ _ _ hq)
  obtain ⟨b, ⟨hb, c, hc, e⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 h₂
  exact ⟨c, b, hb, hc, e, by rwa [add_sub_cancel_left]⟩

include htop in
/-- A 2-arrow between two shifted sorted sequences is, modulo shorter sequences, the only nonzero
entry of some homogeneous element. -/
lemma exists_entry_sub_mem (s t : Seq ν × (Seq ν' × Unit)) (d d' : ℤ)
    (f : (⟨sortedPaths ν ν' s, seqWeight_sortedPaths (R := R) P lam ν ν' s, d⟩ :
      (presentation R P).ShiftedPath lam (sortedWeight R lam ν ν')) ⟶
        ⟨sortedPaths ν ν' t, seqWeight_sortedPaths (R := R) P lam ν ν' t, d'⟩) :
    ∃ (c : SortedAlgebra R P lam ν ν') (hc : c ∈ sortedPiece R P lam ν ν' (d - d')),
      (f - entryHom (seqWeight_sortedPaths (R := R) P lam ν ν') (sortedMap R P lam ν ν')
          (fun h => sortedMap_mem_homogeneous R P lam ν ν' h) s t d d' c hc ∈
        factorsThrough (ShortPath (size ν + size ν')) _ _) ∧
      ∀ s' t', s' ≠ s ∨ t' ≠ t →
        entryHom (seqWeight_sortedPaths (R := R) P lam ν ν') (sortedMap R P lam ν ν')
          (fun h => sortedMap_mem_homogeneous R P lam ν ν' h) s' t' d d' c hc = 0 := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  obtain ⟨c, b, hb, hc, hcb, hab⟩ := exists_sub_mem_shortSpan htop (d := d - d') s t ha
  refine ⟨c, hc, ?_, fun s' t' h => entryHom_eq_zero_of_single _ _ _ hc hcb h⟩
  rw [entryHom_of_single _ _ _ hc hb hcb]
  exact homMk_mem_factorsThrough
    (M := (⟨sortedPaths ν ν' s, seqWeight_sortedPaths (R := R) P lam ν ν' s, d⟩ :
      (presentation R P).ShiftedPath lam (sortedWeight R lam ν ν')))
    (N := ⟨sortedPaths ν ν' t, seqWeight_sortedPaths (R := R) P lam ν ν' t, d'⟩)
    (sub_mem ha hb) hab

include htop in
/-- Every 2-arrow between images comes from a map of modules, modulo shorter sequences. -/
theorem exists_map_sub_mem_factorsThrough (Y Y' : GradedProjective (sortedPiece R P lam ν ν'))
    (f : (sortedFunctor R P lam ν ν').obj Y ⟶ (sortedFunctor R P lam ν ν').obj Y') :
    ∃ g : Y ⟶ Y', f - (sortedFunctor R P lam ν ν').map g ∈
      factorsThrough (embeddedClass (ShortPath (size ν + size ν'))) _ _ := by
  obtain ⟨g, hg, hmem⟩ := exists_projectiveMatHom_sub_mem
    (seqWeight_sortedPaths (R := R) P lam ν ν') (sortedMap R P lam ν ν')
    (fun h => sortedMap_mem_homogeneous R P lam ν ν' h)
    (fun M N => factorsThrough (ShortPath (size ν + size ν')) M N)
    (exists_entry_sub_mem htop) Y Y' f.f
  obtain ⟨g', hg'⟩ := exists_map_sub_eq (seqWeight_sortedPaths (R := R) P lam ν ν')
    (sortedMap R P lam ν ν') (fun h => sortedMap_mem_homogeneous R P lam ν ν' h) f g hg
  exact ⟨g', factorsThrough_of_entries _ _ hmem hg'⟩

end CategorifiedQuantumGroup

end Canon

end
