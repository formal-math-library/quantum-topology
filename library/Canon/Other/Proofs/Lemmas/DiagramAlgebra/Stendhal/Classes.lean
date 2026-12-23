import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Projective
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.RightStrand
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.IntegralFormMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Surjectivity
import Canon.Other.Proofs.QuantumGroup.HighestWeightTensor

/-!
# Classes of the projectives of Stendhal triples

Appending KLR diagrams makes `K₀(T^lam)` a right module over `K₀(R)`, and appending a red strand
maps `K₀(T^{init lam})` to `K₀(T^lam)`. Both send the classes of triples to classes of triples,
and up to nonzero factors these classes span.

## Main definitions

* `Canon.TensorProductAlgebra.classOfList P lam l`: the class of the triple with strands `l`.
* `Canon.TensorProductAlgebra.appendClass`: appending the class of a KLR projective.
* `Canon.TensorProductAlgebra.inductionClass`: induction along a new black strand.
* `Canon.TensorProductAlgebra.redClass`: appending a red strand.

## Main statements

* `Canon.TensorProductAlgebra.exists_smul_mem_span_classOfList`: the rational spanning.
-/

noncomputable section

namespace Canon

universe u v

open CategoryTheory
open scoped Classical

variable {I : Type u} {D : CartanDatum I}

namespace GradedProjective

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

/-- The class of a module cut out by the zero matrix vanishes. -/
lemma K0.of_eq_zero_of_idem {X : GradedProjective 𝒜} (h : X.idem = 0) : K0.of X = 0 := by
  have h0 : 𝟙 X = 0 := GradedProjective.hom_ext h
  let b : Limits.BinaryBicone X X := ⟨X, 0, 0, 0, 0, by simp [h0], by simp, by simp, by simp [h0]⟩
  have hb := SplitK0.of_bicone b (Limits.isBinaryBilimitOfTotal b (by simp [b, h0]))
  exact (add_eq_left.1 hb.symm : SplitK0.of X = 0)

variable {B : Type*} [Ring B] [Algebra k B] {ℬ : ℤ → Submodule k B} [SetLike.GradedMonoid ℬ]
  (φ : A →ₙₐ[k] B) (hφ : ∀ ⦃n : ℤ⦄ ⦃b : A⦄, b ∈ 𝒜 n → φ b ∈ ℬ n)

/-- Induction along a map of algebras, on Grothendieck groups. -/
def K0.mapObjHom : K0 𝒜 →ₗ[LaurentPolynomial ℤ] K0 ℬ :=
  let f : K0 𝒜 →+ K0 ℬ := SplitK0.map (mapFunctor φ hφ)
  { f with
    map_smul' := K0.map_smul_of_shift f fun n X => by
      refine (SplitK0.map_of (mapFunctor φ hφ) ((shift n).obj X)).trans ?_
      refine (K0.of_eq_of_iso (isoOfEquiv (X := mapObj φ hφ ((shift n).obj X))
        (Y := (shift n).obj (mapObj φ hφ X)) (Equiv.refl X.index) (fun _ => rfl) rfl)).trans ?_
      rw [← K0.T_smul_of]
      exact congrArg _ (SplitK0.map_of (mapFunctor φ hφ) X).symm }

/-- Its value on the class of a module. -/
@[simp] lemma K0.mapObjHom_of (X : GradedProjective 𝒜) :
    K0.mapObjHom φ hφ (K0.of X) = K0.of (mapObj φ hφ X) :=
  SplitK0.map_of (mapFunctor φ hφ) X

end GradedProjective

namespace Stendhal

/-- A list is a triple exactly when it has the right number of red strands. -/
lemma exists_triple_val {ℓ : ℕ} {l : List (Option I)} :
    (∃ (ν : I →₀ ℕ) (w : Triple ν ℓ), w.1 = l) ↔ redCount l = ℓ := by
  refine ⟨fun ⟨_, w, h⟩ => h ▸ w.redCount_eq, fun h => ?_⟩
  refine ⟨Multiset.toFinsupp (l.filterMap id : Multiset I), ⟨l, ?_⟩, rfl⟩
  rw [Multiset.toFinsupp_toMultiset, ← h, Multiset.map_coe]
  clear h
  induction l with
  | nil => simp [redCount]
  | cons p l ih =>
    rcases p with _ | i
    · rw [← Multiset.cons_coe, ih]
      simp [redCount, Multiset.replicate_succ]
    · rw [← Multiset.cons_coe, ih]
      simp [redCount, ← Multiset.cons_coe, Multiset.cons_add]

/-- Black strands do not count. -/
lemma redCount_append_map_some (l : List (Option I)) (w : List I) :
    redCount (l ++ w.map some) = redCount l := by
  induction l with
  | nil => induction w with
    | nil => rfl
    | cons i w ih => simpa [redCount] using ih
  | cons p l ih => rcases p with _ | i <;> simp [redCount, ih]

/-- A red strand counts once. -/
lemma redCount_append_none (l : List (Option I)) : redCount (l ++ [none]) = redCount l + 1 := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with _ | i <;> simp [redCount, ih]

end Stendhal

namespace TensorProductAlgebra

open Stendhal

variable {k : Type v} [CommRing k] (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- The class of the projective of the triple with strands `l`, and `0` when there is none. -/
def classOfList (l : List (Option I)) : K0 P lam :=
  if h : ∃ (ν : I →₀ ℕ) (w : Triple ν ℓ), w.1 = l then
    K0.of P lam (projective P lam h.choose_spec.choose) else 0

/-- The colour content of a triple is that of its strands. -/
lemma content_eq_of_val_eq {ν ν' : I →₀ ℕ} {w : Triple ν ℓ} {w' : Triple ν' ℓ}
    (h : w.1 = w'.1) : ν = ν' := by
  have := w.2.symm.trans ((congrArg _ h).trans w'.2)
  simpa using congrArg Multiset.toFinsupp
    (Multiset.map_injective (Option.some_injective _) (add_right_cancel this))

/-- On the strands of a triple it is the class of the projective of the triple. -/
@[simp] lemma classOfList_val {ν : I →₀ ℕ} (w : Triple ν ℓ) :
    classOfList P lam w.1 = K0.of P lam (projective P lam w) := by
  have h : ∃ (ν' : I →₀ ℕ) (w' : Triple ν' ℓ), w'.1 = w.1 := ⟨ν, w, rfl⟩
  suffices key : ∀ (ν' : I →₀ ℕ) (w' : Triple ν' ℓ), w'.1 = w.1 →
      K0.of P lam (projective P lam w') = K0.of P lam (projective P lam w) by
    rw [classOfList, dif_pos h]
    exact key _ _ h.choose_spec.choose_spec
  intro ν' w' hw
  obtain rfl := content_eq_of_val_eq hw
  rw [Triple.ext hw]

/-- Lists with another number of red strands have class zero. -/
lemma classOfList_of_redCount_ne {l : List (Option I)} (h : redCount l ≠ ℓ) :
    classOfList P lam l = 0 :=
  dif_neg fun h' => h (exists_triple_val.1 h')

/-- A violated triple has class zero. -/
lemma classOfList_cons_some (i : I) (l : List (Option I)) :
    classOfList P lam (some i :: l) = 0 := by
  by_cases h : redCount (some i :: l) = ℓ
  · obtain ⟨ν, w, hw⟩ := exists_triple_val.2 h
    rw [← hw, classOfList_val, K0.of, GradedProjective.K0.of_eq_zero_of_idem, map_zero]
    exact Matrix.ext fun _ _ => e_eq_zero_of_isViolated P lam ⟨i, l, hw⟩
  · exact classOfList_of_redCount_ne P lam h

/-- Appending KLR projectives at the right, on Grothendieck groups. -/
def appendClass : K0 P lam →ₗ[LaurentPolynomial ℤ] KLR.K0 P →ₗ[LaurentPolynomial ℤ] K0 P lam :=
  DirectSum.toModule _ _ _ fun ν => LinearMap.flip (DirectSum.toModule _ _ _ fun μ =>
    LinearMap.flip ((GradedProjective.K0.pair (appendBlack P lam ν μ)
      (appendBlack_mem_degreePiece P lam ν μ)).compr₂ (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
      (fun ν => GradedProjective.K0 (degreePiece P lam ν)) (ν + μ))))

/-- Its value on classes of modules. -/
lemma appendClass_of {ν μ : I →₀ ℕ} (Q : GradedProjective (degreePiece P lam ν))
    (Z : KLR.Proj P μ) :
    appendClass P lam (K0.of P lam Q) (KLR.K0.of P Z) =
      K0.of P lam (GradedProjective.pairObj (appendBlack P lam ν μ)
        (appendBlack_mem_degreePiece P lam ν μ) Q Z) := by
  rw [appendClass, K0.of, DirectSum.toModule_lof, LinearMap.flip_apply, KLR.K0.of,
    DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.compr₂_apply,
    GradedProjective.K0.pair_of]
  rfl

/-- Appending a plain word lengthens the list of strands. -/
lemma appendClass_classOfList (l : List (Option I)) (w : List I) :
    appendClass P lam (classOfList P lam l)
        (KLR.K0.of P (KLR.seqModule P (w.map fun i => (i, 1)))) =
      classOfList P lam (l ++ w.map some) := by
  by_cases h : redCount l = ℓ
  · obtain ⟨ν, t, rfl⟩ := exists_triple_val.2 h
    obtain ⟨s, hs, hsw⟩ := KLR.exists_seqIdempotent_eq_e P w
    have hv : (t.append (Triple.ofSeq s) : Triple (ν + _) ℓ).1 = t.1 ++ w.map some := by
      rw [Triple.append_val, Triple.ofSeq_val, hsw]
    rw [classOfList_val, appendClass_of, ← hv, classOfList_val]
    refine congrArg (DirectSum.lof _ _ _ _) (GradedProjective.K0.of_eq_of_iso
      (GradedProjective.isoOfEquiv (Y := projective P lam (t.append (Triple.ofSeq s)))
        (Equiv.prodUnique Unit Unit) (fun _ => ?_) (Matrix.ext fun _ _ => ?_)))
    · show (0 : ℤ) = 0 + -KLR.seqShift D _
      rw [KLR.seqShift_map_one]
      rfl
    · show e P lam (t.append (Triple.ofSeq s)) =
        appendBlack P lam ν _ (e P lam t ⊗ₜ[k] KLR.reflectedSeqIdempotent P _)
      rw [hs, appendBlack_e]
  · rw [classOfList_of_redCount_ne P lam h, map_zero, LinearMap.zero_apply,
      classOfList_of_redCount_ne P lam (by rwa [redCount_append_map_some])]

/-- The projective induced along the addition of a black strand. -/
abbrev inducedObj {ν : I →₀ ℕ} (i : I) (Y : GradedProjective (degreePiece P lam ν)) :
    GradedProjective (degreePiece P lam (ν + Finsupp.single i 1)) :=
  GradedProjective.mapObj (addStrand ν P lam i) (fun _ _ hb => addStrand_mem_degreePiece ν P lam i hb) Y

/-- The idempotent of a triple goes to that of the lengthened triple. -/
lemma addStrand_e {ν : I →₀ ℕ} (i : I) (w : Triple ν ℓ) :
    addStrand ν P lam i (e P lam w) = e P lam (w.appendBlack i) := by
  refine (TensorProductAlgebra.addStrand_ofStendhal ν P lam i _).trans ?_
  rw [Placement.hom_e, Placement.idem]
  exact congrArg _ (Finset.sum_eq_single_of_mem (PUnit.unit :
    (Placement.lastBlack ν lam i).Context) (Finset.mem_univ _) fun b _ hb => absurd rfl hb)

/-- The projective of a triple induces to that of the lengthened triple. -/
lemma inducedObj_projective {ν : I →₀ ℕ} (i : I) (w : Triple ν ℓ) :
    inducedObj P lam i (projective P lam w) = projective P lam (w.appendBlack i) := by
  simp only [inducedObj, projective, GradedProjective.mapObj, GradedProjective.ofIdempotent]
  congr 1
  exact Matrix.ext fun _ _ => addStrand_e P lam i w

/-- Induction along the addition of a black strand, on Grothendieck groups. -/
def inductionClass (i : I) : Module.End (LaurentPolynomial ℤ) (K0 P lam) :=
  DirectSum.toModule _ _ _ fun ν => (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
    (fun μ => GradedProjective.K0 (degreePiece P lam μ)) (ν + Finsupp.single i 1)) ∘ₗ
      GradedProjective.K0.mapObjHom (addStrand ν P lam i)
        (fun _ _ hb => addStrand_mem_degreePiece ν P lam i hb)

/-- Its value on the class of a module. -/
lemma inductionClass_of {ν : I →₀ ℕ} (i : I) (Y : GradedProjective (degreePiece P lam ν)) :
    inductionClass P lam i (K0.of P lam Y) = K0.of P lam (inducedObj P lam i Y) := by
  rw [inductionClass, K0.of, DirectSum.toModule_lof, LinearMap.comp_apply,
    GradedProjective.K0.mapObjHom_of]
  rfl

/-- Induction lengthens triples. -/
lemma inductionClass_classOfList (i : I) (l : List (Option I)) :
    inductionClass P lam i (classOfList P lam l) = classOfList P lam (l ++ [some i]) := by
  by_cases h : redCount l = ℓ
  · obtain ⟨ν, w, rfl⟩ := exists_triple_val.2 h
    rw [classOfList_val, inductionClass_of, ← show (w.appendBlack i).1 = w.1 ++ [some i] from rfl,
      classOfList_val, inducedObj_projective]
  · rw [classOfList_of_redCount_ne P lam h, map_zero, classOfList_of_redCount_ne P lam]
    rwa [show [some i] = [i].map some from rfl, redCount_append_map_some]

variable (lam : Fin (ℓ + 1) → I → ℕ)

/-- A red strand at the right, on Grothendieck groups. -/
def redClass : K0 P (Fin.init lam) →ₗ[LaurentPolynomial ℤ] K0 P lam :=
  DirectSum.toModule _ _ _ fun ν => DirectSum.lof (LaurentPolynomial ℤ) _ _ ν ∘ₗ
    GradedProjective.K0.mapObjHom (appendRed P ν lam)
      fun _ _ hb => appendRed_mem_degreePiece P ν lam hb

/-- Its value on the class of a module. -/
lemma redClass_of {ν : I →₀ ℕ} (Q : GradedProjective (degreePiece P (Fin.init lam) ν)) :
    redClass P lam (K0.of P (Fin.init lam) Q) =
      K0.of P lam (GradedProjective.mapObj (appendRed P ν lam)
        (fun _ _ hb => appendRed_mem_degreePiece P ν lam hb) Q) := by
  rw [redClass, K0.of, DirectSum.toModule_lof, LinearMap.comp_apply,
    GradedProjective.K0.mapObjHom_of]
  rfl

/-- One more red strand on the right. -/
lemma redClass_classOfList (l : List (Option I)) :
    redClass P lam (classOfList P (Fin.init lam) l) = classOfList P lam (l ++ [none]) := by
  by_cases h : redCount l = ℓ
  · obtain ⟨ν, t, rfl⟩ := exists_triple_val.2 h
    have hv : ((Placement.lastRed ν lam).place ⟨⟩ t).1 = t.1 ++ [none] := by
      simp [Placement.lastRed]
    rw [classOfList_val, redClass_of, ← hv, classOfList_val]
    exact congrArg (DirectSum.lof _ _ _ _) (GradedProjective.K0.of_eq_of_iso
      (GradedProjective.isoOfEquiv (Y := projective P lam ((Placement.lastRed ν lam).place ⟨⟩ t))
        (Equiv.refl Unit) (fun _ => rfl) (Matrix.ext fun _ _ => (appendRed_e P ν lam t).symm)))
  · rw [classOfList_of_redCount_ne P (Fin.init lam) h, map_zero,
      classOfList_of_redCount_ne P lam (by rw [redCount_append_none]; omega)]

end TensorProductAlgebra

namespace TensorProductAlgebra

variable {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}

/-- The span of the classes of triples. -/
abbrev plainSpan (lam : Fin ℓ → I → ℕ) : Submodule (LaurentPolynomial ℤ) (K0 P lam) :=
  Submodule.span _ (Set.range (classOfList P lam))

/-- The classes with a nonzero multiple in the span of those of triples. -/
def rationalSpan (lam : Fin ℓ → I → ℕ) : Submodule (LaurentPolynomial ℤ) (K0 P lam) where
  carrier := {x | ∃ c : LaurentPolynomial ℤ, c ≠ 0 ∧ c • x ∈ plainSpan P lam}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hx
    · rw [mul_smul]; exact Submodule.smul_mem _ _ hy
  smul_mem' := by
    rintro a x ⟨c, hc, hx⟩
    exact ⟨c, hc, by rw [smul_comm]; exact Submodule.smul_mem _ _ hx⟩

/-- The rational span is stable under appending plain words. -/
lemma appendClass_mem_rationalSpan {lam : Fin ℓ → I → ℕ} (w : List I) {x : K0 P lam}
    (hx : x ∈ rationalSpan P lam) :
    appendClass P lam x (KLR.K0.of P (KLR.seqModule P (w.map fun i => (i, 1)))) ∈
      rationalSpan P lam := by
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c, hc, ?_⟩
  have h : plainSpan P lam ≤ (plainSpan P lam).comap
      ((appendClass P lam).flip (KLR.K0.of P (KLR.seqModule P (w.map fun i => (i, 1))))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l ++ w.map some, (appendClass_classOfList P lam l w).symm⟩
  have := h hx
  rwa [Submodule.mem_comap, map_smul] at this

/-- Appending a divided power is appending the power divided by the factorial. -/
lemma qFactorial_smul_appendClass {lam : Fin ℓ → I → ℕ} (x : K0 P lam) (i : I) (n : ℕ) :
    qFactorial (KLR.qUnit (D.d i)) n •
        appendClass P lam x (KLR.K0.of P (KLR.seqModule P [(i, n)])) =
      appendClass P lam x
        (KLR.K0.of P (KLR.seqModule P ((List.replicate n i).map fun i => (i, 1)))) := by
  rw [List.map_replicate, KLR.of_seqModule_replicate, map_smul]

/-- Quantum factorials are nonzero Laurent polynomials. -/
lemma qFactorial_qUnit_ne_zero (i : I) (n : ℕ) : qFactorial (KLR.qUnit (D.d i)) n ≠ 0 := by
  intro h
  have h' := congrArg integralLaurentHom h
  rw [KLR.integralLaurentHom_qFactorial, map_zero] at h'
  exact NegativeHalf.qFactorial_qVar_pow_ne_zero i n h'

/-- A class of an appended divided power, through the class of the sequence of one term. -/
lemma of_appendDivided {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}
    (Q : GradedProjective (degreePiece P lam ν)) (i : I) (n : ℕ) :
    K0.of P lam (appendDivided P lam Q i n) = (LaurentPolynomial.T (D.d i * n.choose 2 : ℤ) :
        LaurentPolynomial ℤ) •
      appendClass P lam (K0.of P lam Q) (KLR.K0.of P (KLR.seqModule P [(i, n)])) := by
  have h : KLR.K0.of P (KLR.dividedPowerSummand P i n) =
      (LaurentPolynomial.T (D.d i * n.choose 2 : ℤ) : LaurentPolynomial ℤ) •
        KLR.K0.of P (KLR.seqModule P [(i, n)]) := by
    rw [KLR.of_seqModule_single, ← KLR.K0.of_shift]
    refine congrArg (DirectSum.lof _ _ _ _) (GradedProjective.K0.of_eq_of_iso
      (GradedProjective.isoOfEquiv (Equiv.refl Unit) (fun _ => ?_) rfl))
    show -(D.d i * n.choose 2 : ℤ) + D.d i * n.choose 2 = 0
    ring
  rw [appendDivided, ← appendClass_of, h, map_smul]

/-- Without red strands the free module of rank one is that of the empty triple. -/
lemma of_free_eq_classOfList_nil (lam : Fin 0 → I → ℕ) :
    K0.of P lam (GradedProjective.free (𝒜 := degreePiece P lam 0) 0) = classOfList P lam [] := by
  let w : Stendhal.Triple (0 : I →₀ ℕ) 0 := ⟨[], by simp⟩
  refine Eq.trans ?_ (classOfList_val P lam w).symm
  refine congrArg (DirectSum.lof _ _ _ _) (GradedProjective.K0.of_eq_of_iso
    (GradedProjective.isoOfEquiv (Equiv.refl Unit) (fun _ => rfl) (Matrix.ext fun _ _ => ?_)))
  show e P lam w = (1 : TensorProductAlgebra P lam 0)
  rw [← map_one (ofStendhal P lam 0), ← StendhalAlgebra.sum_e P lam,
    Fintype.sum_eq_single w fun z hz => absurd (Stendhal.Triple.ext
      (List.eq_nil_of_length_eq_zero (z.length_eq.trans (by simp [KLR.size])))) hz]
  rfl

/-- Up to nonzero factors the classes of triples span. -/
theorem exists_smul_mem_span_classOfList : ∀ {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (x : K0 P lam),
    x ∈ rationalSpan P lam := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro lam x
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | of ν x =>
      let S := fun ν => (rationalSpan P lam).comap
        (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
          (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν)
      have htop := eq_top_of_appendBlack P (ν := ν) lam S ?_ ?_
      · exact (eq_top_iff.1 htop) (Submodule.mem_top (x := x))
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [one_smul]
        exact Submodule.subset_span ⟨[], (of_free_eq_classOfList_nil P lam).symm⟩
      · intro ν Q i n hQ
        show K0.of P lam (appendDivided P lam Q i n) ∈ rationalSpan P lam
        rw [of_appendDivided]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨c, hc, hc'⟩ := appendClass_mem_rationalSpan P (List.replicate n i) hQ
        rw [← qFactorial_smul_appendClass, smul_smul] at hc'
        exact ⟨_, mul_ne_zero hc (qFactorial_qUnit_ne_zero i n), hc'⟩
  | succ ℓ ih =>
    intro lam x
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | of ν x =>
      let S := fun ν => (rationalSpan P lam).comap
        (DirectSum.lof (LaurentPolynomial ℤ) (I →₀ ℕ)
          (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν)
      have htop := eq_top_of_appendRed_appendBlack P (ν := ν) lam S ?_ ?_
      · exact (eq_top_iff.1 htop) (Submodule.mem_top (x := x))
      · intro ν Q
        show K0.of P lam (appendRedObj P lam Q) ∈ rationalSpan P lam
        rw [appendRedObj, ← redClass_of]
        obtain ⟨c, hc, hc'⟩ := ih (Fin.init lam) (K0.of P (Fin.init lam) Q)
        refine ⟨c, hc, ?_⟩
        have h : plainSpan P (Fin.init lam) ≤ (plainSpan P lam).comap (redClass P lam) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨l, rfl⟩
          exact Submodule.subset_span ⟨l ++ [none], (redClass_classOfList P lam l).symm⟩
        have := h hc'
        rwa [Submodule.mem_comap, map_smul] at this
      · intro ν Q i n hQ
        show K0.of P lam (appendDivided P lam Q i n) ∈ rationalSpan P lam
        rw [of_appendDivided]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨c, hc, hc'⟩ := appendClass_mem_rationalSpan P (List.replicate n i) hQ
        rw [← qFactorial_smul_appendClass, smul_smul] at hc'
        exact ⟨_, mul_ne_zero hc (qFactorial_qUnit_ne_zero i n), hc'⟩

/-- Linear maps into the tensor product that agree on triples agree. -/
lemma hom_ext_classOfList (lam : Fin ℓ → I → ℕ)
    {f g : K0 P lam →ₗ[LaurentPolynomial ℤ] QuantumGroup.HighestWeightTensor D lam}
    (h : ∀ l, f (classOfList P lam l) = g (classOfList P lam l)) : f = g := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, hc, hx⟩ := exists_smul_mem_span_classOfList P lam x
  have he : ∀ y ∈ plainSpan P lam, f y = g y :=
    LinearMap.eqOn_span (fun _ ⟨l, hl⟩ => hl ▸ h l)
  have := he _ hx
  rw [map_smul, map_smul, QuantumGroup.HighestWeightTensor.laurent_smul_def,
    QuantumGroup.HighestWeightTensor.laurent_smul_def] at this
  exact smul_right_injective _ (fun h0 => hc (integralLaurentHom_injective
    (h0.trans (map_zero _).symm))) this

end TensorProductAlgebra

end Canon

end
