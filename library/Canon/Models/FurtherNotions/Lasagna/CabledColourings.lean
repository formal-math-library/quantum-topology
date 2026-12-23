/-
The cabled homology in the theory of colourings.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.FurtherNotions.Lasagna.StrandValues
import Canon.Lemmas.StatementNotions.CabledColimit.ColourDots
import Canon.Lemmas.StatementNotions.PairInsertion.Colours
import Canon.Models.StatementNotions.Shapes.DottedAnnuli
import Canon.Models.StraightBraid
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# The cabled homology in the theory of colourings

In the theory of colourings a class of a cable is a function of the colours of its parallels.  The
braids identify two colourings that use each colour equally often for the parallels of each
component and direction, and the dotted annuli take away two parallels of opposite directions and
one colour.  So what is left of a colouring is a Laurent monomial in the colours for each component:
the exponent of a colour is the number of parallels that have it, counted with their directions.

## Main results

* `Lasagna.ColouringMonomials.exists_monomials`: the isomorphism.
-/

open scoped Manifold ContDiff DirectSum Finset
open Metric FloerLinks.ColouringTheory FurtherNotions.StrandValues StatementNotions

noncomputable section

namespace Lasagna.ColouringMonomials

section Exponents

variable {C : Type*} [DecidableEq C] {m : ℕ} {k l : (Fin m → ℕ) × (Fin m → ℕ)}

/-- How often a colour occurs on the parallels directed like a component, and on the others. -/
def counts (χ : Strand k → C) : (Fin m → C → ℕ) × (Fin m → C → ℕ) :=
  (fun i c => #{j | χ ⟨i, .inl j⟩ = c}, fun i c => #{j | χ ⟨i, .inr j⟩ = c})

/-- How often a colour occurs on the parallels of a component, counted with their directions. -/
def exponents (χ : Strand k → C) : Fin m → C → ℤ := fun i c =>
  (#{j | χ ⟨i, .inl j⟩ = c} : ℤ) - #{j | χ ⟨i, .inr j⟩ = c}

theorem count_valueSym {n : ℕ} (f : Fin n → C) (c : C) :
    Multiset.count c (valueSym f : Multiset C) = #{j | f j = c} := by
  simp only [valueSym, Sym.coe_mk, Multiset.count_map]
  simp [Finset.card_def, eq_comm]

/-- The colours of the parallels are known up to a permutation from their numbers. -/
theorem colourSyms_eq_iff {χ ψ : Strand k → C} :
    colourSyms χ = colourSyms ψ ↔ counts χ = counts ψ := by
  simp only [funext_iff, Prod.ext_iff, counts, colourSyms]
  refine ⟨fun h => ⟨fun i c => ?_, fun i c => ?_⟩, fun h i => ⟨?_, ?_⟩⟩
  · rw [← count_valueSym, ← count_valueSym, (h i).1]
  · rw [← count_valueSym, ← count_valueSym, (h i).2]
  · refine Subtype.ext (Multiset.ext.2 fun c => ?_)
    exact (count_valueSym _ c).trans ((h.1 i c).trans (count_valueSym _ c).symm)
  · refine Subtype.ext (Multiset.ext.2 fun c => ?_)
    exact (count_valueSym _ c).trans ((h.2 i c).trans (count_valueSym _ c).symm)

theorem exponents_comp (χ : Strand k → C) (σ : CablePerm k) :
    exponents (χ ∘ σ.onStrands) = exponents χ := by
  have h := colourSyms_eq_iff.1 (colourSyms_comp χ σ)
  ext i c
  exact congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (congrFun (congrFun (congrArg Prod.fst h) i) c)
    (congrFun (congrFun (congrArg Prod.snd h) i) c)

theorem card_filter_succ {n n' : ℕ} (h : n' = n + 1) (f : Fin n' → C) (c : C) :
    #{j | f j = c} = #{j : Fin n | f (j.castLE (by omega)) = c} +
      if f ⟨n, by omega⟩ = c then 1 else 0 := by
  subst h
  simp only [Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

theorem card_filter_cast {n n' : ℕ} (h : n' = n) (f : Fin n' → C) (c : C) :
    #{j | f j = c} = #{j : Fin n | f (j.castLE (by omega)) = c} := by
  subst h
  rfl

/-- The new pair adds one to the two numbers of its colour. -/
theorem counts_extendColours (i : Fin m) (c : C) (χ : Strand k → C) :
    counts (extendColours i c χ) =
      ((counts χ).1 + Pi.single i (Pi.single c 1), (counts χ).2 + Pi.single i (Pi.single c 1)) := by
  refine Prod.ext (funext₂ fun j c' => ?_) (funext₂ fun j c' => ?_)
  · rcases eq_or_ne j i with rfl | hj
    · refine (card_filter_succ (Strand.addPair_self k j).1 _ c').trans ?_
      refine congrArg₂ (· + ·) (congrArg Finset.card (Finset.filter_congr fun x _ => ?_)) ?_
      · exact (congrArg (· = c') (extendColours_old j c χ ⟨j, .inl x⟩)).to_iff
      · refine (if_congr (congrArg (· = c')
          (extendColours_born j c χ true)).to_iff rfl rfl).trans ?_
        simp [Pi.single_apply, eq_comm]
    · refine (card_filter_cast (n := k.1 j) (by simp [addPair, hj]) _ c').trans ?_
      simp only [Pi.add_apply, Pi.single_eq_of_ne hj, Pi.zero_apply, add_zero]
      refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
      exact (congrArg (· = c') (extendColours_old i c χ ⟨j, .inl x⟩)).to_iff
  · rcases eq_or_ne j i with rfl | hj
    · refine (card_filter_succ (Strand.addPair_self k j).2 _ c').trans ?_
      refine congrArg₂ (· + ·) (congrArg Finset.card (Finset.filter_congr fun x _ => ?_)) ?_
      · exact (congrArg (· = c') (extendColours_old j c χ ⟨j, .inr x⟩)).to_iff
      · refine (if_congr (congrArg (· = c')
          (extendColours_born j c χ false)).to_iff rfl rfl).trans ?_
        simp [Pi.single_apply, eq_comm]
    · refine (card_filter_cast (n := k.2 j) (by simp [addPair, hj]) _ c').trans ?_
      simp only [Pi.add_apply, Pi.single_eq_of_ne hj, Pi.zero_apply, add_zero]
      refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
      exact (congrArg (· = c') (extendColours_old i c χ ⟨j, .inr x⟩)).to_iff

/-- The new pair does not change the exponents. -/
theorem exponents_extendColours (i : Fin m) (c : C) (χ : Strand k → C) :
    exponents (extendColours i c χ) = exponents χ := by
  have h := counts_extendColours i c χ
  ext j c'
  refine (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (congrFun (congrFun (congrArg Prod.fst h) j) c')
    (congrFun (congrFun (congrArg Prod.snd h) j) c')).trans ?_
  simp only [Pi.add_apply, Nat.cast_add, add_sub_add_right_eq_sub]
  rfl

/-- The exponents of a component add up to the number of its parallels, counted with their
directions. -/
theorem sum_exponents [Fintype C] (χ : Strand k → C) (i : Fin m) :
    ∑ c, exponents χ i c = (k.1 i : ℤ) - k.2 i := by
  have h : ∀ {n : ℕ} (f : Fin n → C), ∑ c, (#{j | f j = c} : ℤ) = n := fun {n} f => by
    have := (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _).symm
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  simp only [exponents, Finset.sum_sub_distrib, h]

/-- Every family of exponents is that of some colouring. -/
theorem exists_exponents_eq [Fintype C] (n : Fin m → C → ℤ) :
    ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (χ : Strand k → C), exponents χ = n := by
  have h : ∀ f : C → ℕ, ∃ (a : ℕ) (g : Fin a → C), ∀ c, #{j | g j = c} = f c := fun f => by
    obtain ⟨g, hg⟩ := valueSym_surjective
      (⟨∑ c, f c • ({c} : Multiset C), rfl⟩ : Sym C (∑ c, f c • ({c} : Multiset C)).card)
    refine ⟨_, g, fun c => ?_⟩
    rw [← count_valueSym, hg, Sym.coe_mk, Multiset.count_sum']
    simp [Multiset.count_singleton]
  choose a f hf using fun i => h fun c => (n i c).toNat
  choose b g hg using fun i => h fun c => (-n i c).toNat
  refine ⟨(a, b), fun s => s.2.elim (f s.1) (g s.1), funext₂ fun i c => ?_⟩
  refine (congrArg₂ (fun a b : ℕ => (a : ℤ) - b) (hf i c) (hg i c)).trans ?_
  exact Int.toNat_sub_toNat_neg _

/-- Two colourings with the same numbers of colours belong to the same cable. -/
theorem eq_of_counts_eq [Fintype C] {χ : Strand k → C} {ψ : Strand l → C}
    (h : counts χ = counts ψ) : k = l := by
  have key : ∀ {n n' : ℕ} (f : Fin n → C) (f' : Fin n' → C),
      (∀ c, #{j | f j = c} = #{j | f' j = c}) → n = n' := fun {n n'} f f' h => by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _
    have h2 := Finset.card_eq_sum_card_fiberwise (f := f') (s := Finset.univ) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_univ, Fintype.card_fin] at h1 h2
    rw [h1, h2]
    exact Finset.sum_congr rfl fun c _ => h c
  exact Prod.ext (funext fun i => key _ _ (congrFun (congrFun (congrArg Prod.fst h) i)))
    (funext fun i => key _ _ (congrFun (congrFun (congrArg Prod.snd h) i)))

end Exponents

section Classes

variable {C : Type} [Fintype C] {R : Type} [CommRing R] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
  {α : Fin m → ℤ}

/-- The class in the cabled homology of a function on the colourings of a cable. -/
def classOf (k : Multiplicity α) :
    ((Strand k.1 → C) → R) →ₗ[R] CabledHomology (colouringTheory C R) T α :=
  (Submodule.span R (cabledRelators (colouringTheory C R) T α)).mkQ ∘ₗ
    (DirectSum.toModule R (ℤ × ℤ) _ fun d => DirectSum.lof R _
      (fun q : Multiplicity α × (ℤ × ℤ) => (colouringTheory C R).space (cable T q.1.1) q.2)
        (k, d)) ∘ₗ
    (strandValuesEquiv C R T k.1).symm.toLinearMap

theorem classOf_strandValues (k : Multiplicity α) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k.1) d) :
    classOf T k (strandValues C R T k.1
        (DirectSum.of (fun p => (colouringTheory C R).space (cable T k.1) p) d v)) =
      CabledHomology.mk k.1 k.2 d v := by
  refine (congrArg (fun z => (Submodule.span R (cabledRelators (colouringTheory C R) T α)).mkQ
    ((DirectSum.toModule R (ℤ × ℤ) _ fun d => DirectSum.lof R _
      (fun q : Multiplicity α × (ℤ × ℤ) => (colouringTheory C R).space (cable T q.1.1) q.2) (k, d))
        z)) ((strandValuesEquiv C R T k.1).symm_apply_apply _)).trans ?_
  rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, DirectSum.lof_eq_of]
  rfl

/-- The braids exchange the colours of the parallels of one component and direction. -/
theorem classOf_comp (k : Multiplicity α) (σ : CablePerm k.1) (u : (Strand k.1 → C) → R) :
    classOf T k (fun χ => u (χ ∘ σ.onStrands)) = classOf T k u := by
  obtain ⟨v, rfl⟩ := exists_strandValues_eq T k.1 u
  obtain ⟨b, rfl⟩ := exists_cableBraid_perm σ
  obtain ⟨E, hE⟩ := exists_diagram_isBraid T b
  refine Eq.trans ?_ ((classOf_strandValues T k (E.surface.degree 1 fun _ => 0)
    ((colouringTheory C R).evaluate E (fun _ => 0) fun _ => v)).trans (Eq.trans ?_
      (classOf_strandValues T k 0 v).symm))
  · exact congrArg _ (funext fun χ => (strandValues_braid hE 0 v χ).symm)
  · exact ((Submodule.Quotient.eq (Submodule.span R
      (cabledRelators (colouringTheory C R) T α))).2
        (Submodule.subset_span (Or.inl ⟨k, b, E, 0, v, hE, rfl⟩))).symm

variable [DecidableEq C]

variable {T} in
/-- A dotted annulus whose label is the indicator of a colour extends a colouring by this colour. -/
theorem strandValues_dottedAnnulus {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i) {c : C} {χ : Strand k → C}
    {y : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)}
    (hy : ∀ z, values C R roundUnknot _ y (LocallyConstant.const _ z) = if z = c then 1 else 0)
    {v : (colouringTheory C R).space (cable T k) 0}
    (hv : strandValues C R T k
      (DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p) 0 v) = Pi.single χ 1) :
    letI := optionOrder Unit
    strandValues C R T (addPair k i)
        (DirectSum.of (fun p => (colouringTheory C R).space (cable T (addPair k i)) p)
          (E.surface.degree 1 fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => 0)
          ((colouringTheory C R).evaluate E
            (fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => 0)
            fun b => match b with
            | none => y
            | some () => v)) = Pi.single (extendColours i c χ) 1 := by
  refine funext fun ψ => (strandValues_of T (addPair k i) _ _ ψ).trans ?_
  refine (values_dottedAnnulus hE rfl _).trans ?_
  have hv' : values C R _ 0 v ((colours T).symm fun a => ψ (Strand.old i a)) =
      if (fun a => ψ (Strand.old i a)) = χ then 1 else 0 :=
    (strandValues_of T k 0 v _).symm.trans ((congrFun hv _).trans (Pi.single_apply ..))
  rw [Equiv.apply_symm_apply, hy, hv', Pi.single_apply, ite_mul, one_mul, zero_mul, ← ite_and,
    ← ite_and]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact (extendColours_eq h1).symm.trans (by rw [h2, h3])
  · rintro rfl
    simp

/-- The dotted annuli add two parallels of one colour. -/
theorem classOf_extendColours (k : Multiplicity α) (i : Fin m) (c : C) (χ : Strand k.1 → C) :
    classOf T (k.addPair i) (Pi.single (extendColours i c χ) 1) =
      (classOf T k (Pi.single χ 1) : CabledHomology (colouringTheory C R) T α) := by
  obtain ⟨v, hv⟩ := exists_strandValues_eq T k.1 (R := R) (Pi.single χ 1)
  obtain ⟨E, hE⟩ := Diagram.exists_isDottedAnnulus T k.1 i
  obtain ⟨p₀, hp₀⟩ := isPreconnected_roundUnknot.2
  let y : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1) := fun e =>
    ConstantTheory.scalar R _ (if e ⟨p₀, hp₀⟩ = c then 1 else 0)
  have hy : ∀ z, values C R roundUnknot _ y (LocallyConstant.const _ z) = if z = c then 1 else 0 :=
    fun z => ConstantTheory.coefficient_scalar R _
  have hdot : (colouringTheory C R).IsDot y :=
    isDot_iff.2 ((Finset.sum_congr rfl fun z _ => hy z).trans (by simp))
  have h := (Submodule.Quotient.eq (Submodule.span R (cabledRelators (colouringTheory C R) T α))).2
    (Submodule.subset_span (Or.inr (Or.inl ⟨k, i, E, y, 0, v, hdot, hE, rfl⟩)))
  refine (congrArg (classOf T (k.addPair i)) (strandValues_dottedAnnulus hE hy hv).symm).trans ?_
  exact (classOf_strandValues T (k.addPair i) _ _).trans (h.symm.trans
    (((classOf_strandValues T k 0 v).symm).trans (congrArg _ hv)))

/-- Parallels of any colours can be added in pairs. -/
theorem exists_classOf_eq_add (n : Fin m → C → ℕ) (k : Multiplicity α) (χ : Strand k.1 → C) :
    ∃ (l : Multiplicity α) (ψ : Strand l.1 → C),
      counts ψ = ((counts χ).1 + n, (counts χ).2 + n) ∧
        classOf T l (Pi.single ψ 1) =
          (classOf T k (Pi.single χ 1) : CabledHomology (colouringTheory C R) T α) := by
  let Q : (Fin m → C → ℕ) → Prop := fun n => ∀ (k : Multiplicity α) (χ : Strand k.1 → C),
    ∃ (l : Multiplicity α) (ψ : Strand l.1 → C),
      counts ψ = ((counts χ).1 + n, (counts χ).2 + n) ∧
        classOf T l (Pi.single ψ 1) =
          (classOf T k (Pi.single χ 1) : CabledHomology (colouringTheory C R) T α)
  have h0 : Q 0 := fun k χ => ⟨k, χ, by simp, rfl⟩
  have hadd : ∀ n n', Q n → Q n' → Q (n + n') := fun n n' hn hn' k χ => by
    obtain ⟨l, ψ, h1, h2⟩ := hn k χ
    obtain ⟨l', ψ', h1', h2'⟩ := hn' l ψ
    exact ⟨l', ψ', by rw [h1', h1, add_assoc, add_assoc], h2'.trans h2⟩
  have hone : ∀ i c, Q (Pi.single i (Pi.single c 1)) := fun i c k χ =>
    ⟨k.addPair i, extendColours i c χ, counts_extendColours i c χ, classOf_extendColours T k i c χ⟩
  have hsmul : ∀ i c (a : ℕ), Q (Pi.single i (Pi.single c a)) := fun i c a => by
    induction a with
    | zero => simpa using h0
    | succ a ha => simpa [Pi.single_add] using hadd _ _ ha (hone i c)
  have hn : n = ∑ i, ∑ c, Pi.single i (Pi.single c (n i c)) := by
    refine (Finset.univ_sum_single n).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    conv_lhs => rw [← Finset.univ_sum_single (n i)]
    exact map_sum (AddMonoidHom.single (fun _ : Fin m => C → ℕ) i) _ _
  rw [hn]
  exact Finset.sum_induction _ Q hadd h0 (fun i _ => Finset.sum_induction _ Q hadd h0
    fun c _ => hsmul i c _) k χ

/-- Colourings with the same exponents have the same class. -/
theorem classOf_eq_of_exponents_eq {k l : Multiplicity α} {χ : Strand k.1 → C}
    {ψ : Strand l.1 → C} (h : exponents χ = exponents ψ) :
    classOf T k (Pi.single χ 1) =
      (classOf T l (Pi.single ψ 1) : CabledHomology (colouringTheory C R) T α) := by
  obtain ⟨k', χ', hk, ek⟩ := exists_classOf_eq_add T (R := R) (counts ψ).2 k χ
  obtain ⟨l', ψ', hl, el⟩ := exists_classOf_eq_add T (R := R) (counts χ).2 l ψ
  rw [← ek, ← el]
  have hc : counts χ' = counts ψ' := by
    rw [hk, hl]
    refine Prod.ext (funext₂ fun i c => ?_) (add_comm _ _)
    have := congrFun (congrFun h i) c
    simp only [exponents] at this
    simp only [Pi.add_apply, counts]
    omega
  obtain ⟨k', hk'⟩ := k'
  obtain ⟨l', hl'⟩ := l'
  obtain rfl : k' = l' := eq_of_counts_eq hc
  obtain ⟨σ, rfl⟩ := exists_perm_of_colourSyms_eq (colourSyms_eq_iff.2 hc)
  refine Eq.trans (congrArg _ (funext fun φ => ?_)) (classOf_comp T ⟨k', hk'⟩ σ
    (Pi.single (χ' ∘ σ.onStrands) 1))
  rw [Pi.single_apply, Pi.single_apply]
  exact if_congr ⟨fun h => h ▸ rfl, fun h => σ.onStrands.surjective.injective_comp_right h⟩ rfl rfl

/-- The monomials of the colourings of a cable, with the values of a function as coefficients. -/
def monomialSum (R : Type) [CommRing R] (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    ((Strand k → C) → R) →ₗ[R] ((Fin m → C → ℤ) →₀ R) :=
  Fintype.linearCombination R fun χ => Finsupp.single (exponents χ) 1

theorem monomialSum_apply {k : (Fin m → ℕ) × (Fin m → ℕ)} (u : (Strand k → C) → R) :
    monomialSum R k u = ∑ χ, Finsupp.single (exponents χ) (u χ) := by
  simp [monomialSum, Fintype.linearCombination_apply]

theorem monomialSum_comp {k : (Fin m → ℕ) × (Fin m → ℕ)} (σ : CablePerm k)
    (u : (Strand k → C) → R) :
    monomialSum R k (fun χ => u (χ ∘ σ.onStrands)) = monomialSum R k u := by
  rw [monomialSum_apply, monomialSum_apply]
  refine (Finset.sum_congr rfl fun χ _ => ?_).trans
    ((σ.onStrands.arrowCongr (Equiv.refl C)).symm.sum_comp
      fun χ => Finsupp.single (exponents χ) (u χ))
  exact congrArg (fun n => Finsupp.single n (u (χ ∘ σ.onStrands))) (exponents_comp χ σ).symm

/-- The dotted annuli keep the monomials. -/
theorem monomialSum_dottedAnnulus {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
      (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i)
    {x : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)}
    (hx : ∑ c, values C R roundUnknot _ x (LocallyConstant.const _ c) = 1) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k) d) :
    letI := optionOrder Unit
    monomialSum R (addPair k i) (strandValues C R T (addPair k i)
        (DirectSum.of (fun p => (colouringTheory C R).space (cable T (addPair k i)) p)
          (E.surface.degree 1 fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
          ((colouringTheory C R).evaluate E
            (fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d)
            fun b => match b with
            | none => x
            | some () => v))) =
      monomialSum R k (strandValues C R T k
        (DirectSum.of (fun p => (colouringTheory C R).space (cable T k) p) d v)) := by
  refine (Finset.sum_congr rfl fun ψ _ => congrArg (· • _)
    (strandValues_of T (addPair k i) _ _ ψ)).trans ?_
  exact (sum_values_dottedAnnulus hE hx d v fun c χ =>
    congrArg (Finsupp.single · (1 : R)) (exponents_extendColours i c χ)).trans
      (Finset.sum_congr rfl fun χ _ => congrArg (· • _) (strandValues_of T k d v χ).symm)

/-- **The cabled homology in the theory of colourings** is the module of the Laurent polynomials in
the colours for each component that are homogeneous of degree `α i` for the `i`-th one. -/
theorem exists_monomials (α : Fin m → ℤ) :
    ∃ e : CabledHomology (colouringTheory C R) T α →ₗ[R] ((Fin m → C → ℤ) →₀ R),
      Function.Injective e ∧
        LinearMap.range e = Finsupp.supported R R {n | ∀ i, ∑ c, n i c = α i} ∧
        ∀ (k : Multiplicity α) (d : ℤ × ℤ) (v : (colouringTheory C R).space (cable T k.1) d),
          e (CabledHomology.mk k.1 k.2 d v) = ∑ χ : Strand k.1 → C,
            Finsupp.single (exponents χ) (values C R (cable T k.1) d v ((colours T).symm χ)) := by
  let A := colouringTheory C R
  let Φ : CableSum A T α →ₗ[R] ((Fin m → C → ℤ) →₀ R) := DirectSum.toModule R _ _ fun q =>
    monomialSum R q.1.1 ∘ₗ strandValues C R T q.1.1 ∘ₗ
      DirectSum.lof R (ℤ × ℤ) (fun p => A.space (cable T q.1.1) p) q.2
  have hΦ : ∀ (k : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
      Φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (k, d) v) =
        monomialSum R k.1 (strandValues C R T k.1
          (DirectSum.of (fun p => A.space (cable T k.1) p) d v)) := fun k d v => by
    rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
    rfl
  have hker : Submodule.span R (cabledRelators A T α) ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 ?_
    rintro r (⟨k, b, E, d, v, hE, rfl⟩ | ⟨k, i, E, x, d, v, hx, hE, rfl⟩ |
      ⟨k, i, E, j, x, d, v, hj, hE, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      refine (hΦ k d v).trans (Eq.trans ?_ (hΦ k _ _).symm)
      refine (monomialSum_comp b.perm _).symm.trans (congrArg _ (funext fun χ => ?_))
      exact (strandValues_braid hE d v χ).symm
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      refine (hΦ k d v).trans (Eq.trans ?_ (hΦ (k.addPair i) _ _).symm)
      exact (monomialSum_dottedAnnulus T hE (isDot_iff.1 hx) d v).symm
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine (hΦ (k.addPair i) _ _).trans ((congrArg _ (funext fun ψ => ?_)).trans (map_zero _))
      refine (strandValues_of T (addPair k.1 i) _ _ ψ).trans ?_
      refine (congrFun (values_evaluation E _ _) _).trans (stateSum_eq_zero E (i := none) ?_ _)
      exact values_of_ne (fun h => by simp [Prod.ext_iff] at h hj; omega) x
  let e : CabledHomology A T α →ₗ[R] ((Fin m → C → ℤ) →₀ R) := Submodule.liftQ _ Φ hker
  have he : ∀ (k : Multiplicity α) (d : ℤ × ℤ) (v : A.space (cable T k.1) d),
      e (CabledHomology.mk k.1 k.2 d v) = monomialSum R k.1 (strandValues C R T k.1
        (DirectSum.of (fun p => A.space (cable T k.1) p) d v)) := hΦ
  have hcls : ∀ (k : Multiplicity α) (u : (Strand k.1 → C) → R),
      e (classOf T k u) = monomialSum R k.1 u := fun k u => by
    obtain ⟨v, rfl⟩ := exists_strandValues_eq T k.1 u
    exact (congrArg e (classOf_strandValues T k 0 v)).trans (he k 0 v)
  have hind : ∀ (P : CabledHomology A T α → Prop), P 0 → (∀ x y, P x → P y → P (x + y)) →
      (∀ k u, P (classOf T k u)) → ∀ x, P x := by
    intro P h0 hadd hP x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction x using DirectSum.induction_on with
    | zero => exact h0
    | of q v => exact (congrArg P (classOf_strandValues T q.1 q.2 v)).mp (hP _ _)
    | add x y hx hy => exact hadd _ _ hx hy
  have hone : ∀ (k : Multiplicity α) (χ : Strand k.1 → C),
      e (classOf T k (Pi.single χ 1)) = Finsupp.single (exponents χ) 1 := fun k χ =>
    (hcls k _).trans (Fintype.linearCombination_apply_single ..|>.trans (one_smul R _))
  refine ⟨e, ?_, le_antisymm ?_ ?_, fun k d v => (he k d v).trans ?_⟩
  · obtain ⟨f, hf⟩ := (Function.factorsThrough_iff
      (f := fun a : Σ k : Multiplicity α, Strand k.1 → C => exponents a.2)
      (fun a => (classOf T a.1 (Pi.single a.2 1) : CabledHomology A T α))).1
        fun a b h => classOf_eq_of_exponents_eq T h
    refine Function.LeftInverse.injective (g := Finsupp.linearCombination R f) fun x => ?_
    refine hind (fun x => Finsupp.linearCombination R f (e x) = x) (by simp)
      (fun x y hx hy => by rw [map_add, map_add, hx, hy]) (fun k u => ?_) x
    conv_lhs => rw [hcls, monomialSum_apply, map_sum]
    conv_rhs => rw [← Finset.univ_sum_single u, map_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine (Finsupp.linearCombination_single R (u χ) (exponents χ)).trans
      ((congrArg (u χ • ·) (congrFun hf ⟨k, χ⟩).symm).trans ?_)
    refine (map_smul (classOf T k) (u χ) (Pi.single χ 1)).symm.trans (congrArg _ ?_)
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  · rintro _ ⟨x, rfl⟩
    refine hind (fun x => e x ∈ Finsupp.supported R R {n | ∀ i, ∑ c, n i c = α i}) (by simp)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) (fun k u => ?_) x
    rw [hcls, monomialSum_apply]
    exact sum_mem fun χ _ => Finsupp.single_mem_supported R _ fun i =>
      (sum_exponents χ i).trans (k.2 i)
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨k, χ, rfl⟩ := exists_exponents_eq n
    exact ⟨_, hone ⟨k, fun i => (sum_exponents χ i).symm.trans (hn i)⟩ χ⟩
  · rw [monomialSum_apply]
    exact Finset.sum_congr rfl fun χ _ => congrArg _ (strandValues_of T k.1 d v χ)

end Classes

end Lasagna.ColouringMonomials

end
