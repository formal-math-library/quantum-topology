import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerComponent
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Rat

/-!
# Maps with prescribed components on the inside

A map linear over the outside is determined by its components on the inside, and every family of
maps of the inside that is finite at each chain is the family of components of one.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial

variable {D D' : LinkDiagram} {b : ℕ} {T T' : VirtualTangleDiagram b}

namespace TangleEmbedding

variable {μ : LinkMarking D} {ν : Marking T} (ι : TangleEmbedding μ ν)

lemma IsSupported.zero : ι.IsSupported 0 := fun _ _ h => absurd rfl h

variable {ι} in
lemma IsSupported.add {u v : μ.Chain} (hu : ι.IsSupported u) (hv : ι.IsSupported v) :
    ι.IsSupported (u + v) := fun s S h => by
  by_cases hus : u s S = 0
  · exact hv s S (by simpa [hus] using h)
  · exact hu s S hus

lemma isSupported_extend (w : ν.StateChain) : ι.IsSupported (ι.extend w) := by
  simpa using ι.isSupported_smul_extend 1 w

lemma outerMonomial_add (a c : ι.OuterMark →₀ ℕ) :
    ι.outerMonomial (a + c) = ι.outerMonomial a * ι.outerMonomial c := by
  rw [outerMonomial, outerMonomial, outerMonomial, ← map_mul, monomial_mul, one_mul]

lemma coefficient_apply (a : ι.OuterMark →₀ ℕ) (v : μ.Chain) (t : Finset (Fin T.numCrossings))
    (S : Finset (Fin ν.numRows)) :
    ι.coefficient a v t S = embeddingSign ι.crossing t * embeddingSign ι.row S *
      (ι.split (v (t.map ι.crossing) (S.map ι.row))).coeff a := by
  classical
  simp only [coefficient, expand, AddMonoidHom.mk'_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single t, Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc
      simp [hc]
    · intro h
      simp [notMem_support_iff.1 h]
  · exact fun U _ hU => Finset.sum_eq_zero fun c _ => by
      split <;> simp [Pi.single_eq_of_ne (Ne.symm hU)]
  · simp
  · exact fun t' _ ht => Finset.sum_eq_zero fun U _ => Finset.sum_eq_zero fun c _ => by
      split <;> simp [Pi.single_eq_of_ne (Ne.symm ht)]
  · simp

/-- Supported chains with the same coefficients are equal. -/
theorem eq_of_coefficient {u v : μ.Chain} (hu : ι.IsSupported u) (hv : ι.IsSupported v)
    (h : ∀ a, ι.coefficient a u = ι.coefficient a v) : u = v := by
  funext s U
  by_cases hs : (∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s) ∧
      ∃ S : Finset (Fin ν.numRows), S.map ι.row = U
  · obtain ⟨⟨t, rfl⟩, S, rfl⟩ := hs
    rw [← ι.join_split (u _ _), ← ι.join_split (v _ _)]
    refine congrArg ι.join (MvPolynomial.ext _ _ fun a => ?_)
    have e := congrFun (congrFun (h a) t) S
    rw [coefficient_apply, coefficient_apply] at e
    have hsq : (embeddingSign ι.crossing t * embeddingSign ι.row S : ν.Ring) *
        (embeddingSign ι.crossing t * embeddingSign ι.row S) = 1 := by
      linear_combination (embeddingSign ι.row S * embeddingSign ι.row S) *
        embeddingSign_mul_self (R := ν.Ring) ι.crossing t +
        embeddingSign_mul_self (R := ν.Ring) ι.row S
    have e' := congrArg (embeddingSign ι.crossing t * embeddingSign ι.row S * ·) e
    simpa [← mul_assoc, hsq] using e'
  · rw [show u s U = 0 from by_contra fun h' => hs (hu s U h'),
      show v s U = 0 from by_contra fun h' => hs (hv s U h')]

lemma finite_support_term {g : (ι.OuterMark →₀ ℕ) → ν.StateChain}
    (hg : (Function.support g).Finite) :
    (Function.support fun a => ι.outerMonomial a • ι.extend (g a)).Finite :=
  hg.subset fun a ha hga => ha (by simp [show g a = 0 from hga])

lemma coefficient_finsum {g : (ι.OuterMark →₀ ℕ) → ν.StateChain}
    (hg : (Function.support g).Finite) (c : ι.OuterMark →₀ ℕ) :
    ι.coefficient c (∑ᶠ a, ι.outerMonomial a • ι.extend (g a)) = g c := by
  classical
  rw [map_finsum _ (ι.finite_support_term hg), finsum_eq_single _ c]
  · rw [ι.coefficient_outerMonomial_smul_extend, if_pos rfl]
  · intro a ha
    rw [ι.coefficient_outerMonomial_smul_extend, if_neg ha]

lemma isSupported_finsum (g : (ι.OuterMark →₀ ℕ) → ν.StateChain) :
    ι.IsSupported (∑ᶠ a, ι.outerMonomial a • ι.extend (g a)) :=
  finsum_induction _ (IsSupported.zero ι) (fun _ _ => IsSupported.add) fun _ =>
    ι.isSupported_smul_extend _ _

end TangleEmbedding

namespace InnerTangle

variable {L : DiagramMatching D D'} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')

lemma exists_markImage (m : I.source.OuterMark) :
    ∃ m' : I.target.OuterMark, m'.1 ∈ L.marks m.1 := by
  obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 (fun h : L.marks m.1 = none => by
    obtain ⟨i, hi⟩ := (I.marks_eq_none_iff _).1 h
    exact m.2 ⟨_, hi⟩)
  refine ⟨⟨m', ?_⟩, hm'⟩
  rintro ⟨i | j, rfl⟩
  · have hs : L.marks.symm (I.target.mark (.inl i)) = some m.1 :=
      (PEquiv.mem_iff_mem L.marks).2 hm'
    rw [(I.marks_symm_eq_none_iff (I.target.mark (.inl i))).2 ⟨i, rfl⟩] at hs
    cases hs
  · exact m.2 ⟨_, L.marks.inj (I.boundary_mem j) hm'⟩

/-- A mark outside the tangle of the first diagram in the second. -/
def markImage (m : I.source.OuterMark) : I.target.OuterMark :=
  (I.exists_markImage m).choose

lemma markImage_mem (m : I.source.OuterMark) : (I.markImage m).1 ∈ L.marks m.1 :=
  (I.exists_markImage m).choose_spec

variable {p h : ZMod 2} {f f' : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A monomial in the marks outside passes through a map linear over the outside. -/
lemma apply_outerMonomial_smul (hf : L.IsOutsideLinear p h f) (c : I.source.OuterMark →₀ ℕ)
    (v : L.marking.Chain) :
    f (I.source.outerMonomial c • v) =
      I.target.outerMonomial (c.mapDomain I.markImage) • f v := by
  induction c using Finsupp.induction generalizing v with
  | zero => simp [TangleEmbedding.outerMonomial_zero]
  | single_add m k c _ hk₀ ih =>
    clear hk₀
    have hk : ∀ v, f (I.source.outerMonomial (Finsupp.single m k) • v) =
        I.target.outerMonomial (Finsupp.single (I.markImage m) k) • f v := by
      intro v
      induction k with
      | zero => simp [TangleEmbedding.outerMonomial_zero]
      | succ k ihk =>
        rw [add_comm, Finsupp.single_add, Finsupp.single_add, ← TangleEmbedding.X_mul_outerMonomial,
          ← TangleEmbedding.X_mul_outerMonomial, mul_smul, hf.1 _ _ (I.markImage_mem m), ihk,
          mul_smul]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, TangleEmbedding.outerMonomial_add,
      TangleEmbedding.outerMonomial_add, mul_smul, hk, ih, mul_smul]

/-- Maps linear over the outside with the same components are equal. -/
theorem eq_of_component (hf : L.IsOutsideLinear p h f) (hf' : L.IsOutsideLinear p h f')
    (he : ∀ a, I.component hf a = I.component hf' a) : f = f' := by
  refine hf.ext_outerFree hf' fun v hv => ?_
  refine I.source.induction_supported (P := fun v => f v = f' v) (by simp)
    (fun u u' hu hu' => by rw [map_add, map_add, hu, hu']) (fun c w => ?_)
    ((I.mem_outerFree_iff_isSupported v).1 hv)
  rw [I.apply_outerMonomial_smul hf, I.apply_outerMonomial_smul hf',
    I.target.eq_of_coefficient (I.isSupported_apply hf (I.source.isSupported_extend w))
      (I.isSupported_apply hf' (I.source.isSupported_extend w))
      fun a => LinearMap.congr_fun (he a) w]

lemma C_smul_stateChain (P : MvPolynomial (Fin b) ℚ) (w : ν.StateChain) :
    (C P : ν.Ring) • w = P • w :=
  funext fun _ => funext fun _ => (smul_eq_C_mul _ P).symm

/-- A family of maps of the inside, finite at each chain, is the family of components of a map
linear over the outside. -/
theorem exists_component_eq (p h : ZMod 2)
    (g : (I.target.OuterMark →₀ ℕ) → ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain)
    (hg : ∀ w, (Function.support fun a => g a w).Finite) :
    ∃ f, ∃ hf : L.IsOutsideLinear p h f, ∀ a, I.component hf a = g a := by
  let G : ν.StateChain →+ L.marking'.Chain :=
    AddMonoidHom.mk' (fun w => ∑ᶠ a, I.target.outerMonomial a • I.target.extend (g a w))
      fun w w' => by
        simp only [map_add, smul_add]
        exact finsum_add_distrib (I.target.finite_support_term (hg w))
          (I.target.finite_support_term (hg w'))
  let F : L.marking.Chain →ₗ[ℚ] L.marking'.Chain :=
    (I.source.expand fun c =>
      (DistribSMul.toAddMonoidHom _ (I.target.outerMonomial (c.mapDomain I.markImage))).comp
        G).toRatLinearMap
  have hF : ∀ c w, F (I.source.outerMonomial c • I.source.extend w) =
      I.target.outerMonomial (c.mapDomain I.markImage) • G w := fun c w =>
    I.source.expand_outerMonomial_smul_extend _ c w
  have hmarks : ∀ m m', m' ∈ L.marks m → ∀ v ∈ L.outerFree,
      F ((X m : L.marking.Ring) • v) = (X m' : L.marking'.Ring) • F v := by
    intro m m' hm v hv
    refine I.source.induction_supported (P := fun v => F ((X m : L.marking.Ring) • v) =
      (X m' : L.marking'.Ring) • F v) (by simp)
      (fun u u' hu hu' => by simp only [smul_add, map_add, hu, hu']) (fun c w => ?_)
      ((I.mem_outerFree_iff_isSupported v).1 hv)
    by_cases hm₀ : m ∈ Set.range I.source.mark
    · obtain ⟨i | j, rfl⟩ := hm₀
      · rw [Option.mem_def, (I.marks_eq_none_iff (I.source.mark (.inl i))).2 ⟨i, rfl⟩] at hm
        cases hm
      obtain rfl := Option.mem_unique hm (I.boundary_mem j)
      rw [← I.source.eval_C_X j, I.source.eval_mul_outerMonomial_smul_extend, hF, hF,
        ← I.target.eval_C_X j, smul_comm]
      congr 1
      show ∑ᶠ a, I.target.outerMonomial a • I.target.extend (g a ((C (X j) : ν.Ring) • w)) =
        I.target.eval (C (X j)) • ∑ᶠ a, I.target.outerMonomial a • I.target.extend (g a w)
      rw [smul_finsum' _ (I.target.finite_support_term (hg w))]
      refine finsum_congr fun a => ?_
      rw [C_smul_stateChain, map_smul, ← C_smul_stateChain (ν := ν'),
        ← I.target.eval_mul_outerMonomial_smul_extend]
    · have e : m' = (I.markImage ⟨m, hm₀⟩).1 := Option.mem_unique hm (I.markImage_mem ⟨m, hm₀⟩)
      subst e
      rw [smul_smul, show (X m : L.marking.Ring) * I.source.outerMonomial c = _ from
          I.source.X_mul_outerMonomial ⟨m, hm₀⟩ c, hF, hF, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, ← I.target.X_mul_outerMonomial, mul_smul]
  have hfree : ∀ v ∈ L.outerFree, F v ∈ L.symm.outerFree := fun v hv =>
    (I.symm.mem_outerFree_iff_isSupported _).2 <| by
      refine I.source.induction_supported (P := fun v => I.target.IsSupported (F v)) ?_
        (fun u u' hu hu' => by rw [map_add]; exact hu.add hu') (fun c w => ?_)
        ((I.mem_outerFree_iff_isSupported v).1 hv)
      · rw [map_zero]
        exact TangleEmbedding.IsSupported.zero _
      · rw [hF]
        exact (I.target.isSupported_finsum _).smul _
  obtain ⟨f, hf, hfF⟩ := L.exists_isOutsideLinear p h F hmarks hfree
  refine ⟨f, hf, fun a => LinearMap.ext fun w => ?_⟩
  have e := hF 0 w
  rw [I.source.outerMonomial_zero, one_smul, Finsupp.mapDomain_zero, I.target.outerMonomial_zero,
    one_smul] at e
  rw [component_apply, hfF _ ((I.mem_outerFree_iff_isSupported _).2
      (I.source.isSupported_extend w)),
    e]
  exact I.target.coefficient_finsum (hg w) a

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
