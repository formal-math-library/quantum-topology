/-
The Teichmüller space of a thick surface is contractible.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.Marked
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Exceptional
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Isotopies
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Trim

/-!
# Contractibility of Teichmüller spaces

The complex structures on a surface with open boundaries up to isotopy are a trivially fibrant
simplicial set, if the collars are disjoint.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.trivialFibrations_teichmuller`
-/

open ChainFactorization Set Function Topology Manifold CategoryTheory CartesianMonoidalCategory
open Opposite Simplicial Metric
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

attribute [local instance] inhabitedExtendedSimplex

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {Y : SurfaceFamily α β 0}

/-- The collars of a thick surface are the parts of the ends up to radius `8`. -/
theorem collars_eq {e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → Y.carrier}
    (h : ∀ b k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → Y.ends b k z = e k z) :
    Y.collars = ⋃ k, e k '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < 8} := by
  ext x
  rw [iUnion_sum, collars, mem_union, mem_union]
  refine or_congr ?_ ?_
  · simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, z.2, (h default _ _ z.2.1 z.2.2).symm.trans
        (congrArg (Y.incoming i default) (Subtype.ext (coe_toHalfAnnulus z.2)))⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, h default (.inl i) z hz.1 hz.2⟩
  · simp only [mem_iUnion]
    refine exists_congr fun j => ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      have hz := halfTurn_mem z.2.1 z.2.2
      refine ⟨halfTurn z.1, hz, (h default _ _ hz.1 hz.2).symm.trans
        (congrArg (Y.outgoing j default) ?_)⟩
      rw [Function.comp_apply, halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans z.2.1))]
      exact Subtype.ext (coe_toHalfAnnulus z.2)
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, h default (.inr j) z hz.1 hz.2⟩

/-- Structures that are fixed on the discs and annuli too. -/
def ofMarked {d : SimplexCategoryᵒᵖ}
    (J : (complexClass (Y.J default) (Y.collars ∪ {x | IsExceptional x})).toSSet.obj d) :
    Y.Structures d.unop.len :=
  have h : IsRelComplexFamily (Y.J default) (Y.collars ∪ {x | IsExceptional x}) (toFamily J) := J.2
  ⟨toFamily J, h.isComplexFamily, h.oriented, fun b x hx => h.eq_of_mem b x (.inl hx)⟩

/-- The structures that are fixed on the discs and annuli represent all points of the Teichmüller
space. -/
def markedToTeichmuller (Y : SurfaceFamily α β 0) :
    markedStructures (Y.J default) (Y.collars ∪ {x | IsExceptional x}) ⟶ Y.teichmuller where
  app d := ↾(Quotient.map ofMarked fun J J' ⟨φ, hφ, h⟩ => by
    have hφ' : (smoothIsotopyGroup (𝓡∂ 2) Y.collars).IsSimplex fun b => (⟨(φ b).1, by
        obtain ⟨F, h0, h1, hK⟩ := (φ b).2
        exact ⟨F, h0, h1, fun t x hx => hK t x (.inl hx)⟩⟩ : isotopyGroup (𝓡∂ 2) Y.collars) := hφ
    refine (Y.teichmullerSetoid _).symm ⟨_, hφ', ?_⟩
    have h1 := isSmoothIso_of_isSimplex hφ' (ofMarked J') (ofMarked J)
    refine ⟨h1.isSmoothEmbedding, h1.surjective, fun b x _ v => ?_, h1.incoming, h1.outgoing⟩
    have h2 := mfderiv_pullbackEnd (J := toFamily J) h1.isEmbeddingFamily b x v
    exact (congrArg (fun J => mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b).1 x (J b x v)) h).symm.trans h2)
  naturality d d' θ := by
    ext x
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (Subtype.ext (funext fun b =>
        congrArg (toFamily x) (congrFun (extSimplexMap_eq _) b)))

/-- A family of complex structures can be made constant on the discs and annuli. -/
theorem isRelComplexFamily_trim (J : Y.Structures n)
    [DecidablePred (IsExceptional (M := Y.carrier))] :
    IsRelComplexFamily (n := n) (Y.J default) (Y.collars ∪ {x | IsExceptional x}) fun b x =>
      if IsExceptional x then Y.J default x else J.1 b x := by
  have hD := isClopen_isExceptional (M := Y.carrier)
  refine ⟨⟨fun b x v => ?_, fun q => ?_⟩, fun b x v => ?_, fun b x hx => ?_⟩
  · dsimp only
    split_ifs
    exacts [Y.isComplexFamily.comp_self _ _ _, J.2.isComplexFamily.comp_self _ _ _]
  · by_cases hq : IsExceptional q.2
    · refine ((default : Y.Structures n).2.isComplexFamily.contMDiff q).congr_of_eventuallyEq ?_
      filter_upwards [(hD.2.preimage continuous_snd).mem_nhds hq] with q' hq'
      rw [if_pos (show IsExceptional q'.2 from hq')]
      rfl
    · refine (J.2.isComplexFamily.contMDiff q).congr_of_eventuallyEq ?_
      filter_upwards [(hD.compl.2.preimage continuous_snd).mem_nhds hq] with q' hq'
      rw [if_neg (show ¬ IsExceptional q'.2 from hq')]
  · split_ifs
    exacts [⟨0, 1, one_pos, by simp⟩, J.2.oriented b x v]
  · split_ifs with h
    exacts [rfl, J.2.eq_of_mem b x (hx.resolve_right h)]

/-- The structure on the discs and annuli does not matter. -/
theorem teichmullerSetoid_of_forall_eq {J J' : Y.Structures n}
    (h : ∀ b x, ¬ IsExceptional x → J.1 b x = J'.1 b x) : Y.teichmullerSetoid n J J' := by
  have h1 := isSmoothIso_family J J'
  refine teichmullerSetoid_of_isIso (one_mem _)
    ⟨h1.isSmoothEmbedding, h1.surjective, fun b x hx v => ?_, h1.incoming, h1.outgoing⟩
  have hid : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : Y.carrier => x) x = .id ℝ _ := mfderiv_id
  show mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : Y.carrier => x) x (J.1 b x v) =
    J'.1 b x (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : Y.carrier => x) x v)
  rw [hid, h b x hx]
  rfl

theorem isIso_markedToTeichmuller : CategoryTheory.IsIso Y.markedToTeichmuller := by
  classical
  have hD := isClopen_isExceptional (M := Y.carrier)
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
    obtain ⟨φ, hφ, h⟩ := Quotient.exact (s := Y.teichmullerSetoid _) h
    obtain ⟨φ', hφ', h'⟩ := exists_trim hD hφ
    have hx : IsRelComplexFamily (Y.J default) (Y.collars ∪ {x | IsExceptional x}) (toFamily x) :=
      x.2
    have hy : IsRelComplexFamily (Y.J default) (Y.collars ∪ {x | IsExceptional x}) (toFamily y) :=
      y.2
    refine (Quotient.sound (s := markedSetoid _ _ d)
      ⟨φ', hφ', funext fun b => funext fun p => ?_⟩).symm
    by_cases hp : IsExceptional p
    · refine ((pullbackEnd_congr (g := fun _ x => x) (J' := toFamily y) (c := b) ?_ rfl).trans
        (pullbackEnd_id b p)).trans ((hy.eq_of_mem b p (.inr hp)).trans
          (hx.eq_of_mem b p (.inr hp)).symm)
      filter_upwards [hD.2.mem_nhds hp] with q hq using (h' b q).1 hq
    · refine (pullbackEnd_congr (g := fun b x => (φ b).1 x) (J' := toFamily y) (c := b) ?_
        rfl).trans ?_
      · filter_upwards [hD.compl.2.mem_nhds hp] with q hq using (h' b q).2 hq
      · ext v : 1
        refine (h.isEmbeddingFamily.isInvertible_mfderiv b p).injective ?_
        rw [mfderiv_pullbackEnd h.isEmbeddingFamily]
        exact (h.holomorphic b p hp v).symm
  · intro x
    induction x using Quotient.inductionOn with
    | h x =>
    exact ⟨Quotient.mk _ ⟨fun p b => if IsExceptional p then Y.J default p else x.1 b p,
      isRelComplexFamily_trim x⟩, Quotient.sound (s := Y.teichmullerSetoid _)
        (teichmullerSetoid_of_forall_eq fun b p hp => if_neg hp)⟩

/-- Automorphisms of a thick surface isotopic to the identity are the identity. -/
theorem IsThick.eq_one_of_mem_isotopyGroup (hY : Y.IsThick)
    {J : ∀ x : Y.carrier, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : IsComplexFamily (n := 0) fun _ => J) {φ : Equiv.Perm Y.carrier}
    (hφ : φ ∈ isotopyGroup (𝓡∂ 2) (Y.collars ∪ {x | IsExceptional x}))
    (hφJ : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (J x v) = J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v)) :
    φ = 1 := by
  obtain ⟨R, o, e, hR, he, h⟩ := hY
  rw [collars_eq h] at hφ
  exact he.eq_one_of_mem_isotopyGroup (r := 8) (by norm_num) hR Y.nonempty_freeBoundary
    isClopen_isExceptional (fun x hx => .inr ⟨⟨fun e => hx (.inl ⟨e⟩)⟩,
      ⟨fun e => hx (.inr ⟨e.trans annulusHomeo⟩)⟩⟩) hJ hφ hφJ

/-- **The Teichmüller space of a thick surface is trivially fibrant.** -/
theorem IsThick.trivialFibrations_teichmuller (hY : Y.IsThick) :
    SSet.trivialFibrations (toUnit Y.teichmuller) := by
  obtain ⟨R, o, e, hR, he, h⟩ := hY
  have h1 := he.trivialFibrations_markedStructures (r := 8) (by norm_num) hR Y.nonempty_freeBoundary
    (D := {x | IsExceptional x}) isClopen_isExceptional
    (fun i z h1 h2 => he.not_isExceptional i h1 (h2.trans_lt hR)) (fun x hx => .inr ?_)
    (J₀ := Y.J default) (default : Y.Structures 0).2.isComplexFamily
  · rw [← collars_eq h] at h1
    have := Y.isIso_markedToTeichmuller
    exact StableMappingClass.Classifying.trivialFibrations_toUnit_of_trivialFibrations
      (show (MorphismProperty.monomorphisms SSet).rlp _ from
        MorphismProperty.of_isIso _ Y.markedToTeichmuller) h1
  · exact ⟨⟨fun e => hx (.inl ⟨e⟩)⟩, ⟨fun e => hx (.inr ⟨e.trans annulusHomeo⟩)⟩⟩

end StatementNotions.OpenModuli.SurfaceFamily

end
