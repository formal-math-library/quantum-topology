/-
The boundary relations of the stated skein module are stable under stacking.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Skein.TangleSkeinStack

/-!
# Stacking and the boundary relations of stated tangles

A trivial arc at the boundary, and an exchange of states at the boundary, stay what they are
when the tangles are moved by a change of heights and another tangle is added at heights that
the change of heights does not reach.  In particular they are stable under stacking a tangle
above or below.

## Main statements

* `Skein.StatedStack.isTrivialArcUnion_push_union`, `isStateExchange_push_union`: the general
  form.
* `Skein.StatedStack.isTrivialArcUnion_stack_left`, `isTrivialArcUnion_stack_right`,
  `isStateExchange_stack_left`, `isStateExchange_stack_right`: stability under stacking.
* `Skein.StatedStack.mapDomain_mul_left_mem`, `mapDomain_mul_right_mem`: the submodule of
  defining relations of the stated skein module is stable under translation by classes of
  stated tangles.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.StatedStack

/-- The chart `ψ × (g ∘ f)` is the chart `ψ × f` followed by the change of heights `g`. -/
theorem prodMap_comp_image {M S : Type*} (ψ : M → S) (f g : ℝ → ℝ) (A : Set (M × ℝ)) :
    Prod.map ψ (g ∘ f) '' A = Prod.map id g '' (Prod.map ψ f '' A) := by
  rw [image_image]
  rfl

/-- A change of heights with positive derivative composed with another one has positive
derivative. -/
theorem deriv_comp_pos {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ h, 0 < deriv f h) (hg' : ∀ h, 0 < deriv g h) (h : ℝ) : 0 < deriv (g ∘ f) h := by
  rw [deriv_comp h ((hg.differentiable (by simp)) _) ((hf.differentiable (by simp)) _)]
  exact mul_pos (hg' _) (hf' _)

/-- The image of a set cut out by a condition that does not depend on the point. -/
theorem image_setOf_and {M N : Type*} (G : M → N) (A : Set M) (c : Prop) :
    G '' {p | p ∈ A ∧ c} = {p | p ∈ G '' A ∧ c} := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hc⟩
  · rintro ⟨⟨y, hy, rfl⟩, hc⟩
    exact ⟨y, ⟨hy, hc⟩, rfl⟩

/-- Adding two labelled ends commutes with a map and with adding further ends. -/
theorem addEnds_image_union {M N L : Type*} (G : M → N) (e : L → Set M) (w : L → Set N)
    (U V : Set M) (μ ν : L) :
    (fun l => G '' addEnds e U V μ ν l ∪ w l) =
      addEnds (fun l => G '' e l ∪ w l) (G '' U) (G '' V) μ ν := by
  funext l
  simp only [addEnds, image_union, image_setOf_and]
  ext x
  simp only [mem_union, mem_ofPred_eq]
  tauto

/-- The heights of a set pushed up do not lie between two values of the push down. -/
theorem not_between_down_of_up {S : Type*} (B : Set (S × ℝ)) :
    ∀ p ∈ Prod.map id Height.up '' B, ∀ t t', ¬(Height.down t ≤ p.2 ∧ p.2 ≤ Height.down t') := by
  rintro _ ⟨y, -, rfl⟩ t t' ⟨-, h⟩
  exact absurd (h.trans_lt (Height.down_neg t')) (not_lt.2 (Height.up_pos y.2).le)

/-- The heights of a set pushed down do not lie between two values of the push up. -/
theorem not_between_up_of_down {S : Type*} (B : Set (S × ℝ)) :
    ∀ p ∈ Prod.map id Height.down '' B, ∀ t t', ¬(Height.up t ≤ p.2 ∧ p.2 ≤ Height.up t') := by
  rintro _ ⟨y, -, rfl⟩ t t' ⟨h, -⟩
  exact absurd ((Height.up_pos t).trans_le h) (not_lt.2 (Height.down_neg y.2).le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {L : Type*}

/-- Consecutive ends stay consecutive after a change of heights and the addition of a set none
of whose heights lies between two values of the change of heights. -/
theorem noEndBetween_push_union {g : ℝ → ℝ} (hg : StrictMono g) {B W : Set (S × ℝ)} {x : S}
    {V U : Set (S × ℝ)} (h : NoEndBetween I B x V U)
    (hW : ∀ p ∈ W, ∀ t t', ¬(g t ≤ p.2 ∧ p.2 ≤ g t')) :
    NoEndBetween I (Prod.map id g '' B ∪ W) x (Prod.map id g '' V) (Prod.map id g '' U) := by
  rintro p (⟨p₀, hp₀, rfl⟩ | hp) hpb hpc q ⟨q₀, hq₀, rfl⟩ q' ⟨q₀', hq₀', rfl⟩
  · intro hh
    exact h p₀ hp₀ hpb hpc q₀ hq₀ q₀' hq₀' ⟨hg.le_iff_le.1 hh.1, hg.le_iff_le.1 hh.2⟩
  · exact fun hh => hW p hp _ _ ⟨hh.1, hh.2⟩

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S} {μ ν : L}

/-- A trivial arc at the boundary stays one when both tangles are moved by a change of heights
`g` and a set `W`, with ends `w`, is added none of whose heights lies between two values of
`g`. -/
theorem isTrivialArcUnion_push_union {T T' P P' : StatedTangle I (I.boundary S) L}
    (h : StatedTangle.IsTrivialArcUnion o μ ν T T') {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) {W : Set (S × ℝ)} {w : L → Set (S × ℝ)}
    (hW : ∀ p ∈ W, ∀ t t', ¬(g t ≤ p.2 ∧ p.2 ≤ g t'))
    (hP : P.1 = (Prod.map id g '' T.1.1 ∪ W, fun l => Prod.map id g '' T.1.2 l ∪ w l))
    (hP' : P'.1 = (Prod.map id g '' T'.1.1 ∪ W, fun l => Prod.map id g '' T'.1.2 l ∪ w l)) :
    StatedTangle.IsTrivialArcUnion o μ ν P P' := by
  obtain ⟨ψ, f, hψ, ⟨hf, hf'⟩, hdisj, hno, hB, he⟩ := h
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hinj : Function.Injective (Prod.map (id : S → S) g) :=
    Function.Injective.prodMap Function.injective_id hmono.injective
  refine ⟨ψ, g ∘ f, hψ, ⟨hg.comp hf, deriv_comp_pos hf hg hf' hg'⟩, ?_, ?_, ?_, ?_⟩
  · rw [prodMap_comp_image, hP]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ (⟨z, hz, hzy⟩ | hw)
    · rw [hinj hzy] at hz
      exact Set.disjoint_left.1 hdisj hy hz
    · exact hW _ hw y.2 y.2 ⟨le_rfl, le_rfl⟩
  · rw [prodMap_comp_image, prodMap_comp_image, hP]
    exact noEndBetween_push_union hmono hno hW
  · rw [prodMap_comp_image, hP', hP, hB, image_union]
    exact union_right_comm _ _ _
  · rw [prodMap_comp_image, prodMap_comp_image, hP', hP, he]
    exact addEnds_image_union _ _ _ _ _ _ _

/-- An exchange of states at the boundary stays one when the three tangles are moved by a change
of heights `g` and a set `W`, with ends `w`, is added none of whose heights lies between two
values of `g`. -/
theorem isStateExchange_push_union {T₁ T₂ T₃ P₁ P₂ P₃ : StatedTangle I (I.boundary S) L}
    (h : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) {W : Set (S × ℝ)} {w : L → Set (S × ℝ)}
    (hW : ∀ p ∈ W, ∀ t t', ¬(g t ≤ p.2 ∧ p.2 ≤ g t'))
    (hP₁ : P₁.1 = (Prod.map id g '' T₁.1.1 ∪ W, fun l => Prod.map id g '' T₁.1.2 l ∪ w l))
    (hP₂ : P₂.1 = (Prod.map id g '' T₂.1.1 ∪ W, fun l => Prod.map id g '' T₂.1.2 l ∪ w l))
    (hP₃ : P₃.1 = (Prod.map id g '' T₃.1.1 ∪ W, fun l => Prod.map id g '' T₃.1.2 l ∪ w l)) :
    StatedTangle.IsStateExchange o μ ν P₁ P₂ P₃ := by
  obtain ⟨ψ, f, hψ, ⟨hf, hf'⟩, h1, h3, h13, h2, hno, he1, he2⟩ := h
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hinj : Function.Injective (Prod.map (id : S → S) g) :=
    Function.Injective.prodMap Function.injective_id hmono.injective
  have hWB : ∀ A : Set (S × ℝ), W ∩ Prod.map id g '' A = ∅ := by
    intro A
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨hw, y, -, rfl⟩
    exact hW _ hw y.2 y.2 ⟨le_rfl, le_rfl⟩
  have hWd : ∀ A : Set (S × ℝ), W \ Prod.map id g '' A = W := fun A =>
    sdiff_eq_left.2 (Set.disjoint_iff_inter_eq_empty.2 (hWB A))
  refine ⟨ψ, g ∘ f, hψ, ⟨hg.comp hf, deriv_comp_pos hf hg hf' hg'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prodMap_comp_image, prodMap_comp_image, hP₁, union_inter_distrib_right, hWB,
      union_empty, ← image_inter hinj, h1]
  · rw [prodMap_comp_image, prodMap_comp_image, hP₃, union_inter_distrib_right, hWB,
      union_empty, ← image_inter hinj, h3]
  · rw [prodMap_comp_image, hP₁, hP₃, union_sdiff_distrib, union_sdiff_distrib, hWd,
      ← image_sdiff hinj, ← image_sdiff hinj, h13]
  · rw [hP₂, hP₁, h2]
  · rw [prodMap_comp_image, prodMap_comp_image, hP₃]
    exact noEndBetween_push_union hmono hno hW
  · rw [prodMap_comp_image, prodMap_comp_image, hP₁, hP₃, he1]
    exact addEnds_image_union _ _ _ _ _ _ _
  · rw [prodMap_comp_image, prodMap_comp_image, hP₂, hP₃, he2]
    exact addEnds_image_union _ _ _ _ _ _ _

/-- A trivial arc at the boundary is stable under stacking a tangle above. -/
theorem isTrivialArcUnion_stack_left {T T' : StatedTangle I (I.boundary S) L}
    (h : StatedTangle.IsTrivialArcUnion o μ ν T T') (U : StatedTangle I (I.boundary S) L) :
    StatedTangle.IsTrivialArcUnion o μ ν (U.stack T) (U.stack T') :=
  isTrivialArcUnion_push_union h Height.contDiff_down Height.deriv_down_pos
    (not_between_down_of_up U.1.1)
    (Prod.ext (union_comm _ _) (funext fun _ => union_comm _ _))
    (Prod.ext (union_comm _ _) (funext fun _ => union_comm _ _))

/-- A trivial arc at the boundary is stable under stacking a tangle below. -/
theorem isTrivialArcUnion_stack_right {T T' : StatedTangle I (I.boundary S) L}
    (h : StatedTangle.IsTrivialArcUnion o μ ν T T') (U : StatedTangle I (I.boundary S) L) :
    StatedTangle.IsTrivialArcUnion o μ ν (T.stack U) (T'.stack U) :=
  isTrivialArcUnion_push_union h Height.contDiff_up Height.deriv_up_pos
    (not_between_up_of_down U.1.1) rfl rfl

/-- An exchange of states at the boundary is stable under stacking a tangle above. -/
theorem isStateExchange_stack_left {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L}
    (h : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃) (U : StatedTangle I (I.boundary S) L) :
    StatedTangle.IsStateExchange o μ ν (U.stack T₁) (U.stack T₂) (U.stack T₃) :=
  isStateExchange_push_union h Height.contDiff_down Height.deriv_down_pos
    (not_between_down_of_up U.1.1)
    (Prod.ext (union_comm _ _) (funext fun _ => union_comm _ _))
    (Prod.ext (union_comm _ _) (funext fun _ => union_comm _ _))
    (Prod.ext (union_comm _ _) (funext fun _ => union_comm _ _))

/-- An exchange of states at the boundary is stable under stacking a tangle below. -/
theorem isStateExchange_stack_right {T₁ T₂ T₃ : StatedTangle I (I.boundary S) L}
    (h : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃) (U : StatedTangle I (I.boundary S) L) :
    StatedTangle.IsStateExchange o μ ν (T₁.stack U) (T₂.stack U) (T₃.stack U) :=
  isStateExchange_push_union h Height.contDiff_up Height.deriv_up_pos
    (not_between_up_of_down U.1.1) rfl rfl rfl

variable [FiniteDimensional ℝ E] (o) (R : Type*) [CommRing R] (r : Rˣ)

private theorem mapDomain_single_one {Q : Type*} (f : Q → Q) (a : Q) :
    Finsupp.mapDomain f (Finsupp.single a (1 : R)) = Finsupp.single (f a) 1 :=
  Finsupp.mapDomain_single

private theorem mapDomain_pair {Q : Type*} (f : Q → Q) (a b : Q) (c : R) :
    Finsupp.mapDomain f (Finsupp.single a 1 - c • Finsupp.single b (1 : R)) =
      Finsupp.single (f a) 1 - c • Finsupp.single (f b) 1 := by
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]

private theorem mapDomain_triple {Q : Type*} (f : Q → Q) (a b c : Q) (c₁ c₂ : R) :
    Finsupp.mapDomain f
        (Finsupp.single a 1 - c₁ • Finsupp.single b 1 - c₂ • Finsupp.single c (1 : R)) =
      Finsupp.single (f a) 1 - c₁ • Finsupp.single (f b) 1 - c₂ • Finsupp.single (f c) 1 := by
  rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_smul, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]

/-- The submodule of defining relations of the stated skein module is stable under stacking a
stated tangle on top. -/
theorem mapDomain_mul_left_mem (q : StatedTangle.Class I (I.boundary S) ℤˣ)
    (x : StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) (hx : x ∈ statedSkeinSubmodule o R r) :
    Finsupp.mapDomain (q * ·) x ∈ statedSkeinSubmodule o R r := by
  induction q using Quot.ind with | _ U =>
  refine RelatorAlgebra.mapDomain_mem_span _ _ (fun ρ hρ => ?_) x hx
  let f : StatedTangle.Class I (I.boundary S) ℤˣ → StatedTangle.Class I (I.boundary S) ℤˣ :=
    fun y => (show StatedTangle.Class I (I.boundary S) ℤˣ from Quot.mk _ U) * y
  rcases hρ with ((hρ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩
  · exact Submodule.span_mono (fun _ h => Or.inl (Or.inl (Or.inl h)))
      (TangleStack.mapDomain_mul_left_mem o R (r ^ 2) (Quot.mk _ U) ρ
        (Submodule.subset_span hρ))
  · exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨U.stack T, U.stack T',
      isTrivialArcUnion_stack_left h U, mapDomain_pair R f (Quot.mk _ T') (Quot.mk _ T) _⟩)))
  · exact Submodule.subset_span (Or.inl (Or.inr ⟨U.stack T, U.stack T',
      h.imp (isTrivialArcUnion_stack_left · U) (isTrivialArcUnion_stack_left · U),
      mapDomain_single_one R f (Quot.mk _ T')⟩))
  · exact Submodule.subset_span (Or.inr ⟨U.stack T₁, U.stack T₂, U.stack T₃,
      isStateExchange_stack_left h U,
      mapDomain_triple R f (Quot.mk _ T₁) (Quot.mk _ T₂) (Quot.mk _ T₃) _ _⟩)

/-- The submodule of defining relations of the stated skein module is stable under stacking a
stated tangle below. -/
theorem mapDomain_mul_right_mem (q : StatedTangle.Class I (I.boundary S) ℤˣ)
    (x : StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) (hx : x ∈ statedSkeinSubmodule o R r) :
    Finsupp.mapDomain (· * q) x ∈ statedSkeinSubmodule o R r := by
  induction q using Quot.ind with | _ U =>
  refine RelatorAlgebra.mapDomain_mem_span _ _ (fun ρ hρ => ?_) x hx
  let f : StatedTangle.Class I (I.boundary S) ℤˣ → StatedTangle.Class I (I.boundary S) ℤˣ :=
    fun y => y * (show StatedTangle.Class I (I.boundary S) ℤˣ from Quot.mk _ U)
  rcases hρ with ((hρ | ⟨T, T', h, rfl⟩) | ⟨T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩
  · exact Submodule.span_mono (fun _ h => Or.inl (Or.inl (Or.inl h)))
      (TangleStack.mapDomain_mul_right_mem o R (r ^ 2) (Quot.mk _ U) ρ
        (Submodule.subset_span hρ))
  · exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨T.stack U, T'.stack U,
      isTrivialArcUnion_stack_right h U, mapDomain_pair R f (Quot.mk _ T') (Quot.mk _ T) _⟩)))
  · exact Submodule.subset_span (Or.inl (Or.inr ⟨T.stack U, T'.stack U,
      h.imp (isTrivialArcUnion_stack_right · U) (isTrivialArcUnion_stack_right · U),
      mapDomain_single_one R f (Quot.mk _ T')⟩))
  · exact Submodule.subset_span (Or.inr ⟨T₁.stack U, T₂.stack U, T₃.stack U,
      isStateExchange_stack_right h U,
      mapDomain_triple R f (Quot.mk _ T₁) (Quot.mk _ T₂) (Quot.mk _ T₃) _ _⟩)

end Skein.StatedStack
