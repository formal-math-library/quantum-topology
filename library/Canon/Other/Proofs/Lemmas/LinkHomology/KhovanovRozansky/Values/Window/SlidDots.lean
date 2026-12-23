import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.CollapseSlides
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.PureRelations

/-!
# Dots slide over a larger disc and along collapses

Where all marks inside a smaller disc are boundary points, a map linear over its outside slides
all dots of a larger disc to dots. Along a collapse that keeps the marks over the disc there, dots
go on sliding and a composite there and back that is a multiple of `π_k` of two dots stays one.

## Main results

* `InnerTangle.dotsGoToDots_restrict`, `InnerTangle.dotsComeFromDots_restrict`;
* `InnerTangle.dotsGoToDots_carry`, `InnerTangle.dotsComeFromDots_carry`;
* `InnerTangle.totalClass_comp_restrict`, `InnerTangle.totalClass_comp_carry`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

namespace Marking

variable {b : ℕ} {T : VirtualTangleDiagram b} (ν : Marking T)

/-- A multiple of `π_k` of two dots. -/
def pairPolynomial (r : ℚ) (k : ℕ) (m m' : ν.InternalMark ⊕ Fin b) : ν.Ring :=
  algebraMap ℚ ν.Ring r * arcPolynomial k (ν.pointVariable m) (ν.pointVariable m')

lemma hasTotalDegree_pairPolynomial (r : ℚ) (k : ℕ) (m m' : ν.InternalMark ⊕ Fin b) :
    HasTotalDegree (ν.pairPolynomial r k m m') (2 * k) := by
  refine ((hasTotalDegree_C (r : ℚ)).mul ?_).congr (zero_add _)
  refine HasTotalDegree.sum _ fun i hi => ?_
  have := Finset.mem_range.1 hi
  exact (((ν.hasTotalDegree_pointVariable m).pow i).mul
    ((ν.hasTotalDegree_pointVariable m').pow (k - i))).congr (by omega)

lemma diagonal_pairPolynomial (r : ℚ) (k : ℕ) (m m' : ν.InternalMark ⊕ Fin b) :
    ν.diagonal (ν.pairPolynomial r k m m') =
      Polynomial.C (r * (k + 1)) * Polynomial.X ^ k := by
  rw [pairPolynomial, map_mul, map_arcPolynomial, ν.diagonal_pointVariable,
    ν.diagonal_pointVariable, arcPolynomial_self]
  simp [algebraMap_eq, mul_assoc]

lemma eval_pairPolynomial {D : LinkDiagram} {μ : LinkMarking D} (ι : TangleEmbedding μ ν) (r : ℚ)
    (k : ℕ) (m m' : ν.InternalMark ⊕ Fin b) :
    ι.eval (ν.pairPolynomial r k m m') =
      algebraMap ℚ μ.Ring r * arcPolynomial k (X (ι.mark m)) (X (ι.mark m')) := by
  rw [pairPolynomial, map_mul, map_arcPolynomial, ι.eval_pointVariable, ι.eval_pointVariable]
  congr 1
  simp [TangleEmbedding.eval, evalMarks]

end Marking

namespace InnerTangle

open Marking TotalClasses

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b b₀ n : ℕ}
  {T T' : VirtualTangleDiagram b} {U U' : VirtualTangleDiagram b₀} {ν : Marking T}
  {ν' : Marking T'} {ρ : Marking U} {ρ' : Marking U'} [IsEmpty (Fin T.numCrossings)]
  [IsEmpty (Fin T'.numCrossings)] {p p' : ZMod 2} {q q' : ℤ}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain}

/-- Two marks matched strictly give sliding dots. -/
lemma dot_comp_totalClass_of_mem {L' : DiagramMatching D D'} (J : InnerTangle L' ν ν')
    {f : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain} (hf : L'.IsChainMap n p q f)
    {m : ν.InternalMark ⊕ Fin b} {m' : ν'.InternalMark ⊕ Fin b}
    (h : ∀ v, f ((X (J.source.mark m) : L'.marking.Ring) • v) =
      (X (J.target.mark m') : L'.marking'.Ring) • f v) :
    dot (⟨T, ν⟩ : TotalClasses b n) (ν.pointVariable m) ≫ J.totalClass hf =
      J.totalClass hf ≫ dot (⟨T', ν'⟩ : TotalClasses b n) (ν'.pointVariable m') := by
  refine J.dot_comp_totalClass hf (ν.hasTotalDegree_pointVariable m)
    (ν'.hasTotalDegree_pointVariable m') ?_
  refine (congrArg (L'.IsNullHomotopic n p (q + 2)) (LinearMap.ext fun v => ?_)).mp
    (L'.isNullHomotopic_zero (n := n) p (q + 2))
  rw [J.source.eval_pointVariable, J.target.eval_pointVariable]
  exact (sub_eq_zero.2 (h v).symm).symm

variable {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
  {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}
  (I₀ : InnerTangle L ρ ρ') (J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν')
  (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs)

include I₀ in
/-- **Over a larger disc all dots go to dots**, where the first smaller inside has no marks. -/
theorem dotsGoToDots_restrict [IsEmpty ρ.InternalMark] (hf : L.IsChainMap n p q f) :
    DotsGoToDots (J.totalClass (hf.restrict hτ hα)) := by
  rintro (i | j)
  · rcases eq_none_or_exists_mem_symm hτ ((J.marks_eq_none_iff _).2 ⟨i, rfl⟩) with h | ⟨y, hy, hy'⟩
    · obtain ⟨i₀, -⟩ := (I₀.marks_eq_none_iff _).1 h
      exact isEmptyElim i₀
    · obtain ⟨i', rfl⟩ := (J.marks_symm_eq_none_iff y).1 hy'
      exact ⟨.inl i', J.dot_comp_totalClass_of_mem _ (hf.1.1 _ _ hy)⟩
  · exact ⟨.inr j, J.dot_comp_totalClass_of_mem _ (hf.1.1 _ _ (hτ _ _ (J.boundary_mem j)))⟩

include I₀ in
/-- **Over a larger disc all dots come from dots**, where the second smaller inside has no
marks. -/
theorem dotsComeFromDots_restrict [IsEmpty ρ'.InternalMark] (hf : L.IsChainMap n p q f) :
    DotsComeFromDots (J.totalClass (hf.restrict hτ hα)) := by
  rintro (i | j)
  · rcases eq_none_or_exists_mem_symm (PEquiv.symm_le_symm hτ)
      ((J.marks_symm_eq_none_iff _).2 ⟨i, rfl⟩) with h | ⟨y, hy, hy'⟩
    · obtain ⟨i₀, -⟩ := (I₀.marks_symm_eq_none_iff _).1 h
      exact isEmptyElim i₀
    · obtain ⟨i', rfl⟩ := (J.marks_eq_none_iff y).1 ((τ.symm_symm ▸ hy' :) : τ y = none)
      exact ⟨.inl i', J.dot_comp_totalClass_of_mem _ (hf.1.1 _ _ ((PEquiv.mem_iff_mem _).1 hy))⟩
  · exact ⟨.inr j, J.dot_comp_totalClass_of_mem _ (hf.1.1 _ _ (hτ _ _ (J.boundary_mem j)))⟩

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
include hτ hα in
/-- A chain map back is one over the larger disc. -/
lemma isChainMap_symm_restrict (hg : L.symm.IsChainMap n p' q' g) :
    (L.restrict σ τ α hσ hslot harc).symm.IsChainMap n p' q' g :=
  DiagramMatching.IsChainMap.restrict (L := L.symm) hg (σ := σ.symm) (τ := τ.symm) (α := α.symm)
    (hσ := PEquiv.symm_le_symm hσ) (hslot := (L.restrict σ τ α hσ hslot harc).symm.slot_eq)
    (harc := (L.restrict σ τ α hσ hslot harc).symm.arc_eq) (PEquiv.symm_le_symm hτ)
    (PEquiv.symm_le_symm hα)

omit [IsEmpty (Fin T'.numCrossings)] in
/-- **A composite there and back that is a multiple of `π_k` of two marks over the larger disc
gives that dot.** -/
theorem totalClass_comp_restrict (hf : L.IsChainMap n p q f)
    (hg : L.symm.IsChainMap n p' q' g) (hp : p + p' = 0) (hpure : J.source.IsPure J.target f)
        {r : ℚ} {k : ℕ}
    (hk : q + q' = 2 * k) {m m' : ν.InternalMark ⊕ Fin b}
    (hnull : L.source.IsNullHomotopic n 0 (q + q') (g ∘ₗ f - LinkMarking.scale L.marking
      (algebraMap ℚ L.marking.Ring r *
        arcPolynomial k (X (J.source.mark m)) (X (J.source.mark m'))))) :
    J.totalClass (hf.restrict hτ hα) ≫ J.symm.totalClass (isChainMap_symm_restrict hτ hα hg) =
      dot (⟨T, ν⟩ : TotalClasses b n) (ν.pairPolynomial r k m m') := by
  refine J.totalClass_comp_symm (hf.restrict hτ hα) (isChainMap_symm_restrict hτ hα hg) hp hpure
    ((ν.hasTotalDegree_pairPolynomial r k m m').congr hk.symm) ?_
  rw [ν.eval_pairPolynomial]
  refine DiagramMatching.IsNullHomotopic.restrict (L := L.source) hnull
    (σ := (L.restrict σ τ α hσ hslot harc).source.crossings)
    (τ := (L.restrict σ τ α hσ hslot harc).source.marks)
    (α := (L.restrict σ τ α hσ hslot harc).source.arcs) (hσ := ?_)
    (hslot := (L.restrict σ τ α hσ hslot harc).source.slot_eq)
    (harc := (L.restrict σ τ α hσ hslot harc).source.arc_eq) ?_ ?_
  all_goals intro x y hy; obtain ⟨z, h₁, h₂⟩ := (PEquiv.mem_trans _ _ _ _).1 hy
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨z, hσ _ _ h₁, PEquiv.symm_le_symm hσ _ _ h₂⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨z, hτ _ _ h₁, PEquiv.symm_le_symm hτ _ _ h₂⟩
  · exact (PEquiv.mem_trans _ _ _ _).2 ⟨z, hα _ _ h₁, PEquiv.symm_le_symm hα _ _ h₂⟩

variable {L₀ : DiagramMatching D D'} {V V' : VirtualTangleDiagram b}
  [IsEmpty (Fin V.numCrossings)] [IsEmpty (Fin V'.numCrossings)] {μ : Marking V} {μ' : Marking V'}
  (I : InnerTangle L₀ μ μ') (K : InnerTangle L ν ν')
  {a : LinkMarking.Carrier L₀.marking L.marking} {c : LinkMarking.Carrier L₀.marking' L.marking'}
  (h : DiagramMatching.IsCarriage n a c)

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
include h in
/-- Where the class of a pure map slides two dots, the carried map slides those retracted. -/
lemma dot_comp_carry (hf : L.IsChainMap n p q f) (hpure : K.source.IsPure K.target f)
    {x : ν.InternalMark ⊕ Fin b} {x' : ν'.InternalMark ⊕ Fin b}
    {m : μ.InternalMark ⊕ Fin b} {m' : μ'.InternalMark ⊕ Fin b}
    (e : dot (⟨T, ν⟩ : TotalClasses b n) (ν.pointVariable x) ≫ K.totalClass hf =
      K.totalClass hf ≫ dot (⟨T', ν'⟩ : TotalClasses b n) (ν'.pointVariable x'))
    (hm : a.retract (K.source.mark x) = I.source.mark m)
    (hm' : c.retract (K.target.mark x') = I.target.mark m') :
    dot (⟨V, μ⟩ : TotalClasses b n) (μ.pointVariable m) ≫ I.totalClass (h.isChainMap hf) =
      I.totalClass (h.isChainMap hf) ≫
        dot (⟨V', μ'⟩ : TotalClasses b n) (μ'.pointVariable m') := by
  have hn := h.slides hf (hasTotalDegree_X (K.source.mark x)) (P' := X (K.target.mark x'))
    (by
      have := K.isNullHomotopic_slide hf hpure (ν.hasTotalDegree_pointVariable x)
        (ν'.hasTotalDegree_pointVariable x') e
      rwa [K.source.eval_pointVariable, K.target.eval_pointVariable] at this)
  rw [rename_X, rename_X, hm, hm', ← I.source.eval_pointVariable,
    ← I.target.eval_pointVariable] at hn
  exact I.dot_comp_totalClass _ (μ.hasTotalDegree_pointVariable m)
    (μ'.hasTotalDegree_pointVariable m') hn

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
include h in
/-- **Dots go to dots after carrying.** -/
theorem dotsGoToDots_carry (hf : L.IsChainMap n p q f) (hpure : K.source.IsPure K.target f)
    (hdot : DotsGoToDots (K.totalClass hf))
    (hs : ∀ m, ∃ x, a.retract (K.source.mark x) = I.source.mark m)
    (ht : ∀ x', ∃ m', c.retract (K.target.mark x') = I.target.mark m') :
    DotsGoToDots (I.totalClass (h.isChainMap hf)) := fun m => by
  obtain ⟨x, hx⟩ := hs m
  obtain ⟨x', e⟩ := hdot x
  obtain ⟨m', hm'⟩ := ht x'
  exact ⟨m', I.dot_comp_carry K h hf hpure e hx hm'⟩

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
include h in
/-- **Dots come from dots after carrying.** -/
theorem dotsComeFromDots_carry (hf : L.IsChainMap n p q f) (hpure : K.source.IsPure K.target f)
    (hdot : DotsComeFromDots (K.totalClass hf))
    (hs : ∀ x, ∃ m, a.retract (K.source.mark x) = I.source.mark m)
    (ht : ∀ m', ∃ x', c.retract (K.target.mark x') = I.target.mark m') :
    DotsComeFromDots (I.totalClass (h.isChainMap hf)) := fun m' => by
  obtain ⟨x', hx'⟩ := ht m'
  obtain ⟨x, e⟩ := hdot x'
  obtain ⟨m, hm⟩ := hs x
  exact ⟨m, I.dot_comp_carry K h hf hpure e hm hx'⟩

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
    [IsEmpty (Fin V'.numCrossings)] in
include h in
/-- **A composite that is a multiple of `π_k` of two dots is one after carrying.** -/
theorem totalClass_comp_carry (h' : DiagramMatching.IsCarriage (L₀ := L₀.symm) (L := L.symm) n c a)
    (hf : L.IsChainMap n p q f) (hg : L.symm.IsChainMap n p' q' g) (hp : p + p' = 0)
    (hpure : K.source.IsPure K.target f) (hpure' : K.target.IsPure K.source g)
    (hcpure : I.source.IsPure I.target (a.carry c f)) {r : ℚ} {k : ℕ} (hk : q + q' = 2 * k)
    {x₁ x₂ : ν.InternalMark ⊕ Fin b}
    (e : K.totalClass hf ≫ K.symm.totalClass hg =
      dot (⟨T, ν⟩ : TotalClasses b n) (ν.pairPolynomial r k x₁ x₂))
    {m₁ m₂ : μ.InternalMark ⊕ Fin b} (h₁ : a.retract (K.source.mark x₁) = I.source.mark m₁)
    (h₂ : a.retract (K.source.mark x₂) = I.source.mark m₂) :
    I.totalClass (h.isChainMap hf) ≫ I.symm.totalClass (h'.isChainMap hg) =
      dot (⟨V, μ⟩ : TotalClasses b n) (μ.pairPolynomial r k m₁ m₂) := by
  have hn := K.isNullHomotopic_comp_symm hf hg hp hpure hpure'
    ((ν.hasTotalDegree_pairPolynomial r k x₁ x₂).congr hk.symm) e
  rw [ν.eval_pairPolynomial] at hn
  rw [← hp] at hn
  have t := h.comp_sub_scale hf hg hn
  rw [hp, map_mul, map_arcPolynomial, rename_X, rename_X, h₁, h₂,
    show rename a.retract (algebraMap ℚ L.marking.Ring r) = algebraMap ℚ L₀.marking.Ring r by simp
        [algebraMap_eq],
    ← μ.eval_pairPolynomial I.source] at t
  exact I.totalClass_comp_symm _ _ hp hcpure
    ((μ.hasTotalDegree_pairPolynomial r k m₁ m₂).congr hk.symm) t

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
