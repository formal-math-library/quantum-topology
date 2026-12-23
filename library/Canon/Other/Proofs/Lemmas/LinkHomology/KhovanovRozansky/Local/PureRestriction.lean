import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Linearity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureTransfer

/-!
# Purity over a larger disc

A pure map stays pure over a replacement that matches less, where the boundary of the smaller
inside lies in the larger one.

## Main results

* `InnerTangle.isPure_restrict`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.InnerTangle

open MvPolynomial

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b : ℕ}
  {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'} {p : ZMod 2}

/-- What a smaller matching does not match the larger does not either, or matches it to what the
smaller does not match. -/
lemma eq_none_or_exists_mem_symm {α β : Type*} {σ τ : α ≃. β} (h : σ ≤ τ) {a : α}
    (ha : σ a = none) : τ a = none ∨ ∃ y, y ∈ τ a ∧ σ.symm y = none := by
  refine or_iff_not_imp_left.2 fun hτ => ?_
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hτ
  refine ⟨y, hy, Option.eq_none_iff_forall_not_mem.2 fun a' ha' => ?_⟩
  have h₁ : y ∈ σ a' := (PEquiv.mem_iff_mem σ).1 ha'
  obtain rfl := τ.inj hy (h a' y h₁)
  exact Option.not_mem_none y (ha ▸ h₁)

/-- What a larger matching does not match in the second set the smaller does not either. -/
lemma symm_eq_none_of_le {α β : Type*} {σ τ : α ≃. β} (h : σ ≤ τ) {y : β}
    (hy : τ.symm y = none) : σ.symm y = none :=
  Option.eq_none_iff_forall_not_mem.2 fun a ha => Option.not_mem_none a
    (hy ▸ (PEquiv.mem_iff_mem _).2 (h _ _ ((PEquiv.mem_iff_mem _).1 ha)))

variable {b₀ : ℕ} {U U' : VirtualTangleDiagram b₀} {ρ : Marking U} {ρ' : Marking U'}
  {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
  {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ : σ ≤ L.crossings}

/-- **A pure map is pure over a larger disc** that contains the boundary of the smaller inside. -/
theorem isPure_restrict {hslot harc} (I₀ : InnerTangle L ρ ρ')
    (J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν') (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs)
    (hbd : ∀ j, I₀.target.mark (.inr j) ∈ Set.range J.target.mark) {h : ZMod 2}
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsOutsideLinear p h f)
    (hpure : I₀.source.IsPure I₀.target f) : J.source.IsPure J.target f := by
  have hcross : ∀ x, ∃ x', J.target.crossing x' = I₀.target.crossing x := fun x =>
    (J.crossings_symm_eq_none_iff _).1 (symm_eq_none_of_le hσ
        ((I₀.crossings_symm_eq_none_iff _).2 ⟨x, rfl⟩))
  refine hpure.of_le (ι := J.source) (ι' := J.target)
    (fun u => I₀.target.exists_extend_eq J.target (fun m => ?_) (fun r => ?_) hcross u)
    (fun m => ?_) (fun r => ?_) fun x => ?_
  · rcases m with i | j
    · obtain ⟨i', hi'⟩ := (J.marks_symm_eq_none_iff _).1
        (symm_eq_none_of_le hτ ((I₀.marks_symm_eq_none_iff _).2 ⟨i, rfl⟩))
      exact ⟨.inl i', hi'⟩
    · exact hbd j
  · induction r using Fin.addCases with
    | left u =>
      obtain ⟨⟨x, t⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨x', hx'⟩ := hcross x
      exact ⟨Fin.castAdd _ (finProdFinEquiv (x', t)),
        (J.target.row_crossing x' t).trans ((congrArg
          (fun c => Fin.castAdd _ (finProdFinEquiv (c, t))) hx').trans
            (I₀.target.row_crossing x t).symm)⟩
    | right j =>
      obtain ⟨j', hj'⟩ := (J.arcs_symm_eq_none_iff _).1
        (symm_eq_none_of_le hα ((I₀.arcs_symm_eq_none_iff _).2 ⟨j, rfl⟩))
      exact ⟨Fin.natAdd _ j', (J.target.row_arc j').trans
        ((congrArg _ hj').trans (I₀.target.row_arc j).symm)⟩
  · rcases m with i | j
    · rcases eq_none_or_exists_mem_symm hτ ((J.marks_eq_none_iff _).2 ⟨i, rfl⟩) with
          h₀ | ⟨y, hy, hy'⟩
      · obtain ⟨i₀, hi₀⟩ := (I₀.marks_eq_none_iff _).1 h₀
        exact .inl ⟨.inl i₀, hi₀⟩
      · obtain ⟨i', rfl⟩ := (J.marks_symm_eq_none_iff y).1 hy'
        exact .inr ⟨.inl i', hf.1 _ _ hy⟩
    · exact .inr ⟨.inr j, hf.1 _ _ (hτ _ _ (J.boundary_mem j))⟩
  · induction r using Fin.addCases with
    | left u =>
      obtain ⟨⟨x, t⟩, rfl⟩ := finProdFinEquiv.surjective u
      rcases eq_none_or_exists_mem_symm hσ ((J.crossings_eq_none_iff _).2 ⟨x, rfl⟩) with
        h₀ | ⟨y, hy, hy'⟩
      · obtain ⟨x₀, hx₀⟩ := (I₀.crossings_eq_none_iff _).1 h₀
        exact .inl ⟨Fin.castAdd _ (finProdFinEquiv (x₀, t)),
          (I₀.source.row_crossing x₀ t).trans ((congrArg
            (fun c => Fin.castAdd _ (finProdFinEquiv (c, t))) hx₀).trans
              (J.source.row_crossing x t).symm)⟩
      · obtain ⟨x', rfl⟩ := (J.crossings_symm_eq_none_iff y).1 hy'
        refine .inr ⟨Fin.castAdd _ (finProdFinEquiv (x', t)), _, fun v => LinearMap.congr_fun
          (hf.2.1 _ _ (.inl ⟨_, _, t, hy, J.source.row_crossing x t,
            J.target.row_crossing x' t⟩)).1 v⟩
    | right j =>
      rcases eq_none_or_exists_mem_symm hα ((J.arcs_eq_none_iff _).2 ⟨j, rfl⟩) with
          h₀ | ⟨y, hy, hy'⟩
      · obtain ⟨j₀, hj₀⟩ := (I₀.arcs_eq_none_iff _).1 h₀
        exact .inl ⟨Fin.natAdd _ j₀, (I₀.source.row_arc j₀).trans
          ((congrArg _ hj₀).trans (J.source.row_arc j).symm)⟩
      · obtain ⟨j', rfl⟩ := (J.arcs_symm_eq_none_iff y).1 hy'
        refine .inr ⟨Fin.natAdd _ j', _, fun v => LinearMap.congr_fun (hf.2.1 _ _
          (.inr ⟨_, _, hy, J.source.row_arc j, J.target.row_arc j'⟩)).1 v⟩
  · rcases eq_none_or_exists_mem_symm hσ ((J.crossings_eq_none_iff _).2 ⟨x, rfl⟩) with
      h₀ | ⟨y, hy, hy'⟩
    · exact .inl ((I₀.crossings_eq_none_iff _).1 h₀)
    · obtain ⟨x', rfl⟩ := (J.crossings_symm_eq_none_iff y).1 hy'
      exact .inr ⟨x', _, fun v => LinearMap.congr_fun (hf.2.2 _ _ hy).1 v⟩

end Canon.LinkHomology.KhovanovRozansky.InnerTangle

end
