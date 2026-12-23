import Canon.Lemmas.SharedLemmasB.ClusterIntertwiner

/-!
# The operator of a cluster transformation in the two realisations of Fock and Goncharov

The operators of the mutations and of the relabellings, carried to the second realisation by
`SharedLemmasB.realisation`, are those of the letters of `Cluster.FeedStep`. So the operators of a
cluster transformation agree.

## Main results

* `SharedLemmasB.feedWord`: a cluster transformation as a word of mutations and feed isomorphisms.
* `SharedLemmasB.quantumIntertwiner_realisation`: the operators of a cluster transformation agree.
-/

noncomputable section

namespace SharedLemmasB

open CategoryTheory MeasureTheory Schrodinger ClusterAlgebra

attribute [local instance] FintypeCat.fintype

variable {I : FintypeCat.{0}}

/-- A feed with its index set. -/
def indexedFeed (i : Feed I) : Cluster.IndexedFeed.{0} :=
  ⟨I, rationalFeed i⟩

variable [DecidableEq I]

/-- The mutation of a feed, in the form of the letters. -/
theorem isMutation_mutate (i : Feed I) (k : I) :
    (rationalFeed i).IsMutation (rationalFeed (i.mutate k)) k (Equiv.refl I) := by
  refine ⟨fun a => rfl, fun a b h => if_pos h, fun a b ha hb h => ?_, fun a b ha hb h => ?_⟩
  · refine (if_neg (not_or.2 ⟨ha, hb⟩)).trans ?_
    change i.ε a k * i.ε k b ≤ 0 at h
    rcases mul_nonpos_iff.1 h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy, rationalFeed]
  · refine (if_neg (not_or.2 ⟨ha, hb⟩)).trans ?_
    change 0 < i.ε a k * i.ε k b at h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      simp [hx.le, hy.le, abs_of_pos, abs_of_neg, hx, rationalFeed, sub_eq_add_neg]

omit [DecidableEq I] in
/-- The relabelling of a feed, in the form of the letters. -/
theorem isIsomorphism_relabel (i : Feed I) (σ : Equiv.Perm I) :
    (rationalFeed i).IsIsomorphism (rationalFeed (i.relabel σ)) σ :=
  ⟨fun a b => by simp [rationalFeed, Feed.relabel], fun a => by simp [rationalFeed, Feed.relabel]⟩

/-- An elementary cluster transformation as a letter. -/
def feedLetter : {i j : Feed I} → i.ClusterStep j → Cluster.FeedStep (indexedFeed i) (indexedFeed j)
  | _, _, .mutate i k => Sum.inr ⟨(k, Equiv.refl I), isMutation_mutate i k⟩
  | _, _, .relabel i σ => Sum.inl ⟨σ, isIsomorphism_relabel i σ⟩

/-- A cluster transformation as a word of letters. -/
def feedWord {i : Feed I} :
    {j : Feed I} → i.ClusterTransformation j → Quiver.Path (indexedFeed i) (indexedFeed j)
  | _, .nil => .nil
  | _, .cons c e => .cons (feedWord c) (feedLetter (I := I) e)

omit [DecidableEq I] in
/-- The operator of a relabelling in the two realisations. -/
theorem relabelling_realisation (i : Feed I) (ħ : ℝ) (σ : Equiv.Perm I) (h : L2 I) :
    Cluster.relabelling σ (realisation (i.relabel σ) ħ h) =
      realisation i ħ (Cluster.relabelling σ h) := by
  have hσ := (volume_preserving_arrowCongr' σ (.refl ℝ) (.id volume)).quasiMeasurePreserving
  have hq (a : I → ℝ) : gaugeForm (i.relabel σ) (fun j => a (σ.symm j)) = gaugeForm i a :=
    (σ.symm.sum_comp fun p => ∑ r, (i.d p : ℝ) * |(i.ε p (σ.symm r) : ℝ)| * a p *
      a (σ.symm r)).trans (Finset.sum_congr rfl fun p _ =>
        σ.symm.sum_comp fun r => (i.d p : ℝ) * |(i.ε p r : ℝ)| * a p * a r)
  refine Lp.ext ?_
  filter_upwards [Cluster.coeFn_relabelling σ (realisation (i.relabel σ) ħ h),
    hσ.ae_eq_comp (coeFn_realisation (i.relabel σ) ħ (h := h) .rfl),
    coeFn_realisation i ħ (Cluster.coeFn_relabelling σ h)] with a h1 h2 h3
  rw [h1, h3]
  exact h2.trans (congrArg (fun r : ℝ => (Circle.exp ((2 * Real.pi * ħ)⁻¹ * r) : ℂ) * _) (hq a))

/-- The operator of an elementary cluster transformation in the two realisations. -/
theorem feedStepIntertwiner_realisation {ħ : ℝ} (hħ : ħ ≠ 0) {i j : Feed I} (e : i.ClusterStep j)
    (h : L2 I) :
    Cluster.FeedStep.intertwiner ħ (feedLetter e) (realisation j ħ h) =
      realisation i ħ (Feed.ClusterStep.intertwiner ħ Complex.fockGoncharovDilog e h) := by
  cases e with
  | mutate k =>
    have hD : Cluster.FeedStep.intertwiner ħ (feedLetter (.mutate i k)) =
        (rationalFeed i).mutationIntertwiner ħ k (Equiv.refl I) :=
      congrArg (fun D : DecidableEq I => @Cluster.RationalFeed.mutationIntertwiner I _ D I _
        (rationalFeed i) ħ k (Equiv.refl I)) (Subsingleton.elim _ _)
    rw [hD]
    exact mutationIntertwiner_realisation i hħ k h
  | relabel σ => exact relabelling_realisation i ħ σ h

/-- The operator of a cluster transformation in the two realisations. -/
theorem quantumIntertwiner_realisation {ħ : ℝ} (hħ : ħ ≠ 0) {i : Feed I} :
    ∀ {j : Feed I} (c : i.ClusterTransformation j) (h : L2 I),
      Cluster.quantumIntertwiner ħ (feedWord c) (realisation j ħ h) =
        realisation i ħ (c.faddeevIntertwiner ħ h)
  | _, .nil, h => rfl
  | _, .cons c e, h => by
    refine Eq.trans (congrArg (Cluster.quantumIntertwiner ħ (feedWord c))
      (feedStepIntertwiner_realisation hħ e h)) ?_
    exact quantumIntertwiner_realisation hħ c _

end SharedLemmasB
