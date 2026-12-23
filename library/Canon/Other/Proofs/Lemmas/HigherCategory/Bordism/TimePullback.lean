import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedFraming
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily

/-!
# Families of bordisms pulled back along changes of time

A family of bordisms is pulled back along a change of all times, smooth in the times and
continuous in the parameter, which is transverse to it. The result is a family for every grid whose
box goes into the old one and over whose intervals it is submersive; its tangent spaces are the
preimages of the old ones.

## Main definitions

* `Canon.Bordism.timePullback`: the points whose times are carried into the family.
* `Canon.Bordism.IsTimeChange`: changes of time along which a family can be pulled back.
* `Canon.Bordism.BordismFamily.timePullback`: a labelled family pulled back.
-/

open CategoryTheory Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {n m m' l : ℕ} {k k' k₁ k₁' : Fin n → ℕ}
  {f : (Fin n → ℝ) × TopologicalSimplex l → Fin n → ℝ} {I : IntervalGrid k l}
  {J : IntervalGrid k' l} {M : Set (Point n l)}

/-- A point with its times changed. -/
def timePoint (f : (Fin n → ℝ) × TopologicalSimplex l → Fin n → ℝ) (p : Point n l) : Point n l :=
  ((p.1.1, f (timeParam p)), p.2)

/-- The points over the box of a grid which a change of time carries into a family. -/
def timePullback (f : (Fin n → ℝ) × TopologicalSimplex l → Fin n → ℝ) (J : IntervalGrid k' l)
    (M : Set (Point n l)) : Set (Point n l) :=
  {p | timeParam p ∈ J.box ∧ timePoint f p ∈ M}

/-- The vectors which the derivative of a change of time carries into the tangent space of a
family. -/
noncomputable def pullTangent (f : (Fin n → ℝ) × TopologicalSimplex l → Fin n → ℝ)
    (M : Set (Point n l)) (p : Point n l) : Submodule ℝ (Ambient n) :=
  (verticalTangent M (timePoint f p)).comap
    (LinearMap.id.prodMap (fibreDeriv f (timeParam p)).toLinearMap)

/-- A change of time along which the family `M` can be pulled back to the grid `J`: it carries the
box into that of `I`, is transverse to the family, and the tangent spaces which it gives surject
onto the times over the intervals. -/
structure IsTimeChange (f : (Fin n → ℝ) × TopologicalSimplex l → Fin n → ℝ) (I : IntervalGrid k l)
    (J : IntervalGrid k' l) (M : Set (Point n l)) : Prop where
  /-- It is smooth in the times, continuously in the parameter. -/
  smooth : IsSmoothAlongFibres f univ
  /-- It carries the box into the old one. -/
  mapsTo : MapsTo (fun x ↦ (f x, x.2)) J.box I.box
  /-- It is transverse to the family. -/
  transverse : ∀ p ∈ timePullback f J M, ∀ w : Fin n → ℝ,
    ∃ a ∈ verticalTangent M (timePoint f p), ∃ v, a.2 + fibreDeriv f (timeParam p) v = w
  /-- Over the intervals the new tangent spaces surject onto the later times. -/
  submersive : ∀ p ∈ timePullback f J M, ∀ i j, p.1.2 i ∈ Icc ((J i).lo j p.2) ((J i).hi j p.2) →
    SurjectsOntoTimesFrom (pullTangent f M p) i

/-- Changing the times of a point is continuous. -/
theorem continuous_timePoint (hf : IsSmoothAlongFibres f univ) : Continuous (timePoint f) :=
  ((continuous_fst.comp continuous_fst).prodMk
    ((continuousOn_univ.1 hf.continuousOn).comp continuous_timeParam)).prodMk continuous_snd

/-- The pullback in finitely many coordinates, with its tangent spaces. -/
theorem IsBordismFamily.exists_chart_timePullback (hM : IsBordismFamily I M)
    (h : IsTimeChange f I J M) :
    ∃ N : ℕ, (∀ p ∈ timePullback f J M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold n (inclPoint N ⁻¹' timePullback f J M) ∧
      ∀ p ∈ timePullback f J M, verticalTangent (timePullback f J M) p = pullTangent f M p := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  have hN' : ∀ p ∈ timePullback f J M, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦
    hN (timePoint f p) hp.2
  let Ψ : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l → (Fin N → ℝ) × (Fin n → ℝ) :=
    fun q ↦ (q.1.1, f (q.1.2, q.2))
  let V : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :=
    inclPoint N ⁻¹' (timeParam ⁻¹' J.box)
  have hV : IsOpen V :=
    (J.isOpen_box.preimage continuous_timeParam).preimage (continuous_inclPoint N)
  have hΨ : IsSmoothAlongFibres Ψ V :=
    IsSmoothAlongFibres.prodMk (IsSmoothAlongFibres.of_contDiff (g := Prod.fst) contDiff_fst)
      ((h.smooth.comp_right isOpen_univ (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))).mono
        fun _ _ ↦ mem_univ _)
  have hdΨ : ∀ q, fibreDeriv Ψ q = (ContinuousLinearMap.fst ℝ _ _).prod
      ((fibreDeriv f (q.1.2, q.2)).comp (ContinuousLinearMap.snd ℝ _ _)) := fun q ↦
    (hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := fun t ↦ f (t, q.2)) q.1
      (h.smooth.hasFDerivAt (q := (q.1.2, q.2)) (mem_univ _)) hasFDerivAt_snd)).fderiv
  have hpt : ∀ q, timePoint f (inclPoint N q) = inclPoint N (Ψ q, q.2) := fun q ↦ rfl
  obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := n) continuous_id hV hΨ rfl
    fun q hqV hqM ↦ by
      refine eq_top_iff.2 fun w _ ↦ ?_
      obtain ⟨a, ha, v, hav⟩ := h.transverse (inclPoint N q) ⟨hqV, (hpt q).symm ▸ hqM⟩ w.2
      rw [hpt, verticalTangent_inclPoint hN] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      refine Submodule.mem_sup.2 ⟨_, ⟨(w.1 - a'.1, v), rfl⟩, a', ha', ?_⟩
      rw [ContinuousLinearMap.coe_coe, hdΨ]
      refine Prod.ext (sub_add_cancel _ _) ?_
      rw [← hav]
      exact add_comm _ _
  have hset : inclPoint N ⁻¹' timePullback f J M =
      V ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' (inclPoint N ⁻¹' M) := rfl
  refine ⟨N, hN', hset ▸ hsub, fun p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN' p hp)
  rw [verticalTangent_inclPoint hN', pullTangent, hpt, verticalTangent_inclPoint hN]
  refine (congrArg _ (htan q hp)).trans (Submodule.ext fun e ↦ ⟨?_, fun he ↦ ?_⟩)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fibreDeriv Ψ q v, hv, ?_⟩
    rw [hdΨ]
    exact Prod.ext (funext fun j ↦ by by_cases hj : j < N <;> simp [inclLinear, hj]) rfl
  · obtain ⟨a', ha', hea⟩ := he
    have hd : fibreDeriv Ψ q (a'.1, e.2) = a' := by
      rw [hdΨ]
      exact Prod.ext rfl (congrArg Prod.snd hea).symm
    refine ⟨(a'.1, e.2), show fibreDeriv Ψ q (a'.1, e.2) ∈ _ from hd.symm ▸ ha', ?_⟩
    exact Prod.ext (Eq.trans (b := ((inclLinear n N).toLinearMap a').1)
      (funext fun j ↦ by by_cases hj : j < N <;> simp [inclLinear, hj])
      (congrArg Prod.fst hea :)) rfl

/-- The tangent spaces of a pullback. -/
theorem IsBordismFamily.verticalTangent_timePullback (hM : IsBordismFamily I M)
    (h : IsTimeChange f I J M) {p : Point n l} (hp : p ∈ timePullback f J M) :
    verticalTangent (Bordism.timePullback f J M) p = pullTangent f M p :=
  let ⟨_, _, _, htan⟩ := hM.exists_chart_timePullback h
  htan p hp

/-- The pullback of a family of bordisms is a family of bordisms. -/
theorem IsBordismFamily.timePullback (hM : IsBordismFamily I M) (h : IsTimeChange f I J M) :
    IsBordismFamily J (Bordism.timePullback f J M) := by
  obtain ⟨N, hN, hfam, htan⟩ := hM.exists_chart_timePullback h
  have hclosed : ∀ p ∈ closure (Bordism.timePullback f J M), timeParam p ∈ J.box →
      p ∈ Bordism.timePullback f J M := fun p hp hb ↦ by
    have : timePoint f p ∈ closure M :=
      map_mem_closure (continuous_timePoint h.smooth) hp fun q hq ↦ hq.2
    exact ⟨hb, hM.isClosed _ this (h.mapsTo hb)⟩
  have hbdd : Bornology.IsBounded ((fun p : Point n l ↦ p.1.1) '' Bordism.timePullback f J M) :=
    hM.bounded.subset <| by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hp.2, rfl⟩
  exact
    { mem_box := fun p hp ↦ hp.1
      exists_chart := ⟨N, hN, hfam⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := fun p hp i j hij ↦ htan p hp ▸ h.submersive p hp i j hij }

namespace BordismFamily

variable {a b : SimplexCategory}

/-- The tangent spaces of a part are those of the union of the parts. -/
theorem verticalTangent_part (σ : BordismFamily n m k a.len) {β : Fin m} {p : Point n a.len}
    (hp : p ∈ σ.part β) : verticalTangent (σ.part β) p = verticalTangent σ.total p := by
  obtain ⟨hd, hfin⟩ := σ.isBordismFamily_total.finrank_verticalTangent (mem_iUnion.2 ⟨β, hp⟩)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_mono (tangentConeAt_mono fun e he ↦ mem_iUnion.2 ⟨β, he⟩))
    (((σ.isBordismFamily β).finrank_verticalTangent hp).1.trans hd.symm)

variable {f : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ} {J : IntervalGrid k' a.len}

/-- A change of time for the union of the parts is one for each part. -/
theorem isTimeChange_part {σ : BordismFamily n m k a.len}
    (h : IsTimeChange f σ.intervals J σ.total) (β : Fin m) :
    IsTimeChange f σ.intervals J (σ.part β) where
  smooth := h.smooth
  mapsTo := h.mapsTo
  transverse p hp := σ.verticalTangent_part hp.2 ▸ h.transverse p ⟨hp.1, mem_iUnion.2 ⟨β, hp.2⟩⟩
  submersive p hp := by
    rw [pullTangent, σ.verticalTangent_part hp.2]
    exact h.submersive p ⟨hp.1, mem_iUnion.2 ⟨β, hp.2⟩⟩

/-- A labelled family pulled back along a change of time. -/
noncomputable def timePullback (σ : BordismFamily n m k a.len)
    (f : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ) (J : IntervalGrid k' a.len)
    (h : IsTimeChange f σ.intervals J σ.total) : BordismFamily n m k' a.len where
  intervals := J
  part β := Bordism.timePullback f J (σ.part β)
  isBordismFamily β := (σ.isBordismFamily β).timePullback (isTimeChange_part h β)
  disjoint _ _ hne :=
    Set.disjoint_left.2 fun _ hp hq ↦ Set.disjoint_left.1 (σ.disjoint hne) hp.2 hq.2

/-- The union of the parts of a pullback is the pullback of the union. -/
theorem total_timePullback (σ : BordismFamily n m k a.len)
    (h : IsTimeChange f σ.intervals J σ.total) :
    (σ.timePullback f J h).total = Bordism.timePullback f J σ.total := by
  ext p
  simp only [total, timePullback, Bordism.timePullback, mem_iUnion, mem_ofPred_eq]
  exact exists_and_left

/-- A pullback along the identity change of time is the family itself. -/
theorem timePullback_eq_self (σ : BordismFamily n m k a.len) {J : IntervalGrid k a.len}
    (h : IsTimeChange f σ.intervals J σ.total) (hJ : J = σ.intervals) (hf : ∀ x, f x = x.1) :
    σ.timePullback f J h = σ := by
  subst hJ
  refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  have hp : timePoint f p = p := by simp [timePoint, hf, timeParam]
  exact ⟨fun hq ↦ hp ▸ hq.2, fun hq ↦ ⟨(σ.isBordismFamily β).mem_box p hq, hp.symm ▸ hq⟩⟩

/-- Pulling back commutes with reindexing, by changes of time alike over corresponding
parameters. -/
theorem timePullback_reindex (σ : BordismFamily n m k b.len)
    {f : (Fin n → ℝ) × TopologicalSimplex b.len → Fin n → ℝ} {J : IntervalGrid k' b.len}
    (h : IsTimeChange f σ.intervals J σ.total) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1)) (g' : ∀ i, Fin (k₁' i + 1) →o Fin (k' i + 1))
    (u : a ⟶ b) {f' : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ}
    {J' : IntervalGrid k₁' a.len}
    (h' : IsTimeChange f' (σ.reindex φ g u).intervals J' (σ.reindex φ g u).total)
    (hJ : J' = J.reindex g' u) (hf : ∀ t s, f' (t, s) = f (t, TopologicalSimplex.map u s)) :
    (σ.reindex φ g u).timePullback f' J' h' = (σ.timePullback f J h).reindex φ g' u := by
  subst hJ
  refine BordismFamily.ext rfl (funext fun β' ↦ Set.ext fun p ↦ ?_)
  have hp : ((timePoint f' p).1, TopologicalSimplex.map u (timePoint f' p).2) =
      timePoint f (p.1, TopologicalSimplex.map u p.2) := by simp [timePoint, hf, timeParam]
  constructor
  · rintro ⟨hb, -, β, hβ, hM⟩
    exact ⟨hb, β, hβ, J.mapsTo_box_reindex g' u (x := timeParam p) hb, hp ▸ hM⟩
  · rintro ⟨hb, β, hβ, -, hM⟩
    exact ⟨hb, h'.mapsTo hb, β, hβ, hp.symm ▸ hM⟩

end BordismFamily

end Canon.Bordism
