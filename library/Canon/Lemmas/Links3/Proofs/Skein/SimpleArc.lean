import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Lemmas.Links3.Proofs.Skein.MarkedLinks
import Canon.Other.Proofs.QuantumGroup.Cluster.MarkedSurface
import Canon.Published3.Skein.SimpleArcLink

/-!
# Simple arcs of a marked surface

A `Canon.MarkedSurface.Link` is a family of curves with heights, and
`Published3.Links.MarkedLink.toLink` makes it an official link, a transverse multicurve with
crossing data. One is a simple arc exactly when the other is.

## Main results

* `isSimpleArc_toLink_iff`: the two notions of a simple arc agree.
-/

open Set Metric Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SimpleArc

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- A link is a simple arc exactly when it has one curve, this is an arc, the multicurve is simple,
and all strands through one point are simultaneous. -/
theorem isSimpleArc_iff (X : MulticurveLink I M) : Published3.IsSimpleArc X ↔
    (∃ x : MarkedCurve I S M, X.curves = {x} ∧ x.loop = false) ∧ IsSimpleMulticurve X.curves ∧
      ∀ p, ∀ a ∈ multicurveStrands X.curves p, ∀ b ∈ multicurveStrands X.curves p,
        X.Over a b := by
  constructor
  · rintro ⟨x, hx, hl, rfl⟩
    exact ⟨⟨x, rfl, hl⟩, hx, fun p a ha b hb => ⟨p, ha, hb⟩⟩
  · rintro ⟨⟨x, hX, hl⟩, hs, hO⟩
    obtain ⟨curves, tr, Over, hm, h2, h3, h4⟩ := X
    dsimp only at hX
    subst hX
    refine ⟨x, hs, hl, ?_⟩
    have : Over = fun a b => ∃ p, a ∈ multicurveStrands {x} p ∧ b ∈ multicurveStrands {x} p := by
      funext a b
      exact propext ⟨hm a b, fun ⟨p, ha, hb⟩ => hO p a ha b hb⟩
    subst this
    rfl

end General

open Canon.MarkedSurface

/-- The model space of the surfaces is a plane. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {S : Canon.MarkedSurface} {D : CurveDiagram S}

/-- An arc of a crossingless diagram is a contractible arc exactly when it is the circle of a disc
without marked points inside. -/
theorem isContractibleArc_iff (hD : D.IsCrossingless) {i : Fin D.numCurves}
    (hi : D.isArc i = true) {c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (hc : c.loop = false) (hcD : EqOn c.toFun (D.curve i) (Icc 0 1)) :
    c.IsContractibleArc ↔ ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = D.component i ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier)).ncard ≤ 0 := by
  have hrange : range c.toFun = D.component i := by
    rw [CurveDiagram.component_eq_image_Icc, ← hcD.image_eq]
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t, rfl⟩
    exact ⟨projIcc 0 1 zero_le_one t, (projIcc 0 1 zero_le_one t).2, (c.2.2.1 hc t).symm⟩
  have h0 : c.toFun 0 = D.curve i 0 := hcD (left_mem_Icc.2 zero_le_one)
  have h1 : c.toFun 1 = D.curve i 1 := hcD (right_mem_Icc.2 zero_le_one)
  have hfin : ∀ f : closedBall (0 : ℂ) 1 → S.carrier,
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ (S.marked : Set S.carrier)).Finite :=
    fun f => S.marked.finite_toSet.inter_of_right _
  constructor
  · rintro ⟨-, -, -, f, hf, hC, hM⟩
    refine ⟨f, hf, hC.trans hrange, ((ncard_eq_zero (hfin f)).2 ?_).le⟩
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hzM⟩
    obtain ⟨w, hw, hwz⟩ : c.toFun 0 ∈ f '' {z | ‖(z : ℂ)‖ = 1} := hC ▸ mem_range_self 0
    have := hf.injective (hwz.trans (hM z hzM).symm)
    exact (this ▸ hz : ‖(w : ℂ)‖ < 1).ne hw
  · rintro ⟨f, hf, hC, hn⟩
    have he := (hD.circle_eq_component i hf hC.le).2 hi
    refine ⟨hc, fun s hs t ht e => hD.injOn_Ico i (Ioo_subset_Ico_self hs) (Ioo_subset_Ico_self ht)
      ?_, by rw [h0, h1, he], f, hf, hC.trans hrange.symm, fun z hz => ?_⟩
    · rwa [← hcD (Ioo_subset_Icc_self hs), ← hcD (Ioo_subset_Icc_self ht)]
    · rw [h0]
      have hzn : ¬‖(z : ℂ)‖ < 1 := fun h => by
        have hem := (ncard_eq_zero (hfin f)).1 (Nat.le_zero.1 hn)
        exact (hem ▸ (⟨⟨z, h, rfl⟩, hz⟩ : f z ∈ f '' {z | ‖(z : ℂ)‖ < 1} ∩
          (S.marked : Set S.carrier)) : f z ∈ (∅ : Set S.carrier))
      have hz1 : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 hzn)
      rcases (CurveDiagram.eq_end_of_mem_component i (hC ▸ ⟨z, hz1, rfl⟩) hz).2 with h | h
      · exact h
      · rw [h, he]

open MarkedLink in
/-- **Simple arcs.** A link of a marked surface is a simple arc exactly when the official link with
the same curves and the same crossing data is one. -/
theorem isSimpleArc_toLink_iff (L : Link S) :
    Published3.IsSimpleArc (toLink L) ↔ L.IsSimpleArc := by
  classical
  rw [isSimpleArc_iff]
  have hcard : (toLink L).curves.card = L.numCurves := List.length_ofFn
  have hmem : ∀ i, toCurve L.toCurveDiagram i ∈ (toLink L).curves := fun i =>
    List.mem_ofFn.2 ⟨i, rfl⟩
  have hparam : ∀ i, L.isArc i = true → EqOn (toCurve L.toCurveDiagram i).toFun (L.curve i)
      (Icc 0 1) := fun i hi t ht => param_of_mem (by rw [hi]; exact ht)
  constructor
  · rintro ⟨⟨x, hX, hx⟩, ⟨-, hsub, hnc⟩, hO⟩
    have harc : ∀ i, L.isArc i = true := fun i => by
      obtain rfl : toCurve L.toCurveDiagram i = x := Multiset.mem_singleton.1 (hX ▸ hmem i)
      simpa [toCurve, MarkedCurve.loop] using hx
    have hD : L.IsCrossingless := fun i j s hs t ht e => by
      have hp := L.isTransverse.notMem_marked hs
      have h1 := hsub _ hp (mem_strands_iff (i := i) (t := s).2
        ⟨by rw [harc i] at hs ⊢; exact Ioo_subset_Icc_self hs, rfl⟩)
        (mem_strands_iff (i := j) (t := t).2
        ⟨by rw [harc j] at ht ⊢; exact Ioo_subset_Icc_self ht, e.symm⟩)
      exact ⟨(member L.toCurveDiagram).injective (congrArg Prod.fst h1), 0, by
        simpa using (congrArg Prod.snd h1).symm⟩
    refine ⟨by rw [← hcard, hX, Multiset.card_singleton], ⟨hD, fun i h => ?_⟩, fun j =>
      ⟨harc j, fun h => ?_⟩⟩
    · refine (hnc _ (hmem i)).2 ((isContractibleArc_iff hD (harc i) ?_ (hparam i (harc i))).2 ?_)
      · simp [toCurve, MarkedCurve.loop, harc i]
      · simpa only [harc i, cond_true] using h
    · have h0 : (member L.toCurveDiagram j, (0 : ℝ)) ∈ multicurveStrands (toLink L).curves
          (L.curve j 0) := mem_strands_iff.2 ⟨by rw [harc j]; exact left_mem_Icc.2 zero_le_one, rfl⟩
      have h1 : (member L.toCurveDiagram j, (1 : ℝ)) ∈ multicurveStrands (toLink L).curves
          (L.curve j 0) :=
        mem_strands_iff.2 ⟨by rw [harc j]; exact right_mem_Icc.2 zero_le_one, h.symm⟩
      have h2 := (hO _ _ h0 _ h1).2
      have h3 := (hO _ _ h1 _ h0).2
      simp only [Equiv.symm_apply_apply] at h2 h3
      exact le_antisymm h3 h2
  · rintro ⟨hn, ⟨hD, hdisc⟩, hj⟩
    obtain ⟨x, hX⟩ := Multiset.card_eq_one.1 (hcard.trans hn)
    have hone : ∀ i j : Fin L.numCurves, i = j := fun i j => Fin.ext (by omega)
    have hsub : ∀ p ∉ (S.marked : Set S.carrier),
        (multicurveStrands (toLink L).curves p).Subsingleton := by
      rintro p hp ⟨a, t⟩ ha ⟨b, u⟩ hb
      obtain ⟨i, rfl⟩ := (member L.toCurveDiagram).surjective a
      obtain ⟨j, rfl⟩ := (member L.toCurveDiagram).surjective b
      obtain ⟨ht, hi⟩ := mem_strands_iff.1 ha
      obtain ⟨hu, hj⟩ := mem_strands_iff.1 hb
      obtain ⟨ht, ht'⟩ := mem_of_notMem_marked ht (hi ▸ hp)
      obtain ⟨hu, hu'⟩ := mem_of_notMem_marked hu (hj ▸ hp)
      obtain ⟨rfl, k, hk⟩ := hD i j t ht u hu (hi.trans hj.symm)
      rw [eq_of_add_int ht' hu' hk]
    have hloop : ∀ c ∈ (toLink L).curves, c.loop = false ∧ ¬c.IsContractibleArc := fun c hc => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      have hl : (toCurve L.toCurveDiagram i).loop = false := by
        simp [toCurve, MarkedCurve.loop, (hj i).1]
      refine ⟨hl, fun h => hdisc i ?_⟩
      simpa only [(hj i).1, cond_true] using
        (isContractibleArc_iff hD (hj i).1 hl (hparam i (hj i).1)).1 h
    refine ⟨⟨x, hX, (hloop x (by simp [hX])).1⟩, ⟨(toLink L).transverse, hsub, fun c hc =>
      ⟨fun h => ?_, (hloop c hc).2⟩⟩, ?_⟩
    · exact absurd h.1 (by simp [(hloop c hc).1])
    · rintro p ⟨a, t⟩ ha ⟨b, u⟩ hb
      by_cases hp : p ∈ (S.marked : Set S.carrier)
      · refine ⟨⟨p, ha, hb⟩, ?_⟩
        obtain ⟨i, rfl⟩ := (member L.toCurveDiagram).surjective a
        obtain ⟨j, rfl⟩ := (member L.toCurveDiagram).surjective b
        obtain rfl := hone i j
        simp only [Equiv.symm_apply_apply]
        obtain ⟨ht, hi⟩ := mem_strands_iff.1 ha
        obtain ⟨hu, hi'⟩ := mem_strands_iff.1 hb
        obtain ⟨-, b, rfl⟩ := (L.isTransverse.mem_marked_iff (mem_paramDomain ht)).1 (hi ▸ hp)
        obtain ⟨-, b', rfl⟩ := (L.isTransverse.mem_marked_iff (mem_paramDomain hu)).1 (hi' ▸ hp)
        have he := hi.trans hi'.symm
        cases b <;> cases b'
        · exact le_rfl
        · exact ((hj i).2 he).ge
        · exact ((hj i).2 he.symm).le
        · exact le_rfl
      · rw [← hsub p hp ha hb]
        exact ((toLink L).over_total p _ ha _ ha).elim id id

end Published3.Links.SimpleArc
