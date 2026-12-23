/-
Circles dual to a system of attaching circles, one of which is given.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualSystem

/-!
# Dual circles with one given

A circle that crosses one circle of a system once and misses the others is one of a family of
disjoint circles dual to the system: the complement of the system and of this circle is connected,
so there are dual circles of the others in it, and a small translate of these misses any finite set.

## Main results

* `RefinedNotions.OpenBookClass.exists_translate_off`: translates off a finite set.
* `RefinedNotions.OpenBookClass.isPreconnected_compl_union`: the complement.
* `RefinedNotions.OpenBookClass.exists_dualCircles`: the dual circles.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter MeasureTheory HeegaardFloer Manifold3 FloerAnalysis
open FloerTheory.GradingAgreement
open FloerTheory.AbsoluteGrading (crossingSign_ne_zero_iff)

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **Translates off a finite set**: disjoint circles off a closed set have small translates which
also miss a given finite set, and which meet given circles, transverse to them, as often as they do,
if that is never or once. -/
theorem exists_translate_off {ι κ : Type*} [Finite ι] [Finite κ] {c : ι → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {K : Set S} (hK : IsClosed K)
    (hcK : ∀ i, Disjoint (range (c i)) K) {P : Set S} (hP : P.Finite) {b : κ → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j))
    (hcb : ∀ i j s t, b j s = c i t → crossingSign (b j) (c i) s t ≠ 0) :
    ∃ c' : ι → Circle → S, (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i)) ∧
      (Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) ∧
      (∀ i, Disjoint (range (c' i)) (K ∪ P)) ∧
      (∀ i j s t, b j s = c' i t → crossingSign (b j) (c' i) s t ≠ 0) ∧
      (∀ i j, Disjoint (range (b j)) (range (c i)) → Disjoint (range (b j)) (range (c' i))) ∧
      ∀ i j, (∃ p, range (b j) ∩ range (c i) = {p}) → ∃ p, range (b j) ∩ range (c' i) = {p} := by
  have := SmoothEmbedding.isManifold_real S
  have hs := fun i => (hc i).comp_circleExp (n := ∞) (by simp)
  have hbs := fun j => (hb j).comp_circleExp (n := ∞) (by simp)
  have hr (i) : range (c i ∘ Circle.exp) = range (c i) := Circle.exp_surjective.range_comp (c i)
  obtain ⟨G, hG, hG0, hGK, hGsame⟩ := Isotopy.exists_isBand (γ := fun i => c i ∘ Circle.exp)
    (fun i => (hs i).1) (fun i => (hs i).2.1)
    (fun i s h => (hs i).2.2.1 s (ContinuousLinearMap.ext_ring h)) (fun i => (hs i).2.2.2)
    (fun i j hij => show Disjoint (range (c i ∘ _)) (range (c j ∘ _)) by
      rw [hr, hr]; exact hcd hij) hK fun i => by rw [hr]; exact hcK i
  have hcore (i) : (fun θ => G i (θ, 0)) = c i ∘ Circle.exp := funext (hG0 i)
  have hrange (i) : range (fun θ => G i (θ, 0)) = range (c i) := by rw [hcore, hr]
  have hvel {a : Circle → S} (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (a ∘ Circle.exp)) (t : ℝ) :
      curveVelocity (fun u : ℝ => a (Circle.exp u)) t = velocity a (Circle.exp t) :=
    RegionIndex.curveVelocity_comp_exp (ha.of_le (by simp)) t
  have harea {a a' : Circle → S} {s t : Circle} :
      crossingSign a a' s t ≠ 0 ↔ signedArea (velocity a s) (velocity a' t) ≠ 0 := by
    rw [crossingSign_ne_zero_iff]
    simp [signedArea, sub_eq_add_neg]
  -- the heights near zero which keep the crossings
  have hdis : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ i j, Disjoint (range (b j)) (range (c i)) →
      Disjoint (range fun θ => G i (θ, σ)) (range (b j)) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h =>
      eventually_disjoint_height (hG i) (isCompact_range (hb j).isEmbedding.continuous)
        (hrange i ▸ h.symm)
  have honce : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ i j, (∃ p, range (b j) ∩ range (c i) = {p}) →
      ∃ p, range (fun θ => G i (θ, σ)) ∩ range (b j) = {p} :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h =>
      eventually_meet_once (hG i) (hb j) (hrange i ▸ h.imp fun p hp => by rw [inter_comm, hp])
        fun θ t e => by
          rw [hcore, hvel (hbs j).1]
          exact hvel (hs i).1 θ ▸ harea.1
            (hcb i j _ _ (e.symm.trans (hG0 i θ)))
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 ((hdis.and honce).and
    (Metric.ball_mem_nhds (0 : ℝ) one_pos))
  obtain ⟨σ, hσU, hσt, hσP⟩ := (Measure.dense_of_ae (μ := (volume : Measure ℝ))
    (p := fun σ => (∀ i j t θ, |(0 : ℝ) + σ| < 1 → b j (Circle.exp t) = G i (θ, 0 + σ) →
      signedArea (curveVelocity (b j ∘ Circle.exp) t)
        (curveVelocity (fun u => G i (u, 0 + σ)) θ) ≠ 0) ∧
      ∀ i θ, |(0 : ℝ) + σ| < 1 → G i (θ, 0 + σ) ∉ P)
    ((eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j =>
      (hG i).ae_transverse_graph_add (g := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
        (hbs j).1).and
      (eventually_countable_forall.2 fun i => (hG i).ae_graph_add_notMem (g := fun _ => (0 : ℝ))
        (fun _ => rfl) hP.countable))).inter_open_nonempty U hUo ⟨0, hU0⟩
  obtain ⟨⟨hσdis, hσonce⟩, hσ1⟩ := hU σ hσU
  rw [dist_zero_right, Real.norm_eq_abs] at hσ1
  simp only [zero_add] at hσt hσP
  -- the translates
  have hper (i) : Periodic (fun θ => G i (θ, σ)) (2 * Real.pi) := fun θ => (hG i).periodic θ σ
  have hrd (i) : range (Manifold.circleDescent fun θ => G i (θ, σ)) = range fun θ => G i (θ, σ) :=
    Manifold.range_circleDescent (hper i)
  have hemb (i) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (Manifold.circleDescent fun θ => G i (θ, σ)) := by
    obtain ⟨h1, h2, h3, h4⟩ := graphCurve_spec (hG i).contMDiff (hG i).periodic
      (hG i).isLocalDiffeomorphAt (hG i).injective (contDiff_const (c := σ)) (fun _ => rfl)
      fun _ => hσ1
    exact Manifold.isSmoothEmbedding_circleDescent (by simp) h1 h2
      (fun θ h0 => h3 θ (by rw [curveVelocity]; exact h0 ▸ rfl)) h4
  refine ⟨fun i => Manifold.circleDescent fun θ => G i (θ, σ), hemb, fun i j hij => ?_, fun i => ?_,
    fun i j s t e => ?_, fun i j h => hrd i ▸ (hσdis i j h).symm, fun i j h => ?_⟩
  · beta_reduce
    rw [hrd, hrd, disjoint_left]
    rintro _ ⟨θ, rfl⟩ ⟨θ', e⟩
    exact hij (hGsame _ _ _ _ hσ1 hσ1 e.symm)
  · rw [hrd, disjoint_left]
    rintro _ ⟨θ, rfl⟩ (h | h)
    exacts [hGK i _ hσ1 h, hσP i θ hσ1 h]
  · obtain ⟨τ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    have h1 := hσt i j τ θ hσ1 (e.trans (Manifold.circleDescent_exp (hper i) θ))
    have h2 := hvel ((hemb i).comp_circleExp (n := ∞) (by simp)).1 θ
    simp only [Manifold.circleDescent_exp (hper i)] at h2
    exact harea.2 (h2 ▸ hvel (hbs j).1 τ ▸ h1)
  · obtain ⟨p, hp⟩ := hσonce i j h
    exact ⟨p, by rw [hrd, inter_comm, hp]⟩

/-- **The complement of a system and a circle dual to one of its circles** is connected. -/
theorem isPreconnected_compl_union {d : ℕ} (hS : _root_.Surface.IsOfType S d 0 0)
    {b : Fin d → Circle → S} {z : S} (hb : IsAttachingFamily b z) {m : Fin d} {μ : Circle → S}
    (hμ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ μ) (hone : ∃ p, range (b m) ∩ range μ = {p})
    (hcr : ∀ s t, b m s = μ t → crossingSign (b m) μ s t ≠ 0)
    (hdis : ∀ j, j ≠ m → Disjoint (range (b j)) (range μ)) :
    IsPreconnected (circleSet b ∪ range μ)ᶜ := by
  have : Nonempty S := ⟨z⟩
  let C : FloerAnalysis.MinusParity.Target := { Surface := S }
  obtain ⟨F, _, _, _, o, e, -⟩ := FloerAnalysis.MinusParity.exists_positive_model C
  have : T2Space F := e.toHomeomorph.symm.t2Space
  have : CompactSpace F := e.toHomeomorph.symm.compactSpace
  have : ConnectedSpace F := (hS.of_homeomorph e.toHomeomorph.symm).connectedSpace
  obtain ⟨x, hx⟩ := exists_vertex e o hS (C := C) hb
  have hinj : Injective e := e.injective
  let μ' := FloerAnalysis.MinusParity.circleCurve (C := C) e hμ
  have hμ' : range μ = e '' μ'.range :=
    (FloerAnalysis.MinusParity.image_range_circleCurve (C := C) e hμ).symm
  have ht : (x.curve m).IsTransverse μ' :=
    (FloerAnalysis.MinusParity.isTransverse_circleCurve (C := C) e (hb.1 m) hμ fun s t h =>
      crossingSign_ne_zero_iff.1 (hcr s t h)).of_range_eq (hinj.image_injective ((hx m).symm.trans
        (FloerAnalysis.MinusParity.image_range_circleCurve (C := C) e (hb.1 m)).symm)) rfl
  have h1 : ((x.curve m).range ∩ μ'.range).ncard = 1 := by
    obtain ⟨p, hp⟩ := hone
    rw [← ncard_image_of_injective _ hinj, image_inter hinj, ← hx, ← hμ', hp, ncard_singleton]
  set W : Set F := univ \ ⋃ i ∈ Finset.univ.erase m, (x.curve i).range
  have hW : IsOpen W := isOpen_univ.sdiff ((Finset.univ.erase m).finite_toSet.isClosed_biUnion
    fun i _ => (x.curve i).isCompact_range.isClosed)
  have hWm : W \ (x.curve m).range = (⋃ i, (x.curve i).range)ᶜ := by
    ext p
    simp only [W, Set.mem_sdiff, mem_univ, true_and, mem_iUnion, mem_compl_iff, not_exists,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h i => by
      rcases eq_or_ne i m with rfl | hi
      exacts [h.2, h.1 i hi], fun h => ⟨fun i _ => h i, h m⟩⟩
  have hsub {r : Set F} (h : ∀ i, i ≠ m → Disjoint r (x.curve i).range) : r ⊆ W :=
    subset_sdiff.2 ⟨subset_univ _, disjoint_iUnion₂_right.2 fun i hi =>
      h i (Finset.ne_of_mem_erase hi)⟩
  have key := Canon.isPreconnected_diff_diff_of_meetsOnce o hW
    (hsub fun i hi => x.isCutSystem.1 hi.symm)
    (hsub fun i hi => ((disjoint_image_iff hinj).1 (hx i ▸ hμ' ▸ hdis i hi)).symm) ht h1
    (hWm ▸ x.isCutSystem.2.isPreconnected)
  convert key.image e e.continuous.continuousOn using 1
  rw [hWm, circleSet, iUnion_congr hx, hμ', ← image_iUnion, ← image_union,
    ← image_compl_eq (f := ⇑e) e.bijective, compl_union]
  rfl

/-- **Dual circles with one given.**  A system of attaching circles has disjoint dual circles off
the basepoint and off finitely many points, that of one circle being a given circle. -/
theorem exists_dualCircles {d : ℕ} (hS : _root_.Surface.IsOfType S d 0 0) {b : Fin d → Circle → S}
    {z : S} (hb : IsAttachingFamily b z) {m : Fin d} {μ : Circle → S}
    (hμ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ μ) (hz : z ∉ range μ)
    (hone : ∃ p, range (b m) ∩ range μ = {p})
    (hcr : ∀ s t, b m s = μ t → crossingSign (b m) μ s t ≠ 0)
    (hdis : ∀ j, j ≠ m → Disjoint (range (b j)) (range μ)) {P : Set S} (hP : P.Finite)
    (hPμ : Disjoint P (range μ)) :
    ∃ ν : Fin d → Circle → S, ν m = μ ∧
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (ν i)) ∧
      Pairwise (onFun Disjoint (range ∘ ν)) ∧ IsDualPair b ν ∧ z ∉ circleSet ν ∧
      Disjoint P (circleSet ν) := by
  have hpre := isPreconnected_compl_union hS hb hμ hone hcr hdis
  have : Nonempty S := ⟨z⟩
  let C : FloerAnalysis.MinusParity.Target := { Surface := S }
  obtain ⟨F, _, _, _, o, e, -⟩ := FloerAnalysis.MinusParity.exists_positive_model C
  have : T2Space F := e.toHomeomorph.symm.t2Space
  have : CompactSpace F := e.toHomeomorph.symm.compactSpace
  have : ConnectedSpace F := (hS.of_homeomorph e.toHomeomorph.symm).connectedSpace
  obtain ⟨x, hx⟩ := exists_vertex e o hS (C := C) hb
  have hinj : Injective e := e.injective
  have hoff {a a' : Circle → S} {δ δ' : Canon.SimpleClosedCurve (𝓡 2) F}
      (h : range a = e '' δ.range) (h' : range a' = e '' δ'.range) :
      Disjoint (range a) (range a') ↔ Disjoint δ.range δ'.range := by
    rw [h, h', disjoint_image_iff hinj]
  let μ' := FloerAnalysis.MinusParity.circleCurve (C := C) e hμ
  have hμ' : range μ = e '' μ'.range :=
    (FloerAnalysis.MinusParity.image_range_circleCurve (C := C) e hμ).symm
  -- the duals of the others in the complement
  set s : Finset (Fin d) := Finset.univ.erase m
  have hs {i : Fin d} : i ∈ s ↔ i ≠ m := by simp [s]
  have hrest : ((univ \ (x.curve m).range) \ μ'.range) \ ⋃ i ∈ s, (x.curve i).range =
      e.symm '' (circleSet b ∪ range μ)ᶜ := by
    rw [circleSet, iUnion_congr hx, hμ', ← image_iUnion, ← image_union,
      ← image_compl_eq (f := ⇑e) e.bijective, image_image]
    ext p
    simp only [Set.mem_sdiff, mem_univ, true_and, mem_iUnion, hs, Diffeomorph.symm_apply_apply,
      image_id', mem_compl_iff, mem_union, not_or, not_exists]
    exact ⟨fun h => ⟨fun i => by
      rcases eq_or_ne i m with rfl | hi
      exacts [h.1.1, h.2 i hi], h.1.2⟩, fun h => ⟨⟨h.1 m, h.2⟩, fun i _ => h.1 i⟩⟩
  obtain ⟨δ, hδU, hδx, hδd, -⟩ := exists_duals o x s (U := (univ \ (x.curve m).range) \ μ'.range)
    ((isOpen_univ.sdiff (x.curve m).isCompact_range.isClosed).sdiff μ'.isCompact_range.isClosed)
    (fun i hi => subset_sdiff.2 ⟨subset_sdiff.2 ⟨subset_univ _, x.isCutSystem.1 (hs.1 hi)⟩,
      (hoff (hx i) hμ').1 (hdis i (hs.1 hi))⟩)
    (hrest ▸ hpre.image e.symm e.symm.continuous.continuousOn)
  choose c hc hcr' using fun i => FloerAnalysis.MOV.exists_circle (δ i)
  have hcδ (i) : range (e ∘ c i) = e '' (δ i).range := by rw [range_comp, hcr']
  have hemb (i) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e ∘ c i) := by
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (e.contMDiff.comp (hc i).contMDiff) (hinj.comp (hc i).isEmbedding.injective) fun u => ?_
    rw [mfderiv_comp u (e.mdifferentiable (by simp) _)
      ((hc i).contMDiff.mdifferentiableAt (by simp))]
    exact ((e.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
      ((hc i).isImmersion.injective_mfderiv (by simp) u)
  have hbc {i j : Fin d} (hi : i ≠ m) (hij : j ≠ i) : Disjoint (range (b j)) (range (e ∘ c i)) := by
    rw [hoff (hx j) (hcδ i)]
    rcases eq_or_ne j m with rfl | hj
    · exact (subset_sdiff.1 (subset_sdiff.1 (hδU i (hs.2 hi))).1).2.symm
    · exact (hδd j (hs.2 hj) i (hs.2 hi) hij).1
  obtain ⟨c', h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_translate_off
    (c := fun i : {i // i ≠ m} => e ∘ c i) (fun i => hemb i)
    (fun i j hij => (hoff (hcδ i) (hcδ j)).2
      (hδd i (hs.2 i.2) j (hs.2 j.2) fun h => hij (Subtype.ext h)).2)
    (isCompact_range hμ.isEmbedding.continuous).isClosed
    (fun i => (hoff (hcδ i) hμ').2 (subset_sdiff.1 (hδU i (hs.2 i.2))).2) (hP.insert z) hb.1
    fun i j s t h => by
      obtain rfl : j = i := by_contra fun hij =>
        disjoint_left.1 (hbc i.2 hij) (mem_range_self s) (h ▸ mem_range_self t)
      exact crossingSign_ne_zero_of_isTransverse (C := C) e (hb.1 _) (hemb _) (hx _) (hcδ _)
        (hδx _ (hs.2 i.2)).1 h
  classical
  let ν (i : Fin d) : Circle → S := if h : i = m then μ else c' ⟨i, h⟩
  have hm : ν m = μ := dif_pos rfl
  have hν {i} (h : i ≠ m) : ν i = c' ⟨i, h⟩ := dif_neg h
  have hoff' {i} (h : i ≠ m) {y : S} (hy : y = z ∨ y ∈ P) : y ∉ range (ν i) := fun h' =>
    disjoint_left.1 (h₃ ⟨i, h⟩) (hν h ▸ h') (.inr hy)
  have hall {y : S} (hy : y = z ∨ y ∈ P) : y ∉ circleSet ν := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases eq_or_ne i m with rfl | him
    · rw [hm] at hi
      rcases hy with rfl | hy
      exacts [hz hi, disjoint_left.1 hPμ hy hi]
    · exact hoff' him hy hi
  refine ⟨ν, hm, fun i => ?_, fun i j hij => ?_,
    ⟨fun i j hij => ?_, fun i => ?_, fun i j u v h => ?_⟩, hall (.inl rfl),
    disjoint_left.2 fun y hy => hall (.inr hy)⟩
  · rcases eq_or_ne i m with rfl | hi
    exacts [hm ▸ hμ, hν hi ▸ h₁ _]
  · show Disjoint (range (ν i)) (range (ν j))
    rcases eq_or_ne i m with rfl | hi
    · rw [hm, hν hij.symm]
      exact ((h₃ _).mono_right subset_union_left).symm
    · rcases eq_or_ne j m with rfl | hj
      · rw [hm, hν hi]
        exact (h₃ _).mono_right subset_union_left
      · rw [hν hi, hν hj]
        exact h₂ fun h => hij (congrArg Subtype.val h)
  · rcases eq_or_ne j m with rfl | hj
    · exact hm ▸ hdis i hij
    · exact hν hj ▸ h₅ _ i (hbc hj hij)
  · rcases eq_or_ne i m with rfl | hi
    · exact hm ▸ hone
    · rw [hν hi]
      refine h₆ _ i ?_
      obtain ⟨p, hp⟩ := ncard_eq_one.1 (hδx i (hs.2 hi)).2
      exact ⟨e p, by rw [hx, hcδ, ← image_inter hinj, hp, image_singleton]⟩
  · rcases eq_or_ne j m with rfl | hj
    · rw [hm] at h ⊢
      obtain rfl : i = j := by_contra fun hij =>
        disjoint_left.1 (hdis i hij) ⟨u, rfl⟩ ⟨v, h.symm⟩
      exact hcr u v h
    · rw [hν hj] at h ⊢
      exact h₄ _ i u v h

end RefinedNotions.OpenBookClass

end
