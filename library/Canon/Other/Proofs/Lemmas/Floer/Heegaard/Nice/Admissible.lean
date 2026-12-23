import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.BasedComponent
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiscRegion
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.PeriodicWeight

/-!
# A nice diagram is admissible

In a nice system a region without base point is an open disc with two or four corners, so its
darts are one face with at most four darts, on which the two edge involutions commute. A base
point in each part off alpha and in each part off beta then leaves no non-zero periodic domain
without negative coefficients. Only one base point per part is asked for, not exactly one.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.isAdmissible_of_isNice`: the statement for curve systems;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.isAdmissible_of_isNice`: for diagrams.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard

/-- Two fixed-point-free involutions which change a parity commute on a set of at most four
elements closed under them. -/
theorem comp_comm_of_card_le_four {D : Type*} [DecidableEq D] {s t : D → D} (par : D → Bool)
    (hs : Involutive s) (ht : Involutive t) (hps : ∀ d, par (s d) = !par d)
    (hpt : ∀ d, par (t d) = !par d) {X : Finset D} (hX : X.card ≤ 4)
    (hsX : ∀ d ∈ X, s d ∈ X) (htX : ∀ d ∈ X, t d ∈ X) {d : D} (hd : d ∈ X) :
    s (t d) = t (s d) := by
  by_contra hne
  have hab : s (t d) ≠ d := fun h => hne (by
    have h' : t d = s d := by rw [← hs (t d), h]
    rw [h, ← h', ht d])
  have hba : t (s d) ≠ d := fun h => hne (by
    have h' : s d = t d := by rw [← ht (s d), h]
    rw [h, ← h', hs d])
  have hst : s d ≠ t d := fun h => hab (by rw [← h, hs d])
  have hodd : ∀ x y : D, par x ≠ par y → x ≠ y := fun x y h e => h (e ▸ rfl)
  have h5 : ({d, s (t d), t (s d), s d, t d} : Finset D).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact hst
    · exact ⟨hodd _ _ (by simp [hps, hpt]), hodd _ _ (by simp [hps, hpt])⟩
    · exact ⟨hne, hodd _ _ (by simp [hps, hpt]), hodd _ _ (by simp [hps, hpt])⟩
    · exact ⟨hab.symm, hba.symm, hodd _ _ (by simp [hps]), hodd _ _ (by simp [hpt])⟩
  have hsub : ({d, s (t d), t (s d), s d, t d} : Finset D) ⊆ X := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hd, hsX _ (htX _ hd), htX _ (hsX _ hd), hsX _ hd, htX _ hd⟩
  have := Finset.card_le_card hsub
  omega

namespace CurveSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S}

namespace CurveFrame

variable (F : H.CurveFrame o)

omit [T2Space S] [CompactSpace S] in
/-- A region with `2 n` corners is the region of `2 n` darts. -/
theorem card_dartRegion_eq [Fintype H.crossings] [DecidableEq H.Region] {n : ℕ} {R : H.Region}
    (hR : H.IsPolygonRegion o n R) :
    (Finset.univ.filter fun d => dartRegion F.isTransverse d = R).card = 2 * n := by
  have h : ((Finset.univ.filter fun d => dartRegion F.isTransverse d = R).card : ℤ) = 2 * n := by
    rw [← hR.2.2, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Finset.card_filter,
      Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cornerSum_regionChain F.isTransverse, Finset.card_filter]
    push_cast
    rfl
  exact_mod_cast h

/-- If the regions without base point are discs, every part off one family holds a based dart: a
set of darts closed along edges and across the other family has one whose region holds a base
point. -/
theorem exists_based_dart [Finite H.Region] (a : Bool) (hdense : closure H.complement = univ)
    (hdisc : ∀ R : H.Region, (∀ i, H.base i ∉ H.regionSet R) →
      Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hw : ∀ i, H.base i ∈ H.complement)
    (hbase : ∀ z ∉ H.circleUnion a, ∃ i, H.base i ∈ connectedComponentIn (H.circleUnion a)ᶜ z)
    (T : Set H.Dart) (hT : T.Nonempty) (hstep : ∀ b, ∀ d ∈ T, F.edgeStep b d ∈ T)
    (hflip : ∀ d ∈ T, H.flipDart (!a) d ∈ T) :
    ∃ d ∈ T, ∃ i, H.base i ∈ H.regionSet (dartRegion F.isTransverse d) := by
  by_contra! hcon
  obtain ⟨R, ⟨d, hd, rfl⟩, i, hi⟩ := exists_base_mem_of_closed hdense
    (A := H.circleUnion a) (fun z hz => ((mem_complement_iff a).1 hz).1) hw hbase
    (dartRegion F.isTransverse '' T) (hT.image _) (by
      rintro _ ⟨d, hd, rfl⟩ R' ⟨y, ⟨hy, hy'⟩, hya⟩
      by_cases hyc : y ∈ H.complement
      · exact ⟨d, hd, eq_of_mem_regionSet (F.mem_regionSet_of_mem_closure hyc hy)
          (F.mem_regionSet_of_mem_closure hyc hy')⟩
      obtain ⟨i, u, rfl⟩ := F.exists_core_eq (a := !a)
        (by
          obtain ⟨b, hb⟩ := exists_circleUnion_of_notMem_complement hyc
          cases a <;> cases b <;> first | exact hb | exact absurd hb hya)
      have hu : u ∉ F.times (!a) i := fun h => hya ((mem_crossings_iff a).1 h).1
      obtain ⟨v, hv⟩ := F.exists_sideMem_of_mem_closure hu hy
      obtain ⟨v', hv'⟩ := F.exists_sideMem_of_mem_closure hu hy'
      obtain ⟨d', hd', hface⟩ := F.exists_sameFace_onEdge (hdisc _ (hcon d hd)) hu hv
      have hd'T : d' ∈ T := (hface.mem_iff hstep).1 hd
      by_cases hvv : v' = v
      · exact ⟨d, hd, F.sideMem_unique hv (hvv ▸ hv')⟩
      · obtain rfl : v' = !v := by cases v <;> cases v' <;> simp_all
        exact ⟨_, hflip d' hd'T, F.sideMem_unique hd'.flip_side.dartRegion hv'⟩)
  exact hcon d hd i hi

end CurveFrame

/-- A nice transverse system of disjoint smooth circles on a closed surface, with a base point in
each component off the alpha circles and in each component off the beta circles, is admissible. -/
theorem isAdmissible_of_isNice (hT : H.IsTransverse o)
    (hA : ∀ i, ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = H.alpha i)
    (hB : ∀ i, ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = H.beta i)
    (hAd : Pairwise (Disjoint on H.alpha)) (hBd : Pairwise (Disjoint on H.beta))
    (hw : ∀ i, H.base i ∈ H.complement)
    (hbaseA : ∀ z ∉ H.alphaUnion, ∃ i, H.base i ∈ connectedComponentIn H.alphaUnionᶜ z)
    (hbaseB : ∀ z ∉ H.betaUnion, ∃ i, H.base i ∈ connectedComponentIn H.betaUnionᶜ z)
    (hn : H.IsNice o) : H.IsAdmissible o := by
  classical
  obtain ⟨F⟩ := exists_frame hT hA hB hAd hBd
  have slice : ∀ c : Fin m → Set S,
      (∀ i, ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = c i) →
      ∀ i, IsSliceCircle (c i) := fun c hc i => by
    obtain ⟨f, hf, hr⟩ := hc i
    exact hr ▸ isSliceCircle_range hf
  have := finite_region (slice _ hA) (slice _ hB) hT hAd hBd
  have := F.finite_crossings.fintype
  have hdense : closure H.complement = univ := closure_complement
    (fun i => (hA i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
    (fun i => (hB i).imp fun _ h => ⟨h.1.isEmbedding, h.2⟩)
  intro φ hφ hpos
  have hdisc := fun (R : H.Region) (hR : ∀ i, H.base i ∉ H.regionSet R) =>
    (hn R hR).elim (fun h => h.1) fun h => h.1
  set based : H.Dart → Prop := fun d => ∃ i, H.base i ∈ H.regionSet (dartRegion F.isTransverse d)
  have hzero : ∀ {R : H.Region}, (∃ i, H.base i ∈ H.regionSet R) → φ R = 0 := by
    rintro R ⟨i, hi⟩
    obtain ⟨h, rfl⟩ := mem_regionSet.1 hi
    simpa [mult, h] using hφ.2 i
  -- on the face of a dart without base point the two edge involutions commute
  have hcomm : ∀ d, ¬based d →
      F.edgeStep true (F.edgeStep false d) = F.edgeStep false (F.edgeStep true d) := by
    intro d hd
    refine comp_comm_of_card_le_four (fun d : H.Dart => decide (d.2.val % 2 = 0))
      (F.involutive_edgeStep true) (F.involutive_edgeStep false) (fun x => ?_) (fun x => ?_)
      (X := Finset.univ.filter fun x => dartRegion F.isTransverse x = dartRegion F.isTransverse d)
      ?_ (fun x hx => by simpa [CurveFrame.dartRegion_edgeStep] using hx)
      (fun x hx => by simpa [CurveFrame.dartRegion_edgeStep] using hx) (by simp)
    · have := CurveFrame.edgeStep_mod_two (F := F) true x
      simp only [← decide_not, decide_eq_decide]
      omega
    · have := CurveFrame.edgeStep_mod_two (F := F) false x
      simp only [← decide_not, decide_eq_decide]
      omega
    · rcases hn _ (not_exists.1 hd) with h | h <;> simp [F.card_dartRegion_eq h]
  have hφ0 := periodicWeight_eq_zero (F.edgeStep true) (F.edgeStep false) (H.flipDart true)
    (H.flipDart false) (fun d => φ (dartRegion F.isTransverse d)) based
    (F.involutive_edgeStep true) (F.involutive_edgeStep false)
    (fun d => Prod.ext rfl (flipSide_flipSide false d.2))
    (CurveFrame.edgeStep_flipDart true) (CurveFrame.edgeStep_flipDart false)
    (fun d => Prod.ext rfl (flipSide_comm d.2))
    (fun d => by rw [CurveFrame.dartRegion_edgeStep])
    (fun d => by rw [CurveFrame.dartRegion_edgeStep])
    (sub_flipDart_eq F.isTransverse hφ.1) (fun d => hpos _) (fun d hd => hzero hd) hcomm
    (fun T hT' h => F.exists_based_dart true hdense hdisc hw hbaseA T hT'
      (fun b d hd => by cases b; exacts [(h d hd).2.1, (h d hd).1]) fun d hd => (h d hd).2.2)
    (fun T hT' h => F.exists_based_dart false hdense hdisc hw hbaseB T hT'
      (fun b d hd => by cases b; exacts [(h d hd).2.1, (h d hd).1]) fun d hd => (h d hd).2.2)
  funext R
  by_cases hR : ∃ i, H.base i ∈ H.regionSet R
  · exact hzero hR
  -- a region without base point has a corner, so it is the region of a dart
  obtain ⟨n, hn0, hp⟩ : ∃ n, 0 < n ∧ H.IsPolygonRegion o n R :=
    (hn R (not_exists.1 hR)).elim (fun h => ⟨1, one_pos, h⟩) fun h => ⟨2, two_pos, h⟩
  have hcard := F.card_dartRegion_eq hp
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (show 0 < _ by rw [hcard]; omega)
  exact (Finset.mem_filter.1 hd).2 ▸ hφ0 d

end CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A nice pointed Heegaard diagram is admissible. -/
theorem PointedHeegaardDiagram.isAdmissible_of_isNice (H : PointedHeegaardDiagram)
    (hn : H.IsNice) : H.IsAdmissible :=
  CurveSystem.isAdmissible_of_isNice H.isTransverse H.alpha_circle H.beta_circle H.alpha_disjoint
    H.beta_disjoint H.base_mem_complement
    (fun z hz => (H.existsUnique_base_alpha z hz).exists)
    (fun z hz => (H.existsUnique_base_beta z hz).exists) hn

end Canon.Floer.Heegaard

end
