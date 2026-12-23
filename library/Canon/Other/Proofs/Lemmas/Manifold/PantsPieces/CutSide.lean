import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Pants
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph

/-!
# The side of a curve off a maximal cut system

The curves of a cut system bound no discs. A curve off a maximal cut system cuts its complement,
and a side of it is a round disc with round holes, whose circles go onto curves of the system.

## Main results

* `Canon.IsCutSystem.not_boundsDisc`: a curve of a cut system bounds no disc;
* `Canon.SimpleClosedCurve.exists_isDiscMap_of_subset_disc`: discs inside discs;
* `Canon.CutVertex.exists_sideChart`: the chart of a side of a further curve.
-/

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve of a cut system bounds no disc. -/
theorem IsCutSystem.not_boundsDisc (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {x : Fin n → SimpleClosedCurve (𝓡 2) F} (hx : IsCutSystem x) (i : Fin n) :
    ¬(x i).BoundsDisc := by
  intro hd
  obtain ⟨f, U, hf, he, -⟩ := hd.exists_domain
  set O := (⋃ j ∈ ({i}ᶜ : Set (Fin n)), (x j).range)ᶜ with hO
  have hOo : IsOpen O :=
    ((toFinite _).isClosed_biUnion fun j _ => (x j).isCompact_range.isClosed).isOpen_compl
  have hiO : (x i).range ⊆ O := fun y hy hy' => by
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy'
    exact disjoint_left.1 (hx.1 hj) hyj hy
  obtain ⟨e, he', hcore, heO⟩ := (x i).exists_band_subset o hOo hiO
  have hside : ∀ S : Set ℝ, (0 : ℝ) ∉ S → e '' (univ ×ˢ S) ⊆ (⋃ j, (x j).range)ᶜ :=
    fun S hS y hy hy' => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
      by_cases hji : j = i
      · exact he'.image_prod_subset_compl hcore hS hy (hji ▸ hj)
      · exact heO (image_subset_range _ _ hy) (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  obtain ⟨z, hz, hz0⟩ := he.ge ⟨0, rfl⟩
  have hcl : (x i) 0 ∈ closure (f '' U) :=
    hz0 ▸ hf.subset_closure_image (mem_image_of_mem f (frontier_subset_closure hz))
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff.1 hcl _ he'.isLocalDiffeomorph.isOpen_range
    ⟨(0, 0), hcore 0⟩
  have hyW : y ∈ (⋃ j, (x j).range)ᶜ := by
    rcases IsAnnularBand.range_subset_sides hcore hy with (h | h) | h
    · exact hside _ (self_notMem_Ioi (a := (0 : ℝ))) h
    · exact absurd (he.ge h) (disjoint_left.1 hf.disjoint_edge hyU)
    · exact hside _ (self_notMem_Iio (a := (0 : ℝ))) h
  have hsub : (⋃ j, (x j).range)ᶜ ⊆ f '' U := by
    rw [hf.image_eq_connectedComponentIn hyU]
    exact hx.2.isPreconnected.subset_connectedComponentIn hyW fun w hw hwU =>
      hw (mem_iUnion.2 ⟨i, he.le hwU⟩)
  refine hf.not_both_sides he' ?_ ⟨(hside _ (self_notMem_Ioi (a := (0 : ℝ)))).trans hsub,
    (hside _ (self_notMem_Iio (a := (0 : ℝ)))).trans hsub⟩
  rw [← IsAnnularBand.range_core hcore, he]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A curve inside an embedded disc is the edge of a smaller one inside it. -/
theorem SimpleClosedCurve.exists_isDiscMap_of_subset_disc {γ : SimpleClosedCurve (𝓡 2) F}
    {D : ℂ → F} (hD : IsDiscMap D) (hγ : γ.range ⊆ D '' ball 0 1) :
    ∃ G : ℂ → F, IsDiscMap G ∧ G '' sphere 0 1 = γ.range ∧
      G '' closedBall 0 1 ⊆ D '' ball 0 1 := by
  classical
  have : Nonempty F := ⟨γ 0⟩
  obtain ⟨c, hc, hci, hcr⟩ := γ.exists_circleMap
  let c' : ℂ → F := fun z => if h : ‖z‖ = 1 then c ⟨z, mem_sphere_zero_iff_norm.2 h⟩ else γ 0
  have hmem : ∀ z ∈ sphere (0 : ℂ) 1, ∃ u : Circle, (u : ℂ) = z ∧ c' z = c u := fun z hz =>
    ⟨⟨z, hz⟩, rfl, dif_pos (mem_sphere_zero_iff_norm.1 hz)⟩
  have hr : c' '' sphere 0 1 = γ.range := by
    rw [← hcr]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, -, hu⟩ := hmem z hz
      exact ⟨u, hu.symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, dif_pos (Circle.norm_coe u)⟩
  have hcont : ContinuousOn c' (sphere 0 1) := continuousOn_iff_continuous_domRestrict.2
    (hc.congr fun u => show c u = c' u by
      simp only [c', dif_pos (mem_sphere_zero_iff_norm.1 u.2)]; rfl)
  have hinj : InjOn c' (sphere 0 1) := fun z hz w hw h => by
    obtain ⟨u, rfl, hu⟩ := hmem z hz
    obtain ⟨v, rfl, hv⟩ := hmem w hw
    rw [hci (hu.symm.trans (h.trans hv))]
  obtain ⟨G, hG, hGs, hGD⟩ := hD.exists_isDiscMap_of_mapsTo_ball hcont hinj
    (mapsTo_iff_image_subset.2 (hr.le.trans hγ))
  exact ⟨G, hG, hGs.trans hr, hGD⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve bounding a disc is the edge of the image of a disc map. -/
theorem SimpleClosedCurve.BoundsDisc.exists_isDiscMap {c : SimpleClosedCurve (𝓡 2) F}
    (hc : c.BoundsDisc) : ∃ D : ℂ → F, IsDiscMap D ∧ D '' sphere 0 1 = c.range := by
  obtain ⟨φ, hφ, hφs⟩ := hc
  refine ⟨extend Subtype.val φ fun _ => c 0, ⟨?_, ?_⟩, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2
      (hφ.continuous.congr fun z => (Subtype.val_injective.extend_apply _ _ z).symm)
  · intro a ha b hb h
    refine congrArg Subtype.val (hφ.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) ?_)
    rwa [← Subtype.val_injective.extend_apply φ (fun _ => c 0),
      ← Subtype.val_injective.extend_apply φ (fun _ => c 0) ⟨b, hb⟩]
  · rw [← hφs]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz,
        (Subtype.val_injective.extend_apply φ (fun _ => c 0) _).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz,
        Subtype.val_injective.extend_apply φ (fun _ => c 0) z⟩

variable [CompactSpace F] [ConnectedSpace F]

namespace CutVertex

variable {g : ℕ} (x : CutVertex g F) {c : SimpleClosedCurve (𝓡 2) F}

/-- A side of a curve off a maximal cut system which bounds no disc is a round disc with round
holes about any separated centres, whose inner circles go onto curves of the system and whose
outer one goes onto the curve. -/
theorem exists_sideChart (o : ManifoldOrientation (𝓡 2) F)
    (hc : ∀ i, Disjoint (x.curve i).range c.range) (hcd : ¬c.BoundsDisc) {p : F}
    (hp : p ∈ (⋃ i, (x.curve i).range)ᶜ \ c.range) :
    ∃ (m : ℕ) (idx : Fin m → Fin g), ∀ (q : Fin m → EuclideanSpace ℝ (Fin 2)) (R r : ℝ),
      0 < R → R < r → (∀ i, ball (q i) r ⊆ ball 0 3) →
      Pairwise (Disjoint on fun i => ball (q i) r) →
      ∃ e : EuclideanSpace ℝ (Fin 2) → F,
        (∀ z ∈ holedDisc q R, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e z) ∧
        InjOn e (openHoledDisc q R) ∧
        e '' openHoledDisc q R ⊆
          connectedComponentIn ((⋃ i, (x.curve i).range)ᶜ \ c.range) p ∧
        e '' sphere 0 3 = c.range ∧ InjOn e (sphere 0 3) ∧
        ∀ i, e '' sphere (q i) R = (x.curve (idx i)).range ∧ InjOn e (sphere (q i) R) := by
  classical
  set W := (⋃ i, (x.curve i).range)ᶜ with hW
  have hWc : IsPreconnected W := x.isCutSystem.2.isPreconnected
  have hcW : c.range ⊆ W := fun y hy hy' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
    exact disjoint_left.1 (hc i) hi hy
  let P : SimpleDiagram (𝓡 2) F :=
    { numComponents := g + 1
      component := Fin.snoc x.curve c
      disjoint := fun i j hij => by
        cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp at hij ⊢
        exacts [(hc _).symm, hc _, x.isCutSystem.1 hij]
      not_boundsDisc := fun i => by
        cases i using Fin.lastCases
        · simpa using hcd
        · simpa using IsCutSystem.not_boundsDisc o x.isCutSystem _ }
  have hP : ∀ y, y ∈ P.supportᶜ ↔ y ∈ W \ c.range := fun y => by
    simp [P, SimpleDiagram.support, W, Fin.forall_fin_succ']
  have hPeq : P.supportᶜ = W \ c.range := Set.ext hP
  obtain ⟨b, hb, hbd⟩ := P.exists_bands o
  set l₀ : Fin P.numComponents := Fin.last g with hl₀
  have hl₀c : P.component l₀ = c := Fin.snoc_last (α := fun _ => SimpleClosedCurve (𝓡 2) F) _ _
  have hx₀ : p ∉ P.support := hPeq.ge hp
  obtain ⟨C, -, -⟩ := P.exists_cappedRegion o g.succ_pos hx₀ hb hbd
  set R₀ := connectedComponentIn P.supportᶜ p
  have hR₀W : R₀ ⊆ W \ c.range := (connectedComponentIn_subset _ _).trans hPeq.le
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hPo : IsOpen P.supportᶜ := P.isCompact_support.isClosed.isOpen_compl
  -- every part of the complement reaches the curve
  have hclos : ∀ y ∈ P.supportᶜ,
      (closure (connectedComponentIn P.supportᶜ y) ∩ c.range).Nonempty := fun y hy => by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    set Q := connectedComponentIn P.supportᶜ y with hQ
    have hsub : W ⊆ Q := hWc.subset_left_of_subset_union hPo.connectedComponentIn
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun z hz => or_iff_not_imp_right.2 fun hz' => by
        have hzQ : z ∈ closure Q := not_not.1 hz'
        have hzP : z ∈ P.supportᶜ := hPeq.ge ⟨hz, fun h => hne.le ⟨hzQ, h⟩⟩
        obtain ⟨w, hwz, hwy⟩ := mem_closure_iff.1 hzQ _ hPo.connectedComponentIn
          (mem_connectedComponentIn hzP)
        rw [hQ, connectedComponentIn_eq hwy, ← connectedComponentIn_eq hwz]
        exact mem_connectedComponentIn hzP)
      ⟨y, (hPeq.le hy).1, mem_connectedComponentIn hy⟩
    exact ((connectedComponentIn_subset _ _).trans hPeq.le (hsub (hcW ⟨0, rfl⟩))).2 ⟨0, rfl⟩
  have hcR : c.range ⊆ closure R₀ := by
    obtain ⟨y₀, hy₀, hy₀c⟩ := hclos p hx₀
    rw [← hl₀c] at hy₀c ⊢
    obtain ⟨t, ht⟩ := hy₀c
    obtain ⟨_, ⟨⟨u, w⟩, rfl⟩, hwR⟩ := mem_closure_iff.1 hy₀ _
      (hb l₀).1.isLocalDiffeomorph.isOpen_range ⟨(t, 0), ((hb l₀).2 t).trans ht⟩
    have hw : w ≠ 0 := fun h => connectedComponentIn_subset _ _ hwR
      (mem_iUnion.2 ⟨l₀, u, by rw [← (hb l₀).2, h]⟩)
    rcases hw.lt_or_gt with hw | hw
    · refine ((hb l₀).1.range_core_subset_closure (hb l₀).2 (S := Iio 0) (by simp)).trans
        (closure_mono ?_)
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      rw [show R₀ = P.sideRegion b (l₀, false) from (connectedComponentIn_eq hwR).trans
        (connectedComponentIn_eq (SimpleDiagram.band_mem_sideRegion hb hbd l₀ false
          (q := (u, w)) (by simpa using hw))).symm]
      exact SimpleDiagram.band_mem_sideRegion hb hbd l₀ false (by simpa using hq)
    · refine ((hb l₀).1.range_core_subset_closure (hb l₀).2 (S := Ioi 0) (by simp)).trans
        (closure_mono ?_)
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
      rw [show R₀ = P.sideRegion b (l₀, true) from (connectedComponentIn_eq hwR).trans
        (connectedComponentIn_eq (SimpleDiagram.band_mem_sideRegion hb hbd l₀ true
          (q := (u, w)) (by simpa using hw))).symm]
      exact SimpleDiagram.band_mem_sideRegion hb hbd l₀ true (by simpa using hq)
  have hsep : ∀ δ : SimpleClosedCurve (𝓡 2) F, δ.range ⊆ R₀ →
      ¬ IsPreconnected (R₀ \ δ.range) := by
    intro δ hδ hpre
    have hδW : ∀ i, Disjoint (x.curve i).range δ.range := fun i => disjoint_left.2 fun y hy hy' =>
      (hR₀W (hδ hy')).1 (mem_iUnion.2 ⟨i, hy⟩)
    have hcδ : c.range ⊆ W \ δ.range := fun y hy => ⟨hcW hy, fun h => (hR₀W (hδ h)).2 hy⟩
    have key : ∀ A : Set F, IsPreconnected A → A ⊆ W \ δ.range →
        (closure A ∩ c.range).Nonempty → IsPreconnected (A ∪ c.range) ∧
          A ∪ c.range ⊆ W \ δ.range := fun A hA hAW ⟨p, hpA, hpc⟩ => by
      refine ⟨?_, union_subset hAW hcδ⟩
      rw [show A ∪ c.range = insert p A ∪ c.range by
        rw [insert_union, insert_eq_of_mem (mem_union_right A hpc)]]
      exact IsPreconnected.union p (mem_insert p A) hpc
        (hA.subset_closure (subset_insert p A) (insert_subset hpA subset_closure))
        (isPreconnected_range c.contMDiff_toFun.continuous)
    refine x.maximal δ hδW (isPreconnected_of_forall (c 0) fun y hy => ?_)
    by_cases hyc : y ∈ c.range
    · exact ⟨c.range, hcδ, ⟨0, rfl⟩, hyc,
        isPreconnected_range c.contMDiff_toFun.continuous⟩
    have hyP : y ∈ P.supportᶜ := hPeq.ge ⟨hy.1, hyc⟩
    by_cases hyR : y ∈ R₀
    · obtain ⟨h₁, h₂⟩ := key (R₀ \ δ.range) hpre (fun z hz => ⟨(hR₀W hz.1).1, hz.2⟩)
        ⟨c 0, mem_closure_iff.2 fun O hO hO0 => by
          obtain ⟨z, ⟨hzO, hzδ⟩, hzR⟩ := mem_closure_iff.1 (hcR ⟨0, rfl⟩) _
            (hO.sdiff δ.isCompact_range.isClosed) ⟨hO0, (hcδ ⟨0, rfl⟩).2⟩
          exact ⟨z, hzO, hzR, hzδ⟩, ⟨0, rfl⟩⟩
      exact ⟨_, h₂, .inr ⟨0, rfl⟩, .inl ⟨hyR, hy.2⟩, h₁⟩
    set Q := connectedComponentIn P.supportᶜ y with hQ
    have hQR : Disjoint Q R₀ := disjoint_left.2 fun z hz hz' => hyR (by
      show y ∈ connectedComponentIn P.supportᶜ p
      rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hyP)
    have hQW : Q ⊆ W \ δ.range := fun z hz =>
      ⟨((connectedComponentIn_subset _ _).trans hPeq.le hz).1,
        fun h => disjoint_left.1 hQR hz (hδ h)⟩
    obtain ⟨h₁, h₂⟩ := key Q isPreconnected_connectedComponentIn hQW (hclos y hyP)
    exact ⟨_, h₂, .inr ⟨0, rfl⟩, .inl (mem_connectedComponentIn hyP), h₁⟩
  have hcur : ∀ l, l ≠ l₀ → ∃ i : Fin g, P.component l = x.curve i := fun l hl => by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hl
    exact ⟨i, Fin.snoc_castSucc (α := fun _ => SimpleClosedCurve (𝓡 2) F) _ _ _⟩
  obtain ⟨k, hk⟩ : ∃ k, C.curve k = l₀ := by
    rcases C.closure_subset (hcR ⟨0, rfl⟩) with h | h
    · exact absurd ⟨0, rfl⟩ (hR₀W h).2
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact ⟨k, by_contra fun hne => disjoint_left.1 (P.disjoint hne) hk (hl₀c.symm ▸ ⟨0, rfl⟩)⟩
  have huniq : ∀ l, l ≠ k → C.curve l ≠ l₀ := fun l hl hll => by
    have ho : IsOpen (R₀ ∪ c.range) := by
      rw [← hl₀c, ← hk]
      exact C.isOpen_union_curve hl.symm (hk.trans hll.symm)
    have hsub : W ⊆ R₀ ∪ c.range := by
      refine hWc.subset_left_of_subset_union ho
        (isClosed_closure.union c.isCompact_range.isClosed).isOpen_compl
        (disjoint_compl_right.mono_left (union_subset_union_left _ subset_closure))
        (fun z hz => or_iff_not_imp_right.2 fun hz' => ?_) ⟨c 0, hcW ⟨0, rfl⟩, .inr ⟨0, rfl⟩⟩
      refine (not_not.1 hz').elim (fun h => ?_) Or.inr
      refine (C.closure_subset h).imp_right fun h => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_contra hzc
      exact (hPeq.ge ⟨hz, hzc⟩) (mem_iUnion.2 ⟨_, hj⟩)
    refine x.maximal c hc ?_
    rw [Subset.antisymm (fun z hz => (hsub hz.1).resolve_right hz.2) hR₀W]
    exact isPreconnected_connectedComponentIn
  let E := Fintype.equivFin {l : Fin C.numEnds // l ≠ k}
  let others : Fin (Fintype.card {l : Fin C.numEnds // l ≠ k}) → Fin C.numEnds :=
    fun i => (E.symm i).1
  have hoi : Injective others := Subtype.val_injective.comp E.symm.injective
  have hor : Set.range others = {k}ᶜ := by
    rw [show others = Subtype.val ∘ E.symm from rfl, E.symm.surjective.range_comp,
      Subtype.range_coe_subtype]
    rfl
  choose idx hidx using fun i => hcur (C.curve (others i)) (huniq _ (E.symm i).2)
  refine ⟨_, idx, fun q R r hR hRr hq hqd => ?_⟩
  obtain ⟨e, he⟩ := C.exists_regionChart_of_separates hsep k hoi hor q hR hRr hq hqd
  exact ⟨e, he.isLocalDiffeomorphAt, he.injOn, by rw [← hPeq]; exact he.image.le,
    by rw [he.image_outer, hk, hl₀c], he.injOn_outer,
    fun i => ⟨by rw [he.image_inner, hidx], he.injOn_inner i⟩⟩

end CutVertex

end Canon

end
