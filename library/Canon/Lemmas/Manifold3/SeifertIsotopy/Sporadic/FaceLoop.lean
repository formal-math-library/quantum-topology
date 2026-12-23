/-
Pushed loops of cycles in one face.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Cases
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CrossingMap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FaceGroup
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedDomain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TracePath

/-!
# Pushed loops in a face

A closed lift on the boundary of a side is near a path of the trace of the surface, so its pushed
projection is, up to an approach from the boundary, the image of a loop of the face beside it.
If the face has Euler characteristic zero and the level off the knot a free group, two such loops
that wind equally often, not zero times, are conjugate by the pushed projection of any path
between them in the closure of the trace.

## Main results

* `Manifold3.SeifertIsotopy.IsGraphSide.exists_isPathConnected_nhds`
* `Manifold3.SeifertIsotopy.IsPushed.homotopic_conj`: the loops are conjugate.
-/

open Set Function Filter Topology Port Surface Bruschlinsky AlgebraicTopology
open scoped Manifold unitInterval Real

noncomputable section

/-- Loops conjugate after approaches are conjugate. -/
theorem Path.Homotopic.conj_of_approach {X : Type*} [TopologicalSpace X] {P Q x y : X}
    {a : Path P P} {b : Path Q Q} {g : Path P Q} {u : Path P x} {v : Path Q y} {A : Path x x}
    {B : Path y y} {C : Path x y} (ha : ((u.trans A).trans u.symm).Homotopic a)
    (hb : ((v.trans B).trans v.symm).Homotopic b) (hg : ((u.trans C).trans v.symm).Homotopic g)
    (hA : A.Homotopic ((C.trans B).trans C.symm)) : ((g.trans b).trans g.symm).Homotopic a := by
  have hA' := Quotient.eq.2 hA
  refine Quotient.eq.1 ?_
  simp only [Quotient.mk_trans, Quotient.mk_symm] at hA' ⊢
  rw [← Quotient.eq.2 ha, ← Quotient.eq.2 hb, ← Quotient.eq.2 hg]
  simp only [Quotient.mk_trans, Quotient.mk_symm, hA']
  generalize Quotient.mk u = u'
  generalize Quotient.mk v = v'
  generalize Quotient.mk B = B'
  generalize Quotient.mk C = C'
  induction u' using Quotient.ind with | mk u =>
  induction v' using Quotient.ind with | mk v =>
  induction B' using Quotient.ind with | mk B =>
  induction C' using Quotient.ind with | mk C =>
  have hcancel : ∀ {a b c : X} (p : Path.Homotopic.Quotient b a) (q : Path.Homotopic.Quotient a c),
      p.symm.trans (p.trans q) = q := fun p q => by
    rw [← Quotient.trans_assoc, Quotient.symm_trans, Quotient.refl_trans]
  have hsymm : ((Quotient.mk u).trans ((Quotient.mk C).trans (Quotient.mk v).symm)).symm =
      (Quotient.mk v).trans ((Quotient.mk C).symm.trans (Quotient.mk u).symm) := by
    simp only [← Quotient.mk_trans, ← Quotient.mk_symm, Path.trans_symm, Path.symm_symm]
    simp [Quotient.trans_assoc]
  simp [Quotient.trans_assoc, hcancel, hsymm]

namespace Manifold3.SeifertIsotopy

open Thin

variable {S : Type} [TopologicalSpace S] {M : Type} [TopologicalSpace M]
  {n : ℕ} {j : C(S, M)} {P : Finset S} {cc : ZMod n → C(I, S)} {U : Set M}
  {Φ : C(SolidTorus, M)} {b : ℤ → C(I, Cover)} {sh q t' : ℤ}

theorem mem_sideTrace_shift {k : ℤ} {x : Cover} (hx : x ∈ sideTrace j Φ) :
    shift k x ∈ sideTrace j Φ :=
  mem_sideTrace_shift_iff.2 hx

theorem dist_shift_shift (k : ℤ) (x y : Cover) : dist (shift k x) (shift k y) = dist x y := by
  simp [Prod.dist_eq, shift_apply]

namespace IsGraphSide

variable (hs : IsGraphSide j P cc U Φ b sh q t')
include hs

/-- The trace is locally path-connected when the surface is. -/
theorem locallyPathConnectedSpace_sideTrace [LocallyPathConnectedSpace S] (hj : IsEmbedding j) :
    LocallyPathConnectedSpace (sideTrace j Φ) := by
  choose F hF using fun x : sideTrace j Φ => x.2.2
  have hFc : Continuous F := hj.isInducing.continuous_iff.2 <|
    (Φ.continuous.comp (coverMap.continuous.comp continuous_subtype_val)).congr fun x => (hF x).symm
  refine (locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds).2 fun x₀ V hV hxV => ?_
  obtain ⟨φ, hφ, hφe⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph (x₀ : Cover).1
  set ψ : OpenPartialHomeomorph Cover SolidTorus :=
    φ.prod (OpenPartialHomeomorph.refl ClosedDisc)
  have hψe : ∀ x, ψ x = coverMap x := fun x => by
    show (φ x.1, x.2) = (Circle.exp x.1, x.2)
    rw [hφe]
  set N : Set (sideTrace j Φ) := V ∩ Subtype.val ⁻¹' ψ.source
  have hN : IsOpen N := hV.inter (ψ.open_source.preimage continuous_subtype_val)
  have he : IsOpenEmbedding fun x : N => F x := by
    refine .of_continuous_injective_isOpenMap (hFc.comp continuous_subtype_val)
      (fun x x' hxx => Subtype.ext (Subtype.ext (ψ.injOn x.2.2 x'.2.2 ?_))) fun O hO => ?_
    · have h1 := congrArg j hxx
      simp only [hF] at h1
      rw [hψe, hψe]
      exact congrArg Subtype.val (hs.isOpenEmbedding.injective
        (a₁ := ⟨_, x.1.2.1⟩) (a₂ := ⟨_, x'.1.2.1⟩) h1)
    · obtain ⟨O₁, hO₁, hO₁e⟩ := (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isOpen_iff.1 hO
      obtain ⟨V₁, hV₁, hV₁e⟩ := IsInducing.subtypeVal.isOpen_iff.1 hN
      have hop : IsOpen (coverMap '' (O₁ ∩ V₁ ∩ coverMap ⁻¹' openSolidTorus)) :=
        isOpenMap_coverMap _ ((hO₁.inter hV₁).inter
          (isOpen_openSolidTorus.preimage coverMap.continuous))
      have himg : (fun x : N => F x) '' O =
          j ⁻¹' ((fun x : openSolidTorus => Φ x) ''
            (Subtype.val ⁻¹' (coverMap '' (O₁ ∩ V₁ ∩ coverMap ⁻¹' openSolidTorus)))) := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨_, x.1.2.1⟩, ⟨x.1.1, ⟨⟨hO₁e.ge hx, hV₁e.ge x.2⟩, x.1.2.1⟩, rfl⟩, (hF x).symm⟩
        · rintro ⟨w, ⟨y, ⟨⟨hy1, hy2⟩, hy3⟩, hyw⟩, hwz⟩
          have hyT : y ∈ sideTrace j Φ := ⟨hy3, z, by rw [hyw]; exact hwz.symm⟩
          refine ⟨⟨⟨y, hyT⟩, hV₁e.le hy2⟩, hO₁e.le hy1, hj.injective ?_⟩
          rw [hF, hyw]
          exact hwz
      rw [himg]
      exact ((hs.isOpenEmbedding.isOpenMap _ (hop.preimage continuous_subtype_val)).preimage
        j.continuous)
  have := he.locallyPathConnectedSpace
  have hxN : x₀ ∈ N := ⟨hxV, hφ, mem_univ _⟩
  have h1 : pathComponentIn (univ : Set N) ⟨x₀, hxN⟩ ∈ 𝓝 (⟨x₀, hxN⟩ : N) :=
    locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.1 this _ _ isOpen_univ (mem_univ _)
  refine mem_of_superset ((hN.isOpenMap_subtype_val.image_mem_nhds h1)) ?_
  rintro _ ⟨y, ⟨p, -⟩, rfl⟩
  exact ⟨p.map continuous_subtype_val, fun s => (p s).2.1⟩

/-- **Small path-connected parts of the trace** at its points and over the graph. -/
theorem exists_isPathConnected_nhds [NeZero n] [T2Space M] [T2Space S]
    [LocallyPathConnectedSpace S] (hP : IsArcGraph P cc) (hj : IsEmbedding j)
    (hends : ∀ v ∈ P, ∃ l, cc l 0 = v) {x : Cover}
    (hx : x ∈ sideTrace j Φ ∨ ∃ k l s, x = shift k (b l s)) {N : Set Cover} (hN : N ∈ 𝓝 x) :
    ∃ W ⊆ N, W ∈ 𝓝 x ∧ IsPathConnected (W ∩ sideTrace j Φ) := by
  have := hs.locallyPathConnectedSpace_sideTrace hj
  rcases hx with hx | ⟨k, l, s, rfl⟩
  · obtain ⟨V, ⟨hV, hVp⟩, hVN⟩ := (path_connected_basis (⟨x, hx⟩ : sideTrace j Φ)).mem_iff.1
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hN)
    rw [nhds_induced, mem_comap] at hV
    obtain ⟨W₀, hW₀, hW₀V⟩ := hV
    refine ⟨(W₀ ∩ N) ∪ Subtype.val '' V, union_subset inter_subset_right (image_subset_iff.2 hVN),
      mem_of_superset (inter_mem hW₀ hN) subset_union_left, ?_⟩
    convert! hVp.image (f := (Subtype.val : sideTrace j Φ → Cover)) continuous_subtype_val using 1
    refine subset_antisymm ?_ fun y hy => ⟨Or.inr hy, ?_⟩
    · rintro y ⟨⟨hy, -⟩ | hy, hyT⟩
      exacts [⟨⟨y, hyT⟩, hW₀V hy, rfl⟩, hy]
    · obtain ⟨z, -, rfl⟩ := hy
      exact z.2
  · obtain ⟨W, hW, hWo, hbW, hWc, hWne⟩ := hs.exists_cover_nhds hP hj hends l s
      ((shift k).continuous.continuousAt.preimage_mem_nhds hN)
    have hWT : shift k '' W ∩ sideTrace j Φ = shift k '' (W ∩ sideTrace j Φ) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨y, hy, rfl⟩, hyT⟩
        exact ⟨y, ⟨hy, mem_sideTrace_shift_iff.1 hyT⟩, rfl⟩
      · rintro _ ⟨y, ⟨hy, hyT⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, mem_sideTrace_shift hyT⟩
    exact ⟨shift k '' W, image_subset_iff.2 hW,
      (shift k).isOpenMap.image_mem_nhds (hWo.mem_nhds hbW), hWT ▸
      (isPathConnected_inter_of_isPreconnected hWo hWc hWne).image (shift k).continuous⟩

end IsGraphSide

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {c d t : ℝ} {η : I}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Paths near lifts in the domain of the pushes. -/
theorem exists_approach_path (Y : C(I, Cover))
    (hgood : ∀ s, ∀ N ∈ 𝓝 (Y s), ∃ W ⊆ N, W ∈ 𝓝 (Y s) ∧ IsPathConnected (W ∩ sideTrace j Φ))
    (hdom : ∀ s, pushDomain h Φ c d η ∈ 𝓝 (Y s)) :
    ∃ ρ > 0, ∀ x ∈ sideTrace j Φ, dist x (Y 0) < ρ → ∀ y ∈ sideTrace j Φ, dist y (Y 1) < ρ →
      ∃ W : Path x y, ∀ s, W s ∈ sideTrace j Φ ∧
        ∀ r, coverLerp r (Y s) (W s) ∈ pushDomain h Φ c d η := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range Y.continuous).exists_thickening_subset_open
    isOpen_interior (range_subset_iff.2 fun s => mem_interior_iff_mem_nhds.2 (hdom s))
  obtain ⟨ρ, hρ, hpath⟩ := exists_nearby_path Y hgood hδ
  refine ⟨ρ, hρ, fun x hx hxd y hy hyd => ?_⟩
  obtain ⟨W, hW⟩ := hpath x hx hxd y hy hyd
  exact ⟨W, fun s => ⟨(hW s).1, fun r => interior_subset (hsub (Metric.mem_thickening_iff.2
    ⟨Y s, mem_range_self s, (dist_coverLerp_le r _ _).trans_lt (hW s).2⟩))⟩⟩

namespace IsPushed

variable (hp : IsPushed h γ Θ c d t Φ b sh t' η) (hoff : ∀ x ∈ openSolidTorus, Φ x ∉ range γ)
include hp hoff

/-- **The approach**: pushing less while going over from one path to a path of the trace. -/
theorem exists_approach (Y W : C(I, Cover)) (hW : ∀ s, W s ∈ sideTrace j Φ)
    (hYW : ∀ s r, coverLerp r (Y s) (W s) ∈ pushDomain h Φ c d η) :
    ∃ G : C(I × I, LevelOff h γ t), ∀ r s, ((G (r, s) : {y : M // h y = t}) : M) =
      pushProj h Θ t Φ (σ r * η) (coverLerp r (Y s) (W s)) := by
  have hle : ∀ r : I, r * η ≤ η := fun r => mul_le_of_le_one_left η.2.1 r.2.2
  have hmem : ∀ z : I × I,
      h (pushPoint Φ (σ z.1 * η) (coverLerp z.1 (Y z.2) (W z.2))) ∈ Icc c d ∧
        pushPoint Φ (σ z.1 * η) (coverLerp z.1 (Y z.2) (W z.2)) ∉ range γ := fun z => by
    refine ⟨hYW z.2 z.1 _ (hle _), ?_⟩
    by_cases hr : z.1 = 1
    · simp only [hr, unitInterval.symm_one, zero_mul, pushPoint, ContinuousMap.comp_apply,
        shrinkCover_zero, coverLerp_one]
      exact hoff _ (hW z.2).1
    · refine pushPoint_notMem hoff (mul_pos ?_ (show (0 : ℝ) < η from hp.pos)) _
      show (0 : ℝ) < 1 - (z.1 : ℝ)
      linarith [show (z.1 : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.2 hr]
  have hL : Continuous fun z : I × I => pushPoint Φ (σ z.1 * η) (coverLerp z.1 (Y z.2) (W z.2)) := by
    have hsh : Continuous fun z : I × Cover => pushPoint Φ z.1 z.2 := by
      show Continuous fun z : I × Cover => Φ (coverMap (z.2.1, _))
      refine Φ.continuous.comp (coverMap.continuous.comp
        (continuous_snd.fst.prodMk (Continuous.subtype_mk ?_ _)))
      fun_prop
    have hY : Continuous fun z : I × I => (z.1, Y z.2, W z.2) :=
      continuous_fst.prodMk ((Y.continuous.comp continuous_snd).prodMk
        (W.continuous.comp continuous_snd))
    have h1 : Continuous fun z : I × I => σ z.1 * η :=
      (unitInterval.continuous_symm.comp continuous_fst).mul continuous_const
    have h2 : Continuous fun z : I × I => coverLerp z.1 (Y z.2) (W z.2) :=
      continuous_coverLerp.comp (f := fun z : I × I => (z.1, Y z.2, W z.2)) hY
    exact hsh.comp (f := fun z : I × I => (σ z.1 * η, coverLerp z.1 (Y z.2) (W z.2)))
      (h1.prodMk h2)
  let pr : I × I → {y : M // h y = t} := fun z => ⟨levelProj h Θ t
    (pushPoint Φ (σ z.1 * η) (coverLerp z.1 (Y z.2) (W z.2))),
    hp.flow.height_levelProj hp.level (hmem z).1⟩
  have hπ : ∀ z, (pr z : M) ∉ range γ := fun z hm =>
    (hmem z).2 ((hp.flow.levelProj_mem_range_iff hp.level (hmem z).1).1 hm)
  have hπc : Continuous pr := ((hp.flow.continuous_levelProj hp.continuous).comp hL).subtype_mk _
  exact ⟨⟨fun z => ⟨pr z, hπ z⟩, hπc.subtype_mk hπ⟩, fun r s => by simp only [pushProj, pr,
    ContinuousMap.coe_mk]⟩

/-- **Loops of one face are conjugate.** The pushed projections `α`, `β` of two closed lifts `A`,
`B` that turn `i ≠ 0` times and `g` of a path `C` between them in the closure of the trace. -/
theorem homotopic_conj [NeZero n] [T2Space M] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hs : IsGraphSide j P cc U Φ b sh q t') (hj : IsEmbedding j)
    (hends : ∀ v ∈ P, ∃ l, cc l 0 = v) (hjt : ∀ z, h (j z) ∈ Icc c d)
    (hknot : ∀ z, j z ∈ range γ → z ∈ graph P cc) (hg : HasCircleMap j (graph P cc) Φ)
    (hfree : ∀ w, IsFreeGroup (FundamentalGroup (LevelOff h γ t) w)) {y : S} {f : Set S}
    (hfy : f = connectedComponentIn (graph P cc)ᶜ y) (hfo : IsOpen f) [NoncompactSpace ↥f]
    {N : ℕ} (hN : IsHomologyFinite ↥f N) (hχ : eulerCharacteristic ↥f = 0)
    {p₀ p₁ : Cover} {i k : ℤ} (hi : i ≠ 0) (A : Path p₀ (shift i p₀)) (B : Path p₁ (shift i p₁))
    (C : Path p₀ (shift k p₁))
    (hgood : ∀ x ∈ range A ∪ range B ∪ range C, pushDomain h Φ c d η ∈ 𝓝 x ∧
      ∀ N ∈ 𝓝 x, ∃ W ⊆ N, W ∈ 𝓝 x ∧ IsPathConnected (W ∩ sideTrace j Φ))
    (hf : ∀ᶠ x in 𝓝[sideTrace j Φ] p₀, Φ (coverMap x) ∈ j '' f)
    {P₀ P₁ : LevelOff h γ t} (α : Path P₀ P₀) (β : Path P₁ P₁) (g : Path P₀ P₁)
    (hα : ∀ s, ((α s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (A s))
    (hβ : ∀ s, ((β s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (B s))
    (hgC : ∀ s, ((g s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (C s)) :
    ((g.trans β).trans g.symm).Homotopic α := by
  obtain ⟨gc, m, R, hgc, hm, hR, hgcx⟩ := hg
  obtain ⟨ρA, hρA, hA⟩ := exists_approach_path A.toContinuousMap
    (fun s => (hgood _ (Or.inl (Or.inl (mem_range_self s)))).2)
    (fun s => (hgood _ (Or.inl (Or.inl (mem_range_self s)))).1)
  obtain ⟨ρB, hρB, hB⟩ := exists_approach_path B.toContinuousMap
    (fun s => (hgood _ (Or.inl (Or.inr (mem_range_self s)))).2)
    (fun s => (hgood _ (Or.inl (Or.inr (mem_range_self s)))).1)
  obtain ⟨ρC, hρC, hC⟩ := exists_approach_path C.toContinuousMap
    (fun s => (hgood _ (Or.inr (mem_range_self s))).2)
    (fun s => (hgood _ (Or.inr (mem_range_self s))).1)
  simp only [Path.coe_toContinuousMap, Path.source, Path.target] at hA hB hC
  obtain ⟨x, ⟨hxT, hxd⟩, hxf⟩ : ∃ x, (x ∈ sideTrace j Φ ∧ dist x p₀ < min ρA ρC) ∧
      Φ (coverMap x) ∈ j '' f := by
    obtain ⟨O, hO, hOf⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hf
    obtain ⟨W, hW, -, hWp⟩ := (hgood p₀ (Or.inr ⟨0, C.source⟩)).2 _
      (inter_mem hO (Metric.ball_mem_nhds _ (lt_min hρA hρC)))
    obtain ⟨x, hxW, hxT⟩ := hWp.nonempty
    exact ⟨x, ⟨hxT, (hW hxW).2⟩, hOf ⟨(hW hxW).1, hxT⟩⟩
  obtain ⟨z₁, hz₁, hz₁d⟩ : ∃ x ∈ sideTrace j Φ, dist x p₁ < min ρB ρC := by
    obtain ⟨W, hW, -, hWp⟩ := (hgood p₁ (Or.inl (Or.inr ⟨0, B.source⟩))).2 _
      (Metric.ball_mem_nhds _ (lt_min hρB hρC))
    obtain ⟨x, hxW, hxT⟩ := hWp.nonempty
    exact ⟨x, hxT, hW hxW⟩
  rw [lt_min_iff] at hxd hz₁d
  obtain ⟨WA, hWA⟩ := hA x hxT hxd.1 (shift i x) (mem_sideTrace_shift hxT)
    (by rw [dist_shift_shift]; exact hxd.1)
  obtain ⟨WB, hWB⟩ := hB z₁ hz₁ hz₁d.1 (shift i z₁) (mem_sideTrace_shift hz₁)
    (by rw [dist_shift_shift]; exact hz₁d.1)
  obtain ⟨WC, hWC⟩ := hC x hxT hxd.2 (shift k z₁) (mem_sideTrace_shift hz₁)
    (by rw [dist_shift_shift]; exact hz₁d.2)
  -- the projection of the face
  obtain ⟨xf, hxff, hxfe⟩ := hxf
  have hfG : f ⊆ (graph P cc)ᶜ := hfy ▸ connectedComponentIn_subset _ _
  let μ : C(↥f, LevelOff h γ t) := ⟨fun z => ⟨⟨levelProj h Θ t (j z),
      hp.flow.height_levelProj hp.level (hjt z)⟩, fun hm =>
      hfG z.2 (hknot z ((hp.flow.levelProj_mem_range_iff hp.level (hjt z)).1 hm))⟩,
    (((hp.flow.continuous_levelProj hp.continuous).comp
      (j.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  -- paths of the trace are paths of the face
  choose F hF using fun w : sideTrace j Φ => w.2.2
  have hFc : Continuous F := hj.isInducing.continuous_iff.2 <|
    (Φ.continuous.comp (coverMap.continuous.comp continuous_subtype_val)).congr fun w => (hF w).symm
  have hFG : ∀ w, F w ∈ (graph P cc)ᶜ := fun w =>
    hs.notMem_graph_of_mem_sideTrace hends w.2 (hF w)
  have hFshift : ∀ (w w' : sideTrace j Φ), coverMap w.1 = coverMap w'.1 → F w = F w' :=
    fun w w' hww => hj.injective (by rw [hF, hF, hww])
  have hFmem : ∀ {a a' : Cover} (W : Path a a') (hW : ∀ s, W s ∈ sideTrace j Φ),
      F ⟨W 0, hW 0⟩ ∈ f → ∀ s, F ⟨W s, hW s⟩ ∈ f := fun W hW h0 s => by
    rw [hfy] at h0 ⊢
    rw [connectedComponentIn_eq h0]
    exact (isPreconnected_range (hFc.comp (W.continuous.subtype_mk hW))).subset_connectedComponentIn
      (mem_range_self 0) (range_subset_iff.2 fun u => hFG _) (mem_range_self s)
  have hx0 : F ⟨x, hxT⟩ ∈ f := by
    rwa [show F ⟨x, hxT⟩ = xf from hj.injective (by rw [hF, hxfe])]
  let X₀ : ↥f := ⟨F ⟨x, hxT⟩, hx0⟩
  have hxC : ∀ s, F ⟨WC s, (hWC s).1⟩ ∈ f := hFmem WC (fun s => (hWC s).1) (by
    rwa [show (⟨WC 0, (hWC 0).1⟩ : sideTrace j Φ) = ⟨x, hxT⟩ from Subtype.ext WC.source])
  have hz0 : F ⟨z₁, hz₁⟩ ∈ f := by
    rw [hFshift ⟨z₁, hz₁⟩ ⟨WC 1, (hWC 1).1⟩ (by simp [coverMap_shift])]
    exact hxC 1
  let X₁ : ↥f := ⟨F ⟨z₁, hz₁⟩, hz0⟩
  let hat : ∀ {a a' : Cover} (W : Path a a') (hW : ∀ s, W s ∈ sideTrace j Φ)
      (hWf : ∀ s, F ⟨W s, hW s⟩ ∈ f) (Z Z' : ↥f),
      (Z : S) = F ⟨W 0, hW 0⟩ → (Z' : S) = F ⟨W 1, hW 1⟩ → Path Z Z' :=
    fun W hW hWf Z Z' h0 h1 =>
      ⟨⟨fun s => ⟨F ⟨W s, hW s⟩, hWf s⟩,
        (hFc.comp (W.continuous.subtype_mk hW)).subtype_mk hWf⟩,
        Subtype.ext h0.symm, Subtype.ext h1.symm⟩
  have hAf := hFmem WA (fun s => (hWA s).1) (by
    rwa [show (⟨WA 0, (hWA 0).1⟩ : sideTrace j Φ) = ⟨x, hxT⟩ from Subtype.ext WA.source])
  have hBf := hFmem WB (fun s => (hWB s).1) (by
    rwa [show (⟨WB 0, (hWB 0).1⟩ : sideTrace j Φ) = ⟨z₁, hz₁⟩ from Subtype.ext WB.source])
  let Ah : Path X₀ X₀ := hat WA (fun s => (hWA s).1) hAf X₀ X₀
    (hFshift _ _ (by simp)) (hFshift _ _ (by simp [coverMap_shift]))
  let Bh : Path X₁ X₁ := hat WB (fun s => (hWB s).1) hBf X₁ X₁
    (hFshift _ _ (by simp)) (hFshift _ _ (by simp [coverMap_shift]))
  let Ch : Path X₀ X₁ := hat WC (fun s => (hWC s).1) hxC X₀ X₁
    (hFshift _ _ (by simp)) (hFshift _ _ (by simp [coverMap_shift]))
  -- the approaches
  obtain ⟨GA, hGA⟩ := hp.exists_approach hoff A.toContinuousMap WA.toContinuousMap
    (fun s => (hWA s).1) fun s => (hWA s).2
  obtain ⟨GB, hGB⟩ := hp.exists_approach hoff B.toContinuousMap WB.toContinuousMap
    (fun s => (hWB s).1) fun s => (hWB s).2
  obtain ⟨GC, hGC⟩ := hp.exists_approach hoff C.toContinuousMap WC.toContinuousMap
    (fun s => (hWC s).1) fun s => (hWC s).2
  simp only [Path.coe_toContinuousMap] at hGA hGB hGC
  have hlev : ∀ {P Q : LevelOff h γ t},
      ((P : {y : M // h y = t}) : M) = ((Q : {y : M // h y = t}) : M) → P = Q :=
    fun hPQ => Subtype.ext (Subtype.ext hPQ)
  have hμ : ∀ (w : sideTrace j Φ) (hw : F w ∈ f),
      ((μ ⟨F w, hw⟩ : {y : M // h y = t}) : M) = pushProj h Θ t Φ 0 w.1 := fun w hw => by
    show levelProj h Θ t (j (F w)) = _
    rw [hF, pushProj, pushPoint]
    simp [shrinkCover_zero]
  let u : Path P₀ (μ X₀) := ⟨⟨fun r => GA (r, 0), by fun_prop⟩,
    hlev (by simp only [hGA]; rw [← α.source, hα]; simp [coverLerp_zero]),
    hlev (by rw [hμ]; simp only [hGA]; simp [coverLerp_one])⟩
  let v : Path P₁ (μ X₁) := ⟨⟨fun r => GB (r, 0), by fun_prop⟩,
    hlev (by simp only [hGB]; rw [← β.source, hβ]; simp [coverLerp_zero]),
    hlev (by rw [hμ]; simp only [hGB]; simp [coverLerp_one])⟩
  have hpushshift : ∀ (η' : I) (k : ℤ) (z : Cover),
      pushProj h Θ t Φ η' (shift k z) = pushProj h Θ t Φ η' z := fun η' k z =>
    congrArg (levelProj h Θ t) (pushPoint_shift Φ η' k z)
  have key : ∀ {Q Q' : LevelOff h γ t} {Z Z' : ↥f} {a a' b₀ b₁ : Cover} (p : Path Q Q')
      (Y : Path b₀ b₁) (W : Path a a') (G : C(I × I, LevelOff h γ t))
      (_ : ∀ r s, ((G (r, s) : {y : M // h y = t}) : M) =
        pushProj h Θ t Φ (σ r * η) (coverLerp r (Y s) (W s)))
      (_ : ∀ s, ((p s : {y : M // h y = t}) : M) = pushProj h Θ t Φ η (Y s))
      (hW : ∀ s, W s ∈ sideTrace j Φ) (Wh : Path Z Z')
      (_ : ∀ s, ((Wh s : ↥f) : S) = F ⟨W s, hW s⟩) (l : Path Q (μ Z)) (l' : Path Q' (μ Z'))
      (_ : ∀ r, l r = G (r, 0)) (_ : ∀ r, l' r = G (r, 1)),
      ((l.trans (Wh.map μ.continuous)).trans l'.symm).Homotopic p := by
    intro Q Q' Z Z' a a' b₀ b₁ p Y W G hG hpY hW Wh hWh l l' hl hl'
    obtain ⟨H, -⟩ := isHomotopicOff_of_square (P := ∅) G p (Wh.map μ.continuous) l l'
      (fun s => hlev (by rw [hG, hpY]; simp [coverLerp_zero]))
      (fun s => hlev (by
        rw [hG, Path.map_coe, comp_apply,
          show Wh s = ⟨F ⟨W s, hW s⟩, hWh s ▸ (Wh s).2⟩ from Subtype.ext (hWh s), hμ]
        simp [coverLerp_one]))
      hl hl' fun _ _ _ => notMem_empty _
    exact ⟨H⟩
  have kA := key α A WA GA hGA hα (fun s => (hWA s).1) Ah (fun s => rfl) u u (fun r => rfl)
    fun r => hlev (by
      show ((GA (r, 0) : {y : M // h y = t}) : M) = _
      rw [hGA, hGA, A.source, A.target, WA.source, WA.target, coverLerp_shift, hpushshift])
  have kB := key β B WB GB hGB hβ (fun s => (hWB s).1) Bh (fun s => rfl) v v (fun r => rfl)
    fun r => hlev (by
      show ((GB (r, 0) : {y : M // h y = t}) : M) = _
      rw [hGB, hGB, B.source, B.target, WB.source, WB.target, coverLerp_shift, hpushshift])
  have kC := key g C WC GC hGC hgC (fun s => (hWC s).1) Ch (fun s => rfl) u v
    (fun r => hlev (by
      show ((GA (r, 0) : {y : M // h y = t}) : M) = _
      rw [hGA, hGC, A.source, C.source, WA.source, WC.source]))
    fun r => hlev (by
      show ((GB (r, 0) : {y : M // h y = t}) : M) = _
      rw [hGB, hGC, B.source, C.target, WB.source, WC.target, coverLerp_shift, hpushshift])
  -- the face has one class of each degree
  refine Path.Homotopic.conj_of_approach kA kB kC ?_
  have : ConnectedSpace ↥f := isConnected_iff_connectedSpace.1 ⟨⟨_, hx0⟩,
    hfy ▸ isPreconnected_connectedComponentIn⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥f :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (⟨f, hfo⟩ : TopologicalSpace.Opens S))
  let θ : C(↥f, Circle) := ⟨fun z => gc z, hgc.comp_continuous continuous_subtype_val fun z => hfG z.2⟩
  -- the degree of a loop of the face with a lift
  have hdeg : ∀ (W : Path x (shift i x)) (hW : ∀ s, W s ∈ sideTrace j Φ) (L : Path X₀ X₀),
      (∀ s, ((L s : ↥f) : S) = F ⟨W s, hW s⟩) →
      loopDegree X₀ θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
        Multiplicative.ofAdd (m * i) := by
    intro W hW L hL
    refine loopDegree_eq_of_lift θ L ⟨fun s => m * (W s).1 + R (coverMap (W s)),
      ((continuous_const.mul (W.continuous.fst)).add (hR.comp_continuous
        (coverMap.continuous.comp W.continuous) fun s => (hW s).1))⟩ (fun s => ?_) ?_
    · show Circle.exp _ = gc (L s : ↥f)
      rw [hL]
      exact (hgcx _ _ (hW s).1 (hF _)).symm
    · simp only [ContinuousMap.coe_mk]
      rw [W.source, W.target, coverMap_shift, shift_apply]
      push_cast
      ring
  let W' : Path x (shift i x) := (WC.trans ((WB.map (shift k).continuous).cast rfl rfl)).trans
    (((WC.map (shift i).continuous).symm).cast
      (by rw [shift_shift, shift_shift, add_comm]) rfl)
  have hW' : ∀ s, W' s ∈ sideTrace j Φ := fun s => by
    simp only [W', Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply, comp_apply]
    split_ifs
    exacts [(hWC _).1, mem_sideTrace_shift (hWB _).1, mem_sideTrace_shift (hWC _).1]
  have hdB := hdeg W' hW' ((Ch.trans Bh).trans Ch.symm) fun s => by
    refine hj.injective ?_
    rw [hF]
    simp only [W', Path.trans_apply, Path.cast_coe, Path.map_coe, Path.symm_apply, comp_apply]
    split_ifs
    · exact hF ⟨_, (hWC _).1⟩
    · rw [coverMap_shift]
      exact hF ⟨_, (hWB _).1⟩
    · rw [coverMap_shift]
      exact hF ⟨_, (hWC _).1⟩
  have hdA := hdeg WA (fun s => (hWA s).1) Ah fun s => rfl
  have : IsFreeGroup (FundamentalGroup (LevelOff h γ t) (μ X₀)) := hfree _
  have heq := IsFreeGroup.map_eq_of_hom_mul_comm
    (Surface.hom_mul_comm_of_eulerCharacteristic_eq_zero hN hχ X₀) (FundamentalGroup.map μ X₀)
    (loopDegree X₀ θ) (hdA.trans hdB.symm) (by rw [hdA]; simp [hm, hi])
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h2 : Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk Ah) μ =
      Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk ((Ch.trans Bh).trans Ch.symm)) μ := heq
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map] at h2
  simpa [Path.map_trans, Path.map_symm] using h2

end IsPushed

end Manifold3.SeifertIsotopy

end
