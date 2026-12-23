/-
Loops of the band on a level that avoid the arcs have null push.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandRoute

/-!
# Circles of the band on a level

A loop inside the strip at the height of a spanning level that avoids the arcs lies in one face.
The circle map of the band does not wind on it, as the open strip is simply connected. So where
the faces are discs in homology, or annuli with a cycle of non-zero winding beside them, its image
in a free group is trivial: the push of the loop is null in the level off the knot.

## Main results

* `Manifold3.SeifertIsotopy.exists_face_cases`
* `Manifold3.SeifertIsotopy.IsBandPushed.homotopic_refl_of_loop`
-/

open Set Function Filter Topology Port Surface AlgebraicTopology Bruschlinsky
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- **The kinds of faces.** Beside the first side the faces have characteristic zero and beside
the second one, so each face is of one of these two kinds. -/
theorem exists_face_cases {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} [NeZero n] {j : C(S, M)} {P : Finset S}
    {c : ZMod n → C(I, S)} {U U' : Set M} {Φ Φ' : C(SolidTorus, M)} {b b' : ℤ → C(I, Cover)}
    {sh sh' q q' t t' : ℤ}
    (h : IsGraphSide j P c U Φ b sh q t) (h' : IsGraphSide j P c U' Φ' b' sh' q' t')
    (hP : IsArcGraph P c) (hj : IsEmbedding j) (hends : ∀ v ∈ P, ∃ l, c l 0 = v)
    (hUU : Disjoint U U') (hcov : ∀ y ∈ graph P c, ∀ᶠ z in 𝓝 y, j z ∈ U ∪ U' ∨ z ∈ graph P c)
    (hmeet : ∀ x, (connectedComponent x ∩ graph P c).Nonempty)
    (hzero : ∀ (l : ℤ) (y : S), IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ y) →
      eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ y) = 0)
    (hd : IsMeridianDiscSide j (graph P c) Φ' b' sh' n) {x : S} (hx : x ∈ (graph P c)ᶜ) :
    eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ x) = 1 ∨
      (eulerCharacteristic ↥(connectedComponentIn (graph P c)ᶜ x) = 0 ∧
        ∃ l, IsAdjacentFace j Φ b l (connectedComponentIn (graph P c)ᶜ x)) := by
  obtain ⟨l, hl | hl⟩ := exists_adjacent_face h h' hP hj hends hUU hcov hmeet hx
  · exact Or.inr ⟨hzero l x hl, l, hl⟩
  · exact Or.inl (hd l l x x hl hl).1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}
  {Θ : ℝ → M → M} {U U' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ}
  {q q' t₀ t₀' : ℤ} {c c' d d' t ta : ℝ} {η : I} {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ}
  {w : ℤ → ℝ → ℝ × ℝ} {P : Finset {y : M // h y = ta}} {cc : ZMod n → C(I, {y : M // h y = ta})}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A loop of the band on a level, off the arcs, has null push.** -/
theorem IsBandPushed.homotopic_refl_of_loop (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
    (hS : IsStripSide a U Φ ψ δ q t₀) (G : IsBandGraph γ a h ta τ θ θ' w P cc) {e : ℤ}
    (he : ∀ i, θ' i + δ = θ (i + e)) (B : IsBandMap γ α a)
    (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀') (hUU : Disjoint U U')
    (hcompl : U ∪ U' = (a '' strip)ᶜ) [NeZero n] [CompactSpace {y : M // h y = ta}]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}] (hP : IsArcGraph P cc)
    (hta : ta ∈ Icc c d) (hq' : q' ≠ 0)
    (hfree : ∀ x, IsFreeGroup (FundamentalGroup (LevelOff h γ t) x)) {N : ℕ}
    (hN : IsHomologyFinite {y : M // h y = ta} N)
    (hmeet : ∀ x : {y : M // h y = ta}, (connectedComponent x ∩ graph P cc).Nonempty)
    (hfaces : ∀ x ∈ (graph P cc)ᶜ,
      eulerCharacteristic ↥(connectedComponentIn (graph P cc)ᶜ x) = 1 ∨
      (eulerCharacteristic ↥(connectedComponentIn (graph P cc)ᶜ x) = 0 ∧
        ∃ l, IsAdjacentFace ⟨Subtype.val, continuous_subtype_val⟩ Φ
          (IsStripSide.liftArc ψ G.family.arc) l (connectedComponentIn (graph P cc)ᶜ x)))
    {k : ℕ} {jc : ℤ} (hk : (k : ℤ) * (τ + e) = n * jc) (hw : q * jc + t₀ * k ≠ 0)
    {z₀ : ↥(bandDomain (h ∘ a) c' d')} (Z : Path z₀ z₀) (hlev : ∀ s, h (a (Z s)) = ta)
    (hin : ∀ s, |((Z s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ).1| < 1)
    (havoid : ∀ s m, ∀ y ∈ Icc (-1 : ℝ) 1,
      ((Z s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ) ≠ w m y) :
    (Z.map hp.push.continuous).Homotopic (Path.refl _) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) {y : M // h y = ta}
  set G₀ := graph P cc
  have hG₀ : IsClosed G₀ := isClosed_graph
  -- the loop on the level off the graph
  have hZc : Continuous fun s : I => ((Z s : ↥(bandDomain (h ∘ a) c' d')) : ℝ × ℝ) :=
    continuous_subtype_val.comp Z.continuous
  let pt : C(I, {y : M // h y = ta}) :=
    ⟨fun s => ⟨a (Z s), hlev s⟩, (B.smooth.continuous.comp hZc).subtype_mk _⟩
  have hptG : ∀ s, pt s ∈ G₀ᶜ := fun s hs => by
    rcases hs with hs | hs
    · exact B.interior_off _ (hin s) ((G.vertices _).1 hs)
    · obtain ⟨m, u, hu⟩ := mem_iUnion.1 hs
      rw [← ZMod.intCast_zmod_cast m] at hu
      have he' := congrArg Subtype.val hu
      rw [G.arcs] at he'
      obtain ⟨i, hi⟩ := eq_add_int_of_eq B (hin s) (G.mem_strip m.cast u) he'
      refine havoid s (m.cast + -i * n) _ (time_mem u) ?_
      rw [G.family.period_mul, hi, add_assoc]
      simp
  set f := connectedComponentIn G₀ᶜ (pt 0)
  have hptf : ∀ s, pt s ∈ f := fun s =>
    (isPreconnected_range pt.continuous).subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.2 hptG) (mem_range_self s)
  obtain ⟨hfo, hfc, -, hfn⟩ := face_isOpen_not_isCompact hmeet (hptG 0)
  have : NoncompactSpace ↥f :=
    not_compactSpace_iff.1 fun hh => hfn (isCompact_iff_compactSpace.2 hh)
  have : ConnectedSpace ↥f := isConnected_iff_connectedSpace.1 hfc
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥f :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      (⟨f, hfo⟩ : TopologicalSpace.Opens {y : M // h y = ta}))
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) ↥f
  have : PathConnectedSpace ↥f := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨⟨M', hM⟩, -⟩ := hP.eulerCharacteristic_compl hN
  have hfN : IsHomologyFinite ↥f M' := isHomologyFinite_face hG₀ hM _
  have hfG : f ⊆ G₀ᶜ := connectedComponentIn_subset _ _
  have hfknot : ∀ y ∈ f, (y : M) ∉ range γ := fun y hy hm =>
    hfG hy (Or.inl ((G.vertices y).2 hm))
  -- the projection of the face
  let μ : C(↥f, LevelOff h γ t) := ⟨fun y => ⟨⟨levelProj h Θ t (y : {y : M // h y = ta}),
      hp.flow.height_levelProj hp.level (show h _ ∈ Icc c d from (y : {y : M // h y = ta}).2.symm ▸ hta)⟩,
    fun hm => hfknot _ y.2 ((hp.flow.levelProj_mem_range_iff hp.level
      (show h _ ∈ Icc c d from (y : {y : M // h y = ta}).2.symm ▸ hta)).1 hm)⟩,
    (((hp.flow.continuous_levelProj hp.continuous).comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  let X₁ : ↥f := ⟨pt 0, hptf 0⟩
  let Zh : Path X₁ X₁ := ⟨⟨fun s => ⟨pt s, hptf s⟩, pt.continuous.subtype_mk _⟩, rfl,
    Subtype.ext (Subtype.ext (show a (Z 1) = a (Z 0) by rw [Z.source, Z.target]))⟩
  -- the square of the pushes
  have hsq : ∀ x : I × I, h (pushPoint Φ (σ x.1 * η) (ψ (Z x.2))) ∈ Icc c d ∧
      pushPoint Φ (σ x.1 * η) (ψ (Z x.2)) ∉ range γ := fun x => by
    refine ⟨hp.height _ (Z x.2).2 _ (mul_le_of_le_one_left η.2.1 (σ x.1).2.2), ?_⟩
    by_cases hr : x.1 = 1
    · simp only [hr, unitInterval.symm_one, zero_mul, pushPoint, ContinuousMap.comp_apply,
        shrinkCover_zero]
      rw [hp.lift _ (Z x.2).2.1]
      exact B.interior_off _ (hin x.2)
    · refine pushPoint_notMem hp.off (mul_pos ?_ (show (0 : ℝ) < η from hp.pos)) _
      show (0 : ℝ) < 1 - (x.1 : ℝ)
      linarith [show (x.1 : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.2 hr]
  have hsh : Continuous fun x : I × Cover => pushPoint Φ x.1 x.2 := by
    show Continuous fun x : I × Cover => Φ (coverMap (x.2.1, _))
    refine Φ.continuous.comp (coverMap.continuous.comp
      (continuous_snd.fst.prodMk (Continuous.subtype_mk ?_ _)))
    fun_prop
  have hL : Continuous fun x : I × I => pushPoint Φ (σ x.1 * η) (ψ (Z x.2)) :=
    hsh.comp (f := fun x : I × I => (σ x.1 * η, ψ (Z x.2)))
      (((unitInterval.continuous_symm.comp continuous_fst).mul continuous_const).prodMk
        (ψ.continuous.comp (hZc.comp continuous_snd)))
  let pr : I × I → {y : M // h y = t} := fun x =>
    ⟨levelProj h Θ t (pushPoint Φ (σ x.1 * η) (ψ (Z x.2))),
      hp.flow.height_levelProj hp.level (hsq x).1⟩
  have hpr : ∀ x, (pr x : M) ∉ range γ := fun x hm =>
    (hsq x).2 ((hp.flow.levelProj_mem_range_iff hp.level (hsq x).1).1 hm)
  let Q : C(I × I, LevelOff h γ t) := ⟨fun x => ⟨pr x, hpr x⟩,
    (((hp.flow.continuous_levelProj hp.continuous).comp hL).subtype_mk _).subtype_mk hpr⟩
  have hlv : ∀ {x x' : LevelOff h γ t},
      ((x : {y : M // h y = t}) : M) = ((x' : {y : M // h y = t}) : M) → x = x' :=
    fun hx => Subtype.ext (Subtype.ext hx)
  have hQ1 : ∀ s, Q (1, s) = μ (Zh s) := fun s => hlv (by
    show levelProj h Θ t (pushPoint Φ (σ 1 * η) (ψ (Z s))) = levelProj h Θ t (a (Z s))
    simp only [unitInterval.symm_one, zero_mul, pushPoint, ContinuousMap.comp_apply,
      shrinkCover_zero]
    rw [hp.lift _ (Z s).2.1])
  have hQ0 : ∀ s, Q (0, s) = hp.push (Z s) := fun s => hlv (by
    show levelProj h Θ t (pushPoint Φ (σ 0 * η) (ψ (Z s))) = _
    rw [unitInterval.symm_zero, one_mul]
    rfl)
  let u : Path (hp.push z₀) (μ X₁) := ⟨⟨fun r => Q (r, 0), by fun_prop⟩,
    (hQ0 0).trans (congrArg hp.push Z.source), (hQ1 0).trans (congrArg μ Zh.source)⟩
  obtain ⟨H, -⟩ := isHomotopicOff_of_square (P := ∅) Q (Z.map hp.push.continuous)
    (Zh.map μ.continuous) u u (fun s => (hQ0 s).symm) (fun s => (hQ1 s).symm) (fun r => rfl)
    (fun r => hlv (by
      show levelProj h Θ t (pushPoint Φ (σ r * η) (ψ (Z 0))) =
        levelProj h Θ t (pushPoint Φ (σ r * η) (ψ (Z 1)))
      rw [Z.source, Z.target]))
    fun _ _ _ => notMem_empty _
  -- it is enough that the image of the loop is null
  suffices hnull : (Zh.map μ.continuous).Homotopic (Path.refl _) by
    exact Path.Homotopic.trans (Nonempty.intro H.symm) (((Path.Homotopic.refl u).hcomp hnull).hcomp
      (Path.Homotopic.refl u.symm) |>.trans (Path.Homotopic.Quotient.eq.1 (by simp)))
  -- the circle map of the band
  obtain ⟨g, R, hg, hR, hgR⟩ := hS.exists_circleMap B hS' hUU hcompl
  let θc : C(↥f, Circle) := ⟨fun y => g ((y : {y : M // h y = ta}) : M),
    hg.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => hfknot _ y.2⟩
  -- it does not wind on the loop
  obtain ⟨ℓZ, hℓZ⟩ : ∃ ℓ : C(I, ℝ), (∀ s, Circle.exp (ℓ s) = θc (Zh s)) ∧ ℓ 0 = ℓ 1 := by
    set V : Set (ℝ × ℝ) := {x | |x.1| < 1}
    have hV : IsOpen V := isOpen_lt continuous_fst.abs continuous_const
    have hVc : Convex ℝ V := fun x hx y hy a b ha hb hab => by
      show |(a • x + b • y).1| < 1
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [show V = {x | |x.1| < 1} from rfl, mem_ofPred_eq, abs_lt] at hx hy
      rw [abs_lt]
      exact (convex_Ioo (-1 : ℝ) 1) hx hy ha hb hab
    have : ContractibleSpace V := hVc.contractibleSpace ⟨0, by simp [V]⟩
    have := hV.locallyPathConnectedSpace
    let gV : C(V, Circle) := ⟨fun x => g (a x),
      hg.comp_continuous (B.smooth.continuous.comp continuous_subtype_val)
        fun x => B.interior_off _ x.2⟩
    obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (gV ⟨_, hin 0⟩)
    obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts gV
      (⟨_, hin 0⟩ : V) e₀ he₀
    exact ⟨⟨fun s => L ⟨_, hin s⟩, L.continuous.comp (hZc.subtype_mk _)⟩,
      fun s => congrFun hL ⟨_, hin s⟩, congrArg L (Subtype.ext
        (by simp only [Z.source, Z.target]))⟩
  rcases hfaces _ (hptG 0) with h1 | ⟨h0, l, hfl⟩
  · have : IsFreeGroup (FundamentalGroup (LevelOff h γ t) (μ X₁)) := hfree _
    exact Path.Homotopic.Quotient.eq.1 (IsFreeGroup.map_eq_one_of_hom_eq_one
      (Surface.hom_eq_one_of_eulerCharacteristic_eq_one hfN h1 X₁) (FundamentalGroup.map μ X₁)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Zh)))
  -- a loop of the face that winds
  have hs := hS.isGraphSide hS' G B hp.continuous hUU hcompl he
  have hends : ∀ v ∈ P, ∃ l, cc l 0 = v := fun v hv => (G.exists_start B hv).elim fun i hi => ⟨_, hi⟩
  set b := IsStripSide.liftArc ψ G.family.arc
  set j : C({y : M // h y = ta}, M) := ⟨Subtype.val, continuous_subtype_val⟩
  set i := q * jc + t₀ * k
  let Y : C(I, Cover) := ⟨fun s => chainArc b (τ + e) t₀ l ((k : ℝ) * s),
    (continuous_chainArc hs.glue l).comp (by fun_prop)⟩
  have hY0 : Y 0 = b l 0 := by
    have h0 := chainArc_eq hs.glue l 0 0
    simp only [Int.cast_zero, Icc.coe_zero, add_zero, zero_mul, shift_zero] at h0
    simp [Y, h0]
  have hY1 : Y 1 = shift i (b l 0) := by
    have h0 := chainArc_eq hs.glue l k 0
    rw [Int.cast_natCast, Icc.coe_zero, add_zero] at h0
    show chainArc b (τ + e) t₀ l ((k : ℝ) * ((1 : I) : ℝ)) = _
    rw [Icc.coe_one, mul_one, h0, hk, mul_comm (n : ℤ), hs.period_mul, shift_shift]
    congr 2
    simp only [i]
    ring
  obtain ⟨ρ, hρ, hpath⟩ := exists_nearby_path (T := sideTrace j Φ) Y
    (fun s N hN => hs.exists_isPathConnected_nhds hP IsEmbedding.subtypeVal hends
      (Or.inr ⟨_, _, _, rfl⟩) hN) one_pos
  obtain ⟨x, hxd, hxT, hxf⟩ : ∃ x, dist x (b l 0) < ρ ∧ x ∈ sideTrace j Φ ∧
      Φ (coverMap x) ∈ j '' f := by
    have := hs.neBot_sideTrace hP IsEmbedding.subtypeVal hends l 0
    obtain ⟨x, hxd, hxT, hxf⟩ := Filter.nonempty_of_mem (f := 𝓝[sideTrace j Φ] b l 0)
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ))
        (inter_mem self_mem_nhdsWithin (hfl 0)))
    exact ⟨x, hxd, hxT, hxf⟩
  obtain ⟨W, hW⟩ := hpath x hxT (hY0 ▸ hxd) (shift i x) (mem_sideTrace_shift hxT)
    (by rw [hY1, dist_shift_shift]; exact hxd)
  choose F hF using fun w : sideTrace j Φ => w.2.2
  have hFc : Continuous F := IsEmbedding.subtypeVal.isInducing.continuous_iff.2 <|
    (Φ.continuous.comp (coverMap.continuous.comp continuous_subtype_val)).congr fun w => (hF w).symm
  let Wt : C(I, sideTrace j Φ) := ⟨fun s => ⟨W s, (hW s).1⟩, W.continuous.subtype_mk _⟩
  obtain ⟨y₀, hy₀, hy₀e⟩ := hxf
  have hFW : ∀ s, F (Wt s) ∈ f := fun s => by
    have h0 : F (Wt 0) = y₀ := Subtype.ext (by
      show j (F (Wt 0)) = j y₀
      rw [hF, hy₀e]
      show Φ (coverMap (W 0)) = _
      rw [W.source])
    show F (Wt s) ∈ connectedComponentIn G₀ᶜ (pt 0)
    rw [connectedComponentIn_eq hy₀]
    exact (isPreconnected_range (hFc.comp Wt.continuous)).subset_connectedComponentIn
      ⟨0, h0⟩ (range_subset_iff.2 fun u => hs.notMem_graph_of_mem_sideTrace hends (Wt u).2 (hF _))
      (mem_range_self s)
  let X₀ : ↥f := ⟨F (Wt 0), hFW 0⟩
  let L : Path X₀ X₀ := ⟨⟨fun s => ⟨F (Wt s), hFW s⟩, (hFc.comp Wt.continuous).subtype_mk _⟩, rfl,
    Subtype.ext (Subtype.ext (by
      show j (F (Wt 1)) = j (F (Wt 0))
      rw [hF, hF]
      show Φ (coverMap (W 1)) = Φ (coverMap (W 0))
      rw [W.source, W.target, coverMap_shift]))⟩
  have hdL : loopDegree X₀ θc (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
      Multiplicative.ofAdd (q' * i) := by
    refine loopDegree_eq_of_lift θc L ⟨fun s => q' * (W s).1 + R (coverMap (W s)),
      (continuous_const.mul W.continuous.fst).add (hR.comp_continuous
        (coverMap.continuous.comp W.continuous) fun s => hp.off _ (hW s).1.1)⟩ (fun s => ?_) ?_
    · show Circle.exp _ = g (j (F (Wt s)))
      rw [hF]
      show _ = g (Φ (coverMap (W s)))
      rw [hgR _ (hW s).1.1, sideCircle_coverMap]
      rfl
    · simp only [ContinuousMap.coe_mk]
      rw [W.source, W.target, coverMap_shift, shift_apply]
      push_cast
      ring
  -- the loop carried to its beginning
  let p : Path X₀ X₁ := PathConnectedSpace.somePath X₀ X₁
  let gp : C(I, Circle) := ⟨fun s => θc (p.symm s), θc.continuous.comp p.symm.continuous⟩
  have hgp0 : gp 0 = Circle.exp (ℓZ 0) := by
    show θc (p.symm 0) = _
    rw [hℓZ.1, p.symm.source, Zh.source]
  set ℓr := Circle.isCoveringMap_exp.liftPath gp (ℓZ 0) hgp0
  let Lr : Path (ℓZ 0) (ℓr 1) :=
    ⟨ℓr, Circle.isCoveringMap_exp.liftPath_zero gp _ hgp0, rfl⟩
  let LZ : Path (ℓZ 0) (ℓZ 0) := ⟨ℓZ, rfl, hℓZ.2.symm⟩
  have hdZ : loopDegree X₀ θc (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((p.trans Zh).trans p.symm))) = 1 := by
    refine loopDegree_eq_of_lift θc _ ((Lr.symm.trans LZ).trans Lr).toContinuousMap (fun s => ?_)
      (k := 0) (by simp)
    have hr : ∀ v, Circle.exp (ℓr v) = θc (p.symm v) :=
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts gp _ hgp0)
    simp only [Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs
    · exact (hr _).trans (by simp [Path.symm_apply])
    · exact hℓZ.1 _
    · exact hr _
  have : IsFreeGroup (FundamentalGroup (LevelOff h γ t) (μ X₀)) := hfree _
  set cZ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans Zh).trans p.symm))
  set cL := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)
  have heq := IsFreeGroup.map_eq_of_hom_mul_comm
    (Surface.hom_mul_comm_of_eulerCharacteristic_eq_zero hfN h0 X₀) (FundamentalGroup.map μ X₀)
    (loopDegree X₀ θc) (a := cL * cZ) (b := cL) (by rw [map_mul, hdZ, mul_one])
    (by rw [map_mul, hdZ, mul_one, hdL]; simp [hq', hw, i])
  rw [map_mul] at heq
  have h2 := mul_left_cancel (heq.trans (mul_one _).symm)
  have h3 : Path.Homotopic.Quotient.mk
      (((p.map μ.continuous).trans (Zh.map μ.continuous)).trans (p.map μ.continuous).symm) =
      Path.Homotopic.Quotient.mk (Path.refl _) := by
    rw [Path.map_symm, ← Path.map_trans, ← Path.map_trans, Path.Homotopic.Quotient.mk_map]
    exact h2
  refine Path.Homotopic.Quotient.eq.1 ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h3 ⊢
  have h4 := congrArg (fun x => (Path.Homotopic.Quotient.mk (p.map μ.continuous)).symm.trans
    (x.trans (Path.Homotopic.Quotient.mk (p.map μ.continuous)))) h3
  simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk (p.map μ.continuous)).symm] using h4

end Manifold3.SeifertIsotopy

end
