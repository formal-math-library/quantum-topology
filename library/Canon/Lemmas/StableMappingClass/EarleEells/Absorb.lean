/-
Absorbing compact sets of a tree covering into its root piece.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Tree
import Canon.Lemmas.StableMappingClass.EarleEells.PlaneMove

/-!
# Absorption into the root piece

A compact set of a tree covering of a gate surface meets finitely many sheets. The part in an
outermost sheet is pushed across the gate towards the root, and after finitely many pushes the
set lies in the root piece. The pushes fix a given compact set of the root piece and the gates of
the root piece.

## Main results

* `StableMappingClass.EarleEells.GateData.isLocalDiffeomorphAt_param`: the parametrisations are
  local diffeomorphisms.
* `StableMappingClass.EarleEells.GateData.exists_absorb`: the absorption.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells.GateData

/-- The parametrisations are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_param (D : GateData) {i : D.Sheet ⊕ D.Gate} {z : ℂ}
    (hz : z ∈ D.dom i) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (D.param i) z := by
  set e := D.chart i
  refine ⟨{ toPartialEquiv := e.symm.toPartialEquiv
            open_source := e.symm.open_source
            open_target := e.symm.open_target
            contMDiffOn_toFun := D.contMDiffOn_param i
            contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas
              (IsManifold.subset_maximalAtlas (D.chart_mem_atlas i)) }, hz, fun u _ => rfl⟩

variable {D₀ D : GateData} [Subsingleton D.Sheet] {R : Set D.Gate}
  {hR : ∀ g ∈ R, D.mate g ∈ R}

/-- The points on the sheets of the given words and on the gates between two of them. -/
def region (hR : ∀ g ∈ R, D.mate g ∈ R) (𝒩 : Set (List D.Gate)) : Set (D.tree R hR).Point :=
  {p | (∃ (w : (D.tree R hR).Sheet) (z : ℂ), w.1 ∈ 𝒩 ∧ 0 < z.im ∧
      p = (D.tree R hR).sheetPoint w z) ∨
    ∃ (c : (D.tree R hR).Gate) (x : ℝ), c.1.1 ∈ 𝒩 ∧ D.step R c.1.1 c.2 ∈ 𝒩 ∧
      x ∈ D.interval c.2 ∧ p = (D.tree R hR).linePoint c x}

/-- Regions grow with the set of words. -/
theorem region_mono {𝒩 𝒩' : Set (List D.Gate)} (h : 𝒩 ⊆ 𝒩') :
    region hR 𝒩 ⊆ region hR 𝒩' := by
  rintro p (⟨w, z, hw, hz, rfl⟩ | ⟨c, x, hc, hc', hx, rfl⟩)
  · exact Or.inl ⟨w, z, h hw, hz, rfl⟩
  · exact Or.inr ⟨c, x, h hc, h hc', hx, rfl⟩

/-- Regions are open. -/
theorem isOpen_region (𝒩 : Set (List D.Gate)) : IsOpen (region hR 𝒩) := by
  set Y := D.tree R hR
  rw [isOpen_iff_mem_nhds]
  rintro p (⟨w, z, hw, hz, rfl⟩ | ⟨c, x, hc, hc', hx, rfl⟩)
  · refine mem_of_superset
      ((Y.isOpen_param_image (Sum.inl w) (Y.isOpen_dom _) subset_rfl).mem_nhds ⟨z, hz, rfl⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Or.inl ⟨w, u, hw, hu, rfl⟩
  · refine mem_of_superset
      ((Y.isOpen_param_image (Sum.inr c) (Y.isOpen_dom _) subset_rfl).mem_nhds
        ⟨x, show ((x : ℂ)).re ∈ D.interval c.2 by simpa using hx, Y.gateMap_of_zero (by simp)⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    change Y.gateMap c u ∈ _
    rcases lt_trichotomy u.im 0 with h | h | h
    · rw [gateMap_of_neg Y h]
      exact Or.inl ⟨Y.sheet (Y.mate c), _, hc', by simpa using h, rfl⟩
    · rw [gateMap_of_zero Y h]
      exact Or.inr ⟨c, u.re, hc, hc', hu, rfl⟩
    · rw [gateMap_of_pos Y h]
      exact Or.inl ⟨Y.sheet c, u, hc, h, rfl⟩

/-- A compact set lies in the region of a finite set of words closed under tails. -/
theorem exists_finset_region {S : Set (D.tree R hR).Point} (hS : IsCompact S) :
    ∃ 𝒩 : Finset (List D.Gate), [] ∈ 𝒩 ∧ (∀ w ∈ 𝒩, w.tail ∈ 𝒩) ∧ S ⊆ region hR 𝒩 := by
  classical
  let U : List D.Gate × List D.Gate → Finset (List D.Gate) := fun a =>
    a.1.tails.toFinset ∪ a.2.tails.toFinset ∪ {[]}
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun a => region hR (U a : Set (List D.Gate)))
    (fun _ => isOpen_region _) fun p _ => by
      rcases (D.tree R hR).exists_rep p with ⟨w, z, hz, rfl⟩ | ⟨c, x, hx, rfl⟩
      · exact mem_iUnion.2 ⟨(w.1, []), Or.inl ⟨w, z, by simp [U], hz, rfl⟩⟩
      · exact mem_iUnion.2 ⟨(c.1.1, D.step R c.1.1 c.2),
          Or.inr ⟨c, x, by simp [U], by simp [U], hx, rfl⟩⟩
  refine ⟨insert [] (F.biUnion U), Finset.mem_insert_self _ _, fun w hw => ?_, fun p hp => ?_⟩
  · rcases Finset.mem_insert.1 hw with rfl | hw
    · exact Finset.mem_insert_self _ _
    obtain ⟨a, ha, hwa⟩ := Finset.mem_biUnion.1 hw
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, ha, ?_⟩)
    simp only [U, Finset.mem_union, List.mem_toFinset, List.mem_tails,
      Finset.mem_singleton] at hwa ⊢
    rcases hwa with (h | h) | rfl
    · exact Or.inl (Or.inl ((List.tail_suffix w).trans h))
    · exact Or.inl (Or.inr ((List.tail_suffix w).trans h))
    · exact Or.inr rfl
  · obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (hF hp)
    refine region_mono (fun v hv => ?_) hpa
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, ha, hv⟩)

variable {F : Hom D₀ D} {hF : ∀ g, F.onGate g ∈ R}

/-- The region of the root is the root piece. -/
theorem region_subset_range [Nonempty D₀.Sheet] (hsurj : R ⊆ range F.onGate)
    (hint : ∀ g, D.interval (F.onGate g) ⊆ D₀.interval g) :
    region hR {[]} ⊆ range (F.toTree hR hF).toFun := by
  set ι := F.toTree hR hF
  rintro p (⟨w, z, hw, hz, rfl⟩ | ⟨c, x, hc, hc', hx, rfl⟩)
  · obtain ⟨j⟩ := ‹Nonempty D₀.Sheet›
    exact ⟨D₀.sheetPoint j z, by
      rw [ι.toFun_sheetPoint hz, show ι.onSheet j = w from Subtype.ext hw.symm]⟩
  · obtain ⟨w, g⟩ := c
    obtain rfl : w = D.treeRoot R hR := Subtype.ext hc
    have hg : g ∈ R := by
      by_contra hg
      have h : D.step R [] g = g :: [] := D.step_forth (fun _ => hg) (by simp)
      change D.step R [] g ∈ ({[]} : Set (List D.Gate)) at hc'
      rw [h] at hc'
      simp at hc'
    obtain ⟨h, rfl⟩ := hsurj hg
    exact ⟨D₀.linePoint h x, ι.toFun_linePoint (hint h hx)⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- An outermost sheet is pushed empty, fixing a compact set of the root piece. -/
theorem exists_absorb_step {𝒩 : Finset (List D.Gate)} {g : D.Gate} {t : List D.Gate}
    (hw : D.IsReduced R (g :: t)) (ht : t ∈ 𝒩)
    (hmax : ∀ v ∈ 𝒩, v.length ≤ (g :: t).length)
    {S K₀ : Set (D.tree R hR).Point} (hS : IsCompact S) (hSN : S ⊆ region hR 𝒩)
    (hK₀ : IsCompact K₀) (hK₀root : K₀ ⊆ range (F.toTree hR hF).toFun) :
    ∃ (f : Move 𝓘(ℝ, ℂ) P (D.tree R hR).Point) (L : Set (D.tree R hR).Point), IsCompact L ∧
      (∀ x ∈ L, x ∉ K₀ ∧ (x ∈ range (F.toTree hR hF).toFun → (D.tree R hR).height x ≠ 0)) ∧
      (∀ p, ∀ x ∉ L, f.toFun (p, x) = x) ∧
      ∀ p, ∀ x ∈ S, f.toFun (p, x) ∈ region hR ((𝒩 : Set (List D.Gate)) \ {g :: t}) := by
  let Y := D.tree R hR
  let ι := F.toTree hR hF
  set W : Y.Sheet := ⟨g :: t, hw⟩
  set T : Y.Sheet := ⟨t, IsReduced.tail D hw⟩
  set c : Y.Gate := (W, D.mate g)
  have hcI : Y.interval c = D.interval (D.mate g) := rfl
  have hmc : Y.sheet (Y.mate c) = T := Subtype.ext (D.step_back (R := R) g)
  have hWT : W ≠ T := fun h => by
    simpa [W, T] using congrArg (fun v : Y.Sheet => v.1.length) h
  have hWr : W ≠ D.treeRoot R hR := fun h => by
    have := congrArg Subtype.val h
    simp [W, treeRoot] at this
  set Ω : Set ℂ := {z | 0 < z.im} ∪ {z | z.re ∈ Y.interval c}
  set q := Y.gateMap c
  have hqpos : ∀ z : ℂ, 0 < z.im → q z = Y.sheetPoint W z := fun z hz => Y.gateMap_of_pos hz
  have hqneg : ∀ z : ℂ, z.im < 0 → q z = Y.sheetPoint T ((Y.shift c : ℂ) - z) := fun z hz => by
    rw [show q z = _ from Y.gateMap_of_neg hz, hmc]
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const Complex.continuous_im).union
    (isOpen_Ioo.preimage Complex.continuous_re)
  have hinj : InjOn q Ω := by
    intro u hu v hv e
    rcases lt_or_ge 0 u.im with h | h <;> rcases lt_or_ge 0 v.im with h' | h'
    · rw [hqpos u h, hqpos v h'] at e
      exact ((Y.sheetPoint_eq_iff h h').1 e).2
    · rcases h'.eq_or_lt with h'' | h''
      · rw [hqpos u h, show q v = _ from Y.gateMap_of_zero h''] at e
        exact absurd e.symm (Y.linePoint_ne_sheetPoint (hv.resolve_left (by simp [h''])) _ _)
      · rw [hqpos u h, hqneg v h''] at e
        exact absurd ((Y.sheetPoint_eq_iff h (by simpa using h'')).1 e).1 hWT
    · rcases h.eq_or_lt with h'' | h''
      · rw [hqpos v h', show q u = _ from Y.gateMap_of_zero h''] at e
        exact absurd e (Y.linePoint_ne_sheetPoint (hu.resolve_left (by simp [h''])) _ _)
      · rw [hqpos v h', hqneg u h''] at e
        exact absurd ((Y.sheetPoint_eq_iff (by simpa using h'') h').1 e).1.symm hWT
    · exact Y.injOn_param (Sum.inr c) (hu.resolve_left (not_lt.2 h))
        (hv.resolve_left (not_lt.2 h')) e
  have hq : ∀ z ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q z := by
    intro z hz
    by_cases h : z.re ∈ Y.interval c
    · exact Y.isLocalDiffeomorphAt_param (i := Sum.inr c) h
    · have h0 : 0 < z.im := hz.resolve_right h
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (Y.isLocalDiffeomorphAt_param (i := Sum.inl W) h0) ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h0] with u hu
      exact (hqpos u hu).symm
  -- the part outside the smaller region, in coordinates
  set 𝒩' : Set (List D.Gate) := (𝒩 : Set (List D.Gate)) \ {g :: t}
  have hW' : (g :: t) ∉ 𝒩' := fun h => h.2 rfl
  have hline : ∀ x ∈ Y.interval c, Y.linePoint c x ∉ region hR 𝒩' := by
    rintro x hx (⟨v, z, -, -, e⟩ | ⟨c', x', hc1, hc2, hx', e⟩)
    · exact Y.linePoint_ne_sheetPoint hx v z e
    · rcases (Y.linePoint_eq_iff hx hx').1 e with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hW' hc1
      · refine hW' ?_
        have h : D.step R (Y.mate c).1.1 (Y.mate c).2 = g :: t :=
          congrArg (Subtype.val ∘ Prod.fst) (Y.mate_mate c)
        rwa [h] at hc2
  set A := S \ region hR 𝒩'
  have hA : IsCompact A := hS.diff (isOpen_region _)
  have hAq : ∀ p ∈ A, ∃ z ∈ Ω, 0 ≤ z.im ∧ (z.im = 0 → z.re ∈ Y.interval c) ∧ q z = p := by
    rintro p ⟨hpS, hp'⟩
    rcases hSN hpS with ⟨v, z, hv, hz, rfl⟩ | ⟨c', x, hc1, hc2, hx, rfl⟩
    · have hvW : v = W := Subtype.ext <| by_contra fun h => hp' (Or.inl ⟨v, z, ⟨hv, h⟩, hz, rfl⟩)
      subst hvW
      exact ⟨z, Or.inl hz, hz.le, fun h => absurd h hz.ne', hqpos z hz⟩
    · have key : ∀ (c' : Y.Gate) (x : ℝ), c'.1.1 = g :: t → D.step R c'.1.1 c'.2 ∈ 𝒩 →
          x ∈ Y.interval c' →
          ∃ z ∈ Ω, 0 ≤ z.im ∧ (z.im = 0 → z.re ∈ Y.interval c) ∧ q z = Y.linePoint c' x := by
        intro c' x hc' hstep hx
        obtain ⟨v, h⟩ := c'
        obtain rfl : v = W := Subtype.ext hc'
        have hh : h = D.mate g := by
          by_contra hne
          have h1 : D.step R (g :: t) h = h :: g :: t :=
            D.step_forth (fun e => absurd e (List.cons_ne_nil _ _)) fun e => hne <| by
              rw [← D.mate_mate h, show D.mate h = g by simpa using e.symm]
          have h2 := hmax _ hstep
          change (D.step R (g :: t) h).length ≤ _ at h2
          rw [h1] at h2
          simp at h2
        subst hh
        exact ⟨x, Or.inr (by simpa using hx), by simp, fun _ => by simpa using hx,
          (Y.gateMap_of_zero (by simp)).trans (by simp [c])⟩
      by_cases h1 : c'.1.1 = g :: t
      · exact key c' x h1 hc2 hx
      by_cases h2 : D.step R c'.1.1 c'.2 = g :: t
      · have h3 : D.step R (Y.mate c').1.1 (Y.mate c').2 = c'.1.1 := D.step_step hR c'.1.2 c'.2
        rw [← Y.linePoint_mate hx]
        exact key (Y.mate c') _ h2 (h3 ▸ hc1) (Y.shift_sub_mem hx)
      exact absurd (Or.inr ⟨c', x, ⟨hc1, h1⟩, ⟨hc2, h2⟩, hx, rfl⟩) hp'
  have : Nonempty ℂ := ⟨0⟩
  set ψ := invFunOn q Ω
  have hψ : ∀ z ∈ Ω, ψ (q z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  set C := ψ '' A
  have hC : IsCompact C := hA.image_of_continuousOn fun p hp => by
    obtain ⟨z, hz, -, -, rfl⟩ := hAq p hp
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hΩ hinj hz
      (hq z hz)).contMDiffAt.continuousAt.continuousWithinAt
  have hCz : ∀ z ∈ C, z ∈ Ω ∧ 0 ≤ z.im ∧ (z.im = 0 → z.re ∈ Y.interval c) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z, hz, h1, h2, rfl⟩ := hAq p hp
    rw [hψ z hz]
    exact ⟨hz, h1, h2⟩
  -- the line and the outermost sheet avoid the root piece
  have hroot : ∀ z ∈ Ω, 0 ≤ z.im → q z ∉ range ι.toFun := by
    rintro z hz h0 ⟨y, hy⟩
    rcases h0.eq_or_lt with h | h
    · rw [show q z = _ from Y.gateMap_of_zero h.symm] at hy
      have hzI : z.re ∈ Y.interval c := hz.resolve_left (fun h' => absurd h' (by simp [← h]))
      rcases D₀.exists_rep y with ⟨j, u, hu, rfl⟩ | ⟨a, x, hx, rfl⟩
      · rw [ι.toFun_sheetPoint hu] at hy
        exact Y.linePoint_ne_sheetPoint hzI _ _ hy.symm
      · rw [ι.toFun_linePoint hx, Y.linePoint_eq_iff (ι.interval_subset a hx) hzI] at hy
        rcases hy with ⟨e, -⟩ | ⟨e, -⟩
        · exact hWr (congrArg Prod.fst e)
        · rw [ι.mate_onGate] at e
          exact hWr (congrArg Prod.fst e)
    · rw [hqpos z h] at hy
      rcases D₀.exists_rep y with ⟨j, u, hu, rfl⟩ | ⟨a, x, hx, rfl⟩
      · rw [ι.toFun_sheetPoint hu] at hy
        exact hWr ((Y.sheetPoint_eq_iff hu h).1 hy).1.symm
      · rw [ι.toFun_linePoint hx] at hy
        exact Y.linePoint_ne_sheetPoint (ι.interval_subset a hx) _ _ hy
  obtain ⟨f, B, hB, hBΩ, hBK, hfB, hfC, hfneg⟩ := exists_push_down (P := P) (Y.lo_lt_hi c) hC
    (fun z hz => (hCz z hz).2.1) (fun z hz => (hCz z hz).2.2) (K := q ⁻¹' K₀) fun x hx => by
      have hxΩ : (x : ℂ) ∈ Ω := Or.inr (by simpa [interval] using hx)
      exact ((hq _ hxΩ).contMDiffAt.continuousAt).eventually
        (hK₀.isClosed.isOpen_compl.mem_nhds fun h =>
          hroot _ hxΩ (by simp) (hK₀root h))
  obtain ⟨f', hf', hf'B⟩ := Move.exists_implantOn hΩ hinj hq f hB hBΩ hfB
  refine ⟨f', q '' B, hB.image_of_continuousOn fun z hz =>
    (hq z (hBΩ hz)).contMDiffAt.continuousAt.continuousWithinAt, ?_, hf'B, fun p x hx => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨fun h => hroot z (hBΩ hz) (hBK z hz h).le (hK₀root h), fun hr h0 => ?_⟩
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [hqneg z h, Y.height_sheetPoint (by simpa using h)] at h0
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub] at h0
      linarith
    · exact hroot z (hBΩ hz) h.ge hr
    · exact hroot z (hBΩ hz) h.le hr
  · by_cases hxq : x ∈ q '' Ω
    · obtain ⟨z, hz, rfl⟩ := hxq
      rw [hf' p z hz]
      have hlow : (f.toFun (p, z)).im < 0 := by
        by_cases hzC : z ∈ C
        · exact (hfC p z hzC).1
        refine hfneg p z ?_
        have hin : q z ∈ region hR 𝒩' := by_contra fun h => hzC ⟨q z, ⟨hx, h⟩, hψ z hz⟩
        rcases lt_trichotomy z.im 0 with h | h | h
        · exact h
        · rw [show q z = _ from Y.gateMap_of_zero h] at hin
          exact absurd hin (hline _ (hz.resolve_left (fun h' => absurd h' (by simp [h]))))
        · rw [hqpos z h] at hin
          rcases hin with ⟨v, u, hv, hu, e⟩ | ⟨c', x', -, -, hx', e⟩
          · exact absurd hv (by rw [← ((Y.sheetPoint_eq_iff h hu).1 e).1]; exact hW')
          · exact absurd e.symm (Y.linePoint_ne_sheetPoint hx' _ _)
      rw [hqneg _ hlow]
      refine Or.inl ⟨T, _, ⟨ht, fun e => ?_⟩, by simpa using hlow, rfl⟩
      simpa [T] using congrArg List.length (mem_singleton_iff.1 e)
    · rw [hf'B p x fun h => hxq (image_mono hBΩ h)]
      by_contra h
      obtain ⟨z, hz, -, -, rfl⟩ := hAq x ⟨hx, h⟩
      exact hxq (mem_image_of_mem q hz)

/-- A compact set of the tree covering is moved into the root piece, fixing a compact set of the
root piece and the gates of the root piece. -/
theorem exists_absorb [Nonempty D₀.Sheet] (hsurj : R ⊆ range F.onGate)
    (hint : ∀ g, D.interval (F.onGate g) ⊆ D₀.interval g)
    {S K₀ : Set (D.tree R hR).Point} (hS : IsCompact S) (hK₀ : IsCompact K₀)
    (hK₀root : K₀ ⊆ range (F.toTree hR hF).toFun) :
    ∃ (f : Move 𝓘(ℝ, ℂ) P (D.tree R hR).Point) (L : Set (D.tree R hR).Point), IsCompact L ∧
      (∀ x ∈ L, x ∉ K₀ ∧ (x ∈ range (F.toTree hR hF).toFun → (D.tree R hR).height x ≠ 0)) ∧
      (∀ p, ∀ x ∉ L, f.toFun (p, x) = x) ∧
      ∀ p, ∀ x ∈ S, f.toFun (p, x) ∈ range (F.toTree hR hF).toFun := by
  classical
  obtain ⟨𝒩, h0, hcl, hSN⟩ := exists_finset_region hS
  induction h : 𝒩.card using Nat.strong_induction_on generalizing 𝒩 S with
  | _ n ih =>
    subst h
    by_cases hroot : ∀ v ∈ 𝒩, v = []
    · refine ⟨Move.refl _ P _, ∅, isCompact_empty, fun x hx => hx.elim, fun _ _ _ => rfl,
        fun p x hx => region_subset_range hsurj hint (region_mono (fun v hv => hroot v hv)
          (hSN hx))⟩
    push Not at hroot
    obtain ⟨v₀, hv₀, hv₀'⟩ := hroot
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image 𝒩 List.length ⟨v₀, hv₀⟩
    obtain ⟨g, t, rfl⟩ := List.exists_cons_of_ne_nil (l := w) fun e => hv₀' <|
      List.eq_nil_of_length_eq_zero (by have := hmax v₀ hv₀; simpa [e] using this)
    have hlt : (𝒩.erase (g :: t)).card < 𝒩.card := Finset.card_erase_lt_of_mem hw
    have h0' : [] ∈ 𝒩.erase (g :: t) := Finset.mem_erase.2 ⟨(List.cons_ne_nil _ _).symm, h0⟩
    have hcl' : ∀ v ∈ 𝒩.erase (g :: t), v.tail ∈ 𝒩.erase (g :: t) := by
      intro v hv
      obtain ⟨-, hv⟩ := Finset.mem_erase.1 hv
      refine Finset.mem_erase.2 ⟨fun e => ?_, hcl v hv⟩
      have h1 := hmax v hv
      have h2 : v.tail.length = (g :: t).length := congrArg List.length e
      simp only [List.length_tail, List.length_cons] at h1 h2
      omega
    by_cases hred : D.IsReduced R (g :: t)
    · obtain ⟨f₁, L₁, hL₁, hL₁K, hf₁, hf₁S⟩ :=
        exists_absorb_step (P := P) hred (hcl _ hw) hmax hS hSN hK₀ hK₀root
      have hS' : IsCompact ((fun x => f₁.toFun (0, x)) '' S) :=
        hS.image (f₁.contMDiff_toFun.continuous.comp (continuous_const.prodMk continuous_id))
      obtain ⟨f₂, L₂, hL₂, hL₂K, hf₂, hf₂S⟩ := ih _ hlt hS' (𝒩.erase (g :: t)) h0' hcl'
        (by
          rintro _ ⟨x, hx, rfl⟩
          simpa using hf₁S 0 x hx) rfl
      refine ⟨f₂.mul (f₁.comap (fun _ => 0) contDiff_const), L₁ ∪ L₂, hL₁.union hL₂,
        fun x hx => hx.elim (hL₁K x) (hL₂K x), fun p x hx => ?_,
        fun p x hx => hf₂S p _ ⟨x, hx, rfl⟩⟩
      rw [mem_union, not_or] at hx
      change f₂.toFun (p, f₁.toFun (0, x)) = x
      rw [hf₁ 0 x hx.1, hf₂ p x hx.2]
    · refine ih _ hlt hS (𝒩.erase (g :: t)) h0' hcl' (fun x hx => ?_) rfl
      rcases hSN hx with ⟨v, z, hv, hz, rfl⟩ | ⟨c, y, hc, hc', hy, rfl⟩
      · exact Or.inl ⟨v, z, Finset.mem_erase.2 ⟨fun e => hred (e ▸ v.2), hv⟩, hz, rfl⟩
      · exact Or.inr ⟨c, y, Finset.mem_erase.2 ⟨fun e => hred (e ▸ c.1.2), hc⟩,
          Finset.mem_erase.2 ⟨fun e => hred (e ▸ IsReduced.step D c.1.2 c.2), hc'⟩, hy, rfl⟩

end StableMappingClass.EarleEells.GateData
