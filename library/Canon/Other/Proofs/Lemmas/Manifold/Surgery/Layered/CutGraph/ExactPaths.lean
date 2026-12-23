import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.PathClass

/-!
# Exact paths of cut systems

A step is exact when the curves it keeps stay where they are: a renumbering, or the replacement of
one curve by one missing it or crossing it once. Every class of paths is that of an exact path: an
isotopy moves the curves a little at a time and one after another, and a curve moved inside a band
is replaced in two steps through a parallel which misses the band. An isotopy which never moves
some of the curves gives an exact path keeping them.

## Main definitions

* `CutVertex.ranges x`: the sets of points of the curves;
* `CutVertex.IsExactIn K f`: the class of an exact path through systems containing the curves `K`.

## Main results

* `CutVertex.isExactIn_of_family`: an isotopy keeping `K` is exact in `K`;
* `CutVertex.isExactIn_empty`: every class is exact.
-/

noncomputable section

open Set Function Filter CategoryTheory
open scoped Manifold ContDiff Topology

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {n : ℕ} {x y z : CutVertex n F} {K K' : Set (Set F)}

/-- The sets of points of the curves of a system. -/
def ranges (x : CutVertex n F) : Set (Set F) := Set.range fun i => (x.curve i).range

/-- The same curves, numbered anew. -/
def IsRenumbering (x y : CutVertex n F) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, (x.curve i).range = (y.curve (σ i)).range

/-- A renumbering is an isotopy step. -/
theorem IsRenumbering.isIsotopyStep (h : x.IsRenumbering y) : x.IsIsotopyStep y :=
  let ⟨σ, hσ⟩ := h
  IsIsotopyStep.of_range_eq σ hσ

/-- A renumbering is a step. -/
theorem IsRenumbering.isStep (h : x.IsRenumbering y) : x.IsStep y :=
  .inl (.inl h.isIsotopyStep)

/-- A renumbering may be undone. -/
theorem IsRenumbering.symm (h : x.IsRenumbering y) : y.IsRenumbering x :=
  let ⟨σ, hσ⟩ := h
  ⟨σ.symm, fun i => by rw [hσ (σ.symm i), σ.apply_symm_apply]⟩

/-- The classes of exact paths through systems containing the curves `K`. -/
inductive IsExactIn (K : Set (Set F)) : ∀ {x y : CutVertex n F}, (x ⟶ y) → Prop
  /-- The constant path. -/
  | one (x : CutVertex n F) : K ⊆ x.ranges → IsExactIn K (𝟙 x)
  /-- A renumbering. -/
  | renumber {x y : CutVertex n F} (h : x.IsRenumbering y) :
      K ⊆ x.ranges → K ⊆ y.ranges → IsExactIn K (ofStep h.isStep)
  /-- The replacement of one curve. -/
  | stepAt {x y : CutVertex n F} {i : Fin n} (h : IsStepAt i x y) :
      K ⊆ x.ranges → K ⊆ y.ranges → IsExactIn K (ofStep h.isStep)
  /-- Concatenation. -/
  | comp {x y z : CutVertex n F} {f : x ⟶ y} {g : y ⟶ z} :
      IsExactIn K f → IsExactIn K g → IsExactIn K (f ≫ g)

namespace IsExactIn

variable {f : x ⟶ y}

/-- An exact path in a set is exact in a smaller one. -/
theorem mono (h : IsExactIn K f) (hK : K' ⊆ K) : IsExactIn K' f := by
  induction h with
  | one x h => exact .one x (hK.trans h)
  | renumber h h₁ h₂ => exact .renumber h (hK.trans h₁) (hK.trans h₂)
  | stepAt h h₁ h₂ => exact .stepAt h (hK.trans h₁) (hK.trans h₂)
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂

/-- The ends of an exact path contain the curves kept. -/
theorem subset_ranges (h : IsExactIn K f) : K ⊆ x.ranges ∧ K ⊆ y.ranges := by
  induction h with
  | one x h => exact ⟨h, h⟩
  | renumber _ h₁ h₂ => exact ⟨h₁, h₂⟩
  | stepAt _ h₁ h₂ => exact ⟨h₁, h₂⟩
  | comp _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

/-- The reverse of an exact path is exact. -/
theorem inv (h : IsExactIn K f) : IsExactIn K (Groupoid.inv f) := by
  induction h with
  | one x h =>
    rw [Groupoid.inv_eq_inv, IsIso.inv_id]
    exact .one x h
  | renumber h h₁ h₂ => exact .renumber h.symm h₂ h₁
  | stepAt h h₁ h₂ => exact .stepAt h.symm h₂ h₁
  | comp _ _ ih₁ ih₂ =>
    rw [Groupoid.inv_eq_inv, IsIso.inv_comp, ← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]
    exact ih₂.comp ih₁

end IsExactIn

/-- A disjoint step up to numbering is exact. -/
theorem isExactIn_of_disjoint (i : Fin n) (σ : Equiv.Perm (Fin n))
    (hd : Disjoint (x.curve i).range (y.curve (σ i)).range)
    (hk : ∀ j, j ≠ i → (x.curve j).range = (y.curve (σ j)).range) (h : x.IsStep y)
    (hx : K ⊆ x.ranges) (hy : K ⊆ y.ranges) : IsExactIn K (ofStep h) := by
  obtain ⟨y', hy'⟩ : ∃ y' : CutVertex n F, y'.curve = fun j => y.curve (σ j) := by
    refine ⟨⟨fun j => y.curve (σ j), ⟨fun a b hab => y.isCutSystem.1 (σ.injective.ne hab), ?_⟩,
      fun γ hγ => ?_⟩, rfl⟩
    · rw [σ.surjective.iUnion_comp fun j => (y.curve j).range]
      exact y.isCutSystem.2
    · rw [σ.surjective.iUnion_comp fun j => (y.curve j).range]
      exact y.maximal γ (σ.forall_congr_right.1 hγ)
  have hd' : IsDisjointStepAt i x y' := by
    constructor
    · rwa [hy']
    · intro j hj
      rw [hy']
      exact hk j hj
  have hren : y'.IsRenumbering y := ⟨σ, fun j => by rw [hy']⟩
  have hy'K : K ⊆ y'.ranges := fun S hS => by
    obtain ⟨j, rfl⟩ := hy hS
    exact ⟨σ.symm j, by simp [hy']⟩
  have hd'' : IsStepAt i x y' := .inl hd'
  rw [← ofStep_comp_neutral (h₁ := hd''.isStep) (h₂ := hren.isStep) (h₃ := h) hd'.isNeutralStep
    (.inl hren.isIsotopyStep) (.inr ⟨i, σ, hd, hk⟩)]
  exact (IsExactIn.stepAt hd'' hx hy'K).comp (.renumber hren hy'K hy)

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- One curve moved inside a band missing the others is replaced in two disjoint steps. -/
theorem isExactIn_of_band (o : ManifoldOrientation (𝓡 2) F) (i : Fin n)
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (hcore : (x.curve i).range = (he.parallel 0).range)
    {W : Set F} (hW : IsOpen W) (heW : range e ⊆ W)
    (hother : ∀ j, j ≠ i → Disjoint W (x.curve j).range)
    {w : ℝ} (hw : 0 < w) {g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hg : IsIsotopicToIdIn (𝓡 2) (e '' strip w) g)
    (hx : K ⊆ x.ranges) (hi : (x.curve i).range ∉ K) (h : x.IsStep (x.map g)) :
    IsExactIn K (ofStep h) := by
  obtain ⟨P, hP, hPc⟩ := exists_isIsotopicToIdIn_parallel o hW he heW 0 w
  obtain ⟨p, rfl⟩ := hP.exists_diffeomorph
  have hfix : ∀ j, j ≠ i → p '' (x.curve j).range = (x.curve j).range ∧
      g '' (x.curve j).range = (x.curve j).range := fun j hj =>
    ⟨(image_congr fun a ha => hP.apply_of_notMem fun h => disjoint_left.1 (hother j hj) h ha).trans
      (image_id' _), (image_congr fun a ha => hg.apply_of_notMem fun h =>
        disjoint_left.1 (hother j hj) (heW (image_subset_range _ _ h)) ha).trans (image_id' _)⟩
  have hi' : p '' (x.curve i).range = (he.parallel w).range := by
    rw [hcore, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg Set.range (funext hPc)
  have hd₁ : IsDisjointStepAt i x (x.map p) := by
    refine ⟨?_, fun j hj => by rw [range_map_curve, (hfix j hj).1]⟩
    rw [range_map_curve, hi', hcore]
    exact he.disjoint_parallel hw.ne
  have hd₂ : IsDisjointStepAt i (x.map p) (x.map g) := by
    refine ⟨?_, fun j hj => by rw [range_map_curve, range_map_curve, (hfix j hj).1, (hfix j hj).2]⟩
    rw [range_map_curve, range_map_curve, hi', disjoint_left]
    rw [hcore]
    rintro _ ⟨t, rfl⟩ ⟨_, ⟨s, rfl⟩, hs⟩
    have hmem : g (he.parallel 0 s) ∈ e '' strip w :=
      hg.mapsTo ⟨(s, 0), mk_zero_mem_strip hw s, rfl⟩
    change g (he.parallel 0 s) = he.parallel w t at hs
    rw [hs] at hmem
    obtain ⟨q, hq, hqe⟩ := hmem
    have h2 : q.2 = w := (he.injective_mod q (t, w) hqe).1
    rw [show q ∈ strip w ↔ |q.2| < w from Iff.rfl, h2, abs_of_pos hw] at hq
    exact lt_irrefl _ hq
  have hK : ∀ q : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F,
      (∀ j, j ≠ i → q '' (x.curve j).range = (x.curve j).range) → K ⊆ (x.map q).ranges :=
    fun q hq S hS => by
      obtain ⟨j, rfl⟩ := hx hS
      refine ⟨j, ?_⟩
      show ((x.map q).curve j).range = _
      rw [range_map_curve, hq j]
      rintro rfl
      exact hi hS
  have s₁ : IsStepAt i x (x.map p) := .inl hd₁
  have s₂ : IsStepAt i (x.map p) (x.map g) := .inl hd₂
  rw [← ofStep_comp_neutral (h₁ := s₁.isStep) (h₂ := s₂.isStep) (h₃ := h) hd₁.isNeutralStep
    hd₂.isNeutralStep (.inl (x.isIsotopyStep_map hg.isCompactlyIsotopicToId))]
  exact (IsExactIn.stepAt s₁ hx (hK p fun j hj => (hfix j hj).1)).comp
    (.stepAt s₂ (hK p fun j hj => (hfix j hj).1) (hK g fun j hj => (hfix j hj).2))

/-- A system and nearby ones of a family of isotopies are joined by exact paths keeping the curves
the family keeps. -/
theorem eventually_isExactIn (o : ManifoldOrientation (𝓡 2) F) {Φ : ℝ → (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (x : CutVertex n F) (hx : K ⊆ x.ranges) (hK : ∀ t, ∀ S ∈ K, Φ t '' S = S) (a : ℝ) :
    ∀ᶠ b in 𝓝 a, ∀ h : (x.map (Φ a)).IsStep (x.map (Φ b)), IsExactIn K (ofStep h) := by
  set u := x.map (Φ a) with hu
  -- pairwise disjoint open sets about the curves
  have hsep : ∀ j k : Fin n, j ≠ k →
      ∃ A B : Set F, IsOpen A ∧ IsOpen B ∧ (u.curve j).range ⊆ A ∧ (u.curve k).range ⊆ B ∧
        Disjoint A B := fun j k hjk =>
    SeparatedNhds.of_isCompact_isCompact (u.curve j).isCompact_range (u.curve k).isCompact_range
      (u.isCutSystem.1 hjk)
  choose A B hA hB hjA hkB hAB using hsep
  set O : Fin n → Set F := fun j =>
    ⋂ k, ⋂ h : j ≠ k, A j k h ∩ B k j h.symm with hO
  have hOo : ∀ j, IsOpen (O j) := fun j =>
    isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun h =>
      (hA _ _ _).inter (hB _ _ _)
  have hOj : ∀ j, (u.curve j).range ⊆ O j := fun j =>
    subset_iInter₂ fun k h => subset_inter (hjA _ _ _) (hkB _ _ _)
  have hOd : ∀ j k, j ≠ k → Disjoint (O j) (O k) := fun j k hjk =>
    (hAB j k hjk).mono ((iInter₂_subset k hjk).trans inter_subset_left)
      ((iInter₂_subset j hjk.symm).trans inter_subset_right)
  choose e he hcore heO using fun j => exists_annularBand_subset o (hOo j) (hOj j)
  have hsq := fun j => ((he j).isBandOn (w := 1 / 2) (by norm_num)).isBand_squeezeLine
  have hev : ∀ j, ∀ᶠ b in 𝓝 a, ∃ h, IsIsotopicToIdIn (𝓡 2) (e j '' strip (1 / 2)) h ∧
      ∀ t, h (Φ a (x.curve j t)) = Φ b (x.curve j t) := fun j => by
    obtain ⟨hb, hr⟩ := hsq j
    rw [← hr]
    refine (hb.eventually_exists_isotopy finrank_euclideanSpace_fin
      (Φ := fun p : ℝ × ℝ => Φ p.1 (x.curve j p.2)) (u₀ := a)
      (hΦ.comp (contDiff_fst.contMDiff.prodMk
        ((x.curve j).contMDiff_toFun.comp contDiff_snd.contMDiff)))
      (fun b t => congrArg (Φ b) ((x.curve j).periodic t)) fun t => ?_).mono
        fun b ⟨h, hh, hm, _⟩ => ⟨h, hh, hm⟩
    change _ = e j (t, squeezeLine _ 0)
    rw [show squeezeLine (1 / 2 : ℝ) 0 = 0 by simp [squeezeLine]]
    exact (congrFun (congrArg SimpleClosedCurve.toFun (hcore j)) t).symm
  filter_upwards [eventually_all.2 hev] with b hb h
  classical
  have hmotion : ∀ j, ∃ g : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F,
      IsIsotopicToIdIn (𝓡 2) (e j '' strip (1 / 2)) g ∧
        g '' (u.curve j).range = Φ b '' (x.curve j).range ∧
          ((u.curve j).range ∈ K → ∀ p, g p = p) := by
    intro j
    by_cases hj : (u.curve j).range ∈ K
    · refine ⟨Diffeomorph.refl _ _ _, IsIsotopicToIdIn.id, ?_, fun _ _ => rfl⟩
      have hxj : (x.curve j).range ∈ K := by
        have h1 : Φ a '' (x.curve j).range = Φ a '' (u.curve j).range := by
          rw [hK a _ hj, hu, range_map_curve]
        rwa [(Φ a).injective.image_injective h1]
      rw [Diffeomorph.coe_refl, image_id, hu, range_map_curve, hK a _ hxj, hK b _ hxj]
    · obtain ⟨g, hg, hgc⟩ := hb j
      obtain ⟨φ, rfl⟩ := hg.exists_diffeomorph
      refine ⟨φ, hg, ?_, fun h => absurd h hj⟩
      rw [hu, range_map_curve, image_image]
      simp only [SimpleClosedCurve.range, ← range_comp]
      exact congrArg Set.range (funext hgc)
  choose g hg hgj hgK using hmotion
  have hmove : ∀ j k, j ≠ k → g j '' (u.curve k).range = (u.curve k).range ∧
      g j '' (g k '' (u.curve k).range) = g k '' (u.curve k).range := fun j k hjk => by
    have hO' : ∀ p ∈ O k, g j p = p := fun p hp => (hg j).apply_of_notMem fun h =>
      disjoint_left.1 (hOd j k hjk) (heO j (image_subset_range _ _ h)) hp
    refine ⟨(image_congr fun p hp => hO' p (hOj k hp)).trans (image_id' _),
      (image_congr ?_).trans (image_id' _)⟩
    rintro _ ⟨p, ⟨t, rfl⟩, rfl⟩
    refine hO' _ (heO k (image_subset_range _ (strip (1 / 2)) ((hg k).mapsTo ?_)))
    exact ⟨(t, 0), mk_zero_mem_strip (by norm_num) t,
      congrFun (congrArg SimpleClosedCurve.toFun (hcore k)) t⟩
  -- move the curves one after another
  suffices key : ∀ s : Finset (Fin n), ∃ G : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F,
      IsIsotopicToIdIn (𝓡 2) univ G ∧
      (∀ k, G '' (u.curve k).range =
        if k ∈ s then g k '' (u.curve k).range else (u.curve k).range) ∧
      ∀ hs : u.IsStep (u.map G), IsExactIn K (ofStep hs) by
    obtain ⟨G, hG, hGr, hGx⟩ := key Finset.univ
    have hsame : ∀ k, ((u.map G).curve k).range = ((x.map (Φ b)).curve k).range := fun k => by
      rw [range_map_curve, hGr, if_pos (Finset.mem_univ k), hgj, range_map_curve]
    have hren : (u.map G).IsRenumbering (x.map (Φ b)) := ⟨Equiv.refl _, hsame⟩
    have h₁ : u.IsStep (u.map G) := .inl (.inl (u.isIsotopyStep_map hG.isCompactlyIsotopicToId))
    have hsub : K ⊆ (x.map (Φ b)).ranges := fun S hS => by
      obtain ⟨k, rfl⟩ := hx hS
      exact ⟨k, (range_map_curve x _ k).trans (hK b _ hS)⟩
    rw [← ofStep_comp_neutral (h₁ := h₁) (h₂ := hren.isStep) (h₃ := h)
      (.inl (u.isIsotopyStep_map hG.isCompactlyIsotopicToId)) (.inl hren.isIsotopyStep)
      (.inl ((u.isIsotopyStep_map hG.isCompactlyIsotopicToId).trans hren.isIsotopyStep))]
    exact (hGx h₁).comp (.renumber hren ((hGx h₁).subset_ranges.2) hsub)
  have hKu : K ⊆ u.ranges := fun S hS => by
    obtain ⟨k, rfl⟩ := hx hS
    exact ⟨k, (range_map_curve x _ k).trans (hK a _ hS)⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    refine ⟨Diffeomorph.refl _ _ _, IsIsotopicToIdIn.id, fun k => by simp, fun hs => ?_⟩
    exact .renumber ⟨Equiv.refl _, fun k => by simp⟩ hKu
      fun S hS => let ⟨k, hk⟩ := hKu hS; ⟨k, by simpa using hk⟩
  | insert j s hjs ih =>
    obtain ⟨G, hG, hGr, hGx⟩ := ih
    have hG' : IsIsotopicToIdIn (𝓡 2) univ (G.trans (g j)) :=
      ((hg j).mono (subset_univ _)).comp hG
    have hr' : ∀ k, (G.trans (g j)) '' (u.curve k).range =
        if k ∈ insert j s then g k '' (u.curve k).range else (u.curve k).range := fun k => by
      rw [Diffeomorph.coe_trans, image_comp, hGr]
      by_cases hkj : k = j
      · subst hkj
        simp [hjs]
      · simp only [Finset.mem_insert, hkj, false_or]
        split
        · exact (hmove j k (Ne.symm hkj)).2
        · exact (hmove j k (Ne.symm hkj)).1
    refine ⟨G.trans (g j), hG', hr', fun hs => ?_⟩
    set v := u.map G
    have hv : (v.curve j).range = (u.curve j).range := by rw [range_map_curve, hGr, if_neg hjs]
    have hvw : (v.map (g j)).IsRenumbering (u.map (G.trans (g j))) :=
      ⟨Equiv.refl _, fun k => by simp [v, image_image]⟩
    have h₁ : u.IsStep v := .inl (.inl (u.isIsotopyStep_map hG.isCompactlyIsotopicToId))
    have i₂ := v.isIsotopyStep_map (hg j).isCompactlyIsotopicToId
    have h₂ : v.IsStep (v.map (g j)) := .inl (.inl i₂)
    have hvK := (hGx h₁).subset_ranges.2
    have hwK : K ⊆ (u.map (G.trans (g j))).ranges := fun S hS => by
      obtain ⟨k, rfl⟩ := hKu hS
      refine ⟨k, ?_⟩
      show ((u.map (G.trans (g j))).curve k).range = _
      rw [range_map_curve, hr']
      split
      · rw [image_congr fun p _ => hgK k hS p, image_id']
      · rfl
    have hmid : IsExactIn K (ofStep h₂) := by
      by_cases hj : (u.curve j).range ∈ K
      · have hid : ∀ p, g j p = p := hgK j hj
        refine .renumber ⟨Equiv.refl _, fun k => ?_⟩ hvK fun S hS => ?_
        · simp [image_congr fun p _ => hid p]
        · obtain ⟨k, hk⟩ := hvK hS
          exact ⟨k, by simpa [image_congr fun p _ => hid p] using hk⟩
      · refine isExactIn_of_band o j (he j) ?_ (hOo j) (heO j) (fun k hk => ?_)
          (by norm_num : (0 : ℝ) < 1 / 2) (hg j) hvK (hv.symm ▸ hj) h₂
        · rw [hv, hcore]
        · refine (hOd j k (Ne.symm hk)).mono_right ?_
          rw [range_map_curve, hGr]
          split
          · rintro _ ⟨p, ⟨t, rfl⟩, rfl⟩
            refine heO k (image_subset_range _ (strip (1 / 2)) ((hg k).mapsTo ?_))
            exact ⟨(t, 0), mk_zero_mem_strip (by norm_num) t,
              congrFun (congrArg SimpleClosedCurve.toFun (hcore k)) t⟩
          · exact hOj k
    have hiso := u.isIsotopyStep_map hG.isCompactlyIsotopicToId
    have h₁₂ : u.IsStep (v.map (g j)) := .inl (.inl (hiso.trans i₂))
    rw [← ofStep_comp_neutral (h₁ := h₁₂) (h₂ := hvw.isStep) (h₃ := hs)
        (.inl (hiso.trans i₂)) (.inl hvw.isIsotopyStep)
        (.inl (u.isIsotopyStep_map hG'.isCompactlyIsotopicToId)),
      ← ofStep_comp_neutral (h₁ := h₁) (h₂ := h₂) (h₃ := h₁₂) (.inl hiso) (.inl i₂)
        (.inl (hiso.trans i₂))]
    exact ((hGx h₁).comp hmid).comp (.renumber hvw hmid.subset_ranges.2 hwK)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The systems of a family of isotopies starting at the identity are isotopy steps apart. -/
theorem isIsotopyStep_family {Φ : ℝ → (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => (Φ p.1).symm p.2)
    (h0 : ∀ p, Φ 0 p = p) {C : Set F} (hC : IsCompact C) (hΦC : ∀ t, ∀ p ∉ C, Φ t p = p)
    (x : CutVertex n F) (a b : ℝ) : (x.map (Φ a)).IsIsotopyStep (x.map (Φ b)) := by
  have hend : ∀ t, IsCompactlyIsotopicToId (𝓡 2) (Φ t) := fun t =>
    ⟨fun s => Φ (s * t),
      hΦ.comp (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      hΦ'.comp (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
      fun p => by simpa using h0 p, by simp, C, hC, fun s p hp => hΦC _ p hp⟩
  exact (x.isIsotopyStep_map (hend a)).symm.trans (x.isIsotopyStep_map (hend b))

/-- An isotopy which never moves the curves `K` gives a class exact in `K`. -/
theorem isExactIn_of_family (o : ManifoldOrientation (𝓡 2) F) {Φ : ℝ → (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × F => (Φ p.1).symm p.2)
    (h0 : ∀ p, Φ 0 p = p) {C : Set F} (hC : IsCompact C) (hΦC : ∀ t, ∀ p ∉ C, Φ t p = p)
    (x : CutVertex n F) (hx : K ⊆ x.ranges) (hK : ∀ t, ∀ S ∈ K, Φ t '' S = S) (a b : ℝ)
    (h : (x.map (Φ a)).IsStep (x.map (Φ b))) : IsExactIn K (ofStep h) := by
  set R : ℝ → ℝ → Prop := fun a b =>
    ∀ h : (x.map (Φ a)).IsStep (x.map (Φ b)), IsExactIn K (ofStep h) with hR
  have iso := isIsotopyStep_family hΦ hΦ' h0 hC hΦC x
  have hsymm : ∀ {a b}, R a b → R b a := fun {a b} hab h => (hab h.symm).inv
  have htrans : ∀ {a b c}, R a b → R b c → R a c := fun {a b c} hab hbc h => by
    rw [← ofStep_comp_neutral (h₁ := .inl (.inl (iso a b))) (h₂ := .inl (.inl (iso b c))) (h₃ := h)
      (.inl (iso a b)) (.inl (iso b c)) (.inl (iso a c))]
    exact (hab _).comp (hbc _)
  have hnear := eventually_isExactIn o hΦ x hx hK
  have hclopen : IsClopen {t | R a t} :=
    ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht =>
      (hnear t).mono fun t' h' hc => ht (htrans hc (hsymm h'))),
    isOpen_iff_mem_nhds.2 fun t ht => (hnear t).mono fun t' h' => htrans ht h'⟩
  exact (eq_univ_iff_forall.1 (hclopen.eq_univ ⟨a, (hnear a).self_of_nhds⟩) b :) h

/-- An isotopy supported off the curves `K` gives a class exact in `K`. -/
theorem isExactIn_of_isotopy (o : ManifoldOrientation (𝓡 2) F) {V : Set F} {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) V h) (σ : Equiv.Perm (Fin n))
    (hxy : ∀ i, h '' (x.curve i).range = (y.curve (σ i)).range)
    (hV : ∀ S ∈ K, Disjoint S V) (hx : K ⊆ x.ranges) (s : x.IsStep y) :
    IsExactIn K (ofStep s) := by
  obtain ⟨Φ, hΦ, hΦ', h0, h1, C, hC, hCV, hΦC⟩ := hh
  have hK : ∀ t, ∀ S ∈ K, Φ t '' S = S := fun t S hS =>
    (image_congr fun p hp => hΦC t p fun h => disjoint_left.1 (hV S hS) hp (hCV h)).trans
      (image_id' _)
  have iso := isIsotopyStep_family hΦ hΦ' h0 hC hΦC x 0 1
  have hfam := isExactIn_of_family o hΦ hΦ' h0 hC hΦC x hx hK 0 1 (.inl (.inl iso))
  have r₀ : x.IsRenumbering (x.map (Φ 0)) :=
    ⟨Equiv.refl _, fun i => by simp [image_congr fun p _ => h0 p]⟩
  have r₁ : (x.map (Φ 1)).IsRenumbering y :=
    ⟨σ, fun i => by rw [range_map_curve, ← hxy i, ← h1]⟩
  have hmid : x.IsIsotopyStep (x.map (Φ 1)) := r₀.isIsotopyStep.trans iso
  have hy : K ⊆ y.ranges := fun S hS => by
    obtain ⟨i, rfl⟩ := hx hS
    exact ⟨σ i, (hxy i).symm.trans (h1 ▸ hK 1 _ hS)⟩
  have h₀₁ : x.IsStep (x.map (Φ 1)) := .inl (.inl hmid)
  rw [← ofStep_comp_neutral (h₁ := h₀₁) (h₂ := r₁.isStep) (h₃ := s)
      (.inl hmid) (.inl r₁.isIsotopyStep) (.inl (hmid.trans r₁.isIsotopyStep)),
    ← ofStep_comp_neutral (h₁ := r₀.isStep) (h₂ := .inl (.inl iso)) (h₃ := h₀₁)
      (.inl r₀.isIsotopyStep)
      (.inl iso) (.inl hmid)]
  exact ((IsExactIn.renumber r₀ hx hfam.subset_ranges.1).comp hfam).comp
    (.renumber r₁ hfam.subset_ranges.2 hy)

/-- Every class of paths is the class of an exact path. -/
theorem isExactIn_empty (o : ManifoldOrientation (𝓡 2) F) (f : x ⟶ y) : IsExactIn ∅ f := by
  induction f using PathClass.induction with
  | one x => exact .one x (empty_subset _)
  | @step x y z h f ih =>
    refine .comp ?_ ih
    have e := empty_subset (α := Set F)
    rcases h with (⟨h', σ, hh, hxy⟩ | ⟨i, σ, hd, hk⟩) | ⟨i, hi⟩
    · exact isExactIn_of_isotopy o hh.isIsotopicToIdIn_univ σ hxy (fun S hS => hS.elim) (e _) _
    · exact isExactIn_of_disjoint i σ hd hk _ (e _) (e _)
    · exact .stepAt (i := i) (.inr hi) (e _) (e _)

end Canon.CutVertex
