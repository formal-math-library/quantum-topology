import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingExists
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique.PuncturedMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.FreeGenerators
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.RetractionGroup

/-!
# Markings of a splitting and of its stabilisation from the punctured torus of the handle

Standard generators that fit the punctured torus of the handle mark the stabilised splitting with
the handle first. Retracted to the old surface the other pairs mark the old splitting, one of
them crossing positively there, and the words of the new marking, rotated by one pair, are the
stabilised old words.

## Main results

* `Canon.CassonHeegaard.IsHandleChart.exists_markings`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient (mk)
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

namespace Canon.CassonHeegaard

/-- A loop based along a path, moved along that path, is the loop. -/
theorem equivOfPath_fromPath_conj {X : Type*} [TopologicalSpace X] {x y : X} (w : Path x y)
    (c : Path y y) :
    fundamentalGroupMulEquivOfPath w (fromPath (mk ((w.trans c).trans w.symm))) =
      fromPath (mk c) := by
  have e : fromPath (mk ((w.trans c).trans w.symm)) =
      fundamentalGroupMulEquivOfPath w.symm (fromPath (mk c)) := by
    show _ = fromPath (mk (w.symm.symm.trans (c.trans w.symm)))
    rw [Path.symm_symm]
    exact congrArg fromPath (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.transAssoc w c w.symm⟩)
  rw [e, equivOfPath_symm, MulEquiv.apply_symm_apply]

/-- In the free generators of one more handle the words of rotated generators stabilise. -/
theorem exists_freeEquiv_words {g : ℕ} {G π π' : Type*} [Group G] [Group π] [Group π']
    {A B : Fin (g + 1) → G} (hgen : CharacterVariety.IsStandardSurfaceGenerators A B)
    {i : G →* π'} (hi : Surjective i) (e : FreeGroup (Fin g) ≃* π)
    (e' : π' ≃* FreeGroup (Fin (g + 1))) (j : π →* π') (z : Fin g × Fin 2 → π)
    (hz : ∀ p : Fin g × Fin 2, i (![A p.1.succ, B p.1.succ] p.2) = j (z p))
    {k : Fin 2} (hk : ∀ s, s ≠ k → i (![A 0, B 0] s) = 1) :
    ∃ L : FreeGroup (Fin (g + 1)) ≃* π',
      (∀ p : Fin g × Fin 2, L.symm (i (![A p.1.succ, B p.1.succ] p.2)) =
        FreeGroup.map Fin.castSucc (e.symm (z p))) ∧
      L.symm (i (![A 0, B 0] k)) = FreeGroup.of (Fin.last g) := by
  obtain ⟨L, hL, hlast⟩ := exists_freeEquiv_succ e e' j (ℓ := i (![A 0, B 0] k)) <| by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, rfl⟩ := hi x
    obtain ⟨u, rfl⟩ := hgen.surjective y
    suffices (i.comp (FreeGroup.lift fun p : Fin (g + 1) × Fin 2 =>
        ![A p.1, B p.1] p.2)).range ≤ Subgroup.closure (range j ∪ {i (![A 0, B 0] k)}) from
      this ⟨u, rfl⟩
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨⟨l, s⟩, rfl⟩, rfl⟩
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, SetLike.mem_coe]
    induction l using Fin.cases with
    | zero =>
      by_cases hs : s = k
      · exact Subgroup.subset_closure (Or.inr (by rw [hs]; rfl))
      · rw [hk s hs]; exact one_mem _
    | succ l => exact Subgroup.subset_closure (Or.inl ⟨_, (hz (l, s)).symm⟩)
  refine ⟨L, fun p => ?_, by rw [← hlast, MulEquiv.symm_apply_apply]⟩
  rw [MulEquiv.symm_apply_eq, hL, MulEquiv.apply_symm_apply, hz]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V U' V' : Set M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The crossing clause of a marking for two loops at a point. -/
def HasCrossing (o : ManifoldOrientation (𝓡 3) M) (U V : Set M) {y : ↥(U ∩ V)}
    (a b : FundamentalGroup ↥(U ∩ V) y) : Prop :=
  ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (p q : Path y y),
    IsOpenEmbedding ψ ∧ IsTopologicallyOrientationPreserving (standardOrientation 3) o ψ ∧
    ψ ⁻¹' U = {v | v 2 ≤ 0} ∧ ψ ⁻¹' V = {v | 0 ≤ v 2} ∧ ψ 0 = y ∧
    fromPath (mk p) = a ∧ fromPath (mk q) = b ∧
    InjOn p {t | t ≠ 1} ∧ InjOn q {t | t ≠ 1} ∧ range p ∩ range q = {y} ∧
    ∀ᶠ t : I in 𝓝[≠] 0,
      (∃ s > 0, (p t : M) = ψ (EuclideanSpace.single 0 s)) ∧
      (∃ s < 0, (p (σ t) : M) = ψ (EuclideanSpace.single 0 s)) ∧
      (∃ s > 0, (q t : M) = ψ (EuclideanSpace.single 1 s)) ∧
      (∃ s < 0, (q (σ t) : M) = ψ (EuclideanSpace.single 1 s))

/-- Loops along the axes of a positive plane cross as a marking asks. -/
theorem hasCrossing_of_isPositiveAt {h : IsHeegaardSplitting g U V} {y : ↥(U ∩ V)}
    (p q : Path y y) {f : ℂ → ↥(U ∩ V)} (hf : IsOpenEmbedding f)
    (hpos : (sideOrientation o h).IsPositiveAt f 0) (hf0 : f 0 = y)
    (hax : ∀ᶠ t : I in 𝓝[≠] 0,
      (∃ s : ℝ, 0 < s ∧ p t = f s) ∧ (∃ s : ℝ, s < 0 ∧ p (σ t) = f s) ∧
      (∃ s : ℝ, 0 < s ∧ q t = f (s * Complex.I)) ∧
      ∃ s : ℝ, s < 0 ∧ q (σ t) = f (s * Complex.I))
    (hp : InjOn p {t | t ≠ 1}) (hq : InjOn q {t | t ≠ 1}) (hpq : range p ∩ range q = {y}) :
    HasCrossing o U V (fromPath (mk p)) (fromPath (mk q)) := by
  obtain ⟨ψ, hψ, -, hψ0, hψt⟩ :=
    exists_isSideChart_crossing p q hf hpos hf0 hax isOpen_univ (mem_univ _)
  exact ⟨ψ, p, q, hψ.isOpenEmbedding, hψ.orientation, hψ.preimage_left, hψ.preimage_right, hψ0,
    rfl, rfl, hp, hq, hpq, hψt⟩

namespace IsHandleChart

/-- The retraction takes a crossing pair of the punctured torus of the handle to loops crossing
positively on the old surface. -/
theorem exists_crossing_map (hφ : IsHandleChart o U V U' V' φ) (h : IsHeegaardSplitting g U V)
    (h' : IsHeegaardSplitting (g + 1) U' V') {e : Circle × Circle → ↥(U' ∩ V')}
    (hcov : ∀ x : ↥(U' ∩ V'), (x : M) ∈ φ '' unknottedHandle →
      x ∈ e '' {z | (z, (0 : ℝ)) ∈ farTorus})
    (hpos : (sideOrientation o h').IsPositiveAt (e ∘ torusChart) 0)
    {r : C(↥(U' ∩ V'), ↥(U ∩ V))}
    (hr : ∀ x : ↥(U' ∩ V'), (x : M) ∉ φ '' unknottedHandle → (r x : M) = x)
    {a b : FundamentalGroup ↥(U' ∩ V') (e torusBase)} (hab : IsCrossingPair e a b) :
    ∃ (y : ↥(U' ∩ V')) (d : Path (e torusBase) y),
      HasCrossing o U V (FundamentalGroup.map r y (fundamentalGroupMulEquivOfPath d a))
        (FundamentalGroup.map r y (fundamentalGroupMulEquivOfPath d b)) := by
  obtain ⟨y, p', q', d, f, hpa, hqb, hoff, hpi, hqi, hpq', hf, hf0, hax, hiff⟩ := hab
  refine ⟨y, d, ?_⟩
  rw [← hpa, ← hqb, equivOfPath_fromPath_conj, equivOfPath_fromPath_conj]
  have hrp : ∀ t, (r (p' t) : M) = p' t := fun t => hr _ fun hK => (hoff t).1 (hcov _ hK)
  have hrq : ∀ t, (r (q' t) : M) = q' t := fun t => hr _ fun hK => (hoff t).2 (hcov _ hK)
  have hyK : (y : M) ∈ (φ '' unknottedHandle)ᶜ := fun hK =>
    (hoff 0).1 (p'.source.symm ▸ hcov y hK)
  obtain ⟨ψ, hψ, hψK, hψ0, hψt⟩ := exists_isSideChart_crossing p' q' hf
    ((hiff (sideOrientation o h')).1 hpos) hf0
    (hax.mono fun t ⟨h1, ⟨s, hs, h2⟩, h3, ⟨s', hs', h4⟩⟩ =>
      ⟨h1, ⟨-s, neg_lt_zero.2 hs, h2⟩, h3, -s', neg_lt_zero.2 hs', h4⟩)
    hφ.isCompact_handle.isClosed.isOpen_compl hyK
  have hψ' := hφ.isSideChart_old_of_disjoint h.isClosed_right hψ
    (subset_compl_iff_disjoint_right.1 hψK)
  refine ⟨ψ, p'.map r.continuous, q'.map r.continuous, hψ'.isOpenEmbedding, hψ'.orientation,
    hψ'.preimage_left, hψ'.preimage_right, ?_, rfl, rfl, fun s hs t ht e' => hpi hs ht ?_,
    fun s hs t ht e' => hqi hs ht ?_, ?_, ?_⟩
  · rw [hψ0, hr y hyK]
  · exact Subtype.ext ((hrp s).symm.trans ((congrArg Subtype.val e').trans (hrp t)))
  · exact Subtype.ext ((hrq s).symm.trans ((congrArg Subtype.val e').trans (hrq t)))
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩)
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    have hst : q' t = p' s :=
      Subtype.ext ((hrq t).symm.trans ((congrArg Subtype.val ht).trans (hrp s)))
    exact congrArg r (hpq'.le ⟨⟨s, rfl⟩, t, hst⟩)
  · filter_upwards [hψt] with t ⟨⟨s1, e1, e1'⟩, ⟨s2, e2, e2'⟩, ⟨s3, e3, e3'⟩, s4, e4, e4'⟩
    exact ⟨⟨s1, e1, (hrp t).trans e1'⟩, ⟨s2, e2, (hrp _).trans e2'⟩,
      ⟨s3, e3, (hrq t).trans e3'⟩, s4, e4, (hrq _).trans e4'⟩

/-- The punctured torus of the handle gives markings whose words stabilise after a rotation of the
pairs. -/
theorem exists_markings (hφ : IsHandleChart o U V U' V' φ) (h : IsHeegaardSplitting g U V)
    (h' : IsHeegaardSplitting (g + 1) U' V') {e : Circle × Circle → ↥(U' ∩ V')}
    (he : IsOpenEmbedding fun z : (punctureᶜ : Set (Circle × Circle)) => e z)
    (hcov : ∀ x : ↥(U' ∩ V'), (x : M) ∈ φ '' unknottedHandle →
      x ∈ e '' {z | (z, (0 : ℝ)) ∈ farTorus})
    (hend : (e (Circle.exp 1, Circle.exp 1) : M) ∉ φ '' unknottedHandle)
    (hpos : (sideOrientation o h').IsPositiveAt (e ∘ torusChart) 0)
    (hloops : ∀ p q : Path (e torusBase) (e torusBase),
      (∀ t : I, p t = e (Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi)) →
      (∀ t : I, q t = e (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t))) →
      (∀ t, (p t : M) ∈ range φ) ∧ (∀ t, (q t : M) ∈ range φ) ∧
      HasCrossing o U' V' (fromPath (Path.Homotopic.Quotient.mk p))
        (fromPath (Path.Homotopic.Quotient.mk q)) ∧
      FundamentalGroup.map ⟨Set.inclusion inter_subset_right,
        continuous_inclusion inter_subset_right⟩ _ (fromPath (Path.Homotopic.Quotient.mk p)) =
          (1 : FundamentalGroup V' (Set.inclusion inter_subset_right (e torusBase))) ∧
      FundamentalGroup.map ⟨Set.inclusion inter_subset_left,
        continuous_inclusion inter_subset_left⟩ _ (fromPath (Path.Homotopic.Quotient.mk q)) =
          (1 : FundamentalGroup U' (Set.inclusion inter_subset_left (e torusBase))))
    (hup : ∀ (x : ↥(U' ∩ V')) (x' : ↥(U ∩ V)), (x : M) = x' →
      x ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus} →
      ∃ j : FundamentalGroup V (Set.inclusion inter_subset_right x') →*
          FundamentalGroup V' (Set.inclusion inter_subset_right x),
        ∀ (c : Path x x) (c' : Path x' x'), (∀ t, (c t : M) = c' t) →
          (∀ t, c t ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus}) →
          j (FundamentalGroup.map ⟨Set.inclusion inter_subset_right,
            continuous_inclusion inter_subset_right⟩ _ (fromPath (Path.Homotopic.Quotient.mk c'))) =
          FundamentalGroup.map ⟨Set.inclusion inter_subset_right,
            continuous_inclusion inter_subset_right⟩ _ (fromPath (Path.Homotopic.Quotient.mk c))) :
    ∃ (m : HeegaardMarking o g U V) (m' : HeegaardMarking o (g + 1) U' V'),
      m'.leftWord ∘ Prod.map (finRotate (g + 1)) id = stabiliseLeft m.leftWord ∧
      m'.rightWord ∘ Prod.map (finRotate (g + 1)) id = stabiliseRight m.rightWord := by
  obtain ⟨f'⟩ := h'.nonempty_homeomorph_surface
  obtain ⟨a, b, hgen, hpq, hout, hcr⟩ :=
    hasTorusGenerators_of_isOpenEmbedding f' g.succ_pos he
  obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hpq 0 rfl
  obtain ⟨hpφ, hqφ, hc0, hp1, hq1⟩ := hloops p q hpt hqt
  obtain ⟨r, hr, hr'⟩ := hφ.exists_retraction h.isClosed_right
  set x₁ := e (Circle.exp 1, Circle.exp 1) with hx₁
  have hmem : ∀ t : I, (diagonalArc t).1 ∈ (punctureᶜ : Set (Circle × Circle)) := fun t =>
    compl_image_ball_subset (by norm_num) (outerTorus_eq.le (diagonalArc_mem_outerTorus t))
  let w : Path (e torusBase) x₁ :=
    ⟨⟨fun t => e (diagonalArc t).1,
      (continuousOn_iff_continuous_domRestrict.2 he.continuous).comp_continuous
      (by unfold diagonalArc; fun_prop) hmem⟩, congrArg e (by simp [diagonalArc, torusBase]),
      congrArg e (by simp [diagonalArc])⟩
  have hx₁far : x₁ ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus} := by
    rintro ⟨z, hz, hze⟩
    have hz' : z = (Circle.exp 1, Circle.exp 1) := injOn_iff_injective.2 he.injective
      (compl_image_ball_subset (by norm_num) (outerTorus_eq.le (mem_outerTorus_of_mem_farTorus hz)))
      (by simpa [diagonalArc] using hmem 1) hze
    exact segment_notMem_farTorus 1 (by norm_num; exact hz' ▸ hz)
  set T := fundamentalGroupMulEquivOfPath w
  have hold : ∀ j : Fin g × Fin 2, ∃ c : Path x₁ x₁,
      (∀ t, c t ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus}) ∧
        T (![a j.1.succ, b j.1.succ] j.2) = fromPath (Path.Homotopic.Quotient.mk c) := by
    intro j
    obtain ⟨x, w', c, hw, hc, hce⟩ := hout j.1.succ (by simp) j.2
    obtain rfl : x = x₁ := by rw [← w'.target, hw]; simp [diagonalArc, hx₁]
    obtain rfl : w' = w := Path.ext (funext hw)
    exact ⟨c, hc, by rw [← hce]; exact equivOfPath_fromPath_conj _ c⟩
  choose C hC hCT using hold
  have hsame : ∀ {x : ↥(U' ∩ V')}, x ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus} → (r x : M) = x :=
    fun {x} hx => hr x fun hK => hx (hcov x hK)
  set R := FundamentalGroup.map r x₁
  have hkill : ∀ {l : Path (e torusBase) (e torusBase)}, (∀ t, (l t : M) ∈ range φ) →
      R (T (fromPath (Path.Homotopic.Quotient.mk l))) = 1 := fun {l} hl => by
    rw [map_equivOfPath]
    exact (congrArg _ (hφ.map_retraction_eq_one hr' l hl)).trans (map_one _)
  have hgenT : CharacterVariety.IsStandardSurfaceGenerators (T ∘ a) (T ∘ b) :=
    hgen.map (f := T.toMonoidHom) T.bijective
  -- the retracted generators of the old surface
  have hrot : ∀ i : Fin g, finRotate (g + 1) i.castSucc = i.succ := fun i => by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  obtain ⟨m₀⟩ := nonempty_heegaardMarking o h
  have := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_inter
  obtain ⟨eP, -⟩ := m₀.generators.exists_mulEquiv_presentedGroup
  have hgenS : CharacterVariety.IsStandardSurfaceGenerators
      (fun i : Fin g => R (T (a i.succ))) (fun i : Fin g => R (T (b i.succ))) := by
    have hl : finRotate (g + 1) (Fin.last g) = 0 := finRotate_last
    simpa only [comp_apply, hrot] using hgenT.rotate.collapse_last
      (hφ.surjective_map_retraction h hr hend)
      ((fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (r x₁) m₀.base)).trans eP.symm)
      (by rw [comp_apply, hl, comp_apply, ← hp]; exact hkill hpφ)
      (by rw [comp_apply, hl, comp_apply, ← hq]; exact hkill hqφ)
  obtain ⟨y, v, hv⟩ : ∃ (y : ↥(U ∩ V)) (v : Path (r x₁) y), ∀ i : Fin g, (i : ℕ) = 0 →
      HasCrossing o U V (fundamentalGroupMulEquivOfPath v (R (T (a i.succ))))
        (fundamentalGroupMulEquivOfPath v (R (T (b i.succ)))) := by
    rcases g with _ | n
    · exact ⟨_, Path.refl _, fun i => i.elim0⟩
    obtain ⟨y, d, hd⟩ :=
      hφ.exists_crossing_map h h' hcov hpos hr (hcr (0 : Fin (n + 1)).succ (by simp))
    refine ⟨r y, (w.symm.trans d).map r.continuous, fun i hi => ?_⟩
    obtain rfl : i = 0 := Fin.ext hi
    rw [← map_equivOfPath, ← map_equivOfPath]
    simpa only [equivOfPath_trans, equivOfPath_symm, MulEquiv.symm_apply_apply, T] using hd
  -- free generators of the four handlebodies
  let iU : C(↥(U ∩ V), U) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let iV : C(↥(U ∩ V), V) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  let iU' : C(↥(U' ∩ V'), U') := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let iV' : C(↥(U' ∩ V'), V') := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  obtain ⟨eU⟩ := h.isHandlebody_left.nonempty_mulEquiv_freeGroup (iU (r x₁))
  obtain ⟨eV⟩ := h.isHandlebody_right.nonempty_mulEquiv_freeGroup (iV (r x₁))
  obtain ⟨eU'⟩ := h'.isHandlebody_left.nonempty_mulEquiv_freeGroup (iU' x₁)
  obtain ⟨eV'⟩ := h'.isHandlebody_right.nonempty_mulEquiv_freeGroup (iV' x₁)
  have hkU : FundamentalGroup.map iU' x₁ (T (b 0)) = 1 := by
    rw [← hq, map_equivOfPath]
    exact (congrArg _ hq1).trans (map_one _)
  have hkV : FundamentalGroup.map iV' x₁ (T (a 0)) = 1 := by
    rw [← hp, map_equivOfPath]
    exact (congrArg _ hp1).trans (map_one _)
  let jU := FundamentalGroup.mapOfEq
    (⟨Set.inclusion hφ.subset_left, continuous_inclusion _⟩ : C(U, U'))
    (show Set.inclusion hφ.subset_left (iU (r x₁)) = iU' x₁ from Subtype.ext (hr x₁ hend))
  obtain ⟨jV, hjV⟩ := hup x₁ (r x₁) (hr x₁ hend).symm hx₁far
  have hRC : ∀ j : Fin g × Fin 2, R (T (![a j.1.succ, b j.1.succ] j.2)) =
      fromPath (Path.Homotopic.Quotient.mk ((C j).map r.continuous)) := fun j => by rw [hCT]; rfl
  obtain ⟨LU, hLU, hLU0⟩ := exists_freeEquiv_words hgenT
    (h'.map_inclusion_surjective x₁) eU eU'.symm jU
    (fun j => FundamentalGroup.map iU _ (R (T (![a j.1.succ, b j.1.succ] j.2)))) (fun j => by
      rw [show ![(T ∘ a) j.1.succ, (T ∘ b) j.1.succ] j.2 = T (![a j.1.succ, b j.1.succ] j.2) by
        obtain ⟨i, s⟩ := j; fin_cases s <;> rfl, hRC, hCT]
      exact (mapOfEq_fromPath _ _ (γ := ((C j).map r.continuous).map iU.continuous)
        (δ := (C j).map iU'.continuous) fun t =>
          Subtype.ext (by exact (hsame (hC j t)).symm)).symm)
    (k := 0) (fun s hs => by obtain rfl : s = 1 := (by omega); exact hkU)
  have hsurjV : Surjective (FundamentalGroup.map iV' x₁) := fun z => by
    obtain ⟨z', hz⟩ := h'.symm.map_inclusion_surjective ⟨(x₁ : M), x₁.2.2, x₁.2.1⟩ z
    induction z' using Path.Homotopic.Quotient.ind with | mk γ =>
    exact ⟨fromPath (Path.Homotopic.Quotient.mk
      (γ.map (continuous_inclusion (inter_comm V' U').le))), hz ▸ rfl⟩
  obtain ⟨LV, hLV, hLV0⟩ := exists_freeEquiv_words hgenT hsurjV eV eV'.symm jV
    (fun j => FundamentalGroup.map iV _ (R (T (![a j.1.succ, b j.1.succ] j.2)))) (fun j => by
      rw [show ![(T ∘ a) j.1.succ, (T ∘ b) j.1.succ] j.2 = T (![a j.1.succ, b j.1.succ] j.2) by
        obtain ⟨i, s⟩ := j; fin_cases s <;> rfl, hRC, hCT]
      exact (hjV (C j) ((C j).map r.continuous) (fun t => (hsame (hC j t)).symm) (hC j)).symm)
    (k := 1) (fun s hs => by obtain rfl : s = 0 := (by omega); exact hkV)
  -- the two markings
  let m : HeegaardMarking o g U V :=
    { splitting := h
      base := y
      a := fun i => fundamentalGroupMulEquivOfPath v (R (T (a i.succ)))
      b := fun i => fundamentalGroupMulEquivOfPath v (R (T (b i.succ)))
      generators := hgenS.map (f := (fundamentalGroupMulEquivOfPath v).toMonoidHom)
        (fundamentalGroupMulEquivOfPath v).bijective
      crossing := hv
      freeLeft := eU.trans (fundamentalGroupMulEquivOfPath (v.map iU.continuous))
      freeRight := eV.trans (fundamentalGroupMulEquivOfPath (v.map iV.continuous)) }
  let m' : HeegaardMarking o (g + 1) U' V' :=
    { splitting := h'
      base := e torusBase
      a := a
      b := b
      generators := hgen
      crossing := fun i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        rw [← hp, ← hq]
        exact hc0
      freeLeft := LU.trans (fundamentalGroupMulEquivOfPath (w.map iU'.continuous)).symm
      freeRight := LV.trans (fundamentalGroupMulEquivOfPath (w.map iV'.continuous)).symm }
  have hgen' : ∀ i : Fin (g + 1), ∀ s : Fin 2,
      T (![a i, b i] s) = ![(T ∘ a) i, (T ∘ b) i] s := fun i s => by fin_cases s <;> rfl
  have hml : ∀ j : Fin g × Fin 2, m.leftWord j =
      eU.symm (FundamentalGroup.map iU _ (R (T (![a j.1.succ, b j.1.succ] j.2)))) :=
      fun ⟨i, s⟩ => by
    show eU.symm ((fundamentalGroupMulEquivOfPath (v.map iU.continuous)).symm
      (FundamentalGroup.map iU y _)) = _
    rw [show ![m.a i, m.b i] s =
        fundamentalGroupMulEquivOfPath v (R (T (![a i.succ, b i.succ] s))) by
      fin_cases s <;> rfl, map_equivOfPath, MulEquiv.symm_apply_apply]
  have hmr : ∀ j : Fin g × Fin 2, m.rightWord j =
      eV.symm (FundamentalGroup.map iV _ (R (T (![a j.1.succ, b j.1.succ] j.2)))) :=
      fun ⟨i, s⟩ => by
    show eV.symm ((fundamentalGroupMulEquivOfPath (v.map iV.continuous)).symm
      (FundamentalGroup.map iV y _)) = _
    rw [show ![m.a i, m.b i] s =
        fundamentalGroupMulEquivOfPath v (R (T (![a i.succ, b i.succ] s))) by
      fin_cases s <;> rfl, map_equivOfPath, MulEquiv.symm_apply_apply]
  have hml' : ∀ i s, m'.leftWord (i, s) =
      LU.symm (FundamentalGroup.map iU' x₁ (![(T ∘ a) i, (T ∘ b) i] s)) := fun i s => by
    rw [← hgen', map_equivOfPath]
    rfl
  have hmr' : ∀ i s, m'.rightWord (i, s) =
      LV.symm (FundamentalGroup.map iV' x₁ (![(T ∘ a) i, (T ∘ b) i] s)) := fun i s => by
    rw [← hgen', map_equivOfPath]
    rfl
  refine ⟨m, m', eq_stabiliseLeft (fun i s => ?_) ?_ ?_, eq_stabiliseRight (fun i s => ?_) ?_ ?_⟩
  all_goals simp only [comp_apply, Prod.map_apply, id, hrot, finRotate_last, hml', hmr']
  · rw [hml]; exact hLU (i, s)
  · exact hLU0
  · exact (congrArg LU.symm hkU).trans (map_one _)
  · rw [hmr]; exact hLV (i, s)
  · exact (congrArg LV.symm hkV).trans (map_one _)
  · exact hLV0

end IsHandleChart

end Canon.CassonHeegaard

end
