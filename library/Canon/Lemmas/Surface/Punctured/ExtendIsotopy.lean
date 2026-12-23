/-
Isotopies of a punctured surface extend over the punctures.
-/
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Lemmas.Topology.PunctureIsotopy

/-!
# Isotopies of a punctured surface and of its closed surface

Let `ι : S → Sbar` present `S` as the closed surface `Sbar` with finitely many points removed.
Homeomorphisms and isotopies of `S` extend uniquely over these points, and those of `Sbar` which
keep the set of these points restrict to `S`.  So two homeomorphisms of `S` are isotopic exactly
when their extensions are isotopic relative to the punctures.

## Main results

* `Surface.IsPuncturedSurface.exists_homeomorph_extending`: the extension of a homeomorphism.
* `Surface.IsPuncturedSurface.exists_isotopy_extending`: the extension of an isotopy.
* `Surface.IsPuncturedSurface.exists_isotopy_restricting`: the restriction of an isotopy.
* `Surface.IsPuncturedSurface.isotopicRel_of_isotopicB`, `isotopicB_of_isotopicRel`: isotopic
  homeomorphisms.
-/

open Set Topology
open scoped unitInterval

/-- The real dimension of the complex plane is greater than one. -/
theorem Complex.one_lt_rank_real : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat

namespace Surface.IsPuncturedSurface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- The closed surface has a chart at every point. -/
theorem exists_chart_mem_source (h : IsPuncturedSurface ι g n) (q : Sbar) :
    ∃ e : OpenPartialHomeomorph Sbar ℂ, q ∈ e.source := by
  obtain ⟨E, hE, rfl, -⟩ := Teichmuller.exists_chart_of_isPuncturedSurface h (x := q)
    Filter.univ_mem
  exact ⟨(hE.toOpenPartialHomeomorph E).symm, by simp⟩

/-- The punctured surface is dense in the closed surface. -/
theorem dense_range (h : IsPuncturedSurface ι g n) : Dense (range ι) := by
  have := h.1.t2Space
  rw [← compl_compl (range ι)]
  exact PunctureExtension.dense_compl_of_charts Complex.one_lt_rank_real h.2.2.1
    fun q _ => h.exists_chart_mem_source q

/-- A homeomorphism of a punctured surface extends over the punctures. -/
theorem exists_homeomorph_extending (h : IsPuncturedSurface ι g n) (f : S ≃ₜ S) :
    ∃ F : Sbar ≃ₜ Sbar, ∀ x, F (ι x) = ι (f x) := by
  have := h.1.t2Space
  have := h.1.compactSpace
  let a : S ≃ₜ ↥(range ι)ᶜᶜ := h.2.1.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  obtain ⟨F, hF, -⟩ := PunctureExtension.exists_homeomorph_extending_of_charts
    Complex.one_lt_rank_real Complex.one_lt_rank_real h.2.2.1 h.2.2.1
    (fun q _ => h.exists_chart_mem_source q) (fun q _ => h.exists_chart_mem_source q)
    ((a.symm.trans f).trans a)
  refine ⟨F, fun x => (hF (a x)).trans ?_⟩
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

omit [TopologicalSpace S] [TopologicalSpace Sbar] in
/-- A bijection of the closed surface which extends one of the punctured surface keeps the set of
punctures. -/
theorem apply_mem_range_iff {f : S ≃ S} {F : Sbar ≃ Sbar} (hF : ∀ x, F (ι x) = ι (f x))
    {y : Sbar} : F y ∈ range ι ↔ y ∈ range ι := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨f.symm x, F.injective (by rw [hF, f.apply_symm_apply, hx])⟩
  · rintro ⟨x, rfl⟩
    exact ⟨f x, (hF x).symm⟩

/-- **Isotopies extend over the punctures**: an isotopy of the punctured surface which starts at
the restriction of `F` is the restriction of one of the closed surface which starts at `F` and is
constant at the punctures. -/
theorem exists_isotopy_extending (h : IsPuncturedSurface ι g n) {φ : I → S ≃ₜ S}
    (hφ : Continuous fun p : I × S => φ p.1 p.2) {F : Sbar ≃ₜ Sbar}
    (hF : ∀ x, F (ι x) = ι (φ 0 x)) :
    ∃ G : I → Sbar ≃ₜ Sbar, Continuous (fun p : I × Sbar => G p.1 p.2) ∧ G 0 = F ∧
      (∀ t x, G t (ι x) = ι (φ t x)) ∧ ∀ t, ∀ y ∉ range ι, G t y = F y := by
  have := h.1.t2Space
  have := h.1.compactSpace
  obtain ⟨_, _, _⟩ := Teichmuller.topology_of_isPuncturedSurface h
  have hφs := Teichmuller.continuous_symm_family φ hφ
  let a : S ≃ₜ ↥(range ι)ᶜᶜ := h.2.1.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  let Φ : (I × ↥(range ι)ᶜᶜ) ≃ₜ (I × ↥(range ι)ᶜᶜ) :=
    { toFun := fun p => (p.1, a (φ p.1 ((φ 0).symm (a.symm p.2))))
      invFun := fun p => (p.1, a (φ 0 ((φ p.1).symm (a.symm p.2))))
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk (a.continuous.comp (hφ.comp
        (continuous_fst.prodMk (by fun_prop))))
      continuous_invFun := continuous_fst.prodMk (a.continuous.comp ((φ 0).continuous.comp
        (hφs.comp (continuous_fst.prodMk (by fun_prop))))) }
  obtain ⟨G, hG, g0, gQ, gx⟩ := PunctureExtension.exists_isotopy_extending h.2.2.1
    (fun q hq W hW => by
      obtain ⟨e, he⟩ := h.exists_chart_mem_source q
      obtain ⟨U, hU, hUW, hc, -⟩ := PunctureExtension.exists_nhds_isPreconnected_diff
        Complex.one_lt_rank_real h.2.2.1 e hq he hW
      exact ⟨U, hU, hUW, hc⟩) Φ (fun _ => rfl) fun x => by
      show a (φ 0 ((φ 0).symm (a.symm x))) = x
      simp
  refine ⟨fun t => F.trans (G t), hG.comp (continuous_fst.prodMk (F.continuous.comp
    continuous_snd)), ?_, fun t x => ?_, fun t y hy => ?_⟩
  · exact Homeomorph.ext fun y => congrArg (fun k : Sbar ≃ₜ Sbar => k (F y)) g0
  · show G t (F (ι x)) = _
    rw [hF]
    refine (gx t (a (φ 0 x))).trans ?_
    show (a (φ t ((φ 0).symm (a.symm (a (φ 0 x))))) : Sbar) = ι (φ t x)
    rw [a.symm_apply_apply, (φ 0).symm_apply_apply]
    rfl
  · exact gQ t _ fun hy' => hy
      ((apply_mem_range_iff (f := (φ 0).toEquiv) (F := F.toEquiv) hF).1 hy')

/-- **Isotopies which keep the set of punctures restrict** to the punctured surface. -/
theorem exists_isotopy_restricting (h : IsPuncturedSurface ι g n) {G : I → Sbar ≃ₜ Sbar}
    (hG : Continuous fun p : I × Sbar => G p.1 p.2)
    (hr : ∀ t y, G t y ∈ range ι ↔ y ∈ range ι) :
    ∃ φ : I → S ≃ₜ S, Continuous (fun p : I × S => φ p.1 p.2) ∧
      ∀ t x, G t (ι x) = ι (φ t x) := by
  let a : S ≃ₜ range ι := h.2.1.toHomeomorph
  have ha : ∀ y, ι (a.symm y) = y := fun y => congrArg Subtype.val (a.apply_symm_apply y)
  refine ⟨fun t => (a.trans ((G t).subtype fun y => (hr t y).symm)).trans a.symm, ?_,
    fun t x => ?_⟩
  · rw [h.2.1.isInducing.continuous_iff]
    exact (hG.comp (continuous_fst.prodMk (h.2.1.continuous.comp continuous_snd))).congr
      fun p => (ha ⟨G p.1 (ι p.2), (hr _ _).2 (mem_range_self _)⟩).symm
  · exact (ha ⟨G t (ι x), (hr _ _).2 (mem_range_self _)⟩).symm

/-- Homeomorphisms of the closed surface with isotopic restrictions to the punctured surface are
isotopic relative to the punctures. -/
theorem isotopicRel_of_isotopicB (h : IsPuncturedSurface ι g n) {f f' : S ≃ₜ S}
    (hf : f.IsotopicB f') {F F' : Sbar ≃ₜ Sbar} (hF : ∀ x, F (ι x) = ι (f x))
    (hF' : ∀ x, F' (ι x) = ι (f' x)) :
    ∃ G : I → Sbar ≃ₜ Sbar, Continuous (fun p : I × Sbar => G p.1 p.2) ∧ G 0 = F ∧ G 1 = F' ∧
      ∀ t, ∀ y ∉ range ι, G t y = F y := by
  have := h.1.t2Space
  obtain ⟨H⟩ := hf
  obtain ⟨G, hG, g0, gx, gy⟩ := h.exists_isotopy_extending
    (φ := fun t => (H.prop t).homeomorph _) H.continuous (F := F)
    fun x => (hF x).trans (congrArg ι (H.apply_zero x).symm)
  refine ⟨G, hG, g0, Homeomorph.ext fun y => congrFun (Continuous.ext_on h.dense_range
    (G 1).continuous F'.continuous ?_) y, gy⟩
  rintro _ ⟨x, rfl⟩
  exact (gx 1 x).trans ((congrArg ι (H.apply_one x)).trans (hF' x).symm)

/-- Homeomorphisms of the punctured surface are isotopic if their extensions are so through
homeomorphisms which keep the set of punctures. -/
theorem isotopicB_of_isotopicRel (h : IsPuncturedSurface ι g n) {f f' : S ≃ₜ S}
    {G : I → Sbar ≃ₜ Sbar} (hG : Continuous fun p : I × Sbar => G p.1 p.2)
    (hr : ∀ t y, G t y ∈ range ι ↔ y ∈ range ι) (hf : ∀ x, G 0 (ι x) = ι (f x))
    (hf' : ∀ x, G 1 (ι x) = ι (f' x)) : f.IsotopicB f' := by
  obtain ⟨φ, hφ, hφG⟩ := h.exists_isotopy_restricting hG hr
  exact ⟨{
    toFun := fun p => φ p.1 p.2
    continuous_toFun := hφ
    map_zero_left := fun x => h.2.1.injective ((hφG 0 x).symm.trans (hf x))
    map_one_left := fun x => h.2.1.injective ((hφG 1 x).symm.trans (hf' x))
    prop' := fun t => (φ t).isHomeomorph }⟩

end Surface.IsPuncturedSurface
