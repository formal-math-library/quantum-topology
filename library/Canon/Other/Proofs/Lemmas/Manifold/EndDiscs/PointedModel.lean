import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.CapHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Retraction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Manifold.Surface.FiniteType

/-!
# Surfaces of finite type as the standard surface without chosen points

A smooth oriented surface of genus `g` with `p` punctures has an open part which is diffeomorphic,
with its orientation, to the standard surface of genus `g` without any `p` chosen points, and
each compact set of which is fixed by a map of the surface into it.

## Main definitions

* `IsSurfaceOfType.chartedSpace`: plane charts of a surface without boundary circles.

## Main results

* `exists_pointedModel`.
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

open HandlebodyProfile

/-- A compact smooth oriented surface homeomorphic to a surface of genus `g` is diffeomorphic,
with its orientation, to the standard one. -/
theorem exists_bijective_standardSurface {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {g : ℕ} {S : Type} [TopologicalSpace S]
    (hS : IsSurfaceOfType g 0 S) (Θ : M ≃ₜ S) :
    ∃ e : M → Surface g, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧ Bijective e ∧
      IsOrientationPreserving o (StandardCollar.orientation g) e := by
  have hlift : HasSmoothLifts (𝓡 2) ∞ Θ := Θ.injective.hasSmoothLifts
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    Θ.isLocalHomeomorph.chartedSpace Θ.surjective
  have : IsManifold (𝓡 2) ∞ S := hlift.isManifold Θ.isLocalHomeomorph Θ.surjective
  have : T2Space S := Θ.symm.isEmbedding.t2Space
  have : CompactSpace S := Θ.compactSpace
  have hΘ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Θ :=
    hlift.isLocalDiffeomorph Θ.isLocalHomeomorph Θ.surjective
  let D : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S := hΘ.diffeomorphOfBijective Θ.bijective
  have hb : ∀ x, Bijective (differential (𝓡 2) (𝓡 2) D.symm x) := fun x =>
    bijective_differential (D.symm.isLocalDiffeomorph x) (by simp)
  let W : ClosedOrientedManifold 2 :=
    { carrier := S, orientation := o.comap D.symm (D.symm.contMDiff.of_le (by simp)) hb }
  obtain ⟨e, he⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType W (g := g) hS
  refine ⟨e ∘ D, (D.trans e).isLocalDiffeomorph, (D.trans e).bijective, ?_⟩
  refine he.comp ?_ (e.mdifferentiable (by simp)) (D.mdifferentiable (by simp))
  exact (ManifoldOrientation.isOrientationPreserving_comap o D.symm
    (D.symm.contMDiff.of_le (by simp)) hb).symm_diffeomorph

/-- In a connected surface, distinct points are carried to given distinct points by a
diffeomorphism which preserves the orientation. -/
theorem exists_diffeomorph_apply_eq {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) : ∀ {n : ℕ} {P Q : Fin n → M}, Injective P → Injective Q →
      ∃ g : M → M, IsIsotopicToIdIn (𝓡 2) univ g ∧ IsOrientationPreserving o o g ∧
        ∀ i, g (P i) = Q i := by
  intro n
  induction n with
  | zero =>
    exact fun _ _ => ⟨id, IsIsotopicToIdIn.id,
      (IsIsotopicToIdIn.id (U := (univ : Set M))).isCompactlyIsotopicToId.isOrientationPreserving,
      fun i => i.elim0⟩
  | succ n ih =>
    intro P Q hP hQ
    obtain ⟨g, hg, -, hgP⟩ := ih (hP.comp (Fin.castSucc_injective n))
      (hQ.comp (Fin.castSucc_injective n))
    set U : Set M := (range (Q ∘ Fin.castSucc))ᶜ
    have hU : IsOpen U := (finite_range _).isClosed.isOpen_compl
    have hUc : IsPreconnected U := isPreconnected_compl_finite (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank]; simp) (finite_range _)
    have hy : Q (Fin.last n) ∈ U := by
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (hQ hi)
    have hx : g (P (Fin.last n)) ∈ U := by
      rintro ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (hP (hg.bijective.1 ((hgP i).trans hi)))
    obtain ⟨g', hg', hg'x⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hU hUc hx hy
    have hcomp : IsIsotopicToIdIn (𝓡 2) univ (g' ∘ g) := (hg'.mono (subset_univ _)).comp hg
    refine ⟨_, hcomp, hcomp.isCompactlyIsotopicToId.isOrientationPreserving, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact hg'x
    | cast i =>
      show g' (g (P i.castSucc)) = _
      rw [show g (P i.castSucc) = Q i.castSucc from hgP i]
      exact hg'.apply_of_notMem fun h => h ⟨i, rfl⟩

/-- A surface without boundary circles is covered by plane charts. -/
abbrev IsSurfaceOfType.chartedSpace {g : ℕ} {S : Type*} [TopologicalSpace S]
    (hS : IsSurfaceOfType g 0 S) : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
  have hchart : ∀ x : S, ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ e.source :=
    fun x => by
    by_contra hb
    exact hS.boundaryComponents.some.isEmpty.false (ConnectedComponents.mk ⟨x, hb⟩)
  { atlas := range fun x => (hchart x).choose
    chartAt := fun x => (hchart x).choose
    mem_chart_source := fun x => (hchart x).choose_spec
    chart_mem_atlas := fun x => mem_range_self x }

/-- **The pointed model of a surface of finite type.** -/
theorem exists_pointedModel {g p : ℕ} {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) (hF : IsPuncturedClosedSurface g p F)
    {P : Fin p → Surface g} (hP : Injective P) :
    ∃ (U : Opens F) (j : U → Surface g), IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ j ∧ Injective j ∧
      range j = (range P)ᶜ ∧
      IsOrientationPreserving (o.restrict U) (StandardCollar.orientation g) j ∧
      ∀ C : Set F, IsCompact C → C ⊆ U → ∃ r : C(F, U), ∀ x ∈ C, (r x : F) = x := by
  obtain ⟨S, _, hS, V, hV, ⟨h⟩⟩ := hF
  have := hS.orientable.1.t2Space
  have := hS.compactSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S := hS.chartedSpace
  have := hS.orientable.1.secondCountable
  have : T2Space F := h.isEmbedding.t2Space
  have : SecondCountableTopology F := h.isEmbedding.secondCountableTopology
  have : ConnectedSpace (Surface g) := (StandardSurface.isSurfaceOfType g).connectedSpace
  rcases V.eq_empty_or_nonempty with rfl | hne
  · subst hV
    have hu : ((∅ : Finset S) : Set S)ᶜ = univ := by simp
    let Θ : F ≃ₜ S := h.trans ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ S))
    have : CompactSpace F := Θ.symm.compactSpace
    obtain ⟨e, hed, heb, heo⟩ := exists_bijective_standardSurface o hS Θ
    refine ⟨⊤, fun x => e x,
      fun x => ((⊤ : Opens F).isLocalDiffeomorph_val x).comp (g := e) (hg := hed x),
      heb.1.comp Subtype.val_injective, ?_, ?_,
      fun _ _ _ => ⟨⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩, fun _ _ => rfl⟩⟩
    · rw [show range P = ∅ from eq_empty_of_forall_notMem fun x ⟨i, _⟩ =>
        (Fin.cast Finset.card_empty i).elim0, compl_empty]
      exact eq_univ_of_forall fun y => ⟨⟨(heb.2 y).choose, trivial⟩, (heb.2 y).choose_spec⟩
    · exact heo.comp (o.isOrientationPreserving_restrict ⊤)
        (hed.mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
  have : Nonempty ↥V := hne.to_subtype
  obtain ⟨D, c, hD, -⟩ := exists_endSystem o h isOpen_univ (subset_univ _)
  have := D.t2Space_capped
  have := D.compactSpace_capped
  obtain ⟨Θ, -⟩ := D.exists_capped_homeomorph hD
  obtain ⟨e, hed, heb, heo⟩ := exists_bijective_standardSurface (D.orientation o) hS Θ
  let en : Fin p ≃ ↥V := (V.equivFin.trans (finCongr hV)).symm
  obtain ⟨ψ, hψ, hψo, hψP⟩ := exists_diffeomorph_apply_eq (StandardCollar.orientation g)
    (P := fun i => e (D.centre (en i))) (heb.1.comp (D.centre_injective.comp en.injective)) hP
  obtain ⟨Ψ, hΨ⟩ := hψ.exists_diffeomorph
  have hjd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (ψ ∘ e ∘ D.outer) := fun a => by
    have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (e ∘ D.outer) a :=
      (OpenGluing.isLocalDiffeomorph_left a).comp (g := e) (hg := hed _)
    exact h1.comp (g := ψ) (hg := hΨ ▸ Ψ.isLocalDiffeomorph _)
  refine ⟨D.inner, ψ ∘ e ∘ D.outer, hjd,
    hψ.bijective.1.comp (heb.1.comp OpenGluing.left_injective), ?_, ?_,
    fun C hC hsub => D.exists_retraction hC hsub⟩
  · rw [range_comp, range_comp, D.range_outer, image_compl_eq heb, image_compl_eq hψ.bijective,
      ← range_comp, ← range_comp]
    refine congrArg _ ?_
    rw [show range P = range ((ψ ∘ e ∘ D.centre) ∘ en) from congrArg range
      (funext fun i => (hψP i).symm), en.surjective.range_comp]
  · refine hψo.comp (heo.comp (D.isOrientationPreserving_outer o) (hed.mdifferentiable (by simp))
      (OpenGluing.isLocalDiffeomorph_left.mdifferentiable (by simp)))
      (hψ.contMDiff.mdifferentiable (by simp))
      ((hed.mdifferentiable (by simp)).comp
        (OpenGluing.isLocalDiffeomorph_left.mdifferentiable (by simp)))

end Canon

end
