/-
Isotopy of threaded diagrams, as a motion of the curves and as a motion of the surface.
-/
import Canon.Lemmas.Links2.Proofs.Surface.SimpleDiagram
import Canon.Lemmas.Links3.Proofs.Skein.ThreadedDiagram

/-!
# Isotopy of threaded diagrams

`Canon.ThreadedDiagram.IsIsotopic` moves the curves of a diagram, keeping them disjoint and
simple; `Skein.ThreadedDiagram.IsotopicB` moves the surface.  For diagrams in the interior of the
surface the two relations agree: a motion of the curves extends to one of the surface, also when
the curves touch the boundary in between.  Every diagram can be moved into the interior, so the
isotopy classes of the two kinds are in bijection.

## Main definitions and results

* `Published3.Links.ThreadedDiagram.isotopicB_iff_isIsotopic`: the two relations agree.
* `Published3.Links.ThreadedDiagram.classEquiv`: the bijection of the isotopy classes.
-/

noncomputable section

open Canon.SimpleClosedCurve Function Set
open Published2.Links.SimpleDiagram (exists_motion)
open scoped Manifold ContDiff

namespace Published3.Links.ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {D D' D'' : Canon.ThreadedDiagram (𝓡∂ 2) F}
  {w w' : Skein.ThreadedDiagram F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The curves at the end of an isotopy are the components of the second diagram, with the same
integers. -/
theorem exists_equiv {γ : Fin D.diagram.numComponents → Canon.SimpleClosedCurve (𝓡∂ 2) F}
    (hd : Pairwise fun i j => Disjoint (γ i).range (γ j).range)
    (h1 : ⋃ i, (γ i).range = D'.diagram.support)
    (h : ∀ i, ∃ j, (γ i).range = (D'.diagram.component j).range ∧ D.degree i = D'.degree j) :
    ∃ e : Fin D.diagram.numComponents ≃ Fin D'.diagram.numComponents, ∀ i,
      (γ i).range = (D'.diagram.component (e i)).range ∧ D.degree i = D'.degree (e i) := by
  obtain ⟨e, he⟩ := exists_equiv_of_iUnion_range_eq hd D'.diagram.disjoint h1
  refine ⟨e, fun i => ⟨he i, ?_⟩⟩
  obtain ⟨j, hj, hij⟩ := h i
  obtain rfl : e i = j := by_contra fun hne =>
    disjoint_left.1 (D'.diagram.disjoint hne) (he i ▸ ⟨0, rfl⟩ : γ i 0 ∈ _) (hj ▸ ⟨0, rfl⟩)
  exact hij

/-- **Isotopy of threaded diagrams** by motions of the curves is isotopy by motions of the
surface. -/
theorem isotopicB_iff_isIsotopic (h : SameCurves D w) (h' : SameCurves D' w') :
    w.IsotopicB w' ↔ D.IsIsotopic D' := by
  have hD := h.support_subset
  have hD' := h'.support_subset
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨σ', hσ'⟩ := h'
  constructor
  · rintro ⟨Ψ, hΨ, h0, τ, hτ⟩
    let θ := Skein.SurfaceDiagram.timeDiffeo Ψ hΨ
    have hr : ∀ i, ((D.diagram.component i).mapDiffeomorph (θ 1)).range =
        (D'.diagram.component (σ'.symm (τ (σ i)))).range := fun i => by
      rw [range_mapDiffeomorph, ← (hσ i).1, ← (hσ' _).1, σ'.apply_symm_apply]
      exact (hτ (σ i)).1
    refine ⟨fun i s => (D.diagram.component i).mapDiffeomorph (θ s), fun i => contMDiff_snd.comp
      (Ψ.contMDiff.comp (contMDiff_fst.prodMk
        ((D.diagram.component i).contMDiff_toFun.comp contMDiff_snd))), fun s i j hij => ?_,
      fun i => funext fun t => congrArg Prod.snd (h0 _), ?_, fun i => ⟨_, hr i, ?_⟩⟩
    · simp only [range_mapDiffeomorph]
      exact disjoint_image_of_injective (θ s).injective (D.diagram.disjoint hij)
    · simp only [hr]
      exact ((σ.trans τ).trans σ'.symm).surjective.iUnion_comp fun j =>
        (D'.diagram.component j).range
    · rw [← (hσ i).2, ← (hσ' _).2, σ'.apply_symm_apply, (hτ (σ i)).2]
  · rintro ⟨Φ, hΦ, hd, h0, h1, hdeg⟩
    obtain ⟨e, he⟩ := exists_equiv (hd 1) h1 hdeg
    obtain ⟨T, hT⟩ := exists_motion hΦ hd
      (fun i t => hD (mem_iUnion.2 ⟨i, by rw [h0]; exact ⟨t, rfl⟩⟩))
      fun i t => hD' (h1 ▸ mem_iUnion.2 ⟨i, t, rfl⟩)
    refine ⟨⟨⟨fun p => (p.1, T.toFun p.1 p.2), fun p => (p.1, T.invFun p.1 p.2),
      fun p => Prod.ext rfl (T.left_inv _ _), fun p => Prod.ext rfl (T.right_inv _ _)⟩,
      contMDiff_fst.prodMk T.contMDiff_toFun, contMDiff_fst.prodMk T.contMDiff_invFun⟩,
      fun _ => rfl, fun x => Prod.ext rfl (T.zero _), (σ.symm.trans e).trans σ', fun k => ?_⟩
    obtain ⟨i, rfl⟩ := σ.surjective k
    have hi : ((σ.symm.trans e).trans σ') (σ i) = σ' (e i) := by simp
    rw [hi, (hσ i).1, (hσ i).2, (hσ' _).1, (hσ' _).2, ← (he i).1]
    refine ⟨?_, (he i).2.symm⟩
    show T.toFun 1 '' range (D.diagram.component i).toFun = _
    rw [← h0, ← range_comp]
    exact congrArg range (funext (hT i))

/-- Two threaded diagrams isotopic to a third one are isotopic. -/
theorem isIsotopic_of_isIsotopic (h : D.IsIsotopic D') (h' : D.IsIsotopic D'') :
    D'.IsIsotopic D'' := by
  obtain ⟨Φ, hΦ, hd, h0, h1, hdeg⟩ := h
  obtain ⟨Ψ, hΨ, hd', h0', h1', hdeg'⟩ := h'
  obtain ⟨e, he⟩ := exists_equiv (hd 1) h1 hdeg
  have hid : IsParameterChange id := ⟨contDiff_id, fun t => by simp, 1, .inl rfl, fun t => by simp⟩
  -- back along the first isotopy, then along the second one
  let Θ : Fin D.diagram.numComponents → ℝ → Canon.SimpleClosedCurve (𝓡∂ 2) F := fun i =>
    IsIsotopic.concat (fun s => Φ i (1 - s)) (Ψ i) hid
  have hΘ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ fun p : ℝ × ℝ => Θ i p.1 p.2 := fun i =>
    IsIsotopic.contMDiff_concat hid ((hΦ i).comp
      ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)) (hΨ i)
      (by rw [sub_self, h0]; exact (h0' i).symm)
  have hΘ1 : ∀ i, (Θ i 1).range = (Ψ i 1).range := fun i => IsIsotopic.range_concat_one _ _ hid
  choose u hu hD' using fun i => exists_eq_reparam (he i).1.symm.subset
  refine ⟨fun j s => (Θ (e.symm j) s).reparam (u (e.symm j)) (hu _), fun j =>
    IsIsotopic.contMDiff_reparam (hΘ _) contDiff_id (hu _), fun s i j hij => ?_, fun j => ?_, ?_,
    fun j => ?_⟩
  · simp only [range_reparam, Θ, IsIsotopic.concat]
    split_ifs
    exacts [hd _ (e.symm.injective.ne hij), by
      simpa only [range_reparam] using hd' _ (e.symm.injective.ne hij)]
  · have h : Θ (e.symm j) 0 = Φ (e.symm j) 1 :=
      (IsIsotopic.concat_zero _ _ hid).trans (by rw [sub_zero])
    simp only [h, hD', e.apply_symm_apply]
  · simp only [range_reparam, hΘ1]
    exact (e.symm.surjective.iUnion_comp fun i => (Ψ i 1).range).trans h1'
  · obtain ⟨k, hk, hjk⟩ := hdeg' (e.symm j)
    refine ⟨k, by rw [range_reparam, hΘ1, hk], ?_⟩
    rw [← hjk, (he _).2, e.apply_symm_apply]

/-- Isotopy of threaded diagrams is an equivalence relation. -/
theorem isIsotopic_equivalence :
    Equivalence (Canon.ThreadedDiagram.IsIsotopic (I := 𝓡∂ 2) (F := F)) :=
  have hr : ∀ D : Canon.ThreadedDiagram (𝓡∂ 2) F, D.IsIsotopic D := fun D =>
    ⟨fun i _ => D.diagram.component i, fun i => (D.diagram.component i).contMDiff_toFun.comp
      contMDiff_snd, fun _ => D.diagram.disjoint, fun _ => rfl, rfl, fun i => ⟨i, rfl, rfl⟩⟩
  ⟨hr, fun h => isIsotopic_of_isIsotopic h (hr _), fun h h' =>
    isIsotopic_of_isIsotopic (isIsotopic_of_isIsotopic h (hr _)) h'⟩

/-- **Isotopy classes of threaded diagrams**: the classes of diagrams given by smooth links are the
classes of diagrams given by parametrised curves. -/
def classEquiv : Quot (Skein.ThreadedDiagram.IsotopicB (F := F)) ≃
    Quot (Canon.ThreadedDiagram.IsIsotopic (I := 𝓡∂ 2) (F := F)) :=
  .ofBijective (Quot.lift (fun w => Quot.mk _ (exists_sameCurves_symm w).choose) fun w w' h =>
    Quot.sound ((isotopicB_iff_isIsotopic (exists_sameCurves_symm w).choose_spec
      (exists_sameCurves_symm w').choose_spec).1 h)) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨w⟩ ⟨w'⟩ h
      exact Quot.sound ((isotopicB_iff_isIsotopic (exists_sameCurves_symm w).choose_spec
        (exists_sameCurves_symm w').choose_spec).2
          ((isIsotopic_equivalence.quot_mk_eq_iff _ _).1 h))
    · rintro ⟨D⟩
      obtain ⟨D', hD, -, hD'⟩ := D.exists_isIsotopic_interior (by simp)
      obtain ⟨w, hw⟩ := exists_sameCurves_iff.2
        (iUnion_subset fun i => range_subset_iff.2 (hD' i))
      exact ⟨Quot.mk _ w, (Quot.sound ((isotopicB_iff_isIsotopic
        (exists_sameCurves_symm w).choose_spec hw).1 (.refl w))).trans (Quot.sound hD).symm⟩

/-- The bijection of the classes takes the class of a diagram to the class of the diagram with the
same curves and integers. -/
theorem classEquiv_mk (h : SameCurves D w) : classEquiv (Quot.mk _ w) = Quot.mk _ D :=
  Quot.sound ((isotopicB_iff_isIsotopic (exists_sameCurves_symm w).choose_spec h).1 (.refl w))

end Published3.Links.ThreadedDiagram
