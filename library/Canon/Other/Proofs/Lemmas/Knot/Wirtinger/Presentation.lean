import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianHom

/-!
# The Wirtinger presentation

The fundamental group of the complement of a link in space, at a point seen from above, is the
Wirtinger group of any diagram of which the link has the projection: the generators go to the
meridians of the arcs.

## Main results

* `Canon.LinkDiagram.Visits.exists_mulEquiv_wirtingerGroup`
* `Canon.LinkDiagram.Visits.nonempty_mulEquiv_wirtingerGroup`

## See more

* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Chapter VI.
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L)

variable {V} in
/-- A function of the values of an arc function has the images of its end values. -/
lemma HasEndValues.map {α β : Type*} {M : Fin L.numComponents → ℝ → α}
    {g : Fin D.numCrossings × Fin 4 → α} (hg : V.HasEndValues M g) (φ : α → β) :
    V.HasEndValues (fun i u => φ (M i u)) fun x => φ (g x) :=
  ⟨fun c => congrArg φ (hg.upper_left c), fun c => congrArg φ (hg.upper_right c),
    fun c => (hg.before c).mono fun _ h => congrArg φ h,
    fun c => (hg.after c).mono fun _ h => congrArg φ h⟩

variable {V} in
/-- End values are unique. -/
lemma HasEndValues.unique {α : Type*} {M : Fin L.numComponents → ℝ → α}
    {g g' : Fin D.numCrossings × Fin 4 → α} (hg : V.HasEndValues M g)
    (hg' : V.HasEndValues M g') : g = g' := by
  funext ⟨c, s⟩
  fin_cases s
  · obtain ⟨u, h, h'⟩ := ((hg.before c).and (hg'.before c)).exists
    exact h.symm.trans h'
  · exact (hg.upper_left c).trans (hg'.upper_left c).symm
  · obtain ⟨u, h, h'⟩ := ((hg.after c).and (hg'.after c)).exists
    exact h.symm.trans h'
  · exact (hg.upper_right c).trans (hg'.upper_right c).symm

include V in
/-- The Wirtinger presentation of the group of a link in general position, with the meridians as
generators: the meridians of the components without crossings are those of the free circles. -/
theorem exists_mulEquiv_wirtingerGroup {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion) :
    ∃ (e : FundamentalGroup ↥L.complement x₀ ≃* D.WirtingerGroup)
      (g : Fin D.numCrossings × Fin 4 → FundamentalGroup ↥L.complement x₀)
      (c : {i : Fin L.numComponents // ∀ x, (V.strand x).1 ≠ i} ≃ Fin D.numFreeCircles),
      V.HasEndValues (L.meridian hx₀ V.generic) g ∧ (∀ x, e (g x) = D.arcGen x) ∧
        ∀ i u, e (L.meridian hx₀ V.generic i.1 u) = D.circleGen (c i) := by
  classical
  have hμ := V.isArcFunction_meridian hx₀
  obtain ⟨gμ, hgμ⟩ := hμ.exists_hasEndValues
  have hl := V.isWirtingerLabelling_meridian hx₀ hgμ
  let e : {i : Fin L.numComponents // ∀ x, (V.strand x).1 ≠ i} ≃ Fin D.numFreeCircles :=
    Finite.equivFinOfCardEq V.free.symm
  obtain ⟨M, hM, hgM, hfreeM⟩ := V.exists_isArcFunction D.arcGen D.isWirtingerLabelling_arcGen.edge
    D.isWirtingerLabelling_arcGen.upper fun i => D.circleGen (e i)
  let φ : D.WirtingerGroup →* FundamentalGroup ↥L.complement x₀ :=
    hl.hom fun k => L.meridian hx₀ V.generic (e.symm k).1 0
  obtain ⟨ψ, hψμ⟩ := V.exists_hom_meridian hx₀ hM hgM D.isWirtingerLabelling_arcGen
  -- the generators go to the meridians
  have hφ : ∀ i u, ¬ V.IsUnder i u → φ (M i u) = L.meridian hx₀ V.generic i u := by
    intro i u hu
    refine IsArcFunction.eq_of_hasEndValues (g := gμ) (M := fun i u => φ (M i u))
      ⟨fun i v => congrArg φ (hM.periodic i v),
        fun i v hv => (hM.eventually_eq i v hv).mono fun _ h => congrArg φ h⟩ hμ
      (by convert hgM.map φ using 1; funext x; exact (hl.hom_arcGen _ x).symm) hgμ
      (fun j hj w => ?_) hu
    rw [hfreeM ⟨j, hj⟩ w]
    show φ (D.circleGen (e ⟨j, hj⟩)) = _
    rw [hl.hom_circleGen, Equiv.symm_apply_apply]
    exact hμ.eq_of_free hj 0 w
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    refine WirtingerGroup.hom_ext (fun x => ?_) fun k => ?_
    · have hg : (fun x => ψ (gμ x)) = D.arcGen :=
        ((hgμ.map ψ).congr fun i u hu => (hψμ i u hu).symm).unique hgM
      simpa [φ] using congrFun hg x
    · show ψ (φ (D.circleGen k)) = _
      rw [hl.hom_circleGen, hψμ _ _ fun ⟨c, _, h, _⟩ => (e.symm k).2 _ h, hfreeM (e.symm k) 0,
        Equiv.apply_symm_apply]
      rfl
  refine ⟨(MulEquiv.ofBijective φ ⟨fun a b h => ?_, ?_⟩).symm, gμ, e, hgμ, fun x =>
    (MulEquiv.symm_apply_eq _).2 (hl.hom_arcGen _ x).symm, fun i u =>
    (MulEquiv.symm_apply_eq _).2 ?_⟩
  · rw [← MonoidHom.id_apply _ a, ← MonoidHom.id_apply _ b, ← hleft]
    exact congrArg ψ h
  · exact MonoidHom.range_eq_top.1 (V.eq_top_of_meridian_mem hx₀ fun i u hu => ⟨_, hφ i u hu⟩)
  · show _ = φ (D.circleGen (e i))
    rw [hl.hom_circleGen, Equiv.symm_apply_apply]
    exact hμ.eq_of_free i.2 u 0

include V in
/-- The group of a link in general position is the Wirtinger group of its diagram. -/
theorem nonempty_mulEquiv_wirtingerGroup {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion) :
    Nonempty (FundamentalGroup ↥L.complement x₀ ≃* D.WirtingerGroup) :=
  let ⟨e, _⟩ := V.exists_mulEquiv_wirtingerGroup hx₀
  ⟨e⟩

end Canon.LinkDiagram.Visits
