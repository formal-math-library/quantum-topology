import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.GradedMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Diagram

/-!
# The maps of relabellings

Every relabelling of link diagrams has a step map, it is bijective in each bidegree, any two differ
by a non-zero factor, and the maps of two relabellings one after the other compose to a map of
their composite.

## Main results

* `exists_isStepMap_relabel`: a relabelling has a bijective step map;
* `IsStepMap.exists_eq_smul_of_relabel`: any two differ by a factor;
* `IsStepMap.relabel_comp`: composites of step maps of relabellings are step maps.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open Marking (ofLink)

variable {D D' D'' : LinkDiagram}

/-- A relabelling of the markings with one mark on each edge and circle. -/
abbrev plainRelabelling (e : D.Relabelling D') :
    Marking.Relabelling (ofLink D) (ofLink D') :=
  (codeMatch e).relabelling (ofLink D)

/-- The replacement that a relabelling makes with one mark on each edge and circle. -/
abbrev plainReplacement (e : D.Relabelling D') : DiagramMatching D D' :=
  LinkMarking.replacementOf (ofLink_circleMarks_pos D) (ofLink_circleMarks_pos D')
    (plainRelabelling e)

lemma plainReplacement_isMadeBy (e : D.Relabelling D') :
    (plainReplacement e).IsMadeBy (.relabel e) :=
  (LinkMarking.replacementOf_isTotal _ _ _).isMadeBy
    ⟨(LinkMarking.follows_ofLink e).crossing, (LinkMarking.follows_ofLink e).toMark⟩

variable (n : ℕ)

lemma isStepMap_relabel_iff {e : D.Relabelling D'} {φ : GradedMap n D D'} :
    IsStepMap n (.relabel e) φ ↔ ∃ (L : DiagramMatching D D')
      (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain),
        L.IsMadeBy (.relabel e) ∧ L.IsHomotopyEquivalence n 0 f ∧ L.Induces n 0 f φ := by
  unfold IsStepMap
  have hp : resolutionParity D' - resolutionParity D = 0 := by
    rw [resolutionParity_relabel e, sub_self]
  have hq : (1 - (n : ℤ)) * (MovieStep.relabel e).degree = 0 := mul_zero _
  simp only [hp, hq]

/-- A relabelling has a step map and it is bijective in each bidegree. -/
theorem exists_isStepMap_relabel (e : D.Relabelling D') :
    ∃ ρ, IsStepMap n (.relabel e) ρ ∧ ∀ i j, Function.Bijective (ρ i j j) := by
  have hp : resolutionParity D + 0 = resolutionParity D' := by
    rw [resolutionParity_relabel e, add_zero]
  have hf := LinkMarking.isHomotopyEquivalence_renameChains (ofLink_circleMarks_pos D)
    (ofLink_circleMarks_pos D') (plainRelabelling e) n
  obtain ⟨ρ, hρ⟩ := hf.1.exists_induces hp
  exact ⟨ρ, (isStepMap_relabel_iff n).2 ⟨_, _, plainReplacement_isMadeBy e, hf, hρ⟩,
    hf.bijective hp hρ⟩

variable {n}

/-- A step map of a relabelling is a non-zero multiple of the renaming of cocycles. -/
lemma IsStepMap.exists_factor {e : D.Relabelling D'} {φ : GradedMap n D D'}
    (hφ : IsStepMap n (.relabel e) φ) :
    ∃ a : ℚ, a ≠ 0 ∧ φ.degree = 0 ∧ ∀ i j (w : complexCycles n D i j),
      ∃ z : complexCycles n D' i (j + 0),
        (z : CubeChain D') - relabelCube e w ∈ complexBoundaries n D' i (j + 0) ∧
          φ i j (j + 0) (Submodule.Quotient.mk w) = a • Submodule.Quotient.mk z := by
  obtain ⟨L, f, hL, hf, hφ⟩ := (isStepMap_relabel_iff n).1 hφ
  obtain ⟨a, ha, hfa⟩ := hL.isTotal.exists_eq_smul_renameChains hf
  have hp : resolutionParity D + 0 = resolutionParity D' := by
    rw [resolutionParity_relabel e, add_zero]
  refine ⟨a, ha, hφ.1, fun i j w => ?_⟩
  obtain ⟨v, hv⟩ := L.marking.exists_isCycleOver L.circleMarks_pos n w
  set x := L.marking'.forget L.circleMarks_pos'
    (LinkMarking.renameChains hL.isTotal.relabelling v)
  have hfx : L.marking'.forget L.circleMarks_pos' (f v) = a • x := by
    rw [hfa, LinearMap.smul_apply, map_smul]
    rfl
  have hmem : x ∈ complexCycles n D' i (j + 0) := by
    have := Submodule.smul_mem _ a⁻¹ (hf.1.forget_mem_complexCycles hp hv)
    rwa [hfx, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  refine ⟨⟨x, hmem⟩, ?_, (hφ.apply_eq hf.1 hp w hv).trans ?_⟩
  · have := hL.follows.forget_renameChains_sub_mem n L.circleMarks_pos L.circleMarks_pos'
      hv.1 hv.2.2.1
    rw [hv.2.1] at this
    exact Submodule.mem_sup_left (((congrArg (factorizationBoundaries n D' i)
      (add_zero j)).symm.le) this)
  · exact congrArg Submodule.Quotient.mk (Subtype.ext hfx)

/-- Two step maps of a relabelling differ by a non-zero factor. -/
theorem IsStepMap.exists_eq_smul_of_relabel {e : D.Relabelling D'} {φ φ' : GradedMap n D D'}
    (hφ : IsStepMap n (.relabel e) φ) (hφ' : IsStepMap n (.relabel e) φ') :
    ∃ a : ℚ, a ≠ 0 ∧ φ' = a • φ := by
  obtain ⟨a, ha, hd, h⟩ := hφ.exists_factor
  obtain ⟨a', ha', hd', h'⟩ := hφ'.exists_factor
  refine ⟨a' / a, div_ne_zero ha' ha, GradedMap.ext (hd'.trans hd.symm)
    (funext fun i => funext fun j => funext fun k => ?_)⟩
  show φ'.component i j k = (a' / a) • φ.component i j k
  by_cases hk : k = j + 0
  · subst hk
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    obtain ⟨z, hz, e₁⟩ := h i j w
    obtain ⟨z', hz', e₂⟩ := h' i j w
    show φ' i j (j + 0) (Submodule.Quotient.mk w) =
      (a' / a) • φ i j (j + 0) (Submodule.Quotient.mk w)
    refine e₂.trans (Eq.trans ?_ (congrArg ((a' / a) • ·) e₁).symm)
    refine Eq.trans ?_ (smul_smul (a' / a) a
      (Submodule.Quotient.mk z : khovanovRozanskyHomology n D' i (j + 0))).symm
    rw [div_mul_cancel₀ _ ha]
    refine congrArg (a' • ·) ((Submodule.Quotient.eq _).2 ?_)
    show (z' : CubeChain D') - z ∈ complexBoundaries n D' i (j + 0)
    have := sub_mem hz' hz
    rwa [sub_sub_sub_cancel_right] at this
  · rw [φ.component_eq_zero i j k (by omega), φ'.component_eq_zero i j k (by omega), smul_zero]

/-- Every step map of a relabelling is bijective in each bidegree. -/
theorem IsStepMap.bijective_of_relabel {e : D.Relabelling D'} {φ : GradedMap n D D'}
    (hφ : IsStepMap n (.relabel e) φ) (i j : ℤ) : Function.Bijective (φ i j j) := by
  obtain ⟨L, f, hL, hf, hind⟩ := (isStepMap_relabel_iff n).1 hφ
  exact hf.bijective (by rw [resolutionParity_relabel e, add_zero]) hind i j

/-- A non-zero multiple of a step map of a relabelling is one. -/
theorem IsStepMap.smul_relabel {e : D.Relabelling D'} {φ : GradedMap n D D'}
    (hφ : IsStepMap n (.relabel e) φ) {a : ℚ} (ha : a ≠ 0) :
    IsStepMap n (.relabel e) (a • φ) := by
  obtain ⟨L, f, hL, hf, hφ⟩ := (isStepMap_relabel_iff n).1 hφ
  exact (isStepMap_relabel_iff n).2 ⟨L, _, hL, hf.smul ha, hφ.smul a⟩

/-- The composite of step maps of two relabellings is a step map of the composite relabelling. -/
theorem IsStepMap.relabel_comp {M : D.Relabelling D'} {N : D'.Relabelling D''}
    {P : D.Relabelling D''} (hc : ∀ c, P.crossing c = N.crossing (M.crossing c))
    (hk : ∀ i, P.circle i = N.circle (M.circle i)) {φ : GradedMap n D D'}
    {ψ : GradedMap n D' D''} (hφ : IsStepMap n (.relabel M) φ)
    (hψ : IsStepMap n (.relabel N) ψ) :
    IsStepMap n (.relabel P) (GradedMap.comp φ ψ) := by
  have hp : resolutionParity D + 0 = resolutionParity D' := by
    rw [resolutionParity_relabel M, add_zero]
  have hp' : resolutionParity D' + 0 = resolutionParity D'' := by
    rw [resolutionParity_relabel N, add_zero]
  have hf := LinkMarking.isHomotopyEquivalence_renameChains (ofLink_circleMarks_pos D)
    (ofLink_circleMarks_pos D') (plainRelabelling M) n
  have hg := LinkMarking.isHomotopyEquivalence_renameChains (ofLink_circleMarks_pos D')
    (ofLink_circleMarks_pos D'') (plainRelabelling N) n
  obtain ⟨φ₀, hφ₀⟩ := hf.1.exists_induces hp
  obtain ⟨ψ₀, hψ₀⟩ := hg.1.exists_induces hp'
  obtain ⟨a, ha, rfl⟩ := ((isStepMap_relabel_iff n).2
    ⟨_, _, plainReplacement_isMadeBy M, hf, hφ₀⟩).exists_eq_smul_of_relabel hφ
  obtain ⟨b, hb, rfl⟩ := ((isStepMap_relabel_iff n).2
    ⟨_, _, plainReplacement_isMadeBy N, hg, hψ₀⟩).exists_eq_smul_of_relabel hψ
  rw [GradedMap.smul_comp, GradedMap.comp_smul, GradedMap.smul_smul]
  refine IsStepMap.smul_relabel ?_ (mul_ne_zero ha hb)
  have hfg := hg.comp (L := plainReplacement M) rfl hf
  have hind := hψ₀.comp (L := plainReplacement M) rfl hφ₀ hg.1 hf.1 hp hp'
  rw [add_zero] at hfg hind
  refine (isStepMap_relabel_iff n).2 ⟨_, _, ?_, hfg, hind⟩
  have hT : ((plainReplacement M).trans (plainReplacement N) rfl).IsTotal := by
    have key : ∀ {α β γ : Type} (u : α ≃ β) (w : β ≃ γ) (x : γ),
        ((u.toPEquiv.trans w.toPEquiv).symm x).isSome := fun u w x => by
      rw [← Equiv.toPEquiv_trans, ← Equiv.toPEquiv_symm]
      rfl
    exact ⟨fun _ => rfl, key _ _, fun _ => rfl, key _ _, fun _ => rfl, key _ _⟩
  refine hT.isMadeBy ⟨Equiv.ext fun c => (hc c).symm, fun m => ?_⟩
  refine ((LinkMarking.follows_ofLink N).toMark _).trans
    ((congrArg (relabelMark N) ((LinkMarking.follows_ofLink M).toMark m)).trans ?_)
  show relabelMark N (relabelMark M (LinkMarking.toMark (ofLink D) m)) =
    relabelMark P (LinkMarking.toMark (ofLink D) m)
  generalize LinkMarking.toMark (ofLink D) m = x
  rcases x with ⟨y, hy⟩ | f
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext (hc y.1).symm rfl))
  · exact congrArg Sum.inr (hk f).symm

end Canon.LinkHomology.KhovanovRozansky
