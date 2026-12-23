/-
The members of a continuous family of framed flow categories are stably equivalent.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CellQuotient
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Comparison
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Realization

/-!
# The members of a continuous family are stably equivalent

The realisations of the members of a continuous family of framed flow categories over the unit
interval are contained in the space that is glued from the cells of all members.  The inclusions are
stable homotopy equivalences.  So all members have stably homotopy equivalent realisations.

## Main results

* `StatementNotions.KhovanovFlow.IsContinuousFamily.stablyEquivalent`: the members of a family.
-/

universe v u

open CategoryTheory Set Topology ContinuousMap
open Topology.FormalSuspension
open scoped unitInterval

namespace StatementNotions.KhovanovFlow

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
  {d : Fin N → ℕ} {J : I → FlowFraming C g d} {T : ∀ t, (J t).Thickening}

variable (T) in
/-- The space that is glued from the cells of all members of a family. -/
def familySpace : PointedTopCat.{u} :=
  .of (Quot (GlueRel (familyBoundary T) (FamilyGlues T))) (Quot.mk _ (.inl PUnit.unit))

variable (T) in
/-- The inclusion of the cells of one member in the cells of the family. -/
def memberCell (t : I) (x : C) : C((T t).cell (g x), FamilyCell T x) :=
  ⟨fun a => ⟨(t, a.1), a.2⟩, by fun_prop⟩

variable (T) in
/-- The inclusion of the realisation of one member. -/
def memberMap (t : I) : (T t).realization ⟶ familySpace T :=
  Under.homMk (TopCat.ofHom ⟨Quot.map (Sum.map id (Sigma.map id fun x => memberCell T t x)) (by
      rintro _ _ (⟨x, y, a, b, hab, rfl, rfl⟩ | ⟨x, a, ha, hn, rfl, rfl⟩)
      · exact Or.inl ⟨x, y, memberCell T t x a, memberCell T t y b, ⟨rfl, hab⟩, rfl, rfl⟩
      · refine Or.inr ⟨x, memberCell T t x a, ha, ?_, rfl, rfl⟩
        rintro y ⟨⟨t', b⟩, hb⟩ ⟨e, h⟩
        obtain rfl : t' = t := e
        exact hn y _ h),
    continuous_quot_map _ (continuous_id.sumMap (.sigma_map fun x =>
      (memberCell T t x).continuous))⟩) (by
    ext ⟨⟩
    rfl)

/-- The path in the unit interval from `t` to `t'`. -/
noncomputable def intervalPath (t t' τ : I) : I :=
  projIcc 0 1 zero_le_one ((t : ℝ) + τ * (t' - t))

/-- The path is continuous in the time and the end point. -/
theorem continuous_intervalPath (t : I) : Continuous fun z : I × I => intervalPath t z.1 z.2 :=
  continuous_projIcc.comp (by fun_prop)

/-- The start of the path. -/
theorem intervalPath_zero (t t' : I) : intervalPath t t' 0 = t := by
  rw [intervalPath, Icc.coe_zero, zero_mul, add_zero, projIcc_val]

/-- The end of the path. -/
theorem intervalPath_one (t t' : I) : intervalPath t t' 1 = t' := by
  rw [intervalPath, Icc.coe_one, one_mul, add_sub_cancel, projIcc_val]

/-- The cell of one member is a deformation retract of the cell of the family, together with the
boundaries. -/
theorem IsContinuousFamily.exists_retraction (hT : IsContinuousFamily T) (t : I) (x : C) :
    ∃ r : C(FamilyCell T x, (T t).cell (g x)),
      MapsTo r (familyBoundary T x) (cellBoundary (T t) x) ∧
        r.comp (memberCell T t x) = .id _ ∧ HomotopicOfPairs ((memberCell T t x).comp r) (.id _)
          (familyBoundary T x) (familyBoundary T x) := by
  set h := hT.homeomorph x with hh
  set k := cellHomeomorph (T t) (g x) with hk
  have hbd : ∀ (t' : I) (s : BoxCoordinate d (g x) → I),
      h (t', s) ∈ familyBoundary T x ↔ ¬ ∀ κ, s κ ≠ 0 ∧ s κ ≠ 1 := fun t' s =>
    not_congr (boxPoint_mem_interior_iff (T t').bound_pos (T t').radius_pos (g x) s)
  have hmem : ∀ s, memberCell T t x (k s) = h (t, s) := fun s => rfl
  refine ⟨⟨fun a => k (h.symm a).2, by fun_prop⟩, fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨⟨t', s⟩, rfl⟩ := h.surjective a
    change k (h.symm (h (t', s))).2 ∈ _
    rw [h.symm_apply_apply]
    exact (hbd t s).2 ((hbd t' s).1 ha)
  · ext1 b
    obtain ⟨s, rfl⟩ := k.surjective b
    change k (h.symm (h (t, s))).2 = k s
    rw [h.symm_apply_apply]
  · have hp := continuous_intervalPath t
    refine homotopicOfPairs_of_map
      ⟨fun z => h (intervalPath t (h.symm z.2).1 z.1, (h.symm z.2).2), by fun_prop⟩ (fun a => ?_)
      (fun a => ?_) fun τ a ha => ?_
    · change h (intervalPath t (h.symm a).1 0, (h.symm a).2) = h (t, (h.symm a).2)
      rw [intervalPath_zero]
    · change h (intervalPath t (h.symm a).1 1, (h.symm a).2) = a
      rw [intervalPath_one, Prod.mk.eta, h.apply_symm_apply]
    · obtain ⟨⟨t', s⟩, rfl⟩ := h.surjective a
      refine (hbd _ _).2 ?_
      rw [h.symm_apply_apply]
      exact (hbd t' s).1 ha

/-- The realisation of one member is stably homotopy equivalent to the space of the family. -/
theorem IsContinuousFamily.stablyEquivalent_familySpace (hT : IsContinuousFamily T) (t : I)
    (m : ℤ) : StablyEquivalent ⟨(T t).realization, m⟩ ⟨familySpace T, m⟩ := by
  have := (J 0).finite
  have := (J 0).compactSpace
  have hX := isCellular_realization (T t)
  have hX' := hT.isGluing.isCellular
  have hK := hT.compactSpace
  have : T2Space (familySpace T).right := hT.isGluing.t2Space
  choose P c hP hc using fun x =>
    exists_isCellQuotient.{0, u} (cofibred_cellBoundary (T t) x).isClosed
  choose P' c' hP' hc' using fun x =>
    exists_isCellQuotient.{0, u} (hT.cofibred_familyBoundary x).isClosed
  choose r hr hr' hr'' using fun x => hT.exists_retraction t x
  choose e he using fun x => (hc x).exists_basedHomotopyEquiv (hc' x) (memberCell T t x)
    (fun _ ha => ha) (r x) (hr x) (by rw [hr' x]; exact HomotopicWith.refl _ fun _ h => h) (hr'' x)
  refine IsCellular.stablyEquivalent hX hX' (cofibred_cellBoundary (T t)) hT.cofibred_familyBoundary
    hc hc' e (memberMap T t) (fun x a ha => ?_) (fun x a b hb hab => ?_) m
  · rw [he] at ha
    exact mem_part_iff.2 ((hX'.boundary x _ (((hc' x).eq_iff _).1 ha)).imp id
      fun ⟨y, hy, b, hb⟩ => ⟨y, hy, b, hb⟩)
  · rw [he] at hab
    rw [(hc' x).eq_of_eq b hb _ hab.symm]
    rfl

/-- **The members of a continuous family are stably equivalent.**  If the immersions and the frames
of a flow category and the sizes of the cells depend continuously on a parameter in the unit
interval, then the realisations for all values of the parameter are stably homotopy equivalent. -/
theorem IsContinuousFamily.stablyEquivalent (hT : IsContinuousFamily T) (t t' : I) (m : ℤ) :
    StablyEquivalent ⟨(T t).realization, m⟩ ⟨(T t').realization, m⟩ :=
  (hT.stablyEquivalent_familySpace t m).trans (hT.stablyEquivalent_familySpace t' m).symm

end StatementNotions.KhovanovFlow
