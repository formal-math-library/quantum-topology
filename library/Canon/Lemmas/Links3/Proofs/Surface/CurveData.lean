import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.Links3.Proofs.Surface.CurveIntersection
import Canon.Published2.ReductionSystem
import Canon.Published3.Surface.CurveFamily

/-!
# Families of curves on a marked surface

The proofs on the conjugacy problem work with `NormalSurfaces.Conjugacy.CurveData`: a set of curves
with crossing numbers, on which a group acts.  They use it for `MarkedSurface.curveData`: on a
closed surface of genus at least two the curves are the classes of elements of the surface group
which simple closed curves carry.

These curves correspond to the isotopy classes of essential simple closed curves, and for every
finite family of them the notions of the proofs are the official ones.

## Main results

* `Published3.Links.CurveData.mem_range_isotopyClass_iff`: the curves are the essential classes.
* `Published3.Links.CurveData.weight_eq`: intersection numbers with a family.
* `Published3.Links.CurveData.off_iff`: the link of a multicurve.
* `Published3.Links.CurveData.linked_iff`: chains of crossing curves.
* `Published3.Links.CurveData.fills_iff`: families that fill the complement.
* `Published3.Links.CurveData.isSystem_iff`: reduction systems.  The empty set, which is always a
  system in the proofs (`Published3.Links.CurveData.isSystem_empty`), is none.
-/

open Set Surface NormalSurfaces.Conjugacy
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace Published3.Links.CurveData

variable {G : ℕ} {M : MarkedSurface G}

/-- The isotopy class of the simple closed curves that carry a class of elements. -/
noncomputable def isotopyClass (M : MarkedSurface G) : M.Curve ↪ CurveClass M.carrier where
  toFun c := c.2.choose.curveClass
  inj' c d h := Subtype.ext
    ((CurveIntersection.curveClass_eq_iff c.2.choose_spec d.2.choose_spec).1 h)

/-- Every simple closed curve that carries the class of elements has the isotopy class. -/
theorem curveClass_eq {c : M.Curve} {γ : Canon.SimpleClosedCurve (𝓡 2) M.carrier}
    (h : M.Carries γ c.1) : γ.curveClass = isotopyClass M c :=
  (CurveIntersection.curveClass_eq_iff h c.2.choose_spec).2 rfl

/-- Crossing numbers are intersection numbers. -/
theorem intersection_isotopyClass (c d : M.Curve) :
    (isotopyClass M c).intersection (isotopyClass M d) = M.inter c d :=
  CurveIntersection.intersection_curveClass c.2.choose_spec d.2.choose_spec

/-- A smooth simple closed curve that is not null-homotopic carries a class of elements. -/
theorem exists_carries {γ : Canon.SimpleClosedCurve (𝓡 2) M.carrier}
    (h : ∀ z, ¬ LoopHomotopic γ.toFun fun _ => z) : ∃ q, M.Carries γ q := by
  obtain ⟨s, hs⟩ : ∃ s : FundamentalGroup M.carrier M.base, Canon.LoopRepresents γ.toFun s :=
    ⟨_, ⟨⟨fun t => γ t, γ.contMDiff_toFun.continuous.comp continuous_subtype_val⟩, by simp,
      by simpa using γ.periodic 0⟩, PathConnectedSpace.somePath M.base (γ 0), fun t => rfl, rfl⟩
  have he : M.elt (M.marking.symm (.op s)) = s := by simp [MarkedSurface.elt]
  refine ⟨_, M.marking.symm (.op s), fun h1 => ?_, rfl, he.symm ▸ hs⟩
  have hc : Canon.LoopRepresents (fun _ : ℝ => M.base) s :=
    ⟨.refl _, .refl _, fun _ => rfl, by
      rw [← he, M.elt_eq_one_iff.2 h1, Path.refl_trans_refl, Path.refl_symm, Path.refl_trans_refl]
      rfl⟩
  obtain ⟨H, hp, h0, h1⟩ := hs.exists_homotopy hc γ.periodic fun _ => rfl
  exact h M.base ⟨H, H.continuous, h0 0 le_rfl, h1 1 le_rfl, hp⟩

/-- **The curves of a marked surface are the isotopy classes of essential curves.** -/
theorem mem_range_isotopyClass_iff (a : CurveClass M.carrier) :
    a ∈ range (isotopyClass M) ↔
      ∃ (C : Set M.carrier) (hC : IsEssentialCurve C), CurveClass.mk C hC.1 = a := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨γ, hγ⟩ := c.2
    refine ⟨γ.range, ⟨γ.isSimpleClosedCurve_range, fun h => ?_,
      not_isPeripheralLoop_of_compactSpace _⟩, curveClass_eq hγ⟩
    obtain ⟨z, hz⟩ := h.exists_loopHomotopic_const γ.contMDiff_toFun.continuous γ.periodic
      fun t => mem_range_self t
    exact hγ.not_null z hz
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨o⟩ := M.nonempty_orientation
    obtain ⟨γ, F, hF, h0, -, h1⟩ :=
      exists_isotopy_image_eq_smooth isClosed_empty hC.1 (disjoint_empty _)
    obtain ⟨q, hq⟩ := exists_carries (γ.not_loopHomotopic_const_of_not_boundsDisk o
      (h1 ▸ (hC.image (F 1)).2.1))
    exact ⟨⟨q, γ, hq⟩, (curveClass_eq (c := ⟨q, γ, hq⟩) hq).symm.trans (CurveClass.mk_eq_mk_iff.2
      ⟨F, hF, h0, ⟨univ, isCompact_univ, fun t y hy => absurd (mem_univ y) hy⟩, h1⟩).symm⟩

/-- Every automorphism of the surface group acts on the curves as a homeomorphism of the surface. -/
theorem exists_homeomorph (φ : MulAut (SurfaceGroup G)) : ∃ h : M.carrier ≃ₜ M.carrier,
    ∀ c, CurveClass.map h (isotopyClass M c) = isotopyClass M (φ • c) := by
  obtain ⟨Φ, hΦ⟩ := M.exists_diffeomorph_carries φ
  refine ⟨Φ.toHomeomorph, fun c => ?_⟩
  obtain ⟨γ, hγ⟩ := c.2
  rw [← curveClass_eq hγ, ← curveClass_eq (c := φ • c) (hΦ γ c.1 hγ)]
  exact CurveClass.mk_eq_mk_iff.2 (range_comp Φ γ.toFun ▸ .refl _)

variable (F₀ C P : Finset M.Curve) (c d : M.Curve)

/-- **Intersection numbers with a family**: the crossings of a curve with the members of a finite
family add up to its intersection number with the family. -/
theorem weight_eq : ((M.curveData F₀).weight C c : ℕ∞) =
    familyIntersection (C.map (isotopyClass M)) (isotopyClass M c) := by
  simp [CurveData.weight, familyIntersection, intersection_isotopyClass, MarkedSurface.curveData,
    M.inter_comm c]

/-- **The link of a multicurve**: the curves off a finite family are those in its link. -/
theorem off_iff : (M.curveData F₀).Off C c ↔
    isotopyClass M c ∈ multicurveLink (C.map (isotopyClass M)) := by
  refine .trans (and_congr (Finset.mem_map' _).not.symm ?_)
    (and_iff_right ((mem_range_isotopyClass_iff _).1 (mem_range_self c))).symm
  refine .trans (forall₂_congr fun d _ => ?_) Finset.forall_mem_map.symm
  rw [intersection_isotopyClass, M.inter_comm, Nat.cast_eq_zero]
  rfl

/-- Every curve in the link of a multicurve is one of the marked surface. -/
theorem exists_off {a : CurveClass M.carrier}
    (ha : a ∈ multicurveLink (C.map (isotopyClass M))) :
    ∃ c, isotopyClass M c = a ∧ (M.curveData F₀).Off C c := by
  obtain ⟨c, rfl⟩ := (mem_range_isotopyClass_iff a).2 ha.1
  exact ⟨c, rfl, (off_iff ..).2 ha⟩

/-- **Chains of crossing curves**: a curve off a finite family is linked with another one exactly
when a chain of crossing curves in the link of the family joins them. -/
theorem linked_iff : (M.curveData F₀).Off C c ∧ (M.curveData F₀).Linked C c d ↔
    IsChainedOff (C.map (isotopyClass M)) (isotopyClass M c) (isotopyClass M d) := by
  rw [off_iff]
  refine and_congr_right fun hc => ⟨fun h => ?_, fun h => ?_⟩
  · refine h.lift _ fun x y hxy => ⟨(off_iff ..).1 hxy.2.1, ?_⟩
    rw [intersection_isotopyClass]
    exact_mod_cast hxy.2.2
  · obtain ⟨e, he, -, hl⟩ : ∃ e, isotopyClass M e = isotopyClass M d ∧ (M.curveData F₀).Off C e ∧
        (M.curveData F₀).Linked C c e := by
      generalize isotopyClass M d = b at h ⊢
      induction h with
      | refl => exact ⟨c, rfl, (off_iff ..).2 hc, .refl⟩
      | tail _ h ih =>
        obtain ⟨x, rfl, hx, hl⟩ := ih
        obtain ⟨y, rfl, hy⟩ := exists_off F₀ C h.1
        exact ⟨y, rfl, hy, hl.tail ⟨hx, hy, fun h0 =>
          h.2 ((intersection_isotopyClass x y).trans (congrArg _ h0))⟩⟩
    exact (isotopyClass M).injective he ▸ hl

/-- **Families that fill the complement** of a multicurve are the same. -/
theorem fills_iff : (M.curveData F₀).Fills C P ↔
    FillsComplement (C.map (isotopyClass M)) (P.map (isotopyClass M)) := by
  have key : ∀ c, (∃ p ∈ P, M.inter p c ≠ 0) ↔ ∃ b ∈ (P.map (isotopyClass M) : Set _),
      (isotopyClass M c).intersection b ≠ 0 := fun c => by
    simp [intersection_isotopyClass, M.inter_comm c]
  constructor
  · intro h a ha
    obtain ⟨c, rfl, hc⟩ := exists_off F₀ C ha
    exact (key c).1 (h c hc)
  · exact fun h c hc => (key c).2 (h _ ((off_iff ..).1 hc))

/-- Curves that are isotopic carry the same class of elements. -/
theorem eq_of_isotopicB {γ δ : Canon.SimpleClosedCurve (𝓡 2) M.carrier} {c d : M.Curve}
    (hc : M.Carries γ c.1) (hd : M.Carries δ d.1) (h : IsotopicB γ.range δ.range) : c = d :=
  Subtype.ext (hc.unique (hd.of_isHomotopicTo (exists_sign_loopHomotopic_of_isotopicB
    γ.contMDiff_toFun.continuous γ.periodic γ.injective_mod δ.contMDiff_toFun.continuous δ.periodic
    δ.injective_mod h)))

/-- A homeomorphism carries a curve with the class `c` to one that is isotopic to the curves with
the class to which it moves `c`. -/
theorem isotopicB_image {h : M.carrier ≃ₜ M.carrier} {c d : M.Curve}
    (hcd : CurveClass.map h (isotopyClass M c) = isotopyClass M d)
    {γ δ : Canon.SimpleClosedCurve (𝓡 2) M.carrier} (hc : M.Carries γ c.1) (hd : M.Carries δ d.1) :
    IsotopicB (h '' γ.range) δ.range := by
  rw [← curveClass_eq hc, ← curveClass_eq hd] at hcd
  obtain ⟨F, hF, h0, -, h1⟩ := CurveClass.mk_eq_mk_iff.1 hcd
  exact h1 ▸ isotopicB_image_of_family hF h0 _

/-- The empty set is a system of every tuple of automorphisms. -/
theorem isSystem_empty {r : ℕ} (φ : Fin r → MulAut (SurfaceGroup G)) :
    (M.curveData F₀).IsSystem φ ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => absurd h (Finset.notMem_empty _)⟩

/-- **Reduction systems**: a finite set of curves, not empty, is a system of a tuple of
automorphisms exactly when its members are carried by curves that form a reduction system of the
homeomorphisms by which the automorphisms act. -/
theorem isSystem_iff [Nonempty C] {r : ℕ} {φ : Fin r → MulAut (SurfaceGroup G)}
    {h : Fin r → M.carrier ≃ₜ M.carrier}
    (hh : ∀ i c, CurveClass.map (h i) (isotopyClass M c) = isotopyClass M (φ i • c)) :
    (M.curveData F₀).IsSystem φ C ↔
      ∃ γ : C → Canon.SimpleClosedCurve (𝓡 2) M.carrier, (∀ c, M.Carries (γ c) c.1.1) ∧
        IsEssentialMulticurve (range fun c => (γ c).range) ∧
        ∀ i, Published2.IsReductionSystem (h i) (range fun c => (γ c).range) := by
  constructor
  · intro hC
    obtain ⟨o⟩ := M.nonempty_orientation
    choose γ₀ hγ₀ using fun c : C => c.1.2
    obtain ⟨e, he, hhom⟩ := Canon.SimpleClosedCurve.exists_isMinimalFamily o
      (fun k => γ₀ (C.equivFin.symm k)) fun k => (hγ₀ _).not_null
    have hγ (c : C) : M.Carries (e (C.equivFin c)) c.1.1 := by
      have := (hγ₀ _).of_isHomotopicTo (hhom (C.equivFin c))
      rwa [C.equivFin.symm_apply_apply] at this
    have hd {c d : C} (hcd : c ≠ d) :
        Disjoint (e (C.equivFin c)).range (e (C.equivFin d)).range := by
      have hne := C.equivFin.injective.ne hcd
      have h0 := MarkedSurface.inter_eq_ncard (hγ c) (hγ d) (he.transverse hne) (he.minimal hne)
      rw [disjoint_iff_inter_eq_empty,
        ← ncard_eq_zero (Canon.finite_inter_range o (he.transverse hne)), ← h0]
      exact hC.1 c c.2 d d.2
    have hM : IsEssentialMulticurve (range fun c => (e (C.equivFin c)).range) := by
      refine ⟨range_nonempty _, finite_range _, ?_, ?_⟩
      · rintro _ ⟨c, rfl⟩
        refine ⟨(e _).isSimpleClosedCurve_range, fun h => ?_,
          not_isPeripheralLoop_of_compactSpace _⟩
        obtain ⟨z, hz⟩ := h.exists_loopHomotopic_const (e _).contMDiff_toFun.continuous
          (e _).periodic fun t => mem_range_self t
        exact (hγ c).not_null z hz
      · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ hcd
        have hcd : c ≠ d := fun h => hcd (h ▸ rfl)
        exact ⟨hd hcd, fun h => hcd (Subtype.ext (eq_of_isotopicB (hγ c) (hγ d) h))⟩
    refine ⟨_, hγ, hM, fun i => ⟨hM, ?_⟩⟩
    rintro _ ⟨c, rfl⟩
    exact ⟨_, ⟨⟨φ i • c.1, hC.2 i c c.2⟩, rfl⟩, isotopicB_image (hh i c) (hγ c) (hγ ⟨_, _⟩)⟩
  · rintro ⟨γ, hγ, hM, hi⟩
    refine ⟨fun c hc d hd => ?_, fun i c hc => ?_⟩
    · rcases eq_or_ne c d with rfl | hcd
      · exact M.inter_self c
      · have h0 : (γ ⟨c, hc⟩).range ∩ (γ ⟨d, hd⟩).range = ∅ :=
          disjoint_iff_inter_eq_empty.1 (hM.2.2.2 ⟨⟨c, hc⟩, rfl⟩ ⟨⟨d, hd⟩, rfl⟩ fun h => hcd
            (eq_of_isotopicB (hγ ⟨c, hc⟩) (hγ ⟨d, hd⟩) ((congrArg _ h).mp (.refl _)))).1
        have := MarkedSurface.inter_le_ncard (hγ ⟨c, hc⟩) (hγ ⟨d, hd⟩) (h0 ▸ finite_empty)
        rwa [h0, ncard_empty, Nat.le_zero] at this
    · obtain ⟨_, ⟨d, rfl⟩, h'⟩ := (hi i).exists_isotopicB _ ⟨⟨c, hc⟩, rfl⟩
      obtain ⟨δ, hδ⟩ := (φ i • c).2
      have h₁ := (isotopicB_image (hh i c) (hγ ⟨c, hc⟩) hδ).symm.trans h'
      exact eq_of_isotopicB hδ (hγ d) h₁ ▸ d.2

end Published3.Links.CurveData
