import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CircleProduct
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietorisExact

/-!
# The Mayer–Vietoris sequence of a Dehn filling

A filling is the union of the open solid torus and the complement of its core, which have the
homotopy types of a circle and of the filled manifold and meet in a punctured open solid torus,
of the homotopy type of a torus.

## Main results

* `Canon.IsDehnFillingBy.exists_homologyBoundary`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

open SolidTorus

/-- The open solid torus without its core. -/
abbrev openPuncturedPart : Set SolidTorus := {p | ‖(p.2 : ℂ)‖ < 1 ∧ (p.2 : ℂ) ≠ 0}

/-- The point of the solid torus half way out along the ray through a point of the torus. -/
def halfwayPoint (t : Torus) : SolidTorus :=
  (t.1, ⟨(t.2 : ℂ) / 2, mem_closedBall_zero_iff.2 (by simp [Circle.norm_coe]; norm_num)⟩)

lemma continuous_halfwayPoint : Continuous halfwayPoint := by
  unfold halfwayPoint; fun_prop

lemma halfwayPoint_mem (t : Torus) : halfwayPoint t ∈ openPuncturedPart := by
  refine ⟨?_, div_ne_zero (Circle.coe_ne_zero t.2) two_ne_zero⟩
  simp [halfwayPoint, Circle.norm_coe]
  norm_num

/-- The punctured open solid torus has the homotopy type of the torus. -/
theorem exists_torus_homotopyEquiv_openPuncturedPart :
    ∃ e : ContinuousMap.HomotopyEquiv Torus openPuncturedPart,
      ∀ t, (e.toFun t : SolidTorus) = halfwayPoint t := by
  let s : C(Torus, openPuncturedPart) := ⟨fun t => ⟨halfwayPoint t, halfwayPoint_mem t⟩,
    continuous_halfwayPoint.subtype_mk _⟩
  let q : C(openPuncturedPart, Torus) :=
    ⟨fun p => (p.1.1, circleRetraction ⟨(p.1.2 : ℂ), p.2.2⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk (circleRetraction.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))⟩
  let sc : I × openPuncturedPart → ℝ := fun x =>
    (1 - (x.1 : ℝ)) + x.1 / (2 * ‖(x.2.1.2 : ℂ)‖)
  have hsc : ∀ x, 0 < sc x ∧ ‖(x.2.1.2 : ℂ) * (sc x : ℂ)‖ < 1 := fun x => by
    have hn : 0 < ‖(x.2.1.2 : ℂ)‖ := norm_pos_iff.2 x.2.2.2
    have hlt := x.2.2.1
    have ht := x.1.2
    have hpos : 0 < sc x := by
      rcases ht.1.lt_or_eq with h | h
      · have : 0 < (x.1 : ℝ) / (2 * ‖(x.2.1.2 : ℂ)‖) := div_pos h (by positivity)
        simp only [sc]; linarith [ht.2]
      · simp [sc, ← h]
    refine ⟨hpos, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    simp only [sc]
    rw [mul_add, show ‖(x.2.1.2 : ℂ)‖ * ((x.1 : ℝ) / (2 * ‖(x.2.1.2 : ℂ)‖)) = x.1 / 2 by
      field_simp]
    rcases ht.1.lt_or_eq with h | h
    · nlinarith [ht.2]
    · rw [← h]; simpa using hlt
  have hcsc : Continuous sc :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).div (by fun_prop) fun x =>
        mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 x.2.2.2))
  let R : C(I × openPuncturedPart, openPuncturedPart) :=
    ⟨fun x => ⟨(x.2.1.1, ⟨(x.2.1.2 : ℂ) * (sc x : ℂ), mem_closedBall_zero_iff.2 (hsc x).2.le⟩),
      (hsc x).2, mul_ne_zero x.2.2.2 (Complex.ofReal_ne_zero.2 (hsc x).1.ne')⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        (((continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd))).mul
            (Complex.continuous_ofReal.comp hcsc)).subtype_mk _)).subtype_mk _⟩
  refine ⟨{
    toFun := s
    invFun := q
    left_inv := ?_
    right_inv := ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := R
      map_zero_left := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [R, sc])))
      map_one_left := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext ?_)) }⟩ }, fun t => rfl⟩
  · rw [show q.comp s = ContinuousMap.id Torus from ContinuousMap.ext fun t =>
      Prod.ext rfl (Subtype.ext (by
        simp [q, s, halfwayPoint, coe_circleRetraction, Complex.real_smul, Circle.norm_coe]
        ring))]
  · simp [R, sc, s, q, halfwayPoint, coe_circleRetraction, Complex.real_smul]
    ring

/-- The open solid torus has the homotopy type of the circle. -/
theorem exists_openPart_homotopyEquiv_circle :
    ∃ e : ContinuousMap.HomotopyEquiv (openPart : Set SolidTorus) Circle,
      ∀ p, e.toFun p = p.1.1 := by
  let s : C(Circle, (openPart : Set SolidTorus)) :=
    ⟨fun z => ⟨core z, by simp [core, openPart]⟩, Continuous.subtype_mk
      (by unfold core; fun_prop) fun z => by simp [core, openPart]⟩
  have hle : ∀ x : I × (openPart : Set SolidTorus),
      ‖(x.2.1.2 : ℂ) * ((1 - x.1 : ℝ) : ℂ)‖ < 1 := fun x => by
    have hlt : ‖(x.2.1.2 : ℂ)‖ < 1 := x.2.2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [x.1.2.2])]
    nlinarith [norm_nonneg (x.2.1.2 : ℂ), x.1.2.1, x.1.2.2]
  let R : C(I × (openPart : Set SolidTorus), (openPart : Set SolidTorus)) :=
    ⟨fun x => ⟨(x.2.1.1, ⟨(x.2.1.2 : ℂ) * ((1 - x.1 : ℝ) : ℂ),
      mem_closedBall_zero_iff.2 (hle x).le⟩), hle x⟩, by fun_prop⟩
  refine ⟨{
    toFun := ⟨fun p => p.1.1, by fun_prop⟩
    invFun := s
    left_inv := ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := R
      map_zero_left := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [R])))
      map_one_left := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (by simp [R, s, core]))) }⟩
    right_inv := ContinuousMap.Homotopic.refl _ }, fun p => rfl⟩

namespace IsDehnFillingBy

open SolidTorusCore

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {e : Torus → M} {s : Slope}
  {j : M → N} {h : Unit → SolidTorus → N}
  (hf : IsDehnFillingBy (fun _ : Unit => e) (fun _ => s) j h)

include hf

/-- The copy of the filled manifold, as a continuous map. -/
def copyMap : C(M, N) := ⟨j, hf.isClosedEmbedding.continuous⟩

/-- The gluing of the boundary of the solid torus, as a map into the filled manifold. -/
def gluing (φ : Torus ≃ₜ Torus) : C(Torus, M) :=
  ⟨e ∘ φ, (hf.isEmbedding ()).continuous.comp φ.continuous⟩

/-- The inclusion of the filled manifold in the complement of the core is a homotopy equivalence. -/
theorem exists_toCoreCompl_homotopyEquiv :
    ∃ E : ContinuousMap.HomotopyEquiv M (coreCompl (h ())), E.toFun = hf.toCoreCompl := by
  obtain ⟨φ, hφ⟩ := hf.exists_gluingMap ()
  obtain ⟨r, hra, -, hom⟩ := hf.exists_coreRetraction hφ
  exact ⟨⟨hf.toCoreCompl, r, by
    rw [show r.comp hf.toCoreCompl = ContinuousMap.id _ from ContinuousMap.ext hra], hom⟩, rfl⟩

variable {φ : Torus ≃ₜ Torus} (hφ : ∀ t, j (e (φ t)) = h () (boundaryMap t)) [T2Space N]

include hφ

/-- The data of the Mayer–Vietoris sequence: the three pieces and their maps, up to homotopy. -/
theorem exists_pieces :
    ∃ (U V : Set N) (_ : IsOpen U) (_ : IsOpen V) (_ : U ∪ V = univ)
      (eI : ContinuousMap.HomotopyEquiv Torus ↥(U ∩ V))
      (eU : ContinuousMap.HomotopyEquiv U Circle) (eV : ContinuousMap.HomotopyEquiv M V),
      (eU.toFun.comp ((ContinuousMap.inclusion inter_subset_left).comp eI.toFun) =
        ContinuousMap.fst) ∧
      ((ContinuousMap.inclusion inter_subset_right).comp eI.toFun).Homotopic
        (eV.toFun.comp (hf.gluing φ)) ∧
      (subtypeInclusion V).comp eV.toFun = hf.copyMap := by
  classical
  have hh := hf.isClosedEmbedding_solidTorus ()
  let U : Set N := h () '' openPart
  let V : Set N := coreCompl (h ())
  have hcover : U ∪ V = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ V
    · exact Or.inr hx
    · obtain ⟨z, rfl⟩ := not_not.1 hx
      exact Or.inl ⟨core z, by simp [core, openPart], rfl⟩
  have hI : h () '' openPuncturedPart = U ∩ V := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1, rfl⟩, (mem_coreCompl_iff hh p).2 hp.2⟩
    · rintro ⟨⟨p, hp, rfl⟩, hV⟩
      exact ⟨p, ⟨hp, (mem_coreCompl_iff hh p).1 hV⟩, rfl⟩
  let gI := (hh.isEmbedding.homeomorphImage openPuncturedPart).trans (Homeomorph.setCongr hI)
  let gU := hh.isEmbedding.homeomorphImage openPart
  obtain ⟨eT, heT⟩ := exists_torus_homotopyEquiv_openPuncturedPart
  obtain ⟨eC, heC⟩ := exists_openPart_homotopyEquiv_circle
  obtain ⟨eV, heV⟩ := hf.exists_toCoreCompl_homotopyEquiv
  refine ⟨U, V, hf.isOpen_image_openPart, isOpen_coreCompl hh, hcover,
    eT.trans gI.toHomotopyEquiv, gU.symm.toHomotopyEquiv.trans eC, eV, ?_, ?_, ?_⟩
  · refine ContinuousMap.ext fun t => ?_
    show eC.toFun (gU.symm _) = t.1
    rw [heC]
    have : gU.symm (Set.inclusion inter_subset_left (gI (eT.toFun t))) =
        ⟨(eT.toFun t).1, (eT.toFun t).2.1⟩ :=
      gU.injective (by rw [gU.apply_symm_apply]; exact Subtype.ext rfl)
    refine (congrArg (fun p : (openPart : Set SolidTorus) => p.1.1) this).trans ?_
    simp [heT, halfwayPoint]
  · -- push the half-way torus out to the boundary
    let sc : I → ℝ := fun t => (1 + (t : ℝ)) / 2
    have hsc : ∀ (t : I) (w : Circle), ‖((sc t : ℂ) * w)‖ ≤ 1 ∧ (sc t : ℂ) * w ≠ 0 := fun t w => by
      have hpos : 0 < sc t := by simp only [sc]; linarith [t.2.1]
      refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') (Circle.coe_ne_zero w)⟩
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, Real.norm_of_nonneg hpos.le]
      simp only [sc]; linarith [t.2.2]
    let p : I × Torus → SolidTorus := fun x =>
      (x.2.1, ⟨(sc x.1 : ℂ) * x.2.2, mem_closedBall_zero_iff.2 (hsc x.1 x.2.2).1⟩)
    let R : C(I × Torus, V) := ⟨fun x => ⟨h () (p x),
        (mem_coreCompl_iff hh _).2 (hsc x.1 x.2.2).2⟩,
      (hh.continuous.comp (by fun_prop : Continuous p)).subtype_mk _⟩
    refine ⟨{
      toContinuousMap := R
      map_zero_left := fun t => Subtype.ext ?_
      map_one_left := fun t => Subtype.ext ?_ }⟩
    · show h () (p (0, t)) = h () (eT.toFun t).1
      rw [heT]
      exact congrArg (h ()) (Prod.ext rfl (Subtype.ext (by simp [p, sc, halfwayPoint]; ring)))
    · show h () (p (1, t)) = ((eV.toFun (hf.gluing φ t) : V) : N)
      rw [heV]
      show _ = j (e (φ t))
      rw [hφ]
      exact congrArg (h ()) (Prod.ext rfl (Subtype.ext (by simp [p, sc, boundaryMap])))
  · refine ContinuousMap.ext fun a => ?_
    show ((eV.toFun a : V) : N) = j a
    rw [heV]
    rfl

/-- The connecting homomorphism of a filling: it kills exactly the classes of the filled
manifold, and its image is what dies in the solid torus and in the filled manifold. -/
theorem exists_homologyBoundary :
    ∃ D : ReducedHomology N 2 →+ ReducedHomology Torus 1,
      (∀ x, D x = 0 ↔ ∃ a, reducedMap hf.copyMap 2 a = x) ∧
      ∀ y, (∃ x, D x = y) ↔
        reducedMap (ContinuousMap.fst : C(Torus, Circle)) 1 y = 0 ∧
          reducedMap (hf.gluing φ) 1 y = 0 := by
  obtain ⟨U, V, hU, hV, hcover, eI, eU, eV, hfst, hglue, hcopy⟩ := hf.exists_pieces hφ
  let εI := reducedEquivOfHomotopyEquiv eI 1
  let εU := reducedEquivOfHomotopyEquiv eU 1
  let εV := reducedEquivOfHomotopyEquiv eV 1
  have left : ∀ y, εU (reducedMap (ContinuousMap.inclusion inter_subset_left) 1 (εI y)) =
      reducedMap ContinuousMap.fst 1 y := fun y => by
    rw [← hfst, reducedMap_comp, reducedMap_comp]; rfl
  have right : ∀ y, reducedMap (ContinuousMap.inclusion inter_subset_right) 1 (εI y) =
      εV (reducedMap (hf.gluing φ) 1 y) := fun y => by
    have := congrArg (fun F => F y) (reducedMap_eq_of_homotopic (n := 1) hglue)
    simp only [reducedMap_comp] at this
    exact this
  have : Subsingleton (ReducedHomology U 2) := by
    have : Subsingleton (ReducedHomology Circle 2) :=
      (reducedHomology_sphere 1 ℂ Complex.finrank_real_complex).2 2 (by norm_num)
    exact (reducedEquivOfHomotopyEquiv eU 2).injective.subsingleton
  refine ⟨εI.symm.toAddMonoidHom.comp (connectingMap hU hV hcover 1), fun x => ?_, fun y => ?_⟩
  · constructor
    · intro hx
      obtain ⟨u, v, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcover
        (εI.symm.map_eq_zero_iff.1 hx)
      obtain ⟨a, rfl⟩ := (reducedEquivOfHomotopyEquiv eV 2).surjective v
      refine ⟨a, ?_⟩
      rw [Subsingleton.elim u 0, map_zero, zero_add, ← hcopy, reducedMap_comp]
      rfl
    · rintro ⟨a, rfl⟩
      show εI.symm (connectingMap hU hV hcover 1 _) = 0
      rw [← hcopy, reducedMap_comp, connectingMap_reducedMap_right, map_zero]
  · constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨hl, hr⟩ := reducedMap_inclusion_connectingMap hU hV hcover x
      refine ⟨?_, εV.map_eq_zero_iff.1 ?_⟩
      · rw [← left]
        show εU (reducedMap _ 1 (εI (εI.symm _))) = 0
        rw [εI.apply_symm_apply, hl, map_zero]
      · rw [← right]
        show reducedMap _ 1 (εI (εI.symm _)) = 0
        rw [εI.apply_symm_apply, hr]
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx⟩ := exists_connectingMap_eq hU hV hcover (y := εI y)
        (εU.map_eq_zero_iff.1 ((left y).trans h1)) ((right y).trans (by rw [h2, map_zero]))
      exact ⟨x, by show εI.symm (connectingMap hU hV hcover 1 x) = y; rw [hx, εI.symm_apply_apply]⟩

end IsDehnFillingBy

end Canon

end
