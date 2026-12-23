/-
Digging along a row of clasps and along its mirror image.
-/
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Exterior
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugUnique
import Canon.Lemmas.StatementNotions.Tubes.Mirror

/-!
# A row of clasps and its mirror image

The exterior of a row of clasps is a product over the surface, so what is dug from the row is a
mapping cylinder.  The mirror image of the row is the row upside down, so what is dug from it is the
mapping cylinder of the inverse.

## Main results

* `StatementNotions.mirrorTube_claspTube`: the mirror image is the row upside down.
* `StatementNotions.exists_inverse_digs`: the two cobordisms are inverse to each other.
-/

open FiniteTypeFoundations FiniteTypeFoundations.Clasp Set Topology
open scoped unitInterval ComplexConjugate

noncomputable section

namespace StatementNotions

variable {g : ℕ}

/-- The reflection that exchanges the top and the bottom. -/
def levelMirror (q : Space) : Space :=
  !₂[q 0, q 1, -q 2]

theorem levelMirror_levelMirror (q : Space) : levelMirror (levelMirror q) = q :=
  PiLp.ext fun k => by fin_cases k <;> simp [levelMirror]

/-- **The mirror image of a row of clasps** is the row upside down. -/
theorem mirrorTube_claspTube (a : ArcIndex g g) (t : ℝ) (w : ℂ) :
    mirrorTube (claspTube a) (t, w) = levelMirror (claspTube a.swap (1 - t, w)) := by
  have hside (T : ℝ) : hookSide (-T) = -hookSide T := by
    have h := Real.smoothTransition_one_sub ((T + 1) / 2)
    rw [hookSide, hookSide, show (-T + 1) / 2 = 1 - (T + 1) / 2 by ring, h]
    ring
  have hrise (T : ℝ) : hookRise (-T) = hookRise T := by
    rw [hookRise, hookRise, hside, neg_mul_neg]
  have hT : hookParam (1 - t) = -hookParam t := by unfold hookParam; ring
  have ho : outward (-hookParam t) = outward (hookParam t) := by rw [outward, hrise, outward]
  have hd : discScale (-hookParam t) = discScale (hookParam t) := by rw [discScale, ho, discScale]
  have hs : hookSize (-hookParam t) w = hookSize (hookParam t) (-conj w) := by
    simp [hookSize, hd]
  have hh (l : ℝ) : hookHeight (-hookParam t) l = hookHeight (hookParam t) l := by
    rw [hookHeight, hrise, hookHeight]
  have hf : faceSign a.swap = -faceSign a := by cases a <;> simp [Clasp.faceSign]
  have hp : pair a.swap = pair a := by cases a <;> rfl
  have ha : Clasp.angle a.swap (-hookParam t) = -Clasp.angle a (hookParam t) := by
    rw [Clasp.angle, ho, hf, Clasp.angle]; ring
  refine PiLp.ext fun k => ?_
  simp only [mirrorTube, depthMirrorEquiv_apply, levelMirror, claspTube, hT, hs, hh, hf, hp, ha, hd,
    hside, handlePoint, Real.cos_neg, Real.sin_neg]
  fin_cases k <;> simp <;> ring

/-- A cobordism embedded onto a **product over the surface** is a mapping cylinder. -/
theorem equivalent_mappingCylinder {X : Type} [TopologicalSpace X] {M : Cobordism g g}
    {φ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ) {j : M.carrier → X}
    (hj : IsEmbedding j) {Φ : standardSurface g × Icc (-1 : ℝ) 1 → X} (hΦ : IsEmbedding Φ)
    (hr : range j = range Φ) (ht : ∀ x, j (M.top x) = Φ (φ x, ⟨1, by norm_num⟩))
    (hb : ∀ x, j (M.bottom x) = Φ (x, ⟨-1, by norm_num⟩))
    (hs : ∀ p : sideFaces,
      j (M.side p) = Φ (Cobordism.rimPoint p, ⟨(p : Space) 2, abs_le.1 p.2.2⟩)) :
    M.Equivalent (Cobordism.mappingCylinder φ hφ) := by
  let e : M.carrier ≃ₜ standardSurface g × Icc (-1 : ℝ) 1 :=
    (hj.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hΦ.toHomeomorph.symm
  have he (x : M.carrier) {y} (h : j x = Φ y) : e x = y :=
    hΦ.injective ((congrArg Subtype.val (hΦ.toHomeomorph.apply_symm_apply _)).trans h)
  refine Cobordism.equivalent_of_homeomorph (N := Cobordism.mappingCylinder φ hφ) e fun p => ?_
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · exact (he _ (ht x)).trans (Cobordism.mappingCylinder_top hφ x).symm
  · exact (he _ (hs y)).trans (Cobordism.mappingCylinder_side hφ y).symm
  · exact (he _ (hb x)).trans (Cobordism.mappingCylinder_bottom hφ x).symm

/-- A homeomorphism that exchanges the components at the top with those at the bottom carries the
exterior to the exterior. -/
theorem image_exterior_of_swap {T T' : BottomTopTangle g g} (V : T'.carrier ≃ₜ T.carrier)
    (hV : ∀ a p, V (T'.tube a p) = T.tube a.swap (σ p.1, p.2)) : V '' T'.exterior = T.exterior := by
  have h (a : ArcIndex g g) : V '' T'.openTube a = T.openTube a.swap := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨(σ p.1, p.2), hp, (hV a p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨(σ p.1, p.2), hp, rfl⟩, (hV a _).trans (by rw [unitInterval.symm_symm])⟩
  rw [BottomTopTangle.exterior, BottomTopTangle.exterior, image_compl_eq V.bijective, image_iUnion]
  simp only [h]
  exact congrArg compl ((Equiv.sumComm _ _).surjective.iUnion_comp fun a => T.openTube a)

/-- **What is dug from a row of clasps is inverse to what is dug from its mirror image.** -/
theorem exists_inverse_digs {S : FramedTangleB (g + g) 0}
    (hS : AreTubesOf S (claspTube (g := g)) fun j => j.elim0) :
    ∃ (T' : BottomTopTangle g g) (M M' : Cobordism g g), IsSurgeryOn S.mirror T' ∧
      IsDugFrom M (claspBottomTop g) ∧ IsDugFrom M' T' ∧
        CobordismClass.comp (CobordismClass.mk M) (CobordismClass.mk M') =
          CobordismClass.mk (Cobordism.identity g) := by
  set T := claspBottomTop g
  obtain ⟨T', e, hT', hparam, htube⟩ := exists_cubeTangle (areTubesOf_mirror hS)
  obtain ⟨M, j, hj⟩ := Tubes.exists_isEvidentDig T
  obtain ⟨M', j', hj'⟩ := Tubes.exists_isEvidentDig T'
  refine ⟨T', M, M', hT', isDugFrom_iff_isEvidentDig.2 ⟨j, hj⟩,
    isDugFrom_iff_isEvidentDig.2 ⟨j', hj'⟩, ?_⟩
  obtain ⟨Dt, hDti, hDtf, hDtt, -, hDtr⟩ := T.isFaceArcs_top.exists_map T
  obtain ⟨Db, hDbi, hDbf, hDbt, -, hDbr⟩ := T.isFaceArcs_bottom.exists_map T
  obtain ⟨h, Ψ, hh : FixesRim h, hΨ, hΨr, hΨt, hΨb, hΨs⟩ := exists_claspExteriorProduct g
    (fun top => if top then Dt else Db) (fun top => by cases top; exacts [hDbi, hDti])
    (fun top => by cases top; exacts [hDbf, hDtf]) (fun top => by cases top; exacts [hDbr, hDtr])
  simp only [if_true, Bool.false_eq_true, if_false] at hΨt hΨb
  have hM : M.Equivalent (Cobordism.mappingCylinder h hh) := by
    refine equivalent_mappingCylinder hh hj.isEmbedding
      (Φ := fun p => Ψ (h.symm p.1, p.2)) (hΨ.comp (h.symm.prodCongr (.refl _)).isEmbedding)
      ?_ (fun x => ?_) (fun x => ?_) fun p => ?_
    · exact hj.range_eq.trans (hΨr.symm.trans
        ((h.symm.prodCongr (.refl _)).surjective.range_comp Ψ).symm)
    · rw [h.symm_apply_apply, hΨt, hj.top_eq hDtf hDtt]
    · rw [hΨb, h.apply_symm_apply, hj.bottom_eq hDbf hDbt]
    · rw [hh.symm _ (Cobordism.max_abs_rimPoint p), hj.side_eq]
      exact (hΨs _ p _ (by simp [Cobordism.rimPoint, vertical])
        (by simp [Cobordism.rimPoint, vertical]) rfl).symm
  let m : ↥standardCube ≃ₜ ↥standardCube :=
    { toFun := fun q => ⟨levelMirror q, q.2.1, q.2.2.1, (abs_neg _).trans_le q.2.2.2⟩
      invFun := fun q => ⟨levelMirror q, q.2.1, q.2.2.1, (abs_neg _).trans_le q.2.2.2⟩
      left_inv := fun q => Subtype.ext (levelMirror_levelMirror q)
      right_inv := fun q => Subtype.ext (levelMirror_levelMirror q)
      continuous_toFun := by unfold levelMirror; fun_prop
      continuous_invFun := by unfold levelMirror; fun_prop }
  let V : T'.carrier ≃ₜ T.carrier := e.trans m
  have hVt (a : ArcIndex g g) (p : TubeDomain) :
      V (T'.tube a p) = T.tube a.swap (σ p.1, p.2) :=
    Subtype.ext ((congrArg levelMirror ((htube a p).trans
      (mirrorTube_claspTube a _ _))).trans (levelMirror_levelMirror _))
  have hVf (top : Bool) (x : standardSurface g) :
      V (T'.param (faceUnder top x)) = T.param (faceUnder (!top) x) := by
    refine Subtype.ext ((congrArg levelMirror (hparam _)).trans ?_)
    show _ = (faceUnder (!top) x : Space)
    rw [coe_faceUnder, coe_faceUnder]
    cases top <;> exact PiLp.ext fun k => by fin_cases k <;> simp [levelMirror, faceHeight]
  have hM' : M'.Equivalent (Cobordism.mappingCylinder h.symm hh.symm) := by
    let n : Icc (-1 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1 := (Homeomorph.neg ℝ).subtype fun x => by
      simp [neg_le, and_comm]
    refine equivalent_mappingCylinder hh.symm (V.isEmbedding.comp hj'.isEmbedding)
      (Φ := fun p => Ψ (p.1, n p.2)) (hΨ.comp ((Homeomorph.refl _).prodCongr n).isEmbedding)
      ?_ (fun x => ?_) (fun x => ?_) fun p => ?_
    · rw [range_comp, hj'.range_eq, image_exterior_of_swap V hVt]
      exact hΨr.symm.trans (((Homeomorph.refl _).prodCongr n).surjective.range_comp Ψ).symm
    · have hn : n ⟨1, by norm_num⟩ = ⟨-1, by norm_num⟩ := rfl
      show V (j' (M'.top x)) = _
      rw [hn, hΨb, h.apply_symm_apply]
      rcases (range_handleTube_union_flatPart g).symm.subset (mem_univ x) with ⟨⟨k, t, ζ⟩, rfl⟩ | hx
      · rw [hj'.top_tube, hDbt, hVt]
        exact congrArg (T.tube (.inr k)) (Prod.ext (unitInterval.symm_symm t) rfl)
      · rw [hj'.top_flat x hx, hDbf x hx, hVf]
        rfl
    · have hn : n ⟨-1, by norm_num⟩ = ⟨1, by norm_num⟩ := Subtype.ext (neg_neg 1)
      show V (j' (M'.bottom x)) = _
      rw [hn, hΨt]
      rcases (range_handleTube_union_flatPart g).symm.subset (mem_univ x) with ⟨⟨k, t, ζ⟩, rfl⟩ | hx
      · rw [hj'.bottom_tube, hDtt, hVt]
        rfl
      · rw [hj'.bottom_flat x hx, hDtf x hx, hVf]
        rfl
    · let q : sideFaces := ⟨levelMirror p, p.2.1, (abs_neg _).trans_le p.2.2⟩
      show V (j' (M'.side p)) = _
      rw [hj'.side_eq]
      refine Eq.trans (b := T.side q) ?_ (hΨs _ q _ ?_ ?_ rfl).symm
      · exact Subtype.ext (congrArg levelMirror (hparam _))
      · simp [q, levelMirror, Cobordism.rimPoint, vertical]
      · simp [q, levelMirror, Cobordism.rimPoint, vertical]
  rw [show CobordismClass.mk M = CobordismClass.mk _ from Quot.sound hM,
    show CobordismClass.mk M' = CobordismClass.mk _ from Quot.sound hM',
    CobordismClass.comp_mk (Cobordism.isComposite_mappingCylinder hh hh.symm)]
  simp only [Homeomorph.self_trans_symm]
  exact Quot.sound Cobordism.equivalent_mappingCylinder_refl

end StatementNotions

end
