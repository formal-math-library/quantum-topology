import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.ContractibleLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.CoreWords
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.DiagonalImage
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.SphereTorus
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.TwistedImages
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TransportCurves

/-!
# The bottom of the meridian lattice

Inside a stack of cores the diagonal loop is a trivial circle and the untwisted loop is, with one
kink, a graph curve of the lattice. The powers of `-A³` that the isotopies leave open are fixed by
the values in the three-sphere. Outside a stack the loop twisted twice is, up to framing, a
meridian.

## Main results

* `Canon.PretzelTwoThree.collarClass_diagonal_mul_cores`
* `Canon.PretzelTwoThree.collarClass_untwisted_mul_cores`
* `Canon.PretzelTwoThree.exists_isMeridianExtension_cores_mul_twice`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.FourPuncturedSphere (pairLoop holeLoop twistedLoop)

variable {n : ℤ}

/-- The points of a stack lie on one side of the top level. -/
lemma side_sq_stack {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {a b : ℕ}
    {L : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : IsStraightLink n L (coreStack (stackTime σ) a b)) {p} (hp : p ∈ L.image) :
    ∃ k, p.1.1 2 ^ 2 + p.1.1 3 ^ 2 = knotRadius (stackTime σ k) ^ 2 := by
  obtain ⟨y, hy, e⟩ := hL.image_val.le (mem_image_of_mem _ hp)
  have key : ∀ k w t, y = coreCircle w (stackTime σ k) t →
      p.1.1 2 ^ 2 + p.1.1 3 ^ 2 = knotRadius (stackTime σ k) ^ 2 := fun k w t h => by
    rw [← e, h]
    exact side_sq_straightPoint (by linarith [(stackTime_mem hσ k).1])
      (by linarith [(stackTime_mem hσ k).2]) t w
  simp only [coreStack, mem_union, mem_iUnion, exists_prop] at hy
  rcases hy with ⟨k, -, t, h⟩ | ⟨k, -, t, h⟩ <;> exact ⟨k, key k _ t h.symm⟩

variable {S : Type*} [CommRing S] {B : Sˣ}

/-- The loops of the band and of the middle point are the cores on the level. -/
lemma levelHom_coreProduct (a b : ℕ) :
    levelHom S B ((pairLoop 1).skein Skein.FourPuncturedSphere.orientation S B ^ b *
      (holeLoop 1).skein Skein.FourPuncturedSphere.orientation S B ^ a) = coreWord S B a b := by
  rw [map_mul, map_pow, map_pow, levelHom_pairLoop_one, levelHom_holeLoop_middle]
  rfl

lemma fillSides_coreSkein {w : ℝ} (hw : w = 0 ∨ w = 1 / 2) :
    fillSides S B (coreSkein S B hw) = torusCore S B :=
  fillSides_graph (g := fun _ => w) (fun _ => rfl) (isLevelLoop_core hw)

lemma fillSides_coreWord (a b : ℕ) :
    fillSides S B (coreWord S B a b) = torusCore S B ^ (a + b) := by
  rw [coreWord, map_mul, map_pow, map_pow, fillSides_coreSkein, fillSides_coreSkein, ← pow_add,
    add_comm]

/-- In the three-sphere parallel circles along the inner circle are trivial circles. -/
lemma torusSphereValue_torusCore_pow (m : ℕ) :
    torusSphereValue S B (torusCore S B ^ m) = (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ m := by
  have h := sphereValue_collarClass (R := S) (A := B) 0 (coreWord S B m 0)
  rw [collarClass_coreWord, fillSides_coreWord, sphereValue_coreClass, add_zero] at h
  exact h.symm

/-- A stack with a loop at the top level as a union of links. -/
lemma exists_straightClass_stack_union {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {e : ℝ → ℝ × ℝ}
    (he : IsLevelLoop e) (a b : ℕ) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (L ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement) (hd : Disjoint L.image ν.image),
      IsStraightLink n L (coreStack (stackTime σ) a b) ∧
      IsStraightBand n ν (levelCurve (18 / 100) e) ∧
      straightClass n R A (coreStack (stackTime σ) a b ∪ range (levelCurve (18 / 100) e)) =
        SkeinModule.mk _ R A (L.union ν hd) := by
  obtain ⟨-, L, hL⟩ := isStraightSet_stack (n := n) hσ a b
  obtain ⟨hk, ha⟩ := isStraightKnot_levelCurve (θ := 18 / 100) he ⟨by norm_num, by norm_num⟩
  obtain ⟨ν, hν⟩ := exists_isStraightBand (n := n) hk ha
  have hd : Disjoint L.image ν.image := Knot.IsSpaceBand.disjoint hν fun t p hp h => by
    obtain ⟨k, hk'⟩ := side_sq_stack hσ hL hp
    have e' := side_sq_straightPoint (n := n) (θ := 18 / 100) (by norm_num) (by norm_num)
      (e t).1 (e t).2
    rw [show toSphereThree (straightPoint n ((e t).1, (e t).2, 18 / 100)) = p.1 from h, hk'] at e'
    obtain ⟨m₁, m₂⟩ := stackTime_side k
    obtain ⟨u₁, u₂⟩ := stackTime_mem hσ k
    rcases hσ with rfl | rfl
    · exact (knotRadius_sq_lt_of_lt (by norm_num) m₁ (by linarith)).ne' e'
    · exact (knotRadius_sq_lt_of_lt (by linarith) m₂ (by norm_num)).ne e'
  exact ⟨L, ν, hd, hL, hν, straightClass_eq (hL.union hν.isStraightLink hd) A⟩

/-- Outside cores the loop twisted twice is, up to framing, a meridian beside them. -/
theorem exists_isMeridianExtension_cores_mul_twice (a b : ℕ) :
    ∃ L U, (modelKnot n).IsMeridianExtension L U ∧
      SkeinModule.mk _ S B L = coreClass n S B a b ∧
      Skein.IsFramingMultiple (modelKnot n).complementOrientation S B
        (collarClass n S B (levelHom S B
          ((pairLoop 1).skein Skein.FourPuncturedSphere.orientation S B ^ b *
            (holeLoop 1).skein Skein.FourPuncturedSphere.orientation S B ^ a *
              twistedLoop S B (0 + 2))))
        (SkeinModule.mk _ S B U) := by
  have hh : IsCrossGraph (-2) (-1) fun u => pairGraph u - 1 := by
    obtain ⟨h₁, h₂, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := isCrossGraph_pairGraph
    exact ⟨h₁.sub contDiff_const, fun u => by simp only [h₂ u],
      ⟨by push_cast at a₁ ⊢; linarith, by push_cast at a₂ ⊢; linarith⟩,
      ⟨by push_cast at b₁ ⊢; linarith, by push_cast at b₂ ⊢; linarith⟩⟩
  set e := fun u => alongShear ((-1 : ℤ) : ℝ) (u, pairGraph u - 1)
  have he : IsLevelLoop e := hh.isLevelLoop.map (isSideShear_alongShear (-1))
  have hlevel : levelHom S B (twistedLoop S B (0 + 2)) =
      he.curve.skein levelOrientation S B := by
    rw [show (0 : ℤ) + 2 = 2 * 1 by norm_num, levelHom_twistedLoop_two_mul]
    refine skein_curve_eq_of_translate _ _ 0 (-1) fun t => ?_
    rw [← alongShear_add_int]
    simp [e, sub_eq_add_neg]
  rw [map_mul, levelHom_coreProduct, hlevel, collarClass_coreWord_mul he]
  obtain ⟨L, ν, hd, hL, hν, hu⟩ :=
    exists_straightClass_stack_union (n := n) (σ := -1) (.inr rfl) he a b S B
  obtain ⟨U, hU, hm⟩ := exists_isMeridianExtension_union_topLoop hh (fun p hp => by
    obtain ⟨k, hk⟩ := side_sq_stack (.inr rfl) hL hp
    rw [hk]
    exact knotRadius_sq_lt_of_lt (by linarith [(stackTime_mem (σ := -1) (.inr rfl) k).1])
      (stackTime_side k).2 (by norm_num)) hν hd B
  exact ⟨L, U, hU, (straightClass_eq hL B).symm.trans
    (straightClass_stack_eq_coreClass n S B (.inr rfl) a b), hu ▸ hm⟩

variable [IsDomain S] (hB : ∀ k : ℤ, B ^ k = 1 → k = 0)
  (hδ : -(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2 ≠ 0)

include hB hδ in
/-- Inside cores the diagonal loop is a trivial circle. -/
theorem collarClass_diagonal_mul_cores (a b : ℕ) :
    collarClass n S B (levelHom S B (twistedLoop S B (-3 + 2) *
        ((pairLoop 1).skein Skein.FourPuncturedSphere.orientation S B ^ b *
          (holeLoop 1).skein Skein.FourPuncturedSphere.orientation S B ^ a))) =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) • coreClass n S B a b := by
  obtain ⟨e, he, hdiag⟩ := exists_isCellLoop_diagonalLoop
  rw [map_mul, levelHom_coreProduct, show (-3 : ℤ) + 2 = -1 by norm_num,
    Skein.FourPuncturedSphere.twistedLoop_neg_one, hdiag]
  have hval : (modelKnot n).sphereValue B (collarClass n S B
      (he.isLevelLoop.curve.skein levelOrientation S B * coreWord S B a b)) =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) * (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ (a + b) := by
    rw [sphereValue_collarClass, map_mul, fillSides_cellLoop he, fillSides_coreWord,
      smul_mul_assoc, one_mul, map_smul, torusSphereValue_torusCore_pow, smul_eq_mul]
  have h := collarClass_loops_mul_coreWord (n := n) (R := S) (A := B)
    (e := fun _ : Fin 1 => e) (fun _ => he.isLevelLoop) (τ := fun _ => 18 / 100)
    (fun a b h => absurd (Subsingleton.elim a b) h.ne) (fun _ => by norm_num) a b
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    iUnion_const] at h
  obtain ⟨L, ν, hd, hL, hν, hu⟩ :=
    exists_straightClass_stack_union (n := n) (σ := 1) (.inl rfl) he.isLevelLoop a b S B
  rw [h, hu] at hval ⊢
  have hm := mk_union_cellLoop_isFramingMultiple (θ := 18 / 100) (L := L) (ν := ν)
    ⟨by norm_num, le_rfl⟩ he (fun p hp => by
      obtain ⟨k, hk⟩ := side_sq_stack (.inl rfl) hL hp
      rw [hk]
      exact knotRadius_sq_lt_of_lt (by norm_num) (stackTime_side k).1
        (by linarith [(stackTime_mem (σ := 1) (.inl rfl) k).2])) hν hd B
  rw [← straightClass_eq hL B, straightClass_stack_eq_coreClass n S B (.inl rfl)] at hm
  have hv : (modelKnot n).sphereValue B
      ((-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) • coreClass n S B a b) =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) * (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ (a + b) := by
    rw [map_smul, sphereValue_coreClass, smul_eq_mul]
  exact Knot.eq_of_isFramingMultiple_of_sphereValue hB hm (hval.trans hv.symm)
    (hv ▸ mul_ne_zero hδ (pow_ne_zero _ hδ))

include hB hδ in
/-- Inside cores the untwisted loop is the graph curve `(-2, 1)` with one kink. -/
theorem collarClass_untwisted_mul_cores (hbase : HasGraphBases n S B) (a b : ℕ) :
    collarClass n S B (levelHom S B (twistedLoop S B (-2 + 2) *
        ((pairLoop 1).skein Skein.FourPuncturedSphere.orientation S B ^ b *
          (holeLoop 1).skein Skein.FourPuncturedSphere.orientation S B ^ a))) =
      (-(B : S) ^ 3) • graphStackClass n S B 1 (-2) 1 a b := by
  have hlevel : levelHom S B (twistedLoop S B (-2 + 2)) =
      isCrossGraph_crossBase.isLevelLoop.curve.skein levelOrientation S B := by
    rw [show (-2 : ℤ) + 2 = 2 * 0 by norm_num, levelHom_twistedLoop_two_mul,
      skein_curve_eq_of_translate _ isCrossGraph_pairGraph.isLevelLoop 0 0
        fun t => by simp [alongShear]]
    exact skein_curve_eq_of_levelMoves
      (levelMove_crossGraph isCrossGraph_pairGraph isCrossGraph_crossBase) _ _
  rw [map_mul, levelHom_coreProduct, hlevel]
  have hval : (modelKnot n).sphereValue B (collarClass n S B
      (isCrossGraph_crossBase.isLevelLoop.curve.skein levelOrientation S B *
        coreWord S B a b)) = (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ (a + b + 1) := by
    rw [sphereValue_collarClass, map_mul,
      fillSides_graph isCrossGraph_crossBase.periodic isCrossGraph_crossBase.isLevelLoop,
      fillSides_coreWord, ← pow_succ', torusSphereValue_torusCore_pow]
  have h := collarClass_loops_mul_coreWord (n := n) (R := S) (A := B)
    (e := fun _ : Fin 1 => fun u => (u, crossBase u))
    (fun _ => isCrossGraph_crossBase.isLevelLoop) (τ := fun _ => 18 / 100)
    (fun a b h => absurd (Subsingleton.elim a b) h.ne) (fun _ => by norm_num) a b
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    iUnion_const] at h
  obtain ⟨g, hg, hfg⟩ := exists_isGraph_fallingGraph
  obtain ⟨L, ν, hd, hL, hν, hu⟩ := exists_straightClass_stack_union (n := n) (σ := 1) (.inl rfl)
    isCrossGraph_crossBase.isLevelLoop a b S B
  rw [h, hu] at hval ⊢
  have hout : ∀ p ∈ L.image, knotRadius (18 / 100) ^ 2 < p.1.1 2 ^ 2 + p.1.1 3 ^ 2 :=
    fun p hp => by
      obtain ⟨k, hk⟩ := side_sq_stack (.inl rfl) hL hp
      rw [hk]
      exact knotRadius_sq_lt_of_lt (by norm_num) (stackTime_side k).1
        (by linarith [(stackTime_mem (σ := 1) (.inl rfl) k).2])
  have hG : IsGraph ((-2 : ℤ) + 1) (-1) ((-1 : ℤ) + 1) g := hg
  obtain ⟨hk, ha⟩ := isStraightKnot_levelCurve (θ := 18 / 100) hG.isLevelLoop
    ⟨by norm_num, by norm_num⟩
  obtain ⟨ν', hν'⟩ := exists_isStraightBand (n := n) hk ha
  have hd' : Disjoint L.image ν'.image := Knot.IsSpaceBand.disjoint hν' fun t p hp =>
    straightPoint_ne_of_lt (by norm_num : (18 / 100 : ℝ) ≤ 22 / 100)
      (show (18 / 100 : ℝ) ∈ Icc (0 : ℝ) (18 / 100) from ⟨by norm_num, le_rfl⟩) (hout p hp)
  have hm := mk_union_crossBase_isFramingMultiple (θ := 18 / 100) ⟨by norm_num, le_rfl⟩ hfg hout
    hν hν' hd hd' B
  rw [← straightClass_eq (hL.union hν'.isStraightLink hd') B,
    straightClass_stack_graph B (.inl rfl) hG] at hm
  have hsph : ∀ L U, (modelKnot n).IsMeridianExtension L U →
      (modelKnot n).sphereValue B (SkeinModule.mk _ S B U) =
        (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) • (modelKnot n).sphereValue B (SkeinModule.mk _ S B L) :=
    fun _ _ h => Knot.sphereValue_meridianExtension h
  have hv : (modelKnot n).sphereValue B ((-(B : S) ^ 3) • graphStackClass n S B 1 (-2) 1 a b) =
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ (a + b + 1) := by
    have e := hbase.readout_outer ((modelKnot n).sphereValue B) hsph (-2) 1 a b
    rw [show Units.map (RingHom.id S).toMonoidHom B = B from Units.ext rfl,
      coreReadout_sphereValue, map_mul, loopEvaluation_monomialPair,
      loopEvaluation_graphValue] at e
    have hu : (-(B : S) ^ 3) * ↑((-B ^ 3 : Sˣ) ^ ((-2 : ℤ) + 1)) = 1 := by
      rw [show (-(B : S) ^ 3) = ((-B ^ 3 : Sˣ) : S) by simp, ← Units.val_mul,
        show ((-2 : ℤ) + 1) = -1 by norm_num, zpow_neg_one, mul_inv_cancel, Units.val_one]
    rw [map_smul, e, smul_eq_mul, pow_succ]
    linear_combination ((-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) ^ (a + b) *
      (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2)) * hu
  refine Knot.eq_of_isFramingMultiple_of_sphereValue hB (hm.trans ⟨-1, ?_⟩)
    (hval.trans hv.symm) (hv ▸ pow_ne_zero _ hδ)
  rw [smul_smul, show (-(B : S) ^ 3) = ((-(B ^ 3) : Sˣ) : S) by simp, ← Units.val_mul,
    zpow_neg_one, inv_mul_cancel, Units.val_one, one_smul]

end Canon.PretzelTwoThree

end
