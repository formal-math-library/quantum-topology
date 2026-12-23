import Canon.Other.Proofs.Lemmas.Knot.CableSurface.LevelEuler
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Seam

/-!
# The straight surface of a cable with rate `k ≠ 0`

For a straight surface of slope `a` with `c` circles and Euler characteristic `χ`, and
`k = p - q a ≠ 0`, the glued surface is a straight surface of slope `q² a` with `c` circles and
Euler characteristic `q χ + c |k| (1 - q)` in the exterior of the tube about the cable.

## Main results

* `Canon.CableSurface.StraightSurface.horizontal`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.CableSurface

/-- The rotation moves the framed pattern along itself. -/
theorem rotation_framedPatternMap (p : ℤ) (q : ℕ) (r : ℝ) (x : Circle × ℂ) :
    rotation p q r (framedPatternMap p q x) = framedPatternMap p q
      (Circle.exp r * x.1, (Circle.exp ((p * q : ℤ) * r) : ℂ) * x.2) := by
  have hz : (Circle.exp ((p * q : ℤ) * r) : ℂ) * x.2 *
      (((Circle.exp r * x.1) ^ (-(p * q)) : Circle) : ℂ) =
      x.2 * ((x.1 ^ (-(p * q)) : Circle) : ℂ) := by
    rw [mul_zpow, mul_comm (Circle.exp ((p * q : ℤ) * r) : ℂ), mul_assoc, ← Circle.coe_mul,
      ← mul_assoc, ← Circle.exp_intCast_mul, ← Circle.exp_add,
      show ((p * q : ℤ) : ℝ) * r + ((-(p * q) : ℤ) : ℝ) * r = 0 by push_cast; ring,
      Circle.exp_zero, one_mul]
  refine Prod.ext ?_ ?_
  · show Circle.exp (q * r) * x.1 ^ (q : ℤ) = (Circle.exp r * x.1) ^ (q : ℤ)
    rw [mul_zpow, ← Circle.exp_intCast_mul]
    simp
  · show (Circle.exp (p * r) : ℂ) * (((x.1 ^ p : Circle) : ℂ) * root q _ / 2) =
      (((Circle.exp r * x.1) ^ p : Circle) : ℂ) * root q (1 + squeeze _ / 2) / 2
    simp only [shear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, hz]
    rw [mul_zpow, ← Circle.exp_intCast_mul, Circle.coe_mul]
    ring

/-- The level function on the collar of the cable is linear. -/
theorem levelMap_collarPoint {p : ℤ} {q : ℕ} (a : ℤ) (hq : 1 ≤ q) (x : Torus × Ico (0 : ℝ) 1) :
    levelMap p q (p - q * a) 1 ⟨_, (collarPoint_mem (p := p) hq x).1⟩ =
      lineAngle ((q : ℤ) ^ 2 * a) x.1 := by
  set n : ℤ := -(p * q)
  set z : ℂ := ((1 + (x.2 : ℝ) / 2 : ℝ) : ℂ) * x.1.2 * ((x.1.1 ^ n : Circle) : ℂ)
  have hn : ‖z‖ = 1 + (x.2 : ℝ) / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, norm_collar_arg]
  have h3 : ‖squeeze z‖ ≤ 3 / 2 := by
    have h : ‖squeeze z‖ ^ 2 ≤ (3 / 2) ^ 2 := by
      rw [norm_squeeze_sq, hn, div_le_iff₀ (by positivity)]
      nlinarith [x.2.2.1, x.2.2.2]
    nlinarith [norm_nonneg (squeeze z)]
  have h := levelMap_near_inner p q hq (p - q * a) 1 x.1.1 (z := z) (x.1.2 * x.1.1 ^ n)
    (by rw [hn, Circle.coe_mul, ← mul_assoc]) h3 (collarPoint_mem (p := p) hq x).1
  refine h.trans ?_
  rw [zpow_one, mul_left_comm, ← zpow_add, mul_comm, lineAngle, ContinuousMap.coe_mk]
  congr 2
  simp only [n]
  ring

namespace StraightSurface

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {τ : SolidTorus → X}
  {hτ : IsTube τ} {a : ℤ} (S : StraightSurface hτ a) {p : ℤ} {q : ℕ} {f : Circle × ℂ → X}
  (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) (hq : 2 ≤ q)
  (hpq : IsCoprime p (q : ℤ)) (hk : p - q * a ≠ 0)

omit [T2Space X] [CompactSpace X] in
theorem level_subset_levelPart {z : Circle} (hz : z ^ S.numCircles = newValue q S.value) :
    levelMap p q (p - q * a) 1 ⁻¹' {z} ⊆ S.levelPart p q := fun _ (hy : _ = z) =>
  (mem_levelPart_iff S).2 (hy ▸ hz)

omit [T2Space X] [CompactSpace X] in
include hk hq in
/-- The Euler characteristic of the level part. -/
theorem hasEulerChar_levelPart :
    HasEulerChar (S.levelPart p q) (S.numCircles * (|p - q * a| * (1 - q))) := by
  obtain hc | hc : S.numCircles = 1 ∨ S.numCircles = 2 := by
    have := S.numCircles_pos; have := S.numCircles_le; omega
  · have h : S.levelPart p q = levelMap p q (p - q * a) 1 ⁻¹' {newValue q S.value} := by
      ext y
      rw [mem_levelPart_iff, hc, pow_one, mem_preimage, mem_singleton_iff]
    rw [hc, Nat.cast_one, one_mul]
    exact (hasEulerChar_level (one_le_two.trans hq) hk).of_homeomorph (Homeomorph.setCongr h.symm)
  · obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv S.numCircles_pos (newValue q S.value)
    set z := (r ⟨0, S.numCircles_pos⟩).1
    have hz : z ^ S.numCircles = newValue q S.value := (r ⟨0, S.numCircles_pos⟩).2
    set z' := z * Circle.exp π
    have hne : z ≠ z' := fun h => Circle.exp_pi_ne_one (mul_eq_left.1 h.symm)
    have hz' : z' ^ S.numCircles = newValue q S.value := by
      rw [mul_pow, hz, hc, ← Circle.exp_natCast_mul, mul_eq_left, Circle.exp_eq_one]
      exact ⟨1, by push_cast; ring⟩
    let A : Set (S.levelPart p q) := {y | levelMap p q (p - q * a) 1 y.1 = z}
    let B : Set (S.levelPart p q) := {y | levelMap p q (p - q * a) 1 y.1 = z'}
    have hAB : A ∪ B = univ := eq_univ_of_forall fun y => or_iff_not_imp_left.2 fun h =>
      (eq_mul_exp_pi_of_pow_eq S.numCircles_pos S.numCircles_le hz
        ((mem_levelPart_iff S).1 y.2) (Ne.symm h)).2
    have hd : Disjoint A B := Set.disjoint_left.2 fun y h h' => hne (h.symm.trans h')
    have hA : IsClosed A := isClosed_eq (by fun_prop) continuous_const
    have hB : IsClosed B := isClosed_eq (by fun_prop) continuous_const
    have hc' : IsCompl A B := ⟨hd, codisjoint_iff_le_sup.2 hAB.ge⟩
    have key : ∀ w, w ^ S.numCircles = newValue q S.value →
        HasEulerChar {y : S.levelPart p q | levelMap p q (p - q * a) 1 y.1 = w}
          (|p - q * a| * (1 - q)) := fun w hw => by
      let e : (levelMap p q (p - q * a) 1 ⁻¹' {w}) ≃ₜ
          {y : S.levelPart p q | levelMap p q (p - q * a) 1 y.1 = w} :=
        { toFun := fun y => ⟨⟨y.1, S.level_subset_levelPart hw y.2⟩, y.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (hasEulerChar_level (one_le_two.trans hq) hk).of_homeomorph e
    rw [hc, Nat.cast_two, two_mul]
    exact HasEulerChar.of_disjoint
      (hc'.eq_compl ▸ hB.isOpen_compl) (hc'.symm.eq_compl ▸ hA.isOpen_compl) hAB hd
      (key z hz) (key z' hz')

include hq hk in
/-- The glued surface is connected. -/
theorem isConnected_glued :
    IsConnected (S.glued hf hfτ hq hpq) := by
  have := S.finite_circles
  obtain ⟨r⟩ := TorusLineFamily.exists_roots_equiv S.numCircles_pos (newValue q S.value)
  obtain ⟨r₀⟩ := TorusLineFamily.exists_roots_equiv S.numCircles_pos S.value
  have : Finite {z : Circle // z ^ S.numCircles = newValue q S.value} := Finite.of_equiv _ r
  have hq0 : 0 < q := by omega
  -- every copy meets every level
  have hmeet : ∀ (j : Fin q) (z : Circle), z ^ S.numCircles = newValue q S.value →
      ∃ x : S.carrier, S.copyPoint hq (x, j) ∈
        fromSpace hf hfτ (one_le_two.trans hq) hpq '' (levelMap p q (p - q * a) 1 ⁻¹' {z}) := by
    intro j z hz
    let F : {θ : Circle // θ ^ S.numCircles = S.value} →
        {z : Circle // z ^ S.numCircles = newValue q S.value} := fun θ =>
      ⟨pushedRoot S.numCircles q S.side θ j, pushedRoot_pow S.numCircles_pos hq0 S.side_eq θ.2 j⟩
    have hF : Function.Injective F := fun θ θ' h => by
      have h1 := newSide_push (q := q) S.numCircles_pos S.numCircles_le S.side_eq S.side_ne hq0
        θ.2 j
      have h2 := newSide_push (q := q) S.numCircles_pos S.numCircles_le S.side_eq S.side_ne hq0
        θ'.2 j
      rw [show pushedRoot S.numCircles q S.side θ j = pushedRoot S.numCircles q S.side θ' j from
        congrArg Subtype.val h, h2] at h1
      by_contra hne
      have h3 := S.side_ne _ _ θ.2 θ'.2 fun e => hne (Subtype.ext e)
      have h4 : copyOrient S.numCircles j ≠ 0 := fun e => by
        simpa [e] using abs_copyOrient S.numCircles j
      have h5 := mul_right_cancel₀ h4 h1
      rcases S.side_eq _ θ.2 with e | e <;> linarith
    obtain ⟨θ, hθ⟩ := (hF.bijective_of_nat_card_le (by
      rw [Nat.card_congr r.symm, Nat.card_congr r₀.symm])).2 ⟨z, hz⟩
    let i : S.SeamIndex q := ((θ, j), 1)
    refine ⟨_, ⟨S.seamLower i 0, (S.seamLower_mem (p := p) hq i (by norm_num) le_rfl).1⟩, ?_,
      (S.copyPoint_seamUpper_zero hf hfτ hq hpq i).symm⟩
    show levelMap p q (p - q * a) 1 _ = z
    rw [levelMap_torus a (one_le_two.trans hq)
      (show S.seamLower i 0 = ((S.seamPoint i).1, ((S.seamPoint i).2 : ℂ)) by simp [seamLower]),
      S.lineAngle_seamPoint]
    exact congrArg Subtype.val hθ
  let copy : Fin q → Set (knotExterior (cableTube τ p q (one_le_two.trans hq))) := fun j =>
    range fun x : S.carrier => S.copyPoint hq (x, j)
  have hcopy : ∀ j, IsPreconnected (copy j) := fun j => by
    have : PreconnectedSpace S.carrier :=
      isPreconnected_iff_preconnectedSpace.1 S.isConnected_carrier.isPreconnected
    exact isPreconnected_range
      ((S.isEmbedding_copyPoint hq).continuous.comp (continuous_id.prodMk continuous_const))
  let level : Circle → Set (knotExterior (cableTube τ p q (one_le_two.trans hq))) := fun z =>
    fromSpace hf hfτ (one_le_two.trans hq) hpq '' (levelMap p q (p - q * a) 1 ⁻¹' {z})
  have hlevel : ∀ z, IsPreconnected (level z) := fun z =>
    (isConnected_level (one_le_two.trans hq) hk).isPreconnected.image _
      (isEmbedding_fromSpace hf hfτ _ hpq).continuous.continuousOn
  have hsub : ∀ z, z ^ S.numCircles = newValue q S.value → level z ⊆ S.glued hf hfτ hq hpq :=
    fun z hz => (image_mono (S.level_subset_levelPart hz)).trans subset_union_right
  have hsub' : ∀ j, copy j ⊆ S.glued hf hfτ hq hpq := fun j =>
    (range_subset_iff.2 fun x => mem_range_self (f := S.copyPoint (p := p) hq) (x, j)).trans
      subset_union_left
  set z₀ := (r ⟨0, S.numCircles_pos⟩).1
  have hz₀ : z₀ ^ S.numCircles = newValue q S.value := (r ⟨0, S.numCircles_pos⟩).2
  have hjoin : ∀ (j : Fin q) z, z ^ S.numCircles = newValue q S.value →
      IsPreconnected (copy j ∪ level z) := fun j z hz => by
    obtain ⟨x, hx⟩ := hmeet j z hz
    exact (hcopy j).union _ ⟨x, rfl⟩ hx (hlevel z)
  set j₀ : Fin q := ⟨0, hq0⟩
  obtain ⟨x₀, hx₀⟩ := hmeet j₀ z₀ hz₀
  refine ⟨⟨_, hsub' j₀ ⟨x₀, rfl⟩⟩, isPreconnected_of_forall (S.copyPoint hq (x₀, j₀)) ?_⟩
  rintro w (⟨⟨x, j⟩, rfl⟩ | ⟨y, hy, rfl⟩)
  · obtain ⟨x₁, hx₁⟩ := hmeet j z₀ hz₀
    exact ⟨(copy j₀ ∪ level z₀) ∪ (copy j ∪ level z₀),
      union_subset (union_subset (hsub' _) (hsub _ hz₀)) (union_subset (hsub' _) (hsub _ hz₀)),
      Or.inl (Or.inl ⟨x₀, rfl⟩), Or.inr (Or.inl ⟨x, rfl⟩),
      (hjoin j₀ z₀ hz₀).union _ (Or.inr hx₁) (Or.inr hx₁) (hjoin j z₀ hz₀)⟩
  · have hz := (mem_levelPart_iff S).1 hy
    exact ⟨copy j₀ ∪ level (levelMap p q (p - q * a) 1 y),
      union_subset (hsub' _) (hsub _ hz), Or.inl ⟨x₀, rfl⟩, Or.inr ⟨y, rfl, rfl⟩,
      hjoin j₀ _ hz⟩

variable [SecondCountableTopology X]

include hq in
omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] in
/-- A point of the collar of the cable is on the glued surface when it is on the lines. -/
theorem cableCollar_mem_iff (x : Torus × Ico (0 : ℝ) 1) :
    cableCollar (one_le_two.trans hq) hf hfτ hpq x ∈ S.glued hf hfτ hq hpq ↔
      lineAngle ((q : ℤ) ^ 2 * a) x.1 ^ S.numCircles = newValue q S.value := by
  have hmem := collarPoint_mem (p := p) (one_le_two.trans hq) x
  rw [← levelMap_collarPoint (p := p) a (one_le_two.trans hq), ← mem_levelPart_iff]
  refine ⟨?_, fun h => Or.inr ⟨_, h, rfl⟩⟩
  rintro (⟨y, hy⟩ | ⟨y, hy, e⟩)
  · obtain ⟨z, hz, -⟩ := exists_torus_of_eq hτ hf hfτ _ hpq (y := ⟨_, hmem.1⟩)
      (m := S.copiesWidth q (y, ⟨0, by simp⟩)) hy
    simp only at hz
    rw [hz, Circle.norm_coe] at hmem
    exact absurd hmem.2.1 (lt_irrefl _)
  · rwa [show y = ⟨_, hmem.1⟩ from (isEmbedding_fromSpace hf hfτ _ hpq).injective e] at hy

/-- The straight surface of the cable, for `k = p - q a ≠ 0`. -/
def horizontal (hX : manifoldInterior 3 X = univ) :
    StraightSurface (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq) ((q : ℤ) ^ 2 * a) where
  carrier := S.glued hf hfτ hq hpq
  numCircles := S.numCircles
  numCircles_pos := S.numCircles_pos
  numCircles_le := S.numCircles_le
  value := newValue q S.value
  collar := cableCollar (one_le_two.trans hq) hf hfτ hpq
  isOpenEmbedding_collar := isOpenEmbedding_cableCollar _ hf hfτ hpq
  collar_zero x := by
    refine Subtype.ext ?_
    show f (collarPoint (x, _)) = cableTube τ p q (one_le_two.trans hq) (SolidTorus.boundaryMap x)
    rw [cableTube_apply _ hfτ]
    simp [collarPoint, SolidTorus.boundaryMap]
  collar_mem_iff x r := S.cableCollar_mem_iff hf hfτ hq hpq (x, r)
  width := S.gluedWidth hf hfτ hq hpq
  isOpenEmbedding_width := S.isOpenEmbedding_gluedWidth hf hfτ hq hpq hX hk
  width_zero := S.gluedWidth_zero hf hfτ hq hpq hX hk
  side := newSide S.numCircles q S.value S.side
  side_eq z _ := newSide_eq S.numCircles_pos S.side_eq z
  side_ne := newSide_ne S.numCircles_pos S.numCircles_le S.side_eq (by omega)
  drift := π / (q * S.numCircles * (p - q * a : ℤ))
  width_collar x r t h := by
    have hmem := collarPoint_mem (p := p) (one_le_two.trans hq) (x, r)
    have hl : (⟨_, hmem.1⟩ : space p q) ∈ S.levelPart p q := by
      rw [mem_levelPart_iff, levelMap_collarPoint a (one_le_two.trans hq)]
      exact h
    refine (S.gluedWidth_fromSpace hf hfτ hq hpq hX hk ⟨_, hl⟩ t).trans (Subtype.ext ?_)
    show f (slide p q a _ _ (collarPoint (x, r))) = f (collarPoint (_, r))
    refine congrArg f ?_
    rw [slide_of_weight_eq_zero _ _ _ _ _ (rise_of_le (by norm_num) (by
        rw [← norm_orbitCoord p]; linarith [hmem.2.2])),
      levelMap_collarPoint a (one_le_two.trans hq)]
    show rotation p q _ (framedPatternMap p q (x.1, ((1 + (r : ℝ) / 2 : ℝ) : ℂ) * x.2)) =
      framedPatternMap p q _
    rw [rotation_framedPatternMap]
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have hc' : (S.numCircles : ℝ) ≠ 0 := by exact_mod_cast S.numCircles_pos.ne'
    have hk' : (p : ℝ) - q * a ≠ 0 := by exact_mod_cast hk
    have hk'' : (p : ℝ) - a * q ≠ 0 := by rwa [mul_comm]
    refine congrArg (framedPatternMap p q) (Prod.ext ?_ ?_)
    · simp only
      rw [mul_comm]
      congr 2
      push_cast
      ring
    · simp only
      rw [Circle.coe_mul, mul_comm, mul_assoc]
      congr 4
      push_cast
      field_simp
      ring
  isClosed_carrier := by
    have : CompactSpace (knotExterior τ) :=
      isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
    have : CompactSpace S.carrier := isCompact_iff_compactSpace.1 S.isClosed_carrier.isCompact
    exact (isCompact_range (S.isEmbedding_copyPoint hq).continuous).isClosed.union
      ((isClosed_singleton.preimage (levelMap p q _ _).continuous).isCompact.image
        (isEmbedding_fromSpace hf hfτ _ hpq).continuous).isClosed
  isConnected_carrier := S.isConnected_glued hf hfτ hq hpq hk
  isSurface := S.isTopologicalManifoldWithBoundary_glued hf hfτ hq hpq hk
  euler := q * S.euler + S.numCircles * (|p - q * a| * (1 - q))
  hasEulerChar := S.hasEulerChar_glued hf hfτ hq hpq (S.hasEulerChar_levelPart hq hk)

end StraightSurface

end Canon.CableSurface

end
