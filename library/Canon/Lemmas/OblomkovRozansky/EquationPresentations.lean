/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.LinearFormDivision
import Canon.Lemmas.OblomkovRozansky.ProductPresentations

/-!
# The equation of a crossing on the fibre of a product

On the fibre over `Z` the equation of the crossing of the last two copies is `u'_ll d + u'_rl e`,
with `d = X_ll - X_rr` and `e = X_lr` in the frame of the middle copy. If `d` is not a zero divisor
on the functions on `Z` and `e` is not one modulo `d`, the equation presents its zeros on the
fibre.

## Main definitions

* `OblomkovRozansky.middleDiff`, `OblomkovRozansky.middleUpper`: the functions `d` and `e`.
* `OblomkovRozansky.IsRegularPair`: they form a regular sequence on the functions on `Z`.

## Main results

* `OblomkovRozansky.isRelativePresentation_fibreEquation`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- One function presents its zeros in a subset where it is not a zero divisor and divides the
functions vanishing on them. -/
theorem isRelativePresentation_singleton {Z₁ Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point}
    {f : S.leftInvariants} (hle : Z₂ ≤ Z₁) (hvan : ∀ z ∈ Z₂, (f : S.Point → ℂ) z = 0)
    (hreg : ∀ c : S.leftInvariants, (∀ z ∈ Z₁, (f : S.Point → ℂ) z * (c : S.Point → ℂ) z = 0) →
      ∀ z ∈ Z₁, (c : S.Point → ℂ) z = 0)
    (hgen : ∀ c : S.leftInvariants, (∀ z ∈ Z₂, (c : S.Point → ℂ) z = 0) →
      ∃ q : S.leftInvariants, ∀ z ∈ Z₁, (c : S.Point → ℂ) z =
        (f : S.Point → ℂ) z * (q : S.Point → ℂ) z) :
    IsRelativePresentation S Z₁ Z₂ fun _ : Fin 1 => f where
  le := hle
  vanishes _ := hvan
  exact j c hc hzero hcyc := by
    classical
    have hcard : ∀ A : Finset (Fin 1), A.card = 0 ∨ A = {0} := fun A => by
      rcases OblomkovRozansky.finset_fin_one A with rfl | rfl <;> simp
    have h₀ : ({0} : Finset (Fin 1)).card = 1 := rfl
    have hcon : ∀ (m : Finset (Fin 1) → ℂ) z, KoszulForms.contraction
        (fun _ : Fin 1 => (f : S.Point → ℂ) z) Finset.univ m ∅ =
          (f : S.Point → ℂ) z * m {0} := fun m z => by
      simp [KoszulForms.contraction_apply, KoszulForms.insertSign]
    rcases j with _ | _ | j
    · obtain ⟨q, hq⟩ := hgen (c ∅) (hzero rfl)
      refine ⟨fun A => if A = {0} then q else 0,
        fun A hA => if_neg fun e => hA (by rw [e, h₀]), fun z hz A' hA' => ?_⟩
      rw [Finset.card_eq_zero.1 hA', hcon]
      exact (hq z hz).symm
    · refine ⟨0, fun _ _ => rfl, fun z hz A' hA' => ?_⟩
      have e : c A' = c {0} := congrArg c ((hcard A').resolve_left (by omega))
      rw [e, hreg (c {0}) (fun w hw => by
        rw [← hcon (fun A => (c A : S.Point → ℂ) w)]
        exact hcyc one_ne_zero w hw ∅ rfl) z hz]
      simp [KoszulForms.contraction_apply]
    · refine ⟨0, fun _ _ => rfl, fun z hz A' hA' => ?_⟩
      rcases hcard A' with h | h <;> simp [h] at hA'

end MatrixFactorization

/-- The value of a polynomial with extended scalars, where the extension is undone. -/
theorem MvPolynomial.eval₂_C_mul_map {R A σ : Type*} [CommRing R] [CommRing A] {f : A →+* R}
    {g : R →+* A} (hfg : f.comp g = RingHom.id R) (x : σ → R) (a : A) (p : MvPolynomial σ R) :
    eval₂ f x (C a * map g p) = f a * eval x p := by
  rw [eval₂_mul, eval₂_C, eval₂_map, hfg, eval₂_id]

namespace OblomkovRozansky

variable {n : ℕ} (j : Fin (n - 1))

/-- An entry of `X` in the frame of the second copy. -/
def middleEntry (k l : Fin n) : (configurationSpace n 2).leftInvariants :=
  (coordinateSection 1).retraction ⟨_, X_mem_configRing k l⟩

/-- The function `X_ll - X_rr` in the frame of the second copy. -/
def middleDiff : (configurationSpace n 2).leftInvariants :=
  middleEntry (leftStrand j) (leftStrand j) - middleEntry (rightStrand j) (rightStrand j)

/-- The function `X_lr` in the frame of the second copy. -/
def middleUpper : (configurationSpace n 2).leftInvariants :=
  middleEntry (leftStrand j) (rightStrand j)

/-- On the functions on `Z` the function `d` is not a zero divisor and `e` is not one modulo
`d`. -/
structure IsRegularPair
    (Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point) : Prop where
  eq_zero : ∀ a : (configurationSpace n 2).leftInvariants,
    (∀ w ∈ Z, (middleDiff j).1 w * a.1 w = 0) → ∀ w ∈ Z, a.1 w = 0
  dvd : ∀ a b : (configurationSpace n 2).leftInvariants,
    (∀ w ∈ Z, (middleUpper j).1 w * b.1 w = (middleDiff j).1 w * a.1 w) →
      ∃ q : (configurationSpace n 2).leftInvariants,
        ∀ w ∈ Z, b.1 w = (middleDiff j).1 w * q.1 w

variable {j}

/-- The equation in the two frames. -/
theorem fibreEquation_eq (z : (configurationSpace n 3).Point) :
    (fibreEquation j).1 z =
      transition ((proj23 n).toFun z) (leftStrand j) (leftStrand j) *
          (middleDiff j).1 ((proj12 n).toFun z) +
        transition ((proj23 n).toFun z) (rightStrand j) (leftStrand j) *
          (middleUpper j).1 ((proj12 n).toFun z) := by
  have hX : ∀ k l, (middleEntry k l).1 ((proj12 n).toFun z) =
      framedX ((proj23 n).toFun z) k l := fun k l => by
    show (framePoint 1 ((proj12 n).toFun z)).X k l = _
    rw [framePoint_X]
    rfl
  simp [fibreEquation, crossingRow, middleDiff, middleUpper, hX]

variable {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}

/-- The point of the fibre with `(g₁, g₂)` of a point of `𝒳_2` and `(g₂, g₃, Y₃)` of one of
`𝒳_3`. -/
def fibreGlue (w : (configurationSpace n 2).Point) (v : (configurationSpace n 3).Point) :
    (configurationSpace n 3).Point :=
  (eraseMiddle n).toFun (glueMiddle w ((proj23 n).toFun v))

theorem fibreGlue_mem
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    {w : (configurationSpace n 2).Point} {v : (configurationSpace n 3).Point} (hw : w ∈ Z)
    (hv : (proj23 n).toFun v ∈ parabolicLocus j) : fibreGlue w v ∈ fibreLocus Z j := by
  refine ⟨hZY (w := (proj12 n).toFun (glueMiddle w ((proj23 n).toFun v))) rfl rfl
    (proj12_glueMiddle_mem hZY hw), ?_, ?_⟩
  · have h := proj23_glueMiddle_mem (w := w) (F := parabolicLocus j)
      (fun v v' hg _ hv k l h h' => by
        rw [show transition v' = transition v by simp [transition, hg]]
        exact hv k l h h') hv
    exact fun k l hkl hne => h k l hkl hne
  · show Function.update (ConfigPoint.Y (glueMiddle w ((proj23 n).toFun v))) 1 0 1 = 0
    exact Function.update_self _ _ _

theorem fibreGlue_proj {z : (configurationSpace n 3).Point} (hz : z ∈ fibreLocus Z j) :
    fibreGlue ((proj12 n).toFun z) z = framePoint 1 z := by
  rw [fibreGlue, glueMiddle_proj]
  refine ConfigPoint.ext rfl rfl (_root_.funext fun m => ?_)
  show Function.update (ConfigPoint.Y (framePoint 1 z)) 1 0 m = _
  rw [← show ConfigPoint.Y (framePoint 1 z) 1 = 0 from (framePoint_Y 1 1 z).trans hz.2.2,
    Function.update_eq_self]

/-- The values of the coordinates of `u'`. -/
theorem frameValues_frameGVar (v : (configurationSpace n 3).Point) (h : (2 : Fin 3) ≠ 1)
    (k l : Fin n) :
    frameValues 1 v (frameGVar 1 h k l) = transition ((proj23 n).toFun v) k l := by
  refine Eq.trans ?_ (congrFun (congrFun ((isPairProjection_proj23 n).map_transition v) k) l)
  rw [Matrix.map_apply, frameG_apply_of_ne h, eval_X]

/-- The equation at a glued point. -/
theorem fibreEquation_fibreGlue (w : (configurationSpace n 2).Point)
    (v : (configurationSpace n 3).Point) (h : (2 : Fin 3) ≠ 1) :
    (fibreEquation j).1 (fibreGlue w v) =
      (middleDiff j).1 w * frameValues 1 v (frameGVar 1 h (leftStrand j) (leftStrand j)) +
        (middleUpper j).1 w *
          frameValues 1 v (frameGVar 1 h (rightStrand j) (leftStrand j)) := by
  have hw : ∀ k l, (middleEntry k l).1 ((proj12 n).toFun (fibreGlue w v)) =
      (middleEntry k l).1 w := fun k l => by
    show (framePoint 1 ((proj12 n).toFun (fibreGlue w v))).X k l = (framePoint 1 w).X k l
    rw [framePoint_X]
    show (((1 : GL (Fin n) ℂ)⁻¹).val * (framePoint 1 w).X * (1 : GL (Fin n) ℂ).val) k l = _
    simp
  have hu : ∀ k, transition ((proj23 n).toFun (fibreGlue w v)) k (leftStrand j) =
      frameValues 1 v (frameGVar 1 h k (leftStrand j)) := fun k => by
    rw [frameValues_frameGVar]
    show ((1 : GL (Fin n) ℂ)⁻¹ * (framePoint 0 ((proj23 n).toFun v)).g 1).val k (leftStrand j) = _
    rw [inv_one, one_mul, framePoint_g]
    rfl
  rw [fibreEquation_eq, hu, hu]
  simp only [middleDiff, middleUpper, AddSubgroupClass.coe_sub, Pi.sub_apply, hw]
  ring

section Coefficients

variable {A : Type*} [CommRing A] {ev : Z → A →+* ℂ} {g : ℂ →+* A}
  (hg : ∀ w, (ev w).comp g = RingHom.id ℂ) {lift : (configurationSpace n 2).leftInvariants → A}
  (hlift : ∀ w a, ev w (lift a) = a.1 w.1) (hlift' : Function.Surjective lift)

/-- The variables of the equations of `u'` of the crossing. -/
abbrev fibreVars (j : Fin (n - 1)) : Set (FrameVar n (1 : Fin 3)) :=
  {v | v ∈ (isPairProjection_proj23 n).rowVars (crossingRoots j)}

/-- Where the variables of the parabolic vanish, coordinates come from a point over it. -/
theorem exists_point_parabolic {x : FrameVar n (1 : Fin 3) → ℂ}
    (hD : eval ((fibreVars j)ᶜ.indicator x) (frameDet n (1 : Fin 3)) ≠ 0) :
    ∃ v, (proj23 n).toFun v ∈ parabolicLocus j ∧
      ∀ q, eval ((fibreVars j)ᶜ.indicator x) q = eval (frameValues 1 v) q := by
  obtain ⟨v, hv⟩ := exists_point_frame hD
  refine ⟨v, mem_parabolicLocus_iff.2 (((isPairProjection_proj23 n).forall_rowVars_iff
    (framedRoots_subset_crossingRoots j) v).1 fun q hq => ?_),
    fun q => (hv q).symm.trans (frameHom_apply q v)⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
  rw [hv, eval_X, Set.indicator_of_notMem (show u ∉ (fibreVars j)ᶜ from fun h => h hu)]

include hg hlift in
/-- A function on `𝒳_3` on the fibre, times a power of the determinants, is a polynomial over
the functions on `Z` in the coordinates of the last two copies. -/
theorem exists_fibrePolynomial (c : (configurationSpace n 3).leftInvariants) :
    ∃ (M : ℕ) (P : MvPolynomial (FrameVar n (1 : Fin 3)) A),
      (∀ w x, eval ((fibreVars j)ᶜ.indicator x) (frameDet n (1 : Fin 3)) = 0 →
        eval₂ (ev w) x P = 0) ∧
      ∀ w x v, (∀ q, eval ((fibreVars j)ᶜ.indicator x) q = eval (frameValues 1 v) q) →
        eval₂ (ev w) x P =
          c.1 (fibreGlue w.1 v) * eval (frameValues 1 v) (frameDet n (1 : Fin 3)) ^ M := by
  obtain ⟨m, a, b, hab⟩ := exists_glueMiddle_eq_sum
    ⟨_, (eraseMiddle n).comp_mem_leftInvariants c.2⟩
  have hab' : ∀ w f, c.1 ((eraseMiddle n).toFun (glueMiddle w f)) =
      ∑ k, (a k).1 w * (b k).1 f := fun w f => hab w f
  have hb : ∀ k, ∃ (s : ℕ) (p : MvPolynomial (FrameVar n (1 : Fin 3)) ℂ), ∀ v,
      (b k).1 ((proj23 n).toFun v) * eval (frameValues 1 v) (frameDet n (1 : Fin 3)) ^ s =
        eval (frameValues 1 v) p := fun k => by
    let := (frameHom n (1 : Fin 3)).toRingHom.toAlgebra
    have := (isInvariantCoordinates_frameHom n (1 : Fin 3)).localization
    obtain ⟨s, p, h⟩ := IsLocalization.Away.surj (frameDet n (1 : Fin 3))
      (⟨_, (proj23 n).comp_mem_leftInvariants (b k).2⟩ :
        (configurationSpace n 3).leftInvariants)
    change _ * frameHom n (1 : Fin 3) _ ^ s = frameHom n (1 : Fin 3) p at h
    refine ⟨s, p, fun v => ?_⟩
    rw [← map_pow, ← frameHom_apply, ← frameHom_apply, map_pow, ← h]
    rfl
  choose s p hp using hb
  refine ⟨(∑ i, s i) + 1, ∑ k, C (lift (a k)) *
    map g
      (killVars (fibreVars j) (p k * frameDet n (1 : Fin 3) ^ ((∑ i, s i) - s k + 1))),
    fun w x hD => ?_, fun w x v hv => ?_⟩
  · rw [eval₂_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine (eval₂_C_mul_map (hg w) x _ _).trans ?_
    rw [eval_killVars, map_mul, map_pow, hD, zero_pow (Nat.succ_ne_zero _), mul_zero, mul_zero]
  · rw [eval₂_sum, fibreGlue, hab', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (eval₂_C_mul_map (hg w) x _ _).trans ?_
    rw [hlift,
      eval_killVars, hv, map_mul, map_pow, ← hp k v, mul_assoc, ← pow_add,
      show s k + ((∑ i, s i) - s k + 1) = (∑ i, s i) + 1 by
        have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega, mul_assoc]

/-- On the fibre the coordinates of the equations of `u'` vanish. -/
theorem eval_indicator_fibreVars {z : (configurationSpace n 3).Point} (hz : z ∈ fibreLocus Z j)
    (q : MvPolynomial (FrameVar n (1 : Fin 3)) ℂ) :
    eval ((fibreVars j)ᶜ.indicator (frameValues 1 z)) q = eval (frameValues 1 z) q := by
  rw [← eval_killVars, eval_killVars_of_eq_zero]
  intro u hu
  have h := ((isPairProjection_proj23 n).forall_rowVars_iff
    (framedRoots_subset_crossingRoots j) z).2 (mem_parabolicLocus_iff.1 hz.2.1) (X u)
    (List.mem_map_of_mem hu)
  rwa [frameHom_apply, eval_X] at h

theorem eval_frameDet_ne_zero (z : (configurationSpace n 3).Point) :
    eval (frameValues 1 z) (frameDet n (1 : Fin 3)) ≠ 0 := fun h => by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 (isUnit_frameHom_frameDet n (1 : Fin 3))
  have h' := congrFun (congrArg Subtype.val hb) z
  change (frameHom n (1 : Fin 3) (frameDet n (1 : Fin 3))).1 z * b.1 z = 1 at h'
  rw [frameHom_apply, h, zero_mul] at h'
  exact zero_ne_one h'

include hlift hlift' in
/-- A polynomial over the functions on `Z` gives an invariant function on `𝒳_3`. -/
theorem exists_eq_eval₂ (Q : MvPolynomial (FrameVar n (1 : Fin 3)) A) :
    ∃ q : (configurationSpace n 3).leftInvariants, ∀ z (hz : (proj12 n).toFun z ∈ Z),
      q.1 z = eval₂ (ev ⟨_, hz⟩) (frameValues 1 z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨a, rfl⟩ := hlift' a
    exact ⟨pullInvariant (proj12 n) a.2, fun z hz => by rw [eval₂_C, hlift]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun z hz => by rw [eval₂_add, ← ha, ← hb]; rfl⟩
  | mul_X p v hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a * frameHom n (1 : Fin 3) (X v), fun z hz => by
      rw [eval₂_mul, eval₂_X, ← ha, ← eval_X (f := frameValues 1 z) v, ← frameHom_apply]
      rfl⟩

include hg hlift hlift' in
/-- The presentation, for any ring of functions on `Z`. -/
theorem isRelativePresentation_fibreEquation_of_functions
    (hev : ∀ a, (∀ w, ev w a = 0) → a = 0)
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    (hZ : IsRegularPair j Z) :
    IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (equationLocus Z j)
      fun _ : Fin 1 => fibreEquation j := by
  classical
  have hφ := isPairProjection_proj23 n
  let D := frameDet n (1 : Fin 3)
  let vl : FrameVar n (1 : Fin 3) := frameGVar 1 hφ.ne (leftStrand j) (leftStrand j)
  let vr : FrameVar n (1 : Fin 3) := frameGVar 1 hφ.ne (rightStrand j) (leftStrand j)
  have hne : vl ≠ vr := fun e => by
    simp [vl, vr, frameGVar, (leftStrand_lt_rightStrand j).ne] at e
  have hK : vl ∈ (fibreVars j)ᶜ ∧ vr ∈ (fibreVars j)ᶜ :=
    ⟨hφ.diag_notMem_rowVars hφ.ne _, hφ.crossingRoot_rowVar_notMem⟩
  let d := lift (middleDiff j)
  let e := lift (middleUpper j)
  have hd : ∀ a, d * a = 0 → a = 0 := fun a ha => by
    obtain ⟨a, rfl⟩ := hlift' a
    refine hev _ fun w => ?_
    rw [hlift]
    refine hZ.eq_zero a (fun v hv => ?_) w.1 w.2
    have h := congrArg (ev ⟨v, hv⟩) ha
    rwa [map_mul, hlift, hlift, map_zero] at h
  have he : ∀ b, d ∣ e * b → d ∣ b := fun b ⟨a, ha⟩ => by
    obtain ⟨a, rfl⟩ := hlift' a
    obtain ⟨b, rfl⟩ := hlift' b
    obtain ⟨q, hq⟩ := hZ.dvd a b fun v hv => by
      have h := congrArg (ev ⟨v, hv⟩) ha
      rwa [map_mul, map_mul, hlift, hlift, hlift, hlift] at h
    refine ⟨lift q, sub_eq_zero.1 (hev _ fun w => ?_)⟩
    rw [map_sub, map_mul, hlift, hlift, hlift, hq w.1 w.2, sub_self]
  -- the linear form at values taken at a point of the fibre
  have hlin : ∀ (w : Z) x v, (∀ q, eval ((fibreVars j)ᶜ.indicator x) q =
      eval (frameValues 1 v) q) →
      (fibreEquation j).1 (fibreGlue w.1 v) = ev w d * x vl + ev w e * x vr := by
    intro w x v hv
    rw [fibreEquation_fibreGlue w.1 v hφ.ne, hlift, hlift]
    have h₁ := hv (X vl)
    have h₂ := hv (X vr)
    rw [eval_X, eval_X, Set.indicator_of_mem hK.1] at h₁
    rw [eval_X, eval_X, Set.indicator_of_mem hK.2] at h₂
    rw [← h₁, ← h₂]
  refine isRelativePresentation_singleton (fun z hz => hz.1)
    (fun z hz => ((mem_equationLocus hX₁).1 hz).2) (fun c hc z hz => ?_) fun c hc => ?_
  · obtain ⟨M, P, hP₀, hP⟩ := exists_fibrePolynomial (j := j) hg hlift c
    have hP0 : P = 0 := eq_zero_of_linearForm_mul hev hd hne fun w x => by
      by_cases hD : eval ((fibreVars j)ᶜ.indicator x) D = 0
      · rw [hP₀ w x hD, mul_zero]
      · obtain ⟨v, hv, hval⟩ := exists_point_parabolic hD
        rw [hP w x v hval, ← mul_assoc, ← hlin w x v hval,
          hc _ (fibreGlue_mem hZY w.2 hv), zero_mul]
    have h := hP ⟨_, hz.1⟩ _ z (eval_indicator_fibreVars hz)
    rw [hP0, eval₂_zero, fibreGlue_proj hz, eval_framePoint] at h
    exact (mul_eq_zero.1 h.symm).resolve_right (pow_ne_zero _ (eval_frameDet_ne_zero z))
  · obtain ⟨M, P, hP₀, hP⟩ := exists_fibrePolynomial (j := j) hg hlift c
    obtain ⟨Q, hQ⟩ := linearForm_dvd_of_vanishing hev hd hne he (P := P) fun w x hwx => by
      by_cases hD : eval ((fibreVars j)ᶜ.indicator x) D = 0
      · exact hP₀ w x hD
      · obtain ⟨v, hv, hval⟩ := exists_point_parabolic hD
        rw [hP w x v hval, hc _ ((mem_equationLocus hX₁).2
          ⟨fibreGlue_mem hZY w.2 hv, (hlin w x v hval).trans hwx⟩), zero_mul]
    obtain ⟨q, hq⟩ := exists_eq_eval₂ hlift hlift' Q
    obtain ⟨u, hu⟩ := (isUnit_frameHom_frameDet n (1 : Fin 3)).pow M
    refine ⟨q * ((u⁻¹ : (configurationSpace n 3).leftInvariantsˣ) :
      (configurationSpace n 3).leftInvariants), fun z hz => ?_⟩
    have hval := eval_indicator_fibreVars hz
    have h := hP ⟨_, hz.1⟩ _ z hval
    rw [hQ, eval₂_mul, fibreGlue_proj hz, eval_framePoint, eval₂_add, eval₂_mul, eval₂_mul,
      eval₂_C, eval₂_C, eval₂_X, eval₂_X, ← hlin ⟨_, hz.1⟩ _ z hval, fibreGlue_proj hz,
      eval_framePoint, ← hq z hz.1] at h
    have hone := congrFun (congrArg Subtype.val u.mul_inv) z
    rw [hu, ← map_pow] at hone
    change (frameHom n (1 : Fin 3) (frameDet n (1 : Fin 3) ^ M)).1 z * _ = 1 at hone
    rw [frameHom_apply, map_pow] at hone
    show c.1 z = (fibreEquation j).1 z * (q.1 z * _)
    linear_combination (((u⁻¹ : (configurationSpace n 3).leftInvariantsˣ) :
      (configurationSpace n 3).leftInvariants)).1 z * h.symm - c.1 z * hone

end Coefficients

/-- **The equation on the fibre of a crossing** presents its zeros there. -/
theorem isRelativePresentation_fibreEquation
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    (hZ : IsRegularPair j Z) :
    IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (equationLocus Z j)
      fun _ : Fin 1 => fibreEquation j := by
  let r : (configurationSpace n 2).leftInvariants →ₐ[ℂ] (Z → ℂ) :=
    (AlgHom.pi fun w : Z => Pi.evalAlgHom ℂ (fun _ => ℂ) w.1).comp
      (configurationSpace n 2).leftInvariants.val
  exact isRelativePresentation_fibreEquation_of_functions
    (ev := fun w : Z => (Pi.evalRingHom _ w).comp r.range.val.toRingHom)
    (g := algebraMap ℂ r.range) (lift := r.rangeRestrict) (fun _ => rfl) (fun _ _ => rfl)
    r.rangeRestrict_surjective (fun _ h => Subtype.ext (_root_.funext h)) hZY hX₁ hZ

end OblomkovRozansky
