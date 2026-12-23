/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.ProductSpace
import Canon.Lemmas.OblomkovRozansky.FramedPresentations
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingFactors

/-!
# Presentations of the loci of a crossing on three copies

A point on three frames, or with a middle frame of rank `n`, is up to the strongly acting group the
pair of the crossing, without `X`, glued to its outer part, and the invariant functions are sums
of products.  So functions of `g` and `Y` presenting a subset of the pairs present the subset over
it.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.IsRelativePresentation.inflate`.
* `OblomkovRozansky.Markov.isRelativePresentation_threePair`,
  `OblomkovRozansky.Markov.isRelativePresentation_midPair`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open scoped TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization

/-- A regular function on a product is a sum of products. -/
theorem exists_eq_sum_of_mem_prodRing {Z Y : Type*} {R : Subalgebra ℂ (Z → ℂ)}
    {R' : Subalgebra ℂ (Y → ℂ)} {f : Z × Y → ℂ} (hf : f ∈ prodRing R R') :
    ∃ (m : ℕ) (a : Fin m → R) (b : Fin m → R'),
      ∀ z y, f (z, y) = ∑ k, (a k : Z → ℂ) z * (b k : Y → ℂ) y := by
  obtain ⟨x, hx⟩ := prodRingHom_surjective ⟨f, hf⟩
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset x
  refine ⟨S.card, fun k => (S.equivFin.symm k).1.1, fun k => (S.equivFin.symm k).1.2,
    fun z y => ?_⟩
  have h := congrFun (congrArg Subtype.val hx) (z, y)
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply] at h
  simp only [coe_prodRingHom_tmul] at h
  rw [← h, ← Finset.sum_coe_sort S]
  exact (Equiv.sum_comp S.equivFin.symm fun i => (i.1.1 : Z → ℂ) z * (i.1.2 : Y → ℂ) y).symm

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

theorem dropHom_left (g : G) :
    dropHom G n ℓ ((g, 1, 1) : EquivGroup G (n + 1) ℓ) = (g, 1, 1) :=
  Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDropFirst) rfl)

/-- The invariant functions in one rank more. -/
theorem leftInvariants_inflate : S.inflate.leftInvariants = S.leftInvariants := by
  ext a
  refine and_congr_right fun _ => forall₂_congr fun g z => ?_
  rw [inflate_smul, dropHom_left]

/-- An invariant function in one rank more. -/
def BorelSpace.inflateInvariant (a : S.leftInvariants) : S.inflate.leftInvariants :=
  ⟨a, leftInvariants_inflate.ge a.2⟩

/-- A relative presentation in one rank more. -/
theorem IsRelativePresentation.inflate {Z₁ Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point}
    {ι : Type} [Fintype ι] [LinearOrder ι] {row : ι → S.leftInvariants}
    (hP : IsRelativePresentation S Z₁ Z₂ row) :
    IsRelativePresentation S.inflate (inflateLocus Z₁) (inflateLocus Z₂)
      fun a => inflateInvariant (row a) where
  le _ hz := hP.le hz
  vanishes a z hz := hP.vanishes a z hz
  exact j c hc hzero hcyc := by
    obtain ⟨y, hy, hyc⟩ := hP.exact j (fun A => ⟨(c A).1, leftInvariants_inflate.le (c A).2⟩)
      (fun A hA => Subtype.ext (congrArg Subtype.val (hc A hA) :)) hzero hcyc
    exact ⟨fun A => inflateInvariant (y A),
      fun A hA => Subtype.ext (congrArg Subtype.val (hy A hA) :), hyc⟩

end MatrixFactorization

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- Functions of `g` and `Y` only. -/
def IsFreeOfX {m : ℕ} {α : Sort*} (f : (configurationSpace m 2).Point → α) : Prop :=
  ∀ ⦃w w' : (configurationSpace m 2).Point⦄, w.g = w'.g → w.Y = w'.Y → f w = f w'

/-- Invariant functions of `g` and `Y` do not see a change of frame and of `X`. -/
theorem IsFreeOfX.eq_of_translate {m : ℕ} {α : Sort*} {f : (configurationSpace m 2).Point → α}
    (hf : IsFreeOfX f) (hinv : ∀ (g : GL (Fin m) ℂ) w,
      f (((g, 1, 1) : EquivGroup (GL (Fin m) ℂ) m 2) • w) = f w)
    {w w' : (configurationSpace m 2).Point} (h : GL (Fin m) ℂ) (hg : ∀ k, w'.g k = h * w.g k)
    (hY : ∀ k, w'.Y k = w.Y k) : f w' = f w := by
  refine (hf ?_ ?_).trans (hinv h w) <;> funext k
  · rw [hg]
    exact ((smul_g ((h, 1, 1) : EquivGroup (GL (Fin m) ℂ) m 2) w k).trans (by simp)).symm
  · rw [hY]
    exact ((smul_Y ((h, 1, 1) : EquivGroup (GL (Fin m) ℂ) m 2) w k).trans (by simp)).symm

/-! ### Three frames -/

variable (n) in
/-- The first frame of two over the locus of the last strands. -/
def outerSection : StrongSection (framedStrands n) :=
  (framedSection 0).restrict (strandsLocus n)

/-- An outer pair moved to frame `1` of its first copy. -/
abbrev outerFrame (f : (framedStrands n).Point) : (framedStrands n).Point :=
  (outerSection n).frameInv f • f

theorem comp_outerFrame_mem {a : (framedStrands n).Point → ℂ} (ha : a ∈ (framedStrands n).ring) :
    (fun f => a (outerFrame f)) ∈ (framedStrands n).leftInvariants :=
  ((outerSection n).retraction ⟨a, ha⟩).2

/-- Three frames with the given pair on the middle and first and the given outer pair. -/
def threeGlue (w : (configurationSpace (n + 1) 2).Point) (f : (framedStrands n).Point) :
    (threeStrands n).Point :=
  ⟨⟨⟨(outerFrame f).1.config.X,
      ![(outerFrame f).1.config.g 0, (outerFrame f).1.config.g 0 * ((w.g 0)⁻¹ * w.g 1)⁻¹,
        (outerFrame f).1.config.g 1],
      ![w.Y 1, w.Y 0, (outerFrame f).1.config.Y 1], fun k p q h => by
        fin_cases k
        · exact w.Y_strict 1 p q h
        · exact w.Y_strict 0 p q h
        · exact (outerFrame f).1.config.Y_strict 1 p q h⟩, (outerFrame f).1.v⟩,
    (outerFrame f).2⟩

theorem outer_g_zero (f : (framedStrands n).Point) : (outerFrame f).1.config.g 0 = 1 := by
  show (((f.1.config.g 0)⁻¹, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2).1 *
    f.1.config.g 0 * _ = 1
  simp [StrongSection.frameInv]

/-- A point is glued from its pair and its outer part, up to the frame. -/
theorem threeGlue_threePair (z : (threeStrands n).Point) :
    threeGlue ((threePair n ![1, 0]).toFun z) ((threeOuter n).toFun z) =
      (((z.1.config.g 0)⁻¹, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) • z := by
  have hg0 := outer_g_zero ((threeOuter n).toFun z)
  refine Subtype.ext (FramedPoint.ext (ConfigPoint.ext ?_ (funext fun k => ?_)
    (funext fun k => ?_)) ?_)
  · rfl
  · fin_cases k
    · rfl
    · show (outerFrame ((threeOuter n).toFun z)).1.config.g 0 *
        ((z.1.config.g 1)⁻¹ * z.1.config.g 0)⁻¹ = _
      rw [hg0]
      simp [smul_config, smul_g]
    · rfl
  · fin_cases k
    · show z.1.config.Y 0 = _
      simp [smul_config, smul_Y]
    · show z.1.config.Y 1 = _
      simp [smul_config, smul_Y]
    · rfl
  · rfl

theorem threePair_threeGlue (w : (configurationSpace (n + 1) 2).Point)
    (f : (framedStrands n).Point) :
    ∃ h : GL (Fin (n + 1)) ℂ,
      (∀ k, ((threePair n ![1, 0]).toFun (threeGlue w f)).g k = h * w.g k) ∧
        ∀ k, ((threePair n ![1, 0]).toFun (threeGlue w f)).Y k = w.Y k := by
  refine ⟨(outerFrame f).1.config.g 0 * (w.g 1)⁻¹, fun k => ?_, fun k => ?_⟩ <;> fin_cases k
  · show (outerFrame f).1.config.g 0 * ((w.g 0)⁻¹ * w.g 1)⁻¹ = _
    simp [mul_assoc, _root_.mul_inv_rev]
  · show (outerFrame f).1.config.g 0 = _
    simp
  · rfl
  · rfl

/-- The functions of glued points are regular. -/
theorem comp_threeGlue_mem {a : (threeStrands n).Point → ℂ} (ha : a ∈ (threeStrands n).ring) :
    (fun p : (configurationSpace (n + 1) 2).Point × (framedStrands n).Point =>
      a (threeGlue p.1 p.2)) ∈
      prodRing (configurationSpace (n + 1) 2).leftInvariants (framedStrands n).leftInvariants := by
  obtain ⟨b, hb, rfl⟩ := ha
  have hf : ∀ {c : FramedPoint (n + 1) 2 → ℂ}, c ∈ framedRing (n + 1) 2 →
      (fun p : (configurationSpace (n + 1) 2).Point × (framedStrands n).Point =>
        c (outerFrame p.2).1) ∈
      prodRing (configurationSpace (n + 1) 2).leftInvariants (framedStrands n).leftInvariants :=
    fun {c} hc => snd_mem_prodRing (comp_outerFrame_mem (a := fun f => c f.1) ⟨c, hc, rfl⟩)
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨i, rfl⟩
    · induction hc using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨q, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
        · exact hf (config_mem_framedRing (X_mem_configRing q.1 q.2))
        all_goals fin_cases k
        · exact hf (config_mem_framedRing (g_mem_configRing 0 i j))
        · exact matrixMul_mem (fun i j => hf (config_mem_framedRing (g_mem_configRing 0 i j)))
            (fun i j => fst_mem_prodRing (transitionInv_mem i j)) i j
        · exact hf (config_mem_framedRing (g_mem_configRing 1 i j))
        · exact hf (config_mem_framedRing (detInv_mem_configRing 0))
        · refine Eq.subst (motive := (· ∈ prodRing (configurationSpace (n + 1) 2).leftInvariants
            (framedStrands n).leftInvariants)) (funext fun p => ?_)
            (mul_mem (hf (config_mem_framedRing (detInv_mem_configRing 0)))
              (fst_mem_prodRing (matrixDet_mem fun i j => transition_mem i j)))
          show ((outerFrame p.2).1.config.g 0).val.det⁻¹ * (transition p.1).det =
            (((outerFrame p.2).1.config.g 0 * ((p.1.g 0)⁻¹ * p.1.g 1)⁻¹).val.det)⁻¹
          rw [Units.val_mul, Matrix.det_mul, mul_inv, Matrix.coe_units_inv, Matrix.det_nonsing_inv,
            Ring.inverse_eq_inv, inv_inv]
          rfl
        · exact hf (config_mem_framedRing (detInv_mem_configRing 1))
        · exact fst_mem_prodRing (Y_mem 1 i j)
        · exact fst_mem_prodRing (Y_mem 0 i j)
        · exact hf (config_mem_framedRing (Y_mem_configRing 1 i j))
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact hf (v_mem_framedRing i)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem comp_threePair_mem (a : (configurationSpace (n + 1) 2).leftInvariants) :
    (fun z => (a : (configurationSpace (n + 1) 2).Point → ℂ) ((threePair n ![1, 0]).toFun z)) ∈
      (threeStrands n).leftInvariants :=
  ⟨(threePair n ![1, 0]).regular _ a.2.1, fun g z => by
    show a.1 ((threePair n ![1, 0]).toFun _) = _
    rw [CopyMap.toFun_smul]
    exact a.2.2 g _⟩

/-- An invariant function of the middle and first frames. -/
def pullThree (a : (configurationSpace (n + 1) 2).leftInvariants) :
    (threeStrands n).leftInvariants :=
  ⟨_, comp_threePair_mem a⟩

theorem comp_threeOuter_mem {b : (framedStrands n).Point → ℂ}
    (hb : b ∈ (framedStrands n).leftInvariants) :
    (fun z => b ((threeOuter n).toFun z)) ∈ (threeStrands n).leftInvariants :=
  ⟨(threeOuter n).regular _ hb.1, fun g z => by
    show b ((threeOuter n).toFun _) = _
    rw [CopyMap.toFun_smul]
    exact hb.2 g _⟩

/-- **Functions of `g` and `Y` presenting a subset of pairs present the points over it.** -/
theorem isRelativePresentation_threePair
    {Z₁ Z₂ : SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
      (configurationSpace (n + 1) 2).Point}
    {ι : Type} [Fintype ι] [LinearOrder ι]
    {row : ι → (configurationSpace (n + 1) 2).leftInvariants}
    (hP : IsRelativePresentation (configurationSpace (n + 1) 2) Z₁ Z₂ row)
    (hZ₁ : IsFreeOfX (· ∈ Z₁)) (hZ₂ : IsFreeOfX (· ∈ Z₂))
    (hrow : ∀ a, IsFreeOfX (row a : (configurationSpace (n + 1) 2).Point → ℂ)) :
    IsRelativePresentation (threeStrands n) ((threePair n ![1, 0]).preimageLocus Z₁)
      ((threePair n ![1, 0]).preimageLocus Z₂) fun a => pullThree (row a) := by
  have hmem : ∀ {Z : SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
      (configurationSpace (n + 1) 2).Point}, IsFreeOfX (· ∈ Z) → ∀ w f,
      ((threePair n ![1, 0]).toFun (threeGlue w f) ∈ Z) = (w ∈ Z) := fun {Z} hZ w f => by
    obtain ⟨h, hg, hY⟩ := threePair_threeGlue w f
    exact hZ.eq_of_translate (fun g w => propext ⟨fun hw => inv_smul_smul
      ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) w ▸ Z.smul_mem _ hw,
      fun hw => Z.smul_mem _ hw⟩) h hg hY
  refine hP.product (threePair n ![1, 0]).toFun (threeOuter n).toFun threeGlue Set.univ
    comp_threePair_mem (fun _ hz => ⟨hz, trivial⟩) (fun z hz => ⟨hP.le hz, hz⟩)
    (fun w hw f _ => (hmem hZ₁ w f).mpr hw) (fun w hw f _ => (hmem hZ₂ w f).mpr hw)
    (fun a z _ => by rw [threeGlue_threePair]; exact a.2.2 _ z) (fun _ _ => rfl)
    (fun a w _ f _ => ?_) fun c => ?_
  · obtain ⟨h, hg, hY⟩ := threePair_threeGlue w f
    exact (hrow a).eq_of_translate (row a).2.2 h hg hY
  · obtain ⟨m, a, b, hab⟩ := exists_eq_sum_of_mem_prodRing (comp_threeGlue_mem c.2.1)
    exact ⟨m, a, fun k => (b k).1, fun k => comp_threeOuter_mem (b k).2, hab⟩

/-! ### A middle frame of rank `n` -/

/-- A matrix with the first row of `Y` and the given block. -/
def borderY (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (W : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun p q => Fin.cases (Y 0 q) (fun p' => Fin.cases 0 (W p') q) p

theorem borderY_strict {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hY : ∀ p q, q ≤ p → Y p q = 0) (hW : ∀ p q, q ≤ p → W p q = 0) {p q : Fin (n + 1)}
    (h : q ≤ p) : borderY Y W p q = 0 := by
  induction p using Fin.cases with
  | zero => exact hY 0 q h
  | succ p' =>
    induction q using Fin.cases with
    | zero => rfl
    | succ q' => exact hW p' q' (Fin.succ_le_succ_iff.1 h)

theorem borderY_submatrix {Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hY : ∀ p : Fin n, Y p.succ 0 = 0) :
    borderY Y (Y.submatrix Fin.succ Fin.succ) = Y := by
  ext p q
  induction p using Fin.cases with
  | zero => rfl
  | succ p' =>
    induction q using Fin.cases with
    | zero => exact (hY p').symm
    | succ q' => rfl

variable (n) in
/-- The last frame of two over the locus of the last strands. -/
def lastSection : StrongSection (framedStrands n) :=
  (framedSection 1).restrict (strandsLocus n)

variable (n) in
/-- The last frame of a middle frame of rank `n`. -/
def midSection : StrongSection (midStrands n) where
  copy := 2
  right := (lastSection n).right
  toFun p := (lastSection n).toFun p.1
  equivariant _ p := (lastSection n).equivariant _ p.1
  regular a ha := fst_mem_prodRing ((lastSection n).regular a ha)
  right_regular a ha := mem_equivGroupRing_comp_restrictHom
    (Fin.succAboveOrderEmb (0 : Fin 3)) ((lastSection n).right_regular a ha)

/-- An outer pair moved to frame `1` of its last copy. -/
abbrev lastFrame (f : (framedStrands n).Point) : (framedStrands n).Point :=
  (lastSection n).frameInv f • f

/-- A middle frame with the given pair of rank `n` on the first two and the given outer pair. -/
def midGlue (w : (configurationSpace n 2).inflate.Point) (f : (framedStrands n).Point) :
    (midStrands n).Point :=
  (⟨⟨⟨(lastFrame f).1.config.X, (lastFrame f).1.config.g,
      ![borderY ((lastFrame f).1.config.Y 0) (ConfigPoint.Y w 0), (lastFrame f).1.config.Y 1],
      fun k p q h => by
        fin_cases k
        · exact borderY_strict ((lastFrame f).1.config.Y_strict 0)
            (ConfigPoint.Y_strict w 0) h
        · exact (lastFrame f).1.config.Y_strict 1 p q h⟩, (lastFrame f).1.v⟩, (lastFrame f).2⟩,
    ⟨⟨0, ![ConfigPoint.g ((framedBlock n).toFun (lastFrame f)) 0 *
        ((ConfigPoint.g w 0)⁻¹ * ConfigPoint.g w 1)], ![ConfigPoint.Y w 1], fun k p q h => by
          fin_cases k
          exact ConfigPoint.Y_strict w 1 p q h⟩, rfl⟩)

theorem midPair_g (p : (midStrands n).Point) :
    ConfigPoint.g ((midPair n).toFun p) =
      ![ConfigPoint.g ((framedBlock n).toFun p.1) 0, p.2.1.g 0] := by
  funext k
  fin_cases k <;> rfl

theorem midPair_Y (p : (midStrands n).Point) :
    ConfigPoint.Y ((midPair n).toFun p) =
      ![ConfigPoint.Y ((framedBlock n).toFun p.1) 0, p.2.1.Y 0] := by
  funext k
  fin_cases k <;> rfl

theorem midHom_left (g : GL (Fin (n + 1)) ℂ) :
    midHom n ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) = 1 :=
  Prod.ext (congrArg Subtype.val (map_one borelDropFirst))
    (Prod.ext (funext fun _ => map_one borelDropFirst) rfl)

theorem left_smul_mid (g : GL (Fin (n + 1)) ℂ) (p : (midStrands n).Point) :
    ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) • p =
      (((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) • p.1, p.2) := by
  refine Prod.ext rfl ?_
  show (show (proj13 n).fibre.Point from midHom n _ • (show (proj13 n).fibre.Point from p.2)) = p.2
  rw [midHom_left]
  exact one_smul _ _

/-- The block does not see the strongly acting group. -/
theorem framedBlock_left_smul (g : GL (Fin (n + 1)) ℂ) (f : (framedStrands n).Point) :
    (framedBlock n).toFun (((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) • f) =
      (framedBlock n).toFun f := by
  rw [CopyMap.toFun_smul, show (framedBlock n).groupHom
    ((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) = 1 from
      Prod.ext (congrArg Subtype.val (map_one borelDropFirst)) rfl, one_smul]

/-- A point is glued from its pair and its outer part, up to the frame. -/
theorem midGlue_midPair (p : (midStrands n).Point) :
    midGlue ((midPair n).toFun p) p.1 =
      (((p.1.1.config.g 1)⁻¹, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 3) • p := by
  rw [left_smul_mid]
  refine Prod.ext (Subtype.ext (FramedPoint.ext (ConfigPoint.ext ?_ ?_ (funext fun k => ?_)) ?_))
    (Subtype.ext (ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)))
  · rfl
  · rfl
  · fin_cases k
    · show borderY ((lastFrame p.1).1.config.Y 0) (ConfigPoint.Y ((midPair n).toFun p) 0) =
        (lastFrame p.1).1.config.Y 0
      rw [midPair_Y, Matrix.cons_val_zero]
      rw [show (framedBlock n).toFun p.1 = (framedBlock n).toFun (lastFrame p.1) from
        (framedBlock_left_smul _ p.1).symm]
      exact borderY_submatrix fun q =>
        (lastFrame p.1).1.config.Y_strict 0 q.succ 0 (Fin.zero_le _)
    · rfl
  · rfl
  · exact p.2.2.symm
  · fin_cases k
    show ConfigPoint.g ((framedBlock n).toFun (lastFrame p.1)) 0 *
        ((ConfigPoint.g ((midPair n).toFun p) 0)⁻¹ * ConfigPoint.g ((midPair n).toFun p) 1) =
      p.2.1.g 0
    rw [show (framedBlock n).toFun (lastFrame p.1) = (framedBlock n).toFun p.1 from
      framedBlock_left_smul _ p.1, midPair_g]
    simp
  · fin_cases k
    show ConfigPoint.Y ((midPair n).toFun p) 1 = p.2.1.Y 0
    rw [midPair_Y]
    rfl

theorem midPair_midGlue (w : (configurationSpace n 2).inflate.Point)
    (f : (framedStrands n).Point) :
    ∃ h : GL (Fin n) ℂ, (∀ k, ConfigPoint.g ((midPair n).toFun (midGlue w f)) k =
        h * ConfigPoint.g w k) ∧
      ∀ k, ConfigPoint.Y ((midPair n).toFun (midGlue w f)) k = ConfigPoint.Y w k := by
  refine ⟨ConfigPoint.g ((framedBlock n).toFun (lastFrame f)) 0 * (ConfigPoint.g w 0)⁻¹,
    fun k => ?_, fun k => ?_⟩ <;> fin_cases k
  · rw [midPair_g]
    show ConfigPoint.g ((framedBlock n).toFun (lastFrame f)) 0 = _
    simp
  · rw [midPair_g]
    show ConfigPoint.g ((framedBlock n).toFun (lastFrame f)) 0 *
      ((ConfigPoint.g w 0)⁻¹ * ConfigPoint.g w 1) = _
    rw [mul_assoc]
    rfl
  · rw [midPair_Y]
    rfl
  · rw [midPair_Y]
    rfl

/-- The functions of glued points are regular. -/
theorem comp_midGlue_mem {a : (midStrands n).Point → ℂ} (ha : a ∈ (midStrands n).ring) :
    (fun p : (configurationSpace n 2).inflate.Point × (framedStrands n).Point =>
      a (midGlue p.1 p.2)) ∈
      prodRing (configurationSpace n 2).inflate.leftInvariants
        (framedStrands n).leftInvariants := by
  rw [leftInvariants_inflate]
  have hf : ∀ {c : (framedStrands n).Point → ℂ}, c ∈ (framedStrands n).ring →
      (fun p : (configurationSpace n 2).Point × (framedStrands n).Point => c (lastFrame p.2)) ∈
      prodRing (configurationSpace n 2).leftInvariants (framedStrands n).leftInvariants :=
    fun {c} hc => snd_mem_prodRing ((lastSection n).retraction ⟨c, hc⟩).2
  have hr : ∀ {c : FramedPoint (n + 1) 2 → ℂ}, c ∈ framedRing (n + 1) 2 →
      (fun p : (configurationSpace n 2).Point × (framedStrands n).Point =>
        c (lastFrame p.2).1) ∈
      prodRing (configurationSpace n 2).leftInvariants (framedStrands n).leftInvariants :=
    fun {c} hc => hf (c := fun f => c f.1) ⟨c, hc, rfl⟩
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, ⟨b, hb, rfl⟩, rfl⟩ | ⟨c, ⟨b, hb, rfl⟩, rfl⟩
    · induction hb using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨d, hd, rfl⟩ | ⟨i, rfl⟩
        · induction hd using Algebra.adjoin_induction with
          | mem e he =>
            rcases he with ((⟨q, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
            · exact hr (config_mem_framedRing (X_mem_configRing q.1 q.2))
            · exact hr (config_mem_framedRing (g_mem_configRing k i j))
            · exact hr (config_mem_framedRing (detInv_mem_configRing k))
            · fin_cases k
              · induction i using Fin.cases with
                | zero => exact hr (config_mem_framedRing (Y_mem_configRing 0 0 j))
                | succ i' =>
                  induction j using Fin.cases with
                  | zero => exact Subalgebra.algebraMap_mem _ (0 : ℂ)
                  | succ j' => exact fst_mem_prodRing (Y_mem 0 i' j')
              · exact hr (config_mem_framedRing (Y_mem_configRing 1 i j))
          | algebraMap r => exact Subalgebra.algebraMap_mem _ r
          | add x y _ _ hx hy => exact add_mem hx hy
          | mul x y _ _ hx hy => exact mul_mem hx hy
        · exact hr (v_mem_framedRing i)
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · induction hb using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ((⟨q, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
        · exact Subalgebra.algebraMap_mem _ (0 : ℂ)
        all_goals fin_cases k
        · exact matrixMul_mem (fun i j => hf ((framedBlock n).regular _ (g_mem_configRing 0 i j)))
            (fun i j => fst_mem_prodRing (transition_mem i j)) i j
        · refine Eq.subst (motive := (· ∈ prodRing (configurationSpace n 2).leftInvariants
            (framedStrands n).leftInvariants)) (funext fun p => ?_)
            (mul_mem (hf ((framedBlock n).regular _ (detInv_mem_configRing 0)))
              (fst_mem_prodRing (matrixDet_mem fun i j => transitionInv_mem i j)))
          show (ConfigPoint.g ((framedBlock n).toFun (lastFrame p.2)) 0).val.det⁻¹ *
              (transitionInv p.1).det =
            ((ConfigPoint.g ((framedBlock n).toFun (lastFrame p.2)) 0 *
              ((ConfigPoint.g p.1 0)⁻¹ * ConfigPoint.g p.1 1)).val.det)⁻¹
          rw [Units.val_mul, Matrix.det_mul, mul_inv, transitionInv, Matrix.coe_units_inv,
            Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
        · exact fst_mem_prodRing (Y_mem 1 i j)
      | algebraMap r => exact Subalgebra.algebraMap_mem _ r
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem comp_midPair_mem (a : (configurationSpace n 2).inflate.leftInvariants) :
    (fun p => (a : (configurationSpace n 2).inflate.Point → ℂ) ((midPair n).toFun p)) ∈
      (midStrands n).leftInvariants :=
  ⟨(midPair n).regular _ a.2.1, fun g p => by
    show a.1 ((midPair n).toFun _) = _
    rw [CopyMap.toFun_smul]
    exact a.2.2 _ _⟩

/-- An invariant function of the first and middle frames. -/
def pullMid (a : (configurationSpace n 2).leftInvariants) : (midStrands n).leftInvariants :=
  ⟨_, comp_midPair_mem (inflateInvariant a)⟩

theorem comp_midOuter_mem {b : (framedStrands n).Point → ℂ}
    (hb : b ∈ (framedStrands n).leftInvariants) :
    (fun p : (midStrands n).Point => b p.1) ∈ (midStrands n).leftInvariants :=
  ⟨fst_mem_prodRing hb.1, fun g p => by
    show b _ = _
    rw [left_smul_mid]
    exact hb.2 g p.1⟩

/-- **Functions of `g` and `Y` presenting a subset of pairs of rank `n` present the points over
it.** -/
theorem isRelativePresentation_midPair
    {Z₁ Z₂ : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    {ι : Type} [Fintype ι] [LinearOrder ι] {row : ι → (configurationSpace n 2).leftInvariants}
    (hP : IsRelativePresentation (configurationSpace n 2) Z₁ Z₂ row)
    (hZ₁ : IsFreeOfX (· ∈ Z₁)) (hZ₂ : IsFreeOfX (· ∈ Z₂))
    (hrow : ∀ a, IsFreeOfX (row a : (configurationSpace n 2).Point → ℂ)) :
    IsRelativePresentation (midStrands n) ((midPair n).preimageLocus (inflateLocus Z₁))
      ((midPair n).preimageLocus (inflateLocus Z₂)) fun a => pullMid (row a) := by
  have hmem : ∀ {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point},
      IsFreeOfX (· ∈ Z) → ∀ w f,
      ((show (configurationSpace n 2).Point from (midPair n).toFun (midGlue w f)) ∈ Z) =
        ((show (configurationSpace n 2).Point from w) ∈ Z) := fun {Z} hZ w f => by
    obtain ⟨h, hg, hY⟩ := midPair_midGlue w f
    exact hZ.eq_of_translate (fun g w => propext ⟨fun hw => inv_smul_smul
      ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) w ▸ Z.smul_mem _ hw,
      fun hw => Z.smul_mem _ hw⟩) h hg hY
  refine hP.inflate.product (midPair n).toFun (fun p => p.1) midGlue Set.univ
    comp_midPair_mem (fun _ hz => ⟨hz, trivial⟩) (fun z hz => ⟨hP.le hz, hz⟩)
    (fun w hw f _ => (hmem hZ₁ w f).mpr hw) (fun w hw f _ => (hmem hZ₂ w f).mpr hw)
    (fun a z _ => by rw [midGlue_midPair]; exact a.2.2 _ z) (fun _ _ => rfl)
    (fun a w _ f _ => ?_) fun c => ?_
  · obtain ⟨h, hg, hY⟩ := midPair_midGlue w f
    exact (hrow a).eq_of_translate (row a).2.2 h hg hY
  · obtain ⟨m, a, b, hab⟩ := exists_eq_sum_of_mem_prodRing (comp_midGlue_mem c.2.1)
    exact ⟨m, a, fun k => (b k).1, fun k => comp_midOuter_mem (b k).2, hab⟩

end OblomkovRozansky.Markov
