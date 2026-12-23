import Canon.Lemmas.Braid.ClosedBraid.FixedStrand
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Lescop.BorromeanSublinks
import Canon.Lemmas.Lescop.BorromeanZeta
import Canon.Lemmas.Lescop.PotentialVogel
import Canon.Lemmas.Lescop.ZetaUnique
import Canon.Lemmas.Lescop.ZetaValues
import Canon.Lemmas.LinkPoly.JonesEmptyLink
import Canon.Lemmas.MelvinMorton.ConwayDiagram
import Canon.Lescop.Formula
import Canon.Lescop.Witnesses.TorusLink
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for Lescop's surgery formula

* The figure-eight linking: `f² + 1` for one component, `2 l² (a + b)` for two, a value for three.
* `ζ` is `-1/24` for the unknot, `23/24` for the trefoil, `0` for the
  Hopf link, `-1/2` for the torus link of type `(2, 4)` with linking number `2` and `1` for the
  Borromean rings; the empty link has none.
* A diagram gives one value, and so do a renumbered diagram and a step of Vogel's algorithm;
  every link has exactly one `ζ`, and every framed link exactly one value of the formula.
* The formula gives `0` for the empty link, `-(f² + 2)/24 + |f|/8` for the unknot and
  `(22 - f²)/24 + |f|/8` for the trefoil with framing `f`, and `1`, `1`, `-17/6` for the Borromean
  rings with framings `(0, 0, 0)`, `(1, 1, 1)`, `(2, 3, 5)`; on a two-component link with linking
  number `2` and framings `1`, `0` it has a value whose denominator is prime to `3`, and on the
  torus link of type `(2, 4)` with these framings the value is `-1/4`.
-/

noncomputable section

namespace Lescop.FormulaSanity

open scoped Manifold
open Diagram Braid

/-- Value. One component with framing `f`. -/
theorem figureEightLinking_one (f : ℤ) : figureEightLinking !![f] = f ^ 2 + 1 := by
  simp [figureEightLinking, cycleWeight, sq]

/-- Value. Two components with framings `a`, `b` and linking number `l`: `2 l² (a + b)`, with no
term of degree three in `l` and no constant. -/
theorem figureEightLinking_two (a b l : ℤ) :
    figureEightLinking !![a, l; l, b] = 2 * l ^ 2 * (a + b) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [figureEightLinking, hu, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [cycleWeight, Fin.sum_univ_two, List.ofFn_succ]
  ring

/-- Value. A matrix of size three with no two entries alike. -/
theorem figureEightLinking_three :
    figureEightLinking !![(1 : ℤ), 2, 3; 2, 4, 5; 3, 5, 6] = 2042 := by
  decide +kernel

/-- Value. Three split components have figure-eight linking `0`. -/
theorem figureEightLinking_split : figureEightLinking !![(1 : ℤ), 0, 0; 0, 4, 0; 0, 0, 6] = 0 := by
  decide +kernel

/-- A knot is the only sublink of itself with one component: it keeps its diagrams. -/
theorem isDiagramOfSphere_sublink {P : PD} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o L) : ∀ (m : ℕ) (e : Fin m ↪ Fin 1), m = 1 →
      P.IsDiagramOfSphere o (L.sublink e) := by
  rintro m e rfl
  have he : L.sublink e = L := by
    cases L
    simp only [Knot.Link.sublink, Knot.Link.mk.injEq]
    funext j
    exact congrArg _ (Subsingleton.elim (e j) j)
  rwa [he]

/-- Value. The unknot has `ζ = -1/24`. -/
theorem isZeta_unknot : IsZeta (Knot.unlink 1).toSphere (-1 / 24) := by
  refine ⟨Example.unlink 1, Example.unlinkOrientation 1 (fun _ => true), ?_, Or.inl ⟨rfl, ?_⟩⟩
  · exact PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero _ _ rfl
  · rw [LinkPoly.symmetrizedAlexander_eq_one_of_numCrossings_eq_zero _ _ rfl
        (le_refl 1),
      secondDerivative, ← LaurentPolynomial.T_zero, LaurentPolynomial.T,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    norm_num

/-- Value. A link with the standard diagram of the torus link of type `(2, 4)`, both components
running along the braid, has `ζ = -1/2`; there is such a link. -/
theorem isZeta_torus :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      Witnesses.torusDiagram.IsDiagramOfSphere Witnesses.torusOrientation L ∧
        IsZeta L (-1 / 2) := by
  obtain ⟨L, hL⟩ := Witnesses.exists_link_torus
  refine ⟨L, hL, _, _, hL, Or.inr ⟨le_rfl, _, Witnesses.isPotentialPolynomial_torus, ?_⟩⟩
  rw [Witnesses.mixedDerivative_torus]
  norm_num

/-- The potential function of that diagram is not the constant `0`. -/
theorem not_isPotentialPolynomial_torus_zero :
    ¬ IsPotentialPolynomial Witnesses.torusDiagram Witnesses.torusOrientation 0 := by
  intro h
  have hb : ∀ b, LinkPoly.potentialSum Witnesses.torusDiagram Witnesses.torusOrientation
      (fun d => componentVariable _ (Witnesses.torusDiagram.componentOf d)) b = 0 := fun b =>
    (h b).trans (zero_mul _)
  have h0 := Witnesses.isPotentialPolynomial_torus (Sum.inl ((0 : Fin 4), 0))
  rw [hb, eq_comm, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · have := congrArg mixedDerivative h0
    rw [Witnesses.mixedDerivative_torus] at this
    simp [mixedDerivative] at this
  · rw [sub_eq_zero] at h0
    have h1 := AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℤ)) h0
    have h2 := congrFun h1 (Witnesses.torusDiagram.componentOf ((0 : Fin 4), 0))
    simp at h2

/-- Law. A diagram with an arc or a circle gives one value: the state sum at one base arc fixes
the potential polynomial. -/
theorem mixedDerivative_eq_of_isPotentialPolynomial {D : PD} {o : D.Orientation}
    {P P' : AddMonoidAlgebra ℤ (D.Component → ℤ)} (hne : Nonempty (D.Dart ⊕ Fin D.loops))
    (h : IsPotentialPolynomial D o P) (h' : IsPotentialPolynomial D o P') :
    mixedDerivative P = mixedDerivative P' := by
  rw [h.unique hne h']

/-- Law. Another numbering of the crossings and darts of a diagram gives the same value. -/
theorem mixedDerivative_eq_of_isoCarrying {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (hiso : PD.IsoCarrying D D' o.out o'.out) (hne : Nonempty (D.Dart ⊕ Fin D.loops))
    {P : AddMonoidAlgebra ℤ (D.Component → ℤ)} {P' : AddMonoidAlgebra ℤ (D'.Component → ℤ)}
    (h : IsPotentialPolynomial D o P) (h' : IsPotentialPolynomial D' o' P') :
    mixedDerivative P = mixedDerivative P' := by
  obtain ⟨Q, hQ, hm⟩ := exists_isPotentialPolynomial_of_isoCarrying hiso h'
  rw [h.unique hne hQ, hm]

/-- Law. A step of Vogel's algorithm, a second Reidemeister move, gives the same value: every
diagram leads by such steps to a closed braid. -/
theorem mixedDerivative_eq_of_isVogelStep {X Y : Σ D : PD, D.Orientation} (hs : PD.IsVogelStep X Y)
    (hne : Nonempty (X.1.Dart ⊕ Fin X.1.loops))
    {P : AddMonoidAlgebra ℤ (X.1.Component → ℤ)} {P' : AddMonoidAlgebra ℤ (Y.1.Component → ℤ)}
    (h : IsPotentialPolynomial X.1 X.2 P) (h' : IsPotentialPolynomial Y.1 Y.2 P') :
    mixedDerivative P = mixedDerivative P' := by
  obtain ⟨Q, hQ, hm⟩ := exists_isPotentialPolynomial_of_isVogelStep hs h'
  rw [h.unique hne hQ, hm]

/-- Law. Every link with a component has exactly one value of `ζ`, whatever diagram it is read
from. -/
theorem existsUnique_isZeta {k : ℕ} (hk : 0 < k)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) : ∃! z, IsZeta L z :=
  existsUnique_isZeta_of_pos hk L

/-- Law. Every framed link has exactly one value of the formula. -/
theorem existsUnique_isFormulaValue {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃! x, IsFormulaValue L x :=
  let ⟨x, hx⟩ := exists_isFormulaValue L
  ⟨x, hx, fun _ hy => hy.unique hx⟩

/-- Value. The Borromean rings, drawn as the closure of `(σ₁⁻¹ σ₂)³`, have `ζ = 1`: for three
components the sign of the multivariable Alexander function is `+`, where it is `-` for the torus
link of two components. -/
theorem isZeta_borromean :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (Braid.closureDiagram borromeanWord).IsDiagramOfSphere
          (Braid.closureOrientation borromeanWord) L ∧ IsZeta L 1 :=
  exists_isZeta_borromeanWord.1.imp fun L hL => ⟨hL, exists_isZeta_borromeanWord.2 L hL⟩

/-- Value. That diagram gives no other number than `1`. -/
theorem mixedDerivative_borromean {P : AddMonoidAlgebra ℤ
      ((Braid.closureDiagram borromeanWord).Component → ℤ)}
    (h : IsPotentialPolynomial (Braid.closureDiagram borromeanWord)
      (Braid.closureOrientation borromeanWord) P) : mixedDerivative P = 1 := by
  classical
  rw [h.unique ⟨Sum.inl ((⟨0, by decide⟩ : Fin 6), 0)⟩ isPotentialPolynomial_borromeanWord]
  exact mixedDerivative_prod_sub_inv _

/-- Value. Each link with that diagram has `ζ = 1` and no other: the sign is `(-1)^(3-1)`. -/
theorem isZeta_borromean_iff
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (hL : (closureDiagram borromeanWord).IsDiagramOfSphere (closureOrientation borromeanWord) L)
    (z : ℚ) : IsZeta L z ↔ z = 1 :=
  ⟨fun hz => hz.unique (exists_isZeta_borromeanWord.2 L hL),
    fun h => h ▸ exists_isZeta_borromeanWord.2 L hL⟩

/-- Value. Each link drawn as the torus link of type `(2, 4)` has `ζ = -1/2` and no other: the
sign is `(-1)^(2-1)`. -/
theorem isZeta_torus_iff
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hL : Witnesses.torusDiagram.IsDiagramOfSphere Witnesses.torusOrientation L) (z : ℚ) :
    IsZeta L z ↔ z = -1 / 2 := by
  have h : IsZeta L (-1 / 2) := by
    refine ⟨_, _, hL, Or.inr ⟨le_rfl, _, Witnesses.isPotentialPolynomial_torus, ?_⟩⟩
    rw [Witnesses.mixedDerivative_torus]
    norm_num
  exact ⟨fun hz => hz.unique h, fun e => e ▸ h⟩

/-- The word `σ₁²` on two strands, whose closure is the positive Hopf link. -/
def hopfWord : List (Fin (1 + 1 - 1) × Bool) := [(0, true), (0, true)]

/-- The sum at the top of the Hopf word is `v - v⁻¹` for the colour `v` of the last strand. -/
theorem topSum_hopfWord {K : Type*} [Field K] (u v : Kˣ) :
    topSum hopfWord ![u, v] 1 = (v : K) - (v⁻¹ : Kˣ) := by
  have hmul : ∀ (X : Matrix (Fin (1 + 2)) (Fin (1 + 2)) K) (T : Fin (1 + 1) → Kˣ)
      (g c : Fin (1 + 2)), (X * gapLetter (n := 1) (0, true) T) g c = if c = 1 then
        ((T 0)⁻¹ : Kˣ) * X g 0 - ((T 0)⁻¹ : Kˣ) * ((T 1)⁻¹ : Kˣ) * X g 1 +
          ((T 1)⁻¹ : Kˣ) * X g 2 else X g c := fun X T g c => by
    by_cases hc : c = 1
    · subst hc
      refine (mul_gapLetter_mid X (0, true) T g).trans ?_
      simp [cornerWeight, aboveUnit, cornerGap, midGap, Burau.lo, Burau.hi,
        show (3 : ZMod 4) ≠ 1 from by decide, show (1 : ZMod 4) ≠ 3 from by decide,
        show (3 : ZMod 4) ≠ 0 from by decide,
        show (3 : ZMod 4) ≠ 2 from by decide, show (1 : ZMod 4) ≠ 0 from by decide]
      have h0 : (T 0 : K) ≠ 0 := (T 0).ne_zero
      have h1 : (T 1 : K) ≠ 0 := (T 1).ne_zero
      field_simp
      ring
    · rw [if_neg hc]
      exact mul_gapLetter_of_ne X (0, true) T hc g
  have hbelow : coloursBelow (n := 1) (0, true) ![u, v] = ![v, u] := by
    funext q; fin_cases q <;> rfl
  have hone : ∀ (T : Fin (1 + 1) → Kˣ) (g c : Fin (1 + 2)),
      gapLetter (n := 1) (0, true) T g c = if c = 1 then
        ((T 0)⁻¹ : Kˣ) * (1 : Matrix (Fin (1 + 2)) (Fin (1 + 2)) K) g 0 -
          ((T 0)⁻¹ : Kˣ) * ((T 1)⁻¹ : Kˣ) * (1 : Matrix (Fin (1 + 2)) (Fin (1 + 2)) K) g 1 +
          ((T 1)⁻¹ : Kˣ) * (1 : Matrix (Fin (1 + 2)) (Fin (1 + 2)) K) g 2
        else (1 : Matrix (Fin (1 + 2)) (Fin (1 + 2)) K) g c := fun T g c => by
    simpa using hmul 1 T g c
  rw [topSum_eq_det, show (1 : Fin 2).castSucc = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  simp [hopfWord, aboveProd, aboveUnit, gapMatrix, hbelow, hmul, hone, Burau.lo, Burau.hi,
    withColumns,
    Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove, Pi.single_apply,
    Matrix.sub_apply, Matrix.one_apply, Units.val_inv_eq_inv_val]
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hv : (v : K) ≠ 0 := v.ne_zero
  field_simp
  ring

/-- Value. The potential polynomial of the positive Hopf diagram is `1`. -/
theorem isPotentialPolynomial_hopf :
    IsPotentialPolynomial (Braid.closureDiagram hopfWord) (Braid.closureOrientation hopfWord) 1 :=
      by
  obtain ⟨P, lab, hP, -, -, h⟩ := exists_closurePotential hopfWord (by decide +kernel)
  convert hP using 1
  symm
  let X := fun q : Fin (1 + 1) => componentVariable (Braid.closureDiagram hopfWord) (lab q)
  let S := AddMonoidAlgebra ℤ ((Braid.closureDiagram hopfWord).Component → ℤ)
  let f := algebraMap S (FractionRing S)
  refine mul_right_cancel₀ (componentVariable_sub_inv_ne_zero _ (lab (Fin.last 1))) (h.trans ?_)
  apply IsFractionRing.injective S (FractionRing S)
  change f (topSum hopfWord X (Fin.last 1)) = f _
  rw [map_topSum, show (fun q => (X q).map f.toMonoidHom) =
      ![(X 0).map f.toMonoidHom, (X 1).map f.toMonoidHom] from
      funext fun q => by fin_cases q <;> rfl, one_mul]
  refine (topSum_hopfWord _ _).trans ?_
  rw [map_sub]
  rfl

/-- Value. A link drawn as the positive Hopf link has `ζ = 0`: its potential is constant. -/
theorem isZeta_hopf :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (Braid.closureDiagram hopfWord).IsDiagramOfSphere (Braid.closureOrientation hopfWord) L ∧
        IsZeta L 0 := by
  obtain ⟨K, hK⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card (k := 2) hopfWord
    (by decide +kernel)
  refine ⟨_, hK.isDiagramOf.toSphere, _, _, hK.isDiagramOf.toSphere,
    Or.inr ⟨le_rfl, 1, isPotentialPolynomial_hopf, ?_⟩⟩
  classical
  have h : mixedDerivative
      (1 : AddMonoidAlgebra ℤ ((Braid.closureDiagram hopfWord).Component → ℤ)) = 0 := by
    rw [mixedDerivative, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    have : (Fintype.card (Braid.closureDiagram hopfWord).Component) ≠ 0 := by decide +kernel
    simp [Finset.prod_const, zero_pow this]
  rw [h, mul_zero]

/-- Value. The variable is the square root of `t`: for a diagram of one component the difference
of the variable and its inverse has the derivative `1` at `t = 1`. -/
theorem mixedDerivative_componentVariable :
    ∀ (D : PD) (a : D.Component), (∀ i, i = a) →
      mixedDerivative ((componentVariable D a : AddMonoidAlgebra ℤ (D.Component → ℤ)) -
        (((componentVariable D a)⁻¹ : (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ) :
          AddMonoidAlgebra ℤ (D.Component → ℤ))) = 1 := by
  intro D a ha
  classical
  have hp : ∀ v : D.Component → ℤ, ∏ i, (v i : ℚ) / 2 = (v a : ℚ) / 2 :=
    fun v => Finset.prod_eq_single_of_mem a (Finset.mem_univ a) fun i _ hi => absurd (ha i) hi
  rw [mixedDerivative, sub_eq_add_neg,
    show (componentVariable D a : AddMonoidAlgebra ℤ (D.Component → ℤ)) =
      AddMonoidAlgebra.single (Pi.single a 1) 1 from rfl,
    show (((componentVariable D a)⁻¹ : (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ) :
      AddMonoidAlgebra ℤ (D.Component → ℤ)) = AddMonoidAlgebra.single (-Pi.single a 1) 1 from rfl,
    ← AddMonoidAlgebra.single_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single,
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [hp, Pi.single_eq_same, Pi.neg_apply]
  norm_num

/-- Degenerate case. The empty link has no `ζ`. -/
theorem not_isZeta_empty
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (z : ℚ) :
    ¬ IsZeta L z := by
  rintro ⟨D, o, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> omega

/-- Value. The derivative `∂²/∂t₁∂t₂` of `(t₁ t₂)^(1/2)` at `(1, 1)` is `1/4`. -/
theorem mixedDerivative_monomial :
    mixedDerivative (AddMonoidAlgebra.single (fun _ : Fin 2 => (1 : ℤ)) (1 : ℤ)) = 1 / 4 := by
  rw [mixedDerivative, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  norm_num

/-- Value. The second derivative of `T⁴ = t²` at `1` is `2`. -/
theorem secondDerivative_T_four : secondDerivative (LaurentPolynomial.T 4) = 2 := by
  rw [secondDerivative, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  norm_num

/-- A diagram of a knot fixes `ζ`: all diagrams of the knot have one Conway polynomial. -/
theorem eq_of_isZeta_knot
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOfSphere o L.toSphere) {z : ℚ}
    (hz : IsZeta L.toSphere z) :
    z = secondDerivative (LinkPoly.symmetrizedAlexander P o) / 2 - 1 / 24 := by
  obtain ⟨D, o', hD, ⟨-, rfl⟩ | ⟨h2, -⟩⟩ := hz
  · rw [LinkPoly.symmetrizedAlexander, LinkPoly.symmetrizedAlexander,
      LinkPoly.conway_eq_of_isDiagramOf (PD.isDiagramOfSphere_toSphere_iff.1 hD)
        (PD.isDiagramOfSphere_toSphere_iff.1 h)]
  · omega

/-- Value. `-1/24` is the only `ζ` of the unknot. -/
theorem isZeta_unknot_iff (z : ℚ) : IsZeta (Knot.unlink 1).toSphere z ↔ z = -1 / 24 := by
  refine ⟨fun hz => ?_, fun h => h ▸ isZeta_unknot⟩
  have h := eq_of_isZeta_knot (L := Knot.unlink 1)
    (PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero (Example.unlink 1)
      (Example.unlinkOrientation 1 fun _ => true) rfl) hz
  rw [h, LinkPoly.symmetrizedAlexander_eq_one_of_numCrossings_eq_zero _ _ rfl (le_refl 1),
    secondDerivative, ← LaurentPolynomial.T_zero, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  norm_num

/-- The word `σ₁³` on two strands, whose closure is a trefoil. -/
def trefoilWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true), (0, true)]

/-- The closure diagram of `σ₁³` has the Alexander polynomial of the trefoil. -/
theorem secondDerivative_trefoil :
    secondDerivative (LinkPoly.symmetrizedAlexander (Braid.closureDiagram trefoilWord)
      (Braid.closureOrientation trefoilWord)) = 2 := by
  have h0 : LinkPoly.conway.coeff (Braid.closureDiagram trefoilWord)
      (Braid.closureOrientation trefoilWord) 0 = 1 := by decide +kernel
  have h1 : LinkPoly.conway.coeff (Braid.closureDiagram trefoilWord)
      (Braid.closureOrientation trefoilWord) 1 = 0 := by decide +kernel
  have h2 : LinkPoly.conway.coeff (Braid.closureDiagram trefoilWord)
      (Braid.closureOrientation trefoilWord) 2 = 1 := by decide +kernel
  have h3 : LinkPoly.conway.coeff (Braid.closureDiagram trefoilWord)
      (Braid.closureOrientation trefoilWord) 3 = 0 := by decide +kernel
  have hC : LinkPoly.conway (Braid.closureDiagram trefoilWord)
      (Braid.closureOrientation trefoilWord) = 1 + Polynomial.X ^ 2 := by
    rw [LinkPoly.conway]
    change ∑ k ∈ Finset.Iic 3, Polynomial.monomial k
      (LinkPoly.conway.coeff (Braid.closureDiagram trefoilWord)
        (Braid.closureOrientation trefoilWord) k) = _
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3]
    simp [Polynomial.X_pow_eq_monomial]
  have hS : LinkPoly.symmetrizedAlexander (Braid.closureDiagram trefoilWord)
      (Braid.closureOrientation trefoilWord) =
        AddMonoidAlgebra.single (2 : ℤ) (1 : ℤ) + AddMonoidAlgebra.single (0 : ℤ) (-1 : ℤ) +
          AddMonoidAlgebra.single (-2 : ℤ) (1 : ℤ) := by
    rw [LinkPoly.symmetrizedAlexander, hC, map_add, map_one, map_pow, Polynomial.aeval_X, sq,
      LaurentPolynomial.T, LaurentPolynomial.T, AddMonoidAlgebra.one_def]
    simp only [sub_mul, mul_sub, AddMonoidAlgebra.single_mul_single]
    norm_num
    abel
  rw [hS, secondDerivative, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
  simp only [Finsupp.sum_single_index, Int.cast_zero, zero_mul]
  norm_num

/-- Value. The trefoil has `ζ = 23/24`, and no other: a knot closing `σ₁³` exists. -/
theorem isZeta_trefoil :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (Braid.closureDiagram trefoilWord).IsDiagramOf (Braid.closureOrientation trefoilWord) K ∧
        ∀ z, IsZeta K.toSphere z ↔ z = 23 / 24 := by
  obtain ⟨K, hK⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card (k := 1) trefoilWord
    (by decide +kernel)
  have h := hK.isDiagramOf.toSphere
  refine ⟨K, hK.isDiagramOf, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rw [eq_of_isZeta_knot h hz, secondDerivative_trefoil]
    norm_num
  · refine ⟨_, _, h, Or.inl ⟨rfl, ?_⟩⟩
    rw [hz, secondDerivative_trefoil]
    norm_num

/-- Value. The formula gives `0` on the empty link. -/
theorem isFormulaValue_empty
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (x : ℚ) :
    IsFormulaValue L x ↔ x = 0 := by
  have hs : ((Finset.univ : Finset (Finset (Fin 0))).filter (·.Nonempty)) = ∅ := by decide
  have hσ : ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).signature = 0 := by
    simp [Matrix.signature, Matrix.posInertia, Matrix.negInertia, Matrix.charpoly,
      Matrix.det_isEmpty]
  constructor
  · rintro ⟨ζ, -, rfl⟩
    rw [hs, Finset.sum_empty, hσ]
    simp
  · rintro rfl
    refine ⟨0, fun J hJ => absurd hJ (by simp [Finset.eq_empty_of_isEmpty J]), ?_⟩
    rw [hs, Finset.sum_empty, hσ]
    simp

/-- The unknot with framing `f`. -/
def framedUnknot (f : ℤ) :
    Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  ⟨(Knot.unlink 1).toSphere, fun _ => f⟩

/-- Value. On the unknot with framing `f` the formula gives `-(f² + 2)/24 + |f|/8`, and no other
number: so `0` for `f = ±1`, which present the 3-sphere, and `-1/12` for `f = 0`. -/
theorem isFormulaValue_unknot_iff (f : ℤ) (x : ℚ) :
    IsFormulaValue (framedUnknot f) x ↔ x = -((f : ℚ) ^ 2 + 2) / 24 + |(f : ℚ)| / 8 := by
  rw [isFormulaValue_knot_iff (framedUnknot f)
    (PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero (Example.unlink 1)
      (Example.unlinkOrientation 1 fun _ => true) rfl) x,
    LinkPoly.symmetrizedAlexander_eq_one_of_numCrossings_eq_zero _ _ rfl (le_refl 1),
    secondDerivative, ← LaurentPolynomial.T_zero, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
    show (framedUnknot f).framing 0 = f from rfl]
  norm_num
  constructor <;> rintro rfl <;> ring

/-- Value. The unknot with framing `f` takes the value `-(f² + 2)/24 + |f|/8`. -/
theorem isFormulaValue_unknot (f : ℤ) :
    IsFormulaValue (framedUnknot f) (-((f : ℚ) ^ 2 + 2) / 24 + |(f : ℚ)| / 8) :=
  (isFormulaValue_unknot_iff f _).2 rfl

/-- Value. A trefoil with framing `f` has the value `(22 - f²)/24 + |f|/8` and no other: `1` for
`f = 1` and for `f = -1`, which present the Poincaré sphere and its partner, and `11/12` for
`f = 0`, where it is `Δ''(1)/2 - 1/12`. -/
theorem exists_isFormulaValue_trefoil :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (closureDiagram trefoilWord).IsDiagramOf (closureOrientation trefoilWord) K ∧
        (∀ (f : ℤ) (x : ℚ), IsFormulaValue ⟨K.toSphere, fun _ => f⟩ x ↔
          x = (22 - (f : ℚ) ^ 2) / 24 + |(f : ℚ)| / 8) ∧
        (∀ x, IsFormulaValue ⟨K.toSphere, fun _ => 1⟩ x ↔ x = 1) ∧
        (∀ x, IsFormulaValue ⟨K.toSphere, fun _ => -1⟩ x ↔ x = 1) := by
  obtain ⟨K, hK, -⟩ := isZeta_trefoil
  have key : ∀ (f : ℤ) (x : ℚ), IsFormulaValue ⟨K.toSphere, fun _ => f⟩ x ↔
      x = (22 - (f : ℚ) ^ 2) / 24 + |(f : ℚ)| / 8 := fun f x => by
    rw [isFormulaValue_knot_iff ⟨K.toSphere, fun _ => f⟩ hK.toSphere x, secondDerivative_trefoil]
    constructor <;> rintro rfl <;> ring
  exact ⟨K, hK, key, fun x => (key 1 x).trans (by norm_num),
    fun x => (key (-1) x).trans (by norm_num)⟩

/-- Value. Some copy of the Borromean rings, drawn as the closure of `(σ₁⁻¹ σ₂)³`, has linking
numbers `0`, and with the framings `(0, 0, 0)`, which present the 3-torus, `(1, 1, 1)`, which
present a Poincaré sphere, and `(2, 3, 5)` the formula gives `1`, `1` and `-17/6`: the term of all
three components is `ζ = 1`, each single one counts with the determinant of the other two. -/
theorem exists_isFormulaValue_borromean :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      L.IsBorromeanRings ∧ (∀ f : Fin 3 → ℤ, L.linkingMatrix f = Matrix.diagonal f) ∧
        IsFormulaValue ⟨L, fun _ => 0⟩ 1 ∧ IsFormulaValue ⟨L, fun _ => 1⟩ 1 ∧
        IsFormulaValue ⟨L, ![2, 3, 5]⟩ (-17 / 6) := by
  obtain ⟨L, hL, hB, hlk, h2, h1⟩ := exists_borromeanWord_sublink_isZeta
  have hE : ∀ f : Fin 3 → ℤ, L.linkingMatrix f = Matrix.diagonal f := fun f => by
    ext i j
    by_cases h : i = j
    · simp [Knot.Link.linkingMatrix, h]
    · simp [Knot.Link.linkingMatrix, h, hlk i j h]
  let ζ : Finset (Fin 3) → ℚ := fun J =>
    if J.card = 3 then 1 else if J.card = 2 then 0 else -1 / 24
  have hζ : ∀ J : Finset (Fin 3), J.Nonempty →
      IsZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J) := fun J hJ => by
    have key : ∀ (m : ℕ) (e : Fin m ↪o Fin 3), 0 < m → IsZeta (L.sublink e.toEmbedding)
        (if m = 3 then 1 else if m = 2 then 0 else -1 / 24) := fun m e hm => by
      have hle : m ≤ 3 := by simpa using Fintype.card_le_of_embedding e.toEmbedding
      obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      · simpa using h1 e.toEmbedding
      · simpa using h2 e.toEmbedding
      · simpa using (isZeta_sublink_orderEmb_iff L e rfl 1).2
          (exists_isZeta_borromeanWord.2 L hL)
    exact key _ _ hJ.card_pos
  have hσ : ∀ f : Fin 3 → ℤ, ((Matrix.diagonal f).map (Int.cast : ℤ → ℝ)).signature =
      ((Finset.univ.filter fun i => 0 < f i).card : ℤ) -
        (Finset.univ.filter fun i => f i < 0).card := fun f => by
    rw [Matrix.diagonal_map (by simp), Matrix.signature, Matrix.posInertia_diagonal,
      Matrix.negInertia_diagonal, Fintype.card_subtype, Fintype.card_subtype]
    simp
  have hF : ∀ f ∈ [fun _ => (0 : ℤ), fun _ => 1, ![2, 3, 5]], ∀ J : Finset (Fin 3), J.Nonempty →
      figureEightLinking
          ((Matrix.diagonal f).submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)) =
        if J.card = 1 then ∑ i ∈ J, (f i ^ 2 + 1) else 0 := by
    intro f hf J hJ
    have h8 : ∀ e : Fin 1 → Fin 3, figureEightLinking ((Matrix.diagonal f).submatrix e e) =
        ∑ t, (f (e t) ^ 2 + 1) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> decide +kernel
    have h8' : (∀ e : Fin 2 → Fin 3, Function.Injective e →
        figureEightLinking ((Matrix.diagonal f).submatrix e e) = 0) ∧
        ∀ e : Fin 3 → Fin 3, Function.Injective e →
          figureEightLinking ((Matrix.diagonal f).submatrix e e) = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> decide +kernel
    have key : ∀ (m : ℕ) (e : Fin m ↪o Fin 3), 0 < m →
        figureEightLinking ((Matrix.diagonal f).submatrix e e) =
          if m = 1 then ∑ t, (f (e t) ^ 2 + 1) else 0 := fun m e hm => by
      have hle : m ≤ 3 := by simpa using Fintype.card_le_of_embedding e.toEmbedding
      obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      · simpa using h8 e
      · simpa using h8'.1 e e.injective
      · simpa using h8'.2 e e.injective
    rw [key _ _ hJ.card_pos]
    congr 1
    conv_rhs => rw [← J.map_orderEmbOfFin_univ rfl, Finset.sum_map]
    rfl
  refine ⟨L, hB, hE, ⟨ζ, hζ, ?_⟩, ⟨ζ, hζ, ?_⟩, ⟨ζ, hζ, ?_⟩⟩ <;>
  · simp only [hE, hσ, ζ]
    rw [Finset.sum_congr rfl fun J hJ => by rw [hF _ (by simp) J (Finset.mem_filter.1 hJ).2]]
    decide +kernel

/-- Value. For those rings these are the only values. -/
theorem exists_isFormulaValue_borromean_iff :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      L.IsBorromeanRings ∧ (∀ x, IsFormulaValue ⟨L, fun _ => 0⟩ x ↔ x = 1) ∧
        (∀ x, IsFormulaValue ⟨L, fun _ => 1⟩ x ↔ x = 1) ∧
        ∀ x, IsFormulaValue ⟨L, ![2, 3, 5]⟩ x ↔ x = -17 / 6 := by
  obtain ⟨L, hB, -, h0, h1, h2⟩ := exists_isFormulaValue_borromean
  exact ⟨L, hB, fun x => ⟨fun h => h.unique h0, fun e => e ▸ h0⟩,
    fun x => ⟨fun h => h.unique h1, fun e => e ▸ h1⟩,
    fun x => ⟨fun h => h.unique h2, fun e => e ▸ h2⟩⟩

/-- The two components of a link drawn by the closure of `σ₁⁴` have linking number `2`: its four
crossings are positive and lie between them. -/
theorem linkingNumber_torus {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : Witnesses.torusDiagram.IsDiagramOf Witnesses.torusOrientation K) :
    K.linkingNumber 0 1 = 2 := by
  classical
  have hne : ∀ v, ¬ Witnesses.torusDiagram.componentSetoid (v, 0) (v, 1) := by decide +kernel
  have hs : ∑ v, Witnesses.torusDiagram.sign Witnesses.torusOrientation v = 4 := by decide +kernel
  have h2 := h.sum_sign_mixed_eq
  rw [show (∑ v, if StateCircles.circleSetoid Witnesses.torusDiagram.edge
      Witnesses.torusDiagram.opp (v, 0) (v, 1) then 0 else
        Witnesses.torusDiagram.sign Witnesses.torusOrientation v) = 4 from
      (Finset.sum_congr rfl fun v _ => if_neg (hne v)).trans hs] at h2
  simp [Knot.Link.totalLinkingNumber, Fin.sum_univ_two] at h2
  omega

/-- The product of two rationals whose denominators are prime to `3` is of the same kind. -/
theorem not_three_dvd_den_mul {p q : ℚ} (hp : ¬ 3 ∣ p.den) (hq : ¬ 3 ∣ q.den) :
    ¬ 3 ∣ (p * q).den := fun h =>
  ((Nat.prime_three.dvd_mul).1 (h.trans (Rat.mul_den_dvd p q))).elim hp hq

/-- The sum of two rationals whose denominators are prime to `3` is of the same kind. -/
theorem not_three_dvd_den_add {p q : ℚ} (hp : ¬ 3 ∣ p.den) (hq : ¬ 3 ∣ q.den) :
    ¬ 3 ∣ (p + q).den := fun h =>
  ((Nat.prime_three.dvd_mul).1 (h.trans (Rat.add_den_dvd p q))).elim hp hq

/-- The second derivative of a Laurent polynomial in the square root of the variable has a
denominator prime to `3`. -/
theorem not_three_dvd_den_secondDerivative (Q : LaurentPolynomial ℤ) :
    ¬ 3 ∣ (secondDerivative Q).den := by
  have half : ∀ a : ℤ, ¬ 3 ∣ ((a : ℚ) / 2).den := fun a => by
    rw [div_eq_mul_inv]
    exact not_three_dvd_den_mul (by simp) (by norm_num)
  refine Finset.sum_induction _ (fun q : ℚ => ¬ 3 ∣ q.den)
    (fun _ _ => not_three_dvd_den_add) (by simp) fun a _ => ?_
  refine not_three_dvd_den_mul (not_three_dvd_den_mul (by simp) (half a)) ?_
  rw [sub_eq_add_neg]
  exact not_three_dvd_den_add (half a) (by norm_num)

/-- Value. A two-component link with linking number `2` and framings `1`, `0`: the thirds in
`ζ` of the components and in the figure-eight linking cancel, so the value has a denominator
prime to `3`.  The component with framing `0` counts with the weight `det (1) = 1`, the other
one with the weight `0`, and the figure-eight linking `8` of both enters with the sign `+`. -/
theorem exists_isFormulaValue_two :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (x : ℚ),
      L.toLink.linkingMatrix L.framing = !![1, 2; 2, 0] ∧ IsFormulaValue L x ∧
        ¬ 3 ∣ x.den := by
  classical
  obtain ⟨T, hT⟩ := Witnesses.exists_link_torus
  obtain ⟨K, -, hK⟩ := hT
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
    ⟨K.toSphere, ![1, 0]⟩
  have hE : L.toLink.linkingMatrix L.framing = !![1, 2; 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Knot.Link.linkingMatrix, linkingNumber_torus hK,
        Knot.Link.linkingNumber_symm K 1 0]
  have hz1 : ∀ i : Fin 2, ∃ q : ℚ, ¬ 3 ∣ q.den ∧ ∀ (m : ℕ) (e : Fin m ↪ Fin 2), m = 1 →
      (∀ t, e t = i) → IsZeta (L.toLink.sublink e) (q - 1 / 24) := by
    intro i
    obtain ⟨D, o, hD⟩ := PD.exists_isDiagramOf_link
      (K.sublink (⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2))
    refine ⟨secondDerivative (LinkPoly.symmetrizedAlexander D o) / 2, ?_, ?_⟩
    · rw [div_eq_mul_inv]
      exact not_three_dvd_den_mul (not_three_dvd_den_secondDerivative _) (by norm_num)
    · rintro m e rfl he
      refine ⟨D, o, ?_, Or.inl ⟨rfl, rfl⟩⟩
      obtain rfl : e = ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩ :=
        Function.Embedding.ext he
      exact hD.toSphere
  choose q hq hqz using hz1
  have hz2 : ∀ (m : ℕ) (e : Fin m ↪o Fin 2), m = 2 →
      IsZeta (L.toLink.sublink e.toEmbedding) (-1 / 2) := by
    rintro m e rfl
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have he : e.toEmbedding = Function.Embedding.refl _ := by
      ext j
      have := (e 1).isLt
      fin_cases j <;> simp <;> omega
    rw [he]
    refine ⟨_, _, hK.toSphere, Or.inr ⟨le_rfl, _, Witnesses.isPotentialPolynomial_torus, ?_⟩⟩
    rw [Witnesses.mixedDerivative_torus]
    norm_num
  let ζ : Finset (Fin 2) → ℚ := fun J =>
    if J = {0} then q 0 - 1 / 24 else if J = {1} then q 1 - 1 / 24 else -1 / 2
  have hs : ((Finset.univ : Finset (Finset (Fin 2))).filter (·.Nonempty)) =
      {{0}, {1}, Finset.univ} := by decide
  have hζ : ∀ J : Finset (Fin 2), J.Nonempty →
      IsZeta (L.toLink.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J) := by
    intro J hJ
    have hm : J ∈ ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) :=
      hs ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [ζ, if_true]
      exact hqz 0 _ _ (Finset.card_singleton _) fun t =>
        Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl t)
    · rw [show ζ {1} = q 1 - 1 / 24 from rfl]
      exact hqz 1 _ _ (Finset.card_singleton _) fun t =>
        Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl t)
    · rw [show ζ Finset.univ = -1 / 2 from rfl]
      exact hz2 _ _ (Finset.card_univ.trans (Fintype.card_fin 2))
  refine ⟨L, _, hE, ⟨ζ, hζ, rfl⟩, ?_⟩
  rw [hE, hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have f1 : figureEightLinking ((!![1, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (({1} : Finset (Fin 2)).orderEmbOfFin rfl) (({1} : Finset (Fin 2)).orderEmbOfFin rfl)) = 1
        := by
    decide +kernel
  have h8 : ∀ (m : ℕ) (e : Fin m ↪o Fin 2), m = 2 →
      figureEightLinking ((!![1, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix e e) = 8 := by
    rintro m e rfl
    have h01 : e 0 < e 1 := e.strictMono (by decide)
    have he : (e : Fin 2 → Fin 2) = id := by
      funext j
      have := (e 1).isLt
      fin_cases j <;> simp <;> omega
    rw [he, Matrix.submatrix_id_id, figureEightLinking_two]
    norm_num
  have f2 := h8 _ ((Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl)
    (Finset.card_univ.trans (Fintype.card_fin 2))
  have d0 : ((!![1, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (Subtype.val : {i // i ∉ ({0} : Finset (Fin 2))} → Fin 2) Subtype.val).det = 0 := by
    decide +kernel
  have d1 : ((!![1, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (Subtype.val : {i // i ∉ ({1} : Finset (Fin 2))} → Fin 2) Subtype.val).det = 1 := by
    decide +kernel
  have d2 : ((!![1, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix
      (Subtype.val : {i // i ∉ (Finset.univ : Finset (Fin 2))} → Fin 2) Subtype.val).det = 1 := by
    decide +kernel
  rw [d0, d1, d2, f1, f2, show ζ {1} = q 1 - 1 / 24 from rfl,
    show ζ Finset.univ = -1 / 2 from rfl, Matrix.det_fin_two_of]
  simp only [show (({1} : Finset (Fin 2))).card = 1 from rfl,
    show (Finset.univ : Finset (Fin 2)).card = 2 from rfl]
  generalize ((!![1, 2; 2, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).signature = σ
  have : ∀ r : ℤ, ¬ 3 ∣ ((r : ℚ) / 8).den := fun r => by
    rw [div_eq_mul_inv]
    exact not_three_dvd_den_mul (by simp) (by norm_num)
  convert not_three_dvd_den_add (hq 1) (not_three_dvd_den_add (this (-2)) (this (-4 * σ))) using 2
  push_cast
  ring_nf

/-- Value. The torus link of type `(2, 4)`, two unknots with linking number `2`, has with the
framings `1`, `0` the value `-1/4` and no other: blowing down the first component leaves a lens
space of order four.  The component with framing `0` gives `-1/12` and the pair `-1/2 + 8/24`. -/
theorem exists_isFormulaValue_torus_iff :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      Witnesses.torusDiagram.IsDiagramOfSphere Witnesses.torusOrientation L ∧
        L.linkingMatrix ![1, 0] = !![1, 2; 2, 0] ∧
        ∀ x, IsFormulaValue ⟨L, ![1, 0]⟩ x ↔ x = -1 / 4 := by
  classical
  have hperm : strandPerm Witnesses.torusWord = 1 := by decide +kernel
  have hf : ∀ k : Fin 2, ∃! c : Fin 2, (strandPerm Witnesses.torusWord).SameCycle (id c) k :=
    fun k => ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c hc => by
      rw [hperm] at hc
      exact Equiv.Perm.sameCycle_one.1 hc⟩
  have hK := ClosedBraid.isClosedBraidFrom_closedBraid Witnesses.torusWord id hf
  set K := ClosedBraid.closedBraid Witnesses.torusWord id hf
  have hd : Witnesses.torusDiagram.IsDiagramOf Witnesses.torusOrientation K :=
    IsClosedBraid.isDiagramOf ⟨id, hK⟩
  let E : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 2, 0]
  have hE : K.toSphere.linkingMatrix ![1, 0] = E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Knot.Link.linkingMatrix, linkingNumber_torus hd, Knot.Link.linkingNumber_symm K 1 0]
  -- each component is an unknot
  have h1 : ∀ e : Fin 1 ↪ Fin 2, IsZeta (K.toSphere.sublink e) (-1 / 24) := fun e => by
    rw [← Knot.Link.toSphere_sublink]
    exact isZeta_trivialLink_one
      ((hK.isotopicB_unknot_of_strandPerm_eq e (by rw [hperm]; rfl)).trans
        Knot.trivialLink_one_isotopic_unknot.symm).toSphere
  have h2 : IsZeta K.toSphere (-1 / 2) := (isZeta_torus_iff hd.toSphere _).2 rfl
  let ζ : Finset (Fin 2) → ℚ := fun J => if J.card = 2 then -1 / 2 else -1 / 24
  have hsplit : ∀ (m : ℕ), 0 < m → ∀ (e : Fin m ↪o Fin 2),
      IsZeta (K.toSphere.sublink e.toEmbedding) (if m = 2 then -1 / 2 else -1 / 24) :=
      fun m hm e => by
    have hle : m ≤ 2 := by simpa using Fintype.card_le_of_embedding e.toEmbedding
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · simpa using h1 e.toEmbedding
    · simpa using (isZeta_sublink_orderEmb_iff K.toSphere e rfl _).2 h2
  have hv : IsFormulaValue ⟨K.toSphere, ![1, 0]⟩ (-1 / 4) := by
    refine ⟨ζ, fun J hJ => hsplit _ hJ.card_pos _, ?_⟩
    have hone : ∀ (m : ℕ) (g : Fin m → Fin 2) (a : Fin 2), m = 1 → (∀ t, g t = a) →
        figureEightLinking (E.submatrix g g) = E a a ^ 2 + 1 := by
      rintro m g a rfl hg
      simp [figureEightLinking, cycleWeight, hg, sq]
    have htwo : ∀ (m : ℕ) (g : Fin m → Fin 2), m = 2 → Function.Injective g →
        figureEightLinking (E.submatrix g g) = 8 := by
      rintro m g rfl hg
      revert g
      decide +kernel
    have hσ : (E.map (Int.cast : ℤ → ℝ)).signature = 0 := by
      obtain ⟨hp, hn⟩ := Matrix.posInertia_negInertia_of_card_two_of_det_neg
        (B := E.map (Int.cast : ℤ → ℝ))
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [E]) (Fintype.card_fin 2)
        (by simp [E, Matrix.det_fin_two])
      simp [Matrix.signature, hp, hn]
    have hs : ((Finset.univ : Finset (Finset (Fin 2))).filter (·.Nonempty)) =
        {{0}, {1}, Finset.univ} := by decide
    have d : ∀ J : Finset (Fin 2), J.Nonempty →
        (E.submatrix (Subtype.val : {i // i ∉ J} → Fin 2) Subtype.val).det =
          if J = {0} then 0 else 1 := by
      decide +kernel
    simp only [hE, hσ]
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      d _ (Finset.singleton_nonempty 0), d _ (Finset.singleton_nonempty 1),
      d _ Finset.univ_nonempty,
      hone _ _ 0 (Finset.card_singleton _) fun t =>
        Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl t),
      hone _ _ 1 (Finset.card_singleton _) fun t =>
        Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ rfl t),
      htwo _ _ (Finset.card_univ.trans (Fintype.card_fin 2)) (RelEmbedding.injective _)]
    decide +kernel
  exact ⟨K.toSphere, hd.toSphere, hE, fun x => ⟨fun h => h.unique hv, fun h => h ▸ hv⟩⟩

end Lescop.FormulaSanity

end
