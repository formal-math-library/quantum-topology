/-
The polynomial of the parallels of a link exterior and the Alexander–Conway function.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.Export.Knot.AmbientIsotopy
import Canon.Bridge.Proofs.Lescop.HasZeta
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Piece
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.ParallelSeries
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.ParallelValue
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.ParallelConway.Line
import Canon.Lemmas.SeibergWitten.TorsionSide.SurgeryMatch.ColouredTorsion
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialInversion

/-!
# The polynomial of the parallels and the Alexander–Conway function

Let `z` be the series of the exterior of a link times the factors `λ j - 1` of its parallels, the
classes read on the meridians by `π`, and let `m` be the class of the centres of the piece.
Along every class which is positive on the meridians, one on one of them and zero on no parallel,
centred bands make `z` the Conway polynomial of a cable, the cable rule for torsions makes this
the cofactor of a closed braid of the link, and this is the Alexander–Conway function.  So
`∏ (exp (-2⟨π λ j, s⟩) - 1) * exp ⟨π m, s⟩ * ∇ (exp s)` is, up to one sign, the sum of `z` at the
exponents `-2⟨π c, s⟩`.

## Main results

* `Knot.Link.exists_closedBraid_isotopicB`: a closed braid of a link, numbering kept.
* `SeibergWitten.TorsionSide.BraidExteriors.exists_parallelSeries_conway`: the theorem.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Metric Knot SingularHomology GroupRing AddMonoidAlgebra
open Manifold3.EightResolution (torusAxisFst)
open LaurentPolynomial (T)

noncomputable section

/-- **A closed braid of a link with its numbering**, on a word that is not empty. -/
theorem Knot.Link.exists_closedBraid_isotopicB {m : ℕ} [NeZero m]
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (s : ℕ) (w : List (Fin (s + 1 - 1) × Bool)) (f : Fin m → Fin (s + 1))
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      w ≠ [] ∧ Braid.IsClosedBraidFrom w f C ∧ L.IsotopicB C := by
  obtain ⟨L', hiso, hpos⟩ := L.exists_isotopic_braided
  obtain ⟨N, w, C, hC, ⟨f, hf⟩, hiso'⟩ :=
    Braid.IsBraided.exists_isClosedBraid_upright_isotopic (show Braid.IsBraided L' from hpos)
  have hN : 0 < N := (Nat.zero_le _).trans_lt (f 0).isLt
  obtain ⟨C', hC', hiso''⟩ :=
    hf.exists_isotopic_stabilised ⟨N - 1, by omega⟩ (by simp; omega) true
  exact ⟨N, _, _, C', by simp, hC', hiso.trans (hiso'.toLink.trans hiso'')⟩

namespace SeibergWitten.TorsionSide

open Lescop (lineBracket)

attribute [local instance] TorusSystem.addCommGroupH

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- The class of the parallel of a component. -/
private abbrev lam {n : ℕ} {L : Link (𝓡 3) S3 n} (R : Tube L) (i : Fin n) :
    (linkPiece R o3).H :=
  TorusManifold.classMap (linkPiece R o3) (integralH1.map
    (TorusManifold.torus (linkPiece R o3) i)
    (integralH1.map torusAxisFst integralH1.circleGenerator))

/-- A sign times a power of `t` is a unit. -/
private theorem associated_sign_T_mul (ε : ℤˣ) (k : ℤ) (P : ℤ[T;T⁻¹]) :
    Associated (((ε : ℤ) : ℤ[T;T⁻¹]) * T k * P) P :=
  associated_unit_mul_left _ _ ((ε.isUnit.map (Int.castRingHom ℤ[T;T⁻¹])).mul
    (LaurentPolynomial.isUnit_T k))

/-- The factors of the cable at `t = T²`. -/
private theorem associated_mapDomain_two_listDenominator {n : ℕ} (l : Fin n → ℤ) (e : Fin n → ℕ) :
    Associated (mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
        (listDenominator (List.ofFn fun i => List.replicate (e i) (l i)).flatten))
      (∏ i, (T (l i) - T (-l i)) ^ e i : ℤ[T;T⁻¹]) := by
  rw [listDenominator, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn,
    List.prod_ofFn, map_prod]
  refine Associated.prod _ _ _ fun i _ => ?_
  rw [Function.comp_apply, Function.comp_apply, List.map_replicate, List.prod_replicate, map_pow]
  refine Associated.pow_pow ?_
  rw [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, AddMonoidHom.coe_mulLeft,
    show (single (2 * l i) 1 : ℤ[T;T⁻¹]) - 1 = T (l i) * (T (l i) - T (-l i)) by
      rw [mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, two_mul,
        add_neg_cancel, LaurentPolynomial.T_zero]
      rfl]
  exact associated_unit_mul_left _ _ (LaurentPolynomial.isUnit_T _)

/-- **The Conway polynomial of a cable and the cofactor of a braid of the link.** -/
private theorem exists_cable_conway_eq_cofactor {n : ℕ} [NeZero n] {L : Link (𝓡 3) S3 n}
    (R : Tube L) (hR : R.PreservesOrientation o3) {N : ℕ} {w : List (Fin (N + 1 - 1) × Bool)}
    (hw : w ≠ []) {f : Fin n → Fin (N + 1)}
    {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hB : Braid.IsClosedBraidFrom w f B)
    (hiso : L.IsotopicB B.toSphere) {lab : Fin (N + 1) → Fin n}
    (hlab : ∀ k, (Braid.strandPerm w).SameCycle (f (lab k)) k) (a : Fin n → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hq : a (lab (Fin.last N)) = 1)
    (hl : ∀ i, ∑ j, L.linkingMatrix (fun l => (R.corePair l).sphereLinkingNumber 0 1) i j *
      (a j : ℤ) ≠ 0) :
    ∃ (r : ℕ) (β : Braid.BraidGroup (r + 1)) (C : Braid.ClosureTube β),
      (R.cableTube a).SameExterior C.tube ∧
      ∃ v : ℤ[T;T⁻¹]ˣ, Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (Burau.conwayPolynomial β) =
        v * (∏ i, (T (∑ j, L.linkingMatrix (fun l => (R.corePair l).sphereLinkingNumber 0 1) i j *
            (a j : ℤ)) - T (-∑ j, L.linkingMatrix
              (fun l => (R.corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ))) ^ (a i - 1)) *
          mapDomain (fun k : ℤ => 2 * k) ((Alexander.multiMatrix (Braid.artinRelator w)
            (FreeGroup.lift fun s => Multiplicative.ofAdd ((a (lab s) : ℕ) : ℤ))).adjugate
              (Fin.last N) (Fin.last N)) := by
  let θ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
  have hθ : Function.Injective θ := IsFractionRing.injective _ _
  obtain ⟨r, β, C, τA, τL, hsame, ⟨ε₁, k₁, h₁⟩, ⟨ε₂, k₂, h₂⟩, hpush⟩ :=
    exists_braid_cable_torsion R hR a ha hl θ hθ
  obtain ⟨ε₃, k₃, h₃⟩ := R.exists_isModelTorsion_eq_cofactor hR hw hB hiso
    (fun i => (a i : ℤ)) hlab (Fin.last N) (by exact_mod_cast hq) θ hθ hpush
  refine ⟨r, β, C, hsame, ?_⟩
  set den : ℤ[T;T⁻¹] := listDenominator (List.ofFn fun i => List.replicate (a i - 1)
    (∑ j, L.linkingMatrix (fun l => (R.corePair l).sphereLinkingNumber 0 1) i j *
      (a j : ℤ))).flatten with hden
  set cof : ℤ[T;T⁻¹] := (Alexander.multiMatrix (Braid.artinRelator w)
    (FreeGroup.lift fun s => Multiplicative.ofAdd ((a (lab s) : ℕ) : ℤ))).adjugate
      (Fin.last N) (Fin.last N) with hcof
  have h : ((ε₁ : ℤ) : ℤ[T;T⁻¹]) * T k₁ * Burau.alexander β =
      ((ε₂ : ℤ) : ℤ[T;T⁻¹]) * T k₂ * den * (((ε₃ : ℤ) : ℤ[T;T⁻¹]) * T k₃ * cof) := hθ (by
    simp only [map_mul, map_intCast]
    rw [← h₁, ← h₃, h₂]
    ring)
  have halex : Associated (Burau.alexander β) (den * cof) :=
    (associated_sign_T_mul ε₁ k₁ _).symm.trans (h ▸
      (associated_sign_T_mul ε₂ k₂ _).mul_mul (associated_sign_T_mul ε₃ k₃ _))
  obtain ⟨v₀, hv₀⟩ := Burau.exists_unit_mapDomain_alexander_eq_aeval_conwayPolynomial β
  let dbl := mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))
  have hdbl : ∀ P : ℤ[T;T⁻¹], dbl P = mapDomain (fun k : ℤ => 2 * k) P := fun P => rfl
  have hall : Associated (Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) (Burau.conwayPolynomial β))
      ((∏ i, (T (∑ j, L.linkingMatrix (fun l => (R.corePair l).sphereLinkingNumber 0 1) i j *
            (a j : ℤ)) - T (-∑ j, L.linkingMatrix
              (fun l => (R.corePair l).sphereLinkingNumber 0 1) i j * (a j : ℤ))) ^ (a i - 1)) *
        dbl cof) := by
    refine ((associated_unit_mul_left _ _ v₀.isUnit).symm.trans
      (Associated.of_eq (hv₀.symm.trans (hdbl _).symm))).trans ?_
    refine (halex.map dbl).trans ?_
    rw [map_mul]
    exact (associated_mapDomain_two_listDenominator _ _).mul_right _
  obtain ⟨v, hv⟩ := hall.symm
  exact ⟨v, by rw [← hv, hdbl, mul_comm _ (v : ℤ[T;T⁻¹]), ← mul_assoc]⟩

/-- The polynomial of a link and the last cofactor of the Fox matrix of its closed braid along a
line. -/
private theorem exists_minor_eq {M : Canon.Link}
    {p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)}
    {φ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, Canon.IsFraming (M.curve i) (φ i)} {N : ℕ} {w : Canon.BraidWord (N + 1)}
    {c : Fin (N + 1) → Fin M.numComponents}
    (hp : M.IsAlexanderConwayFunction (Canon.alexanderConwayValue p))
    (hc : Canon.BraidGroup.IsLabelledClosure (Canon.BraidGroup.ofWord w) ⟨M, φ, hφ⟩ c)
    {εp : ℤˣ} (hsym : Canon.negExponents p = (εp : ℤ) • p) (a : Fin M.numComponents → ℕ)
    (hq : a (c (Fin.last N)) = 1) :
    Canon.negExponents (mapDomain (fun v => ∑ i, v i * (a i : ℚ)) p) =
        (εp : ℤ) • mapDomain (fun v => ∑ i, v i * (a i : ℚ)) p ∧
      ∃ (x : ℚ) (η : ℤˣ), mapDomain (fun v => ∑ i, v i * (a i : ℚ)) p * lineBracket 1 =
        (η : ℤ) • (single x 1 * mapDomainRingHom ℤ (Int.castAddHom ℚ)
          ((Alexander.multiMatrix (Braid.artinRelator w)
            (FreeGroup.lift fun s => Multiplicative.ofAdd ((a (c s) : ℕ) : ℤ))).adjugate
              (Fin.last N) (Fin.last N)) *
          ∏ i ∈ if M.numComponents = 1 then Finset.univ else ∅, lineBracket (((a i : ℤ) : ℚ))) := by
  let G : (Fin M.numComponents → ℚ) →+ ℚ :=
    { toFun := fun v => ∑ i, v i * (a i : ℚ)
      map_zero' := by simp
      map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib] }
  have hneg : ∀ P : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ),
      mapDomainRingHom ℤ G (Canon.negExponents P) =
        Canon.negExponents (mapDomainRingHom ℤ G P) := fun P => by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v r =>
      rw [Canon.negExponents_single, mapDomainRingHom_apply, mapDomain_single,
        mapDomainRingHom_apply, mapDomain_single, Canon.negExponents_single, map_neg]
  have hnegp : Canon.negExponents (mapDomainRingHom ℤ G p) =
      (εp : ℤ) • mapDomainRingHom ℤ G p := by
    rw [← hneg, hsym, map_zsmul]
  refine ⟨hnegp, ?_⟩
  obtain ⟨x, hx⟩ := hp.exists_mapDomain_mul_eq_adjugate hc fun i => -(a i : ℤ)
  have hL : ∀ r : ℚ, lineBracket (-r) = -lineBracket r := fun r => by
    simp [lineBracket, neg_div]
  have hfun : (fun v : Fin M.numComponents → ℚ => ∑ i, v i * ((-(a i : ℤ) : ℤ) : ℚ)) =
      G ∘ Neg.neg := funext fun v => by simp [G]
  have hP : mapDomain (fun v => ∑ i, v i * ((-(a i : ℤ) : ℤ) : ℚ)) p =
      (εp : ℤ) • mapDomainRingHom ℤ G p := by
    rw [← map_zsmul, ← hsym, hfun]
    exact AddMonoidAlgebra.ext Finsupp.mapDomain_comp
  rw [hP, show lineBracket (((-(a (c (Fin.last N)) : ℤ) : ℤ)) : ℚ) = -lineBracket 1 by
    rw [hq, ← hL]; norm_num] at hx
  refine ⟨x, -εp * (-1) ^ N * (if M.numComponents = 1 then (-1) ^ M.numComponents else 1), ?_⟩
  simp only [neg_neg, Int.cast_neg, hL] at hx
  rw [smul_mul_assoc, mul_neg, smul_neg, neg_eq_iff_eq_neg] at hx
  have h := congrArg ((εp : ℤ) • ·) hx
  simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h
  refine h.trans ?_
  split_ifs
  · rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  · rw [Finset.prod_empty]
    simp only [zsmul_eq_mul]
    push_cast
    ring

/-- The two sums of exponentials along a line of weights `a`. -/
private theorem mapDomain_line {n : ℕ} {H : Type*} [AddCommGroup H] (π : H →+ (Fin n → ℤ))
    (lamv : Fin n → H) (m : H) (z : AddMonoidAlgebra ℤ H) (p : AddMonoidAlgebra ℤ (Fin n → ℚ))
    (Ks : Finset (Fin n)) (a : Fin n → ℕ) (l : Fin n → ℤ)
    (hl : ∀ j, ∑ i, π (lamv j) i * (a i : ℤ) = l j) :
    mapDomain (fun v => ∑ i, v i * (a i : ℚ))
        (single ((1 / 2 : ℚ) •
            ((AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π) (m - ∑ j, lamv j)) 1 *
          mapDomainRingHom ℤ ((AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π) z *
          ∏ i ∈ Ks, Lescop.bracket (Pi.single i 1)) =
        halfHom (T (∑ i, π m i * (a i : ℤ) - ∑ j, l j) *
          mapDomain (fun k : ℤ => 2 * k) (mapDomain (fun x => ∑ i, π x i * (a i : ℤ)) z)) *
            ∏ i ∈ Ks, lineBracket ((a i : ℤ) : ℚ) ∧
      mapDomain (fun v => ∑ i, v i * (a i : ℚ)) ((∏ j, Lescop.bracket
          (((AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π) (lamv j))) * p) =
        (∏ j, lineBracket (l j : ℚ)) * mapDomain (fun v => ∑ i, v i * (a i : ℚ)) p := by
  classical
  let G : (Fin n → ℚ) →+ ℚ :=
    { toFun := fun v => ∑ i, v i * (a i : ℚ)
      map_zero' := by simp
      map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib] }
  let castπ : H →+ (Fin n → ℚ) := (AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π
  have hGc : ∀ x, G (castπ x) = ((∑ i, π x i * (a i : ℤ) : ℤ) : ℚ) := fun x => by
    simp [G, castπ]
  have hbr : ∀ x : Fin n → ℚ,
      mapDomainRingHom ℤ G (Lescop.bracket x) = lineBracket (G x) := fun x => by
    have hh : G ((2 : ℚ)⁻¹ • x) = G x / 2 := by
      simp [G, Finset.mul_sum, div_eq_inv_mul, mul_assoc]
    rw [Lescop.bracket, map_sub, lineBracket, ← hh]
    simp [map_neg]
  refine ⟨?_, ?_⟩
  · show mapDomainRingHom ℤ G _ = _
    rw [map_mul, map_mul, map_mul, map_prod]
    congr 1
    · congr 1
      · rw [mapDomainRingHom_apply, mapDomain_single, T, halfHom_single]
        congr 1
        rw [show G ((1 / 2 : ℚ) • castπ (m - ∑ j, lamv j)) = G (castπ (m - ∑ j, lamv j)) / 2 by
          simp [G, Finset.mul_sum, div_eq_inv_mul, mul_assoc], hGc]
        congr 2
        simp only [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, sub_mul, Finset.sum_mul,
          Finset.sum_sub_distrib, ← hl]
        rw [Finset.sum_comm]
      · induction z using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add, map_add, hx, hy, mapDomain_add, mapDomain_add, map_add]
        | single x r =>
          simp only [mapDomainRingHom_apply, mapDomain_single, halfHom_single]
          exact congrArg (fun y => single y r) ((hGc x).trans (by push_cast; ring))
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hbr]
      simp [G, Pi.single_apply]
  · show mapDomainRingHom ℤ G _ = _
    rw [map_mul, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [hbr, hGc, hl]

open Complex in
/-- The evaluation of the two sums of exponentials. -/
private theorem eval_line {n : ℕ} {H : Type*} [AddCommGroup H] (π : H →+ (Fin n → ℤ))
    (lamv : Fin n → H) (m : H) (z : AddMonoidAlgebra ℤ H) {p : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    {σ : ℤˣ}
    (hσ : single ((1 / 2 : ℚ) •
            ((AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π) (m - ∑ j, lamv j)) 1 *
          mapDomainRingHom ℤ ((AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π) z *
          ∏ i ∈ (if n = 1 then Finset.univ else ∅), Lescop.bracket (Pi.single i 1) =
        (σ : ℤ) • ((∏ j, Lescop.bracket
          (((AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π) (lamv j))) * p))
    {s : Fin n → ℂ}
    (hneg : Canon.alexanderConwayValue p (-s) = (-1) ^ n * Canon.alexanderConwayValue p s)
    (hs : ∀ j, exp (2 * s j) ≠ 1) :
    (∏ j, (exp (-(2 * ∑ i, (π (lamv j) i : ℂ) * s i)) - 1)) *
        (exp (∑ i, (π m i : ℂ) * s i) * Canon.alexanderConwayValue p s) =
      ((((-1) ^ n * σ : ℤˣ) : ℤ) : ℂ) * z.coeff.sum fun c r =>
        (r : ℂ) * exp (-(2 * ∑ i, (π c i : ℂ) * s i)) := by
  classical
  let castπ : H →+ (Fin n → ℚ) := (AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π
  have hd : ∀ u : Fin n → ℂ,
      Canon.squaresHom u (∏ i ∈ (if n = 1 then Finset.univ else ∅),
          Lescop.bracket (Pi.single i 1)) =
        if n = 1 then ∏ j, (exp (u j) - exp (-u j)) else 1 := fun u => by
    split_ifs with h1 <;>
      simp [Canon.squaresHom_bracket, Pi.single_apply, apply_ite (Rat.cast (K := ℂ))]
  have hden : (if n = 1 then ∏ j, (exp ((-s) j) - exp (-(-s) j)) else 1) ≠ 0 := by
    split_ifs
    · refine Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 fun h => hs j ?_
      rw [two_mul, exp_add]
      nth_rewrite 1 [show exp (s j) = exp (-s j) by simpa using h.symm]
      rw [← exp_add, neg_add_cancel, exp_zero]
    · exact one_ne_zero
  have hsum : Canon.squaresHom (-s) (mapDomainRingHom ℤ castπ z) =
      z.coeff.sum fun c r => (r : ℂ) * exp (-(2 * ∑ i, (π c i : ℂ) * s i)) := by
    rw [mapDomainRingHom_apply, Canon.squaresHom_apply, AddMonoidAlgebra.mapDomain,
      AddMonoidAlgebra.coeff_ofCoeff,
      Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring]
    simp [castπ]
  have hev := congrArg (Canon.squaresHom (-s)) hσ
  simp only [map_mul, hd, Canon.squaresHom_single, map_prod,
    Canon.squaresHom_bracket, zsmul_eq_mul, map_intCast] at hev
  rw [hsum] at hev
  rw [Canon.alexanderConwayValue_eq_squaresHom, div_eq_iff hden] at hneg
  -- the monomials of the parallels
  have hcast : ∀ x, ∑ i, ((castπ x i : ℚ) : ℂ) * (-s) i = -∑ i, (π x i : ℂ) * s i := fun x => by
    simp [castπ, ← Finset.sum_neg_distrib]
  have hfac : ∀ j, exp (∑ i, ((castπ (lamv j) i : ℚ) : ℂ) * (-s) i) -
      exp (-∑ i, ((castπ (lamv j) i : ℚ) : ℂ) * (-s) i) =
        exp (∑ i, (π (lamv j) i : ℂ) * s i) *
          (exp (-(2 * ∑ i, (π (lamv j) i : ℂ) * s i)) - 1) := fun j => by
    rw [hcast, neg_neg, mul_sub, ← exp_add, mul_one]
    ring_nf
  have hmono : 2 * ∑ i, ((((1 / 2 : ℚ) • castπ (m - ∑ j, lamv j)) i : ℚ) : ℂ) * (-s) i =
      ∑ j, ∑ i, (π (lamv j) i : ℂ) * s i - ∑ i, (π m i : ℂ) * s i := by
    rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [castπ]
    ring_nf
    rw [Finset.sum_mul]
    simp [mul_comm]
  rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib, ← exp_sum, hmono,
    exp_sub] at hev
  set A := ∑ j, ∑ i, (π (lamv j) i : ℂ) * s i
  set S₂ := z.coeff.sum fun c r => (r : ℂ) * exp (-(2 * ∑ i, (π c i : ℂ) * s i))
  set Dn := if n = 1 then ∏ j, (exp ((-s) j) - exp (-(-s) j)) else 1
  set Pr := ∏ j, (exp (-(2 * ∑ i, (π (lamv j) i : ℂ) * s i)) - 1)
  have hM : exp (∑ i, (π m i : ℂ) * s i) ≠ 0 := exp_ne_zero _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hM, hneg] at hev
  refine mul_left_cancel₀ (mul_ne_zero (exp_ne_zero A) hden) ?_
  have h2 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have h3 : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  push_cast
  linear_combination (-((σ : ℤ) : ℂ) * (-1) ^ n) * hev -
    (exp A * Dn * Pr * exp (∑ i, (π m i : ℂ) * s i) * Canon.alexanderConwayValue p s) *
      ((σ : ℤ) * (σ : ℤ) * h2 + h3)

variable {K : Comparison} {J : Valuation (geometricSystem K)} {Z : Centring (geometricSystem K)}

open Complex in
/-- **The polynomial of the parallels is the Alexander–Conway function.**  With centred bands,
the braid exteriors and a centre given by the class `m`, there is a sign `σ` such that the
polynomial `z` of the parallels, read on the meridians by `π` at the exponents `-2⟨·, s⟩`, is
`σ * ∏ (exp (-2⟨π λ j, s⟩) - 1) * exp ⟨π m, s⟩` times the Alexander–Conway function. -/
theorem BraidExteriors.exists_parallelSeries_conway (B : BraidExteriors J)
    (hB : ∀ x, B.centre x = Z.centre (B.piece x) (B.cls x)) {b₁ : ℤ} {ε₁ : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b₁ (ε₁ : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b₁ = 1)
    (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
      [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
        ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
        ∀ b : K.Base E, ∃ (b₂ : K.Base P) (bM : K.Base M) (s : M.H) (σ : ℤˣ),
          K.IsGlueComparison b b₂ bM f s σ)
    (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
      (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) → ∀ (b : K.Base P) (φ : P.H →+ ℤ),
        φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
        ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong (K.piece P b) φ =
          ⇑(single e (ε : ℤ) *
            (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
            AddMonoidAlgebra ℤ ℤ).coeff ∧
          Z.centre (K.piece P b) φ +
            (2 * e + φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) = 0)
    (hinv : ∀ E M, IsEndMatchingInvariant J Z E M)
    (hexterior : ∀ (x : Σ n, Braid.BraidGroup n) (C : BraidClosure x),
      ∃ (bC : K.Base (BraidClosure.exterior ⟨x, C⟩)) (ν : ℤˣ),
        Z.value J (B.piece x) (B.cls x) = HahnSeries.single 0 (ν : ℤ) *
          Z.value J (K.piece (BraidClosure.exterior ⟨x, C⟩) bC)
            (BraidClosure.meridianClass ⟨x, C⟩))
    {n : ℕ} [NeZero n] {L : Link (𝓡 3) S3 n} (R : Tube L) (hR : R.PreservesOrientation o3)
    {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsotopicB L₀.toSphere)
    {F : (Fin n → ℂ) → ℂ} (hF : L₀.toPeriodOne.IsAlexanderConwayFunction F)
    (φ : Fin n → TorusDiffeomorph) (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
    (b : K.Base ((linkPiece R o3).reparam φ))
    (π : (linkPiece R o3).H →+ (Fin n → ℤ)) (hπ : ∀ i, π (R.pieceMeridian i) = Pi.single i 1)
    (m : (linkPiece R o3).H)
    (hm : ∀ c : (linkPiece R o3).H →+ ℤ, ((linkPiece R o3).reparam φ).IsAdmissible c →
      Z.centre (K.piece ((linkPiece R o3).reparam φ) b) c = c m) :
    ∃ (σ : ℤˣ) (z : AddMonoidAlgebra ℤ (linkPiece R o3).H),
      (∀ c : (linkPiece R o3).H →+ ℤ,
        (∀ i : Fin n, c ((linkPiece R o3).classMap (integralH1.map ((linkPiece R o3).torus i)
          (integralH1.map torusAxisFst integralH1.circleGenerator))) ≠ 0) →
        IsFiniteBelow c (J.series (K.piece ((linkPiece R o3).reparam φ) b) c) ∧
        seriesAction (∏ i : Fin n, (single ((linkPiece R o3).classMap (integralH1.map
            ((linkPiece R o3).torus i) (integralH1.map torusAxisFst integralH1.circleGenerator))) 1
              - 1))
          (J.series (K.piece ((linkPiece R o3).reparam φ) b) c) = ⇑z.coeff) ∧
      ∀ s : Fin n → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
        (∏ j, (exp (-(2 * ∑ i, (π ((linkPiece R o3).classMap (integralH1.map
            ((linkPiece R o3).torus j) (integralH1.map torusAxisFst integralH1.circleGenerator)))
              i : ℂ) * s i)) - 1)) * (exp (∑ i, (π m i : ℂ) * s i) * F s) =
          ((σ : ℤ) : ℂ) * z.coeff.sum fun c r =>
            (r : ℂ) * exp (-(2 * ∑ i, (π c i : ℂ) * s i)) := by
  classical
  let lk := L.linkingMatrix fun l => (R.corePair l).sphereLinkingNumber 0 1
  -- classes on the meridians
  let dot : (Fin n → ℕ) → (Fin n → ℤ) →+ ℤ := fun a =>
    { toFun := fun v => ∑ i, v i * (a i : ℤ)
      map_zero' := by simp
      map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib] }
  have hmer : ∀ (a : Fin n → ℕ) i, dot a (π (R.pieceMeridian i)) = a i := fun a i => by
    simp [dot, hπ, Pi.single_apply]
  have hpar : ∀ (a : Fin n → ℕ) j, dot a (π (lam R j)) = ∑ i, lk j i * (a i : ℤ) := fun a j => by
    obtain ⟨c, hc, hc'⟩ := exists_linkPiece_hom (T := R) (o := o3) hR fun i => (a i : ℤ)
    have he : (dot a).comp π = c := R.hom_ext_pieceMeridian fun i => by
      rw [AddMonoidHom.comp_apply, hmer, R.pieceMeridian_eq]
      exact (hc i).symm
    exact (DFunLike.congr_fun he (lam R j)).trans ((hc' j).trans (by simp [lk]))
  -- the degenerate case
  by_cases hdeg : ∃ j, π (lam R j) = 0
  · obtain ⟨j, hj⟩ := hdeg
    refine ⟨1, 0, fun c hc => absurd ?_ (hc j), fun s hs => ?_⟩
    · obtain ⟨C, hC⟩ : ∃ C : (Fin n → ℤ) →+ ℤ, ∀ i, C (Pi.single i 1) = c (R.pieceMeridian i) :=
        ⟨{ toFun := fun v => ∑ i, v i * c (R.pieceMeridian i)
           map_zero' := by simp
           map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib] },
          fun i => by simp [Pi.single_apply]⟩
      have he : C.comp π = c := R.hom_ext_pieceMeridian fun i => by
        rw [AddMonoidHom.comp_apply, hπ, hC]
      exact (DFunLike.congr_fun he (lam R j)).symm.trans
        ((congrArg C hj).trans (map_zero C))
    · refine (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _).trans (by simp)
      simp [hj]
  push Not at hdeg
  obtain ⟨z, hz⟩ := exists_parallelSeries (K := K) (J := J) hglue
    (fun P F hF b φ h => let ⟨e, ε, h₁, _⟩ := hpants P F hF b φ h; ⟨e, ε, h₁⟩) R φ hφ b
  -- the braid of the link
  obtain ⟨N, w, f, C₀, hw, hC₀, hiso⟩ := L₀.exists_closedBraid_isotopicB
  obtain ⟨v, hv, lab, hlab, hclosure, -⟩ := hC₀.exists_isLabelledClosure
  have hn : L₀.toPeriodOne.numComponents ≠ 0 := NeZero.ne n
  obtain ⟨p, hp, -, rfl⟩ : ∃ p : AddMonoidAlgebra ℤ (Fin n → ℚ),
      L₀.toPeriodOne.IsSymmetrisedAlexanderPolynomial p ∧
      (n = 1 → (p.coeff.sum fun _ c => c) = 1) ∧ F = Canon.alexanderConwayValue p := hF.1.2
  obtain ⟨FC, hFC⟩ := C₀.toPeriodOne.exists_isAlexanderConwayFunction hn
  obtain ⟨p', -, -, rfl⟩ : ∃ p' : AddMonoidAlgebra ℤ (Fin n → ℚ),
      C₀.toPeriodOne.IsSymmetrisedAlexanderPolynomial p' ∧
      (n = 1 → (p'.coeff.sum fun _ c => c) = 1) ∧ FC = Canon.alexanderConwayValue p' := hFC.1.2
  obtain ⟨ψ, hψ⟩ := Export.exists_ambientIsotopy_of_isotopicB hiso
  obtain rfl : p = p' := (Canon.Link.IsAlexanderConwayFunction.eq_mapDomain_of_isotopy
    (M := L₀.toPeriodOne) (M' := C₀.toPeriodOne) (Equiv.refl (Fin n)) ψ (fun _ => .id) hψ
    hF hFC).trans (AddMonoidAlgebra.ext Finsupp.mapDomain_id)
  obtain ⟨εp, hsym⟩ : ∃ εp : ℤˣ, Canon.negExponents p = (εp : ℤ) • p := by
    obtain ⟨x, χ, -, -, h | h⟩ := hp
    · exact ⟨1, by rw [Units.val_one, one_smul]; exact h⟩
    · exact ⟨-1, by rw [Units.val_neg, Units.val_one, neg_one_smul]; exact h⟩
  -- the two sums of exponentials
  let castπ : (linkPiece R o3).H →+ (Fin n → ℚ) :=
    (AddMonoidHom.compLeft (Int.castAddHom ℚ) (Fin n)).comp π
  let Ks : Finset (Fin n) := if n = 1 then Finset.univ else ∅
  let P : AddMonoidAlgebra ℤ (Fin n → ℚ) :=
    single ((1 / 2 : ℚ) • castπ (m - ∑ j, lam R j)) 1 * mapDomainRingHom ℤ castπ z *
      ∏ i ∈ Ks, Lescop.bracket (Pi.single i 1)
  let Q : AddMonoidAlgebra ℤ (Fin n → ℚ) := (∏ j, Lescop.bracket (castπ (lam R j))) * p
  let q := lab (Fin.last N)
  have hV : (0 : Fin n → ℚ) ∉ Finset.univ.image fun j => castπ (lam R j) := fun h => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact hdeg j (funext fun i => by simpa [castπ] using congrFun hj i)
  have hPQ : P = Q ∨ P = -Q := eq_or_eq_neg_of_lines q hV fun a haq ha hVa => by
    let G : (Fin n → ℚ) →+ ℚ :=
      { toFun := fun v => ∑ i, v i * (a i : ℚ)
        map_zero' := by simp
        map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib] }
    let c := (dot a).comp π
    have hGc : ∀ x, G (castπ x) = (c x : ℚ) := fun x => by simp [G, c, dot, castπ]
    have hl : ∀ j, ∑ i, lk j i * (a i : ℤ) ≠ 0 := fun j h => by
      refine hVa _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) ?_
      show G (castπ (lam R j)) = 0
      rw [hGc]
      exact_mod_cast (hpar a j).trans h
    have hadm : ((linkPiece R o3).reparam φ).IsAdmissible c :=
      (TorusManifold.isAdmissible_reparam_iff (linkPiece R o3) φ c).2
        (R.isAdmissible_of_pieceMeridian c fun i => by
          show dot a (π (R.pieceMeridian i)) ≠ 0
          rw [hmer]
          exact_mod_cast Nat.one_le_iff_ne_zero.1 (ha i))
    have hc : ∀ j, c (lam R j) ≠ 0 := fun j => (hpar a j).trans_ne (hl j)
    obtain ⟨r, β, Cβ, hsame, hcof⟩ := exists_cable_conway_eq_cofactor R hR hw hC₀
      (hL.trans hiso.toSphere) hlab a ha haq hl
    obtain ⟨σ, hσ⟩ := B.exists_parallel_conway_eq hB hsolid hcentre hglue hpants hinv hexterior R
      hR φ hφ b m z ha hl c (hm c hadm) (hmer a) (hpar a) (hz c hc).1 (hz c hc).2 β Cβ hsame
    obtain ⟨hR', x, η, hminor⟩ := exists_minor_eq hFC hclosure hsym a haq
    have h := line_eq_or_eq_neg (a := fun i => (a i : ℤ)) hl (fun i => a i - 1) Ks hσ hcof hR'
      hminor
    obtain ⟨hGP, hGQ⟩ := mapDomain_line π (lam R) m z p Ks a (fun j => ∑ i, lk j i * (a i : ℤ))
      (hpar a)
    simp only [P, Q, castπ, Ks] at hGP hGQ ⊢
    rw [hGP, hGQ]
    exact h
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, P = (σ : ℤ) • Q := by
    rcases hPQ with h | h
    · exact ⟨1, by rw [h, Units.val_one, one_smul]⟩
    · exact ⟨-1, by rw [h, Units.val_neg, Units.val_one, neg_one_smul]⟩
  refine ⟨(-1) ^ n * σ, z, hz, fun s hs => ?_⟩
  exact eval_line π (lam R) m z hσ ((hF.apply_neg s :)) hs

end SeibergWitten.TorsionSide

end
