import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.CategorificationMap
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.DownwardKLR
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Powers
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.SerreGeneral
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# The quantum Serre relations in the Grothendieck group

A degree preserving action of the KLR algebra on sequences carries the split complex of divided
powers to summands of the sequences `i^a j i^b`. Each sequence is `[a]! [b]!` times such a summand
in the Grothendieck group, and the alternating sum of the summands vanishes.

## Main statements

* `Canon.CategorifiedQuantumGroup.serreHolds_pos`,
  `Canon.CategorifiedQuantumGroup.serreHolds_neg`.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu : X}
  {ν : I →₀ ℕ}

namespace CategorifiedQuantumGroup

open TwoPresentation KLR
open GradedTwoQuiver hiding degree source target
open scoped Classical

section action

variable {π : Seq ν → SignedSequence I}
  (Φ : KLRAlgebra P ν →ₐ[k] (presentation R P).PathRing lam π)

/-- The image of `r` has `a` as its only entry, at `(s, t)`. -/
def IsEntry (r : KLRAlgebra P ν) (s t : Seq ν) (a : (quiver R).DiagramAlgebra k) : Prop :=
  ∃ ha : a ∈ (quiver R).diagrams k (π s) (π t), Φ r = PathRing.mk (PathRing.single s t a ha)

variable {Φ} {r r' r'' : KLRAlgebra P ν} {s t u : Seq ν}
  {a b c : (quiver R).DiagramAlgebra k}

lemma IsEntry.congr_mul (ha : IsEntry Φ r s t a) (hb : IsEntry Φ r' t u b)
    (hc : IsEntry Φ r'' s u c) (h : r * r' = r'') :
    (presentation R P).Congr lam (π s) (π u) (a * b) c := by
  obtain ⟨ha, ea⟩ := ha
  obtain ⟨hb, eb⟩ := hb
  obtain ⟨hc, ec⟩ := hc
  refine (PathRing.mk_single_eq_iff (S := presentation R P) (lam := lam) (π := π) (s := s) (t := u)
    (a := a * b) (b := c) (mul_mem_diagrams ha hb) hc).1 ?_
  refine Eq.trans ?_ ((congrArg Φ h).trans ec)
  rw [map_mul, ea, eb, ← map_mul, PathRing.single_mul_single]

lemma IsEntry.congr_mul_zero (ha : IsEntry Φ r s t a) (hb : IsEntry Φ r' t u b)
    (h : r * r' = 0) : (presentation R P).Congr lam (π s) (π u) (a * b) 0 :=
  ha.congr_mul hb ⟨Submodule.zero_mem _, by
    rw [map_zero]
    exact ((congrArg PathRing.mk (Subtype.ext (Matrix.single_zero s u))).trans (map_zero _)).symm⟩ h

lemma IsEntry.congr_add (ha : IsEntry Φ r s t a) (hb : IsEntry Φ r' s t b)
    (hc : IsEntry Φ r'' s t c) (h : r + r' = r'') :
    (presentation R P).Congr lam (π s) (π t) (a + b) c := by
  obtain ⟨ha, ea⟩ := ha
  obtain ⟨hb, eb⟩ := hb
  obtain ⟨hc, ec⟩ := hc
  refine (PathRing.mk_single_eq_iff (S := presentation R P) (lam := lam) (π := π) (s := s) (t := t)
    (a := a + b) (b := c) (add_mem ha hb) hc).1 ?_
  refine Eq.trans ?_ ((congrArg Φ h).trans ec)
  rw [map_add, ea, eb, ← map_add]
  exact congrArg _ (Subtype.ext (Matrix.single_add s t a b))

lemma IsEntry.corner_eq (ha : IsEntry Φ r s s a) (hm : a ∈ (quiver R).diagrams k (π s) (π s)) :
    PathRing.corner s (Φ r) = (presentation R P).toEndRing lam (π s) ⟨a, hm⟩ := by
  obtain ⟨ha, ea⟩ := ha
  rw [ea, PathRing.corner_mk_single]

variable (he : ∀ s, Φ (e P s) = PathRing.unit s)
  (hdeg : ∀ {n r}, r ∈ degreePiece P ν n →
    Φ r ∈ PathRing.homogeneous (S := presentation R P) n)
include he hdeg

/-- A homogeneous element between two sequences has a homogeneous entry. -/
lemma exists_isEntry {n : ℤ} (hr : r ∈ degreePiece P ν n) (hs : e P s * r = r)
    (ht : r * e P t = r) :
    ∃ a ∈ (quiver R).homogeneousDiagrams k lam (π s) (π t) n, IsEntry Φ r s t a := by
  obtain ⟨a, ha, e'⟩ := PathRing.exists_single_of_mem_homogeneous (hdeg hr) s t
  refine ⟨a, ha, homogeneousDiagrams_le _ _ _ _ ha, ?_⟩
  rw [← e', ← he, ← he, ← map_mul, ← map_mul, hs, ht]

omit hdeg in
lemma corner_map_mul (hr : Commute (e P s) r) :
    PathRing.corner s (Φ (r * r')) = PathRing.corner s (Φ r) * PathRing.corner s (Φ r') := by
  rw [map_mul, PathRing.corner_mul_left]
  rw [← he]
  exact hr.map Φ

omit hdeg in
lemma corner_map_e : PathRing.corner s (Φ (e P s)) = 1 := by
  rw [he, PathRing.corner_unit]

/-- A block of one colour gives homogeneous nilHecke generators among the endomorphisms of its
sequence. -/
lemma exists_blockGenerators {i : I} {c m : ℕ} (hs : s.IsBlock i c m) :
    ∃ τ y : ℕ → (presentation R P).endDiagrams (π s),
      NilHeckeRelations (A := (presentation R P).EndRing lam (π s)) m
          (fun p => (presentation R P).toEndRing lam (π s) (τ p))
          (fun p => (presentation R P).toEndRing lam (π s) (y p)) ∧
        (∀ p, (τ p : (quiver R).DiagramAlgebra k) ∈
          (quiver R).homogeneousDiagrams k lam (π s) (π s) (-(2 * (D.d i : ℤ)))) ∧
        (∀ p, (y p : (quiver R).DiagramAlgebra k) ∈
          (quiver R).homogeneousDiagrams k lam (π s) (π s) (2 * (D.d i : ℤ))) ∧
        (∀ p, (presentation R P).toEndRing lam (π s) (τ p) =
          if p + 1 < m then PathRing.corner s (Φ (tau P ν (c + p) * e P s)) else 0) ∧
        (∀ p, (presentation R P).toEndRing lam (π s) (y p) =
          if p < m then PathRing.corner s (Φ (x P ν (c + p) * e P s)) else 0) ∧
        nilHeckeIdempotent (fun p => (presentation R P).toEndRing lam (π s) (τ p))
            (fun p => (presentation R P).toEndRing lam (π s) (y p)) m =
          PathRing.corner s (Φ (blockIdempotent P ν c m * e P s)) := by
  obtain ⟨f, f1, ft, fx, -⟩ := exists_blockMap P hs
  obtain ⟨l₁, l₂, hl, hl'⟩ := hs
  have hget : ∀ p < m, s.1[c + p]? = some i := fun p hp => by
    rw [hl', List.getElem?_append_right (by omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, if_pos (by omega)]
  have hcomm : ∀ p, p + 1 < m → Commute (e P s) (tau P ν (c + p)) := fun p hp => by
    show e P s * _ = _
    rw [tau_mul_e, (show s.IsBlock i c m from ⟨l₁, l₂, hl, hl'⟩).swap_eq (by omega) (by omega)]
  have hcommx : ∀ p, Commute (e P s) (x P ν (c + p)) := fun p => (x_mul_e P _ _).symm
  have gen : ∀ (n : ℤ) (q : Prop) [Decidable q] (z : KLRAlgebra P ν),
      (q → z * e P s ∈ degreePiece P ν n ∧ Commute (e P s) z) →
      ∃ a : (presentation R P).endDiagrams (π s), (a : (quiver R).DiagramAlgebra k) ∈
          (quiver R).homogeneousDiagrams k lam (π s) (π s) n ∧
        (presentation R P).toEndRing lam (π s) a =
          if q then PathRing.corner s (Φ (z * e P s)) else 0 := by
    intro n q _ z hz
    by_cases hq : q
    · obtain ⟨hn, hc⟩ := hz hq
      obtain ⟨a, ha, hea⟩ := exists_isEntry he hdeg (s := s) (t := s) hn
        (by rw [← mul_assoc, hc.eq, mul_assoc, e_mul_self]) (by rw [mul_assoc, e_mul_self])
      exact ⟨⟨a, homogeneousDiagrams_le _ _ _ _ ha⟩, ha, by rw [if_pos hq, hea.corner_eq]⟩
    · exact ⟨0, Submodule.zero_mem _, by rw [if_neg hq, map_zero]⟩
  choose τ hτm hτ using fun p => gen (-(2 * (D.d i : ℤ))) (p + 1 < m) (tau P ν (c + p))
    fun hp => ⟨by
      have h := tau_mul_e_mem_degreePiece P (c + p) s
      rw [crossingDegree, hget p (by omega), show c + p + 1 = c + (p + 1) by omega,
        hget (p + 1) hp] at h
      rw [← D.dot_self i]
      exact h, hcomm p hp⟩
  choose y hym hy using fun p => gen (2 * (D.d i : ℤ)) (p < m) (x P ν (c + p))
    fun hp => ⟨by
      have h := x_mul_e_mem_degreePiece P (c + p) s
      rw [dotDegree, hget p hp] at h
      rw [← D.dot_self i]
      exact h, hcommx p⟩
  refine ⟨τ, y, ?_⟩
  let T := fun p => (presentation R P).toEndRing lam (π s) (τ p)
  let Y := fun p => (presentation R P).toEndRing lam (π s) (y p)
  let g : KLRAlgebra P (Finsupp.single i m) →+ (presentation R P).EndRing lam (π s) :=
    (PathRing.corner s).comp (Φ.toRingHom.toAddMonoidHom.comp f)
  have g1 : g 1 = 1 := by
    show PathRing.corner s (Φ (f 1)) = 1
    rw [f1, corner_map_e he]
  have gt : ∀ p, p + 1 < m → ∀ z, g (tau P _ p * z) = T p * g z := fun p hp z => by
    show PathRing.corner s (Φ (f _)) = _ * PathRing.corner s (Φ (f z))
    rw [ft p hp, corner_map_mul he (hcomm p hp)]
    refine congrArg (· * _) ((hτ p).trans ?_).symm
    rw [if_pos hp, corner_map_mul he (hcomm p hp), corner_map_e he, mul_one]
  have gx : ∀ p, p < m → ∀ z, g (x P _ p * z) = Y p * g z := fun p hp z => by
    show PathRing.corner s (Φ (f _)) = _ * PathRing.corner s (Φ (f z))
    rw [fx p hp, corner_map_mul he (hcommx p)]
    refine congrArg (· * _) ((hy p).trans ?_).symm
    rw [if_pos hp, corner_map_mul he (hcommx p), corner_map_e he, mul_one]
  have N := KLR.nilHeckeRelations P (i := i) (m := m)
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, fun p q hpq hq => ?_, fun p q hp hq => ?_,
    fun p q hp hq hne hne' => ?_, fun p hp => ?_, fun p hp => ?_⟩, hτm, hym, hτ, hy, ?_⟩
  · have h := congrArg (fun r => g (r * 1)) (N.sq p hp)
    simp only [mul_assoc, zero_mul, map_zero, gt p hp, g1] at h
    simpa [T] using h
  · have h := congrArg (fun r => g (r * 1)) (N.braid p hp)
    simp only [mul_assoc, gt p (by omega), gt (p + 1) (by omega), g1] at h
    simpa [T, mul_assoc] using h
  · have h := congrArg (fun r => g (r * 1)) (N.far p q hpq hq).eq
    simp only [mul_assoc, gt p (by omega), gt q hq, g1] at h
    simpa [T, Commute, SemiconjBy] using h
  · have h := congrArg (fun r => g (r * 1)) (N.dots p q hp hq).eq
    simp only [mul_assoc, gx p hp, gx q hq, g1] at h
    simpa [Y, Commute, SemiconjBy] using h
  · have h := congrArg (fun r => g (r * 1)) (N.dot_far p q hp hq hne hne').eq
    simp only [mul_assoc, gt p hp, gx q hq, g1] at h
    simpa [T, Y, Commute, SemiconjBy] using h
  · have h := congrArg (fun r => g (r * 1)) (N.dot_cross p hp)
    simp only [sub_mul, map_sub, mul_assoc, gt p hp, gx p (by omega : p < m), gx (p + 1) hp,
      one_mul, g1] at h
    simpa [T, Y] using h
  · have h := congrArg (fun r => g (r * 1)) (N.cross_dot p hp)
    simp only [sub_mul, map_sub, mul_assoc, gt p hp, gx p (by omega : p < m), gx (p + 1) hp,
      one_mul, g1] at h
    simpa [T, Y] using h
  · show nilHeckeIdempotent T Y m = _
    have hf : f (longestWord (tau P _) m * (staircase (x P _) m * 1)) =
        blockIdempotent P ν c m * e P s := by
      rw [map_longestWord_mul f ft, map_staircase_mul f fx, f1, blockIdempotent, blockLongest,
        blockStaircase, mul_assoc]
    rw [← hf]
    show _ = g _
    rw [map_longestWord_mul g gt, map_staircase_mul g gx, g1, mul_one, nilHeckeIdempotent]

omit he hdeg in
lemma of_summand_eq_zero {w : SignedSequence I} (h : lam + R.seqWeight w = mu) (z : ℤ)
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0)
    (ha' : (presentation R P).Congr lam w w (a * a) a)
    (h0 : (presentation R P).Congr lam w w a 0) :
    K0.of (summand (R := R) (P := P) h z a ha ha') = 0 := by
  have := of_summand_eq_sum (R := R) (P := P) (∅ : Finset (Fin 0)) h z ha ha' (fun _ => w)
      (fun _ => h)
    (fun _ => z) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => Submodule.zero_mem _)
    (fun _ => Congr.of_eq (mul_zero 0)) (fun _ => Submodule.zero_mem _)
    (fun _ => Submodule.zero_mem _) (fun _ => Congr.of_eq (mul_zero _))
    (fun _ => Congr.of_eq (mul_zero _)) (fun _ => Congr.of_eq (mul_zero _))
    (fun _ => Congr.of_eq (zero_mul _)) (by simpa using h0.symm) (by simp) (by simp)
  simpa using this

variable {i j : I}

/-- With `a` strands of colour `i` left of one of colour `j` and `b` to its right, the sequence is
`[a]! [b]!` times the summand of the product of the two block idempotents. -/
lemma ofPath_eq_qFactorial_mul (hw : lam + R.seqWeight (π s) = mu) {a b : ℕ}
    (hs : s.1 = List.replicate a i ++ j :: List.replicate b i)
    {E : (quiver R).DiagramAlgebra k}
    (hEm : E ∈ (quiver R).homogeneousDiagrams k lam (π s) (π s) 0)
    (hE : IsEntry Φ (blockIdempotent P ν 0 a * blockIdempotent P ν (a + 1) b * e P s) s s E)
    (hEi : (presentation R P).Congr lam (π s) (π s) (E * E) E) :
    K0.ofPath (S := presentation R P) (π s) hw =
      (qFactorial (KLR.qUnit (D.d i)) a * qFactorial (KLR.qUnit (D.d i)) b) •
        K0.of (summand hw (-((D.d i : ℤ) * a.choose 2) - (D.d i : ℤ) * b.choose 2) E hEm hEi) := by
  have hL : s.IsBlock i 0 a := ⟨[], j :: List.replicate b i, rfl, hs⟩
  have hR : s.IsBlock i (a + 1) b :=
    ⟨List.replicate a i ++ [j], [], by simp, by rw [hs, List.append_nil, List.append_assoc]; rfl⟩
  obtain ⟨τ, y, hN, hτ, hy, eτ, ey, eL⟩ := exists_blockGenerators he hdeg hL
  obtain ⟨τ', y', hN', hτ', hy', eτ', ey', eR⟩ := exists_blockGenerators he hdeg hR
  let φ := (presentation R P).toEndRing lam (π s)
  have h1 : ((1 : (presentation R P).endDiagrams (π s)) : (quiver R).DiagramAlgebra k) ∈
      (quiver R).homogeneousDiagrams k lam (π s) (π s) 0 :=
    one_mem_homogeneousDiagrams (Q := quiver R) lam _
  have hone : IsIdempotentElem (φ 1) := by rw [map_one]; exact IsIdempotentElem.one
  have hc1 : ∀ z, Commute (φ 1) z := fun z => by rw [map_one]; exact Commute.one_left z
  -- the idempotent of the left block
  let F : (presentation R P).endDiagrams (π s) := nilHeckeIdempotent τ y a * 1
  have hFm := nilHeckeIdempotent_mul_mem hτ hy h1 a
  have hFi : IsIdempotentElem (φ F) := by
    simp only [F, φ, mul_one, map_nilHeckeIdempotent]
    exact hN.isIdempotentElem
  have hFφ : φ F = PathRing.corner s (Φ (blockIdempotent P ν 0 a * e P s)) := by
    simp only [F, φ, mul_one, map_nilHeckeIdempotent]
    exact eL
  -- commutation with the generators of the right block
  have hblock : ∀ z, Commute (e P s) z → Commute (blockIdempotent P ν 0 a) z →
      Commute (φ F) (PathRing.corner s (Φ (z * e P s))) := fun z hz hz' => by
    rw [hFφ, corner_map_mul he (hL.commute_blockIdempotent P), corner_map_mul he hz,
      corner_map_e he, mul_one, mul_one]
    show _ * _ = _ * _
    rw [← corner_map_mul he (hL.commute_blockIdempotent P), ← corner_map_mul he hz, hz'.eq]
  have hFτ : ∀ p, Commute (φ F) (φ (τ' p)) := fun p => by
    rw [show φ (τ' p) = _ from eτ' p]
    split_ifs with hp
    · refine hblock _ ?_ ((commute_blockLongest P fun q hq =>
        (tau_mul_tau P (by omega)).symm).mul_right
        (commute_blockStaircase P fun q hq => tau_mul_x P (by omega) (by omega))).symm
      show e P s * _ = _
      rw [tau_mul_e, hR.swap_eq (by omega) (by omega)]
    · exact Commute.zero_right _
  have hFy : ∀ p, Commute (φ F) (φ (y' p)) := fun p => by
    rw [show φ (y' p) = _ from ey' p]
    split_ifs with hp
    · exact hblock _ (x_mul_e P _ _).symm ((commute_blockLongest P fun q hq =>
        (tau_mul_x P (by omega) (by omega)).symm).mul_right
          (commute_blockStaircase P fun q hq => x_mul_x P _ _)).symm
    · exact Commute.zero_right _
  rw [ofPath_eq_summand_one hw, mul_smul]
  refine Eq.trans (of_summand_eq_of_eq hw 0 _ (nilHeckeIdempotent_mul_mem hτ hy h1 0) _
    (congr_nilHeckeIdempotent_mul hN hone (fun _ => hc1 _) (fun _ => hc1 _) (Nat.zero_le a))
    (Congr.of_eq (by simp [nilHeckeIdempotent, longestWord, staircase]))) ?_
  refine (of_summand_eq_qFactorial hw hN hτ hy h1 hone (fun _ => hc1 _) (fun _ => hc1 _) 0
    le_rfl).trans (congrArg _ ?_)
  rw [powerSummand, zero_sub]
  refine Eq.trans (of_summand_eq_of_eq hw _ _ (nilHeckeIdempotent_mul_mem hτ' hy' hFm 0) _
    (congr_nilHeckeIdempotent_mul hN' hFi hFτ hFy (Nat.zero_le b))
    (Congr.of_eq (by simp [nilHeckeIdempotent, longestWord, staircase]))) ?_
  refine (of_summand_eq_qFactorial hw hN' hτ' hy' hFm hFi hFτ hFy _ le_rfl).trans
    (congrArg _ ?_)
  rw [powerSummand]
  refine of_summand_eq_of_eq hw _ _ hEm _ hEi ?_
  have hm := homogeneousDiagrams_le _ _ _ _ hEm
  refine (toEndRing_eq_iff (S := presentation R P)
    (a := nilHeckeIdempotent τ' y' b * F) (b := ⟨E, hm⟩)).1 ?_
  have hc := (hR.commute_blockIdempotent P).mul_right (Commute.refl (e P s))
  rw [map_mul, map_nilHeckeIdempotent, eR, hFφ, ← hE.corner_eq hm, ← corner_map_mul he hc]
  refine congrArg (fun r => PathRing.corner s (Φ r)) ?_
  rw [mul_assoc _ (e P s), ← mul_assoc (e P s) (blockIdempotent P ν 0 a),
    (hL.commute_blockIdempotent P).eq, mul_assoc _ (e P s), e_mul_self, ← mul_assoc,
    (commute_blockIdempotent_blockIdempotent P (c := a + 1) (m := b) (c' := 0) (m' := a)
      (.inr (by omega))).eq]

/-- Two idempotents of the algebra that factor through each other cut out summands of one
class. -/
lemma of_summand_eq_of_factor {t : Seq ν} {z z' : ℤ} (hws : lam + R.seqWeight (π s) = mu)
    (hwt : lam + R.seqWeight (π t) = mu) {p q x y : KLRAlgebra P ν}
    (hxd : x ∈ degreePiece P ν (z - z')) (hyd : y ∈ degreePiece P ν (z' - z))
    (hxs : e P s * x = x ∧ x * e P t = x) (hys : e P t * y = y ∧ y * e P s = y)
    (hpx : p * x = x) (hxq : x * q = x) (hqy : q * y = y) (hyp : y * p = y)
    (hxy : x * y = p) (hyx : y * x = q)
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam (π s) (π s) 0)
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam (π t) (π t) 0)
    (hap : IsEntry Φ p s s a) (hbq : IsEntry Φ q t t b)
    (hai : (presentation R P).Congr lam (π s) (π s) (a * a) a)
    (hbi : (presentation R P).Congr lam (π t) (π t) (b * b) b) :
    K0.of (summand hws z a ha hai) = K0.of (summand hwt z' b hb hbi) := by
  obtain ⟨c, hc, hcx⟩ := exists_isEntry he hdeg hxd hxs.1 hxs.2
  obtain ⟨c', hc', hcy⟩ := exists_isEntry he hdeg hyd hys.1 hys.2
  have h := of_summand_eq_sum (R := R) (P := P) ({()} : Finset Unit) hws z ha hai (fun _ => π t)
    (fun _ => hwt) (fun _ => z') (fun _ => b) (fun _ => c) (fun _ => c') (fun _ => hb)
    (fun _ => hbi) (fun _ => hc) (fun _ => hc')
    (fun _ => hap.congr_mul hcx hcx hpx) (fun _ => hcx.congr_mul hbq hcx hxq)
    (fun _ => hbq.congr_mul hcy hcy hqy) (fun _ => hcy.congr_mul hap hcy hyp)
    (by rw [Finset.sum_singleton]; exact hcx.congr_mul hcy hap hxy)
    (fun _ _ => hcy.congr_mul hcx hbq hyx) (fun _ _ _ _ h => absurd rfl h)
  simpa using h

omit he hdeg in
/-- An idempotent that is the sum of two orthogonal ones splits its summand. -/
lemma of_summand_eq_add {p q E : KLRAlgebra P ν} {z : ℤ} (hws : lam + R.seqWeight (π s) = mu)
    (hpp : p * p = p) (hqq : q * q = q) (hpq : p * q = 0) (hqp : q * p = 0) (hE : p + q = E)
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam (π s) (π s) 0)
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam (π s) (π s) 0)
    (hc : c ∈ (quiver R).homogeneousDiagrams k lam (π s) (π s) 0)
    (hap : IsEntry Φ p s s a) (hbq : IsEntry Φ q s s b) (hcE : IsEntry Φ E s s c)
    (hai : (presentation R P).Congr lam (π s) (π s) (a * a) a)
    (hbi : (presentation R P).Congr lam (π s) (π s) (b * b) b)
    (hci : (presentation R P).Congr lam (π s) (π s) (c * c) c) :
    K0.of (summand hws z c hc hci) =
      K0.of (summand hws z a ha hai) + K0.of (summand hws z b hb hbi) := by
  let f : Bool → (quiver R).DiagramAlgebra k := fun o => cond o a b
  let r : Bool → KLRAlgebra P ν := fun o => cond o p q
  have hf : ∀ o, f o ∈ (quiver R).homogeneousDiagrams k lam (π s) (π s) 0 ∧
      IsEntry Φ (r o) s s (f o) ∧ r o * r o = r o ∧ E * r o = r o ∧ r o * E = r o := by
    intro o
    cases o
    · exact ⟨hb, hbq, hqq, by rw [← hE]; simp [r, add_mul, hqq, hpq],
        by rw [← hE]; simp [r, mul_add, hqq, hqp]⟩
    · exact ⟨ha, hap, hpp, by rw [← hE]; simp [r, add_mul, hpp, hqp],
        by rw [← hE]; simp [r, mul_add, hpp, hpq]⟩
  have hi : ∀ o, (presentation R P).Congr lam _ _ (f o * f o) (f o) := fun o =>
    (hf o).2.1.congr_mul (hf o).2.1 (hf o).2.1 (hf o).2.2.1
  have hs := of_summand_eq_sum (R := R) (P := P) (Finset.univ : Finset Bool) hws z hc hci
    (fun _ => π s) (fun _ => hws) (fun _ => z) f f f (fun o => (hf o).1) hi
    (fun o => by rw [sub_self]; exact (hf o).1) (fun o => by rw [sub_self]; exact (hf o).1)
    (fun o => hcE.congr_mul (hf o).2.1 (hf o).2.1 (hf o).2.2.2.1)
    hi hi (fun o => (hf o).2.1.congr_mul hcE (hf o).2.1 (hf o).2.2.2.2)
    (by rw [Fintype.sum_bool]; exact (hai.add hbi).trans (hap.congr_add hbq hcE hE))
    (fun o _ => hi o) (fun o _ o' _ hne => by
      cases o <;> cases o'
      · exact absurd rfl hne
      · exact hbq.congr_mul_zero hap hqp
      · exact hap.congr_mul_zero hbq hpq
      · exact absurd rfl hne)
  rw [hs, Fintype.sum_bool]
  rfl

/-- For idempotents `V * U` and `U * V` between two sequences, the summands they cut out have one
class, shifted by the degree of `U`. -/
lemma of_summand_mul_comm {t : Seq ν} {z z' : ℤ} (hws : lam + R.seqWeight (π s) = mu)
    (hwt : lam + R.seqWeight (π t) = mu) {U V : KLRAlgebra P ν}
    (hU : U ∈ degreePiece P ν (z' - z)) (hV : V ∈ degreePiece P ν (z - z'))
    (hvv : V * U * (V * U) = V * U) (huu : U * V * (U * V) = U * V)
    (hvs : e P s * (V * U) = V * U ∧ V * U * e P s = V * U)
    (hut : e P t * (U * V) = U * V ∧ U * V * e P t = U * V)
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam (π s) (π s) 0)
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam (π t) (π t) 0)
    (hap : IsEntry Φ (V * U) s s a) (hbq : IsEntry Φ (U * V) t t b)
    (hai : (presentation R P).Congr lam (π s) (π s) (a * a) a)
    (hbi : (presentation R P).Congr lam (π t) (π t) (b * b) b) :
    K0.of (summand hws z a ha hai) = K0.of (summand hwt z' b hb hbi) := by
  have hx : V * U * V ∈ degreePiece P ν (z - z') := by
    have h := SetLike.GradedMul.mul_mem (A := degreePiece P ν)
      (SetLike.GradedMul.mul_mem (A := degreePiece P ν) hV hU) hV
    rwa [show z - z' + (z' - z) + (z - z') = z - z' by ring] at h
  have hy : U * V * U ∈ degreePiece P ν (z' - z) := by
    have h := SetLike.GradedMul.mul_mem (A := degreePiece P ν)
      (SetLike.GradedMul.mul_mem (A := degreePiece P ν) hU hV) hU
    rwa [show z' - z + (z - z') + (z' - z) = z' - z by ring] at h
  have e₂ : V * U * V * (U * V) = V * U * V := by
    simpa only [mul_assoc] using congrArg (· * V) hvv
  have e₄ : U * V * U * (V * U) = U * V * U := by
    simpa only [mul_assoc] using congrArg (· * U) huu
  exact of_summand_eq_of_factor he hdeg hws hwt hx hy
    ⟨by rw [← mul_assoc (e P s), hvs.1],
      by rw [mul_assoc, mul_assoc, ← mul_assoc U, hut.2, ← mul_assoc]⟩
    ⟨by rw [← mul_assoc (e P t), hut.1],
      by rw [mul_assoc, mul_assoc, ← mul_assoc V, hvs.2, ← mul_assoc]⟩
    (by rw [← mul_assoc, hvv]) e₂ (by rw [← mul_assoc, huu]) e₄
    (by rw [← mul_assoc, e₂, mul_assoc, hvv]) (by rw [← mul_assoc, e₄, mul_assoc, huu])
    ha hb hap hbq hai hbi

omit he hdeg in
/-- The products in a split complex are orthogonal idempotents between the sequences. -/
lemma splitting_idempotents {d : ℕ} {s : ℕ → Seq ν} {δ : ℕ → ℤ} {E U V : ℕ → KLRAlgebra P ν}
    (hU0 : U 0 = 0) (hV : V (d + 1 + 1) = 0)
    (hEs : ∀ a ≤ d + 1, e P (s a) * E a = E a ∧ E a * e P (s a) = E a)
    (hrel : ∀ a < d + 1, E (a + 1) * U (a + 1) = U (a + 1) ∧ U (a + 1) * E a = U (a + 1) ∧
      E a * V (a + 1) = V (a + 1) ∧ V (a + 1) * E (a + 1) = V (a + 1) ∧
      U (a + 1) ∈ degreePiece P ν (δ a) ∧ V (a + 1) ∈ degreePiece P ν (-δ a))
    (hUU : ∀ a ≤ d + 1, U (a + 1) * U a = 0)
    (hUV : ∀ a ≤ d + 1, U a * V a + V (a + 1) * U (a + 1) = E a)
    {a : ℕ} (ha : a ≤ d + 1) {u v : KLRAlgebra P ν} (hu : u = U a * V a)
    (hv : v = V (a + 1) * U (a + 1)) :
    u * u = u ∧ v * v = v ∧ u * v = 0 ∧ v * u = 0 ∧
      u ∈ degreePiece P ν 0 ∧ v ∈ degreePiece P ν 0 ∧
      (e P (s a) * u = u ∧ u * e P (s a) = u) ∧ (e P (s a) * v = v ∧ v * e P (s a) = v) := by
  have hur : u * E a = u ∧ E a * u = u := by
    subst hu
    rcases a with - | a
    · simp [hU0]
    · obtain ⟨h1, -, -, h4, -⟩ := hrel a (by omega)
      exact ⟨by rw [mul_assoc, h4], by rw [← mul_assoc, h1]⟩
  have hvr : v * E a = v ∧ E a * v = v := by
    subst hv
    rcases Nat.lt_or_eq_of_le ha with ha' | rfl
    · obtain ⟨-, h2, h3, -, -⟩ := hrel a ha'
      exact ⟨by rw [mul_assoc, h2], by rw [← mul_assoc, h3]⟩
    · simp [hV]
  have hvu : v * u = 0 := by
    rw [hu, hv, mul_assoc, ← mul_assoc (U (a + 1)), hUU a ha, zero_mul, mul_zero]
  have hE : u + v = E a := by rw [hu, hv]; exact hUV a ha
  have huu : u * u = u := by
    have h := hur.2
    rwa [← hE, add_mul, hvu, add_zero] at h
  have hvv : v * v = v := by
    have h := hvr.1
    rwa [← hE, mul_add, hvu, zero_add] at h
  have huv : u * v = 0 := by
    have h := hur.1
    rwa [← hE, mul_add, huu, add_eq_left] at h
  obtain ⟨he1, he2⟩ := hEs a ha
  refine ⟨huu, hvv, huv, hvu, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · subst hu
    rcases a with - | a
    · simp [hU0]
    · obtain ⟨-, -, -, -, h5, h6⟩ := hrel a (by omega)
      simpa using SetLike.GradedMul.mul_mem (A := degreePiece P ν) h5 h6
  · subst hv
    rcases Nat.lt_or_eq_of_le ha with ha' | rfl
    · obtain ⟨-, -, -, -, h5, h6⟩ := hrel a ha'
      simpa using SetLike.GradedMul.mul_mem (A := degreePiece P ν) h6 h5
    · simp [hV]
  · rw [← hur.2, ← mul_assoc, he1]
  · rw [← hur.1, mul_assoc, he2]
  · rw [← hvr.2, ← mul_assoc, he1]
  · rw [← hvr.1, mul_assoc, he2]

omit he hdeg in
/-- The alternating sum of the sums of neighbours telescopes. -/
lemma sum_neg_one_pow_smul_add {M : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M]
    (G : ℕ → M) (m : ℕ) :
    ∑ a ∈ Finset.range m, (-1 : LaurentPolynomial ℤ) ^ a • (G a + G (a + 1)) =
      G 0 - (-1 : LaurentPolynomial ℤ) ^ m • G m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, mul_neg_one, neg_smul, smul_add]
    abel

/-- The summands of a split complex have alternating sum zero. -/
lemma sum_summand_eq_zero {d : ℕ} (s : ℕ → Seq ν) (δ t : ℕ → ℤ)
    (ht : ∀ a < d + 1, t (a + 1) - t a = δ a)
    (E U V : ℕ → KLRAlgebra P ν) (hU0 : U 0 = 0) (hV : V (d + 1 + 1) = 0)
    (hEs : ∀ a ≤ d + 1, e P (s a) * E a = E a ∧ E a * e P (s a) = E a)
    (hrel : ∀ a < d + 1, E (a + 1) * U (a + 1) = U (a + 1) ∧ U (a + 1) * E a = U (a + 1) ∧
      E a * V (a + 1) = V (a + 1) ∧ V (a + 1) * E (a + 1) = V (a + 1) ∧
      U (a + 1) ∈ degreePiece P ν (δ a) ∧ V (a + 1) ∈ degreePiece P ν (-δ a))
    (hUU : ∀ a ≤ d + 1, U (a + 1) * U a = 0)
    (hUV : ∀ a ≤ d + 1, U a * V a + V (a + 1) * U (a + 1) = E a)
    (hw : ∀ a ≤ d + 1, lam + R.seqWeight (π (s a)) = mu)
    (A : ℕ → (quiver R).DiagramAlgebra k)
    (hAm : ∀ a ≤ d + 1, A a ∈ (quiver R).homogeneousDiagrams k lam (π (s a)) (π (s a)) 0)
    (hA : ∀ a ≤ d + 1, IsEntry Φ (E a) (s a) (s a) (A a))
    (hAi : ∀ a ≤ d + 1, (presentation R P).Congr lam (π (s a)) (π (s a)) (A a * A a) (A a)) :
    ∑ a ∈ (Finset.range (d + 1 + 1)).attach, ((-1 : LaurentPolynomial ℤ) ^ (a : ℕ)) •
      K0.of (summand (hw a (Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2))) (t a) (A a)
        (hAm a (Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2)))
        (hAi a (Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2)))) = 0 := by
  have hI := fun (a : ℕ) (ha : a ≤ d + 1) =>
    splitting_idempotents (s := s) hU0 hV hEs hrel hUU hUV ha rfl rfl
  have hu' : ∀ a : ℕ, ∃ z z', a ≤ d + 1 →
      (z ∈ (quiver R).homogeneousDiagrams k lam (π (s a)) (π (s a)) 0 ∧
        IsEntry Φ (U a * V a) (s a) (s a) z) ∧
      (z' ∈ (quiver R).homogeneousDiagrams k lam (π (s a)) (π (s a)) 0 ∧
        IsEntry Φ (V (a + 1) * U (a + 1)) (s a) (s a) z') := by
    intro a
    by_cases ha : a ≤ d + 1
    · obtain ⟨-, -, -, -, hu0, hv0, ⟨hu1, hu2⟩, hv1, hv2⟩ := hI a ha
      obtain ⟨z, hz, hz1⟩ := exists_isEntry he hdeg hu0 hu1 hu2
      obtain ⟨z', hz', hz'1⟩ := exists_isEntry he hdeg hv0 hv1 hv2
      exact ⟨z, z', fun _ => ⟨⟨hz, hz1⟩, hz', hz'1⟩⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose B B' hB using hu'
  have hBi : ∀ a, a ≤ d + 1 →
      (presentation R P).Congr lam (π (s a)) (π (s a)) (B a * B a) (B a) := fun a h =>
    IsEntry.congr_mul (hB a h).1.2 (hB a h).1.2 (hB a h).1.2 (hI a h).1
  have hB'i : ∀ a, a ≤ d + 1 →
      (presentation R P).Congr lam (π (s a)) (π (s a)) (B' a * B' a) (B' a) := fun a h =>
    IsEntry.congr_mul (hB a h).2.2 (hB a h).2.2 (hB a h).2.2 (hI a h).2.1
  let G : ℕ → K0 (presentation R P) lam mu := fun a =>
    if h : a ≤ d + 1 then
      K0.of (summand (R := R) (P := P) (hw a h) (t a) (B a) (hB a h).1.1 (hBi a h))
    else 0
  have hnext : ∀ a, ∀ h : a ≤ d + 1,
      K0.of (summand (R := R) (P := P) (hw a h) (t a) (B' a) (hB a h).2.1 (hB'i a h)) = G (a + 1)
          := by
    intro a h
    rcases Nat.lt_or_eq_of_le h with h' | rfl
    · have hh : a + 1 ≤ d + 1 := by omega
      simp only [G, dif_pos hh]
      obtain ⟨-, -, -, -, h5, h6⟩ := hrel a h'
      exact of_summand_mul_comm he hdeg (hw a h) (hw (a + 1) hh) (U := U (a + 1)) (V := V (a + 1))
        (by rwa [ht a h'])
        (by rwa [show t a - t (a + 1) = -δ a by have := ht a h'; omega])
        (hI a h).2.1 (hI (a + 1) hh).1 (hI a h).2.2.2.2.2.2.2 (hI (a + 1) hh).2.2.2.2.2.2.1
        (hB a h).2.1 (hB (a + 1) hh).1.1 (hB a h).2.2 (hB (a + 1) hh).1.2 (hB'i a h)
        (hBi (a + 1) hh)
    · simp only [G, dif_neg (show ¬d + 1 + 1 ≤ d + 1 by omega)]
      have h0 : V (d + 1 + 1) * U (d + 1 + 1) * (V (d + 1 + 1) * U (d + 1 + 1)) = 0 := by
        rw [hV, zero_mul, zero_mul]
      exact of_summand_eq_zero (hw (d + 1) h) (t (d + 1)) (hB (d + 1) h).2.1 (hB'i (d + 1) h)
        (Congr.trans (hB'i (d + 1) h).symm
          (IsEntry.congr_mul_zero (hB (d + 1) h).2.2 (hB (d + 1) h).2.2 h0))
  have hsplit : ∀ a, ∀ h : a ≤ d + 1,
      K0.of (summand (R := R) (P := P) (hw a h) (t a) (A a) (hAm a h) (hAi a h)) = G a + G (a + 1)
          := by
    intro a h
    rw [← hnext a h]
    simp only [G, dif_pos h]
    exact of_summand_eq_add (hw a h) (hI a h).1 (hI a h).2.1 (hI a h).2.2.1 (hI a h).2.2.2.1
      (hUV a h) (hB a h).1.1 (hB a h).2.1 (hAm a h) (hB a h).1.2 (hB a h).2.2 (hA a h) (hBi a h)
      (hB'i a h) (hAi a h)
  have hG0 : G 0 = 0 := by
    have h := Nat.zero_le (d + 1)
    simp only [G, dif_pos h]
    have h0 : U 0 * V 0 * (U 0 * V 0) = 0 := by rw [hU0, zero_mul, zero_mul]
    exact of_summand_eq_zero (hw 0 h) (t 0) (hB 0 h).1.1 (hBi 0 h)
      (Congr.trans (hBi 0 h).symm (IsEntry.congr_mul_zero (hB 0 h).1.2 (hB 0 h).1.2 h0))
  have h := sum_neg_one_pow_smul_add G (d + 1 + 1)
  rw [hG0, show G (d + 1 + 1) = 0 from dif_neg (by omega), smul_zero, sub_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg _
    (hsplit (a : ℕ) (Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2)))) ?_
  exact (Finset.sum_attach _
    fun a => (-1 : LaurentPolynomial ℤ) ^ a • (G a + G (a + 1))).trans h

/-- The quantum Serre relation between the sequences that an action of the KLR algebra moves. -/
theorem sum_qBinom_ofPath_eq_zero (hij : i ≠ j) {d : ℕ} (hd : D.a i j = -d)
    (s : ℕ → Seq ν)
    (hs : ∀ a ≤ d + 1, (s a).1 = List.replicate a i ++ j :: List.replicate (d + 1 - a) i)
    (hw : ∀ a ∈ Finset.range (d + 1 + 1), lam + R.seqWeight (π (s a)) = mu) :
    ∑ a ∈ (Finset.range (d + 1 + 1)).attach,
      ((-1) ^ (a : ℕ) * qBinom (KLR.qUnit (D.d i)) (d + 1) a : LaurentPolynomial ℤ) •
        K0.ofPath (S := presentation R P) (π (s a)) (hw a a.2) = 0 := by
  obtain ⟨hE, U, V, hU0, -, -, hV, hrel, hUU, hUV⟩ := exists_serreSplitting P hij hd s hs
  set E : ℕ → KLRAlgebra P ν := fun a =>
    blockIdempotent P ν 0 a * blockIdempotent P ν (a + 1) (d + 1 - a) * e P (s a) with hEdef
  have hEs : ∀ a ≤ d + 1, e P (s a) * E a = E a ∧ E a * e P (s a) = E a := fun a ha => by
    have hL : (s a).IsBlock i 0 a := ⟨[], j :: List.replicate (d + 1 - a) i, rfl, hs a ha⟩
    have hR : (s a).IsBlock i (a + 1) (d + 1 - a) :=
      ⟨List.replicate a i ++ [j], [], by simp, by
        rw [hs a ha, List.append_nil, List.append_assoc]; rfl⟩
    constructor
    · simp only [E]
      rw [← mul_assoc, ← mul_assoc, (hL.commute_blockIdempotent P).eq, mul_assoc _ (e P (s a)),
        (hR.commute_blockIdempotent P).eq, ← mul_assoc, mul_assoc _ (e P (s a)), e_mul_self]
    · simp only [E]
      rw [mul_assoc, e_mul_self]
  have hA : ∀ a : ℕ, ∃ z, a ≤ d + 1 → z ∈ (quiver R).homogeneousDiagrams k lam (π (s a))
      (π (s a)) 0 ∧ IsEntry Φ (E a) (s a) (s a) z := fun a => by
    by_cases ha : a ≤ d + 1
    · obtain ⟨z, hz, hz'⟩ := exists_isEntry he hdeg (hE a ha).2 (hEs a ha).1 (hEs a ha).2
      exact ⟨z, fun _ => ⟨hz, hz'⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose A hA using hA
  have hw' : ∀ a ≤ d + 1, lam + R.seqWeight (π (s a)) = mu := fun a ha =>
    hw a (Finset.mem_range.2 (by omega))
  have hAi : ∀ a ≤ d + 1, (presentation R P).Congr lam _ _ (A a * A a) (A a) := fun a ha =>
    (hA a ha).2.congr_mul (hA a ha).2 (hA a ha).2 (hE a ha).1.eq
  let t : ℕ → ℤ := fun a =>
    -((D.d i : ℤ) * a.choose 2) - (D.d i : ℤ) * (d + 1 - a).choose 2
  have h0 := sum_summand_eq_zero he hdeg s (fun a => D.d i * (((d + 1 : ℕ) : ℤ) - 1 - 2 * a)) t
    (fun a ha => by
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt ha
      simp only [t, show d + 1 - a = b + 1 by omega, show d + 1 - (a + 1) = b by omega,

        Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
      rw [hb]
      push_cast
      ring)
    E U V hU0 hV hEs hrel hUU hUV hw' A (fun a ha => (hA a ha).1) (fun a ha => (hA a ha).2) hAi
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    (((congrArg (qFactorial (KLR.qUnit (D.d i : ℤ)) (d + 1) • ·) h0).trans (smul_zero _)) ▸
      (Finset.smul_sum).symm)
  have ha : (a : ℕ) ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2)
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
  rw [ofPath_eq_qFactorial_mul he hdeg (i := i) (j := j) (hw' a ha) (a := (a : ℕ))
    (b := d + 1 - (a : ℕ)) (hs a ha) (hA a ha).1 (hA a ha).2 (hAi a ha), smul_smul, smul_smul]
  congr 1
  rw [show d + 1 - (a : ℕ) = b by omega,
    show qBinom (KLR.qUnit (D.d i : ℤ)) (d + 1) (a : ℕ) =
      qBinom (KLR.qUnit (D.d i : ℤ)) ((a : ℕ) + b) (a : ℕ) from congrArg (qBinom _ · _) hb,
    show qFactorial (KLR.qUnit (D.d i : ℤ)) (d + 1) =
      qFactorial (KLR.qUnit (D.d i : ℤ)) ((a : ℕ) + b) from congrArg (qFactorial _) hb,
    ← qBinom_mul_qFactorial (KLR.qUnit (D.d i : ℤ)) (a : ℕ) b]
  ring

end action

section serreHolds

variable {i j : I}

/-- The quantum Serre relation of two colours on upward strands, with the number `d + 1` of
strands of the repeated colour. -/
lemma sum_serre_pos_eq_zero (hij : i ≠ j) {d m : ℕ} (hd : D.a i j = -d) (hm : m = d + 1)
    (h : ∀ s ∈ Finset.range (m + 1), lam + R.seqWeight (List.replicate (m - s) (.pos i) ++
      [.pos j] ++ List.replicate s (.pos i)) = mu) :
    ∑ s ∈ (Finset.range (m + 1)).attach,
      ((-1) ^ (s : ℕ) * qBinom (KLR.qUnit (D.d i)) m s : LaurentPolynomial ℤ) •
        K0.ofPath (S := presentation R (KLRParameters.khovanovLauda D k)) _ (h s s.2) = 0 := by
  subst hm
  obtain ⟨s, hs⟩ := exists_serre_sequences (d + 1) i j
  have hπ : ∀ a ≤ d + 1, upwardSequence (s (d + 1 - a)) =
      List.replicate (d + 1 - a) (.pos i) ++ [.pos j] ++ List.replicate a (.pos i) := fun a ha => by
    simp [upwardSequence, hs _ (Nat.sub_le _ a), Nat.sub_sub_self ha]
  have hw : ∀ a ∈ Finset.range (d + 1 + 1), lam + R.seqWeight (upwardSequence (s a)) = mu := by
    intro a ha
    have ha' : a ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have := hπ (d + 1 - a) (Nat.sub_le _ a)
    rw [Nat.sub_sub_self ha'] at this
    rw [this]
    have h' := h (d + 1 - a) (Finset.mem_range.2 (by omega))
    simpa only [Nat.sub_sub_self ha'] using h'
  have key := sum_qBinom_ofPath_eq_zero (Φ := upwardKLR R (KLRParameters.khovanovLauda D k) lam _)
      (mu := mu)
    (fun s => upwardKLR_e R (KLRParameters.khovanovLauda D k) lam s)
        (fun hr => upwardKLR_mem_homogeneous R (KLRParameters.khovanovLauda D k) lam hr) hij hd
    s hs hw
  refine Eq.trans ?_ ((congrArg (((-1 : LaurentPolynomial ℤ) ^ (d + 1)) • ·) key).trans
    (smul_zero _))
  rw [Finset.smul_sum]
  let σ : {a // a ∈ Finset.range (d + 1 + 1)} → {a // a ∈ Finset.range (d + 1 + 1)} :=
    fun a => ⟨d + 1 - a, Finset.mem_range.2 (by omega)⟩
  have hσ : ∀ a, σ (σ a) = a := fun a => Subtype.ext (by
    have := Finset.mem_range.1 a.2
    simp only [σ]
    omega)
  refine Finset.sum_nbij' σ σ (fun a _ => Finset.mem_attach _ _) (fun a _ => Finset.mem_attach _ _)
    (fun a _ => hσ a) (fun a _ => hσ a) fun a _ => ?_
  have ha : (a : ℕ) ≤ d + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 a.2)
  rw [smul_smul, ← mul_assoc, ← pow_add]
  simp only [σ]
  rw [qBinom_symm _ ha, show d + 1 + (d + 1 - (a : ℕ)) = 2 * (d + 1 - a) + a by omega, pow_add,
    pow_mul, neg_one_sq, one_pow, one_mul]
  congr 2
  exact (hπ a ha).symm

/-- The quantum Serre relations hold for upward strands. -/
theorem serreHolds_pos : SerreHolds R (KLRParameters.khovanovLauda D k) SignedIndex.pos := fun i j
    hij lam mu h =>
  sum_serre_pos_eq_zero (d := (-D.a i j).toNat) hij (by have := D.a_nonpos hij; omega)
    (by have := D.a_nonpos hij; omega) h

/-- The quantum Serre relation of two colours on downward strands, with the number `d + 1` of
strands of the repeated colour. -/
lemma sum_serre_neg_eq_zero (hij : i ≠ j) {d m : ℕ} (hd : D.a i j = -d) (hm : m = d + 1)
    (h : ∀ s ∈ Finset.range (m + 1), lam + R.seqWeight (List.replicate (m - s) (.neg i) ++
      [.neg j] ++ List.replicate s (.neg i)) = mu) :
    ∑ s ∈ (Finset.range (m + 1)).attach,
      ((-1) ^ (s : ℕ) * qBinom (KLR.qUnit (D.d i)) m s : LaurentPolynomial ℤ) •
        K0.ofPath (S := presentation R (KLRParameters.khovanovLauda D k)) _ (h s s.2) = 0 := by
  subst hm
  obtain ⟨s, hs⟩ := exists_serre_sequences (d + 1) i j
  have hπ : ∀ a ∈ Finset.range (d + 1 + 1), downwardSequence (s a) =
      List.replicate (d + 1 - a) (.neg i) ++ [.neg j] ++ List.replicate a (.neg i) :=
    fun a ha => by
      simp [downwardSequence, upwardSequence, swapReverse_replicate,
        hs a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
  have key := sum_qBinom_ofPath_eq_zero (Φ := downwardKLR R (KLRParameters.khovanovLauda D k) lam
      _) (mu := mu)
    (fun s => downwardKLR_e s) (fun hr => downwardKLR_mem_homogeneous hr) hij hd
    s hs (fun a ha => by rw [hπ a ha]; exact h a ha)
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) key
  congr 1
  congr 1
  exact (hπ a a.2).symm

/-- The quantum Serre relations hold for downward strands. -/
theorem serreHolds_neg : SerreHolds R (KLRParameters.khovanovLauda D k) SignedIndex.neg := fun i j
    hij lam mu h =>
  sum_serre_neg_eq_zero (d := (-D.a i j).toNat) hij (by have := D.a_nonpos hij; omega)
    (by have := D.a_nonpos hij; omega) h

end serreHolds

end CategorifiedQuantumGroup

end Canon
