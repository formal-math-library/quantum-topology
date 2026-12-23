import Canon.Lemmas.JonesRep.SpectralFilter
import Canon.Lemmas.WRT.LarsenWang.Split

/-!
# A pure element from a twist with an unpaired value

Let a twist act by scalars `a`, `b` on the projections `A`, `B` of a seed and let one of its
values `lam l` be unpaired: on the complement `R` no value `lam k` gives `lam k / b = a / lam l`.
The conjugation by the twist then cuts from the weight one a pure element `A X R Q`, `Q` the
projection to the value `lam l`. If all of these vanished, the sum of the ranges of `A`, `B` and
`R W (A + B)`, which is invariant, would miss the range of `P l`.

## Main results

* `WRT.LarsenWang.IsSeed.exists_pure`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ} {T : Set (Matrix n n ℂ)}
  {W : Submodule ℂ (Matrix n n ℂ)}

/-- A scalar by which a unitary matrix acts on a non-zero matrix has absolute value one. -/
lemma star_mul_self_of_mul_eq_smul {t Z : Matrix n n ℂ} (ht : star t * t = 1) {a : ℂ}
    (h : t * Z = a • Z) (hZ : Z ≠ 0) : star a * a = 1 := by
  have h' := congrArg (fun M => star M * M) h
  rw [star_mul, ← mul_assoc, mul_assoc (star Z), ht, mul_one, star_smul,
    smul_mul_smul_comm] at h'
  have h0 : star Z * Z ≠ 0 := fun h0 => hZ ((CStarRing.star_mul_self_eq_zero_iff Z).1 h0)
  exact smul_left_injective ℂ h0 (h'.symm.trans (one_smul ℂ _).symm)

namespace IsSeed

variable {A B E : Matrix n n ℂ}

/-- If `A X R Q = 0` on the algebra for a projection `Q`, every projection under `Q` that kills
`A` and `B` is zero, `A` being non-zero. -/
lemma eq_zero_of_forall_mul_eq_zero (hS : IsSeed W A B E) (hW : IsTwisted r T W) (hA : A ≠ 0)
    {Q p : Matrix n n ℂ} (hQ : star Q = Q) (hp : p * Q = p) (hpA : p * A = 0) (hpB : p * B = 0)
    (h : ∀ X ∈ W, A * X * (1 - A - B) * Q = 0) : p = 0 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hS.compl
  obtain ⟨R, hR⟩ : ∃ R, R = 1 - A - B := ⟨_, rfl⟩
  rw [← hR] at h c1 c2 c3 c4 c5 c6
  have hAB : ∀ P, P = A ∨ P = B → ∀ X ∈ W, P * X * R * Q = 0 := by
    intro P hP X hX
    rcases hP with hP | hP <;> rw [hP]
    · exact h X hX
    · have hER : E * R = 0 := by rw [← hS.mul_right, mul_assoc, c3, mul_zero]
      have h' := h _ (hW.bracket _ hS.mem _ hX)
      rw [mul_sub, sub_mul, sub_mul, ← mul_assoc, ← mul_assoc, hS.left_mul,
        mul_assoc (A * X) E R, hER, mul_zero, zero_mul, sub_zero] at h'
      rw [← hS.adj_mul, mul_assoc (star E) E X, mul_assoc (star E), mul_assoc (star E), h',
        mul_zero]
  -- the ranges of `A`, `B` and of `R W (A + B)`
  let G : Set (Matrix n n ℂ) :=
    {g | g = A ∨ g = B ∨ ∃ P, (P = A ∨ P = B) ∧ ∃ y ∈ W, g = R * y * P}
  let K : Submodule ℂ (n → ℂ) := Submodule.span ℂ {u | ∃ g ∈ G, ∃ v, u = g *ᵥ v}
  have hmem : ∀ g ∈ G, ∀ M : Matrix n n ℂ, ∀ v, (g * M) *ᵥ v ∈ K := fun g hg M v =>
    Submodule.subset_span ⟨g, hg, M *ᵥ v, (mulVec_mulVec _ _ _).symm⟩
  have hAG : A ∈ G := Or.inl rfl
  have hBG : B ∈ G := Or.inr (Or.inl rfl)
  have hRG : ∀ P, P = A ∨ P = B → ∀ y ∈ W, R * y * P ∈ G := fun P hP y hy =>
    Or.inr (Or.inr ⟨P, hP, y, hy, rfl⟩)
  have hsum : A + B + R = 1 := by rw [hR]; abel
  have hKW : ∀ x ∈ W, ∀ g ∈ G, ∀ v, (x * g) *ᵥ v ∈ K := by
    intro x hx g hg v
    rw [show x * g = A * (x * g) + B * (x * g) + R * (x * g) by
      rw [← add_mul, ← add_mul, hsum, one_mul], add_mulVec, add_mulVec]
    refine K.add_mem (K.add_mem (hmem A hAG _ v) (hmem B hBG _ v)) ?_
    rcases hg with hg | hg | ⟨P, hP, y, hy, hg⟩ <;> rw [hg]
    · rw [← mul_assoc, ← mul_one (R * x * A)]
      exact hmem _ (hRG A (Or.inl rfl) x hx) 1 v
    · rw [← mul_assoc, ← mul_one (R * x * B)]
      exact hmem _ (hRG B (Or.inr rfl) x hx) 1 v
    · -- through the bracket with the part of weight zero
      set D := A * x * A + B * x * B + R * x * R with hD
      obtain ⟨w2, w2', w1, w1'⟩ := hS.weight_mem
        (fun X hX => hW.bracket _ hS.diff_mem X hX) hx
      rw [← hR] at w1 w1'
      have hDW : D ∈ W := by
        rw [show D = x - (A * x * B + B * x * A + (A * x * R + R * x * B) +
          (B * x * R + R * x * A)) by
            nth_rewrite 1 [parts (A := A) (B := B) x]; rw [hD, hR]; abel]
        exact W.sub_mem hx (W.add_mem (W.add_mem (W.add_mem w2 w2') w1) w1')
      have hDP : D * P = P * x * P := by
        rcases hP with hP | hP <;>
          simp only [hP, hD, add_mul, mul_assoc, c2, c4, hS.idem, hS.idem_right, hS.orth, hS.orth',
            mul_zero, add_zero, zero_add]
      have hRD : R * D = R * x * R := by
        simp only [hD, mul_add, ← mul_assoc, c2, c4, c5, zero_mul, zero_add]
      have e : R * (x * (R * y * P)) =
          R * (D * y - y * D) * P * 1 + R * y * P * (x * P) := by
        have e1 : R * (D * y) * P = R * x * R * y * P := by
          rw [← mul_assoc R D y, hRD]
        have e2 : R * (y * D) * P = R * y * P * (x * P) := by
          rw [← mul_assoc R y D, mul_assoc (R * y) D P, hDP]
          simp only [mul_assoc]
        rw [mul_one, mul_sub, sub_mul, e1, e2, sub_add_cancel]
        simp only [mul_assoc]
      rw [e, add_mulVec]
      exact K.add_mem (hmem _ (hRG P hP _ (hW.bracket _ hDW _ hy)) 1 v)
        (hmem _ (hRG P hP y hy) _ v)
  have hK : K = ⊤ := by
    refine hW.eq_top ?_ (fun x hx v hv => ?_) fun c hc v hv => ?_
    · intro h0
      refine hA (Matrix.ext_iff_mulVec.2 fun v => ?_)
      have hv : A *ᵥ v ∈ K := Submodule.subset_span ⟨A, hAG, v, rfl⟩
      rw [h0, Submodule.mem_bot] at hv
      rw [hv, zero_mulVec]
    · induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨g, hg, w, rfl⟩ := hu
        rw [mulVec_mulVec]
        exact hKW x hx g hg w
      | zero => rw [mulVec_zero]; exact K.zero_mem
      | add a b _ _ ha hb => rw [mulVec_add]; exact K.add_mem ha hb
      | smul s a _ ha => rw [mulVec_smul]; exact K.smul_mem _ ha
    · -- the commutant commutes with the three projections
      have hcA : c * A = A * c := by
        rw [← hS.mul_star, ← mul_assoc, hc _ hS.mem, mul_assoc, hc _ (hW.star_mem _ hS.mem),
          ← mul_assoc]
      have hcB : c * B = B * c := by
        rw [← hS.adj_mul, ← mul_assoc, hc _ (hW.star_mem _ hS.mem), mul_assoc, hc _ hS.mem,
          ← mul_assoc]
      have hcR : c * R = R * c := by
        rw [hR, mul_sub, mul_sub, sub_mul, sub_mul, mul_one, one_mul, hcA, hcB]
      have hcg : ∀ g ∈ G, c * g = g * c := by
        intro g hg
        rcases hg with hg | hg | ⟨P, hP, y, hy, hg⟩ <;> rw [hg]
        · exact hcA
        · exact hcB
        · have hcP : c * P = P * c := by rcases hP with hP | hP <;> rw [hP] <;> assumption
          rw [← mul_assoc, ← mul_assoc, hcR, mul_assoc R c y, hc y hy, ← mul_assoc,
            mul_assoc (R * y) c P, hcP, ← mul_assoc]
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨g, hg, w, rfl⟩ := hu
        rw [mulVec_mulVec, hcg g hg]
        exact hmem g hg c w
      | zero => rw [mulVec_zero]; exact K.zero_mem
      | add a b _ _ ha hb => rw [mulVec_add]; exact K.add_mem ha hb
      | smul s a _ ha => rw [mulVec_smul]; exact K.smul_mem _ ha
  have hkill : ∀ g ∈ G, p * g = 0 := by
    intro g hg
    rcases hg with hg | hg | ⟨P, hP, y, hy, hg⟩ <;> rw [hg]
    · exact hpA
    · exact hpB
    · have hPs : star P = P := by
        rcases hP with hP | hP <;> rw [hP]
        exacts [hS.star_left, hS.star_right]
      have h' := congrArg star (hAB P hP _ (hW.star_mem _ hy))
      simp only [star_mul, star_star, star_zero, hQ, c6, hPs] at h'
      calc p * (R * y * P) = p * (Q * (R * (y * P))) := by
            rw [← mul_assoc p Q, hp, mul_assoc]
        _ = 0 := by rw [h', mul_zero]
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [zero_mulVec]
  have hv : v ∈ K := hK ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨g, hg, w, rfl⟩ := hu
    rw [mulVec_mulVec, hkill g hg, zero_mulVec]
  | zero => rw [mulVec_zero]
  | add a b _ _ ha hb => rw [mulVec_add, ha, hb, add_zero]
  | smul s a _ ha => rw [mulVec_smul, ha, smul_zero]

/-- **A twist with an unpaired value gives a pure element.** -/
theorem exists_pure (hS : IsSeed W A B E) (hW : IsTwisted r T W) (hA : A ≠ 0)
    {t : Matrix n n ℂ} (ht : t ∈ T) {a b : ℂ} (hta : t * A = a • A) (hat : A * t = a • A)
    (htb : t * B = b • B) (hbt : B * t = b • B) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℂ} {P : ι → Matrix n n ℂ} (hPs : ∀ k, star (P k) = P k)
    (hP : ∀ j k, P j * P k = if j = k then P j else 0) (hP1 : ∑ k, P k = 1)
    (htP : t = ∑ k, lam k • P k) {l : ι} (hl : P l ≠ 0) (hlA : P l * A = 0)
    (hlB : P l * B = 0)
    (hpair : ∀ k, P k * (1 - A - B) ≠ 0 → a / lam l ≠ lam k / b) :
    ∃ u ∈ W, u ≠ 0 ∧ A * u * (1 - A - B) = u := by
  classical
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hS.compl
  obtain ⟨R, hR⟩ : ∃ R, R = 1 - A - B := ⟨_, rfl⟩
  rw [← hR] at hpair c1 c2 c3 c4 c5 c6 ⊢
  have hu := hW.unitary t ht
  have hB : B ≠ 0 := fun h => hA (by
    rw [← hS.mul_star, ← hS.mul_right, h, mul_zero, zero_mul])
  have hPi : ∀ j, P j * P j = P j := fun j => by rw [hP, if_pos rfl]
  have htl : ∀ k, t * P k = lam k • P k := fun k => JonesRep.mul_spectral hP htP k
  have ha1 := star_mul_self_of_mul_eq_smul hu hta hA
  have hb1 := star_mul_self_of_mul_eq_smul hu htb hB
  have hl1 := star_mul_self_of_mul_eq_smul hu (htl l) hl
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha1
  have hBt : B * star t = star b • B := by
    rw [← hS.star_right, ← star_mul, htb, star_smul, hS.star_right]
  have hPt : ∀ k, P k * star t = star (lam k) • P k := fun k => by
    rw [← hPs k, ← star_mul, htl, star_smul, hPs]
  -- the projection to the value
  let Q := ∑ k with lam k = lam l, P k
  have hQs : star Q = Q := by rw [star_sum]; exact Finset.sum_congr rfl fun k _ => hPs k
  have hlQ : P l * Q = P l := by
    rw [Finset.mul_sum, Finset.sum_eq_single l (fun k _ hk => by rw [hP, if_neg (Ne.symm hk)])
      (by simp), hPi]
  let q := Lagrange.basis (Finset.univ.image lam) id (lam l)
  have hQ : aeval t q = Q := by
    calc aeval t q = ∑ k, q.eval (lam k) • P k := by
          conv_lhs => rw [← mul_one (aeval t q), ← hP1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => JonesRep.aeval_mul_of_mul_eq_smul (htl k) q
      _ = Q := by
          simp only [Q, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : lam k = lam l
          · rw [if_pos hk, hk]
            rw [show q.eval (lam l) = 1 from Lagrange.eval_basis_self
              (Function.injective_id.injOn) (Finset.mem_image_of_mem lam (Finset.mem_univ l)),
              one_smul]
          · rw [if_neg hk, show q.eval (lam k) = 0 from Lagrange.eval_basis_of_ne (v := id)
              (Ne.symm hk) (Finset.mem_image_of_mem lam (Finset.mem_univ k)), zero_smul]
  have hQR : Q * R = R * Q := by
    have htR : Commute R t := by
      show R * t = t * R
      rw [hR, mul_sub, mul_sub, sub_mul, sub_mul, mul_one, one_mul, hta, hat, htb, hbt]
    rw [← hQ]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
      (Polynomial.aeval_mem_adjoin_singleton ℂ t) htR).symm.eq
  by_contra! hne
  -- the filter at the value `a * star (lam l)` of the conjugation
  refine hl (hS.eq_zero_of_forall_mul_eq_zero hW hA hQs hlQ hlA hlB fun X hX => ?_)
  rw [← hR]
  let μ := a * star (lam l)
  let S : Finset ℂ := (Finset.univ.filter fun k => lam k ≠ lam l).image
      (fun k => a * star (lam k)) ∪
    (Finset.univ.filter fun k => P k * R ≠ 0).image fun k => lam k * star b
  have hμS : μ ∉ S := by
    simp only [S, μ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, not_exists, not_and]
    refine ⟨fun k hk h => hk (star_injective (mul_left_cancel₀ ha0 h)),
      fun k hk h => hpair k hk ?_⟩
    rw [div_eq_mul_inv, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left hl1,
      ← eq_inv_of_mul_eq_one_left hb1]
    exact h.symm
  let p := Lagrange.basis (insert μ S) id μ
  have hpμ : p.eval μ = 1 :=
    Lagrange.eval_basis_self Function.injective_id.injOn (Finset.mem_insert_self μ S)
  have hp0 : ∀ ν ∈ S, p.eval ν = 0 := fun ν hν => Lagrange.eval_basis_of_ne (v := id)
    (fun h : μ = ν => hμS (h ▸ hν)) (Finset.mem_insert_of_mem hν)
  let f := JonesRep.conjMap t (star t)
  have hf : ∀ Y ∈ W, f Y ∈ W := fun Y hY => by
    rw [JonesRep.conjMap_apply]; exact hW.conj t ht Y hY
  obtain ⟨-, -, hw, -⟩ := hS.weight_mem (fun Y hY => hW.bracket _ hS.diff_mem Y hY) hX
  rw [← hR] at hw
  have h1 : aeval f p (A * X * R) = A * X * R * Q := by
    conv_lhs => rw [← mul_one (A * X * R), ← hP1, Finset.mul_sum, map_sum]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he : f (A * X * R * P k) = (a * star (lam k)) • (A * X * R * P k) := by
      rw [JonesRep.conjMap_apply,
        show t * (A * X * R * P k) * star t = t * A * X * R * (P k * star t) by
          simp only [mul_assoc],
        hta, hPt, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_smul,
        mul_comm]
    rw [JonesRep.aeval_apply_of_apply_eq_smul he]
    by_cases hk : lam k = lam l
    · rw [if_pos hk, hk, hpμ, one_smul]
    · rw [if_neg hk, hp0 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩))), zero_smul]
  have h2 : aeval f p (R * X * B) = 0 := by
    conv_lhs => rw [← one_mul (R * X * B), ← hP1, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : P k * R = 0
    · rw [← mul_assoc, ← mul_assoc, hk, zero_mul, zero_mul, map_zero]
    have he : f (P k * (R * X * B)) = (lam k * star b) • (P k * (R * X * B)) := by
      rw [JonesRep.conjMap_apply,
        show t * (P k * (R * X * B)) * star t = t * P k * (R * X) * (B * star t) by
          simp only [mul_assoc],
        htl, hBt, smul_mul_assoc, smul_mul_smul_comm]
      simp only [mul_assoc]
    rw [JonesRep.aeval_apply_of_apply_eq_smul he, hp0 _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩))), zero_smul]
  have hmem : A * X * R * Q ∈ W := by
    have h := JonesRep.aeval_apply_mem (M := W) hf p hw
    rwa [map_add, h1, h2, add_zero] at h
  by_contra h0
  refine hne _ hmem h0 ?_
  simp only [← mul_assoc, hS.idem]
  rw [mul_assoc (A * X * R) Q R, hQR, ← mul_assoc, mul_assoc (A * X) R R, c5]

end IsSeed

end WRT.LarsenWang

end
