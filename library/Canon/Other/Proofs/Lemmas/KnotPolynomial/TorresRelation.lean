import Canon.Other.Proofs.Lemmas.Braid.BlockCable.DeletedClosure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialAdjugate
import Canon.Other.Proofs.Lemmas.LinearAlgebra.CyclicMonomialDet

/-!
# Torres' relation for the Alexander–Conway function, with its sign

Where the variable of a component `K` is one, the coloured Burau matrix of a closed braid is
block triangular: one monomial cycle for `K` and the matrix of the braid without its strands. So
the function is that of the other components times `t ^ lk - t ^ -lk`, the sign included, where
`t ^ lk` is the product of their variables to their linking numbers with `K`.

## Main results

* `Canon.Link.IsAlexanderConwayFunction.apply_of_component_one`
* `Canon.Link.IsAlexanderConwayFunction.apply_snoc_zero`

## See more

* G. Torres, *On the Alexander polynomial*, Ann. of Math. 57 (1953).
-/

noncomputable section

open Complex Matrix

namespace Canon.Link.IsAlexanderConwayFunction

open BraidGroup BraidWord CableFormula

/-- Torres' relation: `L'` is `L` with one more component `K`, and `lk` are the linking numbers
of the components of `L` with `K`. -/
theorem apply_of_component_one {L L' : Link} {f : (Fin L.numComponents → ℂ) → ℂ}
    {f' : (Fin L'.numComponents → ℂ) → ℂ} (hf : L.IsAlexanderConwayFunction f)
    (hf' : L'.IsAlexanderConwayFunction f') {ι : Fin L.numComponents → Fin L'.numComponents}
    (hι : Function.Injective ι) (K : Fin L'.numComponents)
    (hK : ∀ j, j ≠ K ↔ j ∈ Set.range ι) (hcurve : ∀ i, L'.curve (ι i) = L.curve i)
    (lk : Fin L.numComponents → ℤ) (hlk : ∀ i (hi : ι i ≠ K), L'.linkingNumber hi = lk i)
    {v : Fin L'.numComponents → ℂ} (hvK : v K = 0)
    (hv : ∀ i, exp (v (ι i)) ≠ exp (-v (ι i))) :
    f' v = (exp (∑ i, (lk i : ℂ) * v (ι i)) - exp (-∑ i, (lk i : ℂ) * v (ι i))) *
      f (v ∘ ι) := by
  classical
  obtain ⟨L₁, hiso, hg⟩ := L'.exists_isIsotopic_isGeneric
  obtain ⟨⟨L'', φ', hφ'⟩, rfl, -⟩ :=
    (L₁.blackboard hg.immersed).exists_isIsotopic_toLink_eq hiso.symm
  obtain ⟨N', β, c, hc⟩ := BraidGroup.exists_isLabelledClosure ⟨L'', φ', hφ'⟩
  obtain ⟨n, rfl⟩ : ∃ n, N' = n + 1 := by
    obtain ⟨p, -⟩ := hc.surjective K
    exact ⟨N' - 1, by have := p.isLt; omega⟩
  -- the word, and the word without the strands of `K`
  let φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) := fun i => φ' (ι i)
  have hφ : ∀ i, IsFraming (L.curve i) (φ i) := fun i => hcurve i ▸ hφ' (ι i)
  let s : Fin (n + 1) → ℕ := fun p => if c p = K then 0 else 1
  have hs₁ : ∀ p, s p ≤ 1 := fun p => by simp only [s]; split_ifs <;> omega
  have hs : ∀ p, s p = 1 ↔ c p ≠ K := fun p => by simp only [s]; split_ifs with h <;> simp [h]
  obtain ⟨w, rfl, cV₀, hV₀, hcV₀⟩ := hc.exists_deletion ⟨L, φ, hφ⟩ hι hcurve (fun _ => rfl) s hs₁
    fun p => (hs p).trans (hK (c p))
  obtain ⟨w₁, hw₁, hweight⟩ := hc.exists_prod_underWeight (A := ℂˣ)
  have hm : L.numComponents ≠ 0 := hf.1.1
  obtain ⟨q, hq⟩ := hc.surjective (ι ⟨0, Nat.pos_of_ne_zero hm⟩)
  have hcq : c q ≠ K := hq ▸ (hK _).2 ⟨_, rfl⟩
  have hsq : s q = 1 := (hs q).2 hcq
  obtain ⟨k, hk⟩ : ∃ k, ∑ p, s p = k + 1 := by
    have := Finset.single_le_sum (f := s) (fun p _ => Nat.zero_le _) (Finset.mem_univ q)
    exact ⟨∑ p, s p - 1, by omega⟩
  obtain ⟨V, cV, hV, hclV, hcV⟩ : ∃ (V : BraidWord (k + 1))
      (cV : Fin (k + 1) → Fin L.numComponents), natLetters V = blockLetters w s ∧
        IsLabelledClosure (ofWord V) ⟨L, φ, hφ⟩ cV ∧
          ∀ p (hp : s p = 1), ι (cV (keptPlace hk hp)) = c p := by
    have key : ∀ M (hM : ∑ p, s p = M), ∃ (V : BraidWord M)
        (cV : Fin M → Fin L.numComponents), natLetters V = blockLetters w s ∧
          IsLabelledClosure (ofWord V) ⟨L, φ, hφ⟩ cV ∧
            ∀ p (hp : s p = 1), ι (cV (keptPlace hM hp)) = c p := by
      rintro M rfl
      exact ⟨w.blockCable s, cV₀, natLetters_blockCable w s, hV₀, hcV₀⟩
    exact key _ hk
  set π := toPerm (ofWord w) with hπ
  have hcyc : ∀ p p', c p = c p' ↔ π.SameCycle p p' := hc.apply_eq_iff
  have hperm : ∀ p, c (π p) = c p := fun p => (hcyc _ _).2 ⟨-1, by simp⟩
  let u : Fin (n + 1) → ℂ := v ∘ c
  let u' : Fin (k + 1) → ℂ := (v ∘ ι) ∘ cV
  have hu' : ∀ p (hp : s p = 1), u' (keptPlace hk hp) = u p := fun p hp =>
    congrArg v (hcV p hp)
  have hu0 : ∀ p, s p ≠ 1 → u p = 0 := fun p hp =>
    (congrArg v (not_not.1 fun h => hp ((hs p).2 h))).trans hvK
  set Λ := ∑ i, (lk i : ℂ) * v (ι i) with hΛ
  have hlink : ∀ i, (⟨L'', φ', hφ'⟩ : SpatialFramedLink).linkingMatrix (ι i) K = lk i := fun i =>
    (dif_neg ((hK _).2 ⟨i, rfl⟩)).trans (hlk i _)
  have hsymm : ∀ i j, (⟨L'', φ', hφ'⟩ : SpatialFramedLink).linkingMatrix i j =
      (⟨L'', φ', hφ'⟩ : SpatialFramedLink).linkingMatrix j i := fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · simp only [SpatialFramedLink.linkingMatrix, dif_neg h, dif_neg (Ne.symm h),
        Link.linkingNumber]
      exact linkingNumber_comm (L''.areDisjointLoops (Ne.symm h))
  -- the determinant
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := burauMatrix w (squareUnits u)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (1 - B).updateRow q (Pi.single q 1)
  let b : Fin (n + 1) → Bool := fun p => decide (c p = K)
  have hone : ∀ p, c p = K → squareUnits u p = 1 := fun p hp => Units.ext (by
    simp [squareUnits, u, hp, hvK])
  have hrow : ∀ p, c p = K → ∀ p', M p p' = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) p p' -
      Pi.single (M := fun _ => ℂ) (π p)
        ((underWeight w₁ (squareUnits u) p : ℂˣ) : ℂ) p' := fun p hp p' => by
    have hpq : p ≠ q := fun e => hcq (e ▸ hp)
    have hfix : labelThrough w₁ (squareUnits u) p = 1 := by
      rw [labelThrough_eq_comp_toPerm, hw₁]
      exact hone _ ((hperm p).trans hp)
    simp only [M, B, Matrix.updateRow_ne hpq, Matrix.sub_apply]
    rw [← burauMatrix_eq_of_ofWord_eq hw₁, burauMatrix_apply_of_labelThrough_eq_one w₁ _ hfix, hw₁]
  have htri : M.BlockTriangular b := fun p p' hlt => by
    simp only [b, Bool.lt_iff, decide_eq_false_iff_not, decide_eq_true_eq] at hlt
    obtain ⟨hp', hp⟩ := hlt
    rw [hrow p hp, Matrix.one_apply_ne (fun e => hp' (by rw [← e]; exact hp)), Pi.single_eq_of_ne,
      sub_zero]
    rintro rfl
    exact hp' ((hperm p).trans hp)
  have hblockK : (M.toSquareBlock b true).det = 1 - exp (2 * Λ) := by
    obtain ⟨p₀, hp₀⟩ := hc.surjective K
    rw [det_toSquareBlock_of_sameCycle (π := π)
      (a := fun p => ((underWeight w₁ (squareUnits u) p : ℂˣ) : ℂ))
      ⟨p₀, decide_eq_true hp₀⟩ (fun p hp r => by
        rw [← hcyc, decide_eq_true_iff, of_decide_eq_true hp]
        exact eq_comm)
      fun p hp p' _ => hrow p (of_decide_eq_true hp) p']
    have h := congrArg (fun x : ℂˣ => (x : ℂ)) (hweight K (squareUnits v))
    simp only [Units.coe_prod, apply_ite (fun x : ℂˣ => (x : ℂ)), Units.val_one] at h
    rw [Finset.prod_congr rfl fun p _ => if_congr decide_eq_true_iff rfl rfl,
      show squareUnits u = squareUnits v ∘ c from rfl, h,
      ← Fintype.prod_of_injective ι hι (fun i => exp (2 * ((lk i : ℂ) * v (ι i)))) _
        (fun j hj => ?_) (fun i => ?_), ← exp_sum, ← Finset.mul_sum]
    · have hjK : j = K := not_not.1 fun e => hj ((hK j).1 e)
      simp [squareUnits, hjK, hvK]
    · rw [hlink]
      simp only [squareUnits, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← exp_int_mul]
      ring_nf
  have hblockV : (M.toSquareBlock b false).det =
      (1 - burauMatrix V (squareUnits u')).adjugate (keptPlace hk hsq) (keptPlace hk hsq) := by
    let place : {p // b p = false} → Fin (k + 1) := fun p =>
      keptPlace hk ((hs p.1).2 (of_decide_eq_false p.2))
    have hbij : Function.Bijective place := by
      refine ⟨fun p r h => Subtype.ext (keptPlace_injective hk _ _ h), fun a => ?_⟩
      obtain ⟨p, hp, rfl⟩ := exists_keptPlace_eq hs₁ hk a
      exact ⟨⟨p, decide_eq_false ((hs p).1 hp)⟩, rfl⟩
    rw [Matrix.adjugate_apply, ← det_submatrix_equiv_self (Equiv.ofBijective place hbij)]
    refine congrArg det (Matrix.ext fun p r => ?_)
    have hp : s p.1 = 1 := (hs p.1).2 (of_decide_eq_false p.2)
    have hr : s r.1 = 1 := (hs r.1).2 (of_decide_eq_false r.2)
    simp only [toSquareBlock_def, Matrix.of_apply, Matrix.submatrix_apply, Equiv.ofBijective_apply,
      place, M]
    have hsπ : s = s ∘ toPerm (ofWord w) := funext fun p => by
      simp only [s, Function.comp_apply, ← hπ, hperm p]
    have hinj : ∀ {x y : Fin (n + 1)} (hx : s x = 1) (hy : s y = 1),
        keptPlace hk hx = keptPlace hk hy ↔ x = y := fun hx hy =>
      ⟨keptPlace_injective hk hx hy, fun e => by subst e; rfl⟩
    by_cases hpq : p.1 = q
    · rw [Matrix.updateRow_apply, if_pos hpq, Matrix.updateRow_apply,
        if_pos ((hinj hp hsq).2 hpq)]
      simp [Pi.single_apply, hinj hr hsq]
    · rw [Matrix.updateRow_ne hpq, Matrix.updateRow_ne fun e => hpq ((hinj hp hsq).1 e),
        Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply,
        burauMatrix_deleted w s hs₁ V hk (squareUnits u) (squareUnits u') hV
          (fun a ha => Units.ext (by simp [squareUnits, hu0 a ha]))
          (fun a ha => Units.ext (by simp [squareUnits, hu' a ha])) s hsπ hk p.1 r.1 hp hr]
      simp only [hinj hp hr, B]
  have hadj : (1 - burauMatrix w (squareUnits u)).adjugate q q = (1 - exp (2 * Λ)) *
      (1 - burauMatrix V (squareUnits u')).adjugate (keptPlace hk hsq) (keptPlace hk hsq) := by
    rw [Matrix.adjugate_apply, show ((1 - burauMatrix w (squareUnits u)).updateRow q
      (Pi.single q 1)) = M from rfl, htri.det_fintype, Fintype.prod_bool, hblockK, hblockV]
  -- the factors
  have hcross : crossingSum w u = crossingSum V u' + Λ := by
    rw [crossingSum_deleted w s hs₁ V hk u u' hV hu']
    refine congrArg (_ + ·) ?_
    let vv : Fin L''.numComponents → ℕ × ℂ := fun j => (if j = K then 0 else 1, v j)
    rw [show (fun p => (s p, u p)) = vv ∘ c from rfl, hc.crossingLabelSum_eq (fun x y => by
      simp only [and_comm, add_comm]) vv]
    have hterm : ∀ j l, (if (vv j).1 = 1 ∧ (vv l).1 = 1 then 0 else ((vv j).2 + (vv l).2) / 2) =
        (if j = K then v l / 2 else 0) + (if l = K then v j / 2 else 0) := fun j l => by
      by_cases hj : j = K <;> by_cases hl : l = K <;> simp [vv, hj, hl, hvK]
    simp only [hterm, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j l => if j = K then _ else _)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hsymm K, zsmul_eq_mul]
    rw [← two_mul, Finset.mul_sum, hΛ]
    refine (Fintype.sum_of_injective ι hι _ _ (fun j hj => ?_) fun i => ?_).symm
    · rw [show j = K from not_not.1 fun e => hj ((hK j).1 e), hvK]
      simp
    · rw [hlink]
      ring
  have hsum : ∑ a, u' a = ∑ p, u p := by
    rw [sum_keptPlace hs₁ hk]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · exact hu' p hp
    · exact (hu0 p hp).symm
  have htail : ∑ a ∈ Finset.Ioi (keptPlace hk hsq), 2 * u' a =
      ∑ p ∈ Finset.Ioi q, 2 * u p := by
    have e : ∀ {m : ℕ} (S : Finset (Fin m)) (g : Fin m → ℂ),
        ∑ x ∈ S, g x = ∑ x, if x ∈ S then g x else 0 := fun S g => by simp
    rw [e (Finset.Ioi (keptPlace hk hsq)), e (Finset.Ioi q), sum_keptPlace hs₁ hk]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp h₁ h₂ h₃
    · rw [hu' p hp]
    · exfalso
      refine h₂ (Finset.mem_Ioi.2 ?_)
      rcases lt_trichotomy q p with h | h | h
      · exact h
      · subst h
        exact absurd (Finset.mem_Ioi.1 h₁) (lt_irrefl _)
      · have := blockStart_add_le s h
        have h₁' : blockStart s q < blockStart s p := Fin.lt_def.1 (Finset.mem_Ioi.1 h₁)
        omega
    · exfalso
      refine h₁ (Finset.mem_Ioi.2 (Fin.lt_def.2 (show blockStart s q < blockStart s p from ?_)))
      have := blockStart_add_le s (Finset.mem_Ioi.1 h₃)
      omega
    · rfl
    · rw [hu0 p hp, mul_zero]
    · rfl
  have hcard : L''.numComponents = L.numComponents + 1 := by
    have h : Finset.univ.image ι = ({K}ᶜ : Finset (Fin L''.numComponents)) := by
      ext j
      simp [hK j]
    have h' := congrArg Finset.card h
    rw [Finset.card_image_of_injective _ hι, Finset.card_compl] at h'
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h'
    omega
  have hsign : (-1 : ℂ) ^ (n + w.length) = -(-1) ^ (k + V.length) := by
    have h1 := hc.neg_one_pow_strands
    have h2 := hclV.neg_one_pow_strands
    rw [show n + 1 + w.length = n + w.length + 1 by ring, pow_succ,
      show (⟨L'', φ', hφ'⟩ : SpatialFramedLink).numComponents = L.numComponents + 1 from hcard,
      pow_succ] at h1
    rw [show k + 1 + V.length = k + V.length + 1 by ring, pow_succ] at h2
    linear_combination -h1 - h2
  have hfactor : adjugateFactor w q u =
      -exp (-Λ) * adjugateFactor V (keptPlace hk hsq) u' := by
    simp only [adjugateFactor, squareUnits, Units.val_mk0, ← exp_sum, hsign, htail, hsum,
      hu' q hsq, hcross]
    rw [show ∑ p, u p - u q - (crossingSum V u' + Λ) =
      -Λ + (∑ p, u p - u q - crossingSum V u') by ring, exp_add]
    ring
  -- both sides
  have hm' : L''.numComponents ≠ 1 := by omega
  have hd : exp (v (c q)) - exp (-v (c q)) ≠ 0 := by
    obtain ⟨i, hi⟩ := (hK _).1 hcq
    exact hi ▸ sub_ne_zero.2 (hv i)
  have e1 := hf'.mul_eq_adjugate_of_ne_one hm' hc q v
  have e2 := hf.mul_eq_adjugate hclV (keptPlace hk hsq) (v := v ∘ ι) hv
  rw [show (v ∘ ι) (cV (keptPlace hk hsq)) = v (c q) from hu' q hsq] at e2
  refine mul_right_cancel₀ hd ?_
  rw [mul_assoc, e2, e1, hfactor, hadj, one_sub_exp_two_mul]
  have hexp : exp (-Λ) * exp Λ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination (exp Λ - exp (-Λ)) * adjugateFactor V (keptPlace hk hsq) u' *
    (1 - burauMatrix V (squareUnits u')).adjugate (keptPlace hk hsq) (keptPlace hk hsq) * hexp

/-- Torres' relation with the last component at the variable one. -/
theorem apply_snoc_zero {L L' : Link} {n : ℕ} (hn : L.numComponents = n)
    (hn' : L'.numComponents = n + 1)
    (hcurve : ∀ i : Fin n, L'.curve (i.castSucc.cast hn'.symm) = L.curve (i.cast hn.symm))
    {f : (Fin L.numComponents → ℂ) → ℂ} {f' : (Fin L'.numComponents → ℂ) → ℂ}
    (hf : L.IsAlexanderConwayFunction f) (hf' : L'.IsAlexanderConwayFunction f')
    (lk : Fin n → ℤ) (hlk : ∀ i (hi : i.castSucc.cast hn'.symm ≠ (Fin.last n).cast hn'.symm),
      L'.linkingNumber hi = lk i)
    (w : Fin L.numComponents → ℂ) (hw : ∀ i, exp (w i) ≠ exp (-w i)) :
    f' (fun j => (Fin.snoc (fun i : Fin n => w (i.cast hn.symm)) (0 : ℂ) : Fin (n + 1) → ℂ)
        (j.cast hn')) =
      (exp (∑ i, (lk i : ℂ) * w (i.cast hn.symm)) -
        exp (-∑ i, (lk i : ℂ) * w (i.cast hn.symm))) * f w := by
  subst hn
  have h := apply_of_component_one hf hf' (ι := fun i => i.castSucc.cast hn'.symm)
    (fun a b hab => Fin.castSucc_injective _ (Fin.cast_injective _ hab))
    ((Fin.last _).cast hn'.symm) (fun j => ?_) hcurve lk hlk
    (v := fun j => (Fin.snoc w (0 : ℂ) : Fin (L.numComponents + 1) → ℂ) (j.cast hn'))
    (by simp) (fun i => by simpa using hw i)
  · simpa [Function.comp_def] using h
  · refine ⟨fun hj => ?_, ?_⟩
    · obtain ⟨i, hi⟩ | hl := Fin.eq_castSucc_or_eq_last (j.cast hn')
      · exact ⟨i, by ext; simpa using (congrArg Fin.val hi).symm⟩
      · exact absurd (by ext; simpa using congrArg Fin.val hl) hj
    · rintro ⟨i, rfl⟩ h
      exact absurd (Fin.cast_injective _ h) i.castSucc_ne_last

end Canon.Link.IsAlexanderConwayFunction

end
