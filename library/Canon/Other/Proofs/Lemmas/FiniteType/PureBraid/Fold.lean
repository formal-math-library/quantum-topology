import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.FarClaspFold
import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Rules

/-!
# Negligible braids are closed under folding

Let `z` be a pure braid and `x` the clasp of the first and the last strand. The first and the last
strand of a ball are given fingers to the outside, so that `z` and `x` may meet on different
parts of them. When, with one more straight strand, `z` commutes with all loops of that strand up
to negligible braids, the parts let `x` pass `z`, and `z` commutes with `x` up to negligible
braids. The general clasp is a conjugate of this one.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Manifold commutatorElement

namespace Canon.BraidWord

variable {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}
  {o : ManifoldOrientation J M} {m : ℕ} {G : ProperLink J M c a → ProperLink J M c a → Prop}
  {e : EuclideanSpace ℝ (Fin 3) → M} {L : ProperLink J M c a}

/-! ### A link that sees straight strands -/

/-- With straight strands in the place of a braid the link sees straight strands. -/
theorem SeesBraidIn.relinked_nil {w : BraidWord m} (h : SeesBraidIn e w L)
    (h₀ : IsStrands (Layer.strands ([] : List (Layer m)))) :
    SeesBraidIn e ([] : BraidWord m) (h.relinkLink h₀) where
  isOpenEmbedding := h.isOpenEmbedding
  contMDiff := h.contMDiff
  bijective := h.bijective
  isPure := by simp [BraidGroup.ofWord]
  inter_box := by
    have hnil : Layer.strands ([] : List (Layer m)) = strand ([] : BraidWord m) := by
      rw [← Layer.strand_eq_strands]; rfl
    have himg : (h.relinkLink h₀).image =
        relink e (strand w) (Layer.strands ([] : List (Layer m))) '' L.image := by
      simp only [ProperLink.image, relinkLink, image_union, image_iUnion, range_comp', image_image]
    rw [himg]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨r, hr, rfl⟩, hmem⟩
      rcases h.inside_or_outside hr with ⟨p, z, hz, rfl⟩ | hr'
      · rw [h.relink_strand _ p hz, hnil]
        exact ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩
      · rw [relink_of_notMem _ hr'] at hmem
        exact absurd hmem hr'
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨?_, mem_image_of_mem _ (geometricBraid_subset_box _ hv)⟩
      obtain ⟨p, z, hz, rfl⟩ := mem_iUnion.1 hv
      exact ⟨_, (h.inter_box.symm.subset ⟨_, mem_iUnion.2 ⟨p, z, hz, rfl⟩, rfl⟩).1,
        by rw [h.relink_strand _ p hz, hnil]⟩

/-- Strands put in the place of the straight ones give what they give in the place of the
braid. -/
theorem SeesBraidIn.relinkClass_relinked_nil {w : BraidWord m} (h : SeesBraidIn e w L)
    (h₀ : IsStrands (Layer.strands ([] : List (Layer m))))
    {S : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStrands S) :
    (h.relinked_nil h₀).relinkClass S = h.relinkClass S := by
  set h' := h.relinked_nil h₀
  have hnil : Layer.strands ([] : List (Layer m)) = strand ([] : BraidWord m) := by
    rw [← Layer.strand_eq_strands]; rfl
  have key : ∀ x ∈ L.image, relink e (strand ([] : BraidWord m)) S
      (relink e (strand w) (Layer.strands ([] : List (Layer m))) x) =
      relink e (strand w) S x := by
    intro x hx
    rcases h.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hx'
    · rw [h.relink_strand _ p hz, h.relink_strand S p hz, hnil]
      exact h'.relink_strand S p hz
    · simp only [relink_of_notMem _ hx']
  rw [h'.relinkClass_eq hS, h.relinkClass_eq hS]
  refine Quot.eqvGen_sound (.rel _ _ (ProperLink.isIsotopic_of_range_eq (fun i => ⟨?_, ?_⟩)
    fun i => ⟨?_, ?_, ?_⟩))
  · exact congrArg range (funext fun t => key _ (circle_mem_image L i t))
  · refine ⟨0, 0, key _ (circle_mem_image L i 0), ?_⟩
    show SameRay ℝ (curveVelocity J (fun t => relink e (strand ([] : BraidWord m)) S
      (relink e (strand w) (Layer.strands ([] : List (Layer m))) (L.circle i t))) 0 :
        EuclideanSpace ℝ (Fin 3))
      (curveVelocity J (fun t => relink e (strand w) S (L.circle i t)) 0)
    rw [funext fun t => key _ (circle_mem_image L i t)]
    exact SameRay.rfl
  · exact image_congr fun t ht => key _ (arc_mem_image L i ht)
  · exact key _ (arc_mem_image L i (by simp))
  · exact key _ (arc_mem_image L i (by simp))

/-! ### Passing -/

open BraidGroup Finger

/-- A negligible braid stays so with straight strands added. -/
theorem IsNegligible.inclusion {M' : ℕ} (hM : m ≤ M') {g : BraidGroup m}
    (hg : IsNegligible o G g) : IsNegligible o G (BraidGroup.inclusion hM g) := by
  obtain ⟨v, rfl⟩ := ofWord_surjective g
  exact isNegligible_inclusion hM hg.1 fun L L' hr => hg.2 v rfl L L' hr

/-- The braid `z` and the clasp of the first and the last strand pass each other in any ball. -/
theorem Finger.moveClass_pass (h : SeesBraidIn e ([] : BraidWord m) L)
    (hpos : Skein.IsPositiveEmbedding o e) (hm : 2 ≤ m) {wz wx wt : BraidWord m}
    (hz : toPerm (BraidGroup.ofWord wz) = 1) (ht : toPerm (BraidGroup.ofWord wt) = 1)
    (hx : BraidGroup.ofWord wx = farClasp m (m - 1))
    (hloop₂ : IsNegligible o G
      ⁅BraidGroup.inclusion m.le_succ (BraidGroup.ofWord wz), farClasp (m + 1) m⁆)
    (hloop₁ : IsNegligible o G
      ⁅shift 1 (show 1 + m ≤ m + 1 by omega) (BraidGroup.ofWord wz), farClasp (m + 1) m⁆) :
    (h.relinkClass (Layer.strands (Layer.ofWord (wx ++ wz ++ wt)))).moveClass G =
      (h.relinkClass (Layer.strands (Layer.ofWord (wz ++ wx ++ wt)))).moveClass G := by
  have hz₀ : toPerm (BraidGroup.ofWord wz) = 1 := hz
  set N := negligibleSubgroup o G (m + 4)
  have hN : N.Normal := negligibleSubgroup_normal o G (m + 4)
  set q : BraidGroup (m + 4) →* BraidGroup (m + 4) ⧸ N := QuotientGroup.mk' N
  set z := BraidGroup.ofWord wz
  set X := shift 2 (show 2 + m ≤ m + 4 by omega) (farClasp m (m - 1)) with hX
  set Y := shift 2 (show 2 + m ≤ m + 4 by omega) z with hY
  set T := shift 2 (show 2 + m ≤ m + 4 by omega) (BraidGroup.ofWord wt) with hT
  set A := BraidGroup.ofWord (wordL m true) with hA
  set B := BraidGroup.ofWord (wordR m true) with hB
  have hA' : A = natGen (m + 4) 1 := by
    rw [hA, natGen_of_lt (show 1 < m + 4 - 1 by omega)]
    simp [wordL, BraidGroup.ofWord]
  have hB' : B = natGen (m + 4) (m + 1) := by
    rw [hB, natGen_of_lt (show m + 1 < m + 4 - 1 by omega)]
    simp [wordR, BraidGroup.ofWord]
  -- shifts inside the wider braid group
  set s₁ := shift (n := m + 4) 1 (show 1 + (m + 1) ≤ m + 4 by omega)
  set s₂ := shift (n := m + 4) 2 (show 2 + (m + 1) ≤ m + 4 by omega)
  have hY₁ : s₁ (shift 1 (show 1 + m ≤ m + 1 by omega) z) = Y := by
    rw [← MonoidHom.comp_apply, hY]
    congr 1
    exact hom_ext fun i => by simp [s₁]; congr 1; exact Fin.ext (by simp; omega)
  have hY₂ : s₂ (BraidGroup.inclusion m.le_succ z) = Y := by
    rw [← MonoidHom.comp_apply, hY]
    congr 1
    exact hom_ext fun i => by simp [s₂]
  have hpure : toPerm X = 1 ∧ toPerm Y = 1 ∧ toPerm T = 1 := by
    have : ∀ g : BraidGroup m, toPerm g = 1 →
        toPerm (shift 2 (show 2 + m ≤ m + 4 by omega) g) = 1 := fun g hg => by
      rw [shift_two_eq, shift_one_eq]
      simp [toPerm_inclusion _ g hg]
    refine ⟨this _ ?_, this _ hz, this _ ht⟩
    simp [farClasp, natGen_of_lt (show m - 1 - 1 < m - 1 by omega), pow_two]
  have neg₁ : ∀ g : BraidGroup (m + 1), IsNegligible o G g → q (s₁ g) = 1 ∧ q (s₂ g) = 1 := by
    intro g hg
    have hi : BraidGroup.inclusion (show m + 1 ≤ m + 4 by omega) g ∈ N := hg.inclusion _
    constructor <;> refine (QuotientGroup.eq_one_iff _).2 ?_
    · simp only [s₁, shift_one_eq]
      exact hN.conj_mem _ hi _
    · simp only [s₂, shift_two_eq, shift_one_eq]
      exact hN.conj_mem _ (hN.conj_mem _ hi _) _
  -- the clasp seen as loops of a further strand
  set F := farClasp (m + 1) m with hF
  have hFX₁ : A⁻¹ * X * A = s₁ F := by
    have e := inv_mul_shift_farClasp (N := m + 1) (M := m) (k := m - 1) (by omega) (by omega)
      (by omega)
    rw [show m - 1 + 1 = m by omega] at e
    rw [hF, ← e, map_mul, map_mul, map_inv]
    simp only [s₁, shift_natGen _ (show 0 < m + 1 - 1 by omega), hA']
    congr 2
    rw [hX, ← MonoidHom.comp_apply]
    congr 1
    exact hom_ext fun i => by simp; congr 1; exact Fin.ext (by simp; omega)
  have hF₂ : B * X * B⁻¹ = s₂ F := by
    have e := conj_farClasp (N := m + 1) (k := m - 1) (by omega) (by omega)
    rw [← inclusion_farClasp m.le_succ (show 1 ≤ m - 1 by omega) (by omega),
      show m - 1 + 1 = m by omega] at e
    rw [hF, ← e, map_mul, map_mul, map_inv]
    simp only [s₂, shift_natGen _ (show m - 1 < m + 1 - 1 by omega)]
    rw [show 2 + (m - 1) = m + 1 by omega, ← hB']
    congr 2
    rw [hX, ← MonoidHom.comp_apply]
    congr 1
    exact hom_ext fun i => by simp
  have c₁ : Commute (q (A * Y * A⁻¹)) (q X) := by
    have h1 := (neg₁ _ hloop₁).1
    rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_commute, hY₁,
      ← hFX₁] at h1
    have h2 := h1.map (MulAut.conj (q A)).toMonoidHom
    simpa [mul_assoc] using h2
  have c₂ : Commute (q (B⁻¹ * Y * B)) (q X) := by
    have h1 := (neg₁ _ hloop₂).2
    rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_commute, hY₂,
      ← hF₂] at h1
    have h2 := h1.map (MulAut.conj (q B)⁻¹).toMonoidHom
    simpa [mul_assoc] using h2
  have c₃ : Commute Y (A⁻¹ * (B * X * B⁻¹) * A) := by
    have h1 := (commute_shift_farClasp (show 1 + m ≤ m + 2 by omega) z).map
      (shift (n := m + 4) 1 (show 1 + (m + 2) ≤ m + 4 by omega))
    rw [← inv_mul_shift_farClasp (show 1 + (m + 1) ≤ m + 2 by omega) (show 1 ≤ m by omega)
      (by omega), map_mul, map_mul, map_inv, shift_natGen _ (show 0 < m + 2 - 1 by omega),
      ← hA'] at h1
    have e₁ : shift 1 (show 1 + (m + 2) ≤ m + 4 by omega)
        (shift 1 (show 1 + m ≤ m + 2 by omega) z) = Y := by
      rw [← MonoidHom.comp_apply, hY]
      congr 1
      exact hom_ext fun i => by simp; congr 1; exact Fin.ext (by simp; omega)
    have e₂ : shift 1 (show 1 + (m + 2) ≤ m + 4 by omega)
        (shift 1 (show 1 + (m + 1) ≤ m + 2 by omega) (farClasp (m + 1) m)) = B * X * B⁻¹ := by
      rw [hF₂, ← MonoidHom.comp_apply]
      congr 1
      exact hom_ext fun i => by simp [s₂]; congr 1; exact Fin.ext (by simp; omega)
    rwa [e₁, e₂] at h1
  have cAB : Commute A B := by
    rw [hA', hB']
    exact commute_natGen (Or.inl (by omega))
  -- the words
  set x := shiftTwo wx
  set y := shiftTwo wz
  set t := shiftTwo wt
  set l := wordL m true
  set l' := wordL m false
  set r := wordR m true
  set r' := wordR m false
  have ox : BraidGroup.ofWord x = X := by rw [ofWord_shiftTwo, hx]
  have oy : BraidGroup.ofWord y = Y := ofWord_shiftTwo wz
  have ot : BraidGroup.ofWord t = T := ofWord_shiftTwo wt
  have ol' : BraidGroup.ofWord l' = A⁻¹ := by
    rw [hA', natGen_of_lt (show 1 < m + 4 - 1 by omega)]
    simp only [l', wordL, BraidGroup.ofWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, cond, mul_one]
  have or' : BraidGroup.ofWord r' = B⁻¹ := by
    rw [hB', natGen_of_lt (show m + 1 < m + 4 - 1 by omega)]
    simp only [r', wordR, BraidGroup.ofWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, cond, mul_one]
  have ix : IndicesIn 2 m x := indicesIn_shiftTwo wx
  have iy : IndicesIn 2 m y := indicesIn_shiftTwo wz
  have it : IndicesIn 2 m t := indicesIn_shiftTwo wt
  have i₀ : ∀ {u : BraidWord (m + 4)}, IndicesIn 2 m u → IndicesIn 0 m u := fun hu =>
    hu.mono (by omega) le_rfl
  have i₂ : ∀ {u : BraidWord (m + 4)}, IndicesIn 2 m u → IndicesIn 2 (m + 3) u := fun hu =>
    hu.mono le_rfl (by omega)
  have il : ∀ b, IndicesIn 0 m (wordL m b) := fun b g hg => by
    simp [wordL] at hg
    simp [hg]
    omega
  have ir : ∀ b, IndicesIn 2 (m + 3) (wordR m b) := fun b g hg => by
    simp [wordR] at hg
    simp [hg]
    omega
  have inil : ∀ lo hi, IndicesIn lo hi ([] : BraidWord (m + 4)) := fun lo hi g hg => by simp at hg
  obtain ⟨pX, pY, pT⟩ := hpure
  have pA : toPerm A = Equiv.swap (col m 1) (col m 2) := toPerm_wordL m true
  have pB : toPerm B = Equiv.swap (col m (m + 1)) (col m (m + 2)) := toPerm_wordR m true
  have pAB : toPerm B * toPerm A = toPerm A * toPerm B := by
    rw [← map_mul, ← map_mul, cAB.eq]
  have pA2 : toPerm A * toPerm A = 1 := by rw [pA, Equiv.swap_mul_self]
  have pB2 : toPerm B * toPerm B = 1 := by rw [pB, Equiv.swap_mul_self]
  have pAi : (toPerm A)⁻¹ = toPerm A := by rw [pA, Equiv.swap_inv]
  have pBi : (toPerm B)⁻¹ = toPerm B := by rw [pB, Equiv.swap_inv]
  have sw₁ : sideSwaps m true true = toPerm A * toPerm B := by rw [pA, pB]; rfl
  have sw₂ : sideSwaps m true false = toPerm A := by rw [pA]; simp [sideSwaps]
  have sw₃ : sideSwaps m false true = toPerm B := by rw [pB]; simp [sideSwaps]
  have sw₄ : sideSwaps m false false = 1 := by simp [sideSwaps]
  have fixA : toPerm A (col m (m + 1)) = col m (m + 1) := by
    rw [pA]; exact swap_col_col (by omega) (by omega) (by omega) (by omega) (by omega)
  have fixB : toPerm B (col m 2) = col m 2 := by
    rw [pB]; exact swap_col_col (by omega) (by omega) (by omega) (by omega) (by omega)
  set W := wordClass G h with hW
  -- no fingers
  have plain : ∀ w : BraidWord m, toPerm (BraidGroup.ofWord w) = 1 →
      (h.relinkClass (Layer.strands (Layer.ofWord w))).moveClass G = W false false (shiftTwo w) :=
    fun w hw => by
      rw [hW, wordClass, fingerClass_plain h hm w (by rw [Layer.bottom_ofWord, hw, inv_one])]
  have hwx : toPerm (BraidGroup.ofWord wx) = 1 := by
    rw [hx]; simp [farClasp, natGen_of_lt (show m - 1 - 1 < m - 1 by omega), pow_two]
  have ofW := @BraidGroup.ofWord_append (m + 4)
  have e₁ : W false false (x ++ y ++ t) = W true true (x ++ l ++ y ++ r ++ t) := by
    have s₁ := wordClass_retract_left (G := G) h hm (r := false) (u := x) (v := y ++ t)
      (i₂ ix) ((i₂ iy).append (i₂ it)) (by simp [ofW, ox, oy, ot, pX, pY, pT, sw₄])
      (by simp [ox, pX])
    have s₂ := wordClass_retract_right (G := G) h hm (l := true) (u := x ++ l ++ y)
      (v := t) (((i₀ ix).append (il true)).append (i₀ iy)) (i₀ it)
      (by simp [ofW, ox, oy, ot, ← hA, l, pX, pY, pT, sw₂])
      (by simp [ofW, ox, oy, ← hA, l, pX, pY, fixA])
    simp only [List.append_assoc] at s₁ s₂ ⊢
    rw [hW, ← s₁, ← s₂]
  set y' := l ++ y ++ l'
  have oy' : BraidGroup.ofWord y' = A * Y * A⁻¹ := by simp [y', ofW, oy, ol', ← hA, l, mul_assoc]
  have iy' : IndicesIn 0 m y' := ((il true).append (i₀ iy)).append (il false)
  have py' : toPerm (BraidGroup.ofWord y') = 1 := by simp [oy', pY]
  have cong : ∀ {u u' : BraidWord (m + 4)},
      toPerm (BraidGroup.ofWord u) = toPerm A * toPerm B →
      toPerm (BraidGroup.ofWord u') = toPerm A * toPerm B →
      q (BraidGroup.ofWord u) = q (BraidGroup.ofWord u') → W true true u = W true true u' :=
    fun hu hu' hq => wordClass_congr h hpos hm (sw₁ ▸ hu) (sw₁ ▸ hu') (QuotientGroup.eq.1 hq)
  have e₂ : W true true (x ++ l ++ y ++ r ++ t) = W true true (y' ++ x ++ l ++ r ++ t) := by
    refine cong (by simp [ofW, ox, oy, ot, ← hA, ← hB, l, r, pX, pY, pT])
      (by simp [ofW, ox, oy', ot, ← hA, ← hB, l, r, pX, pY, pT]) ?_
    simp only [ofW, ox, oy, ot, oy', ← hA, ← hB, l, r]
    calc q (X * A * Y * B * T) = q X * q (A * Y * A⁻¹) * q A * q B * q T := by
          simp only [map_mul, map_inv]; group
      _ = q (A * Y * A⁻¹) * q X * q A * q B * q T := by rw [c₁.eq]
      _ = _ := by simp only [map_mul, map_inv]
  have e₃ : W true true (y' ++ x ++ l ++ r ++ t) = W true true (y' ++ r ++ x ++ l ++ t) := by
    have s₁ := wordClass_retract_right (G := G) h hm (l := true) (u := y' ++ x ++ l)
      (v := t) ((iy'.append (i₀ ix)).append (il true)) (i₀ it)
      (by simp [ofW, oy', ox, ot, ← hA, l, pX, pY, pT, sw₂])
      (by simp [ofW, oy', ox, ← hA, l, pX, pY, fixA])
    have s₂ := wordClass_retract_right (G := G) h hm (l := true) (u := y')
      (v := x ++ l ++ t) iy' (((i₀ ix).append (il true)).append (i₀ it))
      (by simp [ofW, oy', ox, ot, ← hA, l, pX, pY, pT, sw₂]) (by simp [py'])
    simp only [List.append_assoc] at s₁ s₂ ⊢
    rw [hW, s₁, s₂]
  have e₄ : W true true (y' ++ r ++ x ++ l ++ t) =
      W true true (r ++ x ++ r' ++ l ++ y ++ r ++ t) := by
    refine cong (by simp [ofW, ox, oy', ot, ← hA, ← hB, l, r, pX, pY, pT, pAB])
      (by simp [ofW, ox, oy, ot, or', ← hA, ← hB, l, r, pX, pY, pT]) ?_
    simp only [ofW, ox, oy, ot, oy', or', ← hA, ← hB, l, r]
    congr 1
    set K := A⁻¹ * (B * X * B⁻¹) * A with hK
    calc A * Y * A⁻¹ * B * X * A * T = A * (Y * K) * (A⁻¹ * B * A) * T := by rw [hK]; group
      _ = A * (K * Y) * B * T := by
        rw [c₃.eq, mul_assoc A⁻¹, ← cAB.eq, inv_mul_cancel_left]
      _ = _ := by rw [hK]; group
  have e₅ : W true true (r ++ x ++ r' ++ l ++ y ++ r ++ t) =
      W true true (l ++ r ++ x ++ r' ++ y ++ r ++ t) := by
    have iu : IndicesIn 2 (m + 3) (r ++ x ++ r') := ((ir true).append (i₂ ix)).append (ir false)
    have iv : IndicesIn 2 (m + 3) (y ++ r ++ t) := ((i₂ iy).append (ir true)).append (i₂ it)
    have s₁ := wordClass_retract_left (G := G) h hm (r := true) (u := r ++ x ++ r')
      (v := y ++ r ++ t) iu iv
      (by simp [ofW, ox, oy, ot, or', ← hB, r, pX, pY, pT, sw₃])
      (by simp [ofW, ox, or', ← hB, r, pX])
    have s₂ := wordClass_retract_left (G := G) h hm (r := true) (u := [])
      (v := r ++ x ++ r' ++ (y ++ r ++ t)) (inil _ _) (iu.append iv)
      (by simp [ofW, ox, oy, ot, or', ← hB, r, pX, pY, pT, sw₃]) (by simp [BraidGroup.ofWord])
    simp only [List.append_assoc, List.nil_append] at s₁ s₂ ⊢
    rw [hW, s₁, s₂]
  have e₆ : W true true (l ++ r ++ x ++ r' ++ y ++ r ++ t) =
      W true true (l ++ y ++ r ++ x ++ t) := by
    refine cong (by simp [ofW, ox, oy, ot, or', ← hA, ← hB, l, r, pX, pY, pT])
      (by simp [ofW, ox, oy, ot, ← hA, ← hB, l, r, pX, pY, pT]) ?_
    simp only [ofW, ox, oy, ot, or', ← hA, ← hB, l, r]
    calc q (A * B * X * B⁻¹ * Y * B * T) = q A * q B * (q X * q (B⁻¹ * Y * B)) * q T := by
          simp only [map_mul, map_inv]; group
      _ = q A * q B * (q (B⁻¹ * Y * B) * q X) * q T := by rw [c₂.eq]
      _ = _ := by simp only [map_mul, map_inv]; group
  have e₇ : W true true (l ++ y ++ r ++ x ++ t) = W false false (y ++ x ++ t) := by
    have s₁ := wordClass_retract_left (G := G) h hm (r := true) (u := [])
      (v := y ++ r ++ x ++ t) (inil _ _)
      ((((i₂ iy).append (ir true)).append (i₂ ix)).append (i₂ it))
      (by simp [ofW, ox, oy, ot, ← hB, r, pX, pY, pT, sw₃]) (by simp [BraidGroup.ofWord])
    have s₂ := wordClass_retract_right (G := G) h hm (l := false) (u := y) (v := x ++ t)
      (i₀ iy) ((i₀ ix).append (i₀ it)) (by simp [ofW, ox, oy, ot, pX, pY, pT, sw₄])
      (by simp [oy, pY])
    simp only [List.append_assoc, List.nil_append] at s₁ s₂ ⊢
    rw [hW, s₁, s₂]
  rw [plain _ (by simp [BraidGroup.ofWord_append, hwx, ht]; exact hz₀),
    plain _ (by simp [BraidGroup.ofWord_append, hwx, ht]; exact hz₀), shiftTwo_append,
    shiftTwo_append,
    shiftTwo_append, shiftTwo_append]
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans e₇)))))

/-- The negligible braids are closed under folding. -/
theorem isFoldClosed_negligibleSubgroup (o : ManifoldOrientation J M)
    (G : ProperLink J M c a → ProperLink J M c a → Prop) :
    BraidGroup.IsFoldClosed fun m => negligibleSubgroup o G m :=
  BraidGroup.isFoldClosed_of_farClasp (negligibleSubgroup_normal o G) fun m z' hm hz'1 h₂' h₁' => by
    obtain ⟨wz, hwz⟩ := BraidGroup.ofWord_surjective z'
    obtain ⟨wx, hwx⟩ := BraidGroup.ofWord_surjective (farClasp m (m - 1))
    have hx1 : BraidGroup.toPerm (farClasp m (m - 1)) = 1 := by
      simp [farClasp, natGen_of_lt (show m - 1 - 1 < m - 1 by omega), pow_two]
    refine ⟨by simp [commutatorElement_def, hz'1, hx1], fun w hw L L' hr => ?_⟩
    have hwp : BraidGroup.toPerm (BraidGroup.ofWord w) = 1 := by
      simp [hw, commutatorElement_def, hz'1, hx1]
    refine isMoveEquivalent_of_relink hwp hr fun e h hpos h₁ h₀ => ?_
    set wt := invWord wz ++ invWord wx
    have ht : BraidGroup.toPerm (BraidGroup.ofWord wt) = 1 := by
      simp [wt, BraidGroup.ofWord_append, braid_invWord, hwz, hwx, hz'1, hx1]
    have key := Finger.moveClass_pass (h.relinked_nil h₀) hpos hm (wz := wz) (wx := wx) (wt := wt)
      (by rw [hwz]; exact hz'1) ht hwx (by rw [hwz]; exact h₂') (by rw [hwz]; exact h₁')
    have strands : ∀ v : BraidWord m, BraidGroup.toPerm (BraidGroup.ofWord v) = 1 →
        IsStrands (Layer.strands (Layer.ofWord v)) := fun v hv =>
      Layer.isStrands_strands _ (by rw [Layer.bottom_ofWord, hv, inv_one]) (Layer.isSigned_ofWord v)
    have same : ∀ v v' : BraidWord m, BraidGroup.toPerm (BraidGroup.ofWord v) = 1 →
        BraidGroup.ofWord v = BraidGroup.ofWord v' →
        h.relinkClass (Layer.strands (Layer.ofWord v)) =
          h.relinkClass (Layer.strands (Layer.ofWord v')) := fun v v' hv e => by
      simpa using h.relinkClass_congr hpos (v := v) (v' := v') (pre := []) (post := []) e
        isSigned_nil isSigned_nil (by simp [Layer.bottom_ofWord, hv])
    rw [h.relinkClass_relinked_nil h₀
        (strands _ (by simp [BraidGroup.ofWord_append, hwx, hx1, hwz, hz'1, ht])),
      h.relinkClass_relinked_nil h₀
        (strands _ (by simp [BraidGroup.ofWord_append, hwx, hx1, hwz, hz'1, ht])),
      same (wx ++ wz ++ wt) [] (by simp [BraidGroup.ofWord_append, hwx, hx1, hwz, hz'1, ht])
        (by simp only [wt, BraidGroup.ofWord_append, braid_invWord, hwz, hwx]
            rw [show BraidGroup.ofWord ([] : BraidWord m) = 1 from rfl]
            group),
      same (wz ++ wx ++ wt) w (by simp [BraidGroup.ofWord_append, hwx, hx1, hwz, hz'1, ht])
        (by simp [wt, BraidGroup.ofWord_append, braid_invWord, hwz, hwx, hw,
          commutatorElement_def, mul_assoc])] at key
    rw [show Layer.ofWord ([] : BraidWord m) = [] from rfl, h.relinkClass_eq h₁,
      h.relinkClass_eq h₀, ProperLinkType.moveClass_type, ProperLinkType.moveClass_type] at key
    exact .symm _ _ ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact key))

end Canon.BraidWord
