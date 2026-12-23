/-
The Euler characteristic of two crossing sets smoothed along their crossing.
-/
import Canon.Other.Proofs.Lemmas.Analysis.Staircase
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Euler
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdTwo

/-!
# Smoothing a crossing

Two closed sets cross along `K` in a box `K × ball` of which they are the two middles.  A set
that is their union off a smaller box and the smoothed cross in the box has the sum of their
Euler characteristics.

## Main results

* `Canon.HasEulerChar.of_crossing`
-/

open Set Metric Topology

namespace Canon

/-- The ball of the maximum norm with its coordinates exchanged. -/
theorem exists_homeomorph_ball_swap (r : ℝ) :
    ∃ s : ball (0 : ℝ × ℝ) r ≃ₜ ball (0 : ℝ × ℝ) r, ∀ q, (s q : ℝ × ℝ) = (q : ℝ × ℝ).swap :=
  ⟨(Homeomorph.prodComm ℝ ℝ).subtype fun q => by
    simp [Prod.norm_def, max_comm], fun _ => rfl⟩

variable {M K : Type} [TopologicalSpace M] [TopologicalSpace K] {τ : M → ℝ × ℝ} {U₁ : Set M}
  {w r : ℝ}

/-- A set cut out of a box by a condition on its square coordinates is the middle times the part
of the square. -/
theorem hasEulerChar_box (e : U₁ ≃ₜ K × ball (0 : ℝ × ℝ) r)
    (he : ∀ x, ((e x).2 : ℝ × ℝ) = τ x) {X : Set M} {Q : Set (ℝ × ℝ)}
    (hX : X ⊆ U₁) (hXQ : ∀ x ∈ U₁, x ∈ X ↔ τ x ∈ Q) {k : ℤ}
    (hk : HasEulerChar (K × ↥(Q ∩ ball (0 : ℝ × ℝ) r)) k) : HasEulerChar X k := by
  refine hk.of_homeomorph (Homeomorph.symm ?_)
  exact {
    toFun := fun x => ((e ⟨x, hX x.2⟩).1, ⟨(e ⟨x, hX x.2⟩).2, by
      rw [he]; exact (hXQ _ (hX x.2)).1 x.2, (e ⟨x, hX x.2⟩).2.2⟩)
    invFun := fun p => ⟨e.symm (p.1, ⟨p.2, p.2.2.2⟩), (hXQ _ (e.symm _).2).2 (by
      rw [← he, e.apply_symm_apply]; exact p.2.2.1)⟩
    left_inv := fun x => Subtype.ext (by
      show (e.symm ((e ⟨x, hX x.2⟩).1, (e ⟨x, hX x.2⟩).2) : M) = x
      rw [Prod.mk.eta, e.symm_apply_apply])
    right_inv := fun p => by
      refine Prod.ext ?_ (Subtype.ext ?_) <;> simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- One of two crossing sets: its parts off the inner box and in the ring of the box. -/
theorem exists_hasEulerChar_axis (hw : 0 < w) (hwr : w < r) {A U₂ : Set M}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : ∀ x, x ∈ U₁ ∪ U₂)
    (hU₂τ : ∀ x ∈ U₁, x ∈ U₂ ↔ w < ‖τ x‖) (e : U₁ ≃ₜ K × ball (0 : ℝ × ℝ) r)
    (he : ∀ x, ((e x).2 : ℝ × ℝ) = τ x) (hA₁ : ∀ x ∈ U₁, x ∈ A ↔ (τ x).1 = 0) {a c : ℤ}
    (hK : HasEulerChar K c) (ha : HasEulerChar A a) :
    HasEulerChar ↥(A ∩ U₂) (a + c) ∧ HasEulerChar ↥(A ∩ (U₁ ∩ U₂)) (2 * c) := by
  have hball : ∀ {q : ℝ × ℝ}, q ∈ ball (0 : ℝ × ℝ) r ↔ |q.1| < r ∧ |q.2| < r := fun {q} => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hcontr : ∀ {l u : ℝ}, l < u → ContractibleSpace ↥(({0} : Set ℝ) ×ˢ Ioo l u) := fun h =>
    ((convex_singleton _).prod (convex_Ioo _ _)).contractibleSpace
      ((singleton_nonempty _).prod (nonempty_Ioo.2 h))
  have hU₁' : HasEulerChar ↥(A ∩ U₁) c := by
    refine hasEulerChar_box e he (Q := {q | q.1 = 0}) inter_subset_right
      (fun x hx => ⟨fun h => (hA₁ x hx).1 h.1, fun h => ⟨(hA₁ x hx).2 h, hx⟩⟩) ?_
    rw [show {q : ℝ × ℝ | q.1 = 0} ∩ ball 0 r = ({0} : Set ℝ) ×ˢ Ioo (-r) r from ext fun q => by
      simp [hball, abs_lt]; intro h; simp [h]; intros; linarith]
    have := hcontr (show -r < r by linarith)
    exact hK.prod_contractible
  have hU₁₂ : HasEulerChar ↥(A ∩ (U₁ ∩ U₂)) (2 * c) := by
    refine hasEulerChar_box e he (Q := {q | q.1 = 0 ∧ w < |q.2|}) (fun x hx => hx.2.1)
      (fun x hx => ⟨fun h => ?_, fun h => ?_⟩) ?_
    · have h0 := (hA₁ x hx).1 h.1
      have hn := (hU₂τ x hx).1 h.2.2
      rw [Prod.norm_def, h0, norm_zero, lt_max_iff, or_iff_right hw.not_gt] at hn
      exact ⟨h0, hn⟩
    · exact ⟨(hA₁ x hx).2 h.1, hx, (hU₂τ x hx).2 (h.2.trans_le (norm_snd_le (τ x)))⟩
    · have := hcontr hwr
      have := hcontr (show -r < -w by linarith)
      refine hK.prod_two (D₁ := ({0} : Set ℝ) ×ˢ Ioo w r) (D₂ := ({0} : Set ℝ) ×ˢ Ioo (-r) (-w))
        (ext fun q => ?_) (isOpen_Ioi.preimage continuous_snd : IsOpen {q : ℝ × ℝ | 0 < q.2})
        (isOpen_Iio.preimage continuous_snd : IsOpen {q : ℝ × ℝ | q.2 < 0})
        (fun q hq => hw.trans hq.2.1) (fun q hq => show q.2 < 0 by linarith [hq.2.2])
        (disjoint_left.2 fun q (h : 0 < q.2) (h' : q.2 < 0) => lt_asymm h h')
      simp only [mem_inter_iff, mem_ofPred_eq, hball, mem_union, mem_prod, mem_Ioo,
        mem_singleton_iff, lt_abs]
      constructor
      · rintro ⟨⟨h1, h2⟩, -, h3⟩
        obtain ⟨h4, h5⟩ := abs_lt.1 h3
        exact h2.imp (fun h => ⟨h1, h, h5⟩) fun h => ⟨h1, h4, by linarith⟩
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> rw [h1, abs_zero, abs_lt]
        · exact ⟨⟨rfl, Or.inl h2⟩, by linarith, by linarith, h3⟩
        · exact ⟨⟨rfl, Or.inr (by linarith)⟩, by linarith, h2, by linarith⟩
  obtain ⟨u, u', hu, hu', hsum⟩ := ha.exists_split hU₁ hU₂ (fun x _ => hcov x) hU₁₂
  exact ⟨(show u' = a + c by linarith [hu.unique hU₁']) ▸ hu', hU₁₂⟩

/-- **Smoothing a crossing.**  A set that is the union of two closed sets off the inner box, where
they are disjoint, and the smoothed cross in the box has the sum of their Euler
characteristics. -/
theorem HasEulerChar.of_crossing (hw : 0 < w) (hwr : w < r) {A B L U₂ : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : ∀ x, x ∈ U₁ ∪ U₂)
    (hU₂τ : ∀ x ∈ U₁, x ∈ U₂ ↔ w < ‖τ x‖) (e : U₁ ≃ₜ K × ball (0 : ℝ × ℝ) r)
    (he : ∀ x, ((e x).2 : ℝ × ℝ) = τ x) (hA₁ : ∀ x ∈ U₁, x ∈ A ↔ (τ x).1 = 0)
    (hB₁ : ∀ x ∈ U₁, x ∈ B ↔ (τ x).2 = 0)
    (hL₁ : ∀ x ∈ U₁, x ∈ L ↔ |riseWindow w (τ x).1 - riseWindow w (τ x).2| = 1 / 2)
    (hL₂ : ∀ x ∈ U₂, x ∈ L ↔ x ∈ A ∪ B) (hd : ∀ x ∈ U₂, x ∈ A → x ∉ B) {a b c : ℤ}
    (hK : HasEulerChar K c) (ha : HasEulerChar A a) (hb : HasEulerChar B b) :
    HasEulerChar L (a + b) := by
  obtain ⟨hA₂, hA₁₂⟩ := exists_hasEulerChar_axis hw hwr hU₁ hU₂ hcov hU₂τ e he hA₁ hK ha
  obtain ⟨s, hs⟩ := exists_homeomorph_ball_swap r
  obtain ⟨hB₂, hB₁₂⟩ := exists_hasEulerChar_axis (τ := fun x => (τ x).swap) hw hwr hU₁ hU₂ hcov
    (fun x hx => (hU₂τ x hx).trans (by simp [Prod.norm_def, max_comm]))
    (e.trans ((Homeomorph.refl K).prodCongr s))
    (fun x => by simp [hs, he]) hB₁ hK hb
  have hL' : HasEulerChar ↥(L ∩ U₁) (2 * c) := by
    refine hasEulerChar_box e he (Q := {q | |riseWindow w q.1 - riseWindow w q.2| = 1 / 2})
      inter_subset_right
      (fun x hx => ⟨fun h => (hL₁ x hx).1 h.1, fun h => ⟨(hL₁ x hx).2 h, hx⟩⟩) ?_
    obtain ⟨g⟩ := nonempty_homeomorph_stairCross hw hwr
    have : ContractibleSpace (Ioo (-r) r) :=
      (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by linarith))
    have : ContractibleSpace (stairCross w r) := g.contractibleSpace
    let sw : ↥(Prod.swap ⁻¹' stairCross w r) ≃ₜ stairCross w r :=
      (Homeomorph.prodComm ℝ ℝ).subtype fun _ => Iff.rfl
    have : ContractibleSpace ↥(Prod.swap ⁻¹' stairCross w r) := sw.contractibleSpace
    refine hK.prod_two (D₁ := stairCross w r) (D₂ := Prod.swap ⁻¹' stairCross w r)
      (ext fun q => ?_) (isOpen_lt continuous_snd continuous_fst)
      (isOpen_lt continuous_fst continuous_snd) (fun q hq => ?_) (fun q hq => ?_)
      (disjoint_left.2 fun q (h : q.2 < q.1) (h' : q.1 < q.2) => lt_asymm h h')
    · simp only [stairCross, mem_ofPred_eq, mem_inter_iff, mem_union, mem_preimage, Prod.fst_swap,
        Prod.snd_swap, abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_ball_zero_iff, Prod.norm_def,
        max_comm ‖q.2‖]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact .inl ⟨h', h⟩
        · exact .inr ⟨h', by linarith⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨.inl h', h⟩
        · exact ⟨.inr (by linarith), h⟩
    · show q.2 < q.1
      by_contra hle
      linarith [hq.2, monotone_riseWindow hw (not_lt.1 hle)]
    · show q.1 < q.2
      by_contra hle
      have h2 : riseWindow w q.2 - riseWindow w q.1 = 1 / 2 := hq.2
      linarith [monotone_riseWindow hw (not_lt.1 hle)]
  have hunion : ∀ V : Set M, V ⊆ U₂ → ∀ {p q : ℤ}, HasEulerChar ↥(A ∩ V) p →
      HasEulerChar ↥(B ∩ V) q → HasEulerChar ↥(L ∩ V) (p + q) := fun V hV p q hp hq => by
    have hsub : A ∩ V ⊆ L ∩ V := fun x hx => ⟨(hL₂ x (hV hx.2)).2 (Or.inl hx.1), hx.2⟩
    have hsub' : B ∩ V ⊆ L ∩ V := fun x hx => ⟨(hL₂ x (hV hx.2)).2 (Or.inr hx.1), hx.2⟩
    let part : ∀ {W : Set M}, W ⊆ L ∩ V → W ≃ₜ ↥(Subtype.val ⁻¹' W : Set ↥(L ∩ V)) := fun hW =>
      { toFun := fun x => ⟨⟨x.1, hW x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine HasEulerChar.of_disjoint (U := Subtype.val ⁻¹' (A ∩ V))
      (V := Subtype.val ⁻¹' (B ∩ V)) ?_ ?_
      (eq_univ_of_forall fun x => ((hL₂ x.1 (hV x.2.2)).1 x.2.1).imp (fun h => ⟨h, x.2.2⟩)
        fun h => ⟨h, x.2.2⟩)
      (disjoint_left.2 fun x h h' => hd x.1 (hV x.2.2) h.1 h'.1)
      (hp.of_homeomorph (part hsub)) (hq.of_homeomorph (part hsub'))
    · rw [show (Subtype.val ⁻¹' (A ∩ V) : Set ↥(L ∩ V)) = (Subtype.val ⁻¹' B)ᶜ from ext fun x =>
        ⟨fun h => hd x.1 (hV x.2.2) h.1,
          fun h => ⟨((hL₂ x.1 (hV x.2.2)).1 x.2.1).resolve_right h, x.2.2⟩⟩]
      exact (hB.preimage continuous_subtype_val).isOpen_compl
    · rw [show (Subtype.val ⁻¹' (B ∩ V) : Set ↥(L ∩ V)) = (Subtype.val ⁻¹' A)ᶜ from ext fun x =>
        ⟨fun h h' => hd x.1 (hV x.2.2) h' h.1,
          fun h => ⟨((hL₂ x.1 (hV x.2.2)).1 x.2.1).resolve_left h, x.2.2⟩⟩]
      exact (hA.preimage continuous_subtype_val).isOpen_compl
  have h := hL'.of_split hU₁ hU₂ (fun x _ => hcov x) (hunion U₂ subset_rfl hA₂ hB₂)
    (hunion (U₁ ∩ U₂) inter_subset_right hA₁₂ hB₁₂)
  exact (show 2 * c + (a + c + (b + c)) - (2 * c + 2 * c) = a + b by ring) ▸ h

end Canon
