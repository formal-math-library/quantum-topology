import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.EvaluationMoves

/-!
# Evaluations of Jacobi diagrams and the IHX relation

Two vertices joined by an edge are moved to the front of the row; the edge then contracts the two
vertex forms to a double bracket, and IHX becomes the super Jacobi identity.
-/

namespace Canon.FiniteType

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebra K L}
  {B : LinearMap.BilinForm K L}

namespace JacobiDiagram

variable [FiniteDimensional K L] {X : Skeleton} {C : Type*} {D : JacobiDiagram X C}
  {I : Type*} [Fintype I] [DecidableEq I] {b : Basis I K L} {p : I → ZMod 2}

/-- The ranking of the ends in which six named ends come first. -/
def headRank (six : Fin 6 → D.Ends) (P : D.Ends → ℕ) (a : D.Ends) : ℕ :=
  if a = six 0 then 0 else if a = six 1 then 1 else if a = six 2 then 2 else
  if a = six 3 then 3 else if a = six 4 then 4 else if a = six 5 then 5 else 6 + P a

/-- The six named ends and all the others, as seven blocks. -/
def headBlock (six : Fin 6 → D.Ends) (a : D.Ends) : Fin 7 :=
  if a = six 0 then 0 else if a = six 1 then 1 else if a = six 2 then 2 else
  if a = six 3 then 3 else if a = six 4 then 4 else if a = six 5 then 5 else 6

omit [FiniteDimensional K L] in
theorem headRank_six {six : Fin 6 → D.Ends} (hs : Function.Injective six) (P : D.Ends → ℕ)
    (n : Fin 6) : headRank six P (six n) = n := by
  fin_cases n <;> simp [headRank, hs.eq_iff]

omit [FiniteDimensional K L] in
theorem headRank_of_notMem {six : Fin 6 → D.Ends} (P : D.Ends → ℕ) {a : D.Ends}
    (ha : ∀ n, a ≠ six n) : headRank six P a = 6 + P a := by
  simp [headRank, ha]

omit [FiniteDimensional K L] in
theorem headRank_injective {six : Fin 6 → D.Ends} (hs : Function.Injective six) {P : D.Ends → ℕ}
    (hP : Function.Injective P) : Function.Injective (headRank six P) := by
  intro a c h
  by_cases ha : ∃ n, a = six n <;> by_cases hc : ∃ n, c = six n
  · obtain ⟨n, rfl⟩ := ha
    obtain ⟨n', rfl⟩ := hc
    rw [headRank_six hs, headRank_six hs] at h
    rw [Fin.ext h]
  · obtain ⟨n, rfl⟩ := ha
    rw [headRank_six hs, headRank_of_notMem P (not_exists.1 hc)] at h
    omega
  · obtain ⟨n, rfl⟩ := hc
    rw [headRank_six hs, headRank_of_notMem P (not_exists.1 ha)] at h
    omega
  · rw [headRank_of_notMem P (not_exists.1 ha), headRank_of_notMem P (not_exists.1 hc)] at h
    exact hP (by omega)

omit [FiniteDimensional K L] in
theorem orderSign_headRank {six : Fin 6 → D.Ends} (hs : Function.Injective six) (P : D.Ends → ℕ)
    {π : D.Ends → ℕ} (ρ : Fin 6 → Fin 6) (hρ : ∀ n, π (six n) = ρ n)
    (hout : ∀ a, (∀ n, a ≠ six n) → π a = 6 + P a) (s : D.Ends → ZMod 2) :
    orderSign K (headRank six P) π s =
      orderSign K (id : Fin 6 → Fin 6) ρ fun n => s (six n) := by
  have hbl : ∀ a, (∃ n, a = six n ∧ headBlock six a = Fin.castSucc n) ∨
      ((∀ n, a ≠ six n) ∧ headBlock six a = 6) := fun a => by
    by_cases ha : ∃ n, a = six n
    · obtain ⟨n, rfl⟩ := ha
      exact .inl ⟨n, rfl, by fin_cases n <;> simp [headBlock, hs.eq_iff]⟩
    · exact .inr ⟨not_exists.1 ha, by simp [headBlock, not_exists.1 ha]⟩
  rw [orderSign_blocks_of_agree (ι := Fin 7) (headBlock six) (fun n => (n : ℕ))
    (Fin.snoc (fun n => (ρ n : ℕ)) 6) ?_ ?_ ?_]
  · have hfib : ∀ n : Fin 6, (∑ a with headBlock six a = Fin.castSucc n, s a) = s (six n) := by
      intro n
      rw [show Finset.univ.filter (fun a => headBlock six a = Fin.castSucc n) = {six n} from ?_,
        Finset.sum_singleton]
      ext a
      rcases hbl a with ⟨n', rfl, h'⟩ | ⟨ha, h'⟩
      · simp [h', hs.eq_iff, Fin.ext_iff]
      · simp [h', ha n, Fin.ext_iff]
        omega
    simp only [orderSign, Fin.prod_univ_castSucc (n := 6), Fin.snoc_castSucc, Fin.snoc_last, hfib,
      Fin.val_castSucc, Fin.val_last, id_eq]
    have h₁ : ∀ n : Fin 6, ¬(6 < (n : ℕ)) := fun n => by omega
    simp [h₁]
  · intro a c hne
    rcases hbl a with ⟨n, rfl, ha⟩ | ⟨ha', ha⟩ <;> rcases hbl c with ⟨n', rfl, hc⟩ | ⟨hc', hc⟩ <;>
      rw [ha, hc] at hne ⊢
    · simp [headRank_six hs]
    · rw [headRank_six hs, headRank_of_notMem P hc']; simp; omega
    · rw [headRank_six hs, headRank_of_notMem P ha']; simp; omega
    · exact absurd rfl hne
  · intro a c hne
    rcases hbl a with ⟨n, rfl, ha⟩ | ⟨ha', ha⟩ <;> rcases hbl c with ⟨n', rfl, hc⟩ | ⟨hc', hc⟩ <;>
      rw [ha, hc] at hne ⊢
    · simp [hρ]
    · have := (ρ n).isLt
      rw [hρ, hout c hc', Fin.snoc_castSucc, show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
      omega
    · have := (ρ n').isLt
      rw [hρ, hout a ha', Fin.snoc_castSucc, show (6 : Fin 7) = Fin.last 6 from rfl, Fin.snoc_last]
      omega
    · exact absurd rfl hne
  · intro a c hac h
    rcases hbl a with ⟨n, rfl, ha⟩ | ⟨ha', ha⟩ <;> rcases hbl c with ⟨n', rfl, hc⟩ | ⟨hc', hc⟩ <;>
      rw [ha, hc] at hac
    · exact absurd h (by rw [Fin.castSucc_injective _ hac]; exact lt_irrefl _)
    · exact absurd hac (by simp [Fin.ext_iff]; omega)
    · exact absurd hac (by simp [Fin.ext_iff]; omega)
    · rw [headRank_of_notMem P ha', headRank_of_notMem P hc'] at h
      rw [hout a ha', hout c hc']
      omega

/-- The six ends at two adjacent vertices, the middle edge first at each. -/
def middleEnds (u : Fin D.numVertices) (i₀ : Fin 3) (w : Fin D.numVertices) (j₀ : Fin 3) :
    Fin 6 → D.Ends :=
  ![vertexEnd u i₀, vertexEnd u (i₀ + 1), vertexEnd u (i₀ + 2),
    vertexEnd w j₀, vertexEnd w (j₀ + 1), vertexEnd w (j₀ + 2)]

omit [FiniteDimensional K L] in
theorem middleEnds_injective {u w : Fin D.numVertices} (huw : u ≠ w) (i₀ j₀ : Fin 3) :
    Function.Injective (middleEnds u i₀ w j₀) := by
  intro a c h
  fin_cases a <;> fin_cases c <;> simp [middleEnds, huw, huw.symm] at h ⊢

omit [Fintype I] [DecidableEq I] [FiniteDimensional K L] in
/-- With the two vertices moved to the front and rotated to start at the middle edge. -/
theorem orderSign_middle_mul_labelForm (hB : g.IsMetric B)
    (hb : IsHomogeneousBasis g.toSuperGrading b p) {u w : Fin D.numVertices} (huw : u ≠ w)
    (i₀ j₀ : Fin 3) {k : ℕ} (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) (t : D.Ends → I) :
    orderSign K (headRank (middleEnds u i₀ w j₀) (D.rowRank o)) (D.rowRank o) (p ∘ t) *
        D.labelForm o b g B Ψ t =
      g.vertexForm B (fun j => b (t (vertexEnd u (j + i₀)))) *
        g.vertexForm B (fun j => b (t (vertexEnd w (j + j₀)))) *
        ((∏ v ∈ (Finset.univ.erase u).erase w, g.vertexForm B fun j => b (t (vertexEnd v j))) *
          Ψ fun q => b (t (.inr (o q)))) := by
  have hwu : w ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨huw.symm, Finset.mem_univ w⟩
  have hsum : ∀ v r, ∑ j : Fin 3, p (t (vertexEnd v (j + r))) = ∑ j, p (t (vertexEnd v j)) :=
    fun v r => Equiv.sum_comp (Equiv.addRight r) fun j => p (t (vertexEnd v j))
  by_cases hv : ∀ v, ∑ j, p (t (vertexEnd v j)) = 0
  swap
  · obtain ⟨v, hv⟩ := not_forall.1 hv
    rw [D.labelForm_eq_zero o hb hB Ψ hv, mul_zero]
    by_cases hu : v = u
    · subst hu
      rw [hB.vertexForm_eq_zero (fun _ => hb _) (by rwa [hsum]), zero_mul, zero_mul]
    by_cases hw : v = w
    · subst hw
      rw [hB.vertexForm_eq_zero (fun j => hb (t (vertexEnd v (j + j₀)))) (by rwa [hsum]), mul_zero,
        zero_mul]
    rw [Finset.prod_eq_zero (s := (Finset.univ.erase u).erase w) (i := v) (by simp [hu, hw])
      (hB.vertexForm_eq_zero (fun _ => hb _) hv), zero_mul, mul_zero]
  let bl : D.Ends → Option (Fin D.numVertices) := Sum.elim (fun q => some q.1) fun _ => none
  let rot : Fin D.numVertices → Fin 3 := fun v => if v = u then -i₀ else if v = w then -j₀ else 0
  let pos : Fin D.numVertices → ℕ := fun v => if v = u then 0 else if v = w then 1 else 2 + v
  have hP : ∀ v j, D.rowRank o (vertexEnd v j) = 3 * v + j := D.rowRank_vertexEnd o
  have hu6 : ∀ j : Fin 3, headRank (middleEnds u i₀ w j₀) (D.rowRank o) (vertexEnd u j) =
      ((j - i₀ : Fin 3) : ℕ) := by
    intro j
    obtain ⟨c, rfl⟩ : ∃ c, j = c + i₀ := ⟨j - i₀, (sub_add_cancel j i₀).symm⟩
    rw [add_sub_cancel_right]
    fin_cases c <;> simp [headRank, middleEnds, add_comm _ i₀]
  have hw6 : ∀ j : Fin 3, headRank (middleEnds u i₀ w j₀) (D.rowRank o) (vertexEnd w j) =
      3 + ((j - j₀ : Fin 3) : ℕ) := by
    intro j
    obtain ⟨c, rfl⟩ : ∃ c, j = c + j₀ := ⟨j - j₀, (sub_add_cancel j j₀).symm⟩
    rw [add_sub_cancel_right]
    fin_cases c <;> simp [headRank, middleEnds, huw.symm, add_comm _ j₀]
  have ho6 : ∀ v j, v ≠ u → v ≠ w →
      headRank (middleEnds u i₀ w j₀) (D.rowRank o) (vertexEnd v j) = 6 + (3 * v + j) := by
    intro v j h₁ h₂
    rw [headRank_of_notMem, hP]
    intro n
    fin_cases n <;> simp [middleEnds, h₁, h₂]
  have hr6 : ∀ z, headRank (middleEnds u i₀ w j₀) (D.rowRank o) (.inr z) =
      6 + D.rowRank o (.inr z) := fun z =>
    headRank_of_notMem _ fun n => by fin_cases n <;> simp [middleEnds]
  have hz : ∀ z, ∃ q : Fin k, D.rowRank o (.inr z) = D.numVertices * 3 + q :=
    fun z => ⟨o.symm z, by rw [← D.rowRank_outer o (o.symm z), o.apply_symm_apply]⟩
  have key : orderSign K (headRank (middleEnds u i₀ w j₀) (D.rowRank o)) (D.rowRank o) (p ∘ t) =
      ∏ v, orderSign K (id : Fin 3 → Fin 3) (fun j => j + rot v)
        fun j => p (t (vertexEnd v j)) := by
    rw [orderSign_comm, orderSign_blocks bl (fun c => c.elim D.numVertices fun v => (v : ℕ))
        (fun c => c.elim (2 + D.numVertices) pos) ?_ ?_,
      orderSign_eq_one_of_blocks none, one_mul, Fintype.prod_option]
    · rw [Finset.prod_eq_one (s := Finset.univ.filter fun a => bl a = none), one_mul]
      · refine Finset.prod_congr rfl fun v _ => ?_
        rw [prod_fiber_eq_orderSign bl (some v) (fun j => vertexEnd v j)
          (fun j j' h => congrArg Prod.snd (Sum.inl_injective h))]
        · refine orderSign_congr (fun j j' => ?_) (fun j j' => ?_) _
          · simp only [Function.comp_apply, hP, id_eq, Fin.lt_def]
            omega
          · simp only [Function.comp_apply, Fin.lt_def, rot]
            by_cases hu : v = u
            · subst hu
              simp [hu6, sub_eq_add_neg]
            by_cases hw : v = w
            · subst hw
              simp [hw6, hu, sub_eq_add_neg]
            simp [ho6 v _ hu hw, hu, hw]
        · rintro (⟨v', j⟩ | z)
          · simp only [bl, Sum.elim_inl, Option.some_inj, Sum.inl.injEq, Prod.mk.injEq]
            exact ⟨fun h => ⟨j, h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩
          · simp [bl]
      · rintro (⟨v', j⟩ | z) hz' <;> simp [bl] at hz'
        refine Finset.prod_eq_one fun a ha => if_neg fun h => ?_
        rcases a with ⟨v', j⟩ | z' <;> simp [bl] at ha
        rw [hr6, hr6] at h
        omega
    · rintro (_ | v) hne
      · exact absurd rfl hne
      · refine Eq.trans ?_ (hv v)
        refine Finset.sum_nbij' (fun a => a.elim Prod.snd fun _ => 0)
          (fun j => vertexEnd v j) (fun _ _ => Finset.mem_univ _) (fun j _ => by simp [bl]) ?_
          (fun _ _ => rfl) ?_
        · rintro (⟨v', j⟩ | z) ha <;> simp [bl] at ha
          simp [ha]
        · rintro (⟨v', j⟩ | z) ha <;> simp [bl] at ha
          simp [ha]
    · rintro (⟨v, j⟩ | z) (⟨v', j'⟩ | z') hne
      · have hw : (v : ℕ) ≠ v' := fun h => hne (by simp [bl, Fin.ext h])
        simp only [bl, Sum.elim_inl, Option.elim, hP]
        omega
      · obtain ⟨q, hq⟩ := hz z'
        simp only [bl, Sum.elim_inl, Sum.elim_inr, Option.elim, hP, hq]
        omega
      · obtain ⟨q, hq⟩ := hz z
        simp only [bl, Sum.elim_inl, Sum.elim_inr, Option.elim, hP, hq]
        omega
      · exact absurd rfl hne
    · have hpos : ∀ v j, ∃ c : ℕ, c < 3 ∧
          ((v = u ∧ pos v = 0 ∧
              headRank (middleEnds u i₀ w j₀) (D.rowRank o) (vertexEnd v j) = c) ∨
            (v = w ∧ pos v = 1 ∧
              headRank (middleEnds u i₀ w j₀) (D.rowRank o) (vertexEnd v j) = 3 + c) ∨
            (pos v = 2 + v ∧
              headRank (middleEnds u i₀ w j₀) (D.rowRank o) (vertexEnd v j) = 6 + 3 * v + c)) := by
        intro v j
        by_cases hu : v = u
        · subst hu
          exact ⟨_, (j - i₀).isLt, .inl ⟨rfl, by simp [pos], hu6 j⟩⟩
        by_cases hw : v = w
        · subst hw
          exact ⟨_, (j - j₀).isLt, .inr (.inl ⟨rfl, by simp [pos, hu], hw6 j⟩)⟩
        exact ⟨_, j.isLt, .inr (.inr ⟨by simp [pos, hu, hw], by rw [ho6 v j hu hw]; omega⟩)⟩
      rintro (⟨v, j⟩ | z) (⟨v', j'⟩ | z') hne
      · have hvv : v ≠ v' := fun h => hne (by simp [bl, h])
        have hvv' := Fin.val_ne_of_ne hvv
        simp only [bl, Sum.elim_inl, Option.elim]
        obtain ⟨c, hc, ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₂, a₃⟩⟩ := hpos v j <;>
          obtain ⟨c', hc', ⟨b₁, b₂, b₃⟩ | ⟨b₁, b₂, b₃⟩ | ⟨b₂, b₃⟩⟩ := hpos v' j' <;>
          first
          | exact absurd (a₁.trans b₁.symm) hvv
          | (simp only [vertexEnd] at a₃ b₃ ⊢; omega)
      · obtain ⟨q, hq⟩ := hz z'
        simp only [bl, Sum.elim_inl, Sum.elim_inr, Option.elim, hr6, hq]
        obtain ⟨c, hc, ⟨-, a₂, a₃⟩ | ⟨-, a₂, a₃⟩ | ⟨a₂, a₃⟩⟩ := hpos v j <;>
          (simp only [vertexEnd] at a₃ ⊢; omega)
      · obtain ⟨q, hq⟩ := hz z
        simp only [bl, Sum.elim_inl, Sum.elim_inr, Option.elim, hr6, hq]
        obtain ⟨c, hc, ⟨-, a₂, a₃⟩ | ⟨-, a₂, a₃⟩ | ⟨a₂, a₃⟩⟩ := hpos v' j' <;>
          (simp only [vertexEnd] at a₃ ⊢; omega)
      · exact absurd rfl hne
  have hone : ∀ v, v ∈ (Finset.univ.erase u).erase w →
      orderSign K (id : Fin 3 → Fin 3) (fun j => j + rot v)
          (fun j => p (t (vertexEnd v j))) = 1 := by
    intro v hv'
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hv'
    simp [rot, hv']
    exact orderSign_self (R := K) (id : Fin 3 → Fin 3) _
  have hu' := hB.vertexForm_rotate (fun j => hb (t (vertexEnd u j))) (rot u)
  have hw' := hB.vertexForm_rotate (fun j => hb (t (vertexEnd w j))) (rot w)
  simp only [rot, if_true, if_neg huw.symm, sub_neg_eq_add] at hu' hw'
  rw [key, labelForm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase _ _ hwu, Finset.prod_eq_one hone, mul_one,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), ← Finset.mul_prod_erase _ _ hwu, hu', hw']
  simp only [rot, if_true, if_neg huw.symm]
  ring


omit [FiniteDimensional K L] [DecidableEq I] in
/-- The three ways of placing four vectors at two vertices joined by an edge add up to zero. -/
theorem sum_ihx_eq_zero [DecidableEq I] (hB : g.IsMetric B)
    (hb : IsHomogeneousBasis g.toSuperGrading b p) (q₁ q₂ q₄ q₅ : I) :
    ∑ a, ∑ c, (LinearMap.BilinForm.toMatrix b B)⁻¹ a c *
      (koszulSign K (p q₁ + p q₂) (p c) *
          (g.vertexForm B ![b a, b q₁, b q₂] * g.vertexForm B ![b c, b q₄, b q₅]) +
        koszulSign K (p q₁ + p q₄) (p c) * koszulSign K (p q₁) (p q₄) *
          koszulSign K (p q₂) (p q₄) *
          (g.vertexForm B ![b a, b q₄, b q₁] * g.vertexForm B ![b c, b q₂, b q₅]) +
        koszulSign K (p q₂ + p q₄) (p c) * koszulSign K (p q₁) (p q₂) *
          koszulSign K (p q₁) (p q₄) *
          (g.vertexForm B ![b a, b q₂, b q₄] * g.vertexForm B ![b c, b q₁, b q₅])) = 0 := by
  set C := (LinearMap.BilinForm.toMatrix b B)⁻¹ with hC
  have h : ∀ r s z w, ∑ a, ∑ c, C a c * (koszulSign K (p r + p s) (p c) *
      (g.vertexForm B ![b a, b r, b s] * g.vertexForm B ![b c, b z, b w])) =
        B (g.bracket (g.bracket (b r) (b s)) (b z)) (b w) := by
    intro r s z w
    have := congrArg (koszulSign K (p r + p s) (p r + p s) * ·)
      (hB.sum_inv_toMatrix_vertexForm hb (hb r) (hb s) (b z) (b w))
    simp only [Finset.mul_sum, ← mul_assoc, koszulSign_mul_self, one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases hac : p a = p c
    · by_cases hv : p a + p r + p s = 0
      · have : p c = p r + p s := by
          rw [add_assoc] at hv
          rw [← hac, ← CharTwo.neg_eq (p r + p s)]
          exact eq_neg_of_add_eq_zero_left hv
        rw [this, ← hC]
        ring
      · rw [hB.vertexForm_eq_zero (x := ![b a, b r, b s]) (t := ![p a, p r, p s]) ?_ ?_]
        · simp
        · intro j; fin_cases j <;> exact hb _
        · simpa [Fin.sum_univ_three] using hv
    · have h0 : C a c = 0 := hb.inv_toMatrix_eq_zero hB.nondegenerate hB.even hac
      rw [← hC]
      simp [h0]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h q₁ q₂ q₄ q₅]
  have e₂ : ∀ a c, C a c * (koszulSign K (p q₁ + p q₄) (p c) * koszulSign K (p q₁) (p q₄) *
      koszulSign K (p q₂) (p q₄) *
      (g.vertexForm B ![b a, b q₄, b q₁] * g.vertexForm B ![b c, b q₂, b q₅])) =
    koszulSign K (p q₁ + p q₂) (p q₄) * (C a c * (koszulSign K (p q₄ + p q₁) (p c) *
      (g.vertexForm B ![b a, b q₄, b q₁] * g.vertexForm B ![b c, b q₂, b q₅]))) := fun a c => by
    rw [add_comm (p q₄), koszulSign_add_left (p q₁) (p q₂)]; ring
  have e₃ : ∀ a c, C a c * (koszulSign K (p q₂ + p q₄) (p c) * koszulSign K (p q₁) (p q₂) *
      koszulSign K (p q₁) (p q₄) *
      (g.vertexForm B ![b a, b q₂, b q₄] * g.vertexForm B ![b c, b q₁, b q₅])) =
    koszulSign K (p q₁) (p q₂ + p q₄) * (C a c * (koszulSign K (p q₂ + p q₄) (p c) *
      (g.vertexForm B ![b a, b q₂, b q₄] * g.vertexForm B ![b c, b q₁, b q₅]))) := fun a c => by
    rw [koszulSign_add_right (p q₁)]; ring
  simp only [e₂, e₃, ← Finset.mul_sum]
  rw [h, h]
  simpa using congrArg (fun z => B z (b q₅)) (g.bracket_jacobi (hb q₁) (hb q₂) (hb q₄))

omit [FiniteDimensional K L] in
/-- A ranking with partners side by side which starts with a given edge. -/
theorem exists_ranking_edge_first {x y : D.Ends} (hxy : D.mate x = y) :
    ∃ Q : D.Ends → ℕ, IsAdjacentRanking D.mate Q ∧ Q x = 0 ∧ Q y = 1 ∧
      ∀ a, a ≠ x → a ≠ y → 2 ≤ Q a := by
  obtain ⟨Q₀, hQ₀⟩ := D.exists_ranking
  have hyx : D.mate y = x := by rw [← hxy, mate_mate]
  have hne : y ≠ x := hxy ▸ D.mate_ne x
  let Q : D.Ends → ℕ := fun a => if a = x then 0 else if a = y then 1 else Q₀ a + 2
  have cases' : ∀ a, (a = x ∧ Q a = 0) ∨ (a = y ∧ Q a = 1) ∨
      (a ≠ x ∧ a ≠ y ∧ Q a = Q₀ a + 2) := fun a => by
    by_cases h₁ : a = x
    · simp [Q, h₁]
    · by_cases h₂ : a = y <;> simp [Q, h₁, h₂, hne]
  refine ⟨Q, ⟨fun a c h => ?_, fun a c h₁ h₂ => ?_⟩, by simp [Q], by simp [Q, hne],
    fun a h₁ h₂ => by simp [Q, h₁, h₂]⟩
  · rcases cases' a with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, -, e⟩ <;>
      rcases cases' c with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨-, -, e'⟩ <;>
      first
      | rfl
      | omega
      | exact hQ₀.1 (by omega)
  · rcases cases' a with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨n₁, n₂, e⟩
    · rcases cases' c with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, e'⟩
      · exact absurd rfl h₁
      · exact absurd hxy.symm h₂
      · rw [hxy, e, e']
        simp [Q, hne]
    · rcases cases' c with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, e'⟩
      · exact absurd hyx.symm h₂
      · exact absurd rfl h₁
      · rw [hyx, e, e']
        simp [Q]
    · have m₁ : D.mate a ≠ x := fun h => n₂ (by rw [← D.mate_mate a, h, hxy])
      have m₂ : D.mate a ≠ y := fun h => n₁ (by rw [← D.mate_mate a, h, hyx])
      rcases cases' (D.mate a) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, e''⟩
      · exact absurd h m₁
      · exact absurd h m₂
      rcases cases' c with ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, -, e'⟩ <;> rw [e, e', e'']
      · omega
      · omega
      · have := hQ₀.2 a c h₁ h₂
        omega

/-- Six ends with the middle edge moved in front of the other four. -/
def edgeHead (six : Fin 6 → D.Ends) : Fin 6 → D.Ends := six ∘ ![0, 3, 1, 2, 4, 5]

omit [FiniteDimensional K L] in
theorem edgeHead_injective {six : Fin 6 → D.Ends} (hs : Function.Injective six) :
    Function.Injective (edgeHead six) :=
  hs.comp (by decide)

omit [FiniteDimensional K L] in
theorem orderSign_edgeHead {six : Fin 6 → D.Ends} (hs : Function.Injective six) (P : D.Ends → ℕ)
    (s : D.Ends → ZMod 2) :
    orderSign K (headRank six P) (headRank (edgeHead six) P) s =
      koszulSign K (s (six 1) + s (six 2)) (s (six 3)) := by
  rw [orderSign_headRank hs P ![0, 2, 3, 1, 4, 5]]
  · simp [orderSign, Fin.prod_univ_succ, koszulSign_add_left]
  · intro n
    have h : six n = edgeHead six (![0, 2, 3, 1, 4, 5] n) := by
      fin_cases n <;> simp [edgeHead]
    rw [h, headRank_six (edgeHead_injective hs)]
  · intro a ha
    exact headRank_of_notMem P fun n => ha _

/-- The forms away from two vertices. -/
noncomputable def restForm (g : LieSuperalgebra K L) (B : LinearMap.BilinForm K L)
    (b : Basis I K L) (u w : Fin D.numVertices) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) (t : D.Ends → I) : K :=
  (∏ v ∈ (Finset.univ.erase u).erase w, g.vertexForm B fun j => b (t (vertexEnd v j))) *
    Ψ fun q => b (t (.inr (o q)))

/-- The part of a term which does not see the middle edge. -/
noncomputable def outsideTerm (g : LieSuperalgebra K L) (B : LinearMap.BilinForm K L)
    (b : Basis I K L) (p : I → ZMod 2) (u : Fin D.numVertices) (i₀ : Fin 3)
    (w : Fin D.numVertices) (j₀ : Fin 3) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) (Q : D.Ends → ℕ) (t : D.Ends → I) : K :=
  orderSign K (headRank (edgeHead (middleEnds u i₀ w j₀)) (D.rowRank o)) Q (p ∘ t) *
    (∏ a ∈ (Finset.univ.filter fun a => Q a < Q (D.mate a)).erase (middleEnds u i₀ w j₀ 0),
      (LinearMap.BilinForm.toMatrix b B)⁻¹ (t a) (t (D.mate a))) * restForm g B b u w o Ψ t

omit [FiniteDimensional K L] in
/-- A term of a rewiring which only moves the ends at the two vertices. -/
theorem term_middle (hB : g.IsMetric B) (hb : IsHomogeneousBasis g.toSuperGrading b p)
    {u w : Fin D.numVertices} {i₀ j₀ : Fin 3} (huw : u ≠ w)
    (he : D.mate (vertexEnd u i₀) = vertexEnd w j₀) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) {Q : D.Ends → ℕ} (hQ : Function.Injective Q)
    (hQ₀ : Q (vertexEnd u i₀) < Q (vertexEnd w j₀)) (h : Equiv.Perm D.Ends) (ρ : Fin 6 → Fin 6)
    (hρ : ∀ n, h (middleEnds u i₀ w j₀ n) = middleEnds u i₀ w j₀ (ρ n))
    (hfix : ∀ a, (∀ n, a ≠ middleEnds u i₀ w j₀ n) → h a = a) (t : D.Ends → I) :
    orderSign K (D.rowRank o) Q (p ∘ t) * D.edgeWeight b B Q t *
        (orderSign K (D.rowRank o) (D.rowRank o ∘ h) (p ∘ t) *
          D.labelForm o b g B Ψ (t ∘ h.symm)) =
      outsideTerm g B b p u i₀ w j₀ o Ψ Q t *
        ((LinearMap.BilinForm.toMatrix b B)⁻¹ (t (vertexEnd u i₀)) (t (vertexEnd w j₀)) *
          (koszulSign K (p (t (middleEnds u i₀ w j₀ 1)) + p (t (middleEnds u i₀ w j₀ 2)))
              (p (t (middleEnds u i₀ w j₀ 3))) *
            orderSign K (id : Fin 6 → Fin 6) ρ (fun n => p (t (middleEnds u i₀ w j₀ n))) *
            (g.vertexForm B (fun j => b (t (h.symm (vertexEnd u (j + i₀))))) *
              g.vertexForm B (fun j => b (t (h.symm (vertexEnd w (j + j₀)))))))) := by
  have hlabel := orderSign_middle_mul_labelForm hB hb huw i₀ j₀ o Ψ (t ∘ h.symm)
  set six : Fin 6 → D.Ends := middleEnds u i₀ w j₀ with hsix
  have hinj : Function.Injective six := middleEnds_injective huw i₀ j₀
  set P := D.rowRank o
  set P₀ := headRank six P
  set O := headRank (edgeHead six) P
  have hP : Function.Injective P := D.rowRank_injective o
  have hP₀ : Function.Injective P₀ := headRank_injective hinj hP
  have hO : Function.Injective O := headRank_injective (edgeHead_injective hinj) hP
  have hsplit : orderSign K P Q (p ∘ t) * orderSign K P (P ∘ h) (p ∘ t) =
      orderSign K O Q (p ∘ t) * orderSign K P₀ O (p ∘ t) * orderSign K P₀ (P₀ ∘ h) (p ∘ t) *
        orderSign K P₀ P (p ∘ (t ∘ h.symm)) := by
    rw [← orderSign_mul (π := P) (π' := P₀) (π'' := Q) hP hP₀ hQ,
      ← orderSign_mul (π := P₀) (π' := O) (π'' := Q) hP₀ hO hQ,
      ← orderSign_mul (π := P) (π' := P₀) (π'' := P ∘ h) hP hP₀ (hP.comp h.injective),
      ← orderSign_mul (π := P₀) (π' := P₀ ∘ h) (π'' := P ∘ h) hP₀ (hP₀.comp h.injective)
        (hP.comp h.injective)]
    have : orderSign K (P₀ ∘ h) (P ∘ h) (p ∘ t) = orderSign K P₀ P (p ∘ (t ∘ h.symm)) := by
      rw [← orderSign_comp h P₀ P]
      congr 1
      funext a
      simp
    rw [this]
    linear_combination (orderSign K P₀ O (p ∘ t) * orderSign K O Q (p ∘ t) *
      orderSign K P₀ (P₀ ∘ h) (p ∘ t) * orderSign K P₀ P (p ∘ (t ∘ h.symm))) *
      orderSign_mul_self (R := K) P P₀ (p ∘ t)
  have hf : ∀ a, (∀ n, a ≠ six n) → h.symm a = a := fun a ha =>
    h.symm_apply_eq.2 (hfix a ha).symm
  have hrest : restForm g B b u w o Ψ (t ∘ h.symm) = restForm g B b u w o Ψ t := by
    simp only [restForm, Function.comp_apply]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hv
      congr 1
      funext j
      rw [hf]
      intro n
      fin_cases n <;> simp [hsix, middleEnds, hv]
    · congr 1
      funext n
      rw [hf]
      intro m
      fin_cases m <;> simp [hsix, middleEnds]
  have hedge : D.edgeWeight b B Q t =
      (LinearMap.BilinForm.toMatrix b B)⁻¹ (t (six 0)) (t (vertexEnd w j₀)) *
        ∏ a ∈ (Finset.univ.filter fun a => Q a < Q (D.mate a)).erase (six 0),
          (LinearMap.BilinForm.toMatrix b B)⁻¹ (t a) (t (D.mate a)) := by
    have h₀ : six 0 = vertexEnd u i₀ := rfl
    rw [edgeWeight, ← Finset.mul_prod_erase _ _ (a := six 0) (by simp [h₀, he, hQ₀]), h₀, he]
  have hr : orderSign K P₀ (P₀ ∘ h) (p ∘ t) =
      orderSign K (id : Fin 6 → Fin 6) ρ fun n => p (t (six n)) :=
    orderSign_headRank hinj P _ (fun n => by
      show headRank six P (h (six n)) = _
      rw [hρ, headRank_six hinj])
      (fun a ha => by
        show headRank six P (h a) = _
        rw [hfix a ha, headRank_of_notMem P ha]) _
  rw [show (∏ v ∈ (Finset.univ.erase u).erase w, g.vertexForm B fun j =>
      b ((t ∘ h.symm) (vertexEnd v j))) * Ψ (fun q => b ((t ∘ h.symm) (.inr (o q)))) =
      restForm g B b u w o Ψ t from hrest] at hlabel
  simp only [Function.comp_apply] at hlabel
  calc orderSign K P Q (p ∘ t) * D.edgeWeight b B Q t *
        (orderSign K P (P ∘ h) (p ∘ t) * D.labelForm o b g B Ψ (t ∘ h.symm))
      = orderSign K P Q (p ∘ t) * orderSign K P (P ∘ h) (p ∘ t) * D.edgeWeight b B Q t *
          D.labelForm o b g B Ψ (t ∘ h.symm) := by ring
    _ = orderSign K O Q (p ∘ t) * orderSign K P₀ O (p ∘ t) *
          orderSign K P₀ (P₀ ∘ h) (p ∘ t) * D.edgeWeight b B Q t *
          (orderSign K P₀ P (p ∘ (t ∘ h.symm)) * D.labelForm o b g B Ψ (t ∘ h.symm)) := by
        rw [hsplit]; ring
    _ = _ := by
        rw [hlabel, orderSign_edgeHead hinj, hr, hedge, outsideTerm]
        simp only [hsix, Function.comp_apply, P, O]
        ring!

omit [FiniteDimensional K L] in
/-- The outside part does not change with the labels of the middle edge. -/
theorem outsideTerm_update {u w : Fin D.numVertices} {i₀ j₀ : Fin 3} (huw : u ≠ w)
    (he : D.mate (vertexEnd u i₀) = vertexEnd w j₀) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) {Q : D.Ends → ℕ}
    (hQu : Q (vertexEnd u i₀) = 0) (hQw : Q (vertexEnd w j₀) = 1)
    (hQo : ∀ a, a ≠ vertexEnd u i₀ → a ≠ vertexEnd w j₀ → 2 ≤ Q a) (t : D.Ends → I) (a z : I) :
    outsideTerm g B b p u i₀ w j₀ o Ψ Q
        (Function.update (Function.update t (vertexEnd u i₀) a) (vertexEnd w j₀) z) =
      outsideTerm g B b p u i₀ w j₀ o Ψ Q t := by
  set t' := Function.update (Function.update t (vertexEnd u i₀) a) (vertexEnd w j₀) z
  have hu : ∀ d, d ≠ vertexEnd u i₀ → d ≠ vertexEnd w j₀ → t' d = t d := fun d h₁ h₂ => by
    simp only [t', Function.update_of_ne h₁, Function.update_of_ne h₂]
  have hinj : Function.Injective (edgeHead (middleEnds u i₀ w j₀)) :=
    edgeHead_injective (middleEnds_injective huw i₀ j₀)
  simp only [outsideTerm]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun d _ => Finset.prod_congr rfl fun d' _ => ?_
      set O := headRank (edgeHead (middleEnds u i₀ w j₀)) (D.rowRank o)
      by_cases hh : O d < O d' ∧ Q d' < Q d
      · have key : ∀ d, (O d = 0 ∧ Q d = 0) ∨ (O d = 1 ∧ Q d = 1) ∨
            (2 ≤ O d ∧ 2 ≤ Q d ∧ t' d = t d) := fun d => by
          by_cases h₀ : d = vertexEnd u i₀
          · subst h₀
            exact .inl ⟨headRank_six hinj _ 0, hQu⟩
          by_cases h₃ : d = vertexEnd w j₀
          · subst h₃
            exact .inr (.inl ⟨headRank_six hinj _ 1, hQw⟩)
          refine .inr (.inr ⟨?_, hQo d h₀ h₃, hu d h₀ h₃⟩)
          by_cases hd : ∃ n, d = edgeHead (middleEnds u i₀ w j₀) n
          · obtain ⟨n, rfl⟩ := hd
            simp only [O, headRank_six hinj]
            fin_cases n <;> first | exact absurd rfl h₀ | exact absurd rfl h₃ | simp
          · rw [show O d = 6 + D.rowRank o d from headRank_of_notMem _ (not_exists.1 hd)]
            omega
        rcases key d with ⟨x₁, x₂⟩ | ⟨x₁, x₂⟩ | ⟨x₁, x₂, n⟩ <;>
          rcases key d' with ⟨y₁, y₂⟩ | ⟨y₁, y₂⟩ | ⟨y₁, y₂, m⟩ <;>
          first
          | omega
          | rw [if_pos hh, if_pos hh, Function.comp_apply, Function.comp_apply, n, m]
            rfl
      · rw [if_neg hh, if_neg hh]
    · refine Finset.prod_congr rfl fun d hd => ?_
      have h₀ : middleEnds u i₀ w j₀ 0 = vertexEnd u i₀ := rfl
      simp only [Finset.mem_erase, ne_eq, Finset.mem_filter_univ, h₀] at hd
      have hm : D.mate (vertexEnd w j₀) = vertexEnd u i₀ := by rw [← he, mate_mate]
      have h₃ : d ≠ vertexEnd w j₀ := fun e => by
        subst e
        rw [hm, hQu] at hd
        exact Nat.not_lt_zero _ hd.2
      rw [hu d hd.1 h₃, hu (D.mate d) (fun e => h₃ (by rw [← D.mate_mate d, e, he]))
        fun e => hd.1 (by rw [← D.mate_mate d, e, hm])]
  · simp only [restForm]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hv
    congr 1
    funext j
    rw [hu] <;> simp [hv]

omit [FiniteDimensional K L] in
theorem ihxCycle_middleEnds {u w : Fin D.numVertices} (huw : u ≠ w) (i₀ j₀ : Fin 3) (n : Fin 6) :
    D.ihxCycle u i₀ w j₀ (middleEnds u i₀ w j₀ n) =
      middleEnds u i₀ w j₀ (![0, 2, 4, 3, 1, 5] n) := by
  fin_cases n <;> simp [ihxCycle, middleEnds, Equiv.swap_apply_def, huw, huw.symm]

/-- The three terms of an IHX relation have values adding up to zero. -/
theorem lieValue_add_ihxCycle (hB : g.IsMetric B) (D : JacobiDiagram X C)
    {u w : Fin D.numVertices} {i₀ j₀ : Fin 3} (huw : u ≠ w)
    (he : D.mate (vertexEnd u i₀) = vertexEnd w j₀) {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) :
    D.lieValue g B o Ψ + (D.rewire (D.ihxCycle u i₀ w j₀)).lieValue g B o Ψ +
      (D.rewire (D.ihxCycle u i₀ w j₀ * D.ihxCycle u i₀ w j₀)).lieValue g B o Ψ = 0 := by
  set b := g.toSuperGrading.homogeneousBasis
  set p := g.toSuperGrading.homogeneousParity
  have hb : IsHomogeneousBasis g.toSuperGrading b p :=
    g.toSuperGrading.isHomogeneousBasis_homogeneousBasis
  set six : Fin 6 → D.Ends := middleEnds u i₀ w j₀ with hsix
  obtain ⟨Q, hQ, hQu, hQw, hQo⟩ := exists_ranking_edge_first he
  set c := D.ihxCycle u i₀ w j₀
  have hxy : (vertexEnd u i₀ : D.Ends) ≠ vertexEnd w j₀ := by simp [huw]
  rw [D.lieValue_eq_sum o hb hB hQ, D.lieValue_rewire o hb hB c hQ,
    D.lieValue_rewire o hb hB (c * c) hQ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine sum_eq_zero_of_pair hxy _ fun i => ?_
  have hout : ∀ a, (∀ n, a ≠ six n) → c a = a := fun a h =>
    D.ihxCycle_apply_of_ne u i₀ w j₀ (h 1) (h 2) (h 4)
  have hc := ihxCycle_middleEnds huw i₀ j₀
  have hc2 : ∀ n, (c * c) (six n) = six (![0, 4, 1, 3, 2, 5] n) := fun n => by
    rw [Equiv.Perm.mul_apply, hc, hc]
    fin_cases n <;> rfl
  have hterm : ∀ t : D.Ends → _,
      orderSign K (D.rowRank o) Q (p ∘ t) * D.edgeWeight b B Q t * D.labelForm o b g B Ψ t +
        orderSign K (D.rowRank o) Q (p ∘ t) * D.edgeWeight b B Q t *
          (orderSign K (D.rowRank o) (D.rowRank o ∘ c) (p ∘ t) *
            D.labelForm o b g B Ψ (t ∘ c.symm)) +
        orderSign K (D.rowRank o) Q (p ∘ t) * D.edgeWeight b B Q t *
          (orderSign K (D.rowRank o) (D.rowRank o ∘ ⇑(c * c)) (p ∘ t) *
            D.labelForm o b g B Ψ (t ∘ (c * c).symm)) =
      outsideTerm g B b p u i₀ w j₀ o Ψ Q t *
        ((LinearMap.BilinForm.toMatrix b B)⁻¹ (t (vertexEnd u i₀)) (t (vertexEnd w j₀)) *
        (koszulSign K (p (t (six 1)) + p (t (six 2))) (p (t (six 3))) *
            (g.vertexForm B ![b (t (six 0)), b (t (six 1)), b (t (six 2))] *
              g.vertexForm B ![b (t (six 3)), b (t (six 4)), b (t (six 5))]) +
          koszulSign K (p (t (six 1)) + p (t (six 4))) (p (t (six 3))) *
              koszulSign K (p (t (six 1))) (p (t (six 4))) *
              koszulSign K (p (t (six 2))) (p (t (six 4))) *
            (g.vertexForm B ![b (t (six 0)), b (t (six 4)), b (t (six 1))] *
              g.vertexForm B ![b (t (six 3)), b (t (six 2)), b (t (six 5))]) +
          koszulSign K (p (t (six 2)) + p (t (six 4))) (p (t (six 3))) *
              koszulSign K (p (t (six 1))) (p (t (six 2))) *
              koszulSign K (p (t (six 1))) (p (t (six 4))) *
            (g.vertexForm B ![b (t (six 0)), b (t (six 2)), b (t (six 4))] *
              g.vertexForm B ![b (t (six 3)), b (t (six 1)), b (t (six 5))]))) := by
    intro t
    have hforms : ∀ (h : Equiv.Perm D.Ends) (a : Fin 6 → Fin 6),
        (∀ n, h.symm (six n) = six (a n)) →
        g.vertexForm B (fun j => b (t (h.symm (vertexEnd u (j + i₀))))) *
            g.vertexForm B (fun j => b (t (h.symm (vertexEnd w (j + j₀))))) =
          g.vertexForm B ![b (t (six (a 0))), b (t (six (a 1))), b (t (six (a 2)))] *
            g.vertexForm B ![b (t (six (a 3))), b (t (six (a 4))), b (t (six (a 5)))] := by
      intro h a ha
      simp only [← ha]
      congr 2 <;> funext j <;> fin_cases j <;>
        simp [hsix, middleEnds, add_comm _ i₀, add_comm _ j₀]
    have k₁ := term_middle hB hb huw he o Ψ hQ.1 (by omega) 1 id (fun _ => rfl) (fun _ _ => rfl) t
    rw [hforms 1 id fun _ => rfl] at k₁
    simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id,
      orderSign_self, one_mul, mul_one, id_eq] at k₁
    have k₂ := term_middle hB hb huw he o Ψ hQ.1 (by omega) c ![0, 2, 4, 3, 1, 5] hc hout t
    rw [hforms c ![0, 4, 1, 3, 2, 5] fun n => c.symm_apply_eq.2
      (by rw [hc]; fin_cases n <;> rfl)] at k₂
    have k₃ := term_middle hB hb huw he o Ψ hQ.1 (by omega) (c * c) ![0, 4, 1, 3, 2, 5] hc2
      (fun a ha => by simp [hout a ha]) t
    rw [hforms (c * c) ![0, 2, 4, 3, 1, 5] fun n => (c * c).symm_apply_eq.2
      (by rw [hc2]; fin_cases n <;> rfl)] at k₃
    rw [k₁, k₂, k₃, ← mul_add, ← mul_add, ← mul_add, ← mul_add]
    congr 2
    simp only [orderSign, Fin.prod_univ_succ, Fin.prod_univ_zero, koszulSign_add_left]
    simp [-LieSuperalgebra.vertexForm_apply]
    set a := p (t (six 1))
    set d := p (t (six 2))
    set e := p (t (six 4))
    set y := p (t (six 3))
    have f₁ := koszulSign_mul_self (R := K) a y
    have f₂ := koszulSign_mul_self (R := K) d y
    rw [koszulSign_comm y e]
    linear_combination (koszulSign K a e * koszulSign K d e * koszulSign K e y *
      (g.vertexForm B ![b (t (six 0)), b (t (six 4)), b (t (six 1))] *
        g.vertexForm B ![b (t (six 3)), b (t (six 2)), b (t (six 5))]) * koszulSign K a y) * f₂ +
      (koszulSign K a d * koszulSign K a e * koszulSign K e y *
      (g.vertexForm B ![b (t (six 0)), b (t (six 2)), b (t (six 4))] *
        g.vertexForm B ![b (t (six 3)), b (t (six 1)), b (t (six 5))]) * koszulSign K d y) * f₁
  simp only [hterm, outsideTerm_update huw he o Ψ hQu hQw hQo]
  have hn : ∀ n : Fin 6, n ≠ 0 → n ≠ 3 → ∀ a z, Function.update
      (Function.update i (vertexEnd u i₀) a) (vertexEnd w j₀) z (six n) = i (six n) := by
    intro n h₀ h₃ a z
    have hinj : Function.Injective six := middleEnds_injective huw i₀ j₀
    rw [show (vertexEnd u i₀ : D.Ends) = six 0 from rfl,
      show (vertexEnd w j₀ : D.Ends) = six 3 from rfl,
      Function.update_of_ne (hinj.ne h₃), Function.update_of_ne (hinj.ne h₀)]
  have h₀ : six 0 = vertexEnd u i₀ := rfl
  have h₃ : six 3 = vertexEnd w j₀ := rfl
  simp only [hn 1 (by decide) (by decide), hn 2 (by decide) (by decide),
    hn 4 (by decide) (by decide), hn 5 (by decide) (by decide), h₀, h₃, Function.update_self,
    Function.update_of_ne hxy, ← Finset.mul_sum]
  rw [sum_ihx_eq_zero hB hb, mul_zero]

end JacobiDiagram

end Canon.FiniteType
