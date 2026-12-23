/-
The integrals of the Givental transform of a semisimple topological theory in dimension one.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph

/-!
# Integrals over `M(0, 4)` and `M(1, 1)`

Only graphs with one vertex and graphs with one edge and trivalent vertices contribute to the
integral over a space of dimension one.  On two idempotents twice each, over `M(0, 4)`, this
leaves the edge between them; on one idempotent, over `M(1, 1)`, the translation, the cotangent
class and the loop.

## Main results

* `StableMappingClass.Moduli.Frame.integral_zero_four`: the integral over `M(0, 4)`.
* `StableMappingClass.Moduli.Frame.integral_one_one`: the integral over `M(1, 1)`.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData TensorProduct

noncomputable section

namespace StableMappingClass.Moduli

section Graphs

variable {g n : ℕ} (Γ : StableGraph g n)

/-- A product over the slots at a vertex. -/
theorem prod_slot {α : Type*} [CommMonoid α] (w : Fin Γ.numVertices) (F : Γ.Slot → α) :
    ∏ a, F (Γ.slot w a) =
      (∏ l, if Γ.legVertex l = w then F (.inl l) else 1) *
        ∏ e, (if Γ.endVertex e true = w then F (.inr (e, true)) else 1) *
          if Γ.endVertex e false = w then F (.inr (e, false)) else 1 := by
  classical
  calc ∏ a, F (Γ.slot w a) = ∏ s, if Γ.slotVertex s = w then F s else 1 := by
        rw [← (bijective_slot Γ).prod_comp fun s => if Γ.slotVertex s = w then F s else 1,
          Fintype.prod_sigma]
        simp [slotVertex_slot, Finset.prod_ite_irrel]
    _ = _ := by
        simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
          StableGraph.slotVertex, Sum.elim_inl, Sum.elim_inr]
        congr 1

/-- The slot at a vertex takes every slot of that vertex. -/
theorem exists_slot_eq (s : Γ.Slot) : ∃ a, Γ.slot (Γ.slotVertex s) a = s := by
  obtain ⟨⟨w, a⟩, rfl⟩ := (bijective_slot Γ).2 s
  rw [slotVertex_slot]
  exact ⟨a, rfl⟩

/-- A graph without edges has one vertex. -/
theorem numVertices_eq_one (h : Γ.numEdges = 0) : Γ.numVertices = 1 := by
  have key : ∀ v w : Fin Γ.numVertices, v = w := fun v w => by
    induction Γ.connected v w with
    | rel a b he => exact (Fin.cast h he.choose).elim0
    | refl a => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have := Γ.numVertices_pos
  by_contra hne
  have h01 := key ⟨0, by omega⟩ ⟨1, by omega⟩
  simp at h01

/-- On a graph of dimension one with an edge all vertices are trivalent of genus zero. -/
theorem genus_valence_of_edge (hd : 3 * g + n = 4) (he : Γ.numEdges ≠ 0) :
    Γ.numEdges = 1 ∧ ∀ w, Γ.genus w = 0 ∧ Γ.valence w = 3 := by
  have hb := Γ.bounds
  have hg := Γ.genus_eq
  have hv := Γ.sum_valence
  have h3 : ∀ w, 3 ≤ 3 * Γ.genus w + Γ.valence w := fun w => by
    have := Γ.two_lt_valence w
    omega
  have hE : Γ.numEdges = 1 := by omega
  refine ⟨hE, fun w => ?_⟩
  have hs : ∑ w', (3 * Γ.genus w' + Γ.valence w') = ∑ _w : Fin Γ.numVertices, 3 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  have := (Finset.sum_eq_sum_iff_of_le fun w' _ => h3 w').1 hs.symm w (Finset.mem_univ w)
  have := Γ.two_lt_valence w
  omega

end Graphs

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

namespace Frame

variable (f : Frame F) (H : IntegralFacts M) [Nonempty (M.space 0 3)] [Subsingleton (M.space 0 3)]
  (R : RMatrix F.pairing) {Θ Ω : M.ClassFamily V}
  (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)

/-- The summand of a stable graph in the integral of the transformed theory on idempotents. -/
def graphValue (Θ : M.ClassFamily V) {g n : ℕ} (c : Fin n → Fin f.rank) (Γ : StableGraph g n) :
    ℂ :=
  ∑ k : Γ.Slot → Fin (3 * g + n - 2), ∑ i : Fin Γ.numEdges × Bool → Fin f.rank,
    (∏ e, (f.basis.tensorProduct f.basis).repr
        (R.edgeCoeff F.pairing_nondegenerate (k (.inr (e, false))) (k (.inr (e, true))))
        (i (e, false), i (e, true))) *
      ∏ w, M.integral (Γ.genus w) (Γ.valence w)
        (Θ (Γ.genus w) (Γ.valence w)
            (fun a => Sum.elim (fun l => R.invCoeff (k (.inl l)) (f.basis (c l)))
              (fun h => f.basis (i h)) (Γ.slot w a)) *
          psiProduct M fun a => (k (Γ.slot w a) : ℕ))

include H in
omit [Nonempty (M.space 0 3)] [Subsingleton (M.space 0 3)] in
/-- The integral is the weighted sum of the summands. -/
theorem integral_omega_basis {g n : ℕ} (h : 2 < 2 * g + n)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω) (c : Fin n → Fin f.rank) :
    M.integral g n (Ω g n fun l => f.basis (c l)) =
      ∑ Γ : StableGraph g n, (Γ.weight : ℂ) * f.graphValue R Θ c Γ :=
  integral_omega_eq H R h hΩ f.basis _

include H hΘ

/-- The summand of a graph with trivalent vertices of genus zero. -/
theorem graphValue_trivalent {g n : ℕ} (hn : 0 < 3 * g + n - 2) (c : Fin n → Fin f.rank)
    (Γ : StableGraph g n) (hΓ : ∀ w, Γ.genus w = 0 ∧ Γ.valence w = 3) :
    f.graphValue R Θ c Γ = ∑ i : Fin Γ.numEdges × Bool → Fin f.rank,
      (∏ e, f.coord (PowerSeries.coeff 1 R.series (f.basis (i (e, true)))) (i (e, false)) *
          (f.theta (i (e, true)))⁻¹) *
        ∏ w, ∑ a, f.theta a *
          ((∏ l, if Γ.legVertex l = w then f.coord (f.basis (c l)) a else 1) *
            ∏ e, (if Γ.endVertex e true = w then f.coord (f.basis (i (e, true))) a else 1) *
              if Γ.endVertex e false = w then f.coord (f.basis (i (e, false))) a else 1) := by
  rw [graphValue, Fintype.sum_eq_single (fun _ => (⟨0, hn⟩ : Fin (3 * g + n - 2)))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · exact Finset.prod_congr rfl fun e _ => f.repr_edgeCoeff R _ _
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [f.vertexIntegral_dimZero H R hΘ (hΓ w).1 (hΓ w).2, if_pos fun a => rfl, tqftValue,
        (hΓ w).1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.cast_zero, sub_zero, zpow_one, prod_slot Γ w fun s =>
        f.coord (Sum.elim (fun l => R.invCoeff 0 (f.basis (c l))) (fun h => f.basis (i h)) s) a]
      simp [invCoeff_zero]
  · intro k hk
    obtain ⟨s, hs⟩ : ∃ s, (k s : ℕ) ≠ 0 := by
      by_contra h
      push Not at h
      exact hk (funext fun s => Fin.ext (h s))
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    obtain ⟨a, ha⟩ := exists_slot_eq Γ s
    refine Finset.prod_eq_zero (Finset.mem_univ (Γ.slotVertex s)) ?_
    rw [f.vertexIntegral_dimZero H R hΘ (hΓ _).1 (hΓ _).2, if_neg]
    exact fun h => hs (by rw [← ha]; exact h a)

omit H hΘ [Nonempty (M.space 0 3)] [Subsingleton (M.space 0 3)] in
/-- The edge between the two idempotents, in either orientation. -/
theorem sum_split_four {a b : Fin f.rank} (hab : a ≠ b) (lv : Fin 4 → Fin 2) (ev : Bool → Fin 2)
    (hev : ev false ≠ ev true) (hlv : ∀ w, (univ.filter fun l => lv l = w).card = 2) :
    ∑ i : Bool → Fin f.rank,
      f.coord (PowerSeries.coeff 1 R.series (f.basis (i true))) (i false) *
          (f.theta (i true))⁻¹ *
        ∏ w, ∑ x, f.theta x *
          ((∏ l, if lv l = w then f.coord (f.basis (![a, a, b, b] l)) x else 1) *
            ((if ev true = w then f.coord (f.basis (i true)) x else 1) *
              if ev false = w then f.coord (f.basis (i false)) x else 1)) =
      if lv 0 = lv 1 ∧ lv 2 = lv 3 then
        F.pairing (PowerSeries.coeff 1 R.series (f.basis a)) (f.basis b) else 0 := by
  have hsum : ∀ G : Fin f.rank → Fin f.rank → ℂ,
      ∑ i : Bool → Fin f.rank, G (i true) (i false) = ∑ q, ∑ p, G q p := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.boolArrowEquivProd _ |>.trans (Equiv.prodComm _ _)) _ _
      fun i => rfl
  have hpair : ∀ p q, F.pairing (PowerSeries.coeff 1 R.series (f.basis q)) (f.basis p) =
      f.theta p * f.coord (PowerSeries.coeff 1 R.series (f.basis q)) p := fun p q => by
    simp [f.pairing_eq, coord_basis]
  have hsymm : f.theta a * f.coord (PowerSeries.coeff 1 R.series (f.basis b)) a =
      F.pairing (PowerSeries.coeff 1 R.series (f.basis a)) (f.basis b) := by
    rw [← hpair, pairing_coeff_one_apply]
    exact F.pairing_isSymm.eq _ _
  rw [hsum fun q p => f.coord (PowerSeries.coeff 1 R.series (f.basis q)) p * (f.theta q)⁻¹ *
    ∏ w, ∑ x, f.theta x *
      ((∏ l, if lv l = w then f.coord (f.basis (![a, a, b, b] l)) x else 1) *
        ((if ev true = w then f.coord (f.basis q) x else 1) *
          if ev false = w then f.coord (f.basis p) x else 1))]
  have ha := f.theta_ne_zero a
  have hb := f.theta_ne_zero b
  have hcases : ∀ (lv : Fin 4 → Fin 2), (∀ w, (univ.filter fun l => lv l = w).card = 2) →
      lv = ![0, 0, 1, 1] ∨ lv = ![1, 1, 0, 0] ∨ lv = ![0, 1, 0, 1] ∨ lv = ![1, 0, 1, 0] ∨
        lv = ![0, 1, 1, 0] ∨ lv = ![1, 0, 0, 1] := by decide
  have hev2 : ∀ (ev : Bool → Fin 2), ev false ≠ ev true →
      (ev false = 0 ∧ ev true = 1) ∨ (ev false = 1 ∧ ev true = 0) := by decide
  rcases hev2 ev hev with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
  rcases hcases lv hlv with rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [h0, h1, Fin.prod_univ_two, Fin.prod_univ_four, Matrix.cons_val] <;>
  simp [coord_basis, Ne.symm hab] <;>
  first
    | (rw [hpair]; field_simp; done)
    | (rw [hpair] at hsymm ⊢; field_simp; linear_combination hsymm)

/-- **The integral over `M(0, 4)`** on two distinct idempotents twice each. -/
theorem integral_zero_four (hv4 : f.HasTQFTValues 0 4) (hv5 : f.HasTQFTValues 0 5)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω) {a b : Fin f.rank} (hab : a ≠ b) :
    M.integral 0 4 (Ω 0 4 fun l => f.basis (![a, a, b, b] l)) =
      (∑ Γ : StableGraph 0 4, if Γ.numEdges = 1 ∧ Γ.legVertex 0 = Γ.legVertex 1 ∧
          Γ.legVertex 2 = Γ.legVertex 3 then (Γ.weight : ℂ) else 0) *
        F.pairing (PowerSeries.coeff 1 R.series (f.basis a)) (f.basis b) := by
  rw [f.integral_omega_basis H R (by norm_num) hΩ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Γ _ => ?_
  by_cases he : Γ.numEdges = 0
  · rw [if_neg (fun h => by omega), zero_mul, mul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ ?_)
    have hV := numVertices_eq_one Γ he
    have hone : ∀ v w : Fin Γ.numVertices, v = w := fun v w => Fin.ext (by omega)
    let w₀ : Fin Γ.numVertices := ⟨0, Γ.numVertices_pos⟩
    have hg : Γ.genus w₀ = 0 := by
      have h1 := Γ.genus_eq
      rw [Fintype.sum_eq_single w₀ fun w hw => (hw (hone w w₀)).elim] at h1
      omega
    have hn : Γ.valence w₀ = 4 := by
      have h1 := Γ.sum_valence
      rw [Fintype.sum_eq_single w₀ fun w hw => (hw (hone w w₀)).elim] at h1
      omega
    refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
    rw [f.vertexIntegral_dimOne H R hΘ (by rw [hg, hn]) (Γ.two_lt_valence w₀)
      (by rw [hg, hn]; exact hv4) (by rw [hg, hn]; exact hv5)]
    have hslot : ∀ l, ∃ y, Γ.slot w₀ y = Sum.inl l := fun l => by
      rw [hone w₀ (Γ.slotVertex (Sum.inl l))]
      exact exists_slot_eq Γ _
    have hzero : ∀ l₁ l₂ : Fin 4, (k (.inl l₁) : ℕ) = 0 → (k (.inl l₂) : ℕ) = 0 →
        ![a, a, b, b] l₁ ≠ ![a, a, b, b] l₂ → ∀ x, ∏ y : Fin (Γ.valence w₀),
          f.coord (Sum.elim (fun l => R.invCoeff (k (.inl l)) (f.basis (![a, a, b, b] l)))
            (fun h => f.basis (i h)) (Γ.slot w₀ y)) x = 0 := fun l₁ l₂ h₁ h₂ hne x => by
      obtain ⟨l, hl, hxl⟩ : ∃ l, (k (.inl l) : ℕ) = 0 ∧ x ≠ ![a, a, b, b] l := by
        by_cases hx : x = ![a, a, b, b] l₁
        · exact ⟨l₂, h₂, hx ▸ hne⟩
        · exact ⟨l₁, h₁, hx⟩
      obtain ⟨y, hy⟩ := hslot l
      refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
      rw [hy, Sum.elim_inl, hl, invCoeff_zero, Module.End.one_apply, coord_basis, if_neg hxl]
    have hfew : ∑ y, (k (Γ.slot w₀ y) : ℕ) ≤ 1 → ∃ l₁ l₂ : Fin 4, (k (.inl l₁) : ℕ) = 0 ∧
        (k (.inl l₂) : ℕ) = 0 ∧ ![a, a, b, b] l₁ ≠ ![a, a, b, b] l₂ := fun h => by
      have h2 : ∀ l l' : Fin 4, l ≠ l' → (k (.inl l) : ℕ) = 0 ∨ (k (.inl l') : ℕ) = 0 := by
        intro l l' hll
        obtain ⟨y, hy⟩ := hslot l
        obtain ⟨y', hy'⟩ := hslot l'
        have hyy : y ≠ y' := fun e => hll (Sum.inl_injective (hy.symm.trans ((e ▸ hy'))))
        have hle : ∑ z ∈ ({y, y'} : Finset _), (k (Γ.slot w₀ z) : ℕ) ≤
            ∑ z, (k (Γ.slot w₀ z) : ℕ) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [Finset.sum_pair hyy, hy, hy'] at hle
        omega
      rcases h2 0 1 (by decide) with h0 | h1 <;> rcases h2 2 3 (by decide) with h2' | h3
      exacts [⟨0, 2, h0, h2', by simpa using hab⟩, ⟨0, 3, h0, h3, by simpa using hab⟩,
        ⟨1, 2, h1, h2', by simpa using hab⟩, ⟨1, 3, h1, h3, by simpa using hab⟩]
    have hs : ∀ s ≤ 1, ∑ y, (k (Γ.slot w₀ y) : ℕ) = s → ∀ x, ∏ y : Fin (Γ.valence w₀),
          f.coord (Sum.elim (fun l => R.invCoeff (k (.inl l)) (f.basis (![a, a, b, b] l)))
            (fun h => f.basis (i h)) (Γ.slot w₀ y)) x = 0 := fun s hs h x => by
      obtain ⟨l₁, l₂, h₁, h₂, hne⟩ := hfew (h ▸ hs)
      exact hzero l₁ l₂ h₁ h₂ hne x
    split_ifs with h1 h0 h0
    · simp [h0] at h1
    · rw [add_zero, tqftValue, Finset.sum_eq_zero fun x _ => by rw [hs 1 le_rfl h1 x, mul_zero],
        zero_mul]
    · rw [zero_add, tqftValue, Finset.sum_eq_zero fun x _ => by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc]
        rw [hs 0 zero_le_one (Finset.sum_eq_zero fun y _ => h0 y) x, zero_mul, mul_zero],
        zero_mul]
    · rw [add_zero]
  · obtain ⟨hE, hΓ⟩ := genus_valence_of_edge Γ (by norm_num) he
    rw [f.graphValue_trivalent H R hΘ (by norm_num) _ Γ hΓ]
    obtain ⟨Vn, E, gen, ev, lv, hpos, hconn, hgen, hst⟩ := Γ
    simp only at hE hΓ
    subst hE
    have hg0 : ∀ w, gen w = 0 := fun w => (hΓ w).1
    obtain rfl : Vn = 2 := by
      simp only [hg0, Finset.sum_const_zero] at hgen
      omega
    have hev : ev 0 false ≠ ev 0 true := fun h => by
      have key : ∀ v w : Fin 2, v = w := fun v w => by
        induction hconn v w with
        | rel x y hxy =>
          obtain ⟨e, rfl, rfl⟩ := hxy
          rw [Subsingleton.elim e 0, h]
        | refl x => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      exact absurd (key 0 1) (by decide)
    have hlv : ∀ w, (univ.filter fun l => lv l = w).card = 2 := fun w => by
      have hs : ∀ w, 2 ≤ (univ.filter fun l => lv l = w).card := fun w => by
        have h1 := hst w
        rw [hg0] at h1
        have h2 : (List.filter (fun l => decide (lv l = w)) (List.finRange 4)).length =
            (univ.filter fun l => lv l = w).card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]
          congr 1
          ext l
          simp
        rw [h2] at h1
        have h3 : (List.filter (fun h : Fin 1 × Bool => decide (ev h.1 h.2 = w))
            ((List.finRange 1).flatMap fun e => [(e, false), (e, true)])).length ≤ 1 := by
          have e1 : (List.finRange 1).flatMap (fun e => [(e, false), (e, true)]) =
              [((0 : Fin 1), false), (0, true)] := rfl
          rw [e1, List.filter_cons, List.filter_cons, List.filter_nil]
          split_ifs with h4 h5 h6 <;> simp only [decide_eq_true_eq] at *
          · exact absurd (h4.trans h5.symm) hev
          all_goals simp
        omega
      have h4 : ∑ w, (univ.filter fun l => lv l = w).card = 4 := by
        rw [← Finset.card_eq_sum_card_fiberwise fun l _ => Finset.mem_univ (lv l),
          Finset.card_univ, Fintype.card_fin]
      rw [Fin.sum_univ_two] at h4
      have := hs 0
      have := hs 1
      obtain rfl | rfl : w = 0 ∨ w = 1 := by omega
      all_goals omega
    have hsum : ∀ G : (Fin 1 × Bool → Fin f.rank) → ℂ,
        ∑ i, G i = ∑ j : Bool → Fin f.rank, G fun p => j p.2 := fun G =>
      (Fintype.sum_equiv ((Equiv.uniqueProd Bool (Fin 1)).symm.arrowCongr (Equiv.refl _))
        (fun j : Bool → Fin f.rank => G fun p => j p.2) G fun j => rfl).symm
    simp only [hsum, Fin.prod_univ_one]
    rw [f.sum_split_four R hab lv (ev 0) hev hlv]
    simp only [true_and]
    rw [mul_ite, mul_zero, ite_mul, zero_mul]

/-- The stable graph of `M(1, 1)` without edges. -/
def smoothTorus : StableGraph 1 1 :=
  ⟨1, 0, fun _ => 1, fun e => e.elim0, fun _ => 0, one_pos,
    fun v w => by rw [Subsingleton.elim v w]; exact Relation.EqvGen.refl w, rfl, by decide⟩

/-- The stable graph of `M(1, 1)` with a loop. -/
def loopTorus : StableGraph 1 1 :=
  ⟨1, 1, fun _ => 0, fun _ _ => 0, fun _ => 0, one_pos,
    fun v w => by rw [Subsingleton.elim v w]; exact Relation.EqvGen.refl w, rfl, by decide⟩

omit [Nonempty (M.space 0 3)] [Subsingleton (M.space 0 3)] H hΘ in
/-- The stable graphs of `M(1, 1)`. -/
theorem sum_stableGraph_one_one (G : StableGraph 1 1 → ℂ) :
    ∑ Γ, G Γ = G smoothTorus + G loopTorus := by
  classical
  have hne : smoothTorus ≠ loopTorus := fun h =>
    absurd (congrArg StableGraph.numEdges h) (by decide)
  rw [← Finset.sum_pair hne]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext Γ
  simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
  have hb := Γ.bounds
  obtain ⟨Vn, E, gen, ev, lv, hpos, hconn, hgen, hst⟩ := Γ
  simp only at hb
  obtain rfl : Vn = 1 := by omega
  have hlv : lv = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  have hev : ev = fun _ _ => 0 := funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst hlv hev
  rw [Fin.sum_univ_one] at hgen
  rcases (show E = 0 ∨ E = 1 by omega) with rfl | rfl
  · obtain rfl : gen = fun _ => 1 := funext fun w => by rw [Subsingleton.elim w 0]; omega
    exact Or.inl (StableGraph.ext rfl rfl HEq.rfl
      (heq_of_eq (funext fun (e : Fin 0) => e.elim0)) HEq.rfl)
  · obtain rfl : gen = fun _ => 0 := funext fun w => by rw [Subsingleton.elim w 0]; omega
    exact Or.inr rfl

/-- **The integral over `M(1, 1)`** on an idempotent. -/
theorem integral_one_one (hv11 : f.HasTQFTValues 1 1) (hv12 : f.HasTQFTValues 1 2)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω) (a : Fin f.rank) :
    M.integral 1 1 (Ω 1 1 fun _ => f.basis a) =
      M.integral 1 2 (M.psiClass (1 : Fin 2) ^ 2) *
          f.coord (PowerSeries.coeff 1 R.series F.unit) a -
        M.integral 1 1 (M.psiClass (0 : Fin 1)) *
          ∑ b, f.coord (PowerSeries.coeff 1 R.series (f.basis a)) b +
        (1 / 2) * f.coord (PowerSeries.coeff 1 R.series (f.basis a)) a := by
  rw [f.integral_omega_basis H R (by norm_num) hΩ, sum_stableGraph_one_one]
  have hsmooth : f.graphValue R Θ (fun _ => a) smoothTorus =
      M.integral 1 2 (M.psiClass (1 : Fin 2) ^ 2) *
          f.coord (PowerSeries.coeff 1 R.series F.unit) a -
        M.integral 1 1 (M.psiClass (0 : Fin 1)) *
          ∑ b, f.coord (PowerSeries.coeff 1 R.series (f.basis a)) b := by
    rw [graphValue]
    let t : Fin 2 → smoothTorus.Slot → Fin (3 * 1 + 1 - 2) := fun j _ => j
    rw [← Fintype.sum_equiv (e := (⟨t, fun k => k (Sum.inl 0), fun _ => rfl, fun k => funext
      fun s => by
        rcases s with l | ⟨e, _⟩
        · rw [Subsingleton.elim l 0]
        · exact Fin.elim0 (show Fin 0 from e)⟩ : Fin 2 ≃ (smoothTorus.Slot → Fin 2)))
      _ _ fun _ => rfl, Fin.sum_univ_two]
    have hv : ∀ (g' n' : ℕ) (j : Fin 2), g' = 1 → n' = 1 → ∀ (y : Fin n' → V) (kk : Fin n' → ℕ),
        (∀ x, y x = R.invCoeff j (f.basis a)) → (∀ x, kk x = j) →
        M.integral g' n' (Θ g' n' y * psiProduct M kk) =
        if j = 0 then f.coord (PowerSeries.coeff 1 R.series F.unit) a *
            M.integral 1 2 (M.psiClass (1 : Fin 2) ^ 2)
          else -(∑ b, f.coord (PowerSeries.coeff 1 R.series (f.basis a)) b) *
            M.integral 1 1 (M.psiClass (0 : Fin 1)) := fun g' n' j hg' hn' y kk hy hkk => by
      subst hg' hn'
      obtain rfl : y = fun _ => R.invCoeff j (f.basis a) := funext hy
      obtain rfl : kk = fun _ => (j : ℕ) := funext hkk
      rw [f.vertexIntegral_dimOne H R hΘ (by norm_num) (by norm_num) hv11 hv12]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp [tqftValue, invCoeff_zero, coord_basis, Fin.prod_univ_two, Fin.snoc]
      · simp [tqftValue, invCoeff_one, psiProduct]
    have hu : ∀ (j : Fin 2) (G : (Fin smoothTorus.numEdges × Bool → Fin f.rank) → ℂ),
        ∑ i, G i = G fun h => Fin.elim0 (show Fin 0 from h.1) := fun _ G =>
      Fintype.sum_eq_single _ fun i hi => (hi (funext fun h =>
        Fin.elim0 (show Fin 0 from h.1))).elim
    rw [hu 0, hu 1]
    have hvert : ∀ G : Fin smoothTorus.numVertices → ℂ, ∏ w, G w = G (show Fin 1 from 0) :=
      fun G => Fintype.prod_eq_single _ fun w hw => (hw (Subsingleton.elim (α := Fin 1) w 0)).elim
    have he : ∀ G : Fin smoothTorus.numEdges → ℂ, ∏ e, G e = 1 := fun G =>
      Finset.prod_eq_one fun e _ => Fin.elim0 (show Fin 0 from e)
    rw [he, he, hvert, hvert, one_mul, one_mul]
    have hval : smoothTorus.valence (show Fin 1 from 0) = 1 :=
      (Fintype.sum_eq_single (show Fin smoothTorus.numVertices from (0 : Fin 1)) fun w hw =>
        (hw (Subsingleton.elim (α := Fin 1) w 0)).elim).symm.trans smoothTorus.sum_valence
    have hs : ∀ s : smoothTorus.Slot, s = Sum.inl (0 : Fin 1) := fun s => by
      rcases s with l | ⟨e, _⟩
      · rw [Subsingleton.elim l 0]
      · exact Fin.elim0 (show Fin 0 from e)
    refine Eq.trans (congrArg₂ (· + ·) (hv _ _ 0 rfl hval _ _ (fun x => ?_) fun x => ?_)
      (hv _ _ 1 rfl hval _ _ (fun x => ?_) fun x => ?_)) ?_
    · rw [hs (smoothTorus.slot _ x)]; rfl
    · rfl
    · rw [hs (smoothTorus.slot _ x)]; rfl
    · rfl
    simp only [show ((1 : Fin 2) = 0) = False by simp, if_false, if_true]
    ring
  have hloop : f.graphValue R Θ (fun _ => a) loopTorus =
      f.coord (PowerSeries.coeff 1 R.series (f.basis a)) a := by
    rw [f.graphValue_trivalent H R hΘ (by norm_num) _ _ fun w => ⟨rfl,
      (Fintype.sum_eq_single w fun w' hw =>
        (hw (Subsingleton.elim (α := Fin 1) w' w)).elim).symm.trans
        loopTorus.sum_valence⟩]
    show ∑ i : Fin 1 × Bool → Fin f.rank,
      (∏ e : Fin 1, f.coord (PowerSeries.coeff 1 R.series (f.basis (i (e, true)))) (i (e, false)) *
          (f.theta (i (e, true)))⁻¹) *
        ∏ _w : Fin 1, ∑ x, f.theta x *
          ((∏ _l : Fin 1, if (0 : Fin 1) = 0 then f.coord (f.basis a) x else 1) *
            ∏ e : Fin 1, (if (0 : Fin 1) = 0 then f.coord (f.basis (i (e, true))) x else 1) *
              if (0 : Fin 1) = 0 then f.coord (f.basis (i (e, false))) x else 1) = _
    simp only [Fin.prod_univ_one, if_true, coord_basis]
    rw [Fintype.sum_eq_single fun _ => a]
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [mul_assoc, inv_mul_cancel₀ (f.theta_ne_zero a), mul_one]
    · intro i hi
      obtain ⟨⟨e, x⟩, hx⟩ : ∃ h, i h ≠ a := by
        by_contra h
        push Not at h
        exact hi (funext h)
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ?_)
      rw [Subsingleton.elim e 0] at hx
      cases x <;> by_cases hy : y = a <;> simp [hy, Ne.symm hx]
  rw [hsmooth, hloop]
  simp [StableGraph.weight, smoothTorus, loopTorus]

end Frame

end StableMappingClass.Moduli
