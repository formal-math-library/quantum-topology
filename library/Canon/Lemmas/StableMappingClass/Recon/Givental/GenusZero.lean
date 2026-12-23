/-
The R-matrix of a semisimple theory read in genus zero.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.GraphValues
import Canon.Lemmas.StableMappingClass.Recon.Assembly.SmoothGraph
import Canon.Lemmas.StableMappingClass.Recon.Givental.Vertex
import Canon.Lemmas.StableMappingClass.Recon.GraphCut.Incidence

/-!
# The `R`-matrix in genus zero

Let `R⁻¹` and `R'⁻¹` first differ at `z^k`, by `δ`.  In the integral over `M(0, k + 3)` of the
two theories at `(ε_i, ε_l, …, ε_l)` with `i ≠ l` every term agrees or has two different
idempotents at a vertex, apart from the term of `ψ₁^k`; so equal classes in genus zero make `δ`
diagonal.

## Main results

* `StableMappingClass.Recon.coord_invCoeff_sub_eq_zero`: `δ` is diagonal.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

section Graphs

variable {g n : ℕ} (Γ : StableGraph g n)

/-- The legs and half-edges are those at the vertices. -/
theorem sum_slots {A : Type*} [AddCommMonoid A] (F : Γ.Slot → A) :
    ∑ w, ∑ a, F (Γ.slot w a) = ∑ s, F s := by
  rw [← Fintype.sum_sigma', ← (bijective_slot Γ).sum_comp F]

/-- In genus zero every vertex has genus zero and there is one vertex more than edges. -/
theorem genus_eq_zero_of_genus_zero (Γ : StableGraph 0 n) :
    (∀ w, Γ.genus w = 0) ∧ Γ.numVertices = Γ.numEdges + 1 := by
  have : Nonempty (Fin Γ.numVertices) := ⟨⟨0, Γ.numVertices_pos⟩⟩
  have hV := Cut.card_vertices_le Γ.endVertex Γ.connected
  rw [Fintype.card_fin, Fintype.card_fin] at hV
  have hg := Γ.genus_eq
  refine ⟨fun w => ?_, by omega⟩
  have := Finset.single_le_sum (f := Γ.genus) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  omega

/-- The dimensions of the vertices in genus zero add up to `n - 3` less the edges. -/
theorem sum_dim_of_genus_zero (Γ : StableGraph 0 n) :
    ∑ w, (3 * Γ.genus w + Γ.valence w - 3) + Γ.numEdges + 3 = n := by
  obtain ⟨hg, hV⟩ := genus_eq_zero_of_genus_zero Γ
  have h3 : ∀ w, 3 * Γ.genus w + Γ.valence w - 3 + 3 = Γ.valence w := fun w => by
    have := Γ.two_lt_valence w
    rw [hg w] at this ⊢
    omega
  have hs : ∑ w, (3 * Γ.genus w + Γ.valence w - 3 + 3) = ∑ w, Γ.valence w :=
    Finset.sum_congr rfl fun w _ => h3 w
  rw [Finset.sum_add_distrib, Γ.sum_valence, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hs
  omega

/-- In genus zero a graph with one edge has a second leg beside each leg. -/
theorem exists_leg_ne (Γ : StableGraph 0 n) (hE : Γ.numEdges = 1) (l : Fin n) :
    ∃ l', l' ≠ l ∧ Γ.legVertex l' = Γ.legVertex l := by
  obtain ⟨hg, hV⟩ := genus_eq_zero_of_genus_zero Γ
  have hends : ∀ e, Γ.endVertex e false ≠ Γ.endVertex e true := by
    intro e he
    have key : ∀ v w : Fin Γ.numVertices, v = w := fun v w => by
      induction Γ.connected v w with
      | rel x y hxy =>
        obtain ⟨e', rfl, rfl⟩ := hxy
        rw [Fin.ext (show (e' : ℕ) = e by omega), he]
      | refl x => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have h01 := key ⟨0, by omega⟩ ⟨1, by omega⟩
    simp at h01
  by_contra hne
  push Not at hne
  have h3 := Γ.two_lt_valence (Γ.legVertex l)
  rw [hg, Cut.valence_eq_card] at h3
  have h2 : Fintype.card {s : Γ.Slot // Γ.slotVertex s = Γ.legVertex l} ≤ Fintype.card Bool := by
    refine Fintype.card_le_of_injective (fun s => s.1.isLeft) ?_
    rintro ⟨a | ⟨e, x⟩, ha⟩ ⟨b | ⟨e', y⟩, hb⟩ h <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.true_eq_false, Bool.false_eq_true] at h
    · have h1 : a = l := by_contra fun hc => hne a hc ha
      have h2 : b = l := by_contra fun hc => hne b hc hb
      subst h1
      subst h2
      rfl
    · obtain rfl : e = e' := Fin.ext (by omega)
      simp only [StableGraph.slotVertex, Sum.elim_inr] at ha hb
      cases x <;> cases y <;>
        first
          | rfl
          | exact absurd (ha.trans hb.symm) (hends e)
          | exact absurd (hb.trans ha.symm) (hends e)
  rw [Fintype.card_bool] at h2
  omega

end Graphs

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- The powers `(k, 0, …, 0)` give the power of the first cotangent class. -/
theorem psiProduct_single_zero {g m : ℕ} (k : ℕ) :
    psiProduct M (g := g) (Pi.single (0 : Fin (m + 1)) k) =
      M.psiClass (0 : Fin (m + 1)) ^ k := by
  rw [psiProduct, List.ofFn_succ, List.prod_cons, Pi.single_eq_same]
  simp [Fin.succ_ne_zero]

/-- **The term of `ψ₁^k` in genus zero**: at `(x, ε_l, …, ε_l)` only the untranslated value
contributes, which reads off the coordinate of `x` along `ε_l`. -/
theorem integral_psiClass_pow_of_basis (H : IntegralFacts M) (f : Frame F)
    (hω : ∀ g n, 2 < 2 * g + n → f.HasTQFTValues g n) (R : RMatrix F.pairing) {Θ : M.ClassFamily V}
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (k : ℕ) (x : V) (l : Fin f.rank) :
    M.integral 0 (k + 3) (Θ 0 (k + 3) (Fin.cons x fun _ => f.basis l) *
        psiProduct M (Pi.single 0 k)) =
      f.theta l * f.coord x l *
        M.integral 0 (k + 3) (M.psiClass (0 : Fin (k + 3)) ^ k) := by
  have hst : 2 < 2 * 0 + (k + 3) := by omega
  rw [Frame.vertexIntegral_eq H R hΘ hst _ (Pi.single 0 k), Finset.sum_eq_single 0]
  rotate_left
  · intro m _ hm
    refine smul_eq_zero.2 (Or.inr (Finset.sum_eq_zero fun k' _ => ?_))
    split_ifs with hk'
    · obtain ⟨p, hp⟩ : ∃ p, (k' p : ℕ) < 2 := by
        by_contra hs
        push Not at hs
        have h2 := Finset.card_nsmul_le_sum univ (fun q => (k' q : ℕ)) 2 fun q _ => hs q
        rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
        simp at hk'
        omega
      rw [MultilinearMap.map_coord_zero (F.degreeZero.omega 0 (k + 3 + m)) (Fin.natAdd _ p)
        (by rw [Fin.append_right]; exact translationCoeff_of_lt_two R F.unit hp)]
      simp
    · rfl
  · simp
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Fintype.sum_unique,
    if_pos (by simp), List.ofFn_zero, List.prod_nil, mul_one,
    show M.forgetMany hst 0 = ContinuousMap.id _ from rfl, ComplexCohomology.pullback,
    singularCohomologyRingMap_id, AlgHom.id_apply, psiProduct_single_zero]
  suffices hval : ∀ y : Fin 0 → V, F.degreeZero.omega 0 (k + 3 + 0)
      (Fin.append (Fin.cons x fun _ => f.basis l) y) = (f.theta l * f.coord x l) • 1 by
    rw [hval, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  intro y
  rw [show Fin.append (Fin.cons x fun _ => f.basis l) y = Fin.cons x fun _ => f.basis l from
    funext fun a => Fin.append_left _ y a]
  refine (hω 0 (k + 3) hst _).trans
    (congrArg (· • (1 : ComplexCohomology (M.space 0 (k + 3)))) ?_)
  rw [Frame.tqftValue, Fintype.sum_eq_single l]
  · rw [Fin.prod_univ_succ]
    simp [Frame.coord_basis]
  · intro p hp
    refine mul_eq_zero.2 (Or.inr ?_)
    rw [Fin.prod_univ_succ, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 2))), mul_zero]
    simp [Frame.coord_basis, hp]

variable {g n r N : ℕ} (b : Module.Basis (Fin r) ℂ V)

/-- The summand of a graph at the powers `c` and the indices `j`, in the integral of the
transformed theory at `v`. -/
def graphSummand (R : RMatrix F.pairing) (Θ : M.ClassFamily V) (v : Fin n → V)
    (Γ : StableGraph g n) (c : Γ.Slot → Fin N) (j : Fin Γ.numEdges × Bool → Fin r) : ℂ :=
  (∏ e, (b.tensorProduct b).repr
      (R.edgeCoeff F.pairing_nondegenerate (c (.inr (e, false))) (c (.inr (e, true))))
      (j (e, false), j (e, true))) *
    ∏ w, M.integral (Γ.genus w) (Γ.valence w)
      (Θ (Γ.genus w) (Γ.valence w)
          (fun a => Sum.elim (fun x => R.invCoeff (c (.inl x)) (v x)) (fun h => b (j h))
            (Γ.slot w a)) *
        psiProduct M fun a => (c (Γ.slot w a) : ℕ))

section Summand

variable {R R' : RMatrix F.pairing} {Θ Θ' : M.ClassFamily V} (H : IntegralFacts M)
  (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
  (hΘ' : M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
  (v : Fin n → V) (Γ : StableGraph g n) (c : Γ.Slot → Fin N)
  (j : Fin Γ.numEdges × Bool → Fin r)

include H hΘ

/-- A summand with a power above the dimension of a vertex vanishes. -/
theorem graphSummand_eq_zero_of_lt (w : Fin Γ.numVertices)
    (hw : 3 * Γ.genus w + Γ.valence w - 3 < ∑ a, (c (Γ.slot w a) : ℕ)) :
    graphSummand b R Θ v Γ c j = 0 := by
  rw [graphSummand, Finset.prod_eq_zero (Finset.mem_univ w)
    (vertexIntegral_eq_zero H R hΘ (Γ.two_lt_valence w) _ _ hw), mul_zero]

/-- A summand with two legs at one vertex, of power zero and at vectors without a common
idempotent, vanishes. -/
theorem graphSummand_eq_zero_of_mixed (f : Frame F)
    (hω : ∀ g n, 2 < 2 * g + n → f.HasTQFTValues g n) {x y : Fin n}
    (hxy : Γ.legVertex y = Γ.legVertex x) (hx : (c (.inl x) : ℕ) = 0) (hy : (c (.inl y) : ℕ) = 0)
    (hv : ∀ p, f.coord (v x) p = 0 ∨ f.coord (v y) p = 0) :
    graphSummand b R Θ v Γ c j = 0 := by
  obtain ⟨a, ha⟩ := exists_slot_eq Γ (Sum.inl x)
  obtain ⟨a', ha'⟩ : ∃ a', Γ.slot (Γ.legVertex x) a' = Sum.inl y := by
    rw [← hxy]
    exact exists_slot_eq Γ (Sum.inl y)
  refine mul_eq_zero.2 (Or.inr (Finset.prod_eq_zero (Finset.mem_univ (Γ.legVertex x)) ?_))
  refine vertexIntegral_eq_zero_of_mixed H R hΘ (Γ.two_lt_valence _) f hω _ _ (a := a) (b := a')
    fun p => ?_
  rw [show Γ.slot (Γ.legVertex x) a = Sum.inl x from ha, ha']
  simpa only [Sum.elim_inl, hx, hy, invCoeff_zero, Module.End.one_apply] using hv p

include hΘ'

/-- Summands with small coefficients agree. -/
theorem graphSummand_congr {k : ℕ} (hR : ∀ i < k, R.invCoeff i = R'.invCoeff i)
    (hleg : ∀ x, (c (.inl x) : ℕ) < k)
    (hedge : ∀ e, (c (.inr (e, false)) : ℕ) + c (.inr (e, true)) + 1 < k)
    (hvert : ∀ w, 3 * Γ.genus w + Γ.valence w - 3 < k + ∑ a, (c (Γ.slot w a) : ℕ)) :
    graphSummand b R Θ v Γ c j = graphSummand b R' Θ' v Γ c j := by
  rw [graphSummand, graphSummand]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [edgeCoeff_congr F.pairing_nondegenerate fun p hp => hR p (lt_of_le_of_lt hp (hedge e))]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [vertexIntegral_congr H R R' hΘ hΘ' (Γ.two_lt_valence w) hR _ _ (hvert w)]
    refine congrArg (fun y => M.integral _ _ (Θ' _ _ y * _)) (funext fun a => ?_)
    cases Γ.slot w a with
    | inl x => simp only [Sum.elim_inl, hR _ (hleg x)]
    | inr h => rfl

end Summand

open Classical in
/-- **The summand of the smooth graph with `ψ₁^k`** is the coefficient of `z^k`. -/
theorem graphSummand_smooth_top (H : IntegralFacts M) (f : Frame F)
    (hω : ∀ g n, 2 < 2 * g + n → f.HasTQFTValues g n) (S : RMatrix F.pairing)
    {Ψ : M.ClassFamily V}
    (hΨ : M.IsTranslation (S.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Ψ)
    (k : ℕ) (hst : 2 < 2 * 0 + (k + 3)) (i l : Fin f.rank) :
    graphSummand (N := 3 * 0 + (k + 3) - 2) f.basis S Ψ
      (fun a : Fin (k + 3) => if a = 0 then f.basis i else f.basis l) (smoothGraph 0 (k + 3) hst)
      (fun s => ⟨if s = Sum.inl 0 then k else 0, by split_ifs <;> omega⟩)
      (fun p => Fin.elim0 (show Fin 0 from p.1)) =
        f.theta l * f.coord (S.invCoeff k (f.basis i)) l *
          M.integral 0 (k + 3) (M.psiClass (0 : Fin (k + 3)) ^ k) := by
  let Γ₀ := smoothGraph 0 (k + 3) hst
  let top : Γ₀.Slot → Fin (3 * 0 + (k + 3) - 2) := fun s =>
    ⟨if s = Sum.inl 0 then k else 0, by split_ifs <;> omega⟩
  let v : Fin (k + 3) → V := fun a => if a = 0 then f.basis i else f.basis l
  let i₀ : Fin Γ₀.numEdges × Bool → Fin f.rank := fun p => Fin.elim0 (show Fin 0 from p.1)
  change graphSummand f.basis S Ψ v Γ₀ top i₀ = _
  simp only [graphSummand]
  rw [show (∏ e : Fin Γ₀.numEdges, _ : ℂ) = 1 from
      Finset.prod_eq_one fun e _ => Fin.elim0 (show Fin 0 from e), one_mul]
  let w₀ : Fin Γ₀.numVertices := ⟨0, one_pos⟩
  rw [Fintype.prod_eq_single w₀ fun w hw => (hw (Subsingleton.elim (α := Fin 1) w w₀)).elim,
    ← integral_psiClass_pow_of_basis H f hω S hΨ k (S.invCoeff k (f.basis i)) l]
  have key : ∀ (m : ℕ) (_ : m = k + 3) (s : Fin m → Γ₀.Slot)
      (_ : ∀ a : Fin m, ∃ x : Fin (k + 3), (x : ℕ) = (a : ℕ) ∧ s a = Sum.inl x),
      M.integral 0 m (Ψ 0 m (fun a => Sum.elim (fun x => S.invCoeff (top (.inl x)) (v x))
          (fun h => f.basis (i₀ h)) (s a)) * psiProduct M fun a => (top (s a) : ℕ)) =
        M.integral 0 (k + 3) (Ψ 0 (k + 3) (Fin.cons (S.invCoeff k (f.basis i)) fun _ =>
          f.basis l) * psiProduct M (Pi.single 0 k)) := by
    rintro m rfl s hs
    obtain rfl : s = Sum.inl := funext fun a => by
      obtain ⟨x, hx, hsx⟩ := hs a
      rw [hsx, Fin.ext hx]
    congr 2
    · refine congrArg _ (funext fun a => ?_)
      refine Fin.cases ?_ (fun b => ?_) a
      · simp [top, v]
      · simp [top, v, Fin.succ_ne_zero, invCoeff_zero]
    · refine congrArg _ (funext fun a => ?_)
      by_cases ha : a = 0
      · subst ha; simp [top]
      · simp [top, ha]
  refine key _ (valence_smoothGraph hst w₀) _ fun a => ⟨Fin.cast (valence_smoothGraph hst w₀) a,
    rfl, slot_smoothGraph hst w₀ a⟩

open Classical in
/-- **Equal classes in genus zero make the first difference diagonal.** -/
theorem coord_invCoeff_sub_eq_zero (H : IntegralFacts M) (f : Frame F)
    (hω : ∀ g n, 2 < 2 * g + n → f.HasTQFTValues g n) (R R' : RMatrix F.pairing)
    {Θ Θ' Ω Ω' : M.ClassFamily V}
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω)
    (hΘ' : M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
    (hΩ' : M.IsRMatrixAction F.pairing_nondegenerate R' Θ' Ω') {k : ℕ} (hk : 1 ≤ k)
    (hR : ∀ j < k, R.invCoeff j = R'.invCoeff j)
    (hψ : M.integral 0 (k + 3) (M.psiClass (0 : Fin (k + 3)) ^ k) ≠ 0)
    (heq : ∀ v, Ω 0 (k + 3) v = Ω' 0 (k + 3) v) {i l : Fin f.rank} (hil : i ≠ l) :
    f.coord ((R.invCoeff k - R'.invCoeff k) (f.basis i)) l = 0 := by
  let v : Fin (k + 3) → V := fun a => if a = 0 then f.basis i else f.basis l
  have hst : 2 < 2 * 0 + (k + 3) := by omega
  have hdiff := (Frame.integral_omega_eq H R hst hΩ f.basis v).symm.trans
    ((congrArg (M.integral 0 (k + 3)) (heq v)).trans
      (Frame.integral_omega_eq H R' hst hΩ' f.basis v))
  let Γ₀ := smoothGraph 0 (k + 3) hst
  let top : Γ₀.Slot → Fin (3 * 0 + (k + 3) - 2) := fun s =>
    ⟨if s = Sum.inl 0 then k else 0, by split_ifs <;> omega⟩
  let i₀ : Fin Γ₀.numEdges × Bool → Fin f.rank := fun p => Fin.elim0 (show Fin 0 from p.1)
  let summand := fun (S : RMatrix F.pairing) (Ψ : M.ClassFamily V) (Γ : StableGraph 0 (k + 3))
      (c : Γ.Slot → Fin (3 * 0 + (k + 3) - 2)) (j : Fin Γ.numEdges × Bool → Fin f.rank) =>
    graphSummand (N := 3 * 0 + (k + 3) - 2) f.basis S Ψ v Γ c j
  -- every other summand agrees
  have hsame : ∀ Γ c j, ¬(HEq Γ Γ₀ ∧ HEq c top) → summand R Θ Γ c j = summand R' Θ' Γ c j := by
    intro Γ c j hne
    obtain ⟨hg, -⟩ := genus_eq_zero_of_genus_zero Γ
    have hdim := sum_dim_of_genus_zero Γ
    by_cases hover : ∃ w, 3 * Γ.genus w + Γ.valence w - 3 < ∑ a, (c (Γ.slot w a) : ℕ)
    · obtain ⟨w, hw⟩ := hover
      simp only [summand, graphSummand_eq_zero_of_lt f.basis H hΘ v Γ c j w hw,
        graphSummand_eq_zero_of_lt f.basis H hΘ' v Γ c j w hw]
    push Not at hover
    have hsum : ∑ s, (c s : ℕ) + Γ.numEdges ≤ k := by
      have := Finset.sum_le_sum fun w (_ : w ∈ univ) => hover w
      rw [sum_slots Γ fun s => (c s : ℕ)] at this
      omega
    have hone : ∀ s, (c s : ℕ) ≤ ∑ s', (c s' : ℕ) := fun s =>
      Finset.single_le_sum (f := fun s' => (c s' : ℕ)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s)
    -- a vertex with the first leg and another one, both without cotangent classes
    have hmixed : ∀ x₀ : Fin (k + 3), x₀ ≠ 0 → Γ.legVertex x₀ = Γ.legVertex 0 →
        (c (.inl 0) : ℕ) = 0 → (c (.inl x₀) : ℕ) = 0 →
        summand R Θ Γ c j = summand R' Θ' Γ c j := by
      intro x₀ hx hvx h0 h1
      have hz : ∀ p, f.coord (v 0) p = 0 ∨ f.coord (v x₀) p = 0 := fun p => by
        simp only [v, if_pos, if_neg hx, Frame.coord_basis]
        by_cases hp : p = i
        · exact Or.inr (if_neg fun h => hil (hp.symm.trans h))
        · exact Or.inl (if_neg hp)
      simp only [summand, graphSummand_eq_zero_of_mixed f.basis H hΘ v Γ c j f hω hvx h0 h1 hz,
        graphSummand_eq_zero_of_mixed f.basis H hΘ' v Γ c j f hω hvx h0 h1 hz]
    have hpair : ∀ {e : Fin Γ.numEdges}, (c (.inr (e, false)) : ℕ) + c (.inr (e, true)) +
        ∑ x, (c (.inl x) : ℕ) ≤ ∑ s, (c s : ℕ) := fun {e} => by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, add_comm _ (∑ e, ∑ _x, _)]
      refine Nat.add_le_add_right ?_ _
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
      rw [Fintype.sum_bool, add_comm]
    by_cases hE : Γ.numEdges = 0
    · obtain rfl := eq_smoothGraph hst Γ hE
      have hle : ∀ x, (c (.inl x) : ℕ) ≤ k := fun x => le_trans (hone _) (by omega)
      by_cases htop : ∃ x, (c (.inl x) : ℕ) = k
      · obtain ⟨x, hx⟩ := htop
        have hz : ∀ y, y ≠ x → (c (.inl y) : ℕ) = 0 := fun y hy => by
          have h2 := Finset.add_le_sum (f := fun s => (c s : ℕ)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (Sum.inl x)) (Finset.mem_univ (Sum.inl y))
            fun h => hy (Sum.inl_injective h).symm
          omega
        by_cases hx0 : x = 0
        · subst hx0
          refine absurd ⟨HEq.rfl, heq_of_eq (funext fun s => Fin.ext ?_)⟩ hne
          rcases s with y | p
          · by_cases hy : y = 0
            · subst hy; simpa [top] using hx
            · simpa [top, hy] using hz y hy
          · exact Fin.elim0 (show Fin 0 from p.1)
        · obtain ⟨y, hy0, hyx⟩ : ∃ y : Fin (k + 3), y ≠ 0 ∧ y ≠ x := by
            by_cases h1 : x = 1
            · exact ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [h1, Fin.ext_iff]⟩
            · exact ⟨1, by simp, fun h => h1 h.symm⟩
          exact hmixed y hy0 rfl (hz 0 (Ne.symm hx0)) (hz y hyx)
      · push Not at htop
        by_cases hzero : ∀ x, (c (.inl x) : ℕ) = 0
        · exact hmixed 1 (by simp) rfl (hzero 0) (hzero 1)
        · push Not at hzero
          obtain ⟨x, hx⟩ := hzero
          refine graphSummand_congr f.basis H hΘ hΘ' v _ c j hR
            (fun y => lt_of_le_of_ne (hle y) (htop y))
            (fun e => Fin.elim0 (show Fin 0 from e)) fun w => ?_
          have h1 := hone (Sum.inl x)
          have h2 : ∑ a, (c ((smoothGraph 0 (k + 3) hst).slot w a) : ℕ) = ∑ s, (c s : ℕ) := by
            exact (Fintype.sum_eq_single w fun w' hw =>
              (hw (Subsingleton.elim (α := Fin 1) w' w)).elim).symm.trans
                (sum_slots (smoothGraph 0 (k + 3) hst) fun s => (c s : ℕ))
          have h3 := Finset.single_le_sum (f := fun w => 3 * (smoothGraph 0 (k + 3) hst).genus w +
            (smoothGraph 0 (k + 3) hst).valence w - 3) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ w)
          omega
    · have hvert : ∀ w, 3 * Γ.genus w + Γ.valence w - 3 < k + ∑ a, (c (Γ.slot w a) : ℕ) :=
        fun w => by
          have h3 := Finset.single_le_sum (f := fun w => 3 * Γ.genus w + Γ.valence w - 3)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
          omega
      by_cases hedge : ∀ e, (c (.inr (e, false)) : ℕ) + c (.inr (e, true)) + 1 < k
      · exact graphSummand_congr f.basis H hΘ hΘ' v Γ c j hR
          (fun x => by have := hone (Sum.inl x); omega) hedge hvert
      · push Not at hedge
        obtain ⟨e, he⟩ := hedge
        have h4 := hpair (e := e)
        obtain ⟨x₀, hx₀, hv₀⟩ := exists_leg_ne Γ (by omega) 0
        have hz : ∀ x, (c (.inl x) : ℕ) = 0 := fun x => by
          have h5 := Finset.single_le_sum (f := fun x => (c (.inl x) : ℕ))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
          omega
        exact hmixed x₀ hx₀ hv₀ (hz 0) (hz x₀)
  -- the remaining summand
  have hmain := fun (S : RMatrix F.pairing) (Ψ : M.ClassFamily V)
      (hΨ : M.IsTranslation (S.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Ψ) =>
    (graphSummand_smooth_top H f hω S hΨ k hst i l :
      summand S Ψ Γ₀ top i₀ = f.theta l * f.coord (S.invCoeff k (f.basis i)) l *
        M.integral 0 (k + 3) (M.psiClass (0 : Fin (k + 3)) ^ k))
  have hfin : summand R Θ Γ₀ top i₀ = summand R' Θ' Γ₀ top i₀ := by
    have hw : (Γ₀.weight : ℂ) = 1 := by simp [Γ₀, StableGraph.weight, smoothGraph]
    have hΓ : ∀ Γ, Γ ≠ Γ₀ → ∀ c j, summand R Θ Γ c j = summand R' Θ' Γ c j := fun Γ hΓ c j =>
      hsame Γ c j fun h => hΓ (eq_of_heq h.1)
    have hc : ∀ c, c ≠ top → ∀ j, summand R Θ Γ₀ c j = summand R' Θ' Γ₀ c j := fun c hc j =>
      hsame Γ₀ c j fun h => hc (eq_of_heq h.2)
    have hj : ∀ j : Fin Γ₀.numEdges × Bool → Fin f.rank, j = i₀ := fun j =>
      funext fun p => Fin.elim0 (show Fin 0 from p.1)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single Γ₀ ?_ (by simp), hw, one_mul,
      one_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single top ?_ (by simp),
      ← Finset.sum_sub_distrib, Fintype.sum_eq_single i₀ fun j hj' => (hj' (hj j)).elim] at hdiff
    · exact sub_eq_zero.1 hdiff
    · exact fun c _ hc' => sub_eq_zero.2 (Finset.sum_congr rfl fun j _ => hc c hc' j)
    · exact fun Γ _ hΓ' => sub_eq_zero.2 (congrArg _
        (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => hΓ Γ hΓ' c j))
  replace hfin := ((hmain R Θ hΘ).symm.trans hfin).trans (hmain R' Θ' hΘ')
  rw [LinearMap.sub_apply, map_sub, Pi.sub_apply, sub_eq_zero]
  exact mul_left_cancel₀ (f.theta_ne_zero l) (mul_right_cancel₀ hψ hfin)

end StableMappingClass.Recon
