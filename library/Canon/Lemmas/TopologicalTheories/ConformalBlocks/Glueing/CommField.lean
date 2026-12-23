/-
A field across a node, with unit values at two further points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Field
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathBounds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.BranchFunctions

/-!
# A field across a node

On a curve with a further point on every component, a field which vanishes twice at the branches
of a node and has neither zero nor pole at two other points begins a lift of the zero field across
the node, whose higher orders vanish at the other two points.  So on the plumbed curves it gives
fields with neither zero nor pole there, with coefficients bounded uniformly in the parameter.

## Main results

* `LaurentSeries.IsExpansionAtZero.exists_norm_coeff_le_pow`: the growth of an expansion.
* `FarTopology.ConformalBlocks.exists_fieldSeries`: the field and its lift.
-/

noncomputable section

open BordismB CFT Set Filter
open scoped Manifold Topology

/-- The coefficients of an expansion grow at most geometrically. -/
theorem LaurentSeries.IsExpansionAtZero.exists_norm_coeff_le_pow {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) :
    ∃ M R : ℝ, 1 ≤ R ∧ ∀ j : ℤ, ‖c.coeff j‖ ≤ M * R ^ j.natAbs := by
  obtain ⟨z, hz, hz0⟩ := (h.and self_mem_nhdsWithin).exists
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set R := max 1 (max ‖z‖ ‖z‖⁻¹)
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖c.coeff n * z ^ n‖ ≤ C := by
    obtain ⟨B, hB⟩ := hz.summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
    exact ⟨B, fun n => hB ⟨n, rfl⟩⟩
  refine ⟨C, R, le_max_left _ _, fun j => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hC' := hC j
  rw [norm_mul, norm_zpow, ← le_div_iff₀ (zpow_pos hz0 j), div_eq_mul_inv, ← zpow_neg] at hC'
  refine hC'.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rcases Int.natAbs_eq j with e | e <;> rw [e]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans (le_max_right _ _)) _
  · rw [neg_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (norm_nonneg z) ((le_max_left _ _).trans (le_max_right _ _)) _

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ} {p q a b : S.points}

/-- Weaker constants are constants of the kernels. -/
theorem IsFieldKernels.mono {c : PointedCurve S m} {v : PointIndex S m → LaurentSeries ℂ}
    {ρ : ℝ} {n n' : ℕ} {M M' R R' : ℝ} {E : Bool → ℕ → markedFunctions c.insertion}
    (h : IsFieldKernels c p q v ρ n M R E) (hn : n ≤ n') (hM : M ≤ M') (hM' : 0 ≤ M')
    (hR : 0 ≤ R) (hR' : R ≤ R') : IsFieldKernels c p q v ρ n' M' R' E where
  exact_part := h.exact_part
  poles b N i hp hq j hj := h.poles b N i hp hq j (by omega)
  growth b N i j :=
    (h.growth b N i j).trans (mul_le_mul hM (pow_le_pow_left₀ hR hR' _) (by positivity) hM')
  bound b N y hy :=
    (h.bound b N y hy).trans (mul_le_mul hM (pow_le_pow_left₀ hR hR' _) (by positivity) hM')

/-- Finitely many expansions grow at most geometrically, with one rate. -/
theorem exists_forall_norm_coeff_le {ν : Type*} [Finite ν] (v : ν → LaurentSeries ℂ)
    (h : ∀ i, ∃ F, (v i).IsExpansionAtZero F) :
    ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ ∀ i (j : ℤ), ‖(v i).coeff j‖ ≤ M * R ^ j.natAbs := by
  choose F hF using h
  choose M R hR hMR using fun i => (hF i).exists_norm_coeff_le_pow
  obtain ⟨A, hA⟩ := Finite.exists_le M
  obtain ⟨B, hB⟩ := Finite.exists_le R
  refine ⟨max A 0, max B 1, le_max_right _ _, le_max_right _ _, fun i j => (hMR i j).trans ?_⟩
  exact mul_le_mul ((hA i).trans (le_max_left _ _))
    (pow_le_pow_left₀ (zero_le_one.trans (hR i)) ((hB i).trans (le_max_left _ _)) _)
    (pow_nonneg (zero_le_one.trans (hR i)) _) (le_max_right _ _)

/-- The two pairs of branches. -/
theorem injective_pairBranches (hpq : p ≠ q) (hab : a ≠ b) (hap : a ≠ p) (haq : a ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q) :
    Function.Injective (Sum.elim (fun s => (Sum.inl (cond s q p) : PointIndex S m))
      fun s => Sum.inl (cond s b a)) := by
  rintro ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) e <;>
    simp_all [hpq.symm, hab.symm, hap.symm, haq.symm, hbp.symm, hbq.symm]

/-- The kernels of a unit field at the branches, vanishing at `a` and `b` up to order `o`. -/
theorem exists_fieldKernels_vanishing (k : PointedCurve S m) (hpq : p ≠ q) (hab : a ≠ b)
    (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q)
    (hx : ∀ x, ∃ j, k.point (Sum.inr j) ∈ connectedComponent (α := S.surface.carrier) x) {r : ℝ}
    (hr : IsDiscRadius k.insertion r) {v₀ : PointIndex S m → LaurentSeries ℂ}
    (hv₀ : ∀ s, (∀ j < (0 : ℤ), (v₀ (Sum.inl (cond s q p))).coeff j = 0) ∧
      (v₀ (Sum.inl (cond s q p))).coeff 0 ≠ 0)
    {Mv Rv : ℝ} (hMv : 0 ≤ Mv) (hRv : 1 ≤ Rv)
    (hgv : ∀ i (j : ℤ), ‖(v₀ i).coeff j‖ ≤ Mv * Rv ^ j.natAbs) {n₀ : ℕ}
    (hn₀ : ∀ i, ∀ j < -(n₀ : ℤ), (v₀ i).coeff j = 0) {o : ℕ} (ho : 1 ≤ o) :
    ∃ (n : ℕ) (M R : ℝ) (E : Bool → ℕ → markedFunctions k.insertion),
      0 ≤ M ∧ 1 ≤ R ∧ R⁻¹ ≤ r ∧ r ≤ R ∧ IsFieldKernels k p q v₀ r n M R E ∧
      ∀ s' N s, ∀ j ≤ (o : ℤ),
        (expansionHom k.insertion (E s' N) (Sum.inl (cond s b a))).coeff j = 0 := by
  classical
  let β : Bool ⊕ Bool → PointIndex S m :=
    Sum.elim (fun s => Sum.inl (cond s q p)) (fun s => Sum.inl (cond s b a))
  have hβ : Function.Injective β := injective_pairBranches hpq hab hap haq hbp hbq
  obtain ⟨n, M₀, R₀, G, hM₀, hR₀, hG⟩ := exists_multiBranchFunctions
    (X := k.complexStructure.Curve) (P := k.insertion) β hβ
    (fun y => let ⟨j, hj⟩ := hx y
      ⟨Sum.inr j, fun ⟨s, e⟩ => by cases s <;> exact Sum.inl_ne_inr e, hj⟩) hr o
  have hout : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q →
      (∃ s, i = Sum.inl (cond s b a)) ∨ i ∉ range β := by
    intro i hip hiq
    by_cases hi : i ∈ range β
    · obtain ⟨(_ | _) | s, rfl⟩ := hi
      exacts [absurd rfl hip, absurd rfl hiq, Or.inl ⟨s, rfl⟩]
    · exact Or.inr hi
  have hex : ∀ s, ∀ d ≤ (1 : ℤ),
      HasExactPart k p q d s n r (M₀ * R₀ ^ d.natAbs) (G (Sum.inl s) d) := by
    intro s d hd
    obtain ⟨hjet, hpole, hbd⟩ := hG (Sum.inl s) d (by omega)
    refine ⟨fun s' j hj => (hjet (Sum.inl s') j (by omega)).trans
      (if_congr (by simp) rfl rfl), fun i hip hiq j hj => ?_, hbd⟩
    rcases hout i hip hiq with ⟨s', rfl⟩ | hi
    · exact (hjet (Sum.inr s') j (by omega)).trans (if_neg fun e => Sum.inr_ne_inl e.1)
    · exact hpole i hi j hj
  obtain ⟨a₀, ha₀, hva⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ s, a₀ ≤ ‖(v₀ (Sum.inl (cond s q p))).coeff 0‖ :=
    ⟨min ‖(v₀ (Sum.inl p)).coeff 0‖ ‖(v₀ (Sum.inl q)).coeff 0‖,
      lt_min (norm_pos_iff.2 (hv₀ false).2) (norm_pos_iff.2 (hv₀ true).2),
      fun s => by cases s; exacts [min_le_left _ _, min_le_right _ _]⟩
  have hinv := fun s => LaurentSeries.norm_coeff_inv_le (zero_le_one.trans hRv) ha₀ (hv₀ s).1
    (hva s) fun j => by simpa using hgv (Sum.inl (cond s q p)) (j : ℤ)
  set R₁ := max (max R₀ ((1 + Mv / a₀) * Rv)) (max (max r r⁻¹) Rv) with hR₁def
  set M₁ := max (M₀ * R₀) (max Mv a₀⁻¹) with hM₁def
  have hR₁ : 1 ≤ R₁ := hRv.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM₁ : 0 ≤ M₁ := hMv.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hRv₁ : Rv ≤ R₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hR₀₁ : R₀ ≤ R₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hMR : M₀ ≤ M₀ * R₀ := le_mul_of_one_le_right hM₀ hR₀
  obtain ⟨n', M', R', hM', hR', hker⟩ := exists_fieldKernels (max n n₀) hM₁ hR₁
  have hu : IsUnitField p q (max n n₀) M₁ R₁ v₀
      (fun s => (v₀ (Sum.inl (cond s q p)))⁻¹) := {
    poles := fun i j hj => hn₀ i j (by omega)
    regular := fun s => (hv₀ s).1
    inverse_regular := fun s => (hinv s).2.1
    inverse := fun s => (hinv s).1
    growth := fun i j => (hgv i j).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (pow_le_pow_left₀ (zero_le_one.trans hRv) hRv₁ _) (by positivity) hM₁)
    inverse_growth := fun s j => ((hinv s).2.2 j).trans (mul_le_mul
      ((le_max_right _ _).trans (le_max_right _ _))
      (pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans (le_max_left _ _)) _)
      (by positivity) hM₁) }
  have hrR : R₁⁻¹ ≤ r ∧ r ≤ R₁ :=
    ⟨inv_le_of_inv_le₀ hr.pos (((le_max_right _ _).trans (le_max_left _ _)).trans
      (le_max_right _ _)), ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)⟩
  obtain ⟨E, hE, hEvan⟩ := hker k (fun s l => G (Sum.inl s) (-(l : ℤ)))
    (fun s d => G (Sum.inl s) (d : ℤ)) hr hrR.1 hrR.2 hu
    (fun s l _ => by
      obtain ⟨h1, h2, h3⟩ := hex s (-(l : ℤ)) (by omega)
      refine ⟨h1, fun i hp hq j hj => h2 i hp hq j (by omega), fun y hy => (h3 y hy).trans ?_⟩
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact mul_le_mul (hMR.trans (le_max_left _ _))
        (pow_le_pow_left₀ (zero_le_one.trans hR₀) hR₀₁ _) (by positivity) hM₁)
    (fun s d hd => by
      obtain ⟨h1, h2, h3⟩ := hex s (d : ℤ) (by exact_mod_cast hd)
      refine ⟨h1, fun i hp hq j hj => h2 i hp hq j (by omega), fun y hy => (h3 y hy).trans ?_⟩
      refine le_trans ?_ (le_max_left _ _)
      rw [Int.natAbs_natCast]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₀ hd) hM₀).trans_eq (by rw [pow_one]))
  refine ⟨n', M', max R' R₁, E, hM', hR'.trans (le_max_left _ _),
    (inv_anti₀ (zero_lt_one.trans_le hR₁) (le_max_right _ _)).trans hrR.1,
    hrR.2.trans (le_max_right _ _),
    hE.mono le_rfl le_rfl hM' (zero_le_one.trans hR') (le_max_left _ _), fun s' N s j hj => ?_⟩
  refine hEvan (expansionCoeff k.insertion (β (Sum.inr s)) j) ?_ ?_ s' N
  · exact fun s' d _ => ((hG (Sum.inl s') _ (by omega)).1 (Sum.inr s) j hj).trans
      (if_neg fun e => Sum.inr_ne_inl e.1)
  · exact fun s' d hd => ((hG (Sum.inl s') _ (by omega)).1 (Sum.inr s) j hj).trans
      (if_neg fun e => Sum.inr_ne_inl e.1)

/-- **The field across the node**: a lift of zero whose order zero has neither zero nor pole at
`a` and `b` and whose higher orders, functions times one field, vanish there. -/
theorem exists_fieldSeries (k : PointedCurve S m) (hpq : p ≠ q) (hab : a ≠ b)
    (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q)
    (hx : ∀ x, ∃ j, k.point (Sum.inr j) ∈ connectedComponent (α := S.surface.carrier) x) {r : ℝ}
    (hr : IsDiscRadius k.insertion r) :
    ∃ (n : ℕ) (M R : ℝ) (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ)
      (f : ℕ → markedFunctions k.insertion) (v : PointIndex S m → LaurentSeries ℂ)
      (V₀ Vv : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y),
      0 ≤ M ∧ R⁻¹ ≤ r ∧ r ≤ R ∧ IsSewingLift p q 0 ℓ n M R ∧
      PointedCurve.IsMotion (fun _ => k) 0 V₀ (ℓ 0) ∧
      PointedCurve.IsMotion (fun _ => k) 0 Vv v ∧
      (∀ l, 1 ≤ l → ℓ l = expansionHom k.insertion (f l) * v ∧
        ∀ y ∈ discExterior k.insertion r, ‖(f l).1 y‖ ≤ M * R ^ l) ∧
      (∀ l s, ∀ j < (0 : ℤ), (ℓ l (Sum.inl (cond s b a))).coeff j = 0) ∧
      (∀ s, (ℓ 0 (Sum.inl (cond s b a))).coeff 0 ≠ 0) ∧
      ∀ l s, 1 ≤ l → (ℓ l (Sum.inl (cond s b a))).coeff 0 = 0 := by
  classical
  obtain ⟨v₀, hv₀, hV₀⟩ := k.exists_baseField hpq hx
  obtain ⟨v₁, hv₁, hV₁⟩ := k.exists_baseField hab hx
  obtain ⟨V, hV⟩ : ∃ V, PointedCurve.IsMotion (fun _ => k) 0 V v₀ := by
    obtain ⟨V, hV⟩ := hV₀ 1 k.insertion.one_mem_expansions 0
    exact ⟨V, by rwa [one_mul] at hV⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ i, ∀ j < -(n₀ : ℤ), (v₀ i).coeff j = 0 ∧ (v₁ i).coeff j = 0 := by
    obtain ⟨B, hB⟩ := Finite.exists_le fun x : Bool × PointIndex S m =>
      (-(cond x.1 (v₁ x.2) (v₀ x.2)).order).toNat
    exact ⟨B, fun i j hj => ⟨HahnSeries.coeff_eq_zero_of_lt_order
      (by have := hB (false, i); simp only [cond_false] at this; omega),
      HahnSeries.coeff_eq_zero_of_lt_order
      (by have := hB (true, i); simp only [cond_true] at this; omega)⟩⟩
  let β : Bool ⊕ Bool → PointIndex S m :=
    Sum.elim (fun s => Sum.inl (cond s q p)) (fun s => Sum.inl (cond s b a))
  have hβ : Function.Injective β := injective_pairBranches hpq hab hap haq hbp hbq
  set o := n₀ + 2 with ho
  obtain ⟨n, M₀, R₀, G, hM₀, hR₀, hG⟩ := exists_multiBranchFunctions
    (X := k.complexStructure.Curve) (P := k.insertion) β hβ
    (fun y => let ⟨j, hj⟩ := hx y
      ⟨Sum.inr j, fun ⟨s, e⟩ => by cases s <;> exact Sum.inl_ne_inr e, hj⟩) hr o
  -- the order zero
  set F₁ : markedFunctions k.insertion := G (Sum.inr false) 0 + G (Sum.inr true) 0 with hF₁
  set ℓ₀ := expansionHom k.insertion F₁ * v₁ with hℓ₀
  obtain ⟨V₀, hV₀'⟩ := hV₁ _ ((mem_expansions_iff_expansionHom _).2 ⟨F₁, rfl⟩) 0
  have hF₁jet : ∀ x, ∀ j ≤ (o : ℤ), (expansionHom k.insertion F₁ (β x)).coeff j =
      if (∃ s, x = Sum.inr s) ∧ j = 0 then 1 else 0 := fun x j hj => by
    rw [hF₁, map_add, Pi.add_apply, HahnSeries.coeff_add, (hG _ 0 (by omega)).1 x j hj,
      (hG _ 0 (by omega)).1 x j hj]
    rcases x with s | (_ | _) <;> simp
  have hℓ₀br : ∀ s, ∀ j ≤ (1 : ℤ), (ℓ₀ (Sum.inl (cond s q p))).coeff j = 0 := fun s j hj =>
    LaurentSeries.coeff_mul_eq_zero_of_lt (a := (o : ℤ) + 1)
      (fun i hi => (hF₁jet (Sum.inl s) i (by omega)).trans (if_neg (by simp)))
      (fun i hi => (hn₀ _ i hi).2) (by omega)
  have hℓ₀ab : ∀ s, ∀ j ≤ (0 : ℤ),
      (ℓ₀ (Sum.inl (cond s b a))).coeff j = (v₁ (Sum.inl (cond s b a))).coeff j := fun s j hj => by
    have h := LaurentSeries.coeff_mul_eq_zero_of_lt (a := (o : ℤ) + 1)
      (f := expansionHom k.insertion F₁ (β (Sum.inr s)) - 1) (h := v₁ (Sum.inl (cond s b a)))
      (fun i hi => by
        rw [HahnSeries.coeff_sub, hF₁jet _ i (by omega), HahnSeries.coeff_one]
        rcases eq_or_ne i 0 with rfl | h0 <;> simp [*])
      (fun i hi => (hv₁ s).1 i hi) (n := j) (by omega)
    rw [sub_mul, one_mul, HahnSeries.coeff_sub, sub_eq_zero] at h
    exact h
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, ∀ i, ∀ j < -(n₂ : ℤ), (ℓ₀ i).coeff j = 0 := by
    obtain ⟨B, hB⟩ := Finite.exists_le fun i : PointIndex S m => (-(ℓ₀ i).order).toNat
    exact ⟨B, fun i j hj =>
      HahnSeries.coeff_eq_zero_of_lt_order (by have := hB i; omega)⟩
  -- the unit field of the kernels
  obtain ⟨Mv, Rv, hMv, hRv, hgv⟩ := exists_forall_norm_coeff_le v₀ fun i => ⟨_, hV.2 i⟩
  obtain ⟨Mℓ, Rℓ, hMℓ, hRℓ, hgℓ⟩ := exists_forall_norm_coeff_le ℓ₀ fun i => ⟨_, hV₀'.2 i⟩
  obtain ⟨n', M', R', E, hM', hR', hr1, hr2, hE, hEvan⟩ := exists_fieldKernels_vanishing (a := a)
    (b := b) k hpq hab hap haq hbp hbq hx hr hv₀ hMv hRv hgv (fun i j hj => (hn₀ i j hj).1)
    (o := o) (by omega)
  -- the lift
  set n₁ := max n' n₂
  set M₂ := max M' Mℓ
  set R₂ := max R' Rℓ
  have hM₂ : 0 ≤ M₂ := hM'.trans (le_max_left _ _)
  have hR₂ : 1 ≤ R₂ := hR'.trans (le_max_left _ _)
  obtain ⟨R₃, hR₃, hlift⟩ := exists_fieldLift n₁ hM₂ hR₂
  obtain ⟨f, hlf, hfb, hfvan⟩ := hlift k ℓ₀
    (hE.mono (le_max_left _ _) (le_max_left _ _) hM₂ (zero_le_one.trans hR') (le_max_left _ _))
    (fun s j hj => hℓ₀br s j hj.le) (fun i _ _ j hj => hn₂ i j (by omega))
    fun i j => (hgℓ i j).trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (zero_le_one.trans hRℓ) (le_max_right _ _) _)
      (by positivity) hM₂)
  have hc : (ℓ₀ (Sum.inl p)).coeff 1 + (ℓ₀ (Sum.inl q)).coeff 1 = 0 := by
    rw [show (ℓ₀ (Sum.inl p)).coeff 1 = 0 from hℓ₀br false 1 le_rfl,
      show (ℓ₀ (Sum.inl q)).coeff 1 = 0 from hℓ₀br true 1 le_rfl, add_zero]
  rw [hc] at hlf
  set ℓ : ℕ → PointIndex S m → LaurentSeries ℂ :=
    fun l => if l = 0 then ℓ₀ else expansionHom k.insertion (f l) * v₀
  have hpow : ∀ l : ℕ, R₃ ^ l ≤ (max R₃ R') ^ l := fun l =>
    pow_le_pow_left₀ (zero_le_one.trans hR₃) (le_max_left _ _) l
  have hfab : ∀ l s, ∀ j ≤ (o : ℤ),
      (expansionHom k.insertion (f l) (β (Sum.inr s))).coeff j = 0 := fun l s j hj => by
    exact hfvan (expansionCoeff k.insertion (β (Sum.inr s)) j) (fun s' N => hEvan s' N s j hj) l
  have hab' : ∀ l s, 1 ≤ l → ∀ j ≤ (0 : ℤ), (ℓ l (Sum.inl (cond s b a))).coeff j = 0 :=
    fun l s hl j hj => by
      show ((if l = 0 then ℓ₀ else expansionHom k.insertion (f l) * v₀) _).coeff j = 0
      rw [if_neg (Nat.one_le_iff_ne_zero.1 hl)]
      exact LaurentSeries.coeff_mul_eq_zero_of_lt (a := (o : ℤ) + 1)
        (fun i hi => hfab l s i (by omega)) (fun i hi => (hn₀ _ i hi).1) (by omega)
  refine ⟨n₁, M₂, max R₃ R', ℓ, f, v₀, V₀, V, hM₂,
    (inv_anti₀ (zero_lt_one.trans_le hR') (le_max_right _ _)).trans hr1,
    hr2.trans (le_max_right _ _), ?_, hV₀', hV,
    fun l hl => ⟨if_neg (Nat.one_le_iff_ne_zero.1 hl),
      fun y hy => (hfb l y hy).trans (mul_le_mul_of_nonneg_left (hpow l) hM₂)⟩,
    fun l s j hj => ?_, fun s => ?_, fun l s hl => hab' l s hl 0 le_rfl⟩
  · exact { branches := hlf.branches, left_below := hlf.left_below,
            right_below := hlf.right_below, poles := hlf.poles,
            one_le := hR₃.trans (le_max_left _ _),
            growth := fun l i j =>
              (hlf.growth l i j).trans (mul_le_mul_of_nonneg_left (hpow _) hM₂) }
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact (hℓ₀ab s j hj.le).trans ((hv₁ s).1 j hj)
    · exact hab' l s hl j hj.le
  · exact (hℓ₀ab s 0 le_rfl).trans_ne (hv₁ s).2

end FarTopology.ConformalBlocks

end
