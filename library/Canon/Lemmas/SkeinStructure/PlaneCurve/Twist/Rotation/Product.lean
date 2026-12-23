/-
The series of a product of coprime factors.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Invariance
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.PairSubspace
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.IdealValue
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Levels
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Preimage
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Split

/-!
# The series of a product of coprime factors

An ideal of colength `l` in the algebra of a product of factors coprime modulo `x` is a pair of
ideals of colengths `i + j = l`, and its pair of `y` and the top coefficient is the product of
those of the two ideals.  The characteristic polynomials are coprime, so the functions multiply
and so do the series.

## Main definitions

* `SkeinStructure.PlaneCurve.joinIdeals`: the ideal of a pair of ideals.

## Main results

* `SkeinStructure.PlaneCurve.exists_joinIdeals_eq`: every ideal is a pair.
* `SkeinStructure.PlaneCurve.idealValue_joinIdeals`: the value on a pair.
* `SkeinStructure.PlaneCurve.symSeries_mul`: the series is multiplicative.
-/

open Set Module Polynomial
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

section Window

variable {L M n : ℕ}

/-- A vector without coefficients at `x ^ 0` is a multiple of `x`. -/
theorem mem_range_mulX_of_forall_eq_zero {v : Fin L × Fin n → ℂ}
    (h : ∀ p : Fin L × Fin n, (p.1 : ℕ) = 0 → v p = 0) : v ∈ LinearMap.range (mulX L n) := by
  refine ⟨fun q => if hq : (q.1 : ℕ) + 1 < L then v (⟨q.1 + 1, hq⟩, q.2) else 0, funext fun p => ?_⟩
  rw [mulX, LinearMap.pi_apply]
  split_ifs with hp
  · rw [LinearMap.proj_apply]
    have := p.1.isLt
    rw [dif_pos (by simp only; omega)]
    exact congrArg (fun q => v (q, p.2)) (Fin.ext (by simp only; omega))
  · exact (h p (by omega)).symm

/-- The top coefficient survives the restriction. -/
theorem topCoeff_restrictLevel (h : M ≤ L) (hM : 0 < M) (v : Fin L × Fin n → ℂ) :
    topCoeff M n (restrictLevel n h v) = topCoeff L n v := by
  rw [topCoeff_apply, topCoeff_apply]
  by_cases hn : 0 < n
  · rw [dif_pos ⟨hM, hn⟩, dif_pos ⟨hM.trans_le h, hn⟩]
    rfl
  · rw [dif_neg fun e => hn e.2, dif_neg fun e => hn e.2]

end Window

variable {f g : Polynomial (PowerSeries ℂ)} {i j l : ℕ}

/-- The glueing as an equivalence. -/
def glueEquiv (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime (f.map PowerSeries.constantCoeff) (g.map PowerSeries.constantCoeff)) (L : ℕ) :
    ((Fin L × Fin f.natDegree) ⊕ (Fin L × Fin g.natDegree) → ℂ) ≃ₗ[ℂ]
      (Fin L × Fin (f * g).natDegree → ℂ) :=
  LinearEquiv.ofBijective (glue f g L) (glue_bijective hf hg h)

/-- A vector whose restriction is `x` times an element of an ideal is `x` times a vector over
that ideal. -/
theorem exists_mulX_eq_of_restrictLevel_mem {p : Polynomial (PowerSeries ℂ)} {k : ℕ}
    (hk : k + 1 ≤ l + 1) {U : Submodule ℂ (Fin (k + 1) × Fin p.natDegree → ℂ)}
    (hU : U ∈ idealSubspaces p k) {s : Fin (l + 1) × Fin p.natDegree → ℂ}
    (hs : restrictLevel p.natDegree hk s ∈ U.map (mulX (k + 1) p.natDegree)) :
    ∃ z, restrictLevel p.natDegree hk z ∈ U ∧ mulX (l + 1) p.natDegree z = s := by
  obtain ⟨u, hu, hus⟩ := hs
  obtain ⟨v, rfl⟩ := restrictLevel_surjective hk u
  obtain ⟨z, hz⟩ : s - mulX (l + 1) p.natDegree v ∈
      LinearMap.range (mulX (l + 1) p.natDegree) := by
    refine mem_range_mulX_of_forall_eq_zero fun q hq => ?_
    have e := congrFun hus (⟨0, by omega⟩, q.2)
    rw [← restrictLevel_mulX, restrictLevel_apply, restrictLevel_apply] at e
    rw [Pi.sub_apply, show q = (Fin.castLE hk ⟨0, by omega⟩, q.2) from
      Prod.ext (Fin.ext (by simpa using hq)) rfl, e, sub_self]
  refine ⟨v + z, ?_, by rw [map_add, hz, add_sub_cancel]⟩
  rw [map_add]
  refine add_mem hu (ker_mulX_le hU.1 hU.2.2 ?_)
  rw [LinearMap.mem_ker, ← restrictLevel_mulX, hz, map_sub, restrictLevel_mulX, hus, sub_self]

/-- The value of `omega` on an ideal, without coordinates on the quotient. -/
theorem idealValue_omega_eq {p : Polynomial (PowerSeries ℂ)} (hp : p.Monic) {L : ℕ}
    {W : Submodule ℂ (Fin L × Fin p.natDegree → ℂ)}
    (hY : ∀ v ∈ W, mulY p L p.natDegree v ∈ W) :
    idealValue (fun _ a η => omega a η) p L W = omega
      (Submodule.mapQ _ _ ((mulY p L p.natDegree).restrict hY) (shifted_le_comap_mulY hp hY))
      ((shifted L p.natDegree W).liftQ ((topCoeff L p.natDegree).comp W.subtype)
        (shifted_le_ker_topCoeff W)) := by
  rw [idealValue, dif_pos ⟨hY, shifted_le_ker_topCoeff W⟩, dif_pos (shifted_le_comap_mulY hp hY)]
  exact omega_conj _ _ _

section Join

variable (hf : f.Monic) (hg : g.Monic)
  (hfg : IsCoprime (f.map PowerSeries.constantCoeff) (g.map PowerSeries.constantCoeff))
  (hij : i + j = l)

/-- The ideal of the product from ideals of the factors. -/
def joinIdeals (W₁ : Submodule ℂ (Fin (i + 1) × Fin f.natDegree → ℂ))
    (W₂ : Submodule ℂ (Fin (j + 1) × Fin g.natDegree → ℂ)) :
    Submodule ℂ (Fin (l + 1) × Fin (f * g).natDegree → ℂ) :=
  (pairSubspace (W₁.comap (restrictLevel f.natDegree (show i + 1 ≤ l + 1 by omega)))
    (W₂.comap (restrictLevel g.natDegree (show j + 1 ≤ l + 1 by omega)))).map
      (glueEquiv hf hg hfg (l + 1)).toLinearMap

variable {hf hg hfg hij} {W₁ : Submodule ℂ (Fin (i + 1) × Fin f.natDegree → ℂ)}
  {W₂ : Submodule ℂ (Fin (j + 1) × Fin g.natDegree → ℂ)}

/-- Membership is tested on the two restricted parts. -/
theorem mem_joinIdeals_iff (w : Fin (l + 1) × Fin (f * g).natDegree → ℂ) :
    w ∈ joinIdeals hf hg hfg hij W₁ W₂ ↔
      restrictLevel f.natDegree (show i + 1 ≤ l + 1 by omega)
          ((glueEquiv hf hg hfg (l + 1)).symm w ∘ Sum.inl) ∈ W₁ ∧
        restrictLevel g.natDegree (show j + 1 ≤ l + 1 by omega)
          ((glueEquiv hf hg hfg (l + 1)).symm w ∘ Sum.inr) ∈ W₂ := by
  rw [joinIdeals, Submodule.mem_map_equiv]
  rfl

/-- Splitting commutes with `x`. -/
theorem glueEquiv_symm_mulX (w : Fin (l + 1) × Fin (f * g).natDegree → ℂ) :
    (glueEquiv hf hg hfg (l + 1)).symm (mulX (l + 1) (f * g).natDegree w) =
      Sum.elim (mulX (l + 1) f.natDegree ((glueEquiv hf hg hfg (l + 1)).symm w ∘ Sum.inl))
        (mulX (l + 1) g.natDegree ((glueEquiv hf hg hfg (l + 1)).symm w ∘ Sum.inr)) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  conv_lhs => rw [← (glueEquiv hf hg hfg (l + 1)).apply_symm_apply w]
  exact mulX_glue hf hg _

/-- Splitting commutes with `y`. -/
theorem glueEquiv_symm_mulY (w : Fin (l + 1) × Fin (f * g).natDegree → ℂ) :
    (glueEquiv hf hg hfg (l + 1)).symm (mulY (f * g) (l + 1) (f * g).natDegree w) =
      Sum.elim (mulY f (l + 1) f.natDegree ((glueEquiv hf hg hfg (l + 1)).symm w ∘ Sum.inl))
        (mulY g (l + 1) g.natDegree ((glueEquiv hf hg hfg (l + 1)).symm w ∘ Sum.inr)) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  conv_lhs => rw [← (glueEquiv hf hg hfg (l + 1)).apply_symm_apply w]
  exact mulY_glue hf hg _

/-- The colengths of the parts add up. -/
theorem finrank_joinIdeals :
    finrank ℂ (joinIdeals hf hg hfg hij W₁ W₂) + (i + 1) * f.natDegree + (j + 1) * g.natDegree =
      finrank ℂ W₁ + finrank ℂ W₂ + (l + 1) * (f * g).natDegree := by
  have h₁ := finrank_comap_restrictLevel (show i + 1 ≤ l + 1 by omega) W₁
  have h₂ := finrank_comap_restrictLevel (show j + 1 ≤ l + 1 by omega) W₂
  rw [joinIdeals, LinearEquiv.finrank_map_eq, finrank_pairSubspace, hf.natDegree_mul hg,
    Nat.mul_add]
  omega

/-- A pair of ideals gives an ideal of the total colength. -/
theorem joinIdeals_mem (h₁ : W₁ ∈ idealSubspaces f i) (h₂ : W₂ ∈ idealSubspaces g j) :
    joinIdeals hf hg hfg hij W₁ W₂ ∈ idealSubspaces (f * g) l := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
  · rw [Submodule.mem_comap, mem_joinIdeals_iff, glueEquiv_symm_mulX, Sum.elim_comp_inl,
      Sum.elim_comp_inr, restrictLevel_mulX, restrictLevel_mulX]
    exact ⟨h₁.1 ((mem_joinIdeals_iff w).1 hw).1, h₂.1 ((mem_joinIdeals_iff w).1 hw).2⟩
  · rw [Submodule.mem_comap, mem_joinIdeals_iff, glueEquiv_symm_mulY, Sum.elim_comp_inl,
      Sum.elim_comp_inr, restrictLevel_mulY hf, restrictLevel_mulY hg]
    exact ⟨h₁.2.1 ((mem_joinIdeals_iff w).1 hw).1, h₂.2.1 ((mem_joinIdeals_iff w).1 hw).2⟩
  · have h := finrank_joinIdeals (hf := hf) (hg := hg) (hfg := hfg) (hij := hij) (W₁ := W₁)
      (W₂ := W₂)
    have := h₁.2.2
    have := h₂.2.2
    omega

/-- The two parts are determined by their ideal. -/
theorem joinIdeals_injective {W₁' : Submodule ℂ (Fin (i + 1) × Fin f.natDegree → ℂ)}
    {W₂' : Submodule ℂ (Fin (j + 1) × Fin g.natDegree → ℂ)}
    (h : joinIdeals hf hg hfg hij W₁ W₂ = joinIdeals hf hg hfg hij W₁' W₂') :
    W₁ = W₁' ∧ W₂ = W₂' := by
  have h' := fun w => SetLike.ext_iff.1 h w
  simp only [mem_joinIdeals_iff] at h'
  constructor
  · ext v
    obtain ⟨u, rfl⟩ := restrictLevel_surjective (show i + 1 ≤ l + 1 by omega) v
    have := h' (glueEquiv hf hg hfg (l + 1) (Sum.elim u 0))
    simpa using this
  · ext v
    obtain ⟨u, rfl⟩ := restrictLevel_surjective (show j + 1 ≤ l + 1 by omega) v
    have := h' (glueEquiv hf hg hfg (l + 1) (Sum.elim 0 u))
    simpa using this

variable (hf hg hfg) in
/-- Every ideal of the product is a pair. -/
theorem exists_joinIdeals_eq {W : Submodule ℂ (Fin (l + 1) × Fin (f * g).natDegree → ℂ)}
    (hW : W ∈ idealSubspaces (f * g) l) :
    ∃ (i j : ℕ) (hij : i + j = l), ∃ W₁ ∈ idealSubspaces f i, ∃ W₂ ∈ idealSubspaces g j,
      joinIdeals hf hg hfg hij W₁ W₂ = W := by
  set E := glueEquiv hf hg hfg (l + 1)
  set A₁ := (W.comap (glue f g (l + 1))).map (LinearMap.funLeft ℂ ℂ Sum.inl)
  set A₂ := (W.comap (glue f g (l + 1))).map (LinearMap.funLeft ℂ ℂ Sum.inr)
  have hsplit : W.comap (glue f g (l + 1)) = pairSubspace A₁ A₂ :=
    comap_glue_eq_pairSubspace hf hg hfg hW.1 hW.2.1
  have hEW : (pairSubspace A₁ A₂).map E.toLinearMap = W := by
    rw [← hsplit]
    exact Submodule.map_comap_eq_of_surjective (glue_bijective hf hg hfg).2 W
  have hX₁ : A₁ ≤ A₁.comap (mulX (l + 1) f.natDegree) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨Sum.elim (mulX (l + 1) f.natDegree (s ∘ Sum.inl))
      (mulX (l + 1) g.natDegree (s ∘ Sum.inr)), ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← mulX_glue hf hg]
    exact hW.1 hs
  have hX₂ : A₂ ≤ A₂.comap (mulX (l + 1) g.natDegree) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨Sum.elim (mulX (l + 1) f.natDegree (s ∘ Sum.inl))
      (mulX (l + 1) g.natDegree (s ∘ Sum.inr)), ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← mulX_glue hf hg]
    exact hW.1 hs
  have hY₁ : A₁ ≤ A₁.comap (mulY f (l + 1) f.natDegree) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨Sum.elim (mulY f (l + 1) f.natDegree (s ∘ Sum.inl))
      (mulY g (l + 1) g.natDegree (s ∘ Sum.inr)), ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← mulY_glue hf hg]
    exact hW.2.1 hs
  have hY₂ : A₂ ≤ A₂.comap (mulY g (l + 1) g.natDegree) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨Sum.elim (mulY f (l + 1) f.natDegree (s ∘ Sum.inl))
      (mulY g (l + 1) g.natDegree (s ∘ Sum.inr)), ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← mulY_glue hf hg]
    exact hW.2.1 hs
  have hcard : ∀ {n : ℕ} (A : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)),
      finrank ℂ A ≤ (l + 1) * n := fun {n} A => by
    refine A.finrank_le.trans_eq ?_
    rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hsum : finrank ℂ A₁ + finrank ℂ A₂ + l = (l + 1) * f.natDegree + (l + 1) * g.natDegree := by
    have h := hW.2.2
    rw [← hEW, LinearEquiv.finrank_map_eq, finrank_pairSubspace, hf.natDegree_mul hg,
      Nat.mul_add] at h
    exact h
  have := hcard A₁
  have := hcard A₂
  obtain ⟨i, hi⟩ : ∃ i, finrank ℂ A₁ + i = (l + 1) * f.natDegree :=
    ⟨(l + 1) * f.natDegree - finrank ℂ A₁, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, finrank ℂ A₂ + j = (l + 1) * g.natDegree :=
    ⟨(l + 1) * g.natDegree - finrank ℂ A₂, by omega⟩
  have hij : i + j = l := by omega
  have part : ∀ {p : Polynomial (PowerSeries ℂ)} (_ : p.Monic) {k : ℕ} (hk : k + 1 ≤ l + 1)
      (A : Submodule ℂ (Fin (l + 1) × Fin p.natDegree → ℂ)),
      A ≤ A.comap (mulX (l + 1) p.natDegree) → A ≤ A.comap (mulY p (l + 1) p.natDegree) →
      finrank ℂ A + k = (l + 1) * p.natDegree →
      A.map (restrictLevel p.natDegree hk) ∈ idealSubspaces p k ∧
        (A.map (restrictLevel p.natDegree hk)).comap (restrictLevel p.natDegree hk) = A := by
    intro p hp k hk A hX hY hA
    have hcomap : (A.map (restrictLevel p.natDegree hk)).comap (restrictLevel p.natDegree hk) = A :=
      Submodule.comap_map_eq_self (ker_restrictLevel_le hp hk hX hY hA (by omega))
    refine ⟨⟨?_, ?_, ?_⟩, hcomap⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hX hv, restrictLevel_mulX hk v⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hY hv, restrictLevel_mulY hp hk v⟩
    · have h := finrank_comap_restrictLevel hk (A.map (restrictLevel p.natDegree hk))
      rw [hcomap] at h
      omega
  obtain ⟨hm₁, hc₁⟩ := part hf (show i + 1 ≤ l + 1 by omega) A₁ hX₁ hY₁ hi
  obtain ⟨hm₂, hc₂⟩ := part hg (show j + 1 ≤ l + 1 by omega) A₂ hX₂ hY₂ hj
  refine ⟨i, j, hij, _, hm₁, _, hm₂, ?_⟩
  rw [joinIdeals, hc₁, hc₂, hEW]

/-- An ideal of the product maps onto the product of the two ideals modulo `x`, with kernel its
multiples of `x`. -/
theorem exists_proj_joinIdeals (h₁ : W₁ ∈ idealSubspaces f i) (h₂ : W₂ ∈ idealSubspaces g j) :
    ∃ π : joinIdeals hf hg hfg hij W₁ W₂ →ₗ[ℂ]
        (W₁ ⧸ shifted (i + 1) f.natDegree W₁) × (W₂ ⧸ shifted (j + 1) g.natDegree W₂),
      Function.Surjective π ∧
      LinearMap.ker π = shifted (l + 1) (f * g).natDegree (joinIdeals hf hg hfg hij W₁ W₂) ∧
      ∀ w, ∃ (v₁ : W₁) (v₂ : W₂), π w = (Submodule.Quotient.mk v₁, Submodule.Quotient.mk v₂) ∧
        (v₁ : Fin (i + 1) × Fin f.natDegree → ℂ) =
          restrictLevel f.natDegree (show i + 1 ≤ l + 1 by omega)
            ((glueEquiv hf hg hfg (l + 1)).symm (w : _ → ℂ) ∘ Sum.inl) ∧
        (v₂ : Fin (j + 1) × Fin g.natDegree → ℂ) =
          restrictLevel g.natDegree (show j + 1 ≤ l + 1 by omega)
            ((glueEquiv hf hg hfg (l + 1)).symm (w : _ → ℂ) ∘ Sum.inr) := by
  set W := joinIdeals hf hg hfg hij W₁ W₂
  set E := glueEquiv hf hg hfg (l + 1)
  set r₁ := restrictLevel f.natDegree (show i + 1 ≤ l + 1 by omega)
  set r₂ := restrictLevel g.natDegree (show j + 1 ≤ l + 1 by omega)
  -- the ideal modulo `x` as a product
  let P₁ : W →ₗ[ℂ] W₁ :=
    (r₁ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl ∘ₗ E.symm.toLinearMap ∘ₗ W.subtype).codRestrict W₁
      fun w => ((mem_joinIdeals_iff _).1 w.2).1
  let P₂ : W →ₗ[ℂ] W₂ :=
    (r₂ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr ∘ₗ E.symm.toLinearMap ∘ₗ W.subtype).codRestrict W₂
      fun w => ((mem_joinIdeals_iff _).1 w.2).2
  let π := ((shifted (i + 1) f.natDegree W₁).mkQ ∘ₗ P₁).prod
    ((shifted (j + 1) g.natDegree W₂).mkQ ∘ₗ P₂)
  have hP₁ : ∀ w : W, (P₁ w : Fin (i + 1) × Fin f.natDegree → ℂ) = r₁ (E.symm w ∘ Sum.inl) :=
    fun w => rfl
  have hP₂ : ∀ w : W, (P₂ w : Fin (j + 1) × Fin g.natDegree → ℂ) = r₂ (E.symm w ∘ Sum.inr) :=
    fun w => rfl
  have hsurj : Function.Surjective π := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨w₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    obtain ⟨u₁, hu₁⟩ := restrictLevel_surjective (show i + 1 ≤ l + 1 by omega) w₁.1
    obtain ⟨u₂, hu₂⟩ := restrictLevel_surjective (show j + 1 ≤ l + 1 by omega) w₂.1
    have hmem : E (Sum.elim u₁ u₂) ∈ W := (mem_joinIdeals_iff _).2
      (by simp [E, hu₁, hu₂])
    refine ⟨⟨_, hmem⟩, Prod.ext ?_ ?_⟩
    · exact congrArg Submodule.Quotient.mk (Subtype.ext (by rw [hP₁]; simp [r₁, hu₁]))
    · exact congrArg Submodule.Quotient.mk (Subtype.ext (by rw [hP₂]; simp [r₂, hu₂]))
  have hπ : ∀ w : W, π w = (Submodule.Quotient.mk (P₁ w), Submodule.Quotient.mk (P₂ w)) :=
    fun w => rfl
  have hker : LinearMap.ker π = shifted (l + 1) (f * g).natDegree W := by
    ext w
    rw [LinearMap.mem_ker, hπ, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    change (P₁ w : Fin (i + 1) × Fin f.natDegree → ℂ) ∈ W₁.map (mulX (i + 1) f.natDegree) ∧
      (P₂ w : Fin (j + 1) × Fin g.natDegree → ℂ) ∈ W₂.map (mulX (j + 1) g.natDegree) ↔
      (w : Fin (l + 1) × Fin (f * g).natDegree → ℂ) ∈ W.map (mulX (l + 1) (f * g).natDegree)
    rw [hP₁, hP₂]
    constructor
    · rintro ⟨hw₁, hw₂⟩
      obtain ⟨z₁, hz₁, e₁⟩ :=
        exists_mulX_eq_of_restrictLevel_mem (show i + 1 ≤ l + 1 by omega) h₁ hw₁
      obtain ⟨z₂, hz₂, e₂⟩ :=
        exists_mulX_eq_of_restrictLevel_mem (show j + 1 ≤ l + 1 by omega) h₂ hw₂
      refine ⟨E (Sum.elim z₁ z₂), (mem_joinIdeals_iff _).2 (by simpa [E] using ⟨hz₁, hz₂⟩), ?_⟩
      refine E.symm.injective ?_
      rw [glueEquiv_symm_mulX, E.symm_apply_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, e₁, e₂,
        Sum.elim_comp_inl_inr]
    · rintro ⟨u, hu, hux⟩
      obtain ⟨hu₁, hu₂⟩ := (mem_joinIdeals_iff _).1 hu
      rw [← hux, glueEquiv_symm_mulX, Sum.elim_comp_inl, Sum.elim_comp_inr]
      simp only [r₁, r₂, restrictLevel_mulX]
      exact ⟨Submodule.mem_map_of_mem hu₁, Submodule.mem_map_of_mem hu₂⟩
  exact ⟨π, hsurj, hker, fun w => ⟨P₁ w, P₂ w, hπ w, hP₁ w, hP₂ w⟩⟩

/-- The value on a pair of ideals is the product of the values. -/
theorem idealValue_joinIdeals (h₁ : W₁ ∈ idealSubspaces f i) (h₂ : W₂ ∈ idealSubspaces g j) :
    idealValue (fun _ a η => omega a η) (f * g) (l + 1) (joinIdeals hf hg hfg hij W₁ W₂) =
      idealValue (fun _ a η => omega a η) f (i + 1) W₁ *
        idealValue (fun _ a η => omega a η) g (j + 1) W₂ := by
  obtain ⟨π, hsurj, hker, hπ⟩ :=
    exists_proj_joinIdeals (hf := hf) (hg := hg) (hfg := hfg) (hij := hij) h₁ h₂
  have hW := joinIdeals_mem (hf := hf) (hg := hg) (hfg := hfg) (hij := hij) h₁ h₂
  set Q₁ := Submodule.mapQ _ _ ((mulY f (i + 1) f.natDegree).restrict h₁.2.1)
    (shifted_le_comap_mulY hf h₁.2.1)
  set Q₂ := Submodule.mapQ _ _ ((mulY g (j + 1) g.natDegree).restrict h₂.2.1)
    (shifted_le_comap_mulY hg h₂.2.1)
  set θ₁ := (shifted (i + 1) f.natDegree W₁).liftQ
    ((topCoeff (i + 1) f.natDegree).comp W₁.subtype) (shifted_le_ker_topCoeff W₁)
  set θ₂ := (shifted (j + 1) g.natDegree W₂).liftQ
    ((topCoeff (j + 1) g.natDegree).comp W₂.subtype) (shifted_le_ker_topCoeff W₂)
  have hcop : IsCoprime (LinearMap.charpoly Q₁) (LinearMap.charpoly Q₂) := by
    rw [charpoly_mapQ_mulY hf h₁, charpoly_mapQ_mulY hg h₂]
    exact hfg
  have hφ : ∀ d (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) (a : End ℂ (Fin d → ℂ))
      (η : Dual ℂ (Fin d → ℂ)),
      omega (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) = omega a η :=
    fun d e a η => omega_conj e a η
  have hθ₁ : ∀ v : W₁, θ₁ (Submodule.Quotient.mk v) =
      topCoeff (i + 1) f.natDegree (v : Fin (i + 1) × Fin f.natDegree → ℂ) := fun v => rfl
  have hθ₂ : ∀ v : W₂, θ₂ (Submodule.Quotient.mk v) =
      topCoeff (j + 1) g.natDegree (v : Fin (j + 1) × Fin g.natDegree → ℂ) := fun v => rfl
  have hval : idealValue (fun _ a η => omega a η) (f * g) (l + 1)
      (joinIdeals hf hg hfg hij W₁ W₂) = omega (LinearMap.prodMap Q₁ Q₂) (θ₁.coprod θ₂) := by
    rw [idealValue_eq (hf.mul hg) hφ hW.2.1 π hsurj hker (LinearMap.prodMap Q₁ Q₂) (θ₁.coprod θ₂)
      (fun w => ?_) (fun w => ?_) (Module.finBasis ℂ _).equivFun, omega_conj]
    · obtain ⟨v₁, v₂, hw, e₁, e₂⟩ := hπ w
      obtain ⟨u₁, u₂, hu, d₁, d₂⟩ := hπ ⟨_, hW.2.1 w.2⟩
      rw [glueEquiv_symm_mulY, Sum.elim_comp_inl, restrictLevel_mulY hf, ← e₁] at d₁
      rw [glueEquiv_symm_mulY, Sum.elim_comp_inr, restrictLevel_mulY hg, ← e₂] at d₂
      rw [hu, hw, LinearMap.prodMap_apply]
      exact Prod.ext
        ((congrArg Submodule.Quotient.mk (Subtype.ext d₁)).trans
          (Submodule.mapQ_apply _ _ _ v₁).symm)
        ((congrArg Submodule.Quotient.mk (Subtype.ext d₂)).trans
          (Submodule.mapQ_apply _ _ _ v₂).symm)
    · obtain ⟨v₁, v₂, hw, e₁, e₂⟩ := hπ w
      rw [hw, LinearMap.coprod_apply, hθ₁, hθ₂, e₁, e₂,
        topCoeff_restrictLevel _ (Nat.succ_pos i), topCoeff_restrictLevel _ (Nat.succ_pos j),
        ← topCoeff_glue hf hg]
      exact congrArg _ ((glueEquiv hf hg hfg (l + 1)).apply_symm_apply _)
  rw [hval, omega_prodMap Q₁ Q₂ θ₁ θ₂ hcop, idealValue_omega_eq hf h₁.2.1,
    idealValue_omega_eq hg h₂.2.1]

variable (hf hg hfg hij) in
/-- Pairs from two constructible sets form a constructible set of Euler characteristic the
product. -/
theorem isConstructible_and_chi_joinIdeals
    {P : Set (Submodule ℂ (Fin (i + 1) × Fin f.natDegree → ℂ))}
    {Q : Set (Submodule ℂ (Fin (j + 1) × Fin g.natDegree → ℂ))}
    (hP : IsConstructible (subspaceCoord '' P)) (hQ : IsConstructible (subspaceCoord '' Q)) :
    IsConstructible (subspaceCoord '' image2 (joinIdeals hf hg hfg hij) P Q) ∧
      subspaceChi (image2 (joinIdeals hf hg hfg hij) P Q) = subspaceChi P * subspaceChi Q := by
  have hρ : ∀ {k n : ℕ} (hk : k + 1 ≤ l + 1),
      Function.Injective (Prod.map (Fin.castLE hk) (id : Fin n → Fin n)) :=
    fun hk => (Fin.castLE_injective hk).prodMap Function.injective_id
  set P' := (fun W => W.comap (restrictLevel f.natDegree (show i + 1 ≤ l + 1 by omega))) '' P
  set Q' := (fun W => W.comap (restrictLevel g.natDegree (show j + 1 ≤ l + 1 by omega))) '' Q
  have hP' : IsConstructible (subspaceCoord '' P') :=
    isConstructible_image_comap_funLeft (hρ _) hP
  have hQ' : IsConstructible (subspaceCoord '' Q') :=
    isConstructible_image_comap_funLeft (hρ _) hQ
  have hg' : ∀ a b, ∃ φ, IsRationalOn φ (subspaceCoord '' P') ∧ ∀ W ∈ P', φ (subspaceCoord W) =
      LinearMap.toMatrix' (LinearEquiv.refl ℂ (Fin (l + 1) × Fin g.natDegree → ℂ)).toLinearMap
        a b :=
    fun a b => ⟨_, IsRationalOn.const _ _, fun W _ => rfl⟩
  obtain ⟨hB, hBchi⟩ :=
    isConstructible_and_chi_bundle hP' hQ' (fun _ => LinearEquiv.refl ℂ _) hg'
  set B := {R | ∃ W ∈ P', ∃ U ∈ Q', R = pairSubspace W
    (U.map (LinearEquiv.refl ℂ (Fin (l + 1) × Fin g.natDegree → ℂ)).toLinearMap)}
  have himage : image2 (joinIdeals hf hg hfg hij) P Q =
      (fun W => W.map (glueEquiv hf hg hfg (l + 1)).toLinearMap) '' B := by
    ext W
    simp only [B, P', Q', mem_image2, mem_image, mem_ofPred_eq, LinearEquiv.refl_toLinearMap,
      Submodule.map_id]
    constructor
    · rintro ⟨W₁, h₁, W₂, h₂, rfl⟩
      exact ⟨_, ⟨_, ⟨W₁, h₁, rfl⟩, _, ⟨W₂, h₂, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨W₁, h₁, rfl⟩, _, ⟨W₂, h₂, rfl⟩, rfl⟩, rfl⟩
      exact ⟨W₁, h₁, W₂, h₂, rfl⟩
  rw [himage]
  refine ⟨isConstructible_image_linearEquiv _ hB, ?_⟩
  rw [subspaceChi_image_linearEquiv _ hB, subspaceChi, hBchi]
  exact congrArg₂ (· * ·) (subspaceChi_image_comap_funLeft (hρ _) hP)
    (subspaceChi_image_comap_funLeft (hρ _) hQ)

end Join

/-- **The series of a product of coprime factors** is the product of the series. -/
theorem symSeries_mul (f g : Polynomial (PowerSeries ℂ)) (hf : f.Monic) (hg : g.Monic)
    (h : IsCoprime (f.map PowerSeries.constantCoeff) (g.map PowerSeries.constantCoeff)) :
    symSeries (f * g) = symSeries f * symSeries g := by
  have hval : ∀ {p : Polynomial (PowerSeries ℂ)} (_ : p.Monic) (k : ℕ), ∃ (N : ℕ)
      (P : Fin N → Set (Submodule ℂ (Fin (k + 1) × Fin p.natDegree → ℂ)))
      (v : Fin N → MvPolynomial ℕ ℤ), idealSubspaces p k = ⋃ a, P a ∧
        (Pairwise fun a b => Disjoint (P a) (P b)) ∧
        (∀ a, IsConstructible (subspaceCoord '' P a)) ∧
        ∀ a, ∀ W ∈ P a, idealValue (fun _ a η => omega a η) p (k + 1) W = v a := by
    intro p hp k
    obtain ⟨N, P, a, η, G, φ, hS, hd, hP, -, -, hframe⟩ := exists_orbitPieces p hp k
    exact ⟨N, P, fun b => omega (a b) (η b), hS, hd, hP, fun b W hW =>
      (hframe b W hW).idealValue_eq hp (hS ▸ mem_iUnion_of_mem b hW)
        fun d e a η => omega_conj e a η⟩
  choose N₁ P₁ v₁ hS₁ hd₁ hP₁ hv₁ using fun k => hval hf k
  choose N₂ P₂ v₂ hS₂ hd₂ hP₂ hv₂ using fun k => hval hg k
  ext1 l
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (symSeries f) * PowerSeries.coeff b (symSeries g)) l,
    ← Fin.sum_univ_eq_sum_range (fun a => PowerSeries.coeff a (symSeries f) *
      PowerSeries.coeff (l - a) (symSeries g)) (l + 1)]
  simp only [symSeries, orbitSeries, PowerSeries.coeff_mk]
  let T := (a : Fin (l + 1)) × Fin (N₁ a) × Fin (N₂ (l - a))
  have hle : ∀ a : Fin (l + 1), (a : ℕ) + (l - a) = l := fun a =>
    Nat.add_sub_cancel' (Nat.lt_succ_iff.1 a.isLt)
  let R : T → Set (Submodule ℂ (Fin (l + 1) × Fin (f * g).natDegree → ℂ)) := fun t =>
    image2 (joinIdeals hf hg h (hle t.1)) (P₁ t.1 t.2.1) (P₂ (l - t.1) t.2.2)
  let e := (Fintype.equivFin T).symm
  rw [subspaceSum_eq_sum (fun k => R (e k)) (fun k => v₁ (e k).1 (e k).2.1 * v₂ _ (e k).2.2)
    (fun k => (isConstructible_and_chi_joinIdeals hf hg h _ (hP₁ _ _) (hP₂ _ _)).1) ?_ ?_ ?_]
  · rw [Equiv.sum_comp e (fun t => subspaceChi (R t) • (v₁ t.1 t.2.1 * v₂ _ t.2.2))]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [subspaceSum_eq_sum (P₁ a) (v₁ a) (hP₁ a) (hd₁ a) (hS₁ a) (hv₁ a),
      subspaceSum_eq_sum (P₂ _) (v₂ _) (hP₂ _) (hd₂ _) (hS₂ _) (hv₂ _), Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [(isConstructible_and_chi_joinIdeals hf hg h _ (hP₁ _ _) (hP₂ _ _)).2, smul_mul_smul_comm]
  · intro k k' hk
    refine disjoint_left.2 ?_
    rintro W ⟨W₁, h₁, W₂, h₂, rfl⟩ ⟨W₁', h₁', W₂', h₂', he⟩
    have hne : e k ≠ e k' := fun h => hk (e.injective h)
    revert hne he h₁ h₂ h₁' h₂' W₁ W₂ W₁' W₂'
    generalize e k = t
    generalize e k' = t'
    obtain ⟨a, b₁, b₂⟩ := t
    obtain ⟨a', b₁', b₂'⟩ := t'
    intro W₁ h₁ W₂ h₂ W₁' h₁' W₂' h₂' he hne
    have hm₁ := hS₁ a ▸ mem_iUnion_of_mem b₁ h₁
    have hm₂ := hS₂ _ ▸ mem_iUnion_of_mem b₂ h₂
    have hm₁' := hS₁ a' ▸ mem_iUnion_of_mem b₁' h₁'
    have hm₂' := hS₂ _ ▸ mem_iUnion_of_mem b₂' h₂'
    -- the colength of the first part is the dimension lost on the first factor
    have hdim : ∀ (c : Fin (l + 1)) (U₁ : Submodule ℂ (Fin ((c : ℕ) + 1) × Fin f.natDegree → ℂ))
        (U₂ : Submodule ℂ (Fin (l - c + 1) × Fin g.natDegree → ℂ)), U₁ ∈ idealSubspaces f c →
        finrank ℂ ((joinIdeals hf hg h (hle c) U₁ U₂).map ((LinearMap.funLeft ℂ ℂ Sum.inl) ∘ₗ
          (glueEquiv hf hg h (l + 1)).symm.toLinearMap)) + c = (l + 1) * f.natDegree := by
      intro c U₁ U₂ hU
      have e : (joinIdeals hf hg h (hle c) U₁ U₂).map ((LinearMap.funLeft ℂ ℂ Sum.inl) ∘ₗ
          (glueEquiv hf hg h (l + 1)).symm.toLinearMap) =
          U₁.comap (restrictLevel f.natDegree (show (c : ℕ) + 1 ≤ l + 1 by omega)) := by
        ext v
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ((mem_joinIdeals_iff w).1 hw).1
        · intro hv
          refine ⟨glueEquiv hf hg h (l + 1) (Sum.elim v 0), (mem_joinIdeals_iff _).2 ?_, ?_⟩
          · simpa using hv
          · simp [LinearMap.funLeft, Sum.elim_comp_inl]
      have := finrank_comap_restrictLevel (show (c : ℕ) + 1 ≤ l + 1 by omega) U₁
      have := hU.2.2
      rw [e]
      omega
    have ha : a = a' := by
      have e₁ := hdim a W₁ W₂ hm₁
      have e₂ := hdim a' W₁' W₂' hm₁'
      rw [he] at e₂
      exact Fin.ext (by omega)
    subst ha
    obtain ⟨rfl, rfl⟩ := joinIdeals_injective he
    obtain rfl : b₁ = b₁' := by_contra fun hb => disjoint_left.1 (hd₁ _ hb) h₁ h₁'
    obtain rfl : b₂ = b₂' := by_contra fun hb => disjoint_left.1 (hd₂ _ hb) h₂ h₂'
    exact hne rfl
  · refine subset_antisymm (fun W hW => ?_) (iUnion_subset fun k => ?_)
    · obtain ⟨i, j, hij, W₁, h₁, W₂, h₂, rfl⟩ := exists_joinIdeals_eq hf hg h hW
      obtain rfl : j = l - i := by omega
      obtain ⟨b₁, hb₁⟩ := mem_iUnion.1 (hS₁ i ▸ h₁)
      obtain ⟨b₂, hb₂⟩ := mem_iUnion.1 (hS₂ (l - i) ▸ h₂)
      refine mem_iUnion.2 ⟨e.symm ⟨⟨i, by omega⟩, b₁, b₂⟩, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact mem_image2_of_mem hb₁ hb₂
    · rintro W ⟨W₁, h₁, W₂, h₂, rfl⟩
      exact joinIdeals_mem (hS₁ _ ▸ mem_iUnion_of_mem _ h₁) (hS₂ _ ▸ mem_iUnion_of_mem _ h₂)
  · rintro k W ⟨W₁, h₁, W₂, h₂, rfl⟩
    rw [idealValue_joinIdeals (hS₁ _ ▸ mem_iUnion_of_mem _ h₁) (hS₂ _ ▸ mem_iUnion_of_mem _ h₂),
      hv₁ _ _ W₁ h₁, hv₂ _ _ W₂ h₂]

end SkeinStructure.PlaneCurve

end
