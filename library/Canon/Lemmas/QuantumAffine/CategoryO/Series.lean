import Canon.Lemmas.QuantumAffine.CategoryO.Simple
import Canon.QuantumGroup.QuantumAffineBorelClasses

/-!
# Multiplicities in series of submodules

The largest number of steps of a chain of submodules with quotient `L(Ψ)` is additive in short
exact sequences.  It is the multiplicity `compositionMultiplicity` of an object of the category of
modules; it is taken here for modules in any universe, so that submodules and quotients need no
repackaging.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.seriesMultiplicity_add`: additivity.
* `QuantumGroup.QuantumAffine.CategoryO.seriesMultiplicity_of_simple`: the value on `L(Φ)`.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {U V W : Type*} [AddCommGroup U] [Module ℂ U] [Module (borel C q) U]
  [IsScalarTower ℂ (borel C q) U] [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W] [Module (borel C q) W]
  [IsScalarTower ℂ (borel C q) W]

/-- Being `L(Ψ)` depends on the isomorphism class only. -/
theorem isSimpleOfLWeight_of_linearEquiv {Ψ : I → PowerSeries ℂ}
    (h : Borel.IsSimpleOfLWeight C q U Ψ) (e : U ≃ₗ[borel C q] V) :
    Borel.IsSimpleOfLWeight C q V Ψ := by
  obtain ⟨hs, hc, v, hgen, he, hphi⟩ := h
  refine ⟨IsSimpleModule.congr e.symm, hc, e v, ?_, fun i => ?_, fun i m => ?_⟩
  · rw [eq_top_iff]
    intro w _
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hgen.symm ▸ Submodule.mem_top :
      e.symm w ∈ Submodule.span (borel C q) {v})
    exact Submodule.mem_span_singleton.2 ⟨b, by rw [← map_smul, hb, e.apply_symm_apply]⟩
  · rw [← map_smul, he i, map_zero]
  · obtain ⟨h, hv⟩ := hphi i m
    exact ⟨h, by rw [← map_smul, hv]; exact LinearMap.map_smul_of_tower e.toLinearMap _ v⟩

variable (C q) in
/-- The indicator of a step with quotient `L(Ψ)`. -/
noncomputable def stepLabel (Ψ : I → PowerSeries ℂ) (A B : Submodule (borel C q) V) : ℕ :=
  if Borel.IsSimpleOfLWeight C q (↥B ⧸ A.submoduleOf B) Ψ then 1 else 0

variable (C q) in
/-- The largest number of steps with quotient `L(Ψ)` in a chain of submodules. -/
noncomputable def seriesMultiplicity (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (Ψ : I → PowerSeries ℂ) : ℕ∞ :=
  ⨆ s : LTSeries (Submodule (borel C q) V),
    ({r : Fin s.length | Borel.IsSimpleOfLWeight C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard : ℕ∞)

open scoped ModuleCat in
/-- It is the composition multiplicity of an object. -/
theorem compositionMultiplicity_eq (M : ModuleCat.{0} (borel C q)) (Ψ : I → PowerSeries ℂ) :
    Borel.compositionMultiplicity C q M Ψ = seriesMultiplicity C q M Ψ :=
  rfl

/-- The number of labelled steps of a chain. -/
theorem ncard_eq_sum (Ψ : I → PowerSeries ℂ) (s : LTSeries (Submodule (borel C q) V)) :
    {r : Fin s.length | Borel.IsSimpleOfLWeight C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard =
      ∑ r : Fin s.length, stepLabel C q Ψ (s r.castSucc) (s r.succ) := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  simp only [stepLabel]
  rw [Finset.sum_boole, Nat.cast_id]

/-- A labelled step is strict. -/
theorem stepLabel_self (Ψ : I → PowerSeries ℂ) (A : Submodule (borel C q) V) :
    stepLabel C q Ψ A A = 0 := by
  refine if_neg fun h => ?_
  have : Nontrivial (↥A ⧸ A.submoduleOf A) := @IsSimpleModule.nontrivial _ _ _ _ _ h.1
  exact (Submodule.Quotient.nontrivial_iff.1 this) (Submodule.submoduleOf_self A)

/-- A monotone sequence gives a chain with as many labelled steps. -/
theorem exists_series_of_monotone (Ψ : I → PowerSeries ℂ) (f : ℕ → Submodule (borel C q) V)
    (hf : Monotone f) (n : ℕ) :
    ∃ s : LTSeries (Submodule (borel C q) V), s.last = f n ∧
      ∑ r ∈ Finset.range n, stepLabel C q Ψ (f r) (f (r + 1)) =
        ∑ r : Fin s.length, stepLabel C q Ψ (s r.castSucc) (s r.succ) := by
  induction n with
  | zero => exact ⟨RelSeries.singleton _ (f 0), rfl, (Fin.sum_univ_zero _).symm⟩
  | succ n ih =>
    obtain ⟨s, hlast, hsum⟩ := ih
    rcases (hf n.le_succ).eq_or_lt with h | h
    · exact ⟨s, hlast.trans h, by rw [Finset.sum_range_succ, ← h, stepLabel_self, add_zero, hsum]⟩
    · refine ⟨s.snoc (f (n + 1)) (hlast.symm ▸ h), RelSeries.last_snoc _ _ _, ?_⟩
      have e1 : ∀ r : Fin (s.length + 1),
          (s.snoc (f (n + 1)) (hlast.symm ▸ h)) r.castSucc = s r :=
        fun r => RelSeries.snoc_castSucc _ _ _ r
      rw [Finset.sum_range_succ, hsum]
      refine Eq.trans ?_ (Fin.sum_univ_castSucc (fun r : Fin (s.length + 1) =>
        stepLabel C q Ψ ((s.snoc (f (n + 1)) (hlast.symm ▸ h)) r.castSucc)
          ((s.snoc (f (n + 1)) (hlast.symm ▸ h)) r.succ))).symm
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.succ_castSucc, e1, e1]
      · rw [Fin.succ_last, e1]
        congr 1
        · exact hlast.symm
        · exact (RelSeries.last_snoc s (f (n + 1)) (hlast.symm ▸ h)).symm

/-- A monotone sequence bounds the multiplicity from below. -/
theorem sum_stepLabel_le (Ψ : I → PowerSeries ℂ) (f : ℕ → Submodule (borel C q) V) (hf : Monotone f)
    (n : ℕ) : ((∑ r ∈ Finset.range n, stepLabel C q Ψ (f r) (f (r + 1)) : ℕ) : ℕ∞) ≤
      seriesMultiplicity C q V Ψ := by
  obtain ⟨s, -, hs⟩ := exists_series_of_monotone Ψ f hf n
  rw [hs, ← ncard_eq_sum]
  exact le_iSup (fun s : LTSeries (Submodule (borel C q) V) =>
    ({r : Fin s.length | Borel.IsSimpleOfLWeight C q
      (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard : ℕ∞)) s

/-- A chain as a monotone sequence. -/
theorem exists_monotone_of_series (Ψ : I → PowerSeries ℂ)
    (s : LTSeries (Submodule (borel C q) V)) :
    ∃ f : ℕ → Submodule (borel C q) V, Monotone f ∧
      ∑ r ∈ Finset.range s.length, stepLabel C q Ψ (f r) (f (r + 1)) =
        {r : Fin s.length | Borel.IsSimpleOfLWeight C q
          (↥(s r.succ) ⧸ (s r.castSucc).submoduleOf (s r.succ)) Ψ}.ncard := by
  refine ⟨fun r => s ⟨min r s.length, by omega⟩,
    fun a b h => s.monotone (Fin.mk_le_mk.2 (min_le_min_right _ h)), ?_⟩
  rw [ncard_eq_sum, ← Fin.sum_univ_eq_sum_range (fun r => stepLabel C q Ψ
    (s ⟨min r s.length, by omega⟩) (s ⟨min (r + 1) s.length, by omega⟩))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := r.2
  congr 2 <;> exact Fin.ext (by simp)

/-- **A map carries a step isomorphically.** -/
theorem stepLabel_eq_of_map (Ψ : I → PowerSeries ℂ) (g : V →ₗ[borel C q] W)
    {A B : Submodule (borel C q) V} {A' B' : Submodule (borel C q) W}
    (hsurj : B.map g ⊔ A' = B') (hker : B ⊓ A'.comap g = A) :
    stepLabel C q Ψ A B = stepLabel C q Ψ A' B' := by
  have hle : ∀ x ∈ B, g x ∈ B' := fun x hx => hsurj ▸ Submodule.mem_sup_left ⟨x, hx, rfl⟩
  set F : B →ₗ[borel C q] ↥B' ⧸ A'.submoduleOf B' :=
    (A'.submoduleOf B').mkQ ∘ₗ g.restrict hle
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨_, ⟨x, hx, rfl⟩, a, ha, hxa⟩ := Submodule.mem_sup.1 (hsurj.symm ▸ hy : y ∈ B.map g ⊔ A')
    refine ⟨⟨x, hx⟩, (Submodule.Quotient.eq _).2 ?_⟩
    show g x - y ∈ A'
    rw [← hxa, sub_add_cancel_left]
    exact neg_mem ha
  have hkerF : LinearMap.ker F = A.submoduleOf B := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.submoduleOf,
      Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply, Submodule.subtype_apply,
      ← hker]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  have e : (↥B ⧸ A.submoduleOf B) ≃ₗ[borel C q] ↥B' ⧸ A'.submoduleOf B' :=
    (Submodule.quotEquivOfEq _ _ hkerF.symm).trans (F.quotKerEquivOfSurjective hF)
  simp only [stepLabel]
  exact if_congr ⟨fun h => isSimpleOfLWeight_of_linearEquiv h e,
    fun h => isSimpleOfLWeight_of_linearEquiv h e.symm⟩ rfl rfl

/-- A simple step is seen in the kernel or in the image. -/
theorem stepLabel_le_add (Ψ : I → PowerSeries ℂ) (f : U →ₗ[borel C q] V) (g : V →ₗ[borel C q] W)
    (hfg : LinearMap.range f = LinearMap.ker g) {A B : Submodule (borel C q) V} (hAB : A ≤ B) :
    stepLabel C q Ψ A B ≤ stepLabel C q Ψ (A.comap f) (B.comap f) +
      stepLabel C q Ψ (A.map g) (B.map g) := by
  by_cases h : Borel.IsSimpleOfLWeight C q (↥B ⧸ A.submoduleOf B) Ψ
  swap
  · simp [stepLabel, h]
  have hcov : IsCoatom (A.submoduleOf B) := isSimpleModule_iff_isCoatom.1 h.1
  rcases hcov.le_iff.1 (le_sup_left :
      A.submoduleOf B ≤ A.submoduleOf B ⊔ (LinearMap.ker g).submoduleOf B) with htop | heq
  · -- the step is seen in the kernel
    refine le_add_right (le_of_eq (stepLabel_eq_of_map Ψ f ?_ ?_).symm)
    · refine le_antisymm (sup_le (Submodule.map_comap_le f B) hAB) fun x hx => ?_
      obtain ⟨⟨a, ha⟩, haA, ⟨b, hb⟩, hbK, hab⟩ :=
        Submodule.mem_sup.1 (htop.symm ▸ Submodule.mem_top :
          (⟨x, hx⟩ : B) ∈ A.submoduleOf B ⊔ (LinearMap.ker g).submoduleOf B)
      obtain ⟨u, rfl⟩ := (hfg.symm ▸ (show b ∈ LinearMap.ker g from hbK) : b ∈ LinearMap.range f)
      refine Submodule.mem_sup.2 ⟨f u, ⟨u, hb, rfl⟩, a, haA, ?_⟩
      rw [add_comm]
      exact congrArg Subtype.val hab
    · exact inf_eq_right.2 (Submodule.comap_mono hAB)
  · -- the kernel inside the step is small
    refine le_add_left (le_of_eq (stepLabel_eq_of_map Ψ g ?_ ?_))
    · exact sup_eq_left.2 (Submodule.map_mono hAB)
    · refine le_antisymm ?_ (le_inf hAB (Submodule.le_comap_map g A))
      rintro x ⟨hx, y, hy, hxy⟩
      have hk : (⟨x - y, sub_mem hx (hAB hy)⟩ : B) ∈ A.submoduleOf B := by
        rw [← heq]
        refine Submodule.mem_sup_right ?_
        show g (x - y) = 0
        rw [map_sub, hxy, sub_self]
      simpa using add_mem (show x - y ∈ A from hk) hy

/-- **Additivity of the multiplicities.** -/
theorem seriesMultiplicity_add (Ψ : I → PowerSeries ℂ) (f : U →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    seriesMultiplicity C q V Ψ = seriesMultiplicity C q U Ψ + seriesMultiplicity C q W Ψ := by
  refine le_antisymm (iSup_le fun s => ?_) (ENat.iSup_add_iSup_le fun s t => ?_)
  · obtain ⟨F, hF, hsum⟩ := exists_monotone_of_series Ψ s
    rw [← hsum]
    calc ((∑ r ∈ Finset.range s.length, stepLabel C q Ψ (F r) (F (r + 1)) : ℕ) : ℕ∞)
        ≤ ((∑ r ∈ Finset.range s.length, (stepLabel C q Ψ ((F r).comap f) ((F (r + 1)).comap f) +
            stepLabel C q Ψ ((F r).map g) ((F (r + 1)).map g)) : ℕ) : ℕ∞) :=
          Nat.cast_le.2 (Finset.sum_le_sum fun r _ => stepLabel_le_add Ψ f g hfg (hF r.le_succ))
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Nat.cast_add]
          exact add_le_add
            (sum_stepLabel_le Ψ (fun r => (F r).comap f)
              (fun a b h => Submodule.comap_mono (hF h)) _)
            (sum_stepLabel_le Ψ (fun r => (F r).map g) (fun a b h => Submodule.map_mono (hF h)) _)
  · obtain ⟨F, hF, hsum⟩ := exists_monotone_of_series Ψ s
    obtain ⟨G, hG, hsum'⟩ := exists_monotone_of_series Ψ t
    set H : ℕ → Submodule (borel C q) V := fun r =>
      if r ≤ s.length then (F r).map f else (G (r - (s.length + 1))).comap g
    have hH : Monotone H := by
      refine monotone_nat_of_le_succ fun r => ?_
      simp only [H]
      split_ifs with h1 h2
      · exact Submodule.map_mono (hF r.le_succ)
      · exact ((LinearMap.map_le_range).trans hfg.le).trans fun x hx => by
          rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]
          exact zero_mem _
      · omega
      · exact Submodule.comap_mono (hG (by omega))
    rw [← hsum, ← hsum', ← Nat.cast_add]
    refine le_trans (Nat.cast_le.2 ?_) (sum_stepLabel_le Ψ H hH (s.length + 1 + t.length))
    rw [Finset.sum_range_add _ (s.length + 1), Finset.sum_range_succ]
    refine add_le_add (le_add_right (Finset.sum_le_sum fun r hr => le_of_eq ?_))
      (Finset.sum_le_sum fun r _ => le_of_eq ?_)
    · have := Finset.mem_range.1 hr
      simp only [H, if_pos (show r ≤ s.length by omega), if_pos (show r + 1 ≤ s.length by omega)]
      refine stepLabel_eq_of_map Ψ f (sup_eq_left.2 (Submodule.map_mono (hF r.le_succ))) ?_
      rw [Submodule.comap_map_eq_of_injective hf]
      exact inf_eq_right.2 (hF r.le_succ)
    · simp only [H, if_neg (show ¬ s.length + 1 + r ≤ s.length by omega),
        if_neg (show ¬ s.length + 1 + r + 1 ≤ s.length by omega),
        show s.length + 1 + r - (s.length + 1) = r by omega,
        show s.length + 1 + r + 1 - (s.length + 1) = r + 1 by omega]
      refine (stepLabel_eq_of_map Ψ g ?_
          (inf_eq_right.2 (Submodule.comap_mono (hG r.le_succ)))).symm
      rw [Submodule.map_comap_eq_of_surjective hg]
      exact sup_eq_left.2 (hG r.le_succ)

/-- A chain in a simple module has at most one labelled step, the whole module. -/
theorem seriesMultiplicity_of_simple [IsSimpleModule (borel C q) V] (Ψ : I → PowerSeries ℂ) :
    seriesMultiplicity C q V Ψ = if Borel.IsSimpleOfLWeight C q V Ψ then 1 else 0 := by
  have hone : stepLabel C q Ψ (⊥ : Submodule (borel C q) V) ⊤ =
      if Borel.IsSimpleOfLWeight C q V Ψ then 1 else 0 := by
    have e : (↥(⊤ : Submodule (borel C q) V) ⧸ (⊥ : Submodule (borel C q) V).submoduleOf ⊤)
        ≃ₗ[borel C q] V :=
      (Submodule.quotEquivOfEqBot _ (by simp [Submodule.submoduleOf])).trans Submodule.topEquiv
    simp only [stepLabel]
    exact if_congr ⟨fun h => isSimpleOfLWeight_of_linearEquiv h e,
      fun h => isSimpleOfLWeight_of_linearEquiv h e.symm⟩ rfl rfl
  have hstep : ∀ A B : Submodule (borel C q) V, A ≤ B → stepLabel C q Ψ A B =
      if A = ⊥ ∧ B = ⊤ then stepLabel C q Ψ (⊥ : Submodule (borel C q) V) ⊤ else 0 := by
    intro A B hAB
    split_ifs with h
    · rw [h.1, h.2]
    rcases eq_bot_or_eq_top A with rfl | rfl
    · rcases eq_bot_or_eq_top B with rfl | rfl
      · exact stepLabel_self Ψ _
      · exact absurd ⟨rfl, rfl⟩ h
    · rw [top_le_iff.1 hAB, stepLabel_self]
  refine le_antisymm (iSup_le fun s => ?_) ?_
  · obtain ⟨F, hF, hsum⟩ := exists_monotone_of_series Ψ s
    rw [← hsum, Finset.sum_congr rfl fun r _ => hstep _ _ (hF r.le_succ), Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hone]
    have hcard : ((Finset.range s.length).filter fun r => F r = ⊥ ∧ F (r + 1) = ⊤).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨-, ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
      by_contra hne
      have : Nontrivial V := IsSimpleModule.nontrivial (borel C q) V
      rcases lt_or_gt_of_ne hne with h | h
      · exact bot_ne_top (α := Submodule (borel C q) V)
          (le_antisymm bot_le (ha2 ▸ hb1 ▸ hF (show a + 1 ≤ b from h)))
      · exact bot_ne_top (α := Submodule (borel C q) V)
          (le_antisymm bot_le (hb2 ▸ ha1 ▸ hF (show b + 1 ≤ a from h)))
    split_ifs
    · rw [Nat.mul_one]
      exact_mod_cast hcard
    · simp
  · refine le_trans ?_ (sum_stepLabel_le Ψ (fun r => if r = 0 then ⊥ else ⊤) ?_ 1)
    · rw [Finset.sum_range_one]
      simp [hone]
    · intro a b h
      simp only
      split_ifs <;> first | exact le_rfl | exact bot_le | omega

end QuantumGroup.QuantumAffine.CategoryO
