/-
Isometries realised by automorphisms, from transitivity on symplectic pairs.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.Additivity
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Standard
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.StandardStabiliser

/-!
# Isometries from transitivity on pairs

If in every genus up to `g` the stabiliser of the word is transitive on the symplectic pairs of
exponent vectors, then it realises every isometry, and in genus at least two it is transitive on
orthogonal pairs of symplectic pairs.  The part of the stabiliser supported away from the first
handle commutes with the twist about the first handle.

## Main definitions and results

* `StableMappingClass.Torelli.IsPairTransitive`
* `StableMappingClass.Torelli.exists_action_eq`: isometries are realised.
* `StableMappingClass.Torelli.exists_action_four`: transitivity on two orthogonal pairs.
* `StableMappingClass.Torelli.succExt_mul_twist`: commutation with the twist of the first handle.
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Johnson StableMappingClass.Handles

noncomputable section

namespace StableMappingClass.Torelli

variable {g n : ℕ}

/-- The exponent vector of `a i`. -/
abbrev vecA (i : Fin g) : Homology g :=
  Finsupp.single (Sum.inl i) 1

/-- The exponent vector of `b i`. -/
abbrev vecB (i : Fin g) : Homology g :=
  Finsupp.single (Sum.inr i) 1

/-- The stabiliser of the word is transitive on symplectic pairs. -/
def IsPairTransitive (g : ℕ) : Prop :=
  ∀ i : Fin g, ∀ a b : Homology g, form a b = -1 →
    ∃ φ : wordStabilizer g, wordAction g φ (vecA i) = a ∧ wordAction g φ (vecB i) = b

/-- The action preserves the form. -/
theorem form_action (φ : wordStabilizer g) (u v : Homology g) :
    form (wordAction g φ u) (wordAction g φ v) = form u v :=
  Unimodular.homAction_mem_isometries φ.2 u v

/-- The product of the actions. -/
theorem action_mul_apply (φ ψ : wordStabilizer g) (v : Homology g) :
    wordAction g (φ * ψ) v = wordAction g φ (wordAction g ψ v) := by
  rw [map_mul, LinearEquiv.mul_eq_trans]
  rfl

/-- The action of the inverse. -/
theorem action_inv_apply (φ : wordStabilizer g) (v : Homology g) :
    wordAction g φ⁻¹ v = (wordAction g φ).symm v := by
  rw [LinearEquiv.eq_symm_apply, ← action_mul_apply, mul_inv_cancel, map_one]
  rfl

/-- The inclusion of the exponent vectors of the later handles. -/
abbrev laterVec (n : ℕ) : Homology n →ₗ[ℤ] Homology (n + 1) :=
  Unimodular.inclVec (Fin.succOrderEmb n)

/-- The coordinates in the later handles. -/
def projVec (n : ℕ) : Homology (n + 1) →ₗ[ℤ] Homology n :=
  Finsupp.lcomapDomain (Sum.map (Fin.succOrderEmb n) (Fin.succOrderEmb n)) (sumMap_injective _)

/-- The inclusion on a basis vector. -/
@[simp] theorem laterVec_single (x : Fin n ⊕ Fin n) (k : ℤ) :
    laterVec n (Finsupp.single x k) = Finsupp.single (Sum.map Fin.succ Fin.succ x) k :=
  Unimodular.inclVec_single _ x k

/-- The projection is a left inverse of the inclusion. -/
@[simp] theorem projVec_laterVec (v : Homology n) : projVec n (laterVec n v) = v :=
  Finsupp.comapDomain_mapDomain _ (sumMap_injective (Fin.succOrderEmb n)) v

/-- An included vector has no coordinates in the first handle. -/
theorem laterVec_zero (v : Homology n) :
    laterVec n v (Sum.inl 0) = 0 ∧ laterVec n v (Sum.inr 0) = 0 := by
  constructor <;>
  · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨x | x, hx⟩ <;> simp [Fin.succ_ne_zero] at hx

/-- An included vector is orthogonal to the first handle. -/
theorem form_laterVec_first (v : Homology n) :
    form (laterVec n v) (vecA 0) = 0 ∧ form (laterVec n v) (vecB 0) = 0 := by
  rw [Unimodular.form_single_inl, Unimodular.form_single_inr, (laterVec_zero v).1,
    (laterVec_zero v).2]
  simp

/-- A vector orthogonal to the first handle is an included one. -/
theorem laterVec_projVec {v : Homology (n + 1)} (hA : form v (vecA 0) = 0)
    (hB : form v (vecB 0) = 0) : laterVec n (projVec n v) = v := by
  rw [Unimodular.form_single_inl] at hA
  rw [Unimodular.form_single_inr, neg_eq_zero] at hB
  refine Finsupp.ext fun x => ?_
  by_cases hx : x ∈ Set.range (Sum.map (Fin.succOrderEmb n) (Fin.succOrderEmb n))
  · obtain ⟨y, rfl⟩ := hx
    exact Finsupp.mapDomain_apply (sumMap_injective _) _ y
  · refine (Finsupp.mapDomain_of_notMem_range _ _ hx).trans ?_
    rcases x with i | i <;> rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    exacts [hB.symm, absurd ⟨.inl j, rfl⟩ hx, hA.symm, absurd ⟨.inr j, rfl⟩ hx]

/-- Extension to the handles after the first, in the stabiliser of the word. -/
def succExt (n : ℕ) : wordStabilizer n →* wordStabilizer (n + 1) :=
  stabExt (Fin.succOrderEmb n)

/-- The action of an extension on the later handles. -/
theorem action_succExt_laterVec (α : wordStabilizer n) (v : Homology n) :
    wordAction (n + 1) (succExt n α) (laterVec n v) = laterVec n (wordAction n α v) :=
  Unimodular.homAction_ext_inclVec (Fin.succOrderEmb n) α.1 v

/-- An extension fixes the exponent vectors of the first handle. -/
theorem action_succExt_first (α : wordStabilizer n) :
    wordAction (n + 1) (succExt n α) (vecA 0) = vecA 0 ∧
      wordAction (n + 1) (succExt n α) (vecB 0) = vecB 0 :=
  ⟨Unimodular.homAction_ext_single _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi) 1,
    Unimodular.homAction_ext_single _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi) 1⟩

/-- An isometry fixing the first pair is determined by its restriction to the later handles. -/
theorem eq_of_first_of_later {e e' : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1)}
    (hA : e (vecA 0) = e' (vecA 0)) (hB : e (vecB 0) = e' (vecB 0))
    (h : ∀ v, e (laterVec n v) = e' (laterVec n v)) : e = e' := by
  refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun x k => ?_)
  rw [← Finsupp.smul_single_one, LinearEquiv.coe_coe, LinearEquiv.coe_coe, map_smul, map_smul]
  congr 1
  rcases x with i | i <;> rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact hA
  · simpa using h (Finsupp.single (.inl j) 1)
  · exact hB
  · simpa using h (Finsupp.single (.inr j) 1)

/-- **Every isometry is realised**, given transitivity on pairs in every genus up to this one. -/
theorem exists_action_eq : ∀ {g : ℕ}, (∀ k ≤ g, IsPairTransitive k) →
    ∀ (e : Homology g ≃ₗ[ℤ] Homology g), (∀ u v, form (e u) (e v) = form u v) →
      ∃ φ : wordStabilizer g, wordAction g φ = e := by
  intro g
  induction g with
  | zero => exact fun _ e _ => ⟨1, LinearEquiv.ext fun v => Subsingleton.elim _ _⟩
  | succ n ih =>
    intro htr e he
    have hpair : form (e (vecA 0)) (e (vecB 0)) = -1 := by
      rw [he, form_single]; simp [J_entries]
    obtain ⟨φ, hA, hB⟩ := htr (n + 1) le_rfl 0 _ _ hpair
    let e' := (wordAction (n + 1) φ)⁻¹ * e
    have he' : ∀ u v, form (e' u) (e' v) = form u v := fun u v => by
      rw [← he u v, ← form_action φ (e' u) (e' v)]
      simp [e', LinearEquiv.mul_eq_trans]
    have hA' : e' (vecA 0) = vecA 0 := by
      change (wordAction (n + 1) φ).symm (e (vecA 0)) = _
      rw [LinearEquiv.symm_apply_eq, hA]
    have hB' : e' (vecB 0) = vecB 0 := by
      change (wordAction (n + 1) φ).symm (e (vecB 0)) = _
      rw [LinearEquiv.symm_apply_eq, hB]
    have hinv : ∀ f : Homology (n + 1) ≃ₗ[ℤ] Homology (n + 1),
        (∀ u v, form (f u) (f v) = form u v) → f (vecA 0) = vecA 0 → f (vecB 0) = vecB 0 →
        ∀ v, laterVec n (projVec n (f (laterVec n v))) = f (laterVec n v) := fun f hf hfA hfB v => by
      refine laterVec_projVec ?_ ?_
      · rw [← hfA, hf]; exact (form_laterVec_first v).1
      · rw [← hfB, hf]; exact (form_laterVec_first v).2
    have hs : ∀ u v, form (e'.symm u) (e'.symm v) = form u v := fun u v => by
      conv_rhs => rw [← e'.apply_symm_apply u, ← e'.apply_symm_apply v, he']
    have hsA : e'.symm (vecA 0) = vecA 0 := by rw [LinearEquiv.symm_apply_eq, hA']
    have hsB : e'.symm (vecB 0) = vecB 0 := by rw [LinearEquiv.symm_apply_eq, hB']
    let f : Homology n ≃ₗ[ℤ] Homology n :=
      LinearEquiv.ofLinearMap (projVec n ∘ₗ e'.toLinearMap ∘ₗ laterVec n)
        (projVec n ∘ₗ e'.symm.toLinearMap ∘ₗ laterVec n)
        (LinearMap.ext fun v => by simp [hinv e'.symm hs hsA hsB v])
        (LinearMap.ext fun v => by simp [hinv e' he' hA' hB' v])
    have hf : ∀ v, laterVec n (f v) = e' (laterVec n v) := fun v => hinv e' he' hA' hB' v
    obtain ⟨ψ, hψ⟩ := ih (fun k hk => htr k (hk.trans n.le_succ)) f fun u v => by
      rw [← Unimodular.form_inclVec, hf, hf, he', Unimodular.form_inclVec]
    refine ⟨φ * succExt n ψ, ?_⟩
    have h : wordAction (n + 1) (succExt n ψ) = e' :=
      eq_of_first_of_later (by rw [(action_succExt_first ψ).1, hA'])
        (by rw [(action_succExt_first ψ).2, hB'])
        fun v => by rw [action_succExt_laterVec, hψ, hf]
    rw [map_mul, h]
    exact mul_inv_cancel_left _ _

/-- An element fixing the first pair acts as one supported on the later handles. -/
theorem exists_succExt_of_fixed (htr : ∀ k ≤ n, IsPairTransitive k) {φ : wordStabilizer (n + 1)}
    (hA : wordAction (n + 1) φ (vecA 0) = vecA 0) (hB : wordAction (n + 1) φ (vecB 0) = vecB 0) :
    ∃ ψ : wordStabilizer n, φ * (succExt n ψ)⁻¹ ∈ kernel (n + 1) := by
  have hinv : ∀ χ : wordStabilizer (n + 1), wordAction (n + 1) χ (vecA 0) = vecA 0 →
      wordAction (n + 1) χ (vecB 0) = vecB 0 → ∀ v,
      laterVec n (projVec n (wordAction (n + 1) χ (laterVec n v))) =
        wordAction (n + 1) χ (laterVec n v) := fun χ h₁ h₂ v => by
    refine laterVec_projVec ?_ ?_
    · rw [← h₁, form_action]; exact (form_laterVec_first v).1
    · rw [← h₂, form_action]; exact (form_laterVec_first v).2
  have hA' : wordAction (n + 1) φ⁻¹ (vecA 0) = vecA 0 := by
    rw [action_inv_apply, LinearEquiv.symm_apply_eq, hA]
  have hB' : wordAction (n + 1) φ⁻¹ (vecB 0) = vecB 0 := by
    rw [action_inv_apply, LinearEquiv.symm_apply_eq, hB]
  let f : Homology n ≃ₗ[ℤ] Homology n :=
    LinearEquiv.ofLinearMap (projVec n ∘ₗ (wordAction (n + 1) φ).toLinearMap ∘ₗ laterVec n)
      (projVec n ∘ₗ (wordAction (n + 1) φ⁻¹).toLinearMap ∘ₗ laterVec n)
      (LinearMap.ext fun v => by
        change projVec n (wordAction (n + 1) φ
          (laterVec n (projVec n (wordAction (n + 1) φ⁻¹ (laterVec n v))))) = v
        rw [hinv _ hA' hB' v, ← action_mul_apply, mul_inv_cancel, map_one]
        exact projVec_laterVec v)
      (LinearMap.ext fun v => by
        change projVec n (wordAction (n + 1) φ⁻¹
          (laterVec n (projVec n (wordAction (n + 1) φ (laterVec n v))))) = v
        rw [hinv _ hA hB v, ← action_mul_apply, inv_mul_cancel, map_one]
        exact projVec_laterVec v)
  have hf : ∀ v, laterVec n (f v) = wordAction (n + 1) φ (laterVec n v) := fun v => hinv φ hA hB v
  obtain ⟨ψ, hψ⟩ := exists_action_eq htr f fun u v => by
    rw [← Unimodular.form_inclVec, hf, hf, form_action, Unimodular.form_inclVec]
  refine ⟨ψ, MonoidHom.mem_ker.2 ?_⟩
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact eq_of_first_of_later (by rw [(action_succExt_first ψ).1, hA])
    (by rw [(action_succExt_first ψ).2, hB])
    fun v => by rw [action_succExt_laterVec, hψ, hf]

/-- Transitivity on two orthogonal symplectic pairs. -/
theorem exists_action_four (htr : IsPairTransitive (n + 2)) (htr' : IsPairTransitive (n + 1))
    {a b c d : Homology (n + 2)} (hab : form a b = -1) (hcd : form c d = -1) (hac : form c a = 0)
    (hbc : form c b = 0) (had : form d a = 0) (hbd : form d b = 0) :
    ∃ φ : wordStabilizer (n + 2),
      wordAction (n + 2) φ (vecA 0) = a ∧ wordAction (n + 2) φ (vecB 0) = b ∧
      wordAction (n + 2) φ (vecA 1) = c ∧ wordAction (n + 2) φ (vecB 1) = d := by
  obtain ⟨φ, rfl, rfl⟩ := htr 0 a b hab
  obtain ⟨c', rfl⟩ : ∃ c', wordAction (n + 2) φ c' = c := (wordAction (n + 2) φ).surjective c
  obtain ⟨d', rfl⟩ : ∃ d', wordAction (n + 2) φ d' = d := (wordAction (n + 2) φ).surjective d
  rw [form_action] at hcd hac hbc had hbd
  have hc := laterVec_projVec hac hbc
  have hd := laterVec_projVec had hbd
  obtain ⟨ψ, h₁, h₂⟩ := htr' 0 (projVec (n + 1) c') (projVec (n + 1) d')
    (by rw [← Unimodular.form_inclVec, hc, hd, hcd])
  refine ⟨φ * succExt (n + 1) ψ, ?_, ?_, ?_, ?_⟩
  · rw [action_mul_apply, (action_succExt_first ψ).1]
  · rw [action_mul_apply, (action_succExt_first ψ).2]
  · rw [action_mul_apply, show vecA (1 : Fin (n + 2)) = laterVec (n + 1) (vecA 0) by simp,
      action_succExt_laterVec, h₁, hc]
  · rw [action_mul_apply, show vecB (1 : Fin (n + 2)) = laterVec (n + 1) (vecB 0) by simp,
      action_succExt_laterVec, h₂, hd]

/-- Only the first handle is passed over by the later handles. -/
theorem skip_succ_first (y : Fin n) :
    skip (Fin.succOrderEmb n) (Fin.succOrderEmb n y) = comm 0 := by
  change skip (Fin.succOrderEmb n) ((y : ℕ) + 1) = comm 0
  obtain ⟨m, hm⟩ := y
  induction m with
  | zero =>
    exact (skip_succ_of_notMem _ (m := (0 : Fin (n + 1)))
      (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)).trans (one_mul _)
  | succ m ih =>
    exact (skip_succ_of_mem _ (m := ⟨m + 1, by omega⟩) ⟨⟨m, by omega⟩, rfl⟩).trans (ih (by omega))

/-- An automorphism of the later handles commutes with the twist about the first. -/
theorem succExt_mul_twist (ψ : wordStabilizer n) :
    (succExt n ψ).1 * twist (single (0 : Fin (n + 1))) =
      twist (single (0 : Fin (n + 1))) * (succExt n ψ).1 := by
  set P := (succExt n ψ).1 with hP
  set z := twist (single (0 : Fin (n + 1))) with hz
  have h₀ : ∀ x : Fin (n + 1) ⊕ Fin (n + 1), handleOf x = 0 →
      P (FreeGroup.of x) = FreeGroup.of x := fun x hx =>
    ext_of_notMem _ _ fun hm => by
      obtain ⟨i, hi⟩ := hm
      exact Fin.succ_ne_zero i (hi.trans hx)
  have hfix : ∀ x : Fin (n + 1) ⊕ Fin (n + 1), handleOf x ≠ 0 →
      z (FreeGroup.of x) = FreeGroup.of x := fun x hx =>
    twist_of_notMem _ (mt mem_range_single.1 hx)
  have hone : incl (single (0 : Fin (n + 1))) (surfaceRelator 1) = comm 0 := by
    rw [← prefixWord_self, prefixWord_eq_prod le_rfl, List.ofFn_succ, List.ofFn_zero,
      List.prod_singleton, incl_comm]
    change (1 : FreeGroup _) * comm 0 * 1⁻¹ = _
    simp
  have hc : z (comm 0) = comm 0 := by
    rw [← hone, hz, twist, ext_incl]
    simp
  have hz₀ : ∀ x : Fin (n + 1) ⊕ Fin (n + 1), handleOf x = 0 →
      z (FreeGroup.of x) = MulAut.conj (comm 0) (FreeGroup.of x) := by
    intro x hx
    obtain ⟨y, rfl⟩ : ∃ y : Fin 1 ⊕ Fin 1,
        Sum.map (single (0 : Fin (n + 1))) (single (0 : Fin (n + 1))) y = x := by
      rcases x with i | i <;> simp only [handleOf, Sum.elim_inl, Sum.elim_inr, id_eq] at hx <;>
        subst hx
      exacts [⟨.inl 0, rfl⟩, ⟨.inr 0, rfl⟩]
    have e : incl (single (0 : Fin (n + 1))) (FreeGroup.of y) =
        FreeGroup.of (Sum.map (single (0 : Fin (n + 1))) (single (0 : Fin (n + 1))) y) := by
      rw [incl_of, inclGen, show skip (single (0 : Fin (n + 1)))
        (single (0 : Fin (n + 1)) (Sum.elim id id y)) = 1 by
          rw [Subsingleton.elim (Sum.elim id id y) 0]; rfl, one_mul, inv_one, mul_one]
    rw [← e, hz, twist, ext_incl]
    simp only [MulAut.conj_apply, map_mul, map_inv, hone]
  have hrange : ∀ a, z (incl (Fin.succOrderEmb n) a) = incl (Fin.succOrderEmb n) a := by
    intro a
    suffices z.toMonoidHom.comp (incl (Fin.succOrderEmb n)) = incl (Fin.succOrderEmb n) from
      DFunLike.congr_fun this a
    refine FreeGroup.ext_hom _ _ fun y => ?_
    have hsk : ∀ m, z (skip (Fin.succOrderEmb n) m) = skip (Fin.succOrderEmb n) m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [skip, map_mul, ih]
        congr 1
        split_ifs with h h'
        · exact map_one _
        · have : (⟨m, h⟩ : Fin (n + 1)) = 0 := by
            rcases Fin.eq_zero_or_eq_succ (⟨m, h⟩ : Fin (n + 1)) with e | ⟨j, e⟩
            · exact e
            · exact absurd ⟨j, e.symm⟩ h'
          rw [this, hc]
        · exact map_one _
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, incl_of, inclGen, map_mul, map_inv,
      hsk]
    rw [hfix _ (by rcases y with j | j <;> exact Fin.succ_ne_zero j)]
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  simp only [MulEquiv.coe_toMonoidHom, MulAut.mul_apply]
  by_cases hx : handleOf x = 0
  · have hPc : P (comm 0) = comm 0 := by
      rw [map_commutatorElement, h₀ (.inl 0) rfl, h₀ (.inr 0) rfl]
    rw [hz₀ x hx, h₀ x hx, hz₀ x hx]
    simp only [MulAut.conj_apply, map_mul, map_inv, hPc, h₀ x hx]
  · obtain ⟨y, rfl⟩ : ∃ y, Sum.map (Fin.succOrderEmb n) (Fin.succOrderEmb n) y = x := by
      rcases x with i | i <;> obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hx
      exacts [⟨.inl j, rfl⟩, ⟨.inr j, rfl⟩]
    rw [hfix _ hx, hP]
    change ext (Fin.succOrderEmb n) ψ.1 _ = z (ext (Fin.succOrderEmb n) ψ.1 _)
    rw [ext_apply, extHom_of_map, map_mul, map_mul, hrange, map_inv]
    have hcc : z (skip (Fin.succOrderEmb n) (Fin.succOrderEmb n (Sum.elim id id y))) =
        skip (Fin.succOrderEmb n) (Fin.succOrderEmb n (Sum.elim id id y)) := by
      rw [skip_succ_first]
      exact hc
    rw [hcc]

end StableMappingClass.Torelli
