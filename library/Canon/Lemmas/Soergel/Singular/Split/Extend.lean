import Canon.Lemmas.Soergel.Singular.Extended
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Extensions, renamings and restrictions of complexes of bimodules

Extending by two sets of further variables is extending by their union, renamings of the further
variables do not matter, restriction commutes with extension and with renaming, and the regular
bimodule in two sets of variables is the regular one in the first extended by the second.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `HtpyEquiv.extendScalars_rename`, `HtpyEquiv.extendScalars_extendScalars`.
* `HtpyEquiv.extendScalars_restrictLeft`, `HtpyEquiv.comap_restrictLeft`.
* `HtpyEquiv.regularGraded_sum`, `HtpyEquiv.regularGraded_comap`.
-/

open TensorProduct MvPolynomial

noncomputable section

namespace Soergel.GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ σ σ' τ ι' κ' ι'' κ'' : Type} {wl : ι → ℤ} {wm : κ → ℤ}
  {wl' : ι' → ℤ} {wm' : κ' → ℤ} {wl'' : ι'' → ℤ} {wm'' : κ'' → ℤ}
  {ws : σ → ℤ} {ws' : σ' → ℤ} {wt : τ → ℤ}
  (M : GradedBimoduleComplex k wl wm)

/-- Renaming twice is renaming along the composites. -/
theorem HtpyEquiv.comap_comap (f : ι' → ι) (g : κ' → κ) (hf : ∀ i, wl (f i) = wl' i)
    (hg : ∀ j, wm (g j) = wm' j) (f' : ι'' → ι') (g' : κ'' → κ')
    (hf' : ∀ i, wl' (f' i) = wl'' i) (hg' : ∀ j, wm' (g' j) = wm'' j)
    (f'' : ι'' → ι) (g'' : κ'' → κ) (hf'' : ∀ i, wl (f'' i) = wl'' i)
    (hg'' : ∀ j, wm (g'' j) = wm'' j) (h₁ : ∀ i, f (f' i) = f'' i) (h₂ : ∀ j, g (g' j) = g'' j) :
    HtpyEquiv ((M.comap f g hf hg).comap f' g' hf' hg') (M.comap f'' g'' hf'' hg'') :=
  HtpyEquiv.of_eq (LinearEquiv.refl k M.carrier)
    (fun i m => by
      show M.xl (f (f' i)) m = M.xl (f'' i) m
      rw [h₁])
    (fun j m => by
      show M.xr (g (g' j)) m = M.xr (g'' j) m
      rw [h₂])
    (fun _ _ _ hm => hm) (fun _ => rfl)

/-- Extension commutes with renaming of the old variables. -/
theorem HtpyEquiv.extendScalars_comap (f : ι' → ι) (g : κ' → κ) (hf : ∀ i, wl (f i) = wl' i)
    (hg : ∀ j, wm (g j) = wm' j) :
    HtpyEquiv ((M.comap f g hf hg).extendScalars ws)
      ((M.extendScalars ws).comap (Sum.map f id) (Sum.map g id)
        (fun x => by rcases x with i | s <;> simp [hf])
        (fun x => by rcases x with i | s <;> simp [hg])) :=
  HtpyEquiv.of_eq (LinearEquiv.refl k _)
    (fun x _ => by rcases x with i | s <;> rfl) (fun x _ => by rcases x with i | s <;> rfl)
    (fun _ _ _ hm => hm) (fun _ => rfl)

/-- A weighted homogeneous polynomial in one set of variables stays so among more. -/
theorem isWeightedHomogeneous_rename_of_eq {f : σ → σ'} {p : MvPolynomial σ k} {c : ℤ}
    (hf : ∀ s, ws' (f s) = ws s) (hp : IsWeightedHomogeneous ws p c) :
    IsWeightedHomogeneous ws' (rename f p) c := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f p d hd
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
  simp [hf]

/-- Renaming the further variables does not matter. -/
theorem HtpyEquiv.extendScalars_rename (e : σ ≃ σ') (he : ∀ s, ws' (e s) = ws s) :
    HtpyEquiv (M.extendScalars ws)
      ((M.extendScalars ws').comap (Sum.map id e) (Sum.map id e)
        (fun x => by rcases x with i | s <;> simp [he])
        (fun x => by rcases x with i | s <;> simp [he])) := by
  let h : (M.extendScalars ws).carrier ≃ₗ[k] (M.extendScalars ws').carrier :=
    TensorProduct.congr (LinearEquiv.refl k M.carrier) (renameEquiv k e).toLinearEquiv
  have hh : ∀ m p, h (extTmul ws M m p) = extTmul ws' M m (rename e p) := fun _ _ => rfl
  refine HtpyEquiv.of_eq h ?_ ?_ ?_ ?_
  · intro x t
    refine LinearMap.congr_fun (ext_extendScalars ws M (f := h.toLinearMap ∘ₗ
      (M.extendScalars ws).xl x) (g := (M.extendScalars ws').xl (Sum.map id e x) ∘ₗ h.toLinearMap)
      fun m p => ?_) t
    rcases x with i | s
    · rfl
    · show m ⊗ₜ[k] rename e (MvPolynomial.X s * p) = m ⊗ₜ[k] (MvPolynomial.X (e s) * rename e p)
      rw [map_mul, rename_X]
  · intro x t
    refine LinearMap.congr_fun (ext_extendScalars ws M (f := h.toLinearMap ∘ₗ
      (M.extendScalars ws).xr x) (g := (M.extendScalars ws').xr (Sum.map id e x) ∘ₗ h.toLinearMap)
      fun m p => ?_) t
    rcases x with i | s
    · rfl
    · show m ⊗ₜ[k] rename e (MvPolynomial.X s * p) = m ⊗ₜ[k] (MvPolynomial.X (e s) * rename e p)
      rw [map_mul, rename_X]
  · intro a b t ht
    refine extendScalars_piece_le ws M (S := ((M.extendScalars ws').piece a b).comap
      h.toLinearMap) (fun c m p hm hp => ?_) ht
    show h (extTmul ws M m p) ∈ (M.extendScalars ws').piece a b
    rw [hh]
    have hp' : IsWeightedHomogeneous ws' (rename e p) (a - c) :=
      isWeightedHomogeneous_rename_of_eq he hp
    simpa using extTmul_mem_piece ws' M hm hp'
  · intro t
    exact LinearMap.congr_fun (ext_extendScalars ws M (f := h.toLinearMap ∘ₗ
      (M.extendScalars ws).d) (g := (M.extendScalars ws').d ∘ₗ h.toLinearMap) fun _ _ => rfl) t

/-- Polynomials in two sets of variables as polynomials in their union. -/
def sumPoly : MvPolynomial σ k ⊗[k] MvPolynomial τ k ≃ₗ[k] MvPolynomial (σ ⊕ τ) k :=
  (tensorEquivSum k σ τ k).toLinearEquiv

theorem sumPoly_tmul (p : MvPolynomial σ k) (q : MvPolynomial τ k) :
    sumPoly (p ⊗ₜ[k] q) = rename Sum.inl p * rename Sum.inr q := by
  change tensorEquivSum k σ τ k (p ⊗ₜ[k] q) = _
  have h₁ : (tensorEquivSum k σ τ k).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      rename Sum.inl := algHom_ext fun i => by simp
  have h₂ : (tensorEquivSum k σ τ k).toAlgHom.comp Algebra.TensorProduct.includeRight =
      rename Sum.inr := algHom_ext fun i => by simp
  rw [← AlgHom.congr_fun h₁ p, ← AlgHom.congr_fun h₂ q, AlgHom.comp_apply, AlgHom.comp_apply,
    ← map_mul]
  simp

/-- An old left variable acts on the first factor. -/
theorem xl_inl_extTmul (i : ι) (m : M.carrier) (p : MvPolynomial σ k) :
    (M.extendScalars ws).xl (.inl i) (extTmul ws M m p) = extTmul ws M (M.xl i m) p := rfl

/-- A further left variable acts on the second factor. -/
theorem xl_inr_extTmul (s : σ) (m : M.carrier) (p : MvPolynomial σ k) :
    (M.extendScalars ws).xl (.inr s) (extTmul ws M m p) =
      extTmul ws M m (MvPolynomial.X s * p) := rfl

/-- An old right variable acts on the first factor. -/
theorem xr_inl_extTmul (j : κ) (m : M.carrier) (p : MvPolynomial σ k) :
    (M.extendScalars ws).xr (.inl j) (extTmul ws M m p) = extTmul ws M (M.xr j m) p := rfl

/-- A further right variable acts on the second factor. -/
theorem xr_inr_extTmul (s : σ) (m : M.carrier) (p : MvPolynomial σ k) :
    (M.extendScalars ws).xr (.inr s) (extTmul ws M m p) =
      extTmul ws M m (MvPolynomial.X s * p) := rfl

/-- The differential acts on the first factor. -/
theorem d_extTmul (m : M.carrier) (p : MvPolynomial σ k) :
    (M.extendScalars ws).d (extTmul ws M m p) = extTmul ws M (M.d m) p := rfl

/-- Extending twice is extending by both sets of variables. -/
theorem HtpyEquiv.extendScalars_extendScalars :
    HtpyEquiv ((M.extendScalars ws).extendScalars wt)
      ((M.extendScalars (Sum.elim ws wt)).comap (Equiv.sumAssoc ι σ τ) (Equiv.sumAssoc κ σ τ)
        (fun x => by rcases x with (i | s) | t <;> rfl)
        (fun x => by rcases x with (i | s) | t <;> rfl)) := by
  let h : ((M.extendScalars ws).extendScalars wt).carrier ≃ₗ[k]
      (M.extendScalars (Sum.elim ws wt)).carrier :=
    (TensorProduct.assoc k M.carrier (MvPolynomial σ k) (MvPolynomial τ k)).trans
      (TensorProduct.congr (LinearEquiv.refl k M.carrier) sumPoly)
  let T : GradedBimoduleComplex k _ _ := (M.extendScalars ws).extendScalars wt
  have hh : ∀ m p q, h (extTmul wt _ (extTmul ws M m p) q) =
      extTmul (Sum.elim ws wt) M m (rename Sum.inl p * rename Sum.inr q) := fun m p q => by
    show m ⊗ₜ[k] sumPoly (p ⊗ₜ[k] q) = _
    rw [sumPoly_tmul]
    rfl
  have hext : ∀ {V : Type} [AddCommGroup V] [Module k V] {F G : T.carrier →ₗ[k] V},
      (∀ m p q, F (extTmul wt _ (extTmul ws M m p) q) = G (extTmul wt _ (extTmul ws M m p) q)) →
      F = G := fun {V} _ _ {F G} H => ext_extendScalars wt _ fun u q => by
    induction u using extendScalars_induction with
    | zero => simp
    | tmul m p => exact H m p q
    | add a b ha hb => simp only [add_extTmul, map_add, ha, hb]
  refine HtpyEquiv.of_eq h ?_ ?_ ?_ ?_
  · intro x t
    refine LinearMap.congr_fun (hext (F := h.toLinearMap ∘ₗ T.xl x)
      (G := (M.extendScalars (Sum.elim ws wt)).xl (Equiv.sumAssoc ι σ τ x) ∘ₗ h.toLinearMap)
      fun m p q => ?_) t
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rcases x with (i | s) | r
    · simp only [T, Equiv.sumAssoc_apply_inl_inl, xl_inl_extTmul, hh]
    · simp only [T, Equiv.sumAssoc_apply_inl_inr, xl_inl_extTmul, xl_inr_extTmul, hh, map_mul,
        rename_X, mul_assoc]
    · simp only [T, Equiv.sumAssoc_apply_inr, xl_inr_extTmul, hh, map_mul, rename_X,
        mul_left_comm]
  · intro x t
    refine LinearMap.congr_fun (hext (F := h.toLinearMap ∘ₗ T.xr x)
      (G := (M.extendScalars (Sum.elim ws wt)).xr (Equiv.sumAssoc κ σ τ x) ∘ₗ h.toLinearMap)
      fun m p q => ?_) t
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rcases x with (i | s) | r
    · simp only [T, Equiv.sumAssoc_apply_inl_inl, xr_inl_extTmul, hh]
    · simp only [T, Equiv.sumAssoc_apply_inl_inr, xr_inl_extTmul, xr_inr_extTmul, hh, map_mul,
        rename_X, mul_assoc]
    · simp only [T, Equiv.sumAssoc_apply_inr, xr_inr_extTmul, hh, map_mul, rename_X,
        mul_left_comm]
  · intro a b t ht
    refine extendScalars_piece_le wt (M.extendScalars ws)
      (S := ((M.extendScalars (Sum.elim ws wt)).piece a b).comap h.toLinearMap)
      (fun c u q hu hq => ?_) ht
    refine extendScalars_piece_le ws M (S := ((M.extendScalars (Sum.elim ws wt)).piece a b).comap
      (h.toLinearMap ∘ₗ (TensorProduct.mk k (M.extendScalars ws).carrier (MvPolynomial τ k)).flip q))
      (fun c' m p hm hp => ?_) hu
    show h (extTmul wt _ (extTmul ws M m p) q) ∈ (M.extendScalars (Sum.elim ws wt)).piece a b
    rw [hh]
    have h1 : IsWeightedHomogeneous (Sum.elim ws wt) (rename (Sum.inl : σ → σ ⊕ τ) p) (c - c') :=
      isWeightedHomogeneous_rename_of_eq (fun _ => rfl) hp
    have h2 : IsWeightedHomogeneous (Sum.elim ws wt) (rename (Sum.inr : τ → σ ⊕ τ) q) (a - c) :=
      isWeightedHomogeneous_rename_of_eq (fun _ => rfl) hq
    have := extTmul_mem_piece (Sum.elim ws wt) M hm (h1.mul h2)
    rwa [show c' + (c - c' + (a - c)) = a by ring] at this
  · intro t
    refine LinearMap.congr_fun (hext (F := h.toLinearMap ∘ₗ T.d)
      (G := (M.extendScalars (Sum.elim ws wt)).d ∘ₗ h.toLinearMap) fun m p q => ?_) t
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    simp only [T, d_extTmul, hh]

/-- The left action of the old ring on an extended element. -/
theorem leftAct_rename_inl_extTmul (f : MvPolynomial ι k) (m : M.carrier) (p : MvPolynomial σ k) :
    (M.extendScalars ws).leftAct (rename Sum.inl f) (extTmul ws M m p) =
      extTmul ws M (M.leftAct f m) p := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, smul_extTmul]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, rename_X, mul_comm, map_mul, Module.End.mul_apply, hf, leftAct_X,
      xl_inl_extTmul, mul_comm f, map_mul, Module.End.mul_apply, leftAct_X]

variable {p : ι' → MvPolynomial ι k}

/-- Restriction commutes with extension. -/
theorem HtpyEquiv.extendScalars_restrictLeft (hp : IsHomogeneousFamily wl wl' p)
    (hq : IsHomogeneousFamily (Sum.elim wl ws) (Sum.elim wl' ws)
      (Sum.elim (fun i => rename Sum.inl (p i)) fun s => MvPolynomial.X (Sum.inr s))) :
    HtpyEquiv ((M.restrictLeft p hp).extendScalars ws)
      ((M.extendScalars ws).restrictLeft
        (Sum.elim (fun i => rename Sum.inl (p i)) fun s => MvPolynomial.X (Sum.inr s)) hq) := by
  let h : ((M.restrictLeft p hp).extendScalars ws).carrier ≃ₗ[k]
      ((M.extendScalars ws).restrictLeft _ hq).carrier :=
    LinearEquiv.refl k (M.carrier ⊗[k] MvPolynomial σ k)
  refine HtpyEquiv.of_eq h ?_ ?_ (fun _ _ _ hm => hm) (fun _ => rfl)
  · intro x t
    refine LinearMap.congr_fun (ext_extendScalars ws (M.restrictLeft p hp)
      (f := h.toLinearMap ∘ₗ ((M.restrictLeft p hp).extendScalars ws).xl x)
      (g := ((M.extendScalars ws).restrictLeft _ hq).xl x ∘ₗ h.toLinearMap) fun m q => ?_) t
    rcases x with i | s
    · exact (leftAct_rename_inl_extTmul M (p i) m q).symm
    · exact ((congrFun (congrArg DFunLike.coe (leftAct_X (M.extendScalars ws) (Sum.inr s)))
        (extTmul ws M m q)).trans rfl).symm
  · intro x t
    rcases x with i | s <;> rfl

variable (p) in
/-- The left action of a renamed polynomial. -/
theorem comap_leftAct (f : ι' → ι) (g : κ' → κ) (hf : ∀ i, wl (f i) = wl' i)
    (hg : ∀ j, wm (g j) = wm' j) (q : MvPolynomial ι' k) (m : M.carrier) :
    (M.comap f g hf hg).leftAct q m = M.leftAct (rename f q) m := by
  induction q using MvPolynomial.induction_on generalizing m with
  | C c =>
    rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rfl
  | add a b ha hb =>
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) (ha m) (hb m)
  | mul_X a i ha =>
    rw [map_mul, map_mul, rename_X, map_mul, leftAct_X, leftAct_X]
    exact ha (M.xl (f i) m)

/-- Restriction commutes with renaming. -/
theorem HtpyEquiv.comap_restrictLeft (f : ι' → ι) (g : κ' → κ) (hf : ∀ i, wl (f i) = wl' i)
    (hg : ∀ j, wm (g j) = wm' j) {ρ : Type} {wρ : ρ → ℤ} (r : ρ → MvPolynomial ι k)
    (hr : IsHomogeneousFamily wl wρ r) (q : ι'' → MvPolynomial ι' k)
    (hq : IsHomogeneousFamily wl' wl'' q) (u : ι'' → ρ) (hu : ∀ i, wρ (u i) = wl'' i)
    (h : ∀ i, rename f (q i) = r (u i)) :
    HtpyEquiv ((M.comap f g hf hg).restrictLeft q hq)
      ((M.restrictLeft r hr).comap u g hu hg) :=
  HtpyEquiv.of_eq (LinearEquiv.refl k M.carrier)
    (fun i m => by
      show (M.comap f g hf hg).leftAct (q i) m = M.leftAct (r (u i)) m
      exact (comap_leftAct M f g hf hg (q i) m).trans (by rw [h]))
    (fun _ _ => rfl) (fun _ _ _ hm => hm) (fun _ => rfl)

/-- The regular bimodule in renamed variables. -/
theorem HtpyEquiv.regularGraded_comap (e : ι' ≃ ι) (he : ∀ i, wl (e i) = wl' i) :
    HtpyEquiv (regularGraded k wl') ((regularGraded k wl).comap e e he he) := by
  have hmul : ∀ (i : ι') (m : MvPolynomial ι' k),
      rename e (MvPolynomial.X i * m) = MvPolynomial.X (e i) * rename e m := fun i m => by
    rw [map_mul, rename_X]
  have hmem : ∀ (a b : ℤ) (m : MvPolynomial ι' k),
      m ∈ (if b = 0 then weightedHomogeneousSubmodule k wl' a else ⊥) →
      rename e m ∈ if b = 0 then weightedHomogeneousSubmodule k wl a else ⊥ := fun a b m hm => by
    split_ifs at hm ⊢ with hb
    · exact isWeightedHomogeneous_rename_of_eq he hm
    · rw [Submodule.mem_bot] at hm ⊢
      subst hm
      exact map_zero _
  exact HtpyEquiv.of_eq (M := regularGraded k wl')
    (N := (regularGraded k wl).comap e e he he) (renameEquiv k e).toLinearEquiv hmul hmul hmem
    fun _ => map_zero _

/-- The regular bimodule in two sets of variables. -/
theorem HtpyEquiv.regularGraded_sum :
    HtpyEquiv ((regularGraded k wl).extendScalars ws) (regularGraded k (Sum.elim wl ws)) := by
  let R : GradedBimoduleComplex k wl wl := regularGraded k wl
  let h : (R.extendScalars ws).carrier ≃ₗ[k] MvPolynomial (ι ⊕ σ) k := sumPoly
  let E : MvPolynomial ι k → MvPolynomial σ k → (R.extendScalars ws).carrier :=
    fun f q => extTmul ws R f q
  have hh : ∀ (f : MvPolynomial ι k) (q : MvPolynomial σ k),
      h (E f q) = rename Sum.inl f * rename Sum.inr q := fun f q => sumPoly_tmul f q
  have hl₁ : ∀ i f q, (R.extendScalars ws).xl (.inl i) (E f q) = E (MvPolynomial.X i * f) q :=
    fun _ _ _ => rfl
  have hl₂ : ∀ s f q, (R.extendScalars ws).xl (.inr s) (E f q) = E f (MvPolynomial.X s * q) :=
    fun _ _ _ => rfl
  have hr₁ : ∀ i f q, (R.extendScalars ws).xr (.inl i) (E f q) = E (MvPolynomial.X i * f) q :=
    fun _ _ _ => rfl
  have hr₂ : ∀ s f q, (R.extendScalars ws).xr (.inr s) (E f q) = E f (MvPolynomial.X s * q) :=
    fun _ _ _ => rfl
  refine HtpyEquiv.of_eq (M := R.extendScalars ws) (N := regularGraded k (Sum.elim wl ws))
    h ?_ ?_ ?_ ?_
  · intro x t
    refine LinearMap.congr_fun (ext_extendScalars ws R
      (f := h.toLinearMap ∘ₗ (R.extendScalars ws).xl x)
      (g := LinearMap.mulLeft k (MvPolynomial.X x) ∘ₗ h.toLinearMap) fun f q => ?_) t
    revert f q
    show ∀ (f : MvPolynomial ι k) (q : MvPolynomial σ k),
      h ((R.extendScalars ws).xl x (E f q)) = MvPolynomial.X x * h (E f q)
    intro f q
    rcases x with i | s
    · rw [hl₁, hh, hh, map_mul, rename_X, mul_assoc]
    · rw [hl₂, hh, hh, map_mul, rename_X, mul_left_comm]
  · intro x t
    refine LinearMap.congr_fun (ext_extendScalars ws R
      (f := h.toLinearMap ∘ₗ (R.extendScalars ws).xr x)
      (g := LinearMap.mulLeft k (MvPolynomial.X x) ∘ₗ h.toLinearMap) fun f q => ?_) t
    revert f q
    show ∀ (f : MvPolynomial ι k) (q : MvPolynomial σ k),
      h ((R.extendScalars ws).xr x (E f q)) = MvPolynomial.X x * h (E f q)
    intro f q
    rcases x with i | s
    · rw [hr₁, hh, hh, map_mul, rename_X, mul_assoc]
    · rw [hr₂, hh, hh, map_mul, rename_X, mul_left_comm]
  · intro a b t ht
    refine extendScalars_piece_le ws R
      (S := ((regularGraded k (Sum.elim wl ws)).piece a b).comap h.toLinearMap)
      (fun c f q hf hq => ?_) ht
    revert hf hq
    revert f q
    show ∀ (f : MvPolynomial ι k) (q : MvPolynomial σ k),
      f ∈ (if b = 0 then weightedHomogeneousSubmodule k wl c else ⊥) →
        IsWeightedHomogeneous ws q (a - c) → h (E f q) ∈
          if b = 0 then weightedHomogeneousSubmodule k (Sum.elim wl ws) a else ⊥
    intro f q hf hq
    rw [hh]
    split_ifs at hf ⊢ with hb
    · rw [mem_weightedHomogeneousSubmodule] at hf ⊢
      have h1 : IsWeightedHomogeneous (Sum.elim wl ws) (rename (Sum.inl : ι → ι ⊕ σ) f) c :=
        isWeightedHomogeneous_rename_of_eq (fun _ => rfl) hf
      have h2 : IsWeightedHomogeneous (Sum.elim wl ws) (rename (Sum.inr : σ → ι ⊕ σ) q) (a - c) :=
        isWeightedHomogeneous_rename_of_eq (fun _ => rfl) hq
      simpa using h1.mul h2
    · rw [Submodule.mem_bot] at hf ⊢
      subst hf
      simp
  · intro t
    refine LinearMap.congr_fun (ext_extendScalars ws R
      (f := h.toLinearMap ∘ₗ (R.extendScalars ws).d)
      (g := (0 : MvPolynomial (ι ⊕ σ) k →ₗ[k] MvPolynomial (ι ⊕ σ) k) ∘ₗ h.toLinearMap)
      fun f q => ?_) t
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply, d_extTmul]
    show h (extTmul ws R 0 q) = 0
    rw [zero_extTmul, map_zero]

end Soergel.GradedBimoduleComplex
