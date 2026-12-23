/-
Naturality of integration along the fibres.
-/
import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Integration along the fibres is natural

Let `ψ : E' → E` lie over `φ : G' → G`, and let the fibre of `p : E → G` have homology of rank one
in degree two and none above.  The chains of a transfer of `p'` pushed along `ψ` and those of a
multiple of a transfer of `p` at the images under `φ` are families over `G'` with the same
equations, so they are homotopic as soon as they start at cycles of one value.  Hence the integral
of a pulled back class is that multiple of the pull-back of the integral.

## Main definitions and results

* `StableMappingClass.pullbackRep`: the chains of the fibre over `G'`.
* `StableMappingClass.IsTransferIntegral.map_eq`: the naturality.
-/

universe u

open CategoryTheory Finsupp groupCohomology

noncomputable section

namespace StableMappingClass

variable {k G E G' E' : Type u} [CommRing k] [Group G] [Group E] [Group G'] [Group E']

omit [Group E] in
/-- Translation is multiplicative. -/
theorem translate_mul {n : ℕ} (h h' : G) (c : FibreChain k G E n) :
    translate (h * h') c = translate h (translate h' c) := by
  rw [translate, translate, translate, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply,
    ← mapDomain_comp]
  simp only [Function.comp_def, mul_assoc]

variable (k E) in
/-- The chains of the fibre as a representation of a group mapping to the base. -/
def pullbackRep (φ : G' →* G) (n : ℕ) : Rep k G' :=
  Rep.of (X := FibreChain k G E n) (ρ :=
    { toFun := fun h => translate (φ h)
      map_one' := LinearMap.ext fun c => by
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | single b r => simp [translate]
      map_mul' := fun h h' => LinearMap.ext fun c => by
        rw [map_mul, translate_mul]
        rfl })

/-- The differential of a family of chains over `G'`. -/
def familyD (φ : G' →* G) {n i : ℕ} (H : (Fin i → G') → FibreChain k G E n)
    (g : Fin (i + 1) → G') : FibreChain k G E n :=
  translate (φ (g 0)) (H fun l => g l.succ) +
    ∑ j : Fin (i + 1), (-1 : k) ^ ((j : ℕ) + 1) • H (Fin.contractNth j (· * ·) g)

/-- The differential of cochains squares to zero. -/
theorem d_d_apply {G' : Type u} [Group G'] (A : Rep.{u} k G') {i : ℕ} (H : (Fin i → G') → A)
    (g : Fin (i + 1 + 1) → G') :
    inhomogeneousCochains.d A (i + 1) (inhomogeneousCochains.d A i H) g = 0 :=
  congrFun (ConcreteCategory.congr_hom (inhomogeneousCochains.d_comp_d (A := A) (n := i)) H) g

omit [Group E] in
/-- The differential squares to zero. -/
theorem familyD_familyD (φ : G' →* G) {n i : ℕ} (H : (Fin i → G') → FibreChain k G E n)
    (g : Fin (i + 1 + 1) → G') : familyD φ (familyD φ H) g = 0 := by
  have h := d_d_apply (pullbackRep k E φ n) H g
  exact h

omit [Group E] in
/-- The differential of families is linear. -/
theorem familyD_sub_smul (φ : G' →* G) {n i : ℕ} (A B : (Fin i → G') → FibreChain k G E n)
    (c : k) (g : Fin (i + 1) → G') :
    familyD φ A g - c • familyD φ B g = familyD φ (fun x => A x - c • B x) g := by
  simp only [familyD, map_sub, map_smul, smul_add, Finset.smul_sum, smul_sub,
    Finset.sum_sub_distrib, smul_comm c]
  abel

/-- The boundary commutes with the translations. -/
theorem fibreBoundary_translate (p : E →* G) {n : ℕ} (h : G) (c : FibreChain k G E (n + 1)) :
    fibreBoundary p n (translate h c) = translate h (fibreBoundary p n c) := by
  apply (toInduced k G E n).injective
  rw [toInduced_fibreBoundary, toInduced_translate, toInduced_translate, toInduced_fibreBoundary,
    translateChain, translateChain, Rep.hom_comm_apply]

/-- The boundary commutes with the differential of families. -/
theorem fibreBoundary_d (p : E →* G) (φ : G' →* G) {n i : ℕ}
    (H : (Fin i → G') → FibreChain k G E (n + 1)) (g : Fin (i + 1) → G') :
    fibreBoundary p n (familyD φ H g) =
      familyD φ (fun x => fibreBoundary p n (H x)) g := by
  rw [familyD, familyD, map_add, map_sum, fibreBoundary_translate]
  simp only [map_smul]

/-- Pushing chains along a map of extensions. -/
def pushChain (φ : G' →* G) (ψ : E' →* E) (n : ℕ) :
    FibreChain k G' E' n →ₗ[k] FibreChain k G E n :=
  lmapDomain k k fun b => (φ b.1, ψ ∘ b.2)

/-- Pushing commutes with the boundary. -/
theorem fibreBoundary_pushChain {p : E →* G} {p' : E' →* G'} {φ : G' →* G} {ψ : E' →* E}
    (h : p.comp ψ = φ.comp p') {n : ℕ} (c : FibreChain k G' E' (n + 1)) :
    fibreBoundary p n (pushChain φ ψ (n + 1) c) = pushChain φ ψ n (fibreBoundary p' n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r =>
    obtain ⟨γ, x⟩ := b
    simp only [pushChain, lmapDomain_apply, mapDomain_single, fibreBoundary_single,
      mapDomain_add, mapDomain_finsetSum, mapDomain_smul]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · rw [map_mul, show p ((ψ ∘ x) 0) = φ (p' (x 0)) from DFunLike.congr_fun h _]
      rfl
    · rw [Fin.comp_contractNth _ _ (map_mul _)]

/-- Pushing commutes with the translations. -/
theorem pushChain_translate (φ : G' →* G) (ψ : E' →* E) {n : ℕ} (h : G')
    (c : FibreChain k G' E' n) :
    pushChain φ ψ n (translate h c) = translate (φ h) (pushChain φ ψ n c) := by
  simp only [pushChain, translate, lmapDomain_apply, ← mapDomain_comp]
  simp only [Function.comp_def, map_mul]

/-- The value of a cochain on pushed chains. -/
theorem chainEval_pushChain (φ : G' →* G) (ψ : E' →* E) {n : ℕ} (f : (Fin n → E) → k)
    (c : FibreChain k G' E' n) :
    chainEval f (pushChain φ ψ n c) = chainEval (fun x => f (ψ ∘ x)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single b r => simp [pushChain, chainEval_single]

/-- Above degree two every cycle is a boundary. -/
theorem exists_fibreBoundary_of_cycle {p : E →* G} (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i)) {n : ℕ}
    {c : FibreChain k G E (n + 3)} (hc : fibreBoundary p (n + 2) c = 0) :
    ∃ b, fibreBoundary p (n + 3) b = c := by
  obtain ⟨b, hb⟩ := exists_inducedBarD_eq k p hp (n + 2) (hvan _ (by omega))
    (c := toInduced k G E (n + 3) c) (by rw [← toInduced_fibreBoundary, hc, map_zero])
  refine ⟨(toInduced k G E (n + 4)).symm b, (toInduced k G E (n + 3)).injective ?_⟩
  rw [toInduced_fibreBoundary, LinearEquiv.apply_symm_apply, hb]

/-- Families over `G'` with the equations of a transfer that start at a boundary are
homotopic to zero. -/
theorem exists_family_homotopy {p : E →* G} (hp : Function.Surjective p)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i)) (φ : G' →* G)
    (D : ∀ i, (Fin i → G') → FibreChain k G E (i + 2))
    (h₀ : ∀ g, ∃ c, fibreBoundary p 2 c = D 0 g)
    (hD : ∀ i g, fibreBoundary p (i + 2) (D (i + 1) g) =
      familyD φ (D i) g) :
    ∃ H : ∀ i, (Fin i → G') → FibreChain k G E (i + 3),
      (∀ g, fibreBoundary p 2 (H 0 g) = D 0 g) ∧
        ∀ i g, fibreBoundary p (i + 3) (H (i + 1) g) +
          familyD φ (H i) g = D (i + 1) g := by
  choose c hc using h₀
  let P : ∀ i, ((Fin i → G') → FibreChain k G E (i + 3)) → Prop := fun i H =>
    ∀ g, fibreBoundary p (i + 2)
      (D (i + 1) g - familyD φ H g) = 0
  have hP₀ : P 0 c := fun g => by
    rw [map_sub, hD, fibreBoundary_d, funext hc, sub_self]
  have step : ∀ i (H : {H // P i H}), ∃ H' : {H' // P (i + 1) H'}, ∀ g,
      fibreBoundary p (i + 3) (H'.1 g) =
        D (i + 1) g - familyD φ H.1 g := by
    intro i H
    choose H' hH' using fun g => exists_fibreBoundary_of_cycle hp hvan (H.2 g)
    refine ⟨⟨H', fun g => ?_⟩, hH'⟩
    rw [map_sub, hD, fibreBoundary_d, funext hH']
    have e : (fun x => D (i + 1) x - familyD φ H.1 x) =
        fun x => D (i + 1) x - (1 : k) • familyD φ H.1 x := funext fun x => by rw [one_smul]
    rw [e, ← familyD_sub_smul, familyD_familyD, smul_zero, sub_zero, sub_self]
  choose next hnext using step
  let T : ∀ i, {H // P i H} := fun i => Nat.rec ⟨c, hP₀⟩ (fun i H => next i H) i
  refine ⟨fun i => (T i).1, hc, fun i g => ?_⟩
  change fibreBoundary p (i + 3) ((next i (T i)).1 g) + _ = _
  rw [hnext, sub_add_cancel]

/-- The pull-back of a class in terms of cocycles. -/
theorem map_π {H K : Type u} [Group H] [Group K] (f : H →* K) {n : ℕ}
    (z : cocycles (Rep.trivial k K k) n) :
    ∃ z' : cocycles (Rep.trivial k H k) n,
      groupCohomology.map f (𝟙 (Rep.trivial k H k)) n (π _ n z) = π _ n z' ∧
        ∀ x, iCocycles (Rep.trivial k H k) n z' x = iCocycles (Rep.trivial k K k) n z (f ∘ x) := by
  refine ⟨cocyclesMap (A := Rep.trivial k K k) (B := Rep.trivial k H k) f
    (𝟙 (Rep.trivial k H k)) n z, ?_, fun x => ?_⟩
  · have h := ConcreteCategory.congr_hom (groupCohomology.π_map (A := Rep.trivial k K k)
      (B := Rep.trivial k H k) f (𝟙 (Rep.trivial k H k)) n) z
    exact h
  · have h := congrFun (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (cochainsMap (A := Rep.trivial k K k) (B := Rep.trivial k H k) f
        (𝟙 (Rep.trivial k H k))) n) z) x
    exact h

section Domain

variable {k G E G' E' : Type u} [CommRing k] [IsDomain k] [Group G] [Group E] [Group G'] [Group E']

/-- **Naturality of integration along the fibres.**  If `ψ` lies over `φ` and the value on the
pushed start of `T'` of a class that has a nonzero value on the start of `T` is `c` times that
value, the integral of the pull-back of a class is `c` times the pull-back of its integral. -/
theorem IsTransferIntegral.map_eq {p : E →* G} {p' : E' →* G'} (hp : Function.Surjective p)
    (e₂ : groupHomology (Rep.trivial k p.ker k) 2 ≃ₗ[k] k)
    (hvan : ∀ i, 3 ≤ i → Limits.IsZero (groupHomology (Rep.trivial k p.ker k) i))
    {φ : G' →* G} {ψ : E' →* E} (hψ : p.comp ψ = φ.comp p')
    {T : ∀ n, (Fin n → G) → FibreChain k G E (n + 2)}
    {T' : ∀ n, (Fin n → G') → FibreChain k G' E' (n + 2)}
    {ev : groupCohomology (Rep.trivial k E k) 2} {r c : k} (hr : r ≠ 0)
    (hv : IsFibreValue p ev (T 0 ![]) r)
    (hv' : IsFibreValue p' (groupCohomology.map ψ (𝟙 (Rep.trivial k E' k)) 2 ev) (T' 0 ![])
      (c * r))
    {n : ℕ} {a : groupCohomology (Rep.trivial k E k) (n + 2)}
    {b : groupCohomology (Rep.trivial k G k) n} {b' : groupCohomology (Rep.trivial k G' k) n}
    (h : IsTransferIntegral p T a b)
    (h' : IsTransferIntegral p' T' (groupCohomology.map ψ (𝟙 (Rep.trivial k E' k)) (n + 2) a) b') :
    b' = c • groupCohomology.map φ (𝟙 (Rep.trivial k G' k)) n b := by
  obtain ⟨hT, f, w, rfl, rfl, hw⟩ := h
  obtain ⟨f', hf', hf'x⟩ := map_π ψ f
  obtain ⟨w₁, hw₁, hw₁x⟩ := map_π φ w
  obtain ⟨w', hw'⟩ : ∃ w' : cocycles (Rep.trivial k G' k) n,
      ∀ g, iCocycles (Rep.trivial k G' k) n w' g =
        chainEval (iCocycles (Rep.trivial k E' k) (n + 2) f') (T' n g) := by
    obtain ⟨w', hw'⟩ := exists_cocycle_pullCochain p' (h'.1.transferHom_comm n) f'
    rw [pullCochain_transferHom] at hw'
    exact ⟨w', congrFun hw'⟩
  rw [hf'] at h'
  obtain rfl : π _ n w' = b' := IsTransferIntegral.unique ⟨h'.1, f', w', rfl, rfl, hw'⟩ h'
  let D : ∀ i, (Fin i → G') → FibreChain k G E (i + 2) := fun i g =>
    pushChain φ ψ (i + 2) (T' i g) - c • T i (φ ∘ g)
  have hA : ∀ i (g : Fin (i + 1) → G'), fibreBoundary p (i + 2)
      (pushChain φ ψ (i + 1 + 2) (T' (i + 1) g)) =
        familyD φ (fun x => pushChain φ ψ (i + 2) (T' i x)) g := fun i g => by
    rw [fibreBoundary_pushChain hψ, h'.1.2 i g, map_add, map_sum, pushChain_translate, familyD]
    simp only [map_smul]
  have hB : ∀ i (g : Fin (i + 1) → G'), fibreBoundary p (i + 2) (T (i + 1) (φ ∘ g)) =
      familyD φ (fun x => T i (φ ∘ x)) g := fun i g => by
    rw [hT.2 i, familyD]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [Fin.comp_contractNth _ _ (map_mul _)]
  have hD : ∀ i g, fibreBoundary p (i + 2) (D (i + 1) g) = familyD φ (D i) g := fun i g => by
    rw [map_sub, map_smul, hA, hB, familyD_sub_smul]
  obtain ⟨v, fv, hfv, hfr⟩ := hv
  obtain ⟨fv', hfv', hfv'x⟩ := map_π ψ fv
  have hval : chainEval (iCocycles (Rep.trivial k E k) 2 fv)
      (pushChain φ ψ 2 (T' 0 ![]) - c • T 0 ![]) = 0 := by
    obtain ⟨hz', f₂, hf₂, hr'⟩ := hv'
    have h1 : IsFibreValue p' (π _ 2 fv') (T' 0 ![])
        (chainEval (iCocycles (Rep.trivial k E' k) 2 fv') (T' 0 ![])) := ⟨hz', fv', rfl, rfl⟩
    have h2 : IsFibreValue p' (π _ 2 fv') (T' 0 ![]) (c * r) :=
      ⟨hz', f₂, by rw [hf₂, ← hfv, hfv'], hr'⟩
    rw [map_sub, map_smul, chainEval_pushChain, smul_eq_mul, hfr, sub_eq_zero, ← h1.unique h2]
    refine congrArg (fun F => chainEval F _) (funext fun x => ?_)
    exact (hfv'x x).symm
  obtain ⟨H, hH₀, hH⟩ := exists_family_homotopy hp hvan φ D (fun g => by
    rw [Subsingleton.elim g ![]]
    simp only [D, Subsingleton.elim (φ ∘ (![] : Fin 0 → G')) ![]]
    exact exists_fibreBoundary_eq hp e₂ fv v (by rw [hfr]; exact hr)
      (by rw [map_sub, map_smul, fibreBoundary_pushChain hψ, h'.1.1, hT.1, map_zero, smul_zero,
        sub_zero]) hval) hD
  rw [hw₁, ← map_smul]
  have hd : inhomogeneousCochains.d (Rep.trivial k E k) (n + 2)
      (iCocycles (Rep.trivial k E k) (n + 2) f) = 0 := TrivialCup.d_iCocycles f
  set F : (Fin (n + 2) → E) → k := iCocycles (Rep.trivial k E k) (n + 2) f with hF
  have hev : ∀ g, iCocycles (Rep.trivial k G' k) n w' g -
      iCocycles (Rep.trivial k G' k) n (c • w₁) g = chainEval F (D n g) := fun g => by
    simp only [D, map_sub, map_smul, chainEval_pushChain, smul_eq_mul, Pi.smul_apply, hw', hw₁x,
      hw]
    rw [show (fun x => F (ψ ∘ x)) = iCocycles (Rep.trivial k E' k) (n + 2) f' from
      funext fun x => (hf'x x).symm]
  cases n with
  | zero =>
    have e : w' = c • w₁ := by
      apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
      funext g
      rw [← sub_eq_zero, hev, ← hH₀, chainEval_fibreBoundary p, hd, chainEval_zero]
    rw [e]
  | succ i =>
    refine π_eq_of_sub_eq_d (fun g => chainEval F (H i g)) (funext fun g => ?_)
    refine (hev g).trans ?_
    rw [← hH, map_add, chainEval_fibreBoundary p, hd, chainEval_zero, zero_add,
      familyD, map_add, map_sum, chainEval_translate,
      inhomogeneousCochains.d_hom_apply]
    simp [Rep.trivial]

end Domain

end StableMappingClass
