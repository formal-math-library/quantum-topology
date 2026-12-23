/-
The orientations of nodal surfaces.
-/
import Canon.Lemmas.Supplements.CellularChains.Resolution
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Maps
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Swap

/-!
# The orientations of nodal surfaces

An order of the discs and annuli of a nodal surface, and one of its nodes, outgoing points and
annuli, orient its cohomology relative to the outgoing points.

## Main definitions

* `Supplements.IsNodalData.orientation`

## Main results

* `Supplements.IsNodalData.orientation_perm`: other orders change it by the signs of permutations.
* `Supplements.IsNodalData.orientation_map`: maps carry the orientations to each other, up to a sign
  for every node that they reverse.
-/

open Set DetCohomology StatementNotions.OpenModuli Matrix

noncomputable section

namespace Supplements

universe u

variable {N ι : Type u} [TopologicalSpace N] [Fintype ι] {p q : ℕ}

/-- The maps `u` and `w` number the components and the nodes, outgoing points and annuli. -/
structure IsOrder (comp : N → ι) (pt : ι → Option (N × Option N))
    (wind : ι → relCocycles (∅ : Set N)) (u : Fin p → ι) (w : Fin q → ι) : Prop where
  injective_left : Function.Injective u
  range_left : range u = range comp
  injective_right : Function.Injective w
  range_right : range w = {i | pt i ≠ none ∨ wind i ≠ 0}

namespace IsNodalData

variable {comp : N → ι} {pt : ι → Option (N × Option N)} {wind : ι → relCocycles (∅ : Set N)}
  (h : IsNodalData comp pt wind) {u : Fin p → ι} {w : Fin q → ι}
include h

/-- The resolution for an order of the items. -/
def res (hO : IsOrder comp pt wind u w) : Res (nodalCoboundary pt) :=
  ⟨h.approx u hO.injective_right hO.range_right,
    h.isQuis_approx hO.injective_left hO.range_left _ _⟩

/-- The orientation that an order of the items gives. -/
def orientation (hO : IsOrder comp pt wind u w) :
    StatementNotions.OpenModuli.Orientation (nodalCoboundary pt) where
  toLine := (detLineEquiv (h.res hO)).symm (1 : ℤ)
  exists_isUnit := ⟨h.res hO, by
    rw [show ((detLineEquiv (h.res hO)).symm (1 : ℤ)).1 (h.res hO) = 1 from
      (detLineEquiv (h.res hO)).apply_symm_apply 1]
    exact isUnit_one⟩

theorem orientation_apply (hO : IsOrder comp pt wind u w) :
    (h.orientation hO).toLine.1 (h.res hO) = 1 :=
  (detLineEquiv (h.res hO)).apply_symm_apply (1 : ℤ)

/-- Renumbering the items multiplies by the signs of the permutations. -/
theorem orientation_perm {p' q' : ℕ} {u' : Fin p' → ι} {w' : Fin q' → ι}
    (hO : IsOrder comp pt wind u w) (hO' : IsOrder comp pt wind u' w') (σ₀ : Fin p' ≃ Fin p)
    (σ₁ : Fin q' ≃ Fin q) (h₀ : p = p') (h₁ : q = q') (hσ₀ : ∀ k, u (σ₀ k) = u' k)
    (hσ₁ : ∀ k, w (σ₁ k) = w' k) :
    (h.orientation hO).toLine = ((Equiv.Perm.sign (σ₀.trans (finCongr h₀)) *
      Equiv.Perm.sign (σ₁.trans (finCongr h₁)) : ℤˣ) : ℤ) • (h.orientation hO').toLine := by
  have hc : ∀ {n m : ℕ} {M : Type u} [AddCommGroup M] (σ : Fin m ≃ Fin n) (f : Fin n → M)
      (g : Fin m → M) (_ : ∀ k, f (σ k) = g k) (x : Fin n → ℤ),
      ofColumns (R := ℤ) g (x ∘ σ) = ofColumns f x := fun σ f g hg x => by
    rw [ofColumns_apply, ofColumns_apply, ← σ.sum_comp]
    simp only [hg, Function.comp_apply]
  refine detLine_ext (h.res hO') ?_
  rw [detLine_apply_perm (h.orientation hO).toLine (a := h.res hO) (b := h.res hO') σ₀ σ₁ h₀ h₁ ?_
    (hc σ₀ _ _ fun k => by rw [hσ₀]) (hc σ₁ _ _ fun k => by rw [hσ₁]), h.orientation_apply hO]
  · change _ = _ * (h.orientation hO').toLine.1 (h.res hO')
    rw [h.orientation_apply hO']
    push_cast
    rfl
  · have : ∀ a b, jump (pt (w' a)) (indicatorOf comp (u' b)) =
        jump (pt (w (σ₁ a))) (indicatorOf comp (u (σ₀ b))) := fun a b => by rw [hσ₀, hσ₁]
    exact funext fun a => funext fun b => this a b

omit h in
theorem sum_order {M : Type*} [AddCommMonoid M] (hO : IsOrder comp pt wind u w) {f : ι → M}
    (hf : ∀ i, pt i = none → f i = 0) : ∑ a, f (w a) = ∑ i, f i :=
  Fintype.sum_of_injective w hO.injective_right _ _ (fun i hi => hf i (by_contra fun h =>
    hi (hO.range_right.ge (.inl h)))) fun _ => rfl

/-- A map between nodal surfaces that respects the items up to the signs `s`. -/
theorem orientation_map {N' ι' : Type u} [TopologicalSpace N'] [Fintype ι'] {comp' : N' → ι'}
    {pt' : ι' → Option (N' × Option N')} {wind' : ι' → relCocycles (∅ : Set N')}
    (h' : IsNodalData comp' pt' wind') (F : N → N') (e : ι ≃ ι') (s : ι → ℤˣ)
    {φ : Square (nodalCoboundary pt') (nodalCoboundary pt)} (hφ : φ.IsQuis)
    (hφ₀ : ∀ f, (φ.φ₀ f).1 = f.1 ∘ F) (hφ₁ : ∀ g, φ.φ₁ (pathDiff g) = pathDiff (g ∘ F))
    (hcomp : ∀ n, comp' (F n) = e (comp n)) (hpt : ∀ i, pt i = none ↔ pt' (e i) = none)
    (hjump : ∀ i f, jump (pt i) (f ∘ F) = s i * jump (pt' (e i)) f)
    (hwind : ∀ i, φ.φ₁ (wind' (e i)) = (s i : ℤ) • wind i) (hO : IsOrder comp pt wind u w)
    (hO' : IsOrder comp' pt' wind' (e ∘ u) (e ∘ w)) :
    ((h'.orientation hO').map hφ).toLine =
      ((∏ a, s (w a) : ℤˣ) : ℤ) • (h.orientation hO).toLine := by
  classical
  have hss : ∀ i, (s i : ℤ) * s i = 1 := fun i => by rw [← Units.val_mul, Int.units_mul_self]; rfl
  -- the difference of the functions at a special point
  let g : ι → N → ℤ := fun i => spot (pt' (e i)) ∘ F - (s i : ℤ) • spot (pt i)
  have hg : ∀ i, g i ∈ nodalFunctions pt := by
    refine fun i => mem_nodalFunctions.2 fun j => ?_
    by_cases hj : pt j = none
    · rw [hj]
      rfl
    · rw [map_sub, map_smul, hjump, h.jump_spot hj, h'.jump_spot (fun h => hj ((hpt j).2 h))]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [if_neg hij, if_neg (e.injective.ne hij)]
        simp
  let k : (Fin q → ℤ) →ₗ[ℤ] nodalFunctions pt := ofColumns fun a => -⟨g (w a), hg (w a)⟩
  have hind : ∀ v, indicatorOf comp' (e v) ∘ F = indicatorOf comp v := fun v => funext fun n => by
    simp [indicatorOf, hcomp]
  have hJ : ∀ i v, jump (pt' (e i)) (indicatorOf comp' (e v)) =
      s i * jump (pt i) (indicatorOf comp v) := fun i v => by
    rw [← hind, hjump, ← mul_assoc, hss, one_mul]
  let D : Matrix (Fin q) (Fin p) ℤ := .of fun a b => jump (pt (w a)) (indicatorOf comp (u b))
  let D' : Matrix (Fin q) (Fin p) ℤ :=
    .of fun a b => jump (pt' (e (w a))) (indicatorOf comp' (e (u b)))
  let S : Matrix (Fin q) (Fin q) ℤ := diagonal fun a => s (w a)
  have hSS : S * S = 1 := by simp [S, diagonal_mul_diagonal, hss]
  have hD : D * (1 : Matrix (Fin p) (Fin p) ℤ) = S * D' := by
    ext a b
    simp only [Matrix.mul_one, S, D, D', diagonal_mul, of_apply, hJ, ← mul_assoc, hss, one_mul]
  -- the square in degree `0`
  have h₀ : ofColumns (R := ℤ) (fun b => h.column (u b)) =
      φ.φ₀ ∘ₗ ofColumns (fun b => h'.column (e (u b))) + k ∘ₗ toLin' D' := by
    refine ext_single fun b => Subtype.ext ?_
    have hk : k (toLin' D' (Pi.single b 1)) = ∑ i, (s i * jump (pt i) (indicatorOf comp (u b))) •
        (-⟨g i, hg i⟩ : nodalFunctions pt) := by
      rw [toLin'_apply, mulVec_single_one, ofColumns_apply, ← sum_order hO fun i hi => ?_]
      · simp only [D', hJ, col_apply, of_apply]
      · rw [hi, show jump (none : Option (N × Option N)) _ = 0 from rfl, mul_zero, zero_smul]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hk, ofColumns_single,
      ofColumns_single]
    change indicatorOf comp (u b) + ∑ j, jump (pt j) (indicatorOf comp (u b)) • spot (pt j) =
      (φ.φ₀ (h'.column (e (u b)))).1 + _
    rw [hφ₀]
    change _ = (indicatorOf comp' (e (u b)) +
      ∑ j, jump (pt' j) (indicatorOf comp' (e (u b))) • spot (pt' j)) ∘ F + _
    rw [← e.sum_comp, AddSubmonoidClass.coe_finsetSum]
    funext n
    simp only [hJ, g, Pi.add_apply, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, SetLike.val_smul, NegMemClass.coe_neg, Pi.neg_apply, Pi.sub_apply, add_assoc,
      ← Finset.sum_add_distrib]
    rw [show indicatorOf comp' (e (u b)) (F n) = _ from congrFun (hind (u b)) n]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination -(jump (pt i) (indicatorOf comp (u b)) * spot (pt i) n) * hss i
  -- the square in degree `1`
  have h₁ : ofColumns (R := ℤ) (fun a => rowCocycle pt wind (w a)) ∘ₗ toLin' S =
      φ.φ₁ ∘ₗ ofColumns (fun a => rowCocycle pt' wind' (e (w a))) + nodalCoboundary pt ∘ₗ k := by
    refine ext_single fun a => ?_
    have hS : toLin' S (Pi.single a 1) = (s (w a) : ℤ) • Pi.single a 1 := by
      rw [toLin'_apply, diagonal_mulVec_single, ← Pi.single_smul, smul_eq_mul]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hS,
      map_smul, ofColumns_single, ofColumns_single, ofColumns_single, rowCocycle, rowCocycle,
      map_add, hφ₁, hwind, map_neg, smul_add]
    change _ = _ - pathDiff (g (w a))
    rw [map_sub, map_smul]
    abel
  have hl : Approx.IsLift ((h'.res hO').push hφ).1 (h.res hO).1
      (⟨1, S, hD⟩ : TwoTerm.Hom ⟨p, q, D'⟩ ⟨p, q, D⟩) k := by
    refine ⟨fun x => ?_, fun y => LinearMap.congr_fun h₁ y⟩
    exact (congrArg (ofColumns fun b => h.column (u b)) (one_mulVec x)).trans
      (LinearMap.congr_fun h₀ x)
  have hω : 1 = TwoTerm.Hom.det (⟨1, S, hD⟩ : TwoTerm.Hom ⟨p, q, D'⟩ ⟨p, q, D⟩) *
      (h.orientation hO).toLine.1 ((h'.res hO').push hφ) :=
    (h.orientation_apply hO).symm.trans ((h.orientation hO).toLine.2 _ _ _ _ hl)
  rw [det_of_mul_eq_one hD (one_mul 1) hSS, det_one, one_mul, det_diagonal] at hω
  refine detLine_ext ((h'.res hO').push hφ) ?_
  have h₂ : ((h'.orientation hO').map hφ).toLine.1 ((h'.res hO').push hφ) = 1 :=
    (congrArg (fun ω => ω.1 (h'.res hO')) (Orientation.detLineMap_map hφ (h'.orientation hO'))).trans
      (h'.orientation_apply hO')
  rw [h₂, hω]
  push_cast
  rfl

end IsNodalData

end Supplements
