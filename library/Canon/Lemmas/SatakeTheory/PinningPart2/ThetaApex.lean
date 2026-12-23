import Canon.Lemmas.SatakeTheory.PinningPart2.RestrictedClass
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaRank

/-!
# Lifting classes over a stratification with an apex

Let an object `A` live on a closed union of strata with a least stratum, the apex. Suppose that
on the other strata the extensions of `A` live in one parity and composition with a class `v` out
of `B` is surjective, and that as many classes out of `B` as those strata have extensions are
detected by pairing and pair to zero with the apex. Then restriction to the apex is injective on
extensions, so the apex has the parity of `A`, and composition with the restriction of `v` is
surjective on the whole union as soon as `v` pairs non-trivially in the top degree.

This is the base of the induction for a quasi-minuscule Schubert variety, whose apex is the only
point outside the open orbit.

## Main results

* `LanglandsStatement.Strata.injective_restr_apex`
* `LanglandsStatement.Strata.parity_and_surjective_apex`
* `LanglandsStatement.Strata.surjective_restrictedClass_comp_of_apex`
-/

noncomputable section

universe s t u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Module
open LanglandsSatake

namespace LanglandsStatement.Strata

attribute [local instance] SheafOfModules.hasExt

variable {k : Type t} [Field k] {X : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  {Λ : Type s} [PartialOrder Λ]

/-- Restricting a class to a closed subset, before and after. -/
theorem comp_restrictToClosed_eq {Z : Set X} (hZ : IsClosed Z) {B A : SheafOfModules.{u} R}
    {p : ℕ} (v : Ext B A p) :
    v.comp (Ext.mk₀ (restrictToClosed A hZ)) (add_zero p) =
      (Ext.mk₀ (restrictToClosed B hZ)).comp (restrictedClass hZ.isLocallyClosed v)
        (zero_add p) := by
  have := SheafOfModules.isGrothendieckAbelian R
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero (R := R) hZ.isLocallyClosed
  let η : 𝟭 (SheafOfModules.{u} R) ⟶ extendByZero hZ.isLocallyClosed :=
    { app := fun M => restrictToClosed M hZ
      naturality := fun _ _ f => restrictToClosed_naturality f hZ }
  have h := ExtExternal.mapExactFunctor_naturality η v
  rwa [mapExactFunctor_id_of_enoughInjectives] at h

variable (S : Strata X Λ) (Y : SheafOfModules.{u} R)

/-- A least stratum is closed, and has the extensions of its closed union. -/
theorem bijective_incl_apex (M : SheafOfModules.{u} R) {a : Λ} (ha : IsMin a)
    (h : Maximal (· ∈ LowerSet.Iic a) a) (q : ℕ) :
    Function.Bijective (extPrecomp (k := k) (S.incl M h) Y q) := by
  have he : (LowerSet.Iic a).erase a = ⊥ := by
    refine SetLike.coe_injective (Set.eq_empty_of_forall_notMem fun b hb => ?_)
    exact hb.2 (ha hb.1)
  have hz : ∀ m (z : Ext ((S.toExtStratification M).closedObj ((LowerSet.Iic a).erase a)) Y m),
      z = 0 := fun m z => by
    rw [← Ext.mk₀_id_comp z, (he ▸ (S.toExtStratification M).isZero_bot :
      IsZero ((S.toExtStratification M).closedObj ((LowerSet.Iic a).erase a))).eq_of_src
        (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := (S.toExtStratification M).exists_restr_comp_eq Y h x hx
    rw [hz q y]
    exact Ext.comp_zero _ _ _ _ _
  · exact Ext.contravariant_sequence_exact₁ ((S.toExtStratification M).shortExact h) Y x
      (add_comm 1 q) (hz _ _)

/-- Restrictions to closed subsets compose. -/
theorem restrictToClosed_restr (M : SheafOfModules.{u} R) {C D : LowerSet Λ} (h : D ≤ C) :
    restrictToClosed M (S.isClosed_closedUnion C) ≫ S.restr M h =
      restrictToClosed M (S.isClosed_closedUnion D) :=
  IsCanonical.restrictToClosed_comp _ _ (S.closedUnion_mono h) (S.isCanonical_restr M h)

variable [Finite Λ] {B A : SheafOfModules.{u} R} {C : LowerSet Λ}
  (hA : IsIso (restrictToClosed A (S.isClosed_closedUnion C))) {a₀ : Λ}
  (hlt : LowerSet.Iic a₀ < C) {n : ℕ} (τ : Ext B Y n →ₗ[k] k)
  (V : ∀ r, Submodule k (Ext B A r))
  (hV : ∀ r q (hrq : r + q = n), ∀ x ∈ V r,
    ∀ ψ : Ext ((extendByZero (S.isClosed_closedUnion (LowerSet.Iic a₀)).isLocallyClosed).obj A) Y q,
      x.comp ((Ext.mk₀ (restrictToClosed A (S.isClosed_closedUnion (LowerSet.Iic a₀)))).comp ψ
        (zero_add q)) hrq = 0)
  (hnd : ∀ r q (hrq : r + q = n), ∀ x ∈ V r, (∀ β : Ext A Y q, τ (x.comp β hrq) = 0) → x = 0)
  (hfin : ∀ q, ∀ a ∈ C, a ∉ LowerSet.Iic a₀ →
    Module.Finite k (Ext ((extendByZero (S.isLocallyClosed a)).obj A) Y q))
  (hzero : ∀ q, n < q → ∀ a ∈ C, a ∉ LowerSet.Iic a₀ →
    Subsingleton (Ext ((extendByZero (S.isLocallyClosed a)).obj A) Y q))
  (hcount : ∑ q ∈ Finset.range (n + 1), (∑ᶠ a ∈ (C : Set Λ) \ LowerSet.Iic a₀,
      finrank k (Ext ((extendByZero (S.isLocallyClosed a)).obj A) Y q)) ≤
    ∑ r ∈ Finset.range (n + 1), finrank k (V r))

include hA hlt hV hnd hfin hzero hcount in
/-- **Restriction to the apex is injective on extensions.** -/
theorem injective_restr_apex (q : ℕ) :
    Function.Injective (extPrecomp (k := k)
      (restrictToClosed A (S.isClosed_closedUnion (LowerSet.Iic a₀))) Y q) := by
  let r := restrictToClosed A (S.isClosed_closedUnion C)
  have hinj := (S.toExtStratification A).injective_restr_of_pairing Y hlt τ
    (fun i => (V i).map (Ext.postcompOfLinear (Ext.mk₀ r) k B (add_zero i)))
    (fun i j hij x hx ψ => by
      obtain ⟨x, hx, rfl⟩ := hx
      refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).trans ?_
      refine (congrArg (fun z => x.comp z hij) ?_).trans (hV i j hij x hx ψ)
      rw [← S.restrictToClosed_restr A hlt.le, ← Ext.mk₀_comp_mk₀]
      exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm)
    (fun i j hij x hx h => by
      obtain ⟨x, hx, rfl⟩ := hx
      refine (congrArg _ (hnd i j hij x hx fun β => ?_)).trans (map_zero _)
      have h' := h ((Ext.mk₀ (inv r)).comp β (zero_add j))
      change τ ((x.comp (Ext.mk₀ r) (add_zero i)).comp
        ((Ext.mk₀ (inv r)).comp β (zero_add j)) hij) = 0 at h'
      rwa [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id,
        Ext.mk₀_id_comp] at h')
    hfin hzero (hcount.trans (Finset.sum_le_sum fun i _ => le_of_eq
      ((Submodule.equivMapOfInjective _ (fun x y h => by
        have h' := congrArg (fun z => Ext.comp z (Ext.mk₀ (inv r)) (add_zero i)) h
        change (x.comp (Ext.mk₀ r) (add_zero i)).comp (Ext.mk₀ (inv r)) (add_zero i) =
          (y.comp (Ext.mk₀ r) (add_zero i)).comp (Ext.mk₀ (inv r)) (add_zero i) at h'
        rwa [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero,
          Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id, Ext.comp_mk₀_id] at h')
          (V i)).finrank_eq))) q
  have hr : Function.Injective (extPrecomp (k := k) r Y q) := fun x y h => by
    have h' := congrArg (fun z => (Ext.mk₀ (inv r)).comp z (zero_add q)) h
    simpa [extPrecomp] using h'
  intro x y h
  refine hinj (hr ?_)
  rw [← S.restrictToClosed_restr A hlt.le] at h
  exact (Ext.mk₀_comp_mk₀_assoc _ _ _).trans (h.trans (Ext.mk₀_comp_mk₀_assoc _ _ _).symm)

variable (e : ℕ) {p : ℕ} (v : Ext B A p) (hpar : ∀ q, Odd (q + e) → Subsingleton (Ext A Y q))
  (hstr : ∀ a ∈ C, a ∉ LowerSet.Iic a₀ →
    (∀ q, Odd (q + e) → Subsingleton (Ext ((extendByZero (S.isLocallyClosed a)).obj A) Y q)) ∧
      ∀ q r (hqr : p + q = r), Function.Surjective
        fun b : Ext ((extendByZero (S.isLocallyClosed a)).obj A) Y q =>
          (restrictedClass (S.isLocallyClosed a) v).comp b hqr)
  (hmin : IsMin a₀)
  (hpoint : ∀ r, r ≠ n → Subsingleton (Ext ((extendByZero (S.isLocallyClosed a₀)).obj B) Y r))
  (hpoint' : finrank k (Ext ((extendByZero (S.isLocallyClosed a₀)).obj B) Y n) ≤ 1)
  [Module.Finite k (Ext ((extendByZero (S.isLocallyClosed a₀)).obj B) Y n)]
  {q₀ : ℕ} (hq₀ : p + q₀ = n) (htop : ∃ β : Ext A Y q₀, v.comp β hq₀ ≠ 0)
  (htop₀ : ∀ a ∈ C, a ∉ LowerSet.Iic a₀ →
    Subsingleton (Ext ((extendByZero (S.isLocallyClosed a)).obj A) Y q₀))

include hA hlt hV hnd hfin hzero hcount hpar hmin hpoint hpoint' hq₀ htop htop₀ in
/-- **The apex**: it has the parity of `A`, and classes lift there. -/
theorem parity_and_surjective_apex :
    (∀ i, Odd (i + e) →
      Subsingleton (Ext ((extendByZero (S.isLocallyClosed a₀)).obj A) Y i)) ∧
    ∀ q r (hqr : p + q = r), Function.Surjective
      fun b : Ext ((extendByZero (S.isLocallyClosed a₀)).obj A) Y q =>
        (restrictedClass (S.isLocallyClosed a₀) v).comp b hqr := by
  have hm : Maximal (· ∈ LowerSet.Iic a₀) a₀ := ⟨le_rfl, fun b hb _ => hb⟩
  let r₀ := restrictToClosed A (S.isClosed_closedUnion (LowerSet.Iic a₀))
  have hrA := S.injective_restr_apex Y hA hlt τ V hV hnd hfin hzero hcount
  -- the apex has the parity of `A`
  have hpar₀ : ∀ i, Odd (i + e) →
      Subsingleton (Ext ((extendByZero (S.isLocallyClosed a₀)).obj A) Y i) := fun i hi => by
    have := hpar i hi
    have := (hrA i).subsingleton
    exact (S.bijective_incl_apex (k := k) Y A hmin hm i).2.subsingleton
  -- the top class is non-zero at the apex
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Ext ((extendByZero (S.isLocallyClosed a₀)).obj A) Y q₀,
      (restrictedClass (S.isLocallyClosed a₀) v).comp ψ hq₀ ≠ 0 := by
    obtain ⟨β, hβ⟩ := htop
    let rC := restrictToClosed A (S.isClosed_closedUnion C)
    obtain ⟨γ, hγ⟩ : ∃ γ : Ext ((extendByZero
        (S.isClosed_closedUnion (LowerSet.Iic a₀)).isLocallyClosed).obj A) Y q₀,
        (Ext.mk₀ (S.restr A hlt.le)).comp γ (zero_add q₀) =
          (Ext.mk₀ (inv rC)).comp β (zero_add q₀) :=
      (S.toExtStratification A).surjective_restr_of_subsingleton (k := k) Y hlt q₀ htop₀ _
    refine ⟨extPrecomp (k := k) (S.incl A hm) Y q₀ γ, fun h0 => hβ ?_⟩
    obtain ⟨η, hη⟩ := S.exists_natural_incl (R := R) hm
    have h1 : (restrictedClass (S.isClosed_closedUnion (LowerSet.Iic a₀)).isLocallyClosed v).comp γ
        hq₀ = 0 := by
      refine (S.bijective_incl_apex (k := k) Y B hmin hm n).1 ?_
      rw [map_zero, ← h0]
      change (Ext.mk₀ (S.incl B hm)).comp
          ((restrictedClass (S.isClosed_closedUnion (LowerSet.Iic a₀)).isLocallyClosed v).comp γ
            hq₀)
          (zero_add n) =
        (restrictedClass (S.isLocallyClosed a₀) v).comp
          ((Ext.mk₀ (S.incl A hm)).comp γ (zero_add q₀)) hq₀
      rw [← Ext.comp_assoc_of_second_deg_zero, hη, hη, restrictedClass_comp _ _ η v,
        Ext.comp_assoc _ _ _ (zero_add p) hq₀ (by omega)]
    have hγ' : β = (Ext.mk₀ r₀).comp γ (zero_add q₀) := by
      rw [show r₀ = _ from (S.restrictToClosed_restr A hlt.le).symm, ← Ext.mk₀_comp_mk₀,
        Ext.comp_assoc_of_second_deg_zero, hγ, Ext.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id,
        Ext.mk₀_id_comp]
    rw [hγ', ← Ext.comp_assoc_of_second_deg_zero, comp_restrictToClosed_eq,
      Ext.comp_assoc _ _ _ (zero_add p) hq₀ (by omega), h1, Ext.comp_zero]
  refine ⟨hpar₀, fun i j hij x => ?_⟩
  by_cases hj : j = n
  · subst hj
    obtain rfl : i = q₀ := by omega
    have h1 : finrank k (Ext ((extendByZero (S.isLocallyClosed a₀)).obj B) Y j) = 1 :=
      le_antisymm hpoint' ((Module.finrank_pos_iff_exists_ne_zero).2 ⟨_, hψ⟩)
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1 hψ x
    exact ⟨c • ψ, Ext.comp_smul _ ψ hij c⟩
  · have := hpoint j hj
    exact ⟨0, Subsingleton.elim _ _⟩

include hA hlt hV hnd hfin hzero hcount hpar hstr hmin hpoint hpoint' hq₀ htop htop₀ in
/-- **Classes lift over an apex.** -/
theorem surjective_restrictedClass_comp_of_apex {q r : ℕ} (hqr : p + q = r) :
    Function.Surjective
      fun b : Ext ((extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj A) Y q =>
        (restrictedClass (S.isClosed_closedUnion C).isLocallyClosed v).comp b hqr := by
  have h := S.parity_and_surjective_apex Y hA hlt τ V hV hnd hfin hzero hcount e v hpar hmin hpoint
    hpoint' hq₀ htop htop₀
  refine S.surjective_restrictedClass_comp Y e v C (fun a ha => ?_) (fun a ha => ?_) hqr <;>
    by_cases ha₀ : a ∈ LowerSet.Iic a₀
  · obtain rfl : a = a₀ := le_antisymm ha₀ (hmin ha₀)
    exact h.1
  · exact (hstr a ha ha₀).1
  · obtain rfl : a = a₀ := le_antisymm ha₀ (hmin ha₀)
    exact h.2
  · exact (hstr a ha ha₀).2

end LanglandsStatement.Strata

end
