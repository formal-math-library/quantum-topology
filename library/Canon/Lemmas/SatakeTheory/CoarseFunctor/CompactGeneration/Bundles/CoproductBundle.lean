import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.Comparison
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.LineForm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.LocalForm

/-!
# The good bundles over a point over two points

The good bundles of two points of the gerbe, with frames of any twists and generators of the roots,
are isomorphic over each point over both of them, with the actions of the derivations.

## Main results

* `SatakeTheory.CoarseFunctor.GoodBundle.exists_equiv_of_hom`: families with a common pull-back.
* `SatakeTheory.CoarseFunctor.GoodBundle.exists_equiv_of_points`: points of the gerbe.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open HopfAlgebra (AffineTorsor IsSelfPairing)

namespace SatakeTheory.CoarseFunctor

/-- Extensions of scalars of two connections that are isomorphic with their actions. -/
theorem exists_equiv_of_lie {A S B L₁ L₂ L E₁ E₂ M M' : Type*} [CommRing A] [CommRing S]
    [CommRing B] [Algebra A B] [Algebra S B] [AddCommGroup E₁] [Module A E₁] [AddCommGroup E₂]
    [Module S E₂] [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M'] [LieRing L₁]
    [LieRing L₂] [LieRing L] [LieRingModule L₁ E₁] [LieRingModule L₂ E₂] [LieRingModule L M]
    [LieRingModule L M'] {β : L → B → B} {R₁ : L₁ → L → Prop} {R₂ : L₂ → L → Prop}
    (e₁ : B ⊗[A] E₁ ≃ₗ[B] M) (he₁ : ∀ x z, R₁ x z → ∀ r t,
      ⁅z, e₁ (r ⊗ₜ t)⁆ = e₁ (β z r ⊗ₜ t + r ⊗ₜ ⁅x, t⁆))
    (e₂ : B ⊗[S] E₂ ≃ₗ[B] M') (he₂ : ∀ x z, R₂ x z → ∀ r t,
      ⁅z, e₂ (r ⊗ₜ t)⁆ = e₂ (β z r ⊗ₜ t + r ⊗ₜ ⁅x, t⁆))
    (e : M ≃ₗ[B] M') (he : ∀ (z : L) t, e ⁅z, t⁆ = ⁅z, e t⁆) :
    ∃ f : B ⊗[A] E₁ ≃ₗ[B] B ⊗[S] E₂, ∀ x y z, R₁ x z → R₂ y z →
      ∀ D : B ⊗[S] E₂ →+ B ⊗[S] E₂, (∀ r t, D (r ⊗ₜ t) = β z r ⊗ₜ t + r ⊗ₜ ⁅y, t⁆) →
        ∀ r t, D (f (r ⊗ₜ t)) = f (β z r ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
  refine ⟨e₁ ≪≫ₗ e ≪≫ₗ e₂.symm, fun x y z hx hy D hD r t ↦ e₂.injective ?_⟩
  have h : ∀ s, e₂ (D s) = ⁅z, e₂ s⁆ := fun s ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul r t => rw [hD, he₂ y z hy]
    | add s t hs ht => rw [map_add, map_add, map_add, lie_add, hs, ht]
  rw [h]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [← he, he₁ x z hx]

namespace GoodBundle

attribute [local instance] AffineTorsor.rowsModule

open FamilyDerivation (ofSource ofTarget)

section Families

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {A S B : Type u} [CommRing A] [Algebra k A] [CommRing S] [Algebra k S]
  [CommRing B] [Algebra k B] {T₁ : TwoChartTorsor H C A} {T₂ : TwoChartTorsor H C S}
  {T : TwoChartTorsor H C B} {a a' : ℕ} {m m' : ℤ} {v : Fin a → T₁.P₀.rows c × T₁.P₁.rows c}
  {v' : Fin a' → T₂.P₀.rows c × T₂.P₁.rows c}

/-- **The good bundles of two families with a common pull-back** are isomorphic over it, with the
actions of related derivations. -/
theorem exists_equiv_of_hom [Infinite k] (hc : FDComod.IsComatrix (k := k) c)
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) [Algebra A B] [IsScalarTower k A B]
    [Algebra S B] [IsScalarTower k S B] {f : A →ₐ[k] B} (hf : IsScalarTower.toAlgHom k A B = f)
    {g : S →ₐ[k] B} (hg : IsScalarTower.toAlgHom k S B = g) (i : TwoChartTorsor.Hom f T₁ T)
    (j : TwoChartTorsor.Hom g T₂ T) (hT₁ : Function.Surjective (T₁.cech c m))
    (hv : T₁.IsFrame c m v) (hT₂ : Function.Surjective (T₂.cech c m')) (hv' : T₂.IsFrame c m' v')
    {χ₁ : closedForms A (Atiyah T₁)} {χ₂ : closedForms S (Atiyah T₂)}
    {χ χ' : closedForms B (Atiyah T)} {u : B} (hu : IsUnit u)
    (hχ : ∀ z : Atiyah T, z.base u = (χ'.1 z - χ.1 z) * u)
    (hχ₁ : ∀ (x : Atiyah T₁) (z : Atiyah T), ofSource i x = ofTarget i z → f (χ₁.1 x) = χ.1 z)
    (hχ₂ : ∀ (x : Atiyah T₂) (z : Atiyah T), ofSource j x = ofTarget j z → g (χ₂.1 x) = χ'.1 z)
    (I : Ideal C.A₀) (p : ℤ) (l q : ℕ) :
    ∃ e : B ⊗[A] GoodBundle hv χ₁ I p l q ≃ₗ[B] B ⊗[S] GoodBundle hv' χ₂ I p l q,
      ∀ (x : Atiyah T₁) (y : Atiyah T₂) (z : Atiyah T), ofSource i x = ofTarget i z →
        ofSource j y = ofTarget j z → ∀ D : B ⊗[S] GoodBundle hv' χ₂ I p l q →+
          B ⊗[S] GoodBundle hv' χ₂ I p l q,
          (∀ r t, D (r ⊗ₜ t) = z.base r ⊗ₜ t + r ⊗ₜ ⁅y, t⁆) →
            ∀ r t, D (e (r ⊗ₜ t)) = e (z.base r ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
  subst hf hg
  have h₁ := exists_baseChangeEquiv hc i hv (i.isFrame hc hT₁ hv) χ₁ χ I p l q
  have h₂ := exists_baseChangeEquiv hc j hv' (j.isFrame hc hT₂ hv') χ₂ χ' I p l q
  have h₃ := exists_linearEquiv hc hσ (i.surjective_cech hc hT₁) (i.isFrame hc hT₁ hv)
    (j.surjective_cech hc hT₂) (j.isFrame hc hT₂ hv') hu hχ I p l q
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  obtain ⟨e, he⟩ := h₃
  have h₄ := exists_equiv_of_lie (β := fun z : Atiyah T ↦ z.base)
    (R₁ := fun x z ↦ ofSource i x = ofTarget i z) (R₂ := fun x z ↦ ofSource j x = ofTarget j z) e₁
    (fun x z hx ↦ he₁ x z hx (hχ₁ x z hx)) e₂ (fun x z hx ↦ he₂ x z hx (hχ₂ x z hx)) e he
  exact h₄

end Families

section Gerbe

open LanglandsStatement
open Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {w b d : SquareRootPoint L}
  {W : Restriction C w.point} {B : Restriction C b.point} (D : Restriction C d.point)
  {a a' : ℕ} {m m' : ℤ} {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c}
  {v' : Fin a' → B.family.P₀.rows c × B.family.P₁.rows c} {δ : w.root} {δ' : b.root}

/-- **The good bundles of two points of the gerbe** are isomorphic over a point over both, with the
actions of related derivations. -/
theorem exists_equiv_of_points (hc : FDComod.IsComatrix (k := k) c)
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) (i : w ⟶ d) (j : b ⟶ d)
    [Algebra w.point.algebra d.point.algebra] [IsScalarTower k w.point.algebra d.point.algebra]
    [Algebra b.point.algebra d.point.algebra] [IsScalarTower k b.point.algebra d.point.algebra]
    (hi : IsScalarTower.toAlgHom k w.point.algebra d.point.algebra = i.point.map.hom)
    (hj : IsScalarTower.toAlgHom k b.point.algebra d.point.algebra = j.point.map.hom)
    (hW : Function.Surjective (W.family.cech c m)) (hv : W.family.IsFrame c m v)
    (hB : Function.Surjective (B.family.cech c m')) (hv' : B.family.IsFrame c m' v')
    (hδ : Submodule.span ((bunStack X _).p.obj w.point) {δ} = ⊤)
    (hδ' : Submodule.span ((bunStack X _).p.obj b.point) {δ'} = ⊤)
    (I : Ideal C.toTwoChartCurve.A₀) (p : ℤ) (l q : ℕ) :
    ∃ e : d.point.algebra ⊗[w.point.algebra] GoodBundle hv (rootForm W hδ) I p l q
        ≃ₗ[d.point.algebra]
        d.point.algebra ⊗[b.point.algebra] GoodBundle hv' (rootForm B hδ') I p l q,
      ∀ (x : Atiyah W.family) (y : Atiyah B.family) (z : Atiyah D.family),
        ofSource (W.hom D i.point) x = ofTarget (W.hom D i.point) z →
        ofSource (B.hom D j.point) y = ofTarget (B.hom D j.point) z →
        ∀ E : d.point.algebra ⊗[b.point.algebra] GoodBundle hv' (rootForm B hδ') I p l q →+
          d.point.algebra ⊗[b.point.algebra] GoodBundle hv' (rootForm B hδ') I p l q,
          (∀ r t, E (r ⊗ₜ t) = z.base r ⊗ₜ t + r ⊗ₜ ⁅y, t⁆) →
            ∀ r t, E (e (r ⊗ₜ t)) = e (z.base r ⊗ₜ t + r ⊗ₜ ⁅x, t⁆) := by
  have h := Presentation.exists_units_smul_eq (span_root_eq_top i hδ) (span_root_eq_top j hδ')
  obtain ⟨u, hu⟩ := h
  exact exists_equiv_of_hom hc hσ hi hj (W.hom D i.point) (B.hom D j.point) hW hv hB hv' u.isUnit
    (fun z ↦ base_eq_rootForm_sub_mul D (span_root_eq_top j hδ') (span_root_eq_top i hδ) hu z)
    (fun x z h ↦ map_rootForm W D hδ i h) (fun x z h ↦ map_rootForm B D hδ' j h) I p l q

end Gerbe

end GoodBundle

end SatakeTheory.CoarseFunctor

end
