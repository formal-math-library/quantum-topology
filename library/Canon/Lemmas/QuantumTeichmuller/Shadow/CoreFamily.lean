/-
Representations of the polynomial core with a given shadow.
-/
import Canon.Lemmas.FareySet.HolonomyAlgebra
import Canon.Lemmas.QuantumTeichmuller.Shadow.CompatibleStep

/-!
# Representations of the polynomial core with a given shadow

Let every ideal triangulation carry non-zero numbers `X T h` on its inner edges that change by
the coordinate change at `q = 1` along diagonal exchanges and follow re-indexings.  Then an
irreducible representation of the Chekhov–Fock algebra of one triangulation with shadow `X T₀`
extends in exactly one way to a family of irreducible representations, one for each
triangulation, compatible in pairs, and the member at `T` has shadow `X T`
(Bonahon–Liu, Theorem 30).

A scalar by which a monomial acts is passed on when the coordinate change carries the monomial
to one acting by that scalar.

## Main results

* `FareySet.IdealTriangulation.IsCoordinateChange.exists_compatible_family`: existence.
* `FareySet.IdealTriangulation.map_eq_smul_one_of_takesValue`: the scalars are passed on.
-/

open CentralFractionEval Skein Skein.QuantumTorus

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {k : Type*}
  [Field k] {κ : kˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra k κ ≃ₐ[k] T.InnerFractionAlgebra k κ}
  {N : ℕ}

omit [DecidableEq ι] in
/-- A scalar of an element is that of a compatible representation at an element with the same
image. -/
theorem map_eq_smul_one_of_takesValue {B : Type*} [Ring B] [Algebra k B]
    {T T' : IdealTriangulation G p cusp ι} {ρ : T.InnerChekhovFock k κ →ₐ[k] B}
    {ρ' : T'.InnerChekhovFock k κ →ₐ[k] B} {a : T.InnerChekhovFock k κ}
    {a' : T'.InnerChekhovFock k κ}
    (h : TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
      (Θ T T' (toFractionField κ T'.edgeFormInner a')) (ρ' a'))
    (ha : Θ T T' (toFractionField κ T'.edgeFormInner a') = toFractionField κ T.edgeFormInner a) :
    ρ' a' = ρ a :=
  (ha ▸ h).unique toFractionField_injective (takesValue_self _ ρ a)

variable [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Nontrivial V]

/-- **Extension to the polynomial core.** An irreducible representation at one triangulation
with shadow `X T₀` is the member at `T₀` of a family of irreducible representations with shadows
`X T`, compatible in pairs; the family is unique. -/
theorem IsCoordinateChange.exists_compatible_family (hΘ : IsCoordinateChange κ Θ)
    (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N) (hκN : (κ : k) ^ N = 1) (hN : Odd N)
    (X : IdealTriangulation G p cusp ι → ι → k)
    (hX0 : ∀ T h, T.IsInnerEdge h → X T h ≠ 0)
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i →
      1 + X T i ≠ 0 ∧ X T' i = (X T i)⁻¹ ∧ ∀ h, T.IsInnerEdge h → h ≠ i →
        X T' h * (1 + (X T i)⁻¹) ^ T.cornerCount i h = X T h * (1 + X T i) ^ T.cornerCount h i)
    (hreindex : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
      (T.reindex α).IsInnerEdge h → X (T.reindex α) h = X T (α h))
    (T₀ : IdealTriangulation G p cusp ι) (ρ₀ : T₀.InnerChekhovFock k κ →ₐ[k] Module.End k V)
    (hirr : ∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ₀ a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hx : ∀ (h : ι) (hh : T₀.IsInnerEdge h),
      ρ₀ (InnerChekhovFock.gen κ T₀ h hh) ^ N = X T₀ h • 1) :
    ∃ ρ : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock k κ →ₐ[k] Module.End k V,
      ρ T₀ = ρ₀ ∧
      (∀ (T : IdealTriangulation G p cusp ι),
        (∀ W : Submodule k V, (∀ a, ∀ v ∈ W, ρ T a v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
        ∀ (h : ι) (hh : T.IsInnerEdge h),
          ρ T (InnerChekhovFock.gen κ T h hh) ^ N = X T h • 1) ∧
      (∀ (T T' : IdealTriangulation G p cusp ι) a,
        TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) (ρ T)
          (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ T' a)) ∧
      ∀ ρ' : ∀ T : IdealTriangulation G p cusp ι, T.InnerChekhovFock k κ →ₐ[k] Module.End k V,
        ρ' T₀ = ρ₀ →
        (∀ (T : IdealTriangulation G p cusp ι) a,
          TakesValue (K := T₀.InnerFractionAlgebra k κ) (toFractionField κ T₀.edgeFormInner) ρ₀
            (Θ T₀ T (toFractionField κ T.edgeFormInner a)) (ρ' T a)) →
        ρ' = ρ := by
  have := T₀.isFareyAction
  let P : IdealTriangulation G p cusp ι → Prop := fun T =>
    ∃ σ : T.InnerChekhovFock k κ →ₐ[k] Module.End k V,
      (∀ W : Submodule k V, (∀ a, ∀ v ∈ W, σ a v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ (h : ι) (hh : T.IsInnerEdge h),
        σ (InnerChekhovFock.gen κ T h hh) ^ N = X T h • 1) ∧
      (∀ a, TakesValue (K := T₀.InnerFractionAlgebra k κ) (toFractionField κ T₀.edgeFormInner)
        ρ₀ (Θ T₀ T (toFractionField κ T.edgeFormInner a)) (σ a)) ∧
      ∀ a, TakesValue (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) σ
        (Θ T T₀ (toFractionField κ T₀.edgeFormInner a)) (ρ₀ a)
  have hcd := hasCentralDenominators_of_irreducible hκN hN ρ₀ hirr
  have hflip' : ∀ U U' : IdealTriangulation G p cusp ι, (∃ i, U.IsFlip U' i) → P U → P U' := by
    rintro U U' ⟨i, hf⟩ ⟨σ, hσi, hσx, h1, h2⟩
    obtain ⟨hu, hxi, hxh⟩ := hflip U U' i hf
    obtain ⟨σ', hi', hx', h3, h4⟩ := hΘ.exists_step_flip hκ hκN hN hf hσi hσx (hX0 U) (hX0 U') hu
      hxi hxh
    exact ⟨σ', hi', hx', hΘ.takesValue_trans hcd h1 h3,
      hΘ.takesValue_trans (hasCentralDenominators_of_irreducible hκN hN σ' hi') h4 h2⟩
  have hall : ∀ T, P T := by
    intro T
    obtain ⟨α, hpath⟩ := exists_reflTransGen_isFlip T₀ T
    have hgen : ∀ U, Relation.ReflTransGen (fun U U' => ∃ i, U.IsFlip U' i) T₀ U → P U := by
      intro U hU
      induction hU with
      | refl => exact ⟨ρ₀, hirr, hx, hΘ.takesValue_refl ρ₀, hΘ.takesValue_refl ρ₀⟩
      | tail _ hstep ih => exact hflip' _ _ hstep ih
    obtain ⟨σ, hσi, hσx, h1, h2⟩ := hgen _ hpath
    have hT : T = (T.reindex α).reindex α⁻¹ := eq_reindex_inv_of_eq_reindex rfl
    obtain ⟨σ', hi', hx', h3, h4⟩ := hΘ.exists_step_reindex hκN hN α⁻¹ hT hσi hσx
      (x' := X T) fun h hh => by
        conv_lhs => rw [hT]
        exact hreindex (T.reindex α) α⁻¹ h (hT ▸ hh)
    exact ⟨σ', hi', hx', hΘ.takesValue_trans hcd h1 h3,
      hΘ.takesValue_trans (hasCentralDenominators_of_irreducible hκN hN σ' hi') h4 h2⟩
  choose ρ hρi hρx hρ1 hρ2 using hall
  refine ⟨ρ, IsCoordinateChange.eq_of_takesValue (hρ1 T₀) (hΘ.takesValue_refl ρ₀),
    fun T => ⟨hρi T, hρx T⟩, fun T T' => hΘ.takesValue_trans
      (hasCentralDenominators_of_irreducible hκN hN (ρ T) (hρi T)) (hρ2 T) (hρ1 T'),
    fun ρ' _ h => funext fun T => IsCoordinateChange.eq_of_takesValue (h T) (hρ1 T)⟩

end IdealTriangulation

end FareySet
