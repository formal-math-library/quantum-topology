import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Pullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.DualFrame

/-!
# The family over an algebra of functionals

Let the Atiyah algebra of a family of torsors act by derivations on an algebra over the parameters.
Its elements extend to the base change of the family to the algebra, and kill the frames that are
dual to horizontal functionals.

## Main results

* `SatakeTheory.CoarseFunctor.Detection.extendFunctional_map`: extended functionals are natural.
* `SatakeTheory.CoarseFunctor.Detection.exists_atiyah_of_derivation`,
  `SatakeTheory.CoarseFunctor.Detection.exists_atiyah_eq`: derivations extend.
* `SatakeTheory.CoarseFunctor.Detection.exists_mapPair_eq_zero`: dual frames are horizontal.
-/

noncomputable section

universe u

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands (IsFlatConnection)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace SatakeTheory.CoarseFunctor.Detection

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R B : Type u} [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C B}

/-- The extensions of functionals to base changes are natural. -/
theorem extendFunctional_map (hc : FDComod.IsComatrix (k := k) c)
    {h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R B) T T'} {B' : Type u} [CommRing B']
    [Algebra k B'] {T'' : TwoChartTorsor H C B'} {φ : B →ₐ[k] B'} (g : TwoChartTorsor.Hom φ T' T'')
    {I : Ideal C.A₀} {r : EvalModule T.P₀ c I →ₗ[R] B} {ρ : EvalModule T'.P₀ c I →ₗ[B] B}
    (hρ : ∀ e, ρ (EvalModule.map h.hom₀ e) = r e)
    {ρ' : EvalModule T''.P₀ c I →ₗ[B'] B'}
    (hρ' : ∀ e, ρ' (EvalModule.map g.hom₀ (EvalModule.map h.hom₀ e)) = φ (r e))
    (e : EvalModule T'.P₀ c I) : ρ' (EvalModule.map g.hom₀ e) = φ (ρ e) := by
  obtain ⟨ψ, hψ⟩ := EvalModule.exists_baseChangeEquiv h.hom₀ hc I
  obtain ⟨t, rfl⟩ := ψ.surjective e
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero ρ, map_zero φ, (EvalModule.map g.hom₀).map_zero, map_zero]
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul b x =>
    rw [hψ, LinearMap.map_smulₛₗ, map_smul, map_smul, hρ', hρ, smul_eq_mul, smul_eq_mul, map_mul]
    rfl

section Composite

variable {B' : Type u} [CommRing B'] [Algebra k B'] {T'' : TwoChartTorsor H C B'}

omit [Algebra R B] [IsScalarTower k R B] in
/-- A derivation of the parameters of a base change, over a derivation of the family. -/
theorem exists_atiyah_of_derivation {φ : B →ₐ[k] B'} (g : TwoChartTorsor.Hom φ T' T'')
    (x : Atiyah T') {D : B' →ₗ[k] B'} (hD : ∀ f g, D (f * g) = D f * g + f * D g)
    (hx : ∀ f, D (φ f) = φ (x.base f)) :
    ∃ y : Atiyah T'', y.base = D ∧ FamilyDerivation.ofSource g x = FamilyDerivation.ofTarget g y :=
  have h := FamilyDerivation.existsUnique_precomp (h := g) (h' := TwoChartTorsor.Hom.id T'') D
    (fun f g ↦ (hD f g).trans (by simp [mul_comm, add_comm])) (FamilyDerivation.ofSource g x) hx
  let ⟨y, ⟨hy, hyx⟩, _⟩ := h
  ⟨y, hy, hyx.symm⟩

omit [Algebra R B] [IsScalarTower k R B] in
/-- Derivations related along two maps are related along the composite. -/
theorem ofSource_eq_ofTarget_of_maps {i : R →ₐ[k] B} {φ : B →ₐ[k] B'} {χ : R →ₐ[k] B'}
    {h : TwoChartTorsor.Hom i T T'} {g : TwoChartTorsor.Hom φ T' T''}
    {e : TwoChartTorsor.Hom χ T T''} (hχ : χ = φ.comp i) (he : (g.comp h).maps = e.maps)
    {x : Atiyah T} {x' : Atiyah T'} {x'' : Atiyah T''}
    (h₁ : FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h x')
    (h₂ : FamilyDerivation.ofSource g x' = FamilyDerivation.ofTarget g x'') :
    FamilyDerivation.ofSource e x = FamilyDerivation.ofTarget e x'' := by
  subst hχ
  have e₀ (a) : g.map₀ (h.map₀ a) = e.map₀ a := DFunLike.congr_fun (congrArg Prod.fst he) a
  have e₁ (a) : g.map₁ (h.map₁ a) = e.map₁ a :=
    DFunLike.congr_fun (congrArg (fun p ↦ p.2.1) he) a
  have e₂ (a) : g.map (h.map a) = e.map a := DFunLike.congr_fun (congrArg (fun p ↦ p.2.2) he) a
  refine FamilyDerivation.ext (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)
    (LinearMap.ext fun a ↦ ?_) (LinearMap.ext fun a ↦ ?_)
  · exact (congrArg φ (LinearMap.congr_fun (congrArg FamilyDerivation.base h₁) a)).trans
      (LinearMap.congr_fun (congrArg FamilyDerivation.base h₂) (i a))
  · show e.map₀ (x.map₀ a) = x''.map₀ (e.map₀ a)
    rw [← e₀, ← e₀]
    exact (congrArg g.map₀ (LinearMap.congr_fun (congrArg FamilyDerivation.map₀ h₁) a)).trans
      (LinearMap.congr_fun (congrArg FamilyDerivation.map₀ h₂) (h.map₀ a))
  · show e.map₁ (x.map₁ a) = x''.map₁ (e.map₁ a)
    rw [← e₁, ← e₁]
    exact (congrArg g.map₁ (LinearMap.congr_fun (congrArg FamilyDerivation.map₁ h₁) a)).trans
      (LinearMap.congr_fun (congrArg FamilyDerivation.map₁ h₂) (h.map₁ a))
  · show e.map (x.map a) = x''.map (e.map a)
    rw [← e₂, ← e₂]
    exact (congrArg g.map (LinearMap.congr_fun (congrArg FamilyDerivation.map h₁) a)).trans
      (LinearMap.congr_fun (congrArg FamilyDerivation.map h₂) (h.map a))

omit [Algebra R B] [IsScalarTower k R B] in
/-- A derivation related to one that kills a section kills the image of the section. -/
theorem mapPair_eq_zero_of_ofSource_eq {φ : B →ₐ[k] B'} {g : TwoChartTorsor.Hom φ T' T''}
    {x : Atiyah T'} {y : Atiyah T''}
    (h : FamilyDerivation.ofSource g x = FamilyDerivation.ofTarget g y)
    {v : T'.P₀.rows c × T'.P₁.rows c} (hv : x.mapPair v = 0) : y.mapPair (g.mapPair v) = 0 := by
  rw [← FamilyDerivation.ofTarget_mapPair, ← h, FamilyDerivation.ofSource_mapPair, hv, map_zero]

end Composite

variable [LieRingModule (Atiyah T) B] [IsFlatConnection R (Atiyah T) B]

/-- The derivations of an algebra by which the Atiyah algebra acts are linear over the field. -/
theorem exists_linearMap_eq_lie
    (hB : ∀ (x : Atiyah T) (f g : B), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) (x : Atiyah T) :
    ∃ D : B →ₗ[k] B, (∀ f, D f = ⁅x, f⁆) ∧
      ∀ r, D (algebraMap R B r) = algebraMap R B (x.base r) := by
  have h₁ : ⁅x, (1 : B)⁆ = 0 := by simpa using hB x 1 1
  have hR (r : R) : ⁅x, algebraMap R B r⁆ = algebraMap R B (x.base r) := by
    rw [Algebra.algebraMap_eq_smul_one, IsFlatConnection.lie_smul, h₁, smul_zero, add_zero,
      ← Algebra.algebraMap_eq_smul_one]
    rfl
  refine ⟨{ toFun := fun f ↦ ⁅x, f⁆, map_add' := lie_add x, map_smul' := fun t f ↦ ?_ },
    fun f ↦ rfl, hR⟩
  have h₂ : x.base (algebraMap k R t) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, show x.base 1 = 0 by simpa using x.leibniz 1 1,
      smul_zero]
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k R B, hB, hR, h₂, map_zero, zero_mul,
    zero_add, RingHom.id_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply k R B]

/-- **Derivations extend to the base change** along an algebra on which they act. -/
theorem exists_atiyah_eq (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R B) T T')
    (hB : ∀ (x : Atiyah T) (f g : B), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) (x : Atiyah T) :
    ∃ y : Atiyah T', (∀ f, y.base f = ⁅x, f⁆) ∧
      FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h y := by
  obtain ⟨D, hD, hx⟩ := exists_linearMap_eq_lie hB x
  obtain ⟨y, rfl, hy⟩ := exists_atiyah_of_derivation h x (fun f g ↦ by simp only [hD, hB]) hx
  exact ⟨y, hD, hy⟩

/-- **Derivations kill the frames dual to horizontal functionals.** -/
theorem exists_mapPair_eq_zero (hc : FDComod.IsComatrix (k := k) c)
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R B) T T')
    (hB : ∀ (x : Atiyah T) (f g : B), ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆) {I : Ideal C.A₀} {a : ℕ}
    {m : ℤ} {r : Fin a → EvalModule T.P₀ c I →ₗ[R] B}
    (hr : ∀ l (x : Atiyah T) e, r l ⁅x, e⁆ = ⁅x, r l e⁆) {ρ : Fin a → EvalModule T'.P₀ c I →ₗ[B] B}
    (hρ : ∀ l e, ρ l (EvalModule.map h.hom₀ e) = r l e)
    {w : Fin a → T'.P₀.rows c × T'.P₁.rows c} (hw : T'.IsFrame c m w)
    (hd : ∀ l i, functionalOnRows T' I (ρ l) (w i).1 = if l = i then 1 else 0) (x : Atiyah T) :
    ∃ y : Atiyah T', (∀ f, y.base f = ⁅x, f⁆) ∧
      FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h y ∧ ∀ i, y.mapPair (w i) = 0 := by
  obtain ⟨y, hy, hxy⟩ := exists_atiyah_eq h hB x
  exact ⟨y, hy, hxy, mapPair_eq_zero_of_dual hw hd fun l e ↦
    extendFunctional_lie hc (hρ l) hxy (fun e ↦ (hr l x e).trans (hy _).symm) e⟩

end SatakeTheory.CoarseFunctor.Detection
