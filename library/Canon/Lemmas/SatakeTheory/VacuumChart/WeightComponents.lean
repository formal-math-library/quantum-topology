import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.SatakeTheory.VacuumChart.Deformation
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightCohomology

/-!
# Maps from an induced torsor to torsors of a torus

A map from a torsor induced from a torsor of a split torus to another torsor of the torus has
components, which are maps of the line bundles of the characters. If there are no maps that lower
the degrees for a cocharacter, then the map does not lower the degrees.

## Main definitions

* `SatakeTheory.CoarseFunctor.weightComponent`: the components.
* `SatakeTheory.CoarseFunctor.HasNoMaps`: two line bundles without maps.

## Main results

* `SatakeTheory.CoarseFunctor.isBounded_of_hasNoMaps`: **maps that do not lower the degrees**.
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open LanglandsSpectral (HomAlong FamilyAlong)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

section

variable {k H Λ B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'}
  {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U V : AffineTorsor k (AddMonoidAlgebra k Λ) B} {T' : AffineTorsor k H B'}
  {U' V' : AffineTorsor k (AddMonoidAlgebra k Λ) B'}
  (r : HomAlong π (AlgHom.id k B) T U) (f : HomAlong π (AlgHom.id k B) T V)
  (r' : HomAlong π (AlgHom.id k B') T' U') (f' : HomAlong π (AlgHom.id k B') T' V')
  {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)

/-- The row of a weight with a given function. -/
def weightRow (χ : Λ) (i : Fin n) : torusWeight U χ →ₗ[B] U.rows fun i j ↦ π (c i j) where
  toFun u := ⟨fun j ↦ characterCoefficient k χ (π (c i j)) • (u : U), by
    refine (IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
    have h := lid_rTensor_characterCoefficient χ (π (c i j))
    have h' := (LanglandsSpectral.isComatrix_comp π hc).1 i j
    rw [h', map_sum, map_sum] at h
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h
    rw [map_smul, show U.coaction.coact (u : U) = _ from u.2]
    simp only [smul_tmul, ← tmul_sum, h]
    exact (tmul_smul _ _ _).symm⟩
  map_add' u v := Subtype.ext (funext fun j ↦ smul_add _ _ _)
  map_smul' b u := Subtype.ext (funext fun j ↦ smul_comm _ _ _)

/-- The row of a weight of the induced torsor with a given function. -/
def inducedRow (χ : Λ) (i : Fin n) : torusWeight U χ →ₗ[B] T.rows c :=
  (LinearEquiv.ofBijective (r.mapRows (c := c)) (r.bijective_mapRows hc)).symm.toLinearMap ∘ₗ
    weightRow hc χ i

/-- The row of the induced torsor, on the reduction. -/
theorem mapRows_inducedRow (χ : Λ) (i : Fin n) (u : torusWeight U χ) :
    r.mapRows (inducedRow r hc χ i u) = weightRow hc χ i u :=
  (LinearEquiv.ofBijective (r.mapRows (c := c)) (r.bijective_mapRows hc)).apply_symm_apply _

/-- A row of a weight is a sum of rows with given functions. -/
theorem eq_sum_inducedRow {χ : Λ} {v : T.rows c} (hv : v ∈ weightRows r c χ) :
    v = ∑ i, inducedRow r hc χ i ⟨r.toAlgHom ((v : Fin n → T) i), hv i⟩ := by
  refine (r.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ ?_))
  rw [map_sum]
  simp only [mapRows_inducedRow]
  refine (weightPart_eq_self (hv j)).symm.trans ((reynolds_apply _ _ _).trans ?_)
  rw [show U.coaction.coact (r.toAlgHom ((v : Fin n → T) j)) = _ from
    (IsAlgebraCoaction.mem_equivariantRows _ _).1 (r.mapRows v).2 j]
  simp [weightRow]

/-- The component of a map to a torsor of a torus at two weights. -/
def weightComponent (χ ω : Λ) (i j : Fin n) : torusWeight U χ →ₗ[B] torusWeight V ω where
  toFun u := ⟨weightPart V.coaction ω (f.toAlgHom ((inducedRow r hc χ i u : Fin n → T) j)),
    coact_weightPart _ _ _⟩
  map_add' u v := Subtype.ext (by simp)
  map_smul' b u := Subtype.ext (by
    have h (x : T) : f.toAlgHom (b • x) = b • f.toAlgHom x := by
      simp [Algebra.smul_def, f.map_algebraMap]
    simp [h, weightPart_smul])

variable {r f r' f'}

/-- Rows with given functions commute with maps of torsors. -/
theorem inducedRow_apply {t : AffineTorsor.Hom φ T T'} {u : AffineTorsor.Hom φ U U'}
    (hr : r'.toAlgHom.comp t.toAlgHom = u.toAlgHom.comp r.toAlgHom) (χ : Λ) (i : Fin n)
    (a : torusWeight U χ) : inducedRow r' hc χ i ⟨u.toAlgHom a, map_mem_torusWeight u a.2⟩ =
      t.mapRows (inducedRow r hc χ i a) := by
  refine (r'.bijective_mapRows hc).1 ((mapRows_inducedRow r' hc χ i _).trans ?_)
  have h (j) := congrFun (congrArg Subtype.val (mapRows_inducedRow r hc χ i a)) j
  refine Subtype.ext (funext fun j ↦ ?_)
  refine Eq.trans ?_ (DFunLike.congr_fun hr ((inducedRow r hc χ i a : Fin n → T) j)).symm
  exact (map_smul u.toAlgHom _ _).symm.trans (congrArg u.toAlgHom (h j)).symm

/-- The components commute with maps of torsors. -/
theorem weightComponent_apply {t : AffineTorsor.Hom φ T T'} {u : AffineTorsor.Hom φ U U'}
    {v : AffineTorsor.Hom φ V V'} (hr : r'.toAlgHom.comp t.toAlgHom = u.toAlgHom.comp r.toAlgHom)
    (hf : f'.toAlgHom.comp t.toAlgHom = v.toAlgHom.comp f.toAlgHom) (χ ω : Λ) (i j : Fin n)
    (a : torusWeight U χ) :
    (weightComponent r' f' hc χ ω i j ⟨u.toAlgHom a, map_mem_torusWeight u a.2⟩ : V') =
      v.toAlgHom (weightComponent r f hc χ ω i j a) := by
  show weightPart V'.coaction ω (f'.toAlgHom _) = v.toAlgHom (weightPart V.coaction ω _)
  rw [inducedRow_apply hc hr]
  refine (congrArg (weightPart V'.coaction ω) (DFunLike.congr_fun hf _)).trans ?_
  exact (v.isEquivariant.reynolds_apply _ _).symm

end

section Families

variable {k H Λ R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing R]
  [Algebra k R] {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {T : TwoChartTorsor H C R} {U V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R}

/-- There are no maps other than zero from the line bundle of the character `χ` of one torsor of a
split torus to that of the character `ψ` of another one. -/
def HasNoMaps (U V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R) (χ ψ : Λ) : Prop :=
  ∀ (f₀ : torusWeight U.P₀ χ →ₗ[R ⊗[k] C.A₀] torusWeight V.P₀ ψ)
    (f₁ : torusWeight U.P₁ χ →ₗ[R ⊗[k] C.A₁] torusWeight V.P₁ ψ)
    (f : torusWeight U.P χ →ₗ[R ⊗[k] C.A] torusWeight V.P ψ),
    (∀ a, (f ⟨_, apply_mem_torusWeight U.ι₀ a.2⟩ : V.P) = V.ι₀.toAlgHom (f₀ a)) →
    (∀ a, (f ⟨_, apply_mem_torusWeight U.ι₁ a.2⟩ : V.P) = V.ι₁.toAlgHom (f₁ a)) → f = 0

variable {r : FamilyAlong π T U} {f : FamilyAlong π T V} {l : Λ →+ ℤ}

/-- A map to a torsor of a torus with larger degrees is bounded. -/
theorem isBounded_of_hasNoMaps (h : ∀ χ ψ, l ψ < l χ → HasNoMaps U V χ ψ) :
    IsBounded r.hom l f.hom := by
  intro χ x hx ω hω
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, f.hom.map_algebraMap, ← Algebra.smul_def, weightPart_smul]
    exact (congrArg _ hx).trans (smul_zero _)
  | mem x hx =>
    obtain ⟨n, c, v, j, hc, hv, rfl⟩ := hx
    have key (i) (a) : (weightComponent r.hom f.hom hc χ ω i j a : V.P) = 0 := by
      have := h χ ω hω (weightComponent r.hom₀ f.hom₀ hc χ ω i j)
        (weightComponent r.hom₁ f.hom₁ hc χ ω i j) (weightComponent r.hom f.hom hc χ ω i j)
        (weightComponent_apply hc r.comm₀ f.comm₀ χ ω i j)
        (weightComponent_apply hc r.comm₁ f.comm₁ χ ω i j)
      rw [this]
      rfl
    rw [eq_sum_inducedRow r.hom hc hv, Submodule.coe_sum, Finset.sum_apply, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ key i _

/-- A map to a torsor of a torus is bounded on the first chart if it is bounded. -/
theorem isBounded_hom₀ (h : IsBounded r.hom l f.hom) : IsBounded r.hom₀ l f.hom₀ := by
  intro χ x hx ω hω
  refine V.ι₀.injective (C.res₀_injective R) (Eq.trans ?_ (map_zero V.ι₀.toAlgHom).symm)
  refine (V.ι₀.isEquivariant.reynolds_apply _ _).trans ?_
  refine (congrArg (weightPart V.P.coaction ω) (DFunLike.congr_fun f.comm₀ x).symm).trans ?_
  exact h χ _ (map_mem_weightFunctions r.hom₀ r.comm₀ hx) ω hω

/-- A map to a torsor of a torus is bounded on the second chart if it is bounded. -/
theorem isBounded_hom₁ (h : IsBounded r.hom l f.hom) : IsBounded r.hom₁ l f.hom₁ := by
  intro χ x hx ω hω
  refine V.ι₁.injective (C.res₁_injective R) (Eq.trans ?_ (map_zero V.ι₁.toAlgHom).symm)
  refine (V.ι₁.isEquivariant.reynolds_apply _ _).trans ?_
  refine (congrArg (weightPart V.P.coaction ω) (DFunLike.congr_fun f.comm₁ x).symm).trans ?_
  exact h χ _ (map_mem_weightFunctions r.hom₁ r.comm₁ hx) ω hω

end Families

end SatakeTheory.CoarseFunctor
