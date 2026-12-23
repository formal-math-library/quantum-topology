import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Induced
import Canon.Lemmas.SatakeTheory.VacuumChart.Weights

/-!
# Functions of weights on a torsor induced from a split torus

A torus acts from the left on the torsors of a group induced from torsors of the torus. The
functions are sums of functions of weights for this action, and a unit of the base scales the
functions of a weight of a map into another torsor.

## Main definitions

* `SatakeTheory.CoarseFunctor.weightFunctions`: the functions of a weight.

## Main results

* `SatakeTheory.CoarseFunctor.iSup_weightFunctions`: functions are sums of functions of weights.
* `SatakeTheory.CoarseFunctor.exists_scaled_hom`: **scaling the functions of weights**.
-/

noncomputable section

open TensorProduct RightComodule Coalgebra
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode IsSelfPairing)
open LanglandsSpectral (HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Torus

variable {k Λ B B' : Type u} [Field k] [AddCommGroup Λ] [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] {ψ : B →ₐ[k] B'} {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  {U' : AffineTorsor k (AddMonoidAlgebra k Λ) B'}

variable (U) in
/-- Functions on a torsor of a split torus are sums of functions of weights. -/
theorem iSup_torusWeight : ⨆ χ, torusWeight U χ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨s, hs⟩ := exists_sum_weightPart U.coaction x
  rw [← hs s subset_rfl]
  exact Submodule.sum_mem _ fun χ _ ↦ Submodule.mem_iSup_of_mem χ (coact_weightPart U.coaction χ x)

/-- Maps of torsors of a torus preserve weights. -/
theorem map_mem_torusWeight (u : AffineTorsor.Hom ψ U U') {χ : Λ} {x : U}
    (hx : x ∈ torusWeight U χ) : u.toAlgHom x ∈ torusWeight U' χ := by
  show U'.coaction.coact (u.toAlgHom x) = _
  rw [← AlgHom.toLinearMap_apply, ← u.isEquivariant.apply, show U.coaction.coact x = _ from hx]
  rfl

/-- A torus acts on the maps out of its torsors. -/
theorem exists_scaled_torusHom (u : AffineTorsor.Hom ψ U U') (ε : Multiplicative Λ →* B') :
    ∃ u' : AffineTorsor.Hom ψ U U', ∀ χ, ∀ x ∈ torusWeight U χ,
      u'.toAlgHom x = algebraMap B' U' (ε (.ofAdd χ)) * u.toAlgHom x := by
  let e : AddMonoidAlgebra k Λ →ₐ[k] U' :=
    (IsScalarTower.toAlgHom k B' U').comp (AddMonoidAlgebra.lift k B' Λ ε)
  let v : U →ₐ[k] U' := (Algebra.TensorProduct.lift u.toAlgHom e fun _ _ ↦ Commute.all _ _).comp
    U.isAlgebraCoaction.algHom
  have hv (χ : Λ) (x : U) (hx : x ∈ torusWeight U χ) :
      v x = algebraMap B' U' (ε (.ofAdd χ)) * u.toAlgHom x := by
    have h : U.isAlgebraCoaction.algHom x = x ⊗ₜ AddMonoidAlgebra.single χ 1 := hx
    simp only [v, AlgHom.comp_apply, h, Algebra.TensorProduct.lift_tmul, e]
    simp [mul_comm]
  refine ⟨⟨v, LinearMap.ext fun x ↦ ?_, fun b ↦ ?_⟩, hv⟩
  · have hx : x ∈ ⨆ χ, torusWeight U χ := by rw [iSup_torusWeight]; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mem χ x hx =>
      have h : v x ∈ torusWeight U' χ := by
        rw [hv χ x hx, ← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (map_mem_torusWeight u hx)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, show U.coaction.coact x = _ from hx,
        AlgHom.toLinearMap_apply, show U'.coaction.coact (v x) = _ from h]
      rfl
  · have h : algebraMap B U b ∈ torusWeight U 0 := U.isTorsor.isInvariantOver b
    rw [hv 0 _ h, ofAdd_zero, map_one, map_one, one_mul, u.map_algebraMap]

end Torus

variable {k H Λ B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'}
  {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong π (AlgHom.id k B) T U)

/-- The functions of weight `χ` on a torsor induced from a torsor of a split torus. -/
def weightFunctions (χ : Λ) : Submodule B T :=
  Submodule.span B {x | ∃ (n : ℕ) (c : Fin n → Fin n → H) (v : T.rows c) (i : Fin n),
    FDComod.IsComatrix (k := k) c ∧ v ∈ weightRows r c χ ∧ (v : Fin n → T) i = x}

/-- **Functions are sums of functions of weights.** -/
theorem iSup_weightFunctions : ⨆ χ, weightFunctions r χ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨n, c, w, hc, hw, -, hx⟩ := T.coaction.exists_equivariant_row (S := ⊤)
    (fun x _ ↦ LinearMap.rTensor_surjective H (fun x ↦ ⟨⟨x, trivial⟩, rfl⟩) _) (x := x) trivial
  have key (v : T.rows c) (i) : (v : Fin n → T) i ∈ ⨆ χ, weightFunctions r χ := by
    have hv : v ∈ ⨆ χ, weightRows r c χ := by rw [iSup_weightRows r hc]; trivial
    induction hv using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem hv hw
    | mem χ v hv =>
      exact Submodule.mem_iSup_of_mem χ (Submodule.subset_span ⟨n, c, v, i, hc, hv, rfl⟩)
  refine (Submodule.span_le (p := (⨆ χ, weightFunctions r χ).restrictScalars k)).2 ?_ hx
  rintro _ ⟨i, rfl⟩
  exact key ⟨w, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 hw⟩ i

/-- The derivation of an adjoint row of a weight changes the weights of functions. -/
theorem adjointDerivation_mem_weightFunctions [Algebra.FiniteType k H] {m : ℕ}
    {b : Module.Basis (Fin m) k (PointDerivation k H)} {d : Fin m → Fin m → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {χ ω : Λ}
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ χ) {x : T}
    (hx : x ∈ weightFunctions r ω) :
    (adjointDerivation T hd v).1 x ∈ weightFunctions r (ω + χ) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, (adjointDerivation T hd v).2.leibniz,
      (adjointDerivation T hd v).2.apply_algebraMap]
    simpa [← Algebra.smul_def] using Submodule.smul_mem _ a hx
  | mem x hx =>
    obtain ⟨n, c, w, i, hc, hw, rfl⟩ := hx
    exact Submodule.subset_span ⟨n, c, _, i, hc, mapRows_mem_weightRows r hd hv hw, rfl⟩

variable {T' : AffineTorsor k H B'} {U' : AffineTorsor k (AddMonoidAlgebra k Λ) B'}
  {r' : HomAlong π (AlgHom.id k B') T' U'}

/-- Maps of induced torsors preserve weights. -/
theorem map_mem_weightFunctions {f : AffineTorsor.Hom ψ T T'} {u : AffineTorsor.Hom ψ U U'}
    (h : r'.toAlgHom.comp f.toAlgHom = u.toAlgHom.comp r.toAlgHom) {χ : Λ} {x : T}
    (hx : x ∈ weightFunctions r χ) : f.toAlgHom x ∈ weightFunctions r' χ := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, f.map_algebraMap, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨n, c, v, i, hc, hv, rfl⟩ := hx
    exact Submodule.subset_span ⟨n, c, f.mapRows v, i, hc, fun j ↦
      (DFunLike.congr_fun h _).symm ▸ map_mem_torusWeight u (hv j), rfl⟩

/-- **A torus acts on the maps out of induced torsors.** -/
theorem exists_scaled_hom {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {μ : H →ₗ[k] k}
    (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c) (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (f : AffineTorsor.Hom ψ T T') (ε : Multiplicative Λ →* B') :
    ∃ f' : AffineTorsor.Hom ψ T T', ∀ χ, ∀ x ∈ weightFunctions r χ,
      f'.toAlgHom x = algebraMap B' T' (ε (.ofAdd χ)) * f.toAlgHom x := by
  let u := U.baseChangeHom ψ
  obtain ⟨r', hr, -⟩ := HomAlong.existsUnique_extend f (χ := AlgHom.id k B') (χ' := ψ)
    (fun _ ↦ rfl) (r.homComp u fun _ ↦ rfl)
  obtain ⟨u', hu'⟩ := exists_scaled_torusHom u ε
  obtain ⟨f', hf', -⟩ := r.existsUnique_map hσ hc hμ htop r' u'
  refine ⟨f', fun χ x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, map_mul, hx, f.map_algebraMap, f'.map_algebraMap, mul_left_comm]
  | mem x hx =>
    obtain ⟨m, d, v, i, hd, hv, rfl⟩ := hx
    have h : f'.mapRows v = ε (.ofAdd χ) • f.mapRows v := (r'.bijective_mapRows hd).1 <|
      Subtype.ext <| funext fun j ↦ by
        have h₁ := DFunLike.congr_fun hf' ((v : Fin m → T) j)
        have h₂ := DFunLike.congr_fun hr ((v : Fin m → T) j)
        rw [map_smul]
        refine h₁.trans ((hu' χ _ (hv j)).trans ?_)
        rw [← Algebra.smul_def]
        exact congrArg (ε (.ofAdd χ) • ·) h₂.symm
    refine (congrFun (congrArg Subtype.val h) i).trans ?_
    exact Algebra.smul_def _ _

/-- Maps that agree on functions of weights agree. -/
theorem algHom_ext_of_weightFunctions {A : Type u} [CommRing A] [Algebra k A] {f g : T →ₐ[k] A}
    (h : ∀ χ, ∀ x ∈ weightFunctions r χ, f x = g x) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  have hx : x ∈ ⨆ χ, weightFunctions r χ := by rw [iSup_weightFunctions]; trivial
  induction hx using Submodule.iSup_induction' with
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mem χ x hx => exact h χ x hx

end SatakeTheory.CoarseFunctor
