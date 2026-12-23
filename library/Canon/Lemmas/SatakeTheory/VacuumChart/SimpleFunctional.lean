import Canon.Lemmas.SatakeTheory.VacuumChart.OriginFields
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightCohomology
import Canon.Lemmas.SatakeTheory.VacuumChart.ZeroWeight

/-!
# Functionals on the classes of the coordinate fields

The classes of the coordinate fields of a submersive family span the first cohomology of the
adjoint bundle at the origin. A linear form in the coordinates of the simple roots of a chart is a
functional on this cohomology.

## Main results

* `SatakeTheory.CoarseFunctor.exists_rowPart`: the projection of the rows to a weight, compatible with
  maps of torsors (`SatakeTheory.CoarseFunctor.rowPart_mapRows`).
* `SatakeTheory.CoarseFunctor.AreOriginRows.exists_sub_mem_range`: the classes span.
* `SatakeTheory.CoarseFunctor.exists_simpleFunctional`: the functional.
-/

noncomputable section

open TensorProduct DerivedGeometry
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode Pinning)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Part

variable {k H Λ B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {T : AffineTorsor k H B} {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}
  (r : HomAlong π (AlgHom.id k B) T U) {n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)

include hc in
/-- **The projection of the rows to a weight.** -/
theorem exists_rowPart (χ : Λ) : ∃ p : T.rows c →ₗ[k] T.rows c, ∀ v j,
    r.toAlgHom ((p v : Fin n → T) j) =
      weightPart U.coaction χ (r.toAlgHom ((v : Fin n → T) j)) := by
  let e := (LinearEquiv.ofBijective (r.mapRows (c := c)) (r.bijective_mapRows hc)).restrictScalars k
  let q : (U.rows fun i j ↦ π (c i j)) →ₗ[k] U.rows fun i j ↦ π (c i j) :=
    { toFun := fun x ↦ ⟨fun j ↦ weightPart U.coaction χ ((x : Fin n → U) j),
        (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ by
          rw [← (isEquivariant_weightPart U.coaction χ).apply,
            (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 x.2 j, map_sum]
          rfl⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun j ↦ map_add _ _ _)
      map_smul' := fun a x ↦ Subtype.ext (funext fun j ↦ map_smul _ _ _) }
  exact ⟨e.symm.toLinearMap ∘ₗ q ∘ₗ e.toLinearMap, fun v j ↦
    congrFun (congrArg Subtype.val (e.apply_symm_apply (q (e v)))) j⟩

include hc in
/-- The projections to a weight commute with maps of torsors. -/
theorem rowPart_mapRows {ψ : B' →ₐ[k] B} {T' : AffineTorsor k H B'}
    {U' : AffineTorsor k (AddMonoidAlgebra k Λ) B'} {r' : HomAlong π (AlgHom.id k B') T' U'}
    {f : AffineTorsor.Hom ψ T' T} {u : AffineTorsor.Hom ψ U' U}
    (h : r.toAlgHom.comp f.toAlgHom = u.toAlgHom.comp r'.toAlgHom) {χ : Λ}
    {p : T.rows c →ₗ[k] T.rows c} {p' : T'.rows c →ₗ[k] T'.rows c}
    (hp : ∀ v j, r.toAlgHom ((p v : Fin n → T) j) =
      weightPart U.coaction χ (r.toAlgHom ((v : Fin n → T) j)))
    (hp' : ∀ v j, r'.toAlgHom ((p' v : Fin n → T') j) =
      weightPart U'.coaction χ (r'.toAlgHom ((v : Fin n → T') j))) (v : T'.rows c) :
    p (f.mapRows v) = f.mapRows (p' v) := by
  refine (r.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ (hp _ j).trans ?_))
  have h' (x) : r.toAlgHom (f.toAlgHom x) = u.toAlgHom (r'.toAlgHom x) := DFunLike.congr_fun h x
  refine Eq.trans ?_ (h' _).symm
  rw [hp']
  refine Eq.trans ?_ (u.isEquivariant.reynolds_apply _ _).symm
  exact congrArg (weightPart U.coaction χ) (h' _)

end Part

section Origin

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [CommRing R] [Algebra k R] {r n : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {c : CoordinateSystem k R (Fin n)}
  {T : TwoChartTorsor H C R} {T₀ : TwoChartTorsor H C k}
  {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

/-- The classes of the coordinate fields of a submersive family span the first cohomology of the
adjoint bundle at the origin. -/
theorem AreOriginRows.exists_sub_mem_range (h : AreOriginRows hd c T κ) (hT : IsSubmersive T)
    (v : T₀.P.rows fun i j ↦ antipode k (d j i)) :
    ∃ a : Fin n → k, v - ∑ j, a j • κ j ∈ LinearMap.range (T₀.cech _ 0) := by
  obtain ⟨z, p, -, hp⟩ := h
  have hz : Function.Surjective z := fun x ↦ ⟨algebraMap k R x, z.commutes x⟩
  have hz' := TwoChartTorsor.surjective_map_id hz C.A
  obtain ⟨v', rfl⟩ := surjective_mapRows hz' (isComatrix_antipode_adjoint hd) p.homOverlap v
  obtain ⟨D, e₀, e₁, he, hv⟩ := hT _ (adjointDerivation T.P hd v').2
  obtain ⟨y, hy⟩ := he.exists_sum_add_cech p hp
  refine ⟨fun l ↦ z (D (c.coord l)), y, eq_sub_of_add_eq' ?_⟩
  refine (adjointDerivation T₀.P hd).injective (Subtype.ext (LinearMap.ext fun x ↦ ?_))
  obtain ⟨a, rfl⟩ := p.homOverlap.surjective hz' x
  rw [← apply_adjointDerivation, ← hv]
  exact (hy a).symm

end Origin

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {C : TwoChartCurve k} {r n : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {T₀ : TwoChartTorsor H C k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} {r₀ : FamilyAlong P.torus T₀ U₀}
  {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

include hd in
/-- **A linear form in the coordinates of the simple roots** is a functional on the first cohomology
of the adjoint bundle at the origin. -/
theorem exists_simpleFunctional {χ : Fin n → Λ} (hχ : ∀ j, κ j ∈ weightRows r₀.hom _ (χ j))
    (hind : ∀ x : Fin n → k, (∀ j, -χ j ∉ P.simpleRoots → x j = 0) →
      ∑ j, x j • κ j ∈ LinearMap.range (T₀.cech _ 0) → x = 0)
    {l : Fin n → k} (hl : ∀ j, -χ j ∉ P.simpleRoots → l j = 0) :
    ∃ θ : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k, (∀ x, θ (T₀.cech _ 0 x) = 0) ∧
      (∀ j, θ (κ j) = l j) ∧
        ∀ ψ, -ψ ∉ P.simpleRoots → ∀ v ∈ weightRows r₀.hom _ ψ, θ v = 0 := by
  classical
  have hc := isComatrix_antipode_adjoint hd
  choose p hp using exists_rowPart r₀.hom hc
  choose p₀ hp₀ using exists_rowPart r₀.hom₀ hc
  choose p₁ hp₁ using exists_rowPart r₀.hom₁ hc
  -- a functional on the first cohomology with the values on the rows of simple roots
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k,
      (∀ x, φ (T₀.cech _ 0 x) = 0) ∧ ∀ j, -χ j ∈ P.simpleRoots → φ (κ j) = l j := by
    let N := LinearMap.range (T₀.cech (fun i j ↦ antipode k (d j i)) 0)
    let E : Submodule k (Fin n → k) :=
      { carrier := {x | ∀ j, -χ j ∉ P.simpleRoots → x j = 0}
        add_mem' := fun h h' j hj ↦ by simp [h j hj, h' j hj]
        zero_mem' := fun _ _ ↦ rfl
        smul_mem' := fun a x h j hj ↦ by simp [h j hj] }
    let K : E →ₗ[k] _ ⧸ N := N.mkQ ∘ₗ Fintype.linearCombination k κ ∘ₗ E.subtype
    obtain ⟨g, hg⟩ := K.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x hx ↦
      Subtype.ext (hind x.1 x.2 ((Submodule.Quotient.mk_eq_zero N).1 hx)))
    refine ⟨Fintype.linearCombination k l ∘ₗ E.subtype ∘ₗ g ∘ₗ N.mkQ, fun x ↦ ?_, fun j hj ↦ ?_⟩
    · have h₁ : N.mkQ (T₀.cech _ 0 x) = 0 := (Submodule.Quotient.mk_eq_zero N).2 ⟨x, rfl⟩
      simp [h₁]
    · let x : E := ⟨Pi.single j 1, fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _⟩
      have h₁ : K x = N.mkQ (κ j) := by
        simp [K, x, Fintype.linearCombination_apply_single]
      have h₂ : g (N.mkQ (κ j)) = x := h₁ ▸ LinearMap.congr_fun hg x
      exact (congrArg (fun y : E ↦ Fintype.linearCombination k l y.1) h₂).trans
        ((Fintype.linearCombination_apply_single k l j 1).trans (one_smul k _))
  let s : Finset Λ := {ψ ∈ Finset.univ.image χ | -ψ ∈ P.simpleRoots}
  have hp' (ψ χ' : Λ) (v) (hv : v ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) χ') :
      p ψ v = if χ' = ψ then v else 0 := by
    refine (r₀.hom.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ (hp ψ v j).trans ?_))
    split_ifs with h
    · exact weightPart_eq_self (h ▸ hv j)
    · exact (weightPart_eq_zero h (hv j)).trans (map_zero r₀.hom.toAlgHom).symm
  have hcech (ψ : Λ) (x) : p ψ (T₀.cech _ 0 x) = T₀.cech _ 0 (p₀ ψ x.1, p₁ ψ x.2) := by
    rw [cech_zero_apply, map_sub, rowPart_mapRows r₀.hom hc r₀.comm₀ (hp ψ) (hp₀ ψ),
      rowPart_mapRows r₀.hom hc r₀.comm₁ (hp ψ) (hp₁ ψ), ← cech_zero_apply]
  refine ⟨φ ∘ₗ ∑ ψ ∈ s, p ψ, fun x ↦ ?_, fun j ↦ ?_, fun ψ hψ v hv ↦ ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, hcech, hφ, Finset.sum_const_zero]
  · rw [LinearMap.comp_apply, LinearMap.sum_apply]
    simp only [hp' _ _ _ (hχ j), Finset.sum_ite_eq]
    by_cases hj : -χ j ∈ P.simpleRoots
    · rw [if_pos (by simp [s, hj]), hφ' j hj]
    · rw [if_neg (by simp [s, hj]), map_zero, hl j hj]
  · rw [LinearMap.comp_apply, LinearMap.sum_apply]
    simp only [hp' _ _ _ hv, Finset.sum_ite_eq]
    rw [if_neg (by simp [s, hψ]), map_zero]

end SatakeTheory.CoarseFunctor

end
