import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.SatakeTheory.VacuumChart.SimpleFunctional
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusRows

/-!
# Split functionals on the first cohomology of the adjoint bundle

Let a functional on the first cohomology of the adjoint bundle at the origin of a chart be that of a
vacuum covector on the sections of positive height, and let a unipotent automorphism of the bundle
move it to one that vanishes on the other weights. If it vanishes on the coordinates of the dual
frame it vanishes on these weights itself.

The row of the height acts on the rows of a weight by the degree. Moved by the automorphism it acts
on the functional by the degree of the simple roots. The difference of the two rows is a global
section of the adjoint bundle, and it vanishes by descending induction on the degree.

## Main results

* `SatakeTheory.CoarseFunctor.eq_zero_of_graded`: the argument in a graded algebra.
* `SatakeTheory.CoarseFunctor.eq_zero_of_unipotent`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (PointDerivation adjointCoact antipode IsReductive Pinning)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

/-- A functional on a graded space with a product that is `θ` in negative degrees, and vanishes in
the other degrees after an automorphism that is the identity up to lower degrees, vanishes in these
degrees itself, if `θ` lives in degree `-2` and detects the elements of `G` of negative degree by
their products with vectors `κ i` on which the functional vanishes. Here `e` is an element whose
products are multiples by the degree. -/
theorem eq_zero_of_graded {k V Λ ι : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [AddCommGroup Λ] {deg : Λ →+ ℤ} {W : Λ → Submodule k V} (hW : ∀ ψ, Odd (deg ψ) → W ψ = ⊥)
    {p : Λ → V →ₗ[k] V} {s : Finset Λ} (hs : ∀ v, ∑ ψ ∈ s, p ψ v = v) (hp : ∀ ψ v, p ψ v ∈ W ψ)
    (hp₀ : ∀ φ ψ, φ ≠ ψ → ∀ v ∈ W φ, p ψ v = 0) {f : V →ₗ[k] V →ₗ[k] V}
    (hf : ∀ φ ψ, ∀ x ∈ W φ, ∀ v ∈ W ψ, f x v ∈ W (ψ + φ)) {e : V} (he : e ∈ W 0)
    (hef : ∀ ψ, ∀ v ∈ W ψ, f e v = deg ψ • v) {θ θ' : V →ₗ[k] k}
    (hθ : ∀ ψ, deg ψ ≠ -2 → ∀ v ∈ W ψ, θ v = 0)
    (hθ' : ∀ ψ, deg ψ < 0 → ∀ v ∈ W ψ, θ' v = θ v) {a : V →ₗ[k] V} (ha : Function.Surjective a)
    (haW : ∀ ψ, ∀ v ∈ W ψ, ∀ φ, deg ψ ≤ deg φ → p φ (a v - v) = 0)
    (haf : ∀ x v, a (f x v) = f (a x) (a v)) (haθ : ∀ ψ, 0 ≤ deg ψ → ∀ v ∈ W ψ, θ' (a v) = 0)
    {κ : ι → V} {χ : ι → Λ} (hκ : ∀ i, κ i ∈ W (χ i)) (hκθ : ∀ i, θ' (κ i) = 0)
    {G : Submodule k V} (hG : a e - e ∈ G) (hGp : ∀ ψ, ∀ x ∈ G, p ψ x ∈ G)
    (h : ∀ n < 0, Even n → ∀ x ∈ G, x ∈ ⨆ (ψ : Λ) (_ : deg ψ = n), W ψ →
      (∀ i, n + deg (χ i) = -2 → θ (f x (κ i)) = 0) → x = 0)
    {ψ : Λ} (hψ : 0 ≤ deg ψ) {v : V} (hv : v ∈ W ψ) : θ' v = 0 := by
  classical
  -- the moved coweight acts on the functional by the degree of the simple roots
  have key (v : V) : θ' (f (a e) v) = -2 * θ' v := by
    obtain ⟨v, rfl⟩ := ha v
    rw [← haf, ← hs v]
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hv := hp ψ v
    generalize p ψ v = v at hv ⊢
    rw [hef ψ v hv, map_zsmul, map_zsmul, zsmul_eq_mul]
    by_cases hψ : 0 ≤ deg ψ
    · rw [haθ ψ hψ v hv, mul_zero, mul_zero]
    by_cases hψ₁ : Odd (deg ψ)
    · rw [hW ψ hψ₁, Submodule.mem_bot] at hv
      simp [hv]
    have h₁ : θ' (a v - v) = 0 := by
      rw [← hs (a v - v), map_sum]
      refine Finset.sum_eq_zero fun φ _ ↦ ?_
      by_cases hφ : deg ψ ≤ deg φ
      · rw [haW ψ v hv φ hφ, map_zero]
      · have : deg ψ ≠ -1 := fun h ↦ hψ₁ (h ▸ by decide)
        rw [hθ' φ (by omega) _ (hp φ _), hθ φ (by omega) _ (hp φ _)]
    rw [map_sub, sub_eq_zero, hθ' ψ (by omega) v hv] at h₁
    rw [h₁]
    by_cases hψ₂ : deg ψ = -2
    · simp [hψ₂]
    · rw [hθ ψ hψ₂ v hv, mul_zero, mul_zero]
  -- it is the coweight itself
  have hB (j : ℕ) : ∀ φ, -j ≤ deg φ → p φ (a e - e) = 0 := by
    induction j with
    | zero => exact fun φ hφ ↦ haW 0 e he φ (by simpa using hφ)
    | succ j ih =>
      intro φ hφ
      by_cases hφ' : -j ≤ deg φ
      · exact ih φ hφ'
      by_cases hφ₁ : Odd (deg φ)
      · have := hp φ (a e - e)
        rwa [hW φ hφ₁, Submodule.mem_bot] at this
      have hx := h (deg φ) (by omega) (Int.not_odd_iff_even.1 hφ₁)
        (∑ ψ ∈ s with deg ψ = deg φ, p ψ (a e - e)) (sum_mem fun ψ _ ↦ hGp ψ _ hG)
        (sum_mem fun ψ hψ ↦ Submodule.mem_iSup_of_mem ψ
          (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hψ).2 (hp ψ _))) fun i hi ↦ ?_
      · rw [← hs (a e - e), map_sum, ← Finset.sum_filter_of_ne (p := fun ψ ↦ deg ψ = deg φ)
          fun ψ _ h ↦ by_contra fun h' ↦ h (hp₀ ψ φ (by rintro rfl; exact h' rfl) _ (hp ψ _)),
          ← map_sum, hx, map_zero]
      · have h₁ : θ' (f (a e - e) (κ i)) = 0 := by
          rw [map_sub, LinearMap.sub_apply, map_sub, key, hef _ _ (hκ i), map_zsmul, hκθ]
          simp
        rw [← hs (a e - e), map_sum, LinearMap.sum_apply, map_sum] at h₁
        rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_filter]
        refine (Finset.sum_congr rfl fun ψ _ ↦ ?_).trans h₁
        have h₂ := hf _ _ _ (hp ψ (a e - e)) _ (hκ i)
        split_ifs with hψ
        · rw [hθ' _ (by rw [map_add]; omega) _ h₂]
        · by_cases hψ' : -j ≤ deg ψ
          · rw [ih ψ hψ', map_zero, LinearMap.zero_apply, map_zero]
          rw [hθ' _ (by rw [map_add]; omega) _ h₂, hθ _ (by rw [map_add]; omega) _ h₂]
  have h₀ : a e - e = 0 := by
    rw [← hs (a e - e)]
    exact Finset.sum_eq_zero fun φ _ ↦ hB (deg φ).natAbs φ (by omega)
  have h₁ := key v
  rw [sub_eq_zero.1 h₀, hef ψ v hv, map_zsmul, zsmul_eq_mul, ← sub_eq_zero, ← sub_mul] at h₁
  refine (mul_eq_zero.1 h₁).resolve_left fun h ↦ ?_
  have : deg ψ = -2 := Int.cast_injective (α := k) (by push_cast; exact sub_eq_zero.1 h)
  omega

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : Pinning k H Λ} {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
  (r₀ : FamilyAlong P.torus T₀ U₀) {r n : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)} {χ : Fin n → Λ}
  (hχ : ∀ j, κ j ∈ weightRows r₀.hom _ (χ j)) {deg : Λ →+ ℤ}
  (hdeg : ∀ α ∈ P.simpleRoots, deg α = 2) {weight : Fin n → ℤ}
  (hw : ∀ j, 2 * weight j = -deg (χ j))

include hG hχ hdeg hw in
/-- **Split functionals**: a functional `θ'` that is `θ` on the weights of positive height and
vanishes on the other weights after a unipotent automorphism, and on the coordinates of a dual frame
for `θ`, vanishes on these weights. -/
theorem eq_zero_of_unipotent {θ : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k}
    (h₀ : ∀ ψ, -ψ ∉ P.simpleRoots → ∀ v ∈ weightRows r₀.hom _ ψ, θ v = 0) {I : Finset (Fin n)}
    (hI : ∀ m ≤ 0, ∀ g, T₀.cech _ 0 g = 0 →
      T₀.ι₀.mapRows g.1 ∈ ⨆ (ψ : Λ) (_ : deg ψ = 2 * (m - 1)), weightRows r₀.hom _ ψ →
        (∀ i ∈ I, weight i = m → θ ((adjointDerivation T₀.P hd
          (T₀.ι₀.mapRows g.1)).2.mapRows (κ i)) = 0) → g = 0)
    {θ' : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k}
    (h : ∀ ψ, deg ψ < 0 → ∀ v ∈ weightRows r₀.hom _ ψ, θ' v = θ v) (hκ : ∀ i ∈ I, θ' (κ i) = 0)
    (a : TwoChartTorsor.Hom (AlgHom.id k k) T₀ T₀)
    (ha : ∀ ψ, ∀ v ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ,
      a.homOverlap.mapRows v - v ∈ ⨆ (φ : Λ) (_ : deg φ < deg ψ), weightRows r₀.hom _ φ)
    (h' : ∀ ψ, 0 ≤ deg ψ → ∀ v ∈ weightRows r₀.hom _ ψ, θ' (a.homOverlap.mapRows v) = 0) (ψ : Λ)
    (hψ : 0 ≤ deg ψ) {v : T₀.P.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r₀.hom _ ψ) :
    θ' v = 0 := by
  have hc := isComatrix_antipode_adjoint hd
  choose p hp using exists_rowPart r₀.hom hc
  choose p₀ hp₀ using exists_rowPart r₀.hom₀ hc
  choose p₁ hp₁ using exists_rowPart r₀.hom₁ hc
  have hpW (ψ v) : p ψ v ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ := fun j ↦ by
    rw [hp]
    exact coact_weightPart _ _ _
  have hp' {φ ψ : Λ} (hφ : φ ≠ ψ) {v}
      (hv : v ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) φ) : p ψ v = 0 :=
    (r₀.hom.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ (hp ψ v j).trans
      ((weightPart_eq_zero hφ (hv j)).trans (map_zero r₀.hom.toAlgHom).symm)))
  obtain ⟨s, hs⟩ : ∃ s : Finset Λ, ∀ v, ∑ ψ ∈ s, p ψ v = v := by
    classical
    obtain ⟨s, hs⟩ := exists_weightRows_eq_bot r₀.hom hc
    refine ⟨s, fun v ↦ (r₀.hom.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ ?_))⟩
    obtain ⟨t, ht⟩ := exists_sum_weightPart U₀.P.coaction
      (r₀.hom.toAlgHom ((v : Fin r → T₀.P) j))
    refine Eq.trans ?_ (ht (s ∪ t) Finset.subset_union_right)
    rw [← Finset.sum_subset Finset.subset_union_left fun ψ _ hψ ↦ ?_, map_sum,
      AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    · exact Finset.sum_congr rfl fun ψ _ ↦ hp ψ v j
    · have h := hpW ψ v
      rw [hs ψ hψ, Submodule.mem_bot] at h
      rw [← hp, h]
      exact map_zero r₀.hom.toAlgHom
  let l : Λ →+ k := (Int.castAddHom k).comp deg
  obtain ⟨e, he⟩ := exists_torusRow r₀.hom hd l
  obtain ⟨e₀, he₀⟩ := exists_torusRow r₀.hom₀ hd l
  obtain ⟨e₁, he₁⟩ := exists_torusRow r₀.hom₁ hd l
  let f : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k]
      (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] T₀.P.rows fun i j ↦ antipode k (d j i) :=
    LinearMap.mk₂ k (fun x v ↦ (adjointDerivation T₀.P hd x).2.mapRows v)
      (fun x y v ↦ Subtype.ext (funext fun j ↦ congrArg (fun δ : verticalDerivations T₀.P ↦
        δ.1 ((v : Fin r → T₀.P) j)) (map_add (adjointDerivation T₀.P hd) x y)))
      (fun c x v ↦ Subtype.ext (funext fun j ↦ congrArg (fun δ : verticalDerivations T₀.P ↦
        δ.1 ((v : Fin r → T₀.P) j)) (map_smul (adjointDerivation T₀.P hd) c x)))
      (fun x v v' ↦ map_add _ _ _) fun c x v ↦ map_smul _ _ _
  have hl (ψ : Λ) (v : T₀.P.rows fun i j ↦ antipode k (d j i)) : l ψ • v = deg ψ • v :=
    Int.cast_smul_eq_zsmul k _ v
  have h₀' : T₀.ι₀.mapRows e₀ = e := (r₀.hom.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦
    (DFunLike.congr_fun r₀.comm₀ _).trans ((congrArg U₀.ι₀.toAlgHom (he₀ j)).trans
      ((U₀.ι₀.toAlgHom.commutes _).trans (he j).symm))))
  have h₁' : T₀.ι₁.mapRows e₁ = e := (r₀.hom.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦
    (DFunLike.congr_fun r₀.comm₁ _).trans ((congrArg U₀.ι₁.toAlgHom (he₁ j)).trans
      ((U₀.ι₁.toAlgHom.commutes _).trans (he j).symm))))
  refine eq_zero_of_graded (deg := deg) (W := fun ψ ↦ (weightRows r₀.hom _ ψ).restrictScalars k)
    (p := p) (s := s) (f := f) (e := e) (θ := θ) (a := a.homOverlap.mapRows)
    (κ := fun i : I ↦ κ i) (χ := fun i ↦ χ i)
    (G := (T₀.sections _ 0).map (T₀.ι₀.mapRows ∘ₗ LinearMap.fst k _ _))
    ?_ hs hpW (fun φ ψ hφ v hv ↦ hp' hφ hv) ?_ ?_ ?_ ?_ (fun ψ hψ v hv ↦ h ψ hψ v hv) ?_ ?_ ?_
    (fun ψ hψ v hv ↦ h' ψ hψ v hv) (fun i ↦ hχ i) (fun i ↦ hκ i i.2) ?_ ?_ ?_ hψ hv
  · refine fun ψ hψ ↦ by_contra fun h ↦ Int.not_even_iff_odd.2 hψ ?_
    exact even_of_weightRows_ne_bot hG r₀.hom hd hdeg fun h' ↦
      h (by rw [h', Submodule.restrictScalars_bot])
  · exact fun φ ψ x hx v hv ↦ mapRows_mem_weightRows r₀.hom hd hx hv
  · refine fun j ↦ Set.mem_of_eq_of_mem (he j) ((U₀.P.isAlgebraCoaction.algHom.commutes _).trans ?_)
    simp [Algebra.TensorProduct.algebraMap_apply, AddMonoidAlgebra.one_def]
  · exact fun ψ v hv ↦ (mapRows_torusRow r₀.hom hd l he hc hv).trans (hl ψ v)
  · exact fun ψ hψ v hv ↦ h₀ ψ (fun h ↦ hψ (by simpa using congrArg Neg.neg (hdeg _ h))) v hv
  · exact surjective_mapRows (TwoChartTorsor.surjective_map_id Function.surjective_id C.A) hc _
  · intro ψ v hv φ hφ
    have hx := ha ψ v hv
    generalize a.homOverlap.mapRows v - v = x at hx ⊢
    rw [iSup_subtype'] at hx
    induction hx using Submodule.iSup_induction' with
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mem φ' x hx => exact hp' (by rintro rfl; exact hφ.not_gt φ'.2) hx
  · exact fun x v ↦ Subtype.ext (funext fun j ↦ apply_adjointDerivation hd a.homOverlap x _)
  · have h₂ : T₀.ι₀.mapRows (a.hom₀.mapRows e₀) = a.homOverlap.mapRows e := by
      rw [← h₀']
      exact Subtype.ext (funext fun j ↦ (DFunLike.congr_fun a.comm₀ _).symm)
    have h₃ : T₀.ι₁.mapRows (a.hom₁.mapRows e₁) = a.homOverlap.mapRows e := by
      rw [← h₁']
      exact Subtype.ext (funext fun j ↦ (DFunLike.congr_fun a.comm₁ _).symm)
    refine ⟨(a.hom₀.mapRows e₀ - e₀, a.hom₁.mapRows e₁ - e₁), LinearMap.mem_ker.2 ?_, ?_⟩
    · rw [cech_zero_apply, map_sub, map_sub, h₂, h₃, h₀', h₁', sub_self]
    · rw [LinearMap.comp_apply, LinearMap.fst_apply, map_sub, h₂, h₀']
  · rintro ψ _ ⟨g, hg, rfl⟩
    refine ⟨(p₀ ψ g.1, p₁ ψ g.2), LinearMap.mem_ker.2 ?_, ?_⟩
    · rw [cech_zero_apply, ← rowPart_mapRows r₀.hom hc r₀.comm₀ (hp ψ) (hp₀ ψ),
        ← rowPart_mapRows r₀.hom hc r₀.comm₁ (hp ψ) (hp₁ ψ), ← map_sub, ← cech_zero_apply,
        LinearMap.mem_ker.1 hg, map_zero]
    · exact (rowPart_mapRows r₀.hom hc r₀.comm₀ (hp ψ) (hp₀ ψ) _).symm
  · rintro n hn ⟨m, rfl⟩ _ ⟨g, hg, rfl⟩ hx hgκ
    have hle : ⨆ (ψ : Λ) (_ : deg ψ = m + m), (weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ
        |>.restrictScalars k) ≤ (⨆ (ψ : Λ) (_ : deg ψ = 2 * (m + 1 - 1)),
          weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ).restrictScalars k :=
      iSup₂_le fun ψ hψ v hv ↦ Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem (by omega) hv)
    rw [hI (m + 1) (by omega) g (LinearMap.mem_ker.1 hg) (hle hx) fun i hi hi' ↦
      hgκ ⟨i, hi⟩ (by have := hw i; dsimp only; omega)]
    exact map_zero _

end SatakeTheory.CoarseFunctor

end
