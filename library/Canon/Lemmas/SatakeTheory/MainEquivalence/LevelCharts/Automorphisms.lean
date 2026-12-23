import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.CechAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.Evaluation
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.Basic

/-!
# Automorphisms that fix a level frame

A derivation along a map of families of torsors that kills the parameters is an infinitesimal
automorphism.  It is determined by its values at generating sections of a twist, and so by its
values on the `N`-fold zeros of the coordinate if `N` is large.

## Main result

* `SatakeTheory.MainEquivalence.eq_zero_of_eval₀_eq_zero`: automorphisms that fix a level frame of a
  high order are trivial.
-/

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor IsSelfPairing)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n a : ℕ} {c : Fin n → Fin n → H}

/-- An equivariant derivation over the zero derivation that kills generating sections of the bundle
of a comatrix is zero, if the entries of the comatrix generate the functions on the group. -/
theorem IsTorsorDerivation.eq_zero_of_mapRows_eq_zero {B B' : Type u} [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B}
    {P' : AffineTorsor k H B'} {g : AffineTorsor.Hom ψ P P'} {δ : P →ₗ[k] P'}
    (hδ : IsTorsorDerivation g 0 δ) (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {v : Fin a → P.rows c} (hv : Submodule.span B (Set.range v) = ⊤)
    (h : ∀ i, hδ.mapRows (v i) = 0) : δ = 0 := by
  have hrows : ∀ w : P.rows c, hδ.mapRows w = 0 := fun w ↦ by
    have hw : w ∈ Submodule.span B (Set.range v) := hv ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; exact h i
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => simp [hδ.mapRows_smul, hx]
  refine LinearMap.ext fun a ↦ ?_
  have ha : a ∈ Algebra.adjoin B _ := P.isTorsor.adjoin_entries_eq_top hc htop ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, j, rfl⟩ := hx
    exact congrFun (congrArg Subtype.val (hrows ⟨v, hv⟩)) j
  | algebraMap b => simp [hδ.apply_algebraMap]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => simp [hδ.leibniz, hx, hy]

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {C : TwoChartCurve k} {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
  {h : TwoChartTorsor.Hom f T T'}

/-- Derivations act linearly over the functions along the curve. -/
theorem FamilyDerivation.eval₀_tmul_smul (x : FamilyDerivation h) {I : Ideal C.A₀} (b : C.A₀)
    (e : EvalModule T.P₀ c I) :
    x.eval₀ (((1 : R) ⊗ₜ[k] b) • e) = ((1 : R') ⊗ₜ[k] b) • x.eval₀ e := by
  have h1 : x.base 1 = 0 := by simpa using x.leibniz 1 1
  obtain ⟨v, rfl⟩ := EvalModule.mk_surjective _ _ _ e
  rw [eval₀_mk, ← map_smul, ← map_smul]
  refine congrArg (EvalModule.mk T'.P₀ c I) ((x.isDerivation₀.mapRows_smul _ v).trans ?_)
  rw [LinearMap.rTensor_tmul, h1, TensorProduct.zero_tmul, zero_smul, add_zero]
  simp

/-- A derivation that kills the parameters and generating sections is zero. -/
theorem FamilyDerivation.eq_zero_of_mapPair_eq_zero {x : FamilyDerivation h} (hx : x.base = 0)
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hgen : T.IsGenerating v)
    (hv : ∀ i, x.mapPair (v i) = 0) : x = 0 := by
  have h₀ := x.isDerivation₀
  have h₁ := x.isDerivation₁
  have h₂ := x.isDerivation
  rw [hx, LinearMap.rTensor_zero] at h₀ h₁ h₂
  have e₀ := h₀.eq_zero_of_mapRows_eq_zero hc htop hgen.1 fun i ↦ congrArg Prod.fst (hv i)
  have e₁ := h₁.eq_zero_of_mapRows_eq_zero hc htop hgen.2 fun i ↦ congrArg Prod.snd (hv i)
  refine FamilyDerivation.ext hx e₀ e₁ (h₂.eq_zero_of_mapRows_eq_zero hc htop
    (T.ι₀.span_mapRows_eq_top hc hgen.1) fun i ↦ Subtype.ext (funext fun j ↦ ?_))
  exact (x.map_ι₀ _).trans (by rw [e₀, LinearMap.zero_apply, map_zero]; rfl)

end SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n ℓ N : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R}

/-- **Automorphisms that fix a level frame of high order are trivial**: a derivation along a map of
families that kills the parameters and a level frame of an order greater than twice a twist with
generating sections is zero. -/
theorem eq_zero_of_eval₀_eq_zero {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {a : ℕ} {m : ℤ} {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : ∀ i, v i ∈ T.sections c m)
    (hgen : T.IsGenerating v) (hN : 2 * m < N)
    {φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})} (hφ : IsLevelFrame T φ)
    {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S} {T' : TwoChartTorsor H C S}
    {h : TwoChartTorsor.Hom f T T'} (D : FamilyDerivation h) (hD : ∀ b, D.base b = 0)
    (hD' : ∀ j, D.eval₀ (φ j) = 0) : D = 0 := by
  have hD0 : D.base = 0 := LinearMap.ext hD
  have h1 (e : EvalModule T.P₀ c (Ideal.span {C.t ^ N})) : D.eval₀ e = 0 := by
    obtain ⟨b, hb⟩ := hφ
    rw [← b.sum_repr e, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [FamilyDerivation.eval₀_smul, hD, zero_smul, add_zero, hb, Algebra.TensorProduct.tmul_pow,
      one_pow, FamilyDerivation.eval₀_tmul_smul, hD', smul_zero, smul_zero]
  refine FamilyDerivation.eq_zero_of_mapPair_eq_zero hD0 hc htop hgen fun i ↦ ?_
  have h2 := (EvalModule.mk_eq_zero _ _ _).1 (h1 (EvalModule.mk _ _ _ (v i).1))
  rw [constIdeal, Ideal.map_span, Set.image_singleton, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h2
  obtain ⟨p, -, hp⟩ := h2
  refine TwoChartTorsor.eq_zero_of_fst_eq_smul (v := fun i ↦ h.mapPair (v i)) hσ hc
    (fun i ↦ LinearMap.mem_ker.2 ?_) (h.isGenerating hc hgen) le_rfl (D.mapPair_mem_sections (hv i))
    hN (p := p) ?_
  · rw [h.cech_mapPair, LinearMap.mem_ker.1 (hv i), map_zero]
  · exact hp.symm.trans (by simp)

end SatakeTheory.MainEquivalence
