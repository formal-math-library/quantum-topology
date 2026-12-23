import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PolarValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SectionTorsor

/-!
# Local systems from functors of sections with poles at a point

Functors of sections of bundles on a curve without one point act on a linear category.  If the
sections of the trivial bundle and of a faithful one of determinant one correspond to coefficients
of their expansions at the point, they are the sections of the bundles of a torsor with connection,
with coefficients in a small ring that maps to the centre of the category.

## Main definitions

* `SatakeTheory.CoarseFunctor.sectionCoeffs`: the coefficients of the sections of a torsor.

## Main results

* `SatakeTheory.CoarseFunctor.PolarFunctors.exists_torsor`: the torsor.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory LaurentSeries AlgebraicSet ClassicalLanglands DerivedGeometry
open HopfAlgebra MonoidalCategory TensorProduct RightComodule Matrix
open scoped IsMulCommutative

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

section Coefficients

variable {k H R : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {B : Subalgebra k k⸨X⸩} {d : ℕ}

/-- The coefficients of the sections of the bundle of a representation, with matrix `c`, with poles
of order at most `n` at the point. -/
def sectionCoeffs (c : Fin d → Fin d → H) (T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H))
    (n : ℕ) : Submodule R (Fin d × ℤ → R) where
  carrier := {e | ∃ v ∈ latticeOf k c T, (∀ i, ∀ m < (-n : ℤ), (v i).coeff m = 0) ∧
    ∀ q, (v q.1).coeff q.2 = e q}
  add_mem' := by
    rintro _ _ ⟨v, hv, h, h'⟩ ⟨w, hw, g, g'⟩
    exact ⟨v + w, add_mem hv hw, fun i m hm => by simp [h i m hm, g i m hm],
      fun q => by simp [h', g']⟩
  zero_mem' := ⟨0, zero_mem _, fun _ _ _ => HahnSeries.coeff_zero, fun _ => HahnSeries.coeff_zero⟩
  smul_mem' := by
    rintro r _ ⟨v, hv, h, h'⟩
    refine ⟨algebraMap R (functionsOver R B) r • v, Submodule.smul_mem _ _ hv, fun i m hm => ?_,
      fun q => ?_⟩
    · rw [algebraMap_smul, Pi.smul_apply, HahnSeries.coeff_smul, h i m hm, smul_zero]
    · rw [algebraMap_smul, Pi.smul_apply, HahnSeries.coeff_smul, h', Pi.smul_apply]

/-- The coefficients of a series after a vector field. -/
theorem coeff_seriesField {k Z : Type*} [Field k] [CommRing Z] [Algebra k Z] {θ : k⸨X⸩} {y : Z⸨X⸩}
    {n e : ℕ} (hθ : ∀ i < (1 - e : ℤ), θ.coeff i = 0) (hy : ∀ i < (-n : ℤ), y.coeff i = 0) (i : ℤ) :
    (seriesField (mapSeries (Algebra.ofId k Z) θ) y).coeff i =
      ∑ j ∈ Finset.Icc (-n : ℤ) (i + e), (j * θ.coeff (i - j + 1)) • y.coeff j := by
  have hd (j : ℤ) : (derivative Z y).coeff j = (j + 1) • y.coeff (j + 1) := by
    simp [derivative_apply, hasseDeriv_coeff]
  change (mapSeries (Algebra.ofId k Z) θ * derivative Z y).coeff i = _
  rw [coeff_mul_of_bounds (a := 1 - e) (b := -(n : ℤ) - 1)
    (fun j hj => (congrArg (algebraMap k Z) (hθ j hj)).trans (map_zero _))
    fun j hj => by rw [hd, hy _ (by omega), smul_zero]]
  refine Finset.sum_nbij' (fun l => i - l + 1) (fun j => i - j + 1) (fun l hl => ?_)
    (fun j hj => ?_) (fun l _ => by ring) (fun j _ => by ring) fun l _ => ?_
  · rw [Finset.mem_Icc] at hl ⊢
    omega
  · rw [Finset.mem_Icc] at hj ⊢
    omega
  · rw [hd, show i - (i - l + 1) + 1 = l by ring, mul_smul, Algebra.smul_def (θ.coeff l)]
    change algebraMap k Z (θ.coeff l) * _ = _
    rw [Int.cast_smul_eq_zsmul, mul_smul_comm]

end Coefficients

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- **The residue theorem** for the curve without the point. -/
theorem coeff_mul_derivative_of_mem {b f : k⸨X⸩}
    (hb : b ∈ regularExpansions ht {ratPointImage x}ᶜ)
    (hf : f ∈ regularExpansions ht {ratPointImage x}ᶜ) : (b * derivative k f).coeff (-1) = 0 := by
  obtain ⟨U, -, _, hU⟩ := exists_isAffineOpen_ne (x := x)
  have hB := range_laurentExpansion ht hU
  obtain ⟨b, rfl⟩ := hB.ge hb
  obtain ⟨f, rfl⟩ := hB.ge hf
  exact coeff_laurentExpansion_mul_derivative ht (fun y hy => (hU y).2 hy) b f

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D] (P : PolarFunctors k H D)

include hμ

/-- **The torsor of functors of sections** on a curve without one point, with coefficients in a
small ring. -/
theorem PolarFunctors.exists_torsor {J : Set ℤ} {M : ℕ} (hJ : ∀ m, (M : ℤ) ≤ m → m ∈ J)
    (hJ' : ∀ m ∈ J, -(M : ℤ) ≤ m)
    (hgap : ∀ w : k⸨X⸩, ∃ f ∈ regularExpansions ht {ratPointImage x}ᶜ,
      ∀ m ∉ J, f.coeff m = w.coeff m)
    (hdual : ∀ l : k⸨X⸩, (∀ m ∉ J, l.coeff m = 0) →
      (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
        ∀ f ∈ regularExpansions ht {ratPointImage x}ᶜ,
          (l * (b * derivative k f)).coeff (-1) = 0) → l = 0)
    (hunit : ∀ n ≥ M, ∀ N, P.IsChartAt (PolarFunctors.unitBasis k H) (fun _ => J) n N)
    (hfun : ∀ f ∈ regularExpansions ht {ratPointImage x}ᶜ, ∃ e : ℕ,
      (∀ i < (-e : ℤ), f.coeff i = 0) ∧ P.HasOperator (fun i j => f.coeff (i - j)) e)
    (hfield : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
      θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∃ e : ℕ,
        (∀ i < (1 - e : ℤ), θ.coeff i = 0) ∧
          P.HasOperator (fun i j => j * θ.coeff (i - j + 1)) e)
    {d : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin d) k V)
    (hdet : (Matrix.of (FDComod.coeff V b)).det = 1)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin d × Fin d => FDComod.coeff V b p.1 p.2) = ⊤)
    {I : Fin d → Set ℤ} {N : ℕ} (hI : ∀ i m, (N : ℤ) ≤ m → m ∈ I i)
    (hI' : ∀ i, ∀ m ∈ I i, -(N : ℤ) ≤ m) (hV : ∀ n ≥ N, ∀ Y, P.IsChartAt b I n Y) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (f : R →ₐ[k] CatCenter D)
      (T : Subalgebra (functionsOver R (regularExpansions ht {ratPointImage x}ᶜ)) (R⸨X⸩ ⊗[k] H)),
      Function.Injective f ∧
      (∀ n ≥ N, ∀ (s : 𝟭 D ⟶ P.obj V n) (p), PolarFunctors.IsDualSection b I s p → ∀ q,
        PolarFunctors.sectionCoeff b s q ∈ (f : R →+* CatCenter D).range) ∧
      (∀ n ≥ N, P.naturalCoeffs b (f : R →+* CatCenter D) n = sectionCoeffs (V.coeff b) T n) ∧
      (∀ w : Fin d → R⸨X⸩, ∃! v, v ∈ latticeOf k (V.coeff b) T ∧
        ∀ i, ∀ m ∉ I i, (v i).coeff m = (w i).coeff m) ∧
      IsTorsorOrder T ∧ ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
        θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∀ z ∈ T,
          ((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
            R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T := by
  obtain ⟨h1, hspan⟩ := PolarFunctors.functions_eq_span (A := regularExpansions ht
    {ratPointImage x}ᶜ) hJ hJ' hgap (fun b hb f hf => coeff_mul_derivative_of_mem ht hb hf) hdual
      hunit hfun
  let L := P.sectionSystem h1
  obtain ⟨χ, hχ⟩ := PolarFunctors.exists_dual_series hV
  have hL (z : (CatCenter D)⸨X⸩) : (1 : k) ⊗ₜ z ∈ L.sections (𝟙_ (FDComod.{u, u} k H)) ↔
      z ∈ functionsOver (CatCenter D) (regularExpansions ht {ratPointImage x}ᶜ) := by
    rw [mem_functionsOver]
    exact Iff.of_eq (congrArg (z ∈ ·) hspan)
  have hLθ (θ : k⸨X⸩) (hθ : ∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
      θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) (V : FDComod.{u, u} k H) (v)
      (hv : v ∈ L.sections V) : ((seriesField (mapSeries (Algebra.ofId k (CatCenter D))
        θ)).restrictScalars k : (CatCenter D)⸨X⸩ →ₗ[k] (CatCenter D)⸨X⸩).lTensor V v ∈
          L.sections V := by
    obtain ⟨e, he, hP⟩ := hfield θ hθ
    exact hP.lTensor_mem_sections (fun n y hy i => coeff_seriesField he hy i) hv
  obtain ⟨R, _, _, f, T, hf, hr, hT, hT', hθ⟩ := L.exists_torsor ht hμ hL hLθ b hdet hgen hI'
    (fun w => PolarFunctors.exists_mem_sections_of_isChartAt hV w)
    fun p : ULift.{u} ((Fin d × ℤ) × Fin d) => χ p.down.1 p.down.2
  have hκ (n : ℕ) (hn : n ≥ N) (s : 𝟭 D ⟶ P.obj V n) (p) (hs : PolarFunctors.IsDualSection b I s p)
      (q) : PolarFunctors.sectionCoeff b s q ∈ (f : R →+* CatCenter D).range := by
    obtain ⟨y, hy⟩ := hr ⟨(p, q.1)⟩
    refine ⟨y.coeff q.2, ?_⟩
    rw [hχ n hn s p hs q]
    exact congrArg (HahnSeries.coeff · q.2) hy
  have hcol (v : Fin d → R⸨X⸩) : (fun i => (v i).map (f : R →+* CatCenter D)) ∈ L.columns b ↔
      v ∈ latticeOf k (V.coeff b) T := by
    rw [L.mem_columns_iff hμ]
    refine forall_congr' fun i => (Iff.of_eq ?_).trans (hT _).symm
    refine congrArg (· ∈ L.functions) ?_
    simp only [colCoord, mulVec, dotProduct, groupMatrixInv, of_apply, map_sum, one_mul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.map_tmul]
    rfl
  have hnat (n : ℕ) (hn : n ≥ N) :
      P.naturalCoeffs b (f : R →+* CatCenter D) n = sectionCoeffs (V.coeff b) T n := by
    refine Submodule.ext fun e => ⟨fun he => ?_, ?_⟩
    · have hn' (q : Fin d × ℤ) (hq : q.2 < -(n : ℤ)) : e q = 0 := by
        obtain ⟨s, hs⟩ := he
        refine hf ((hs q).trans ?_)
        rw [PolarFunctors.sectionCoeff, PolarFunctors.coefAt, P.coef_eq_zero V n hq,
          LinearMap.zero_apply, Limits.comp_zero, map_zero]
      let v (i) : R⸨X⸩ := HahnSeries.ofSuppBddBelow (fun m => e (i, m))
        ⟨-n, fun m hm => not_lt.1 fun h => hm (hn' (i, m) h)⟩
      obtain ⟨h, h'⟩ := (PolarFunctors.mem_naturalCoeffs_iff hV hf h1 hn (v := v)).1 he
      exact ⟨v, (hcol v).1 h, h', fun _ => rfl⟩
    · rintro ⟨v, hv, hv', h⟩
      have := (PolarFunctors.mem_naturalCoeffs_iff hV hf h1 hn (v := v)).2 ⟨(hcol v).2 hv, hv'⟩
      rwa [funext h] at this
  refine ⟨R, _, _, f, T, hf, hκ, hnat, fun w => existsUnique_of_exists_of_unique ?_ ?_, hT', hθ⟩
  · let n := N + ∑ i, (-(w i).order).toNat
    have hn : n ≥ N := Nat.le_add_right _ _
    have hw (i) (m : ℤ) (hm : m < -n) : (w i).coeff m = 0 := by
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      have := Finset.single_le_sum (f := fun i => (-(w i).order).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    obtain ⟨s, hs⟩ := PolarFunctors.exists_coef_eq (hV n hn) fun p => f ((w p.1.1).coeff p.1.2)
    have hs' (p : Fin d × ℤ) (hp : p.2 ∉ I p.1) :
        PolarFunctors.sectionCoeff b s p = f ((w p.1).coeff p.2) := by
      by_cases hpn : p.2 < -n
      · rw [PolarFunctors.sectionCoeff, PolarFunctors.coefAt, P.coef_eq_zero V n hpn,
          LinearMap.zero_apply, Limits.comp_zero, hw _ _ hpn, map_zero]
      · exact hs ⟨p, not_lt.1 hpn, hp⟩
    obtain ⟨F, r, hr, hF⟩ := PolarFunctors.exists_dual_sections hI (hV n hn)
    have he (q) : PolarFunctors.sectionCoeff b s q ∈ (f : R →+* CatCenter D).range := by
      have : PolarFunctors.sectionCoeff b s q = ∑ p ∈ F, PolarFunctors.sectionCoeff b s p *
          PolarFunctors.sectionCoeff b (r p) q := by
        refine CatCenter.ext _ _ fun N => Eq.trans ?_ (NatTrans.app_sum (F := 𝟭 D) (G := 𝟭 D) F N
          fun p => (PolarFunctors.sectionCoeff b s p * PolarFunctors.sectionCoeff b (r p) q :
            CatCenter D)).symm
        refine (PolarFunctors.sum_comp_comp (hF N) (s.app N) ((P.coefAt b n q).app N)).symm.trans
          (Finset.sum_congr rfl fun p _ => ?_)
        refine Eq.trans ?_ (CatCenter.mul_app (PolarFunctors.sectionCoeff b s p)
          (PolarFunctors.sectionCoeff b (r p) q) N).symm
        simp only [PolarFunctors.sectionCoeff, NatTrans.comp_app, Category.assoc]
      rw [this]
      exact sum_mem fun p hp => mul_mem ⟨_, (hs' p (hr p hp).1).symm⟩ (hκ n hn _ p (hr p hp) q)
    choose e he using he
    obtain ⟨v, hv, -, hv'⟩ := (hnat n hn).le (show e ∈ _ from ⟨s, he⟩)
    exact ⟨v, hv, fun i m hm => (hv' (i, m)).trans (hf ((he (i, m)).trans (hs' _ hm)))⟩
  · rintro v v' ⟨hv, h⟩ ⟨hv', h'⟩
    have hu := (hcol (v - v')).2 (sub_mem hv hv')
    have hx : ∑ i, b i ⊗ₜ[k] ((v - v') i).map (f : R →+* CatCenter D) ∈ P.sections V := by
      refine (congrArg (· ∈ P.sections V) ?_).mp hu
      rw [LinearMap.sum_apply]
      rfl
    have h0 := PolarFunctors.eq_zero_of_isChartAt hV hx fun i m hm => by
      rw [PolarFunctors.pairing_sum_basis_tmul, HahnSeries.map_coeff, Pi.sub_apply,
        HahnSeries.coeff_sub, h i m hm, h' i m hm, sub_self, map_zero]
    refine sub_eq_zero.1 (funext fun i => HahnSeries.ext (funext fun m => hf ?_))
    have := PolarFunctors.pairing_sum_basis_tmul (b := b)
      (fun i => ((v - v') i).map (f : R →+* CatCenter D)) i
    rw [h0, map_zero] at this
    exact (congrArg (HahnSeries.coeff · m) this).symm.trans (map_zero f).symm

end SatakeTheory.CoarseFunctor
