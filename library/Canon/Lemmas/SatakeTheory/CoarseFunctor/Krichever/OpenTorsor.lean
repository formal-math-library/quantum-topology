import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Cofactors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Minors
import Canon.RingTheory.LaurentSeries.Derivation

/-!
# Torsors on a curve without one point

Let `B` be the expansions at a point of the functions on a curve without this point, and let a
system of sections over the curve without the point have entries in the Laurent series over a ring
`Z`.  If its sections for the trivial representation are the functions with coefficients in `Z`, if
vector fields keep it and if the sections for one representation represent almost all classes of
series, then sections and dual sections resolve the identity.  So the functions of the system with
coefficients in a small ring are a torsor on the curve without the point.

## Main definitions

* `SatakeTheory.CoarseFunctor.seriesField`: a vector field in the coordinate of a point.
* `SatakeTheory.CoarseFunctor.functionsOver`: the functions on a curve with coefficients in a ring.

## Main results

* `SatakeTheory.CoarseFunctor.SectionSystem.exists_resolution`: resolutions of the identity.
* `SatakeTheory.CoarseFunctor.SectionSystem.exists_isTorsorOrder`: torsors with small coefficients.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory HopfAlgebra LaurentSeries Matrix RightComodule
open TensorProduct

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

/-- The field `h d/dt` on Laurent series. -/
def seriesField {R : Type*} [CommRing R] (h : R⸨X⸩) : Derivation R R⸨X⸩ R⸨X⸩ :=
  h • Derivation.mk' (derivative R) derivative_mul

theorem seriesField_apply {R : Type*} [CommRing R] (h x : R⸨X⸩) :
    seriesField h x = h * derivative R x :=
  rfl

variable {k : Type u} [Field k] (R : Type*) [CommRing R] [Algebra k R]

variable {R} in
/-- Maps of the coefficients commute with the derivative. -/
theorem mapSeries_derivative {Z : Type*} [CommRing Z] [Algebra k Z] (f : R →ₐ[k] Z) (x : R⸨X⸩) :
    mapSeries f (derivative R x) = derivative Z (mapSeries f x) := by
  ext n
  simp [derivative_apply, hasseDeriv_coeff]

/-- The functions on a curve with coefficients in `R`. -/
def functionsOver (B : Subalgebra k k⸨X⸩) : Subalgebra R R⸨X⸩ :=
  Algebra.adjoin R (mapSeries (Algebra.ofId k R) '' B)

variable {R}

theorem mem_functionsOver {B : Subalgebra k k⸨X⸩} {x : R⸨X⸩} : x ∈ functionsOver R B ↔
    x ∈ Submodule.span R (mapSeries (Algebra.ofId k R) '' B) := by
  have h : (Submonoid.closure (mapSeries (Algebra.ofId k R) '' B) : Set R⸨X⸩) =
      mapSeries (Algebra.ofId k R) '' B :=
    congrArg SetLike.coe (Submonoid.closure_eq (B.toSubmonoid.map (mapSeries (Algebra.ofId k R))))
  rw [functionsOver, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, h]

/-- Fields with coefficients in `k` keep the functions over `R`. -/
theorem seriesField_mem_functionsOver {B : Subalgebra k k⸨X⸩} {h : k⸨X⸩}
    (hh : ∀ b ∈ B, h * derivative k b ∈ B) {x : R⸨X⸩} (hx : x ∈ functionsOver R B) :
    seriesField (mapSeries (Algebra.ofId k R) h) x ∈ functionsOver R B := by
  rw [mem_functionsOver] at hx ⊢
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    refine Submodule.subset_span ⟨_, hh b hb, ?_⟩
    rw [map_mul, seriesField_apply, mapSeries_derivative]

/-- Functions with bounded poles over `R` are finite over `R`. -/
theorem exists_fg_functionsOver {B : Subalgebra k k⸨X⸩} {J : Set ℤ} {M : ℤ}
    (hJ : ∀ m, M ≤ m → m ∈ J) (hB : ∀ b ∈ B, (∀ m ∉ J, b.coeff m = 0) → b = 0) (N : ℤ) :
    ∃ F : Submodule R R⸨X⸩, F.FG ∧ (∀ s ∈ F, s ∈ functionsOver R B) ∧
      ∀ s ∈ functionsOver R B, (∀ m < N, s.coeff m = 0) → s ∈ F := by
  let E : Submodule k k⸨X⸩ :=
    { carrier := {b | b ∈ B ∧ ∀ m ∈ Set.Iio N, b.coeff m = 0}
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun m hm => by simp [ha.2 m hm, hb.2 m hm]⟩
      zero_mem' := ⟨zero_mem _, fun m _ => HahnSeries.coeff_zero⟩
      smul_mem' := fun c b hb => ⟨B.smul_mem hb.1 c, fun m hm => by simp [hb.2 m hm]⟩ }
  have : Module.Finite k E := by
    let l : E →ₗ[k] (Finset.Ico N M → k) :=
      { toFun := fun b m => (b : k⸨X⸩).coeff m
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine Module.Finite.of_injective l
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun b hb => ?_))
    refine Subtype.ext (hB b b.2.1 fun m hm => ?_)
    obtain h | h := lt_or_ge m N
    · exact b.2.2 m h
    · exact congrFun hb ⟨m, Finset.mem_Ico.2 ⟨h, not_le.1 (mt (hJ m) hm)⟩⟩
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg (N := E)).1 this
  refine ⟨Submodule.span R (mapSeries (Algebra.ofId k R) '' s), ?_, fun x hx => ?_,
    fun x hx hN => ?_⟩
  · exact Submodule.fg_span (s.finite_toSet.image _)
  · refine (Submodule.span_le (p := Subalgebra.toSubmodule (functionsOver R B))).2 ?_ hx
    rintro _ ⟨b, hb, rfl⟩
    have hb' : b ∈ E := hs ▸ Submodule.subset_span hb
    exact Algebra.subset_adjoin ⟨b, hb'.1, rfl⟩
  · refine Submodule.span_le.2 ?_ (mem_span_of_coeff_eq_zero (E := Subalgebra.toSubmodule B)
      (N := Set.Iio N) (mem_functionsOver.1 hx) hN)
    rintro _ ⟨b, hb, rfl⟩
    have hb' : b ∈ Submodule.span k (s : Set k⸨X⸩) := hs ▸ hb
    have := Submodule.mem_map_of_mem (f := (mapSeries (Algebra.ofId k R)).toLinearMap) hb'
    rw [Submodule.map_span] at this
    exact Submodule.span_le_restrictScalars k R _ this

/-- **Sections and dual sections resolve the identity** on a curve without one point. -/
theorem SectionSystem.exists_resolution [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {Z : Type v} [CommRing Z] [Algebra k Z]
    (L : SectionSystem k H Z⸨X⸩) {B : Subalgebra k k⸨X⸩}
    (hL : ∀ z : Z⸨X⸩, (1 : k) ⊗ₜ z ∈ L.sections (𝟙_ (FDComod.{u, u} k H)) ↔ z ∈ functionsOver Z B)
    {J : Set ℤ} {M : ℤ} (hJ : ∀ m, M ≤ m → m ∈ J) (hJ' : ∀ m ∈ J, -M ≤ m)
    (hB : ∀ w : k⸨X⸩, ∃ b ∈ B, ∀ m ∉ J, b.coeff m = w.coeff m)
    (hB' : ∀ b ∈ B, (∀ m ∉ J, b.coeff m = 0) → b = 0) {ι : Type*} [Fintype ι] {h f : ι → k⸨X⸩}
    (hf : ∀ i, f i ∈ B) (hh : ∀ i, ∀ b ∈ B, h i * derivative k b ∈ B)
    (hhf : ∑ i, h i * derivative k (f i) = 1)
    (hhL : ∀ i (V : FDComod.{u, u} k H), ∀ v ∈ L.sections V, ((seriesField
      (mapSeries (Algebra.ofId k Z) (h i))).restrictScalars k : Z⸨X⸩ →ₗ[k] Z⸨X⸩).lTensor V v ∈
        L.sections V)
    {n : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin n) k V)
    (hdet : (Matrix.of (FDComod.coeff V b)).det = 1) {I : Fin n → Set ℤ} {N : ℤ}
    (hI : ∀ i, ∀ m ∈ I i, -N ≤ m)
    (hV : ∀ w : Fin n → Z⸨X⸩, ∃ v ∈ L.sections V, ∀ i, ∀ m ∉ I i,
      (FDComod.coordTensor b Z⸨X⸩ i v).coeff m = (w i).coeff m) :
    ∃ (m : ℕ) (v φ : Fin m → Fin n → Z⸨X⸩),
      (∀ a i, colCoord k (FDComod.coeff V b) (v a) i ∈ L.functions) ∧
      (∀ a j, rowCoord k (FDComod.coeff V b) (φ a) j ∈ L.functions) ∧
      ∑ a, vecMulVec (v a) (φ a) = 1 := by
  set c := FDComod.coeff V b
  have hc : FDComod.IsComatrix (k := k) c := FDComod.isComatrix_coeff V b
  let S := functionsOver Z B
  have hS (s : S) : AlgHom.id k Z⸨X⸩ (algebraMap S Z⸨X⸩ s) ⊗ₜ 1 ∈ L.functions :=
    (L.tmul_one_mem_iff hμ).2 ((hL _).2 s.2)
  let T := L.order (AlgHom.id k Z⸨X⸩) hS
  have hT (z : Z⸨X⸩ ⊗[k] H) : z ∈ T ↔ z ∈ L.functions := by
    rw [SectionSystem.mem_order, Algebra.TensorProduct.map_id]
    rfl
  let Λ : Submodule Z (Fin n → Z⸨X⸩) := (latticeOf k c T).restrictScalars Z
  have hcol (D : Z⸨X⸩ →ₗ[k] Z⸨X⸩) (v : Fin n → Z⸨X⸩) (i : Fin n) :
      D.rTensor H (colCoord k c v i) = colCoord k c (D ∘ v) i := by
    simp [colCoord, mulVec, dotProduct, groupMatrixInv]
  have := DivisionRing.toRatAlgebra (R := k)
  have : Algebra ℚ Z := ((algebraMap k Z).comp (algebraMap ℚ k)).toAlgebra
  have key := span_det_eq_top (J := I) (M := max (M + 1) N) (Λ := Λ) (S := S)
    (D := fun i => seriesField (mapSeries (Algebra.ofId k Z) (h i)))
    (f := fun i => ⟨mapSeries (Algebra.ofId k Z) (f i), Algebra.subset_adjoin ⟨_, hf i, rfl⟩⟩)
    (fun i m hm => ?_) (fun w => ?_) (exists_fg_functionsOver hJ hB') (fun m hm => ?_)
    (fun v hv => ?_) (fun i s hs => seriesField_mem_functionsOver (hh i) hs) (fun i v hv => ?_) ?_
  · obtain ⟨m, v, φ, hv, hφ, h⟩ := exists_resolution_of_span_det hc hdet key
    exact ⟨m, v, φ, fun a i => (hT _).1 (hv a i), fun a j => (hT _).1 (hφ a j), h⟩
  · have := hI i m hm
    omega
  · obtain ⟨v, hv, h⟩ := hV w
    refine ⟨fun j => FDComod.coordTensor b Z⸨X⸩ j v, fun i => (hT _).2 ?_, h⟩
    rw [← coordinate_coord]
    exact (L.mem_sections_iff hμ b).1 hv i
  · obtain ⟨b, hb, h⟩ := hB (HahnSeries.single m 1)
    have hmJ (i : ℤ) (hi : i ≤ m) : i ∉ J := fun hiJ => by
      have := hJ' i hiJ
      omega
    refine ⟨_, Algebra.subset_adjoin ⟨b, hb, rfl⟩, ?_, fun i hi => ?_⟩
    · rw [coeff_mapSeries, h m (hmJ m le_rfl), HahnSeries.coeff_single_same, map_one]
    · rw [coeff_mapSeries, h i (hmJ i hi.le), HahnSeries.coeff_single_of_ne hi.ne, map_zero]
  · exact (hL _).1 ((L.tmul_one_mem_iff hμ).1 ((hT _).1 (exists_sum_vecMulVec_eq_det hc hdet hv).1))
  · refine fun j => (hT _).2 ?_
    have h := SectionSystem.rTensor_mem (hhL i) ((hT _).1 (hv j))
    rwa [hcol] at h
  · refine (Ideal.eq_top_iff_one _).2 ?_
    have h1 : (1 : S) = ∑ i, ⟨_, seriesField_mem_functionsOver (R := Z) (hh i)
        (Algebra.subset_adjoin ⟨_, hf i, rfl⟩)⟩ := Subtype.ext <| by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine (map_one (mapSeries (Algebra.ofId k Z))).symm.trans ?_
      rw [← hhf, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mapSeries_derivative]; rfl
    rw [h1]
    exact sum_mem fun i _ => Ideal.subset_span ⟨i, rfl⟩

/-- Functions on a curve stay functions under a map of the coefficients. -/
theorem mapSeries_mem_functionsOver {Z : Type*} [CommRing Z] [Algebra k Z] (f : R →ₐ[k] Z)
    {B : Subalgebra k k⸨X⸩} {x : R⸨X⸩} (hx : x ∈ functionsOver R B) :
    mapSeries f x ∈ functionsOver Z B := by
  rw [mem_functionsOver] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    have h : mapSeries f (r • x) = f r • mapSeries f x := by ext n; simp
    rw [h]
    exact Subalgebra.smul_mem _ hx _
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    refine Algebra.subset_adjoin ⟨b, hb, ?_⟩
    ext n
    simp

/-- A series with small coefficients is a function on a curve if it is one over a larger ring. -/
theorem mem_functionsOver_of_mapSeries {Z : Type*} [CommRing Z] [Algebra k Z] {f : R →ₐ[k] Z}
    (hf : Function.Injective f) {B : Subalgebra k k⸨X⸩} {x : R⸨X⸩}
    (hx : mapSeries f x ∈ functionsOver Z B) : x ∈ functionsOver R B :=
  mem_functionsOver.2 (mem_span_of_mapSeries hf (mem_functionsOver.1 hx))

/-- **Torsors with small coefficients**: if sections and dual sections resolve the identity, the
functions of the system with coefficients in a small ring are a torsor on the curve without one
point.  The ring may contain the coefficients of any small family of series. -/
theorem SectionSystem.exists_isTorsorOrder {H : Type u} [CommRing H] [HopfAlgebra k H]
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {Z : Type v} [CommRing Z] [Algebra k Z]
    (L : SectionSystem k H Z⸨X⸩) {B : Subalgebra k k⸨X⸩}
    (hL : ∀ z : Z⸨X⸩, (1 : k) ⊗ₜ z ∈ L.sections (𝟙_ (FDComod.{u, u} k H)) ↔ z ∈ functionsOver Z B)
    {n m : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    {v φ : Fin m → Fin n → Z⸨X⸩} (hv : ∀ a i, colCoord k c (v a) i ∈ L.functions)
    (hφ : ∀ a j, rowCoord k c (φ a) j ∈ L.functions) (hres : ∑ a, vecMulVec (v a) (φ a) = 1)
    {κ : Type u} (x : κ → Z⸨X⸩) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (f : R →ₐ[k] Z)
      (T : Subalgebra (functionsOver R B) (R⸨X⸩ ⊗[k] H)), Function.Injective f ∧
      (∀ i, x i ∈ (mapSeries f).range) ∧
      (∀ z, z ∈ T ↔ Algebra.TensorProduct.map (mapSeries f) (AlgHom.id k H) z ∈ L.functions) ∧
      IsTorsorOrder T := by
  obtain ⟨R, _, _, f, hf, h⟩ := exists_small_series (k := k)
    (Sum.elim x fun p : ULift.{u} ((Fin m × Fin n) ⊕ (Fin m × Fin n)) =>
      p.down.elim (fun p => v p.1 p.2) fun p => φ p.1 p.2)
  have hfs : Function.Injective (mapSeries f) := fun x y h => HahnSeries.ext <| funext fun n =>
    hf (congrArg (fun z => HahnSeries.coeff z n) h)
  have hv₁ (a i) : ∃ y, mapSeries f y = v a i := h (.inr ⟨.inl (a, i)⟩)
  have hφ₁ (a j) : ∃ y, mapSeries f y = φ a j := h (.inr ⟨.inr (a, j)⟩)
  choose v' hv' using hv₁
  choose φ' hφ' using hφ₁
  refine ⟨R, _, _, f, L.order (mapSeries f) fun s => (L.tmul_one_mem_iff hμ).2
    ((hL _).2 (mapSeries_mem_functionsOver f s.2)), hf, fun i => h (.inl i), fun z => Iff.rfl, ?_⟩
  refine L.isTorsorOrder_order (fun x hx => ?_) hc hgen (v := v') (φ := φ') (fun a i => ?_)
    (fun a j => ?_) ?_
  · exact ⟨⟨x, mem_functionsOver_of_mapSeries hf ((hL _).1 ((L.tmul_one_mem_iff hμ).1 hx))⟩, rfl⟩
  · have h : Algebra.TensorProduct.map (mapSeries f) (AlgHom.id k H) (colCoord k c (v' a) i) =
        colCoord k c (v a) i := by
      simp [colCoord, mulVec, dotProduct, groupMatrixInv, hv']
    exact SectionSystem.mem_order.2 (h ▸ hv a i)
  · have h : Algebra.TensorProduct.map (mapSeries f) (AlgHom.id k H) (rowCoord k c (φ' a) j) =
        rowCoord k c (φ a) j := by
      simp [rowCoord, vecMul, dotProduct, groupMatrix, hφ']
    exact SectionSystem.mem_order.2 (h ▸ hφ a j)
  · refine Matrix.ext fun i j => hfs ?_
    rw [Matrix.sum_apply, map_sum, Matrix.one_apply, apply_ite (mapSeries f), map_one, map_zero,
      ← Matrix.one_apply, ← hres, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [vecMulVec_apply, hv', hφ']

end SatakeTheory.CoarseFunctor
