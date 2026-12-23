/-
Lemmas only: the completed skein of a manifold placed over a plane region.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Winding
import Canon.Lemmas.Geometry.SkeinCount.SeriesLift
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge

/-!
# The completed skein over a plane region

An oriented manifold that is placed in the space `F × ℝ` over a plane region `F` has links there. So
its completed skein, with a framing variable for each component, maps to the completed skein of the
region, where all these variables are `a`.

* `SkeinsOnBranes.exists_planeMap`: the map.
* `SkeinsOnBranes.exists_planeMap_sum`: its value on a series.
-/

open Skein SkeinStructure.BandBridge
open SkeinCount (framingVar rootVar CountSkein orderSubgroup)
open scoped Manifold ContDiff LaurentPolynomial LaurentSeries

noncomputable section

namespace SkeinsOnBranes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {F : Set ℂ}
  {j : M → EuclideanSpace ℝ (Fin 3)}

/-- The scalar `z ^ n a ^ e`, where all framing variables are `a`. -/
def planeScalar (n : ℤ) (e : ConnectedComponents M →₀ ℤ) : ℚ[T;T⁻¹]⸨X⸩ :=
  HahnSeries.single n (LaurentPolynomial.T (e.sum fun _ k => k))

/-- The exponents of the framing variables add up. -/
theorem planeScalar_add_single (n k : ℤ) (e : ConnectedComponents M →₀ ℤ)
    (m : ConnectedComponents M) : planeScalar n (e + .single m k) =
      planeScalar n e * HahnSeries.single 0 (LaurentPolynomial.T k) := by
  have h : (e + .single m k).sum (fun _ k => k) = e.sum (fun _ k => k) + k := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl]
  have h1 := HahnSeries.single_mul_single (a := n) (b := 0)
    (r := (LaurentPolynomial.T (e.sum fun _ k => k) : ℚ[T;T⁻¹])) (s := LaurentPolynomial.T k)
  rw [← LaurentPolynomial.T_add, add_zero, ← h] at h1
  exact h1.symm

/-- The scalar of the next degree. -/
theorem planeScalar_add_one (n : ℤ) (e : ConnectedComponents M →₀ ℤ) :
    planeScalar (n + 1) e = planeScalar n e * HahnSeries.single 1 1 := by
  have h1 := HahnSeries.single_mul_single (a := n) (b := 1)
    (r := (LaurentPolynomial.T (e.sum fun _ k => k) : ℚ[T;T⁻¹])) (s := 1)
  rw [mul_one] at h1
  exact h1.symm

/-- The link of a class in the skein of the region. -/
abbrev planeLink (hj : IsPlacement F o j) (c : OrientedLinkClass I M) : CountSkein F :=
  linkValue hj _ _ c

/-- The variable `z`. -/
theorem rootVar_sub : (↑rootVar - ↑rootVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩) = HahnSeries.single 1 1 :=
  LowDimensionalTopology.OoguriVafa.halfPower_sub_inv _

/-- A link with a coefficient of degree `n` has order `n`. -/
theorem smul_planeLink_mem (hj : IsPlacement F o j) {n N : ℤ} (h : N ≤ n)
    (e : ConnectedComponents M →₀ ℤ) (c : OrientedLinkClass I M) :
    planeScalar n e • planeLink hj c ∈ orderSubgroup F N := by
  obtain ⟨⟨k, b, hb⟩, rfl⟩ := Quotient.exists_rep c
  refine AddSubgroup.subset_closure ⟨_, planeScalar n e, fun m hm => ?_,
    congrArg _ (bandValue_eq_mk rfl)⟩
  exact HahnSeries.coeff_single_of_ne (by omega)

/-- **The crossing relation** with a coefficient. -/
theorem smul_planeLink_triple (hj : IsPlacement F o j) (n : ℤ) (e : ConnectedComponents M →₀ ℤ)
    {k l : ℕ} {bp bm : Fin k → ℝ × ℝ → M} {bz : Fin l → ℝ × ℝ → M} (hp : IsBandFamily I bp)
    (hm : IsBandFamily I bm) (hz : IsBandFamily I bz) (h : Homfly.IsFramedSkeinTriple o bp bm bz) :
    planeScalar n e • planeLink hj (.mk bp hp) - planeScalar n e • planeLink hj (.mk bm hm) =
      planeScalar (n + 1) e • planeLink hj (.mk bz hz) := by
  rw [← smul_sub, planeScalar_add_one, mul_smul, ← rootVar_sub]
  exact congrArg _ (linkValue_triple hj hp hm hz h)

/-- **The framing relation** with a coefficient. -/
theorem smul_planeLink_twist (hj : IsPlacement F o j) (n : ℤ) (e : ConnectedComponents M →₀ ℤ)
    {k : ℕ} {b : Fin k → ℝ × ℝ → M} {i : Fin k} {c : ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hc : IsBandFamily I (Function.update b i c)) (h : IsFramingTwistAt o b i c)
    (m : ConnectedComponents M) :
    planeScalar n e • planeLink hj (.mk _ hc) =
      planeScalar n (e + .single m 1) • planeLink hj (.mk b hb) := by
  rw [planeScalar_add_single, mul_smul]
  refine congrArg _ ((linkValue_twist hj hb hc h).trans ?_)
  rw [inv_inv]
  rfl

/-- **The circle relation** with a coefficient. -/
theorem smul_planeLink_circle (hj : IsPlacement F o j) (n : ℤ) (e : ConnectedComponents M →₀ ℤ)
    {k : ℕ} {b : Fin k → ℝ × ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I (Fin.append b (Homfly.circleBand ψ))) (hψ : IsOrientedBall o ψ)
    (hd : Disjoint (ψ '' standardBall) (bandSet b)) (m : ConnectedComponents M) :
    planeScalar (n + 1) e • planeLink hj (.mk _ hb') =
      planeScalar n (e + .single m 1) • planeLink hj (.mk b hb) -
        planeScalar n (e + .single m (-1)) • planeLink hj (.mk b hb) := by
  have h1 : (HahnSeries.single (-1) 1 : ℚ[T;T⁻¹]⸨X⸩) * HahnSeries.single 1 1 = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  have hz : IsUnit (↑rootVar - ↑rootVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩) :=
    rootVar_sub ▸ IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h1)
  have hδ : (framingVar.val - framingVar⁻¹.val) * HahnSeries.single (-1) 1 *
      (rootVar.val - rootVar⁻¹.val) = (framingVar⁻¹)⁻¹.val - framingVar⁻¹.val := by
    rw [rootVar_sub, mul_assoc, h1, mul_one, inv_inv]
  have h2 := linkValue_circle hj hz hδ hb hb' hψ hd
  have h3 : planeScalar (n + 1) e *
      ((framingVar.val - framingVar⁻¹.val) * HahnSeries.single (-1) 1) =
        planeScalar n (e + .single m 1) - planeScalar n (e + .single m (-1)) := by
    rw [planeScalar_add_single, planeScalar_add_single, planeScalar_add_one, ← mul_sub, mul_assoc,
      mul_left_comm (HahnSeries.single 1 1), mul_comm (HahnSeries.single 1 1), h1, mul_one]
    rfl
  rw [← sub_smul, ← h3, mul_smul]
  exact congrArg _ h2

/-- The map to the skein of the region modulo the elements of order `N`. -/
theorem existsUnique_planeMap (hj : IsPlacement F o j) {N K : ℤ} (h : N ≤ K) :
    ∃! γ : CompletedSkein o →+ CountSkein F ⧸ orderSubgroup F N,
      (∀ f : SeriesSpace I M, (∀ n < K, f.coeff n = 0) → γ (CompletedSkein.mk o f) = 0) ∧
        ∀ n e c, γ (CompletedSkein.mk o (.monomial n e c)) =
          (planeScalar n e • planeLink hj c : CountSkein F) :=
  CompletedSkein.existsUnique_addMonoidHom o
    (fun _ hn => funext₂ fun e c =>
      (QuotientAddGroup.eq_zero_iff _).2 (smul_planeLink_mem hj (h.trans hn) e c))
    (fun n e _ _ _ _ _ hp hm hz ht => congrArg _ (smul_planeLink_triple hj n e hp hm hz ht))
    (fun n e _ _ _ _ hb hc ht => congrArg _ (smul_planeLink_twist hj n e hb hc ht _))
    fun n e _ _ _ hb hb' hψ hd => congrArg _ (smul_planeLink_circle hj n e hb hb' hψ hd _)

/-- **The completed skein of a placed manifold** maps to the completed skein of the region: links to
links, `z` to `z` and all framing variables to `a`. -/
theorem exists_planeMap (hj : IsPlacement F o j) :
    ∃ Ψ : CompletedSkein o →+ SkeinCount.CompletedSkein F,
      (∀ (f : SeriesSpace I M) (N : ℤ), (∀ n < N, f.coeff n = 0) →
        (Ψ (CompletedSkein.mk o f)).1 N = 0) ∧
      ∀ n e c, Ψ (CompletedSkein.mk o (.monomial n e c)) =
        SkeinCount.CompletedSkein.of (planeScalar n e • planeLink hj c) := by
  choose γ hγ using fun N : ℤ => (existsUnique_planeMap hj (le_refl N)).exists
  have h (M N : ℤ) (hMN : M ≤ N) (x : CompletedSkein o) (y : CountSkein F) (hy : γ N x = y) :
      γ M x = y := by
    have h1 := (existsUnique_planeMap hj hMN).unique
      (y₁ := (QuotientAddGroup.map _ _ (AddMonoidHom.id _)
        (SkeinCount.orderSubgroup_antitone F hMN)).comp (γ N)) (y₂ := γ M)
      ⟨fun f hf => ?_, fun n e c => ?_⟩
      ⟨fun f hf => (hγ M).1 f fun n hn => hf n (hn.trans_le hMN), (hγ M).2⟩
    · rw [← h1, AddMonoidHom.comp_apply, hy]
      rfl
    · rw [AddMonoidHom.comp_apply, (hγ N).1 f hf, map_zero]
    · rw [AddMonoidHom.comp_apply, (hγ N).2]
      rfl
  refine ⟨{ toFun := fun x => ⟨fun N => γ N x, fun M N hMN y => h M N hMN x y⟩
            map_zero' := Subtype.ext (funext fun N => map_zero (γ N))
            map_add' := fun x y => Subtype.ext (funext fun N => map_add (γ N) x y) },
    fun f N hf => (hγ N).1 f hf, fun n e c => Subtype.ext (funext fun N => (hγ N).2 n e c)⟩

/-- **The value on a series** in each degree: each of its monomials is replaced by its link in the
skein of the region. -/
theorem exists_planeMap_sum (hj : IsPlacement F o j) :
    ∃ Ψ : CompletedSkein o →+ SkeinCount.CompletedSkein F,
      ∀ (f : SeriesSpace I M) (n₀ N : ℤ), (∀ n < n₀, f.coeff n = 0) →
        (Ψ (CompletedSkein.mk o f)).1 N = (∑ n ∈ Finset.Ico n₀ N,
          SeriesSpace.combine (fun e c => planeScalar n e • planeLink hj c) (f.coeff n) :
            CountSkein F) := by
  obtain ⟨Ψ, h, hm⟩ := exists_planeMap hj
  refine ⟨Ψ, fun f n₀ N hf => (CompletedSkein.map_mk
    (γ := ((Pi.evalAddMonoidHom _ N).comp (SkeinCount.orderLimit F).subtype).comp Ψ)
    (fun f => h f N) (fun n e c => congrArg (fun x => x.1 N) (hm n e c)) hf).trans ?_⟩
  exact ((map_sum (QuotientAddGroup.mk' (orderSubgroup F N)) _ _).trans (Finset.sum_congr rfl
    fun n _ => SeriesSpace.map_combine (QuotientAddGroup.mk' (orderSubgroup F N)) _ _)).symm

end SkeinsOnBranes
