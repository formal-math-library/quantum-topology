import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Chart
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightLine

/-!
# The cohomology of the rows of a weight with one line of vectors

On a curve with two charts, the cohomology of the rows of such a weight is that of the line bundle
of the weight.

## Main results

* `SatakeTheory.CoarseFunctor.IsWeightLine.mem_range_cech_iff`
* `SatakeTheory.CoarseFunctor.IsWeightLine.linearIndependent_mkQ`,
  `SatakeTheory.CoarseFunctor.IsWeightLine.span_mkQ`: a basis of one is a basis of the other.
-/

noncomputable section

open TensorProduct CategoryTheory RightComodule RightComodule.IsAlgebraCoaction BunUnipotent
open HopfAlgebra (AffineTorsor antipode)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {m : ℕ} {c d : Fin m → Fin m → H}
  {α : Λ} {ε l : Fin m → k} {t : Multiplicative Λ →* C.A} {T : TwoChartTorsor H C k}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r : FamilyAlong π T U)
  (F : U.Frame (TwoChartTorsor.torusTransition t))

/-- The value of a linear form on a row over the overlap, at the first section. -/
def overlapValue (l : Fin m → k) : T.P.rows c →ₗ[k] C.A :=
  (Algebra.TensorProduct.lid k C.A).toLinearMap ∘ₗ (rowValue r.hom F.over₀ l).restrictScalars k

/-- Values are restricted from the first chart. -/
theorem rowValue_ι₀ (l : Fin m → k) (v : T.P₀.rows c) :
    rowValue r.hom F.over₀ l (T.ι₀.mapRows v) = C.res₀ k (rowValue r.hom₀ F.sect₀ l v) := by
  rw [rowValue_apply, rowValue_apply, ← F.over₀_ι₀]
  refine congrArg F.over₀ ((Finset.sum_congr rfl fun i _ ↦ ?_).trans (map_sum _ _ _).symm)
  rw [map_smul]
  exact congrArg (l i • ·) (DFunLike.congr_fun r.comm₀ _)

/-- Values are restricted from the second chart. -/
theorem rowValue_ι₁ (l : Fin m → k) (v : T.P₁.rows c) :
    rowValue r.hom F.over₁ l (T.ι₁.mapRows v) = C.res₁ k (rowValue r.hom₁ F.sect₁ l v) := by
  rw [rowValue_apply, rowValue_apply, ← F.over₁_ι₁]
  refine congrArg F.over₁ ((Finset.sum_congr rfl fun i _ ↦ ?_).trans (map_sum _ _ _).symm)
  rw [map_smul]
  exact congrArg (l i • ·) (DFunLike.congr_fun r.comm₁ _)

/-- The values at the two sections differ by the character. -/
theorem IsWeightLine.rowValue_over₀ (h : IsWeightLine π d α ε l)
    (v : T.P.rows fun i j ↦ antipode k (d j i)) : rowValue r.hom F.over₀ l v =
      1 ⊗ₜ t (Multiplicative.ofAdd α) * rowValue r.hom F.over₁ l v := by
  rw [rowValue_apply, rowValue_apply, F.transition, show U.P.coaction.coact _ = _ from
    h.sum_mem_torusWeight r.hom v, Algebra.TensorProduct.lift_tmul]
  have h₁ : (1 : k) ⊗ₜ[k] t (Multiplicative.ofAdd α) * TwoChartTorsor.torusTransition t
      (AddMonoidAlgebra.single (-α) 1) = 1 := by
    simp [TwoChartTorsor.torusTransition, ← map_mul, Algebra.TensorProduct.one_def]
  rw [mul_left_comm, h₁, mul_one]
  rfl

/-- Maps of torsors preserve the weights of functions. -/
theorem apply_mem_torusWeight {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {ψ : B →ₐ[k] B'} {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}
    {U' : AffineTorsor k (AddMonoidAlgebra k Λ) B'} (f : AffineTorsor.Hom ψ U U') {χ : Λ} {u : U}
    (hu : u ∈ torusWeight U χ) : f.toAlgHom u ∈ torusWeight U' χ :=
  (f.isEquivariant.apply u).symm.trans (by rw [show U.coaction.coact u = _ from hu]; rfl)

/-- Restriction from the first chart preserves weights. -/
theorem mapRows_ι₀_mem_weightRows {χ : Λ} {v : T.P₀.rows c} (hv : v ∈ weightRows r.hom₀ c χ) :
    T.ι₀.mapRows v ∈ weightRows r.hom c χ := fun j ↦
  Set.mem_of_eq_of_mem (DFunLike.congr_fun r.comm₀ _) (apply_mem_torusWeight U.ι₀ (hv j))

/-- Restriction from the second chart preserves weights. -/
theorem mapRows_ι₁_mem_weightRows {χ : Λ} {v : T.P₁.rows c} (hv : v ∈ weightRows r.hom₁ c χ) :
    T.ι₁.mapRows v ∈ weightRows r.hom c χ := fun j ↦
  Set.mem_of_eq_of_mem (DFunLike.congr_fun r.comm₁ _) (apply_mem_torusWeight U.ι₁ (hv j))

/-- Restriction of functions without parameters. -/
theorem lid_res {A₀ A : Type u} [CommRing A₀] [Algebra k A₀] [CommRing A] [Algebra k A]
    (i : A₀ →ₐ[k] A) (x : k ⊗[k] A₀) :
    Algebra.TensorProduct.lid k A (Algebra.TensorProduct.map (AlgHom.id k k) i x) =
      i (Algebra.TensorProduct.lid k A₀ x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- The difference of rows on the charts. -/
theorem cech_zero_apply (x : T.P₀.rows c) (y : T.P₁.rows c) :
    T.cech c 0 (x, y) = T.ι₀.mapRows x - T.ι₁.mapRows y := by
  simp [TwoChartTorsor.cech]

/-- The value of a difference of rows is a difference on the line. -/
theorem IsWeightLine.overlapValue_sub (h : IsWeightLine π d α ε l)
    (x : T.P₀.rows fun i j ↦ antipode k (d j i)) (y : T.P₁.rows fun i j ↦ antipode k (d j i)) :
    overlapValue r F l (T.cech _ 0 (x, y)) =
      lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
        (t (Multiplicative.ofAdd α))
          (Algebra.TensorProduct.lid k C.A₀ (rowValue r.hom₀ F.sect₀ l x),
            Algebra.TensorProduct.lid k C.A₁ (rowValue r.hom₁ F.sect₁ l y)) := by
  rw [cech_zero_apply, map_sub, overlapValue, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, rowValue_ι₀,
    h.rowValue_over₀, rowValue_ι₁, AlgEquiv.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
    map_mul, lid_res, lid_res, Algebra.TensorProduct.lid_tmul, one_smul]
  exact sub_eq_add_neg _ _

/-- **The cohomology of the rows of a weight is that of its line.** -/
theorem IsWeightLine.mem_range_cech_iff (h : IsWeightLine π d α ε l)
    (hd : FDComod.IsComatrix (k := k) d) {z : T.P.rows fun i j ↦ antipode k (d j i)}
    (hz : z ∈ weightRows r.hom _ (-α)) : z ∈ LinearMap.range (T.cech _ 0) ↔
      overlapValue r F l z ∈ LinearMap.range (lineDifference (CommAlgCat.ofHom C.i₀)
        (CommAlgCat.ofHom C.i₁) (t (Multiplicative.ofAdd α))) := by
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨_, (h.overlapValue_sub r F x y).symm⟩
  · rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨x', hx, hx'⟩ := h.exists_rowValue_eq r.hom₀ hd F.sect₀ (1 ⊗ₜ x)
    obtain ⟨y', hy, hy'⟩ := h.exists_rowValue_eq r.hom₁ hd F.sect₁ (1 ⊗ₜ y)
    refine ⟨(x', y'), (sub_eq_zero.1 (h.eq_zero r.hom hd F.over₀ (sub_mem hz ?_) ?_)).symm⟩
    · exact cech_zero_apply x' y' ▸ sub_mem (mapRows_ι₀_mem_weightRows r hx)
        (mapRows_ι₁_mem_weightRows r hy)
    · refine (Algebra.TensorProduct.lid k C.A).injective
        ((map_sub (overlapValue r F l) _ _).trans ?_)
      rw [h.overlapValue_sub r F x' y', hx', hy', ← hxy, Algebra.TensorProduct.lid_tmul,
        Algebra.TensorProduct.lid_tmul, one_smul, one_smul, sub_self, map_zero]

variable (h : IsWeightLine π d α ε l)
  (hd : FDComod.IsComatrix (k := k) d) {J : Type*} [Fintype J] {χ : J → Λ}
  {v : J → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ j, v j ∈ weightRows r.hom _ (χ j))
  (hbasis : ∀ w ∈ weightRows r.hom _ (-α), ∃! a : J → k,
    (∀ i, χ i ≠ -α → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (T.cech _ 0))
  {p : J → Prop} [DecidablePred p] (hp : ∀ j, p j ↔ χ j = -α)

include hp in
/-- Sums over the rows of a weight. -/
theorem map_sum_smul_of_weight {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (v : J → V) {a : J → k} (ha : ∀ i, χ i ≠ -α → a i = 0) :
    f (∑ i, a i • v i) = ∑ j : {j // p j}, a j • f (v j) := by
  classical
  rw [map_sum, ← Finset.sum_subtype (Finset.univ.filter p) (by simp) fun j ↦ a j • f (v j),
    Finset.sum_filter_of_ne fun j _ hj ↦ ?_]
  · simp only [map_smul]
  · by_contra h
    exact hj (by rw [ha j (mt (hp j).2 h), zero_smul])

include hv in
/-- Sums of rows of a weight. -/
theorem sum_smul_mem_weightRows {a : J → k} (ha : ∀ i, χ i ≠ -α → a i = 0) :
    ∑ i, a i • v i ∈ weightRows r.hom _ (-α) := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : χ i = -α
  · rw [← algebraMap_smul (k ⊗[k] C.A)]
    exact Submodule.smul_mem _ _ (hi ▸ hv i)
  · rw [ha i hi, zero_smul]
    exact zero_mem _

include h hd hv hbasis hp in
/-- Rows whose classes are a basis of the cohomology of a weight have values whose classes are a
basis of the cohomology of the line. -/
theorem IsWeightLine.linearIndependent_mkQ : LinearIndependent k fun j : {j // p j} ↦
    (LinearMap.range (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
      (t (Multiplicative.ofAdd α)))).mkQ (-overlapValue r F l (v j)) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun a ha j ↦ ?_
  let a' : J → k := fun j ↦ if hj : p j then a ⟨j, hj⟩ else 0
  have ha' (i) (hi : χ i ≠ -α) : a' i = 0 := dif_neg (mt (hp i).1 hi)
  have h₁ : ∑ i, a' i • v i ∈ LinearMap.range (T.cech _ 0) := by
    refine (h.mem_range_cech_iff r F hd (sum_smul_mem_weightRows r hv ha')).2 ?_
    rw [← Submodule.ker_mkQ (LinearMap.range _), LinearMap.mem_ker, ← LinearMap.comp_apply,
      map_sum_smul_of_weight hp _ v ha', ← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) ha
    rw [map_neg, smul_neg, show a' j = a j from dif_pos j.2]
    rfl
  have h₂ := (hbasis 0 (zero_mem _)).unique (y₁ := a') (y₂ := 0)
    ⟨ha', by simpa using neg_mem h₁⟩ ⟨fun _ _ ↦ rfl, by simp⟩
  exact (dif_pos j.2).symm.trans (congrFun h₂ j)

include h hd hv hbasis hp in
/-- The values of such rows span the cohomology of the line. -/
theorem IsWeightLine.span_mkQ : Submodule.span k (Set.range fun j : {j // p j} ↦
    (LinearMap.range (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
      (t (Multiplicative.ofAdd α)))).mkQ (-overlapValue r F l (v j))) = ⊤ := by
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨w, hw, hy⟩ := h.exists_rowValue_eq r.hom hd F.over₀ (1 ⊗ₜ y)
  obtain ⟨a, ⟨ha, haw⟩, -⟩ := hbasis w hw
  have h₁ := (h.mem_range_cech_iff r F hd (sub_mem hw (sum_smul_mem_weightRows r hv ha))).1 haw
  have h₂ : overlapValue r F l w = y :=
    (congrArg (Algebra.TensorProduct.lid k C.A) hy).trans (by simp)
  rw [map_sub, h₂, ← Submodule.Quotient.eq (LinearMap.range _)] at h₁
  refine Set.mem_of_eq_of_mem (h₁.trans (map_sum_smul_of_weight hp
    ((LinearMap.range _).mkQ ∘ₗ overlapValue r F l) v ha)) (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (neg_mem_iff.1 (Submodule.subset_span ⟨j, ?_⟩)))
  exact map_neg (LinearMap.range _).mkQ _

end SatakeTheory.CoarseFunctor
