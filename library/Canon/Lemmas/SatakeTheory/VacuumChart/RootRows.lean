import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusDegree
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightBasis
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightCohomology

/-!
# The cohomology of the rows of a root

On a curve with two charts, a row of a weight with one line of vectors is a multiple of a function
of this weight on the torsor of the torus. So the first cohomology of the rows is that of the line
bundle of the weight. Every root of a reductive group has one line of vectors.

## Main definition

* `SatakeTheory.CoarseFunctor.IsWeightLine.rowFunction`: the function of a row.

## Main results

* `SatakeTheory.CoarseFunctor.IsWeightLine.mem_range_cech_iff_rowFunction`
* `SatakeTheory.CoarseFunctor.IsWeightLine.existsUnique_iff_card`: rows that span the first cohomology
  are a basis if their number is its dimension.
* `SatakeTheory.CoarseFunctor.exists_isWeightLine_of_mem_roots`
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode BorelTorus IsReductive
  adjointComodule)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (Bundle)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Line

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {π : H →ₐc[k] AddMonoidAlgebra k Λ} {n : ℕ} {d : Fin n → Fin n → H} {α : Λ} {ε l : Fin n → k}

section RowFunction

variable (h : IsWeightLine π d α ε l) {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B'] {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} {U' : AffineTorsor k (AddMonoidAlgebra k Λ) B'}
  (r : HomAlong π (AlgHom.id k B) T U) (r' : HomAlong π (AlgHom.id k B') T' U')

/-- The function of a row: the row is a multiple of it if the row has the opposite weight. -/
def IsWeightLine.rowFunction : (T.rows fun i j ↦ antipode k (d j i)) →ₗ[B] torusWeight U (-α) where
  toFun v := ⟨∑ i, l i • r.toAlgHom ((v : Fin n → T) i), h.sum_mem_torusWeight r v⟩
  map_add' v w := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' b v := by
    refine Subtype.ext ?_
    show ∑ i, l i • r.toAlgHom (b • (v : Fin n → T) i) =
      b • ∑ i, l i • r.toAlgHom ((v : Fin n → T) i)
    simp [Algebra.smul_def b, r.map_algebraMap, Finset.mul_sum]

/-- Functions of rows are compatible with maps of torsors. -/
theorem IsWeightLine.rowFunction_mapRows {f : AffineTorsor.Hom ψ T T'} {u : AffineTorsor.Hom ψ U U'}
    (hf : r'.toAlgHom.comp f.toAlgHom = u.toAlgHom.comp r.toAlgHom)
    (v : T.rows fun i j ↦ antipode k (d j i)) :
    h.rowFunction r' (f.mapRows v) = mapWeight u (-α) (h.rowFunction r v) := by
  refine Subtype.ext ?_
  show ∑ i, l i • r'.toAlgHom (f.toAlgHom ((v : Fin n → T) i)) =
    u.toAlgHom (∑ i, l i • r.toAlgHom ((v : Fin n → T) i))
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (l i • ·) (DFunLike.congr_fun hf _)

/-- Rows of the opposite weight are determined by their functions. -/
theorem IsWeightLine.eq_zero_of_rowFunction_eq_zero (hd : FDComod.IsComatrix (k := k) d)
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ (-α))
    (h₀ : h.rowFunction r v = 0) : v = 0 := by
  refine (r.bijective_mapRows hd.transpose_antipode).1 (Subtype.ext (funext fun j ↦ ?_))
  rw [map_zero]
  exact (h.toAlgHom_eq r hv j).trans ((congrArg (ε j • ·) (congrArg Subtype.val h₀)).trans
    (smul_zero _))

/-- Every function of the opposite weight is that of a row of this weight. -/
theorem IsWeightLine.exists_rowFunction_eq (hd : FDComod.IsComatrix (k := k) d)
    (u : torusWeight U (-α)) :
    ∃ v ∈ weightRows r (fun i j ↦ antipode k (d j i)) (-α), h.rowFunction r v = u := by
  obtain ⟨v, hv, hvu⟩ := h.exists_weightRows r hd u.2
  refine ⟨v, hv, Subtype.ext ?_⟩
  show ∑ i, l i • r.toAlgHom ((v : Fin n → T) i) = u
  simp only [hvu, smul_smul]
  rw [← Finset.sum_smul, h.sum_mul, one_smul]

/-- The functions of rows of other weights are zero. -/
theorem IsWeightLine.rowFunction_eq_zero {χ : Λ} (hχ : χ ≠ -α)
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ χ) :
    h.rowFunction r v = 0 := by
  have h₁ : ∑ i, l i • r.toAlgHom ((v : Fin n → T) i) ∈ torusWeight U χ :=
    Submodule.sum_mem _ fun i _ ↦ by
      rw [← algebraMap_smul B]
      exact Submodule.smul_mem _ _ (hv i)
  exact Subtype.ext ((weightPart_eq_self (h.rowFunction r v).2).symm.trans
    (weightPart_eq_zero hχ h₁))

end RowFunction

variable {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}

/-- The function of a difference of rows is a difference. -/
theorem IsWeightLine.rowFunction_cech (h : IsWeightLine π d α ε l) (r : FamilyAlong π T U)
    (x : T.P₀.rows fun i j ↦ antipode k (d j i)) (y : T.P₁.rows fun i j ↦ antipode k (d j i)) :
    h.rowFunction r.hom (T.cech _ 0 (x, y)) =
      (characterBundle U (-α)).cech (h.rowFunction r.hom₀ x, -h.rowFunction r.hom₁ y) := by
  rw [cech_zero_apply, map_sub, h.rowFunction_mapRows r.hom₀ r.hom r.comm₀,
    h.rowFunction_mapRows r.hom₁ r.hom r.comm₁, sub_eq_add_neg, ← map_neg]
  rfl

/-- **The cohomology of the rows of a weight with one line of vectors** is that of the line bundle
of the weight. -/
theorem IsWeightLine.mem_range_cech_iff_rowFunction (h : IsWeightLine π d α ε l)
    (hd : FDComod.IsComatrix (k := k) d) (r : FamilyAlong π T U)
    {w : T.P.rows fun i j ↦ antipode k (d j i)} (hw : w ∈ weightRows r.hom _ (-α)) :
    w ∈ LinearMap.range (T.cech _ 0) ↔
      h.rowFunction r.hom w ∈ LinearMap.range (characterBundle U (-α)).cech := by
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨_, (h.rowFunction_cech r x y).symm⟩
  · rintro ⟨⟨p, q⟩, hpq⟩
    obtain ⟨x, hx, hx'⟩ := h.exists_rowFunction_eq r.hom₀ hd p
    obtain ⟨y, hy, hy'⟩ := h.exists_rowFunction_eq r.hom₁ hd (-q)
    refine ⟨(x, y), (sub_eq_zero.1
      (h.eq_zero_of_rowFunction_eq_zero r.hom hd (sub_mem hw ?_) ?_)).symm⟩
    · exact cech_zero_apply x y ▸ sub_mem (mapRows_ι₀_mem_weightRows r hx)
        (mapRows_ι₁_mem_weightRows r hy)
    · refine (map_sub _ _ _).trans (sub_eq_zero.2 (hpq.symm.trans ?_))
      exact (congrArg _ (Prod.ext hx' (neg_eq_iff_eq_neg.2 hy'))).symm.trans
        (h.rowFunction_cech r x y).symm

/-- The rows of a weight with one line of vectors have no first cohomology if the line bundle of the
weight has none. -/
theorem IsWeightLine.mem_range_cech_of_h1_eq_zero (h : IsWeightLine π d α ε l)
    (hd : FDComod.IsComatrix (k := k) d) (r : FamilyAlong π T U)
    (h₁ : (characterBundle U (-α)).h1 = 0) {w : T.P.rows fun i j ↦ antipode k (d j i)}
    (hw : w ∈ weightRows r.hom _ (-α)) : w ∈ LinearMap.range (T.cech _ 0) :=
  (h.mem_range_cech_iff_rowFunction hd r hw).2 (Bundle.h1_eq_zero_iff.1 h₁ _)

/-- **Rows that span the first cohomology of a weight are a basis** if and only if their number is
its dimension, which is that of the line bundle of the weight. -/
theorem IsWeightLine.existsUnique_iff_card (h : IsWeightLine π d α ε l)
    (hd : FDComod.IsComatrix (k := k) d) (r : FamilyAlong π T U) {m : ℕ} {χ : Fin m → Λ}
    {v : Fin m → T.P.rows fun i j ↦ antipode k (d j i)} (hv : ∀ i, v i ∈ weightRows r.hom _ (χ i))
    (hspan : ∀ w ∈ weightRows r.hom _ (-α), ∃ a : Fin m → k,
      w - ∑ i, a i • v i ∈ LinearMap.range (T.cech _ 0)) :
    (∀ w ∈ weightRows r.hom _ (-α), ∃! a : Fin m → k, (∀ i, χ i ≠ -α → a i = 0) ∧
      w - ∑ i, a i • v i ∈ LinearMap.range (T.cech _ 0)) ↔
        Nat.card {i // χ i = -α} = (characterBundle U (-α)).h1 := by
  classical
  let N := LinearMap.range (characterBundle U (-α)).cech
  let φ : (T.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k ⊗[k] C.A] (characterBundle U (-α)).M :=
    h.rowFunction r.hom
  let f : (T.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] _ ⧸ N := N.mkQ ∘ₗ φ.restrictScalars k
  let g (j : {i // χ i = -α}) := f (v j)
  have hf (a : Fin m → k) : f (∑ i, a i • v i) = ∑ j : {i // χ i = -α}, a j • g j := by
    rw [← Finset.sum_subtype (Finset.univ.filter (χ · = -α)) (by simp) fun j ↦ a j • f (v j),
      Finset.sum_filter_of_ne fun j _ hj ↦ ?_, map_sum]
    · simp only [map_smul]
    · by_contra hχ
      exact hj (by
        rw [show f (v j) = N.mkQ 0 from congrArg N.mkQ (h.rowFunction_eq_zero r.hom hχ (hv j)),
          map_zero, smul_zero])
  have hf₀ {w} (hw : w ∈ LinearMap.range (T.cech (fun i j ↦ antipode k (d j i)) 0)) : f w = 0 := by
    obtain ⟨⟨x, y⟩, rfl⟩ := hw
    exact (Submodule.Quotient.mk_eq_zero N).2 ⟨_, (h.rowFunction_cech r x y).symm⟩
  have key {w} (hw : w ∈ weightRows r.hom (fun i j ↦ antipode k (d j i)) (-α)) {a : Fin m → k}
      (ha : ∀ i, χ i ≠ -α → a i = 0) : w - ∑ i, a i • v i ∈ LinearMap.range (T.cech _ 0) ↔
        ∑ j : {i // χ i = -α}, a j • g j = f w := by
    rw [h.mem_range_cech_iff_rowFunction hd r (sub_mem hw (sum_smul_mem_weightRows r hv ha)), ← hf]
    refine (Submodule.Quotient.mk_eq_zero N).symm.trans ?_
    rw [eq_comm (b := f w), ← sub_eq_zero (a := f w), ← map_sub]
    rfl
  have hg : Submodule.span k (Set.range g) = ⊤ := by
    refine top_unique fun y _ ↦ ?_
    obtain ⟨u, rfl⟩ := N.mkQ_surjective y
    obtain ⟨w, hw, rfl⟩ := h.exists_rowFunction_eq r.hom hd u
    obtain ⟨a, ha⟩ := hspan w hw
    have h₁ := (map_sub f _ _).symm.trans (hf₀ ha)
    rw [sub_eq_zero, hf] at h₁
    exact Set.mem_of_eq_of_mem h₁ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hli : LinearIndependent k g ↔ Nat.card {i // χ i = -α} = (characterBundle U (-α)).h1 := by
    rw [linearIndependent_iff_card_eq_finrank_span, Nat.card_eq_fintype_card, Set.finrank, hg,
      finrank_top]
    rfl
  rw [← hli]
  let e (c : {i // χ i = -α} → k) (i : Fin m) : k := if hi : χ i = -α then c ⟨i, hi⟩ else 0
  have he (c) (i) (hi : χ i ≠ -α) : e c i = 0 := dif_neg hi
  have he' (c) : ∑ j : {i // χ i = -α}, e c j • g j = ∑ j, c j • g j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [show e c j = c j from dif_pos j.2]
  refine ⟨fun h₁ ↦ Fintype.linearIndependent_iff.2 fun c hc j ↦ ?_, fun h₁ w hw ↦ ?_⟩
  · have h₂ := (h₁ 0 (zero_mem _)).unique (y₁ := e c) (y₂ := 0)
      ⟨he c, (key (zero_mem _) (he c)).2 (by rw [he', hc, map_zero])⟩ ⟨fun _ _ ↦ rfl, by simp⟩
    exact (dif_pos j.2).symm.trans (congrFun h₂ j)
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
      (show f w ∈ Submodule.span k (Set.range g) from hg ▸ trivial)
    refine ⟨e c, ⟨he c, (key hw (he c)).2 (by rw [he', hc])⟩, fun a ha ↦ funext fun i ↦ ?_⟩
    by_cases hi : χ i = -α
    · exact (Fintype.linearIndependent_iffₛ.1 h₁ (fun j ↦ a j) c (((key hw ha.1).1 ha.2).trans
        hc.symm) ⟨i, hi⟩).trans (show e c i = _ from dif_pos hi).symm
    · rw [ha.1 i hi, he c i hi]

end Line

section Roots

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : BorelTorus k H Λ} {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hd in
/-- Every root has one line of vectors. -/
theorem exists_isWeightLine_of_mem_roots {α : Λ} (hα : α ∈ P.roots ∨ -α ∈ P.roots) :
    ∃ ε l, IsWeightLine P.torus d α ε l := by
  obtain ⟨ι, _, R, D, -⟩ := P.exists_rootDecomposition hG
  rw [← D.range_root, RootPairing.neg_mem_range_root_iff, or_self] at hα
  obtain ⟨i, rfl⟩ := hα
  exact ⟨_, exists_isWeightLine (M := adjointComodule k H) hd (D.rootVec_ne_zero i)
    (D.rootVec_mem_weightSpace i) fun ξ hξ ↦ by
      rw [D.weightSpace_root] at hξ
      exact Submodule.mem_span_singleton.1 hξ⟩

end Roots

end SatakeTheory.CoarseFunctor
