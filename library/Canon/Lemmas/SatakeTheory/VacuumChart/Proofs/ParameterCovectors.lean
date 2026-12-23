import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.RestrictedFiltration
import Canon.Lemmas.ClassicalLanglands.Koszul.ExactComplex
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalQuotient
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.ConstantCovectors
import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterSlice
import Canon.Lemmas.SatakeTheory.VacuumChart.ProductChart
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.Concentration
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.SliceParameter

/-!
# Twisted restrictions of a family to an affine space

Let the covectors of a crystal on a product of a prestack with a curve be constant along the curve,
and let a chart of the prestack isolate those with given values.  At a point of the curve the
twisted restriction to the affine space in the chart is exact unless the crystal has a covector with
these values there.  This covector may be moved to the other points of the curve, so the twisted
restriction is exact at all of them if it is so at one.

## Main results

* `DerivedGeometry.CoordinateSystem.eq_zero_of_mulOperator_smul`: modules without torsion.
* `SatakeTheory.CoarseFunctor.Joint.exactAt_sliceKoszul_of_parameter`: change of the point.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedCategory (homologyFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.MainEquivalence (IsCovectorOf)
open scoped ModuleCat

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [Field k] {Y T : ClassicalPrestack k} {n : ℕ}

/-- The Jacobian of a map that drops the last coordinate. -/
private theorem sum_mul_eq_snoc {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing A]
    [Algebra k A] (c : CoordinateSystem k R (Fin (n + 1))) {r : Fin n → R}
    (hc : ∀ l : Fin n, c.coord l.castSucc = r l) (f : R →ₐ[k] A) (η : Fin n → A) (i : Fin (n + 1)) :
    ∑ l, f (c.deriv i (r l)) * η l = Fin.snoc (α := fun _ => A) η 0 i := by
  simp_rw [← hc, c.deriv_coord]
  induction i using Fin.lastCases with
  | last => simp [(Fin.castSucc_ne_last _).symm]
  | cast i => simp [apply_ite f]

/-- The coordinates of a covector of a product that comes from the first factor. -/
theorem coordinates_prod_eq_snoc {x : (Y.prod T).obj} {ζ : Covector x} {ξ : Covector x.fst}
    (h : ∀ ⦃w : (Y.prod T).obj⦄ (g : w ⟶ x) (D : tangentVectors (Y.p.map g.fst).hom),
      ζ.toFun g D = ξ.toFun g.fst D)
    {s : Y.obj} {a : CoordinateSystem k (Y.p.obj s) (Fin n)} {P : (Y.prod T).obj} (p : s ⟶ P.fst)
    {c : CoordinateSystem k ((Y.prod T).p.obj P) (Fin (n + 1))}
    (hc : ∀ l : Fin n, c.coord l.castSucc = (Y.p.map p).hom (a.coord l)) (g : P ⟶ x) :
    ζ.coordinates c g = Fin.snoc (ξ.coordinates a (p ≫ g.fst)) 0 :=
  funext fun i => (h g _).trans ((ξ.coordinates_comp a c p g.fst i).trans
    (sum_mul_eq_snoc c hc (Y.p.map g.fst).hom _ i))

end DerivedGeometry.ClassicalPrestack.Covector

attribute [local instance] TensorProduct.Algebra.module in
/-- **No torsion along a coordinate** if all covectors of a module vanish along it. -/
theorem DerivedGeometry.CoordinateSystem.eq_zero_of_mulOperator_smul {k R K : Type u} [Field k]
    [CharZero k] [CommRing R] [Algebra k R] [CommRing K] [Algebra k K] {n : ℕ}
    {c : CoordinateSystem k R (Fin n)} {M : ModuleCat.{u} (differentialOperators k R)}
    {α : K →ₐ[k] End M} {j : Fin n} (hα : ∀ (L : Type u) [Field L] (q : K ⊗[k] R →+* L)
      (η : Fin n → L), c.IsCharacteristic α q η → η j = 0) {x : M}
    (hx : mulOperator (k := k) (c.coord j) • x = 0) : x = 0 := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let _ : Algebra ℚ (K ⊗[k] R) := ((algebraMap k (K ⊗[k] R)).comp (algebraMap ℚ k)).toAlgebra
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap K
  refine DifferentialFrame.eq_zero_of_coeff_smul (Φ := Φ) (i := j) (u := 1 ⊗ₜ c.coord j)
    (fun P hP => DifferentialFrame.X_mem_of_isCharacteristic (fun L _ q η => hα L q η) hP) ?_ ?_
  · refine (DifferentialFrame.derRight_tmul _ _ _ _).trans (congrArg (1 ⊗ₜ ·) ?_)
    exact (c.deriv_coord j j).trans (if_pos rfl)
  · exact (TensorProduct.Algebra.smul_def (R := k) (1 : K) (mulOperator (k := k) (c.coord j))
      x).trans ((one_smul K _).trans hx)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]

section Complexes

variable {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ} (S : SliceChart Y a n) {c : Fin n → k}
  (hc : ∀ i, S.weight i ≠ 1 → c i = 0) {m : ℤ}

/-- The complex of a chart in terms of the operators of the affine space. -/
private theorem exactAt_sliceKoszul_iff_isExactAt
    (M : ModuleCat.{u} (differentialOperators k (Y.p.obj S.point))) {q : ℕ} (hq : m + n = q) :
    (S.sliceKoszul hc M).ExactAt m ↔
      Koszul.IsExactAt (sliceEnd S.coordinates {l | 0 < S.weight l} c M) Finset.univ q := by
  refine Koszul.exactAt_koszulComplex_iff_isExactAt (fun i x => ?_) hq
  change (S.weightedCoordinates hc).operator i • x =
    sliceOperator S.coordinates {l | 0 < S.weight l} c i • x
  congr 1
  by_cases hi : 0 < S.weight i
  · exact (if_pos hi).trans (sliceOperator_of_mem (s := {l | 0 < S.weight l}) hi).symm
  · exact (if_neg hi).trans (sliceOperator_of_notMem (s := {l | 0 < S.weight l}) hi).symm

/-- Isomorphic modules have isomorphic complexes. -/
theorem exactAt_sliceKoszul_congr
    {M M' : ModuleCat.{u} (differentialOperators k (Y.p.obj S.point))} (e : M ≅ M') :
    (S.sliceKoszul hc M).ExactAt m ↔ (S.sliceKoszul hc M').ExactAt m := by
  obtain hm | hm := lt_or_ge (m + n) 0
  · exact iff_of_true (Koszul.exactAt_koszulComplex_of_neg hm)
      (Koszul.exactAt_koszulComplex_of_neg hm)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hm
  rw [exactAt_sliceKoszul_iff_isExactAt S hc _ hr, exactAt_sliceKoszul_iff_isExactAt S hc _ hr]
  exact Koszul.isExactAt_iff_of_bijective (g := e.toLinearEquiv.toAddMonoidHom.toIntLinearMap)
    e.toLinearEquiv.bijective (fun i _ => LinearMap.ext fun x =>
      (e.toLinearEquiv.map_smul _ x).symm) r

end Complexes

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Covectors

variable {X : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
  {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K] (α : K →ₐ[k] End F) {n : ℕ}
  {w w' : X.obj} [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj w')]
  {c : CoordinateSystem k (X.p.obj w) (Fin n)} {c' : CoordinateSystem k (X.p.obj w') (Fin n)}
  {i : ℤ} {L : Type u} [Field L]

/-- Covectors on isomorphic charts with the same coordinate fields. -/
private theorem isCharacteristic_iff_of_isIso (j : w ⟶ w') [IsIso j]
    (hj : ∀ i l, c'.deriv i ((X.p.map j).hom (c.coord l)) = if i = l then 1 else 0)
    (q : K ⊗[k] X.p.obj w' →+* L) (η : Fin n → L) :
    c'.IsCharacteristic (chartAction α c' i) q η ↔ c.IsCharacteristic (chartAction α c i)
      (q.comp (Algebra.TensorProduct.map (AlgHom.id k K) (X.p.map j).hom).toRingHom) η := by
  have hs : (X.p.map j).hom.toRingHom.Smooth :=
    .of_bijective ((ConcreteCategory.isIso_iff_bijective (X.p.map j)).1 inferInstance)
  let _ := (X.p.map j).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj w') :=
    .of_algebraMap_eq fun c => ((X.p.map j).hom.commutes c).symm
  have : Algebra.Smooth (X.p.obj w) (X.p.obj w') := hs
  obtain ⟨e⟩ := nonempty_chartCohomology_iso i j hs
  refine (c.isCharacteristic_inverseImage_iff c' (chartAction α c i) (chartAction α c' i)
    (e.app F) (fun a => e.hom.naturality (α a)) _ η).trans ?_
  have h1 (η₁ : Fin n → L) (i : Fin n) : ∑ l, q (1 ⊗ₜ c'.deriv i (algebraMap (X.p.obj w)
      (X.p.obj w') (c.coord l))) * η₁ l = η₁ i := by
    have h2 (l : Fin n) : q (1 ⊗ₜ c'.deriv i (algebraMap (X.p.obj w) (X.p.obj w') (c.coord l))) =
        if i = l then 1 else 0 := by
      refine (congrArg (fun r => q (1 ⊗ₜ r)) (hj i l)).trans ?_
      split_ifs
      · exact map_one q
      · rw [TensorProduct.tmul_zero, map_zero]
    simp [h2]
  simp only [h1]
  exact ⟨fun ⟨η₁, h, h'⟩ => funext h ▸ h', fun h => ⟨η, fun _ => rfl, h⟩⟩

/-- A covector of a module of a crystal on a chart is one of the crystal. -/
private theorem exists_isCovectorOf (hX : X.HasFibreProducts) (hw : X.HasInfinitesimalLifting w)
    {q : K ⊗[k] X.p.obj w →+* L} {η : Fin n → L}
    (h : c.IsCharacteristic (chartAction α c i) q η) :
    ∃ (x : X.obj) (ξ : Covector x) (g : w ⟶ x) (τ : L →+* X.p.obj x), Function.Injective τ ∧
      IsCovectorOf α ξ ∧ ξ.coordinates c g = τ ∘ η := by
  let τ := algebraMap L (AlgebraicClosure L)
  obtain ⟨x, _, χ, ξ, g, e, hξ, hξη, hg⟩ := exists_covector_of_isCharacteristic α hX hw c
    ((c.isCharacteristic_comp_iff _ τ.injective q η).2 h)
  have hx' : IsField (X.p.obj x) := e.symm.toMulEquiv.isField (Field.toIsField _)
  exact ⟨x, ξ, g, e.toRingHom.comp τ, e.injective.comp τ.injective,
    ⟨hx', letI := hx'.toField; IsAlgClosed.of_ringEquiv _ _ e, χ, hξ⟩, hξη⟩

end Covectors

variable {Y T : ClassicalPrestack k} (hX : (Y.prod T).HasFibreProducts) {a : Y.obj} {n : ℕ}
  {S : SliceChart Y a n} {c : Fin n → k} {I : Finset (Fin n)}
  {F : StableHomotopy (isStableCategory_qcoh (Y.prod T).deRham)} {K : Type u} [CommRing K]
  [IsNoetherianRing K] [Algebra k K] {β : K →ₐ[k] End F}
  (hβ : ∀ ⦃x : (Y.prod T).obj⦄ (ζ : Covector x), IsCovectorOf β ζ → ∃ ξ : Covector x.fst,
    S.Isolates c I ξ ∧ ∀ ⦃w : (Y.prod T).obj⦄ (g : w ⟶ x)
      (D : tangentVectors (Y.p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D)

section Restriction

variable {a' : (Y.prod T).obj} {S' : SliceChart (Y.prod T) a' (n + 1)} {p : S.point ⟶ S'.point.fst}
  (hp : ∀ l : Fin n, S'.coordinates.coord l.castSucc = (Y.p.map p).hom (S.coordinates.coord l))

include hX hp hβ

/-- The covectors of the modules vanish along the second factor. -/
private theorem apply_last_eq_zero (i : ℤ) (L : Type u) [Field L]
    (q : K ⊗[k] (Y.prod T).p.obj S'.point →+* L) (η : Fin (n + 1) → L)
    (h : haveI := S'.smooth
      S'.coordinates.IsCharacteristic (chartAction β S'.coordinates i) q η) :
    η (Fin.last n) = 0 := by
  have := S'.smooth
  obtain ⟨x, ζ, g, τ, hτ, hζ, hη⟩ := exists_isCovectorOf β hX S'.hasInfinitesimalLifting h
  obtain ⟨ξ, -, hξ⟩ := hβ ζ hζ
  exact hτ ((congrFun hη _).symm.trans ((congrFun (Covector.coordinates_prod_eq_snoc hξ p hp g)
    (Fin.last n)).trans ((Fin.snoc_last _ _).trans (map_zero τ).symm)))

/-- The twisted restriction at a point of the second factor at which the last coordinate
vanishes. -/
private theorem exactAt_sliceKoszul_derivedPullback_iff (hw : S'.weight = Fin.snoc S.weight 0)
    (hc : ∀ i, S.weight i ≠ 1 → c i = 0)
    {v : Fin (n + 1) → Derivation k ((Y.prod T).p.obj S'.point) ((Y.prod T).p.obj S'.point)}
    (hv : S'.IsDualFrame (Fin.snoc c 0) (I.map Fin.castSuccEmb) v)
    {ε : (Y.prod T).p.obj S'.point →ₐ[k] Y.p.obj S.point} (hε : ∀ x, ε ((Y.p.map p).hom x) = x)
    (hker : RingHom.ker ε = Ideal.span {S'.coordinates.coord (Fin.last n)}) (i m : ℤ) :
    haveI := S'.smooth
    (S.sliceKoszul hc ((homologyFunctor (ModuleCat.{u} (differentialOperators k
      (Y.p.obj S.point))) i).obj ((derivedPullback ε).obj
        ((chartComplex S'.point).obj F)))).ExactAt m ↔
      m ≠ -(I.filter fun l => S.weight l ≤ 0).card ∨
        ∀ (L : Type u) [Field L] (q : K ⊗[k] (Y.prod T).p.obj S'.point →+* L)
          (η : Fin (n + 1) → L),
          S'.coordinates.IsCharacteristic (chartAction β S'.coordinates i) q η →
            ∃ l, if 0 < S'.weight l then
              η l ≠ q (algebraMap k _ ((Fin.snoc c 0 : Fin (n + 1) → k) l))
              else q (1 ⊗ₜ S'.coordinates.coord l) ≠ 0 := by
  have := S'.smooth
  have hw₁ (l : Fin n) : S'.weight l.castSucc = S.weight l := hw ▸ Fin.snoc_castSucc _ _ _
  have hw₂ : S'.weight (Fin.last n) = 0 := hw ▸ Fin.snoc_last _ _
  have hc' (l : Fin (n + 1)) (hl : S'.weight l ≠ 1) : (Fin.snoc c 0 : Fin (n + 1) → k) l = 0 := by
    induction l using Fin.lastCases with
    | last => exact Fin.snoc_last _ _
    | cast l => exact (Fin.snoc_castSucc _ _ _).trans (hc l (hw₁ l ▸ hl))
  have hcard : ((I.map Fin.castSuccEmb).filter fun l => S'.weight l ≤ 0).card =
      (I.filter fun l => S.weight l ≤ 0).card := by
    rw [Finset.filter_map, Finset.card_map]
    exact congrArg Finset.card (Finset.filter_congr fun l _ => by simp [hw₁])
  have key := exactAt_sliceKoszul_iff hX hc' hv β (fun x ζ hζ g h₁ h₂ h₃ => ?_) i m
  · rw [hcard] at key
    obtain hm | hm := lt_or_ge (m + n) 0
    · refine iff_of_true (Koszul.exactAt_koszulComplex_of_neg hm) (.inl ?_)
      have h1 : (I.filter fun l => S.weight l ≤ 0).card ≤ n :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      omega
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hm
    have hs : {l | 0 < S'.weight l} = Fin.castSucc '' {l | 0 < S.weight l} := Set.ext fun l => by
      induction l using Fin.lastCases with
      | last => exact iff_of_false (by simp [hw₂]) fun ⟨l, _, h⟩ => Fin.castSucc_ne_last l h
      | cast l => simp [hw₁]
    rw [← key, exactAt_sliceKoszul_iff_isExactAt S hc _ hr,
      exactAt_sliceKoszul_iff_isExactAt S' hc' _ (q := r + 1) (by push_cast; omega), hs]
    exact isExactAt_derivedPullback_iff (fun x => ⟨_, hε x⟩) hker (fun l => (hε _).symm.trans
      (congrArg ε (hp l).symm)) (fun q x => CoordinateSystem.eq_zero_of_mulOperator_smul
        (apply_last_eq_zero hX hβ hp q)) {l | 0 < S.weight l} c i r
  · obtain ⟨ξ, hi, hξ⟩ := hβ ζ hζ
    have h := Covector.coordinates_prod_eq_snoc hξ p hp g
    have hl (l : Fin n) : ζ.coordinates S'.coordinates g l.castSucc =
        ξ.coordinates S.coordinates (p ≫ g.fst) l := (congrFun h _).trans (Fin.snoc_castSucc _ _ _)
    have hg (l : Fin n) : ((Y.prod T).p.map g).hom (S'.coordinates.coord l.castSucc) =
        (Y.p.map (p ≫ g.fst)).hom (S.coordinates.coord l) :=
      (congrArg _ (hp l)).trans (prod_map_fst g _)
    have key := hi (p ≫ g.fst) (fun l h => (hg l).symm.trans (h₁ _ ((hw₁ l).trans_le h)))
      (fun l h => (hl l).symm.trans ((h₂ _ (h.trans_eq (hw₁ l).symm)).trans
        (congrArg (algebraMap k _) (Fin.snoc_castSucc (α := fun _ => k) _ _ _))))
      fun l hI h => (hl l).symm.trans (h₃ _ (Finset.mem_map_of_mem _ hI) ((hw₁ l).trans_le h))
    intro l
    induction l using Fin.lastCases with
    | last => exact ⟨h₁ _ hw₂.le, fun _ => (congrFun h _).trans (Fin.snoc_last _ _)⟩
    | cast l =>
      exact ⟨(hg l).trans (key l).1, fun h => (hl l).trans ((key l).2 ((hw₁ l).ge.trans h))⟩

end Restriction

variable [IsAlgClosed k] {v : T.obj} [Algebra.Smooth k (T.p.obj v)] [IsDomain (T.p.obj v)]
  {t : CoordinateSystem k (T.p.obj v) (Fin 1)} {a₁ a₂ : (Y.prod T).obj}
  {S₁ : SliceChart (Y.prod T) a₁ (n + 1)} {S₂ : SliceChart (Y.prod T) a₂ (n + 1)}
  {j : S₁.point ⟶ S₂.point} [IsIso j] {p : S.point ⟶ S₁.point.fst}
  {g : T.p.obj v →ₐ[k] (Y.prod T).p.obj S₁.point}
  (hg : Function.Bijective (Algebra.TensorProduct.productMap
    ((Y.p.map p).hom : _ →ₐ[k] (Y.prod T).p.obj S₁.point) g))
  (hw₁ : S₁.weight = Fin.snoc S.weight 0) (hw₂ : S₂.weight = Fin.snoc S.weight 0)
  (hp₁ : ∀ l : Fin n, S₁.coordinates.coord l.castSucc = (Y.p.map p).hom (S.coordinates.coord l))
  (hp₂ : ∀ l : Fin n, S₂.coordinates.coord l.castSucc =
    (Y.p.map (p ≫ j.fst)).hom (S.coordinates.coord l))
  (hg₁ : S₁.coordinates.coord (Fin.last n) = g (t.coord 0)) {x : k}
  (hg₂ : S₂.coordinates.coord (Fin.last n) =
    ((Y.prod T).p.map j).hom (g (t.coord 0)) + algebraMap k _ x)
  (hc : ∀ i, S.weight i ≠ 1 → c i = 0)
  {v₁ : Fin (n + 1) → Derivation k ((Y.prod T).p.obj S₁.point) ((Y.prod T).p.obj S₁.point)}
  (hv₁ : S₁.IsDualFrame (Fin.snoc c 0) (I.map Fin.castSuccEmb) v₁)
  {v₂ : Fin (n + 1) → Derivation k ((Y.prod T).p.obj S₂.point) ((Y.prod T).p.obj S₂.point)}
  (hv₂ : S₂.IsDualFrame (Fin.snoc c 0) (I.map Fin.castSuccEmb) v₂)
  {ε₁ : (Y.prod T).p.obj S₁.point →ₐ[k] Y.p.obj S.point} (hε₁ : ∀ y, ε₁ ((Y.p.map p).hom y) = y)
  (hker₁ : RingHom.ker ε₁ = Ideal.span {S₁.coordinates.coord (Fin.last n)})
  {ε₂ : (Y.prod T).p.obj S₂.point →ₐ[k] Y.p.obj S.point}
  (hε₂ : ∀ y, ε₂ ((Y.p.map (p ≫ j.fst)).hom y) = y)
  (hker₂ : RingHom.ker ε₂ = Ideal.span {S₂.coordinates.coord (Fin.last n)})

include hX hβ hg hw₁ hw₂ hp₁ hp₂ hg₁ hg₂ hv₁ hv₂ hε₁ hker₁ hε₂ hker₂

/-- **Twisted restrictions at two points of a curve**, in charts whose last coordinates differ by a
constant. -/
theorem exactAt_sliceKoszul_of_parameter {i m : ℤ}
    (h : haveI := S₂.smooth
      (S.sliceKoszul hc ((homologyFunctor (ModuleCat.{u} (differentialOperators k
        (Y.p.obj S.point))) i).obj ((derivedPullback ε₂).obj
          ((chartComplex S₂.point).obj F)))).ExactAt m) :
    haveI := S₁.smooth
    (S.sliceKoszul hc ((homologyFunctor (ModuleCat.{u} (differentialOperators k
      (Y.p.obj S.point))) i).obj ((derivedPullback ε₁).obj
        ((chartComplex S₁.point).obj F)))).ExactAt m := by
  have := S₁.smooth
  have := S₂.smooth
  refine (exactAt_sliceKoszul_derivedPullback_iff hX hβ hp₁ hw₁ hc hv₁ hε₁ hker₁ i m).2
    (((exactAt_sliceKoszul_derivedPullback_iff hX hβ hp₂ hw₂ hc hv₂ hε₂ hker₂ i m).1 h).imp_right
      fun h L _ q η hη => ?_)
  let f : Y.p.obj S.point →ₐ[k] (Y.prod T).p.obj S₁.point := (Y.p.map p).hom
  let J : (Y.prod T).p.obj S₁.point →ₐ[k] (Y.prod T).p.obj S₂.point := ((Y.prod T).p.map j).hom
  let q' := q.comp (Algebra.TensorProduct.map (AlgHom.id k K) (f.comp ε₂)).toRingHom
  have hJ (y : Y.p.obj S.point) : J (f y) = (Y.p.map (p ≫ j.fst)).hom y := prod_map_fst j y
  have hq' (y : K) (r : (Y.prod T).p.obj S₂.point) : q' (y ⊗ₜ r) = q (y ⊗ₜ f (ε₂ r)) := rfl
  -- the covector at the other point
  have hη' : S₂.coordinates.IsCharacteristic (chartAction β S₂.coordinates i) q' η := by
    refine (isCharacteristic_iff_of_isIso β j (c := S₁.coordinates) (fun i l => ?_) q' η).2 ?_
    · induction l using Fin.lastCases with
      | last =>
        have h1 : J (S₁.coordinates.coord (Fin.last n)) =
            S₂.coordinates.coord (Fin.last n) - algebraMap k _ x :=
          (congrArg J hg₁).trans (eq_sub_of_add_eq hg₂.symm)
        refine (congrArg (S₂.coordinates.deriv i) h1).trans ?_
        rw [map_sub, Derivation.map_algebraMap, sub_zero, S₂.coordinates.deriv_coord]
      | cast l =>
        exact (congrArg (S₂.coordinates.deriv i) (((congrArg J (hp₁ l)).trans (hJ _)).trans
          (hp₂ l).symm)).trans (S₂.coordinates.deriv_coord _ _)
    · refine CoordinateSystem.IsCharacteristic.of_parameter (a := S.coordinates) (t := t) (f := f)
        (g := g) hg hp₁ hg₁ (apply_last_eq_zero hX hβ hp₁ i) hη fun y r => ?_
      exact (hq' y (J (f r))).trans (congrArg (fun r => q (y ⊗ₜ f r))
        ((congrArg ε₂ (hJ r)).trans (hε₂ r)))
  obtain ⟨l, hl⟩ := h L q' η hη'
  refine ⟨l, ?_⟩
  rw [hw₂] at hl
  rw [hw₁]
  split_ifs at hl ⊢
  · exact fun h => hl (h.trans (congrArg q (AlgHom.commutes _ _)).symm)
  · induction l using Fin.lastCases with
    | last =>
      refine (hl ?_).elim
      rw [hq', show ε₂ _ = 0 from hker₂.ge (Ideal.mem_span_singleton_self _), map_zero,
        TensorProduct.tmul_zero, map_zero]
    | cast l =>
      rw [hq', hp₂, hε₂] at hl
      rwa [hp₁]

end SatakeTheory.CoarseFunctor.Joint

end
