import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplexExists
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SubcomplexChains

/-!
# Congruence of chains of a covering over the skeleta

Chains over a skeleton of a maximal abelian covering are congruent when they differ by a boundary
over that skeleton and a chain over the skeleton below. Congruent combinations of lifted cells
have equal coefficients, and their projections give congruent combinations of cells.
-/

noncomputable section

open Metric Set Topology

namespace Canon.MaximalAbelianCover

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  (P : MaximalAbelianCover X x) {n : ℕ}

/-- Two chains of the covering differ by a boundary over the skeleton of their degree and a chain
over the skeleton below. -/
def LiftCongr (z z' : (singularChainsOver ℤ P.Total).X n) : Prop :=
  ∃ w ∈ chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)),
    z - z' - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom w ∈
      chainsSupportedIn ℤ n (P.skeletonPreimage n)

variable {P}

namespace LiftCongr

/-- Congruence is reflexive. -/
theorem refl (z : (singularChainsOver ℤ P.Total).X n) : LiftCongr P z z :=
  ⟨0, zero_mem _, by simp⟩

/-- Congruence is symmetric. -/
theorem symm {z z' : (singularChainsOver ℤ P.Total).X n} (h : LiftCongr P z z') :
    LiftCongr P z' z := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨-w, neg_mem hw, ?_⟩
  convert neg_mem h using 1
  rw [map_neg]
  abel

/-- Congruence is transitive. -/
theorem trans {z z' z'' : (singularChainsOver ℤ P.Total).X n} (h : LiftCongr P z z')
    (h' : LiftCongr P z' z'') : LiftCongr P z z'' := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  refine ⟨w + w', add_mem hw hw', ?_⟩
  convert add_mem h h' using 1
  rw [map_add]
  abel

/-- Congruence respects sums. -/
theorem add {z z' u u' : (singularChainsOver ℤ P.Total).X n} (h : LiftCongr P z z')
    (h' : LiftCongr P u u') : LiftCongr P (z + u) (z' + u') := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  refine ⟨w + w', add_mem hw hw', ?_⟩
  convert add_mem h h' using 1
  rw [map_add]
  abel

/-- Congruence respects finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {z z' : ι → (singularChainsOver ℤ P.Total).X n}
    (h : ∀ i ∈ s, LiftCongr P (z i) (z' i)) : LiftCongr P (∑ i ∈ s, z i) (∑ i ∈ s, z' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [refl]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Congruence respects multiples. -/
theorem zsmul (m : ℤ) {z z' : (singularChainsOver ℤ P.Total).X n} (h : LiftCongr P z z') :
    LiftCongr P (m • z) (m • z') := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨m • w, zsmul_mem hw m, ?_⟩
  convert zsmul_mem h m using 1
  rw [map_zsmul, zsmul_sub, zsmul_sub]

/-- Congruent chains have congruent boundaries. -/
theorem boundary {z z' : (singularChainsOver ℤ P.Total).X (n + 1)} (h : LiftCongr P z z') :
    LiftCongr P (((singularChainsOver ℤ P.Total).d (n + 1) n).hom z)
      (((singularChainsOver ℤ P.Total).d (n + 1) n).hom z') := by
  obtain ⟨w, -, h⟩ := h
  refine ⟨_, h, ?_⟩
  have hdd : ((singularChainsOver ℤ P.Total).d (n + 1) n).hom
      (((singularChainsOver ℤ P.Total).d (n + 1 + 1) (n + 1)).hom w) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((singularChainsOver ℤ P.Total).d_comp_d (n + 1 + 1) (n + 1) n)) w
  rw [map_sub, map_sub, hdd, sub_zero, sub_self]
  exact zero_mem _

/-- Congruent combinations of lifted cells have equal coefficients. -/
theorem eq [RelCWComplex.Finite (univ : Set X)] {r : ℕ} {e : Fin r → Cell X n}
    (he : Function.Injective e) (L : ∀ k, CellLift P n (e k))
    {c c' : Fin r → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))}
    (h : LiftCongr P (∑ k, P.cellChain (L k) (c k)) (∑ k, P.cellChain (L k) (c' k))) : c = c' := by
  obtain ⟨w, hw, h⟩ := h
  refine sub_eq_zero.1 (eq_zero_of_sum_cellChain P he L (c - c') hw ?_)
  simpa only [Pi.sub_apply, cellChain_sub, Finset.sum_sub_distrib] using h

end LiftCongr

variable (P)

omit [T2Space X] in
/-- A chain multiplied by an element of the group ring: the combination of its translates. -/
def translateChain (z : (singularChainsOver ℤ P.Total).X n) :
    MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+
      (singularChainsOver ℤ P.Total).X n where
  toFun a := a.coeff.sum fun g m => m • ((SingularChainsOver.map ℤ (deckMap P g)).f n).hom z
  map_zero' := Finsupp.sum_zero_index
  map_add' a b := by
    rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => zero_zsmul _) fun _ _ _ => add_zsmul _ _ _

omit [T2Space X] [CWComplex (univ : Set X)] in
theorem translateChain_single (z : (singularChainsOver ℤ P.Total).X n)
    (g : Abelianization (FundamentalGroup X x)) (m : ℤ) :
    P.translateChain z (MonoidAlgebra.single g m) =
      m • ((SingularChainsOver.map ℤ (deckMap P g)).f n).hom z := by
  show (MonoidAlgebra.single g m).coeff.sum
    (fun g m => m • ((SingularChainsOver.map ℤ (deckMap P g)).f n).hom z) = _
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (zero_zsmul _)

omit [T2Space X] in
/-- The chain of a lifted cell times a group ring element is its combination of translates. -/
theorem translateChain_simplex {a : Cell X n} (L : CellLift P n a)
    (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    P.translateChain (simplexChain ℤ L.simplex) c = P.cellChain L c := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, cellChain_zero]
  | add c d hc hd => rw [map_add, hc, hd, cellChain_add]
  | single g m =>
    rw [translateChain_single, cellChain_single, SingularChainsOver.map_simplexChain]
    rfl

/-- A congruence with a combination of lifted cells is multiplied by group ring elements. -/
theorem liftCongr_translateChain {r : ℕ} {e : Fin r → Cell X n} (L : ∀ k, CellLift P n (e k))
    {z : (singularChainsOver ℤ P.Total).X n}
    {c : Fin r → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))}
    (h : LiftCongr P z (∑ k, P.cellChain (L k) (c k)))
    (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    LiftCongr P (P.translateChain z a) (∑ k, P.cellChain (L k) (a * c k)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero, zero_mul, cellChain_zero, Finset.sum_const_zero]
    exact LiftCongr.refl 0
  | add a b ha hb =>
    convert ha.add hb using 1
    · rw [map_add]
    · simp only [add_mul, cellChain_add, Finset.sum_add_distrib]
  | single g m =>
    rw [translateChain_single]
    have hk : ∀ k, P.cellChain (L k) (MonoidAlgebra.single g m * c k) =
        m • ((SingularChainsOver.map ℤ (deckMap P g)).f n).hom (P.cellChain (L k) (c k)) :=
          fun k => by
      rw [map_deckMap_cellChain, MonoidAlgebra.of_apply,
        show MonoidAlgebra.single g m = m • MonoidAlgebra.single g 1 by simp, smul_mul_assoc]
      exact map_zsmul (cellChainHom P (L k)) m _
    obtain ⟨w, hw, h⟩ := h
    refine ⟨m • ((SingularChainsOver.map ℤ (deckMap P g)).f (n + 1)).hom w,
      zsmul_mem (map_deckMap_mem P g hw) m, ?_⟩
    convert zsmul_mem (map_deckMap_mem P g h) m using 1
    · rfl
    simp only [hk, map_sub, map_sum, map_zsmul, zsmul_sub]
    congr 2
    · exact (map_sum (zsmulAddGroupHom (α := (singularChainsOver ℤ P.Total).X n) m) _ _).symm
    · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((SingularChainsOver.map ℤ (deckMap P g)).comm (n + 1) n)) w

/-- The projection of an integral chain of the covering. -/
def pushProj (n : ℕ) : (singularChainsOver ℤ P.Total).X n →+ singularChains X n :=
  (pushChain ⟨P.proj, P.isQuotientCoveringMap.isCoveringMap.continuous⟩ n).comp toIntChain

omit [T2Space X] in
/-- The projection of a lifted cell times a group ring element is the cell times its sum of
coefficients. -/
theorem pushProj_cellChain {a : Cell X n} (L : CellLift P n a)
    (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    P.pushProj n (P.cellChain L c) =
      MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X x)) 1 c •
        SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n)) := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => rw [cellChain_zero, map_zero, map_zero, zero_zsmul]
  | add c d hc hd => rw [cellChain_add, map_add, hc, hd, map_add, add_zsmul]
  | single g m =>
    rw [cellChain_single, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one,
      map_zsmul]
    congr 1
    rw [pushProj, AddMonoidHom.comp_apply, toIntChain_simplexChain, pushChain_toChain]
    congr 1
    ext t
    exact (P.isQuotientCoveringMap.map_smul g).trans (L.proj_map _)

omit [T2Space X] [CWComplex (univ : Set X)] in
/-- The projection commutes with the boundary. -/
theorem singularBoundary_pushProj (c : (singularChainsOver ℤ P.Total).X (n + 1)) :
    singularBoundary X n (P.pushProj (n + 1) c) =
      P.pushProj n (((singularChainsOver ℤ P.Total).d (n + 1) n).hom c) :=
  (pushChain_singularBoundary _ _).symm

/-- Congruent chains have congruent projections. -/
theorem LiftCongr.cellCongr [RelCWComplex.Finite (univ : Set X)]
    {z z' : (singularChainsOver ℤ P.Total).X n} (h : LiftCongr P z z') :
    CellCongr (P.pushProj n z) (P.pushProj n z') := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨P.pushProj (n + 1) w,
    pushChain_mem_chainsWithin _ (fun _ hy => hy) (toIntChain_mem hw), ?_⟩
  rw [singularBoundary_pushProj, ← map_sub, ← map_sub]
  exact pushChain_mem_chainsWithin _ (fun _ hy => hy) (toIntChain_mem h)

end Canon.MaximalAbelianCover

namespace Canon.CellularChainComplex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {P : MaximalAbelianCover X x} (K : CellularChainComplex P)

/-- The boundary of an oriented lifted cell is congruent to the combination in its column. -/
theorem liftCongr_differential (i : ℕ) (j : Fin (K.complex.rank (i + 1))) :
    P.LiftCongr (((singularChainsOver ℤ P.Total).d (i + 1) i).hom
        ((K.orientation (i + 1) j : ℤ) • simplexChain ℤ (K.lift (i + 1) j).simplex))
      (∑ k, P.cellChain (K.lift i k)
        ((K.orientation i k : ℤ) • K.complex.differential i k j)) := by
  obtain ⟨w, hw, h⟩ := K.differential_spec i j
  refine ⟨w, hw, ?_⟩
  convert h using 4
  exact map_zsmul (MaximalAbelianCover.cellChainHom P (K.lift i _)) _ _

/-- The sum of coefficients of an entry of the differential is the incidence number of the two
oriented cells. -/
theorem lift_differential [RelCWComplex.Finite (univ : Set X)] (i : ℕ)
    (k : Fin (K.complex.rank i)) (j : Fin (K.complex.rank (i + 1))) :
    MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X x)) 1
        (K.complex.differential i k j) =
      (K.orientation i k : ℤ) * (K.orientation (i + 1) j : ℤ) *
        cellIncidence (K.order (i + 1) j) (K.order i k) := by
  classical
  have h := MaximalAbelianCover.LiftCongr.cellCongr P (K.liftCongr_differential i j)
  set ε := MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X x)) 1
  rw [← P.singularBoundary_pushProj, map_zsmul, map_zsmul, map_sum] at h
  simp only [MaximalAbelianCover.pushProj_cellChain, map_zsmul] at h
  let v : Cell X i → ℤ := fun b =>
    (K.orientation i ((K.order i).symm b) : ℤ) • ε (K.complex.differential i ((K.order i).symm b) j)
  have := finite_cell (X := X) i
  have hv : ∑ l, ((K.orientation i l : ℤ) • ε (K.complex.differential i l j)) •
      SingularSimplex.toChain ((cellMap i (K.order i l)).comp (simplexToCube i)) = cellSum v := by
    let := Fintype.ofFinite (Cell X i)
    rw [cellSum, finsum_eq_sum_of_fintype, ← (K.order i).sum_comp]
    simp [v]
  rw [hv, show P.pushProj (i + 1) (simplexChain ℤ (K.lift (i + 1) j).simplex) =
      SingularSimplex.toChain ((cellMap (i + 1) (K.order (i + 1) j)).comp (simplexToCube (i + 1)))
    from (congrArg _ (toIntChain_simplexChain _)).trans ((pushChain_toChain _ _).trans
      (congrArg _ (ContinuousMap.ext fun t => (K.lift (i + 1) j).proj_map _)))] at h
  have h' := (((cellCongr_cellIncidence (K.order (i + 1) j)).zsmul
    (K.orientation (i + 1) j : ℤ)).symm.trans h)
  rw [← cellSum_smul] at h'
  have e := congrFun h'.eq (K.order i k)
  simp only [v, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at e
  rw [mul_assoc, e, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end Canon.CellularChainComplex
