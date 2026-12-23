import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal

/-!
# Free families

Powers of a family of topological vector spaces, and the free families of finite rank.

## Main definitions

* `Supermanifold.ModuleSheaf.power V ι`: the family of the sections of `V` indexed by `ι`.
* `Supermanifold.freeOperator`: the operator from a free family with given even values at the basis.
* `Supermanifold.rowMul`, `Supermanifold.mulColumn`, `Supermanifold.pairing`, `Supermanifold.outer`:
  products of row vectors, matrices and column vectors.

## Main results

* `Supermanifold.isTensor_outer`: the tensor product of column and row vectors is the family of
  matrices.
* `Supermanifold.existsUnique_pairing`: when matrices may be moved from one vector to the other, it
  is the family of functions.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {S : Supermanifold.{u}} {ι κ : Type}

namespace ModuleSheaf

/-- The power of a family with a set of indices. -/
def power (V : ModuleSheaf S) (ι : Type) : ModuleSheaf S where
  sections U := ι → V.sections U
  continuous_smul U := by
    let := functionsTopology S U
    exact continuous_pi fun i => (V.continuous_smul U).comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  parity U := LinearMap.pi fun i => V.parity U ∘ₗ LinearMap.proj i
  parity_parity U x := funext fun i => V.parity_parity U (x i)
  parity_smul U a x := funext fun i => V.parity_smul U a (x i)
  continuous_parity U := continuous_pi fun i => (V.continuous_parity U).comp (continuous_apply i)
  restrict h := LinearMap.pi fun i => V.restrict h ∘ₗ LinearMap.proj i
  restrict_refl U x := funext fun i => V.restrict_refl U (x i)
  restrict_restrict h h' x := funext fun i => V.restrict_restrict h h' (x i)
  restrict_smul h a x := funext fun i => V.restrict_smul h a (x i)
  restrict_parity h x := funext fun i => V.restrict_parity h (x i)
  continuous_restrict h :=
    continuous_pi fun i => (V.continuous_restrict h).comp (continuous_apply i)
  glue U x hx := by
    choose y hy hu using fun i => V.glue U (fun j => x j i) fun j k => congrFun (hx j k) i
    exact ⟨y, fun j => funext fun i => hy i j,
      fun z hz => funext fun i => hu i (z i) fun j => congrFun (hz j) i⟩
  isInducing_restrict {κ} U := by
    have h := Topology.IsInducing.piMap fun _ : ι => V.isInducing_restrict U
    exact .of_comp (continuous_pi fun j => continuous_pi fun i =>
        (V.continuous_restrict (le_iSup U j)).comp (continuous_apply i))
      (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp (continuous_apply j)) h

variable {V V' W : ModuleSheaf S}

/-- The bilinear map of powers that multiplies the components `i` and `j` of its arguments. -/
def Bilinear.component (b : Bilinear V V' W) (i : ι) (j : κ) :
    Bilinear (V.power ι) (V'.power κ) W where
  app U := (b.app U).compl₁₂ (LinearMap.proj i) (LinearMap.proj j)
  continuous U := by
    have h : Continuous fun p : (ι → V.sections U) × (κ → V'.sections U) => (p.1 i, p.2 j) :=
      ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_snd)
    exact (b.continuous U).comp h
  natural h x y := b.natural h (x i) (y j)
  app_smul_left U a x y := b.app_smul_left U a (x i) (y j)
  app_smul_right U a x y := b.app_smul_right U a (x i) (y j)
  app_parity U x y := b.app_parity U (x i) (y j)

/-- The bilinear map to a power with given components. -/
def Bilinear.pi (b : ι → Bilinear V V' W) : Bilinear V V' (W.power ι) where
  app U := LinearMap.mk₂ ℝ (fun x y i => (b i).app U x y)
    (fun x x' y => funext fun i => (b i).app U |>.map_add₂ x x' y)
    (fun c x y => funext fun i => (b i).app U |>.map_smul₂ c x y)
    (fun x y y' => funext fun i => map_add ((b i).app U x) y y')
    (fun c x y => funext fun i => map_smul ((b i).app U x) c y)
  continuous U := continuous_pi fun i => (b i).continuous U
  natural h x y := funext fun i => (b i).natural h x y
  app_smul_left U a x y := funext fun i => (b i).app_smul_left U a x y
  app_smul_right U a x y := funext fun i => (b i).app_smul_right U a x y
  app_parity U x y := funext fun i => (b i).app_parity U x y

/-- The sum of finitely many bilinear maps. -/
def Bilinear.sum [Fintype ι] (b : ι → Bilinear V V' W) : Bilinear V V' W where
  app U := ∑ i, (b i).app U
  continuous U := by
    simp only [LinearMap.sum_apply]
    exact continuous_finsetSum _ fun i _ => (b i).continuous U
  natural h x y := by simp only [LinearMap.sum_apply, map_sum, (b _).natural]
  app_smul_left U a x y := by
    simp only [LinearMap.sum_apply, Finset.smul_sum, (b _).app_smul_left]
  app_smul_right U a x y := by
    simp only [LinearMap.sum_apply, Finset.smul_sum, (b _).app_smul_right, Finset.sum_add_distrib]
  app_parity U x y := by simp only [LinearMap.sum_apply, map_sum, (b _).app_parity]

theorem Bilinear.sum_apply [Fintype ι] (b : ι → Bilinear V V' W) {U} (x : V.sections U)
    (y : V'.sections U) : (Bilinear.sum b).app U x y = ∑ i, (b i).app U x y := by
  simp only [Bilinear.sum, LinearMap.sum_apply]

end ModuleSheaf

variable (S) in
/-- The free family with a basis indexed by `ι`. -/
abbrev freeFamily (ι : Type) : ModuleSheaf S :=
  (functionsSheaf S).power ι

/-- A section of the basis of a free family. -/
def basisSection [DecidableEq ι] (i : ι) : (freeFamily S ι).sections ⊤ :=
  Pi.single i (1 : S.functions ⊤)

theorem parity_basisSection [DecidableEq ι] (i : ι) :
    (freeFamily S ι).parity ⊤ (basisSection i) = basisSection i := funext fun j => by
  change (S.functions ⊤).parity ((Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) j) =
    (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) j
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, map_zero]

theorem restrict_basisSection [DecidableEq ι] (i : ι) (U : Opens S.space) :
    (freeFamily S ι).restrict (le_top : U ≤ ⊤) (basisSection i) =
      (Pi.single i (1 : S.functions U) : ι → S.functions U) := funext fun j => by
  change S.restrict _ ((Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) j) =
    (Pi.single i (1 : S.functions U) : ι → S.functions U) j
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact map_one (S.restrict _).toAlgHom
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    exact map_zero (S.restrict _).toAlgHom

theorem sum_smul_basisSection [DecidableEq ι] [Fintype ι] {U : Opens S.space}
    (x : ι → S.functions U) :
    ∑ i, x i • (freeFamily S ι).restrict (le_top : U ≤ ⊤) (basisSection i) = x := by
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.univ_sum_single x)
  rw [restrict_basisSection]
  refine funext fun j => ?_
  change x i * (Pi.single i (1 : S.functions U) : ι → S.functions U) j =
    (Pi.single i (x i) : ι → S.functions U) j
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]

variable {V : ModuleSheaf S}

/-- The operator from a free family with given even values at the basis. -/
def freeOperator [Fintype ι] (v : ι → V.sections ⊤) (hv : ∀ i, V.parity ⊤ (v i) = v i) :
    Operator (freeFamily S ι) V where
  app U := ∑ i, ((smulOperator V (v i) (hv i)).app U).comp (LinearMap.proj i)
  continuous U := by
    simp only [LinearMap.coe_sum, Finset.sum_fn]
    exact continuous_finsetSum _ fun i _ =>
      ((smulOperator V (v i) (hv i)).continuous U).comp (continuous_apply i)
  natural h x := by
    simp only [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (smulOperator V (v i) (hv i)).natural h (x i)
  map_smul U a x := by
    simp only [LinearMap.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smulOperator V (v i) (hv i)).map_smul U a (x i)
  map_parity U x := by
    simp only [LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (smulOperator V (v i) (hv i)).map_parity U (x i)

theorem freeOperator_apply [Fintype ι] {v : ι → V.sections ⊤} (hv : ∀ i, V.parity ⊤ (v i) = v i)
    {U : Opens S.space} (x : ι → S.functions U) :
    (freeOperator v hv).app U x = ∑ i, x i • V.restrict le_top (v i) :=
  LinearMap.sum_apply _ _ _

theorem operator_free_apply [DecidableEq ι] [Fintype ι] (L : Operator (freeFamily S ι) V) {U}
    (x : ι → S.functions U) :
    L.app U x = ∑ i, x i • V.restrict le_top (L.app ⊤ (basisSection i)) := by
  conv_lhs => rw [← sum_smul_basisSection x]
  exact (map_sum (L.app U) _ _).trans (Finset.sum_congr rfl fun i _ =>
    (L.map_smul U _ _).trans (congrArg (x i • ·) (L.natural le_top _)))

theorem operator_free_ext [DecidableEq ι] [Fintype ι] {L L' : Operator (freeFamily S ι) V}
    (h : ∀ i, L.app ⊤ (basisSection i) = L'.app ⊤ (basisSection i)) : L = L' :=
  Operator.ext (funext fun _ => LinearMap.ext fun x => (operator_free_apply L x).trans
    ((Finset.sum_congr rfl fun i _ => by rw [h]).trans (operator_free_apply L' x).symm))

theorem ModuleSheaf.Bilinear.parity_basisSection [DecidableEq ι] [DecidableEq κ]
    (b : Bilinear (freeFamily S ι) (freeFamily S κ) V) (i : ι) (j : κ) :
    V.parity ⊤ (b.app ⊤ (basisSection i) (basisSection j)) =
      b.app ⊤ (basisSection i) (basisSection j) := by
  rw [b.app_parity, Supermanifold.parity_basisSection, Supermanifold.parity_basisSection]

theorem bilinear_free_apply [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    (b : Bilinear (freeFamily S ι) (freeFamily S κ) V) {U} (x : ι → S.functions U)
    (y : κ → S.functions U) : b.app U x y = ∑ i, ∑ j,
      (x i * y j) • V.restrict le_top (b.app ⊤ (basisSection i) (basisSection j)) := by
  conv_lhs => rw [← sum_smul_basisSection x, ← sum_smul_basisSection y]
  refine ((b.app U).map_sum₂ _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (map_sum (b.app U _) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [b.app_smul_left, b.app_smul_right, ← (freeFamily S ι).restrict_parity, parity_basisSection,
    ← add_smul, evenPart_add_oddComponent, b.natural, mul_smul]

/-- The product of a row vector and a column vector. -/
def pairing [Fintype ι] : Bilinear (freeFamily S ι) (freeFamily S ι) (functionsSheaf S) :=
  .sum fun i => (mulBilinear S).component i i

/-- The product of a row vector and a matrix. -/
def rowMul [Fintype ι] : Bilinear (freeFamily S ι) (freeFamily S (ι × κ)) (freeFamily S κ) :=
  .pi fun j => .sum fun i => (mulBilinear S).component i (i, j)

/-- The product of a matrix and a column vector. -/
def mulColumn [Fintype κ] : Bilinear (freeFamily S (ι × κ)) (freeFamily S κ) (freeFamily S ι) :=
  .pi fun i => .sum fun j => (mulBilinear S).component (i, j) j

/-- The product of a column vector and a row vector. -/
def outer : Bilinear (freeFamily S ι) (freeFamily S κ) (freeFamily S (ι × κ)) :=
  .pi fun p => (mulBilinear S).component p.1 p.2

theorem pairing_apply [Fintype ι] {U} (x y : ι → S.functions U) :
    pairing.app U x y = ∑ i, x i * y i :=
  Bilinear.sum_apply (V := freeFamily S ι) (V' := freeFamily S ι) _ x y

theorem rowMul_apply [Fintype ι] {U} (x : ι → S.functions U) (a : ι × κ → S.functions U) (j : κ) :
    rowMul.app U x a j = ∑ i, x i * a (i, j) :=
  Bilinear.sum_apply (V := freeFamily S ι) (V' := freeFamily S (ι × κ)) _ x a

theorem mulColumn_apply [Fintype κ] {U} (a : ι × κ → S.functions U) (y : κ → S.functions U)
    (i : ι) : mulColumn.app U a y i = ∑ j, a (i, j) * y j :=
  Bilinear.sum_apply (V := freeFamily S (ι × κ)) (V' := freeFamily S κ) _ a y

theorem outer_basisSection [DecidableEq ι] [DecidableEq κ] (p : ι × κ) :
    outer.app ⊤ (basisSection p.1) (basisSection p.2) =
      (basisSection p : (freeFamily S (ι × κ)).sections ⊤) := funext fun r => by
  change (Pi.single p.1 (1 : S.functions ⊤) : ι → S.functions ⊤) r.1 *
    (Pi.single p.2 (1 : S.functions ⊤) : κ → S.functions ⊤) r.2 =
      (Pi.single p (1 : S.functions ⊤) : ι × κ → S.functions ⊤) r
  by_cases h₁ : r.1 = p.1 <;> by_cases h₂ : r.2 = p.2 <;>
    simp [Pi.single_apply, Prod.ext_iff, h₁, h₂]

theorem rowMul_basisSection [DecidableEq ι] [DecidableEq κ] [Fintype ι] (i : ι) (j : κ) :
    rowMul.app ⊤ (basisSection i) (basisSection (i, j)) =
      (basisSection j : (freeFamily S κ).sections ⊤) := funext fun r => by
  refine (rowMul_apply _ _ r).trans ?_
  change ∑ l, (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) l *
    (Pi.single (i, j) (1 : S.functions ⊤) : ι × κ → S.functions ⊤) (l, r) =
      (Pi.single j (1 : S.functions ⊤) : κ → S.functions ⊤) r
  by_cases h : r = j <;> simp [Pi.single_apply, h]

theorem mulColumn_basisSection [DecidableEq ι] [DecidableEq κ] [Fintype κ] (i : ι) (j k : κ) :
    mulColumn.app ⊤ (basisSection (i, j)) (basisSection k) =
      if j = k then (basisSection i : (freeFamily S ι).sections ⊤) else 0 := funext fun r => by
  refine (mulColumn_apply _ _ r).trans ?_
  change ∑ l, (Pi.single (i, j) (1 : S.functions ⊤) : ι × κ → S.functions ⊤) (r, l) *
    (Pi.single k (1 : S.functions ⊤) : κ → S.functions ⊤) l = _
  by_cases h : j = k
  · subst h
    rw [if_pos rfl]
    change _ = (Pi.single i (1 : S.functions ⊤) : ι → S.functions ⊤) r
    by_cases hr : r = i <;> simp [Pi.single_apply, hr]
  · rw [if_neg h]
    change _ = (0 : S.functions ⊤)
    simp [Pi.single_apply, Ne.symm h]

theorem isTensor_outer [Fintype ι] [Fintype κ] :
    (outer : Bilinear (freeFamily S ι) (freeFamily S κ) _).IsTensor := by
  classical
  intro W b
  let L : Operator (freeFamily S (ι × κ)) W :=
    freeOperator (fun p => b.app ⊤ (basisSection p.1) (basisSection p.2)) fun p =>
      b.parity_basisSection p.1 p.2
  have hL : ∀ U x y, L.app U (outer.app U x y) = b.app U x y := fun U x y =>
    ((freeOperator_apply _ _).trans (Fintype.sum_prod_type _)).trans
      (bilinear_free_apply b x y).symm
  refine ⟨L, hL, fun L' hL' => operator_free_ext fun p => ?_⟩
  rw [← outer_basisSection, hL', hL]

/-- Matrices may be moved from a row vector to a column vector. -/
theorem pairing_rowMul [Fintype ι] [Fintype κ] {U} (x : ι → S.functions U)
    (a : ι × κ → S.functions U) (y : κ → S.functions U) :
    pairing.app U (rowMul.app U x a) y = pairing.app U x (mulColumn.app U a y) := by
  refine (pairing_apply _ y).trans (Eq.trans ?_ (pairing_apply x _).symm)
  simp only [rowMul_apply, mulColumn_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem existsUnique_pairing [Fintype ι] [Nonempty ι]
    (b : Bilinear (freeFamily S ι) (freeFamily S ι) V)
    (hb : ∀ U x a y, b.app U (rowMul.app U x a) y = b.app U x (mulColumn.app U a y)) :
    ∃! L : Operator (functionsSheaf S) V, ∀ U x y, L.app U (pairing.app U x y) = b.app U x y := by
  classical
  obtain ⟨o⟩ := ‹Nonempty ι›
  let v := b.app ⊤ (basisSection o) (basisSection o)
  have key : ∀ i j : ι, b.app ⊤ (basisSection i) (basisSection j) = if i = j then v else 0 := by
    intro i j
    rw [← rowMul_basisSection o i, hb, mulColumn_basisSection]
    split_ifs with h
    · rfl
    · exact map_zero (b.app ⊤ _)
  have h1 : pairing.app ⊤ (basisSection o) (basisSection o) = (1 : S.functions ⊤) := by
    refine (pairing_apply _ _).trans ?_
    change ∑ i, (Pi.single o (1 : S.functions ⊤) : ι → S.functions ⊤) i *
      (Pi.single o (1 : S.functions ⊤) : ι → S.functions ⊤) i = 1
    simp [Pi.single_apply]
  have hv : V.parity ⊤ v = v := b.parity_basisSection o o
  refine ⟨smulOperator V v hv, fun U x y => ?_, fun L hL => Operator.ext_one ?_⟩
  · refine ((congrArg (fun c : S.functions U => c • V.restrict (le_top : U ≤ ⊤) v)
      (pairing_apply x y)).trans ?_).trans (bilinear_free_apply b x y).symm
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [key, apply_ite (V.restrict _), map_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  · exact ((congrArg (L.app ⊤) h1.symm).trans (hL ⊤ _ _)).trans (smulOperator_one hv).symm

end Supermanifold

end
