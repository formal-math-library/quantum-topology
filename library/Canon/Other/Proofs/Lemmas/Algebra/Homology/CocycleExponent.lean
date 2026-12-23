import Canon.Other.Proofs.Lemmas.Algebra.Homology.ActionBar
import Canon.Other.Proofs.Lemmas.Algebra.Homology.CocyclePowers
import Canon.Other.Proofs.Lemmas.Algebra.Homology.SimplicialDoubleChains
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# An exponent for the chains on cocycles

The chains on the cocycles of degree `N = m + 1` have their homology in degree `N + i + 1`,
`i + 1 < N`, killed by the product of the factorials up to `i + 2`. The cochains of degree `m` are
contractible with a free action of the cocycles, so the bar constructions of these lattices compute
that homology; on the homology of a lattice in degree `j` the factorial of `j` factors through the
`j`-th tensor power, which has no homology outside degree `j * m`.

## Main results

* `Canon.exists_nsmul_eq_cocycleBoundary`
-/

noncomputable section

open CategoryTheory Simplicial Opposite Finsupp
open scoped TensorProduct

namespace Canon

namespace CocycleBar

variable (m : ℕ)

/-- Cochains with bar simplices of cocycles. -/
def pointedSet (j : ℕ) : SimplexCategoryᵒᵖ ⥤ Type where
  obj n := (SimplexFace m n.unop.len → ℤ) × (Fin j → simplexCocycles m n.unop.len)
  map f := ↾fun v ↦ (simplexPull f.unop.toOrderHom v.1,
    simplexCocycles.pull f.unop.toOrderHom ∘ v.2)
  map_id n := by
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun v ↦ Prod.ext (simplexPull_id (m := m) _) ?_
    exact funext fun a ↦ Subtype.ext (simplexPull_id (m := m) _)
  map_comp f g := by
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun v ↦
      Prod.ext (simplexPull_comp f.unop.toOrderHom g.unop.toOrderHom _) ?_
    exact funext fun a ↦ Subtype.ext (simplexPull_comp f.unop.toOrderHom g.unop.toOrderHom _)

/-- Bar simplices of cocycles. -/
def barSet (j : ℕ) : SimplexCategoryᵒᵖ ⥤ Type where
  obj n := Fin j → simplexCocycles m n.unop.len
  map f := ↾fun v ↦ simplexCocycles.pull f.unop.toOrderHom ∘ v
  map_id _ := ConcreteCategory.hom_ext (C := Type) _ _ fun _ ↦
    funext fun _ ↦ Subtype.ext (simplexPull_id (m := m) _)
  map_comp f g := ConcreteCategory.hom_ext (C := Type) _ _ fun _ ↦
    funext fun _ ↦ Subtype.ext (simplexPull_comp f.unop.toOrderHom g.unop.toOrderHom _)

/-- The cocycles as a simplicial set. -/
def cocycleSet : SimplexCategoryᵒᵖ ⥤ Type where
  obj n := simplexCocycles m n.unop.len
  map f := ↾fun c ↦ simplexCocycles.pull f.unop.toOrderHom c
  map_id _ := ConcreteCategory.hom_ext (C := Type) _ _ fun _ ↦
    Subtype.ext (simplexPull_id (m := m) _)
  map_comp f g := ConcreteCategory.hom_ext (C := Type) _ _ fun _ ↦
    Subtype.ext (simplexPull_comp f.unop.toOrderHom g.unop.toOrderHom _)

/-- Forgetting the cochain. -/
def forget (j : ℕ) : pointedSet m j ⟶ barSet m j where
  app _ := ↾Prod.snd

/-- The zero cochain before a bar simplex. -/
def withZero (j : ℕ) : barSet m j ⟶ pointedSet m j where
  app _ := ↾fun g ↦ (0, g)
  naturality _ _ f := ConcreteCategory.hom_ext (C := Type) _ _ fun _ ↦
    Prod.ext (map_zero (simplexPull f.unop.toOrderHom)).symm rfl

/-- The coboundary of the cochain. -/
def augment : pointedSet m 0 ⟶ cocycleSet (m + 1) where
  app n := ↾fun v ↦ simplexCocycles.ofCochain m n.unop.len v.1
  naturality _ _ f := ConcreteCategory.hom_ext (C := Type) _ _ fun v ↦
    Subtype.ext (simplexCoboundary_simplexPull f.unop.toOrderHom v.1)

/-- The differential on cochains with bar simplices. -/
def pointedBoundary (j : ℕ) :
    finsuppSimplicial (pointedSet m (j + 1)) ⟶ finsuppSimplicial (pointedSet m j) where
  app n := AddCommGrpCat.ofHom (ActionBar.boundary (simplexCocycles m n.unop.len).subtype j)
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
    ActionBar.boundary_mapDomain _ _ (simplexPull f.unop.toOrderHom)
      (simplexCocycles.pull f.unop.toOrderHom) (fun _ ↦ rfl) x)

/-- The differential on bar simplices. -/
def barBoundary (j : ℕ) :
    finsuppSimplicial (barSet m (j + 1)) ⟶ finsuppSimplicial (barSet m j) where
  app n := AddCommGrpCat.ofHom (LatticeBar.barBoundary (simplexCocycles m n.unop.len) j)
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
    LatticeBar.barBoundary_mapDomain (simplexCocycles.pull f.unop.toOrderHom) x)

/-- The map to the tensor powers. -/
def toTensor (j : ℕ) :
    finsuppSimplicial (barSet m j) ⟶ tensorPowerSimplicial (simplexCocycleGroup m) j where
  app n := AddCommGrpCat.ofHom (LatticeBar.barTensor (simplexCocycles m n.unop.len) j)
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
    LatticeBar.barTensor_mapDomain (simplexCocycles.pull f.unop.toOrderHom) x)

theorem pointedBoundary_pointedBoundary (q j : ℕ)
    (x : (finsuppSimplicial (pointedSet m (j + 2))) _⦋q⦌) :
    ((pointedBoundary m j).app (op ⦋q⦌)).hom (((pointedBoundary m (j + 1)).app (op ⦋q⦌)).hom x) =
      0 :=
  ActionBar.boundary_boundary _ Subtype.val_injective x

theorem barBoundary_barBoundary (q j : ℕ) (x : (finsuppSimplicial (barSet m (j + 2))) _⦋q⦌) :
    ((barBoundary m j).app (op ⦋q⦌)).hom (((barBoundary m (j + 1)).app (op ⦋q⦌)).hom x) = 0 :=
  DFunLike.congr_fun LatticeBar.barBoundary_comp_barBoundary x

/-- The double complex of cochains with bar simplices. -/
def pointedChains :=
  DoubleChains.ofSimplicial (fun j ↦ finsuppSimplicial (pointedSet m j)) (pointedBoundary m)
    (pointedBoundary_pointedBoundary m)

/-- The double complex of bar simplices. -/
def barChains :=
  DoubleChains.ofSimplicial (fun j ↦ finsuppSimplicial (barSet m j)) (barBoundary m)
    (barBoundary_barBoundary m)

/-- The map forgetting the cochain, on formal combinations. -/
def forgetMap (j : ℕ) := finsuppSimplicialMap (forget m j)

/-- The map putting the zero cochain, on formal combinations. -/
def withZeroMap (j : ℕ) := finsuppSimplicialMap (withZero m j)

theorem forgetMap_withZeroMap (q j : ℕ) (x : (finsuppSimplicial (barSet m j)) _⦋q⦌) :
    ((forgetMap m j).app (op ⦋q⦌)).hom (((withZeroMap m j).app (op ⦋q⦌)).hom x) = x := by
  show mapDomain _ (mapDomain _ x) = x
  refine mapDomain_comp.symm.trans ?_
  exact mapDomain_id

theorem barBoundary_forgetMap (q j : ℕ)
    (x : (finsuppSimplicial (pointedSet m (j + 1))) _⦋q⦌) :
    ((barBoundary m j).app (op ⦋q⦌)).hom (((forgetMap m (j + 1)).app (op ⦋q⦌)).hom x) =
      ((forgetMap m j).app (op ⦋q⦌)).hom (((pointedBoundary m j).app (op ⦋q⦌)).hom x) := by
  refine DFunLike.congr_fun
    (f := (LatticeBar.barBoundary (simplexCocycles m q) j).comp
      (Finsupp.mapDomain.addMonoidHom Prod.snd))
    (g := (Finsupp.mapDomain.addMonoidHom Prod.snd).comp
      (ActionBar.boundary (simplexCocycles m q).subtype j))
    (LatticeBar.chains_ext fun v ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply, mapDomain_single,
    LatticeBar.barBoundary_single, ActionBar.boundary_single, mapDomain_finsetSum, mapDomain_smul]
  rfl

variable {m}

/-- A cycle of bar simplices of cocycles of a degree too high for the simplex bounds. -/
theorem mem_range_of_lt {p j : ℕ} (hp : p < m)
    {z : (Fin (j + 1) → simplexCocycles m p) →₀ ℤ}
    (hz : LatticeBar.barBoundary _ j z = 0) :
    z ∈ (LatticeBar.barBoundary (simplexCocycles m p) (j + 1)).range :=
  have := simplexCocycles.subsingleton_of_lt hp
  ActionBar.exists_barBoundary_eq_of_subsingleton hz

/-- Up to the factorial of `j`, vertical classes in the row `j` bound off degree `j * m`. -/
theorem exists_eq_d₁_add_d₂ {p j : ℕ} (hp : p ≠ j * m)
    (z : (finsuppSimplicial (barSet m j)) _⦋p⦌) (hz₂ : z ∈ (barChains m).cycles₂ p j)
    (hz₁ : z ∈ (barChains m).relativeCycles p j) :
    ∃ w v, w ∈ (barChains m).cycles₂ (p + 1) j ∧
      (j.factorial : ℤ) • z = (barChains m).d₁ p j w + (barChains m).d₂ p j v := by
  have hkill : ∀ (q : ℕ) (y : (finsuppSimplicial (barSet m (j + 1))) _⦋q⦌),
      ((toTensor m j).app (op ⦋q⦌)).hom ((barChains m).d₂ q j y) = 0 := fun q y ↦ by
    show ((toTensor m j).app (op ⦋q⦌)).hom
      ((-1 : ℤ) ^ q • ((barBoundary m j).app (op ⦋q⦌)).hom y) = 0
    rw [map_zsmul, show ((toTensor m j).app (op ⦋q⦌)).hom (((barBoundary m j).app (op ⦋q⦌)).hom y) =
      0 from DFunLike.congr_fun LatticeBar.barTensor_comp_barBoundary y, smul_zero]
  have hc : ((toTensor m j).app (op ⦋p⦌)).hom z ∈ faceCycles _ p := by
    cases p with
    | zero => trivial
    | succ p =>
      obtain ⟨y, hy⟩ := hz₁
      show faceBoundary _ p _ = 0
      rw [faceBoundary_app]
      exact (congrArg _ hy.symm).trans (hkill p y)
  obtain ⟨t, ht⟩ := isExactFacesAt_tensorPower_cocycles m j hp hc
  obtain ⟨w, hw, hwt⟩ : ∃ w, w ∈ (barChains m).cycles₂ (p + 1) j ∧
      QuotientAddGroup.mk w = LatticeBar.barProduct (simplexCocycles m (p + 1)) j t := by
    cases j with
    | zero =>
      obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective
        (LatticeBar.barProduct (simplexCocycles m (p + 1)) 0 t)
      exact ⟨w, trivial, hw⟩
    | succ j =>
      obtain ⟨w, hw, hwt⟩ := LatticeBar.exists_cycle_barProduct t
      exact ⟨w, (DoubleChains.mem_cycles₂_ofSimplicial _ _ _).2 hw, hwt⟩
  have hfact : LatticeBar.barProduct (simplexCocycles m p) j
      (LatticeBar.barTensor _ j z) = j.factorial •
        QuotientAddGroup.mk (s := (LatticeBar.barBoundary (simplexCocycles m p) j).range) z := by
    cases j with
    | zero => rw [Nat.factorial_zero, one_smul]; exact LatticeBar.barProduct_barTensor_zero z
    | succ j =>
      exact LatticeBar.barProduct_barTensor z
        ((DoubleChains.mem_cycles₂_ofSimplicial _ _ _).1 hz₂)
  let π : (finsuppSimplicial (barSet m j)) _⦋p⦌ →+
      ((Fin j → simplexCocycles m p) →₀ ℤ) ⧸
        (LatticeBar.barBoundary (simplexCocycles m p) j).range :=
    QuotientAddGroup.mk' (LatticeBar.barBoundary (simplexCocycles m p) j).range
  let μ : (tensorPowerSimplicial (simplexCocycleGroup m) j) _⦋p⦌ →+
      ((Fin j → simplexCocycles m p) →₀ ℤ) ⧸
        (LatticeBar.barBoundary (simplexCocycles m p) j).range :=
    LatticeBar.barProduct (simplexCocycles m p) j
  have hmk : π (faceBoundary (finsuppSimplicial (barSet m j)) p w) =
      π ((j.factorial : ℤ) • z) := by
    rw [map_zsmul, natCast_zsmul]
    refine Eq.trans ?_ hfact
    refine Eq.trans ?_ (congrArg μ ht)
    rw [faceBoundary_apply, faceBoundary_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_zsmul, map_zsmul]
    congr 1
    refine Eq.trans ?_ (LatticeBar.barProduct_map
      (simplexCocycles.pull (SimplexCategory.δ k).toOrderHom) t).symm
    rw [← hwt]
    rfl
  obtain ⟨v, hv⟩ : (j.factorial : ℤ) • z - faceBoundary (finsuppSimplicial (barSet m j)) p w ∈
      ((barChains m).d₂ p j).range :=
    (DoubleChains.mem_range_d₂_ofSimplicial _ _ _).2
      (QuotientAddGroup.eq_iff_sub_mem.1 hmk.symm)
  exact ⟨w, v, hw, by rw [hv]; exact (add_sub_cancel _ _).symm⟩

/-- The numbers killing the rows. -/
def rowExponent (i j : ℕ) : ℤ := if j ≤ i + 2 then (j.factorial : ℤ) else 1

theorem prod_rowExponent {n i : ℕ} (h : i + 2 ≤ n) :
    ∏ j ∈ Finset.Ico 0 (n + 1), rowExponent i j =
      ((∏ j ∈ Finset.range (i + 3), j.factorial : ℕ) : ℤ) := by
  rw [← Finset.range_eq_Ico, Nat.cast_prod,
    ← Finset.prod_range_mul_prod_Ico _ (by omega : i + 3 ≤ n + 1),
    show ∏ j ∈ Finset.Ico (i + 3) (n + 1), rowExponent i j = 1 from
      Finset.prod_eq_one fun j hj ↦ if_neg (by simp only [Finset.mem_Ico] at hj; omega), mul_one]
  exact Finset.prod_congr rfl fun j hj ↦ if_pos (by simp only [Finset.mem_range] at hj; omega)

theorem exists_total_eq_barChains {i : ℕ} (hi : i < m)
    (x : ∀ p j, (finsuppSimplicial (barSet m j)) _⦋p⦌)
    (hdeg : ∀ p j, p + j ≠ m + i + 2 → x p j = 0) (hx : (barChains m).total x = 0) :
    ∃ w, (∀ p j, p + j ≠ m + i + 3 → w p j = 0) ∧
      (barChains m).total w = ((∏ j ∈ Finset.range (i + 3), j.factorial : ℕ) : ℤ) • x := by
  obtain ⟨w, hwdeg, -, hw⟩ := (barChains m).exists_total_eq_smul (m + i + 2) 0 (rowExponent i)
    (fun p j hpj _ z hz₂ hz₁ ↦ by
      by_cases hj : j ≤ i + 2
      · rw [rowExponent, if_pos hj]
        refine exists_eq_d₁_add_d₂ (fun hp ↦ ?_) z hz₂ hz₁
        rcases j with _ | _ | j
        · omega
        · omega
        · subst hp
          nlinarith [Nat.zero_le (j * m)]
      · rw [rowExponent, if_neg hj]
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨v, hv⟩ := (DoubleChains.mem_range_d₂_ofSimplicial
          (fun j ↦ finsuppSimplicial (barSet m j)) _ (barBoundary_barBoundary m)).2
          (mem_range_of_lt (by omega : p < m)
            ((DoubleChains.mem_cycles₂_ofSimplicial _ _ _).1 hz₂))
        exact ⟨0, v, zero_mem _, by rw [map_zero, zero_add, one_smul]; exact hv.symm⟩)
    x hdeg (fun p q h ↦ absurd h (Nat.not_lt_zero q)) hx
  exact ⟨w, hwdeg, by rw [hw, prod_rowExponent (by omega)]⟩

/-- The contraction of the cochains onto their coboundaries. -/
def pointedContraction (m q j : ℕ) :
    (finsuppSimplicial (pointedSet m j)) _⦋q⦌ →+ (finsuppSimplicial (pointedSet m (j + 1))) _⦋q⦌ :=
  ActionBar.contraction (simplexCocycles.ofCochain m q) (fun w ↦ simplexCone m q w.1)
    (simplexCocycles.retraction m q) j

theorem mem_range_pointedBoundary (q j : ℕ)
    {z : (finsuppSimplicial (pointedSet m (j + 1))) _⦋q⦌}
    (hz : ((pointedBoundary m j).app (op ⦋q⦌)).hom z = 0) :
    z ∈ ((pointedBoundary m (j + 1)).app (op ⦋q⦌)).hom.range := by
  refine ⟨pointedContraction m q (j + 1) z, ?_⟩
  refine (ActionBar.boundary_contraction (simplexCocycles m q).subtype Subtype.val_injective
    (π := simplexCocycles.ofCochain m q) (s := fun w ↦ simplexCone m q w.1)
    (r := simplexCocycles.retraction m q) (fun c a ↦ ?_) (fun c ↦ rfl) z).trans ?_
  · show simplexCocycles.ofCochain m q (c + a.1) = _
    rw [map_add, simplexCocycles.ofCochain_eq_zero.2 a.2, add_zero]
  · exact sub_eq_self.2 ((congrArg _ hz).trans (map_zero _))

/-- The cycles of cochains with bar simplices whose bar simplices vanish bound among them. -/
theorem exists_eq_faceBoundary_of_forgetMap_eq_zero {q j : ℕ}
    {z : (finsuppSimplicial (pointedSet m j)) _⦋q⦌} (hz : z ∈ faceCycles _ q)
    (h₀ : ((forgetMap m j).app (op ⦋q⦌)).hom z = 0) :
    ∃ y, ((forgetMap m j).app (op ⦋q + 1⦌)).hom y = 0 ∧ faceBoundary _ q y = z := by
  let P := withZeroMap m j
  let R := forgetMap m j
  obtain ⟨y, hy⟩ := sub_mem_range_faceBoundary_of_interval (𝟙 _) (R ≫ P)
    (fun {n} t ↦ AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom
      (Prod.map (simplexScale m t) id)))
    (fun {m' n'} α t ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
      show mapDomain _ (mapDomain _ x) = mapDomain _ (mapDomain _ x)
      refine mapDomain_comp.symm.trans (Eq.trans ?_ mapDomain_comp)
      exact congrArg (mapDomain · x) (funext fun v ↦
        Prod.ext (simplexScale_natural α t v.1) rfl)))
    (fun n ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
      show x = mapDomain _ x
      rw [simplexScale_zero]
      exact mapDomain_id.symm))
    (fun n ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ by
      show mapDomain _ (mapDomain _ x) = mapDomain _ x
      rw [simplexScale_one]
      exact mapDomain_comp.symm)) hz
  replace hy : faceBoundary _ q y = z := by
    refine hy.trans ?_
    show z - (P.app _).hom ((R.app _).hom z) = z
    rw [h₀, map_zero, sub_zero]
  refine ⟨y - (P.app _).hom ((R.app _).hom y), ?_, ?_⟩
  · rw [map_sub, forgetMap_withZeroMap, sub_self]
  · rw [map_sub, faceBoundary_app, faceBoundary_app, hy, h₀, map_zero, sub_zero]

end CocycleBar

theorem finsuppSimplicial_faceBoundary_cocycleSet (m q : ℕ)
    (x : simplexCocycles m (q + 1) →₀ ℤ) :
    faceBoundary (finsuppSimplicial (CocycleBar.cocycleSet m)) q x = cocycleBoundary m q x := by
  refine (faceBoundary_apply _ _).trans ?_
  rw [cocycleBoundary, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  show (-1 : ℤ) ^ (i : ℕ) • mapDomain _ x = (-1 : ℤ) ^ (i : ℕ) • mapDomain _ x
  congr 2
  exact funext fun c ↦ simplexCocycles.pull_succAbove i c

open CocycleBar in
/-- In degree `N + i + 1` with `i + 1 < N` the homology of the chains on `N`-cocycles is killed by
a number depending on `i` alone. -/
theorem exists_nsmul_eq_cocycleBoundary (i : ℕ) :
    ∃ e, 0 < e ∧ ∀ N, i + 1 < N → ∀ z : simplexCocycles N (N + i + 1) →₀ ℤ,
      cocycleBoundary N (N + i) z = 0 → ∃ w, cocycleBoundary N (N + i + 1) w = e • z := by
  refine ⟨∏ j ∈ Finset.range (i + 3), j.factorial,
    Finset.prod_pos fun j _ ↦ j.factorial_pos, fun N hN z hz ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  suffices ∀ n, n = m + 1 + i → ∀ z : simplexCocycles (m + 1) (n + 1) →₀ ℤ,
      cocycleBoundary (m + 1) n z = 0 → ∃ w, cocycleBoundary (m + 1) (n + 1) w =
        (∏ j ∈ Finset.range (i + 3), j.factorial) • z from this _ rfl z hz
  clear z hz
  intro n hn z hz
  let ε := finsuppSimplicialMap (augment m)
  let b₀ : (finsuppSimplicial (pointedSet m 0)) _⦋n + 1⦌ :=
    mapDomain (fun w : simplexCocycles (m + 1) (n + 1) ↦
      (simplexCone m (n + 1) w.1, finZeroElim)) z
  have hε₀ : (ε.app (op ⦋n + 1⦌)).hom b₀ = z := by
    refine mapDomain_comp.symm.trans (Eq.trans ?_ mapDomain_id)
    exact congrArg (mapDomain · z) (funext fun w ↦
      Subtype.ext (simplexCoboundary_simplexCone w.2))
  -- lift to a cycle of the total complex
  let y := faceBoundary _ n b₀
  obtain ⟨v, hv⟩ : y ∈ ((pointedChains m).d₂ n 0).range := by
    refine (DoubleChains.mem_range_d₂_ofSimplicial _ _ _).2 ⟨pointedContraction m n 0 y, ?_⟩
    refine (ActionBar.boundary_contraction_zero (simplexCocycles m n).subtype
      (π := simplexCocycles.ofCochain m n) (s := fun w ↦ simplexCone m n w.1)
      (r := simplexCocycles.retraction m n) (fun c ↦ rfl) y).trans ?_
    exact sub_eq_self.2 ((congrArg (mapDomain _) (show mapDomain _ y = 0 from
      (faceBoundary_app ε b₀).symm.trans ((congrArg _ hε₀).trans
        ((finsuppSimplicial_faceBoundary_cocycleSet _ _ z).trans hz)))).trans mapDomain_zero)
  let B := pointedChains m
  let b₁ : ∀ q j, (finsuppSimplicial (pointedSet m j)) _⦋q⦌ :=
    Pi.single (n + 1) (Pi.single 0 b₀) - Pi.single n (Pi.single 1 v)
  have hb₁ : ∀ q j, q + j ≠ n + 1 → b₁ q j = 0 := fun q j h ↦ by
    by_cases h₁ : q = n + 1
    · subst h₁
      simp [b₁, show j ≠ 0 by omega]
    · by_cases h₂ : q = n
      · subst h₂
        simp [b₁, show j ≠ 1 by omega]
      · simp [b₁, h₁, h₂]
  have hlow : ∀ q, B.total b₁ q 0 = 0 := fun q ↦ by
    rw [DoubleChains.total_apply]
    by_cases hq : q = n
    · rw [hq, show b₁ (n + 1) 0 = b₀ by simp [b₁], show b₁ n 1 = -v by simp [b₁], map_neg, hv]
      exact add_neg_cancel _
    · rw [hb₁ (q + 1) 0 (by omega), hb₁ q 1 (by omega), map_zero, map_zero, add_zero]
  obtain ⟨u, hudeg, hulow, hu⟩ := B.exists_total_eq_smul n 1 (fun _ ↦ 1)
    (fun p j _ hj c hc _ ↦ by
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨v', hv'⟩ := (DoubleChains.mem_range_d₂_ofSimplicial
        (fun j ↦ finsuppSimplicial (pointedSet m j)) _ (pointedBoundary_pointedBoundary m)).2
        (mem_range_pointedBoundary p j ((DoubleChains.mem_cycles₂_ofSimplicial _ _ _).1 hc))
      exact ⟨0, v', zero_mem _, by rw [map_zero, zero_add, one_smul]; exact hv'.symm⟩)
    (B.total b₁)
    (fun q j h ↦ by
      rw [DoubleChains.total_apply, hb₁ (q + 1) j (by omega), hb₁ q (j + 1) (by omega), map_zero,
        map_zero, add_zero])
    (fun q j h ↦ by rw [Nat.lt_one_iff.1 h]; exact hlow q)
    (DoubleChains.total_total B b₁)
  rw [Finset.prod_const_one, one_smul] at hu
  -- its bar simplices bound up to the exponent
  let b := b₁ - u
  have hb : B.total b = 0 := by rw [map_sub, hu, sub_self]
  let E : ℤ := ((∏ j ∈ Finset.range (i + 3), j.factorial : ℕ) : ℤ)
  let R : (∀ q j, (finsuppSimplicial (pointedSet m j)) _⦋q⦌) →
      ∀ q j, (finsuppSimplicial (barSet m j)) _⦋q⦌ :=
    fun x q j ↦ ((forgetMap m j).app (op ⦋q⦌)).hom (x q j)
  have hR : ∀ x, (barChains m).total (R x) = R (B.total x) :=
    DoubleChains.total_ofSimplicial_map _ _ _ _ (forgetMap m) (barBoundary_forgetMap m)
  obtain ⟨w', hw'deg, hw'⟩ := exists_total_eq_barChains (i := i) (by omega) (R b)
    (fun q j h ↦ by
      show ((forgetMap m j).app _).hom (b₁ q j - u q j) = 0
      rw [hb₁ q j (by omega), hudeg q j (by omega), sub_zero, map_zero])
    (by rw [hR, hb]; funext q j; exact map_zero _)
  -- and so does the cycle
  let lift : ∀ q j, (finsuppSimplicial (pointedSet m j)) _⦋q⦌ :=
    fun q j ↦ ((withZeroMap m j).app (op ⦋q⦌)).hom (w' q j)
  have hlift : R lift = w' := funext fun q ↦ funext fun j ↦ forgetMap_withZeroMap m q j _
  let r := E • b - B.total lift
  have hr : ∀ q j, ((forgetMap m j).app (op ⦋q⦌)).hom (r q j) = 0 := fun q j ↦ by
    show ((forgetMap m j).app _).hom (E • b q j - B.total lift q j) = 0
    rw [map_sub, map_zsmul, sub_eq_zero]
    exact (congrFun (congrFun (hw'.symm.trans ((congrArg _ hlift.symm).trans (hR lift))) q) j)
  let K := fun (j q : ℕ) ↦ ((forgetMap m j).app (op ⦋q⦌)).hom.ker
  obtain ⟨u', -, -, hu'⟩ :=
    (B.flip.restrict K
      (fun j q x hx ↦ by
        show ((forgetMap m j).app _).hom ((-1 : ℤ) ^ q • _) = 0
        rw [map_zsmul, ← barBoundary_forgetMap, show ((forgetMap m (j + 1)).app _).hom x = 0
          from hx, map_zero, smul_zero])
      (fun j q x hx ↦ by
        show ((forgetMap m j).app _).hom (faceBoundary _ q x) = 0
        rw [← faceBoundary_app, show ((forgetMap m j).app _).hom x = 0 from hx, map_zero])
      ).exists_total_eq_smul (n + 1) 0 (fun _ ↦ 1)
      (fun j q _ _ c hc _ ↦ by
        obtain ⟨y', hy', hy''⟩ := exists_eq_faceBoundary_of_forgetMap_eq_zero (z := c.1)
          (by
            cases q with
            | zero => trivial
            | succ q => exact congrArg Subtype.val hc) c.2
        refine ⟨0, ⟨y', hy'⟩, zero_mem _, ?_⟩
        rw [map_zero, zero_add, one_smul]
        exact Subtype.ext hy''.symm)
      (fun j q ↦ ⟨r q j, hr q j⟩)
      (fun j q h ↦ by
        refine Subtype.ext ?_
        show E • (b₁ q j - u q j) - B.total lift q j = 0
        simp only [DoubleChains.total_apply, lift]
        rw [hb₁ q j (by omega), hudeg q j (by omega), hw'deg (q + 1) j (by omega),
          hw'deg q (j + 1) (by omega)]
        simp)
      (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))
      (by
        funext j q
        refine Subtype.ext ?_
        show B.flip.total (fun j q ↦ r q j) j q = 0
        rw [DoubleChains.flip_total, map_sub, map_zsmul, hb, smul_zero, DoubleChains.total_total,
          sub_zero]
        rfl)
  rw [Finset.prod_const_one, one_smul] at hu'
  let U : ∀ q j, (finsuppSimplicial (pointedSet m j)) _⦋q⦌ := lift + fun q j ↦ (u' j q).1
  have hU : B.total U = E • b := by
    rw [map_add, show B.total (fun q j ↦ (u' j q).1) = r from funext fun q ↦ funext fun j ↦
      (B.flip_total (fun q j ↦ (u' j q).1) j q).symm.trans
        (congrArg Subtype.val (congrFun (congrFun hu' j) q))]
    exact add_sub_cancel _ _
  refine ⟨(ε.app (op ⦋n + 2⦌)).hom (U (n + 2) 0), ?_⟩
  refine (finsuppSimplicial_faceBoundary_cocycleSet _ _ _).symm.trans ?_
  rw [faceBoundary_app]
  have h := congrArg (ε.app (op ⦋n + 1⦌)).hom (congrFun (congrFun hU (n + 1)) 0)
  rw [DoubleChains.total_apply, map_add] at h
  have hεd : (ε.app (op ⦋n + 1⦌)).hom ((pointedChains m).d₂ (n + 1) 0 (U (n + 1) 1)) = 0 := by
    show (ε.app _).hom ((-1 : ℤ) ^ (n + 1) • _) = 0
    rw [map_zsmul]
    refine smul_eq_zero_of_right _ ?_
    refine DFunLike.congr_fun (f := (Finsupp.mapDomain.addMonoidHom fun v ↦
      simplexCocycles.ofCochain m (n + 1) v.1).comp
        (ActionBar.boundary (simplexCocycles m (n + 1)).subtype 0)) (g := 0)
      (LatticeBar.chains_ext fun v ↦ ?_) _
    simp [ActionBar.boundary_single, Fin.sum_univ_succ, mapDomain_add, -single_neg, ← single_add,
      simplexCocycles.ofCochain_eq_zero.2 (v.2 0).2]
  rw [hεd, add_zero] at h
  refine h.trans ?_
  show (ε.app _).hom (E • (b₁ (n + 1) 0 - u (n + 1) 0)) = _
  rw [hulow (n + 1) 0 Nat.one_pos, sub_zero, map_zsmul, show b₁ (n + 1) 0 = b₀ by simp [b₁], hε₀]
  exact natCast_zsmul _ _

end Canon
