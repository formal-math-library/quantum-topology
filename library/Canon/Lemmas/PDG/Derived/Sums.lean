import Canon.Lemmas.PDG.Derived.ModCategory
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Direct sums of p-DG modules

The direct sum of a family of p-DG modules (`PDG.Mod.sum`) is a coproduct in the homotopy category
(`PDG.isColimitSumCofan`), and a sum of quasi-isomorphisms is a quasi-isomorphism
(`PDG.isQuasiIso_sumMap`).
-/

noncomputable section

open CategoryTheory Limits DirectSum

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : Alg k p δ} {ι : Type u}
  (Y : ι → Mod A)

open scoped Classical

namespace Mod

/-- The differential of a direct sum. -/
def sumD : (⨁ i, (Y i).carrier) →ₗ[k] ⨁ i, (Y i).carrier :=
  DirectSum.lmap fun i => (Y i).d

/-- The differential of a direct sum on one summand. -/
theorem sumD_pow_lof (n : ℕ) (i : ι) (m : (Y i).carrier) :
    (sumD Y ^ n) (lof k ι _ i m) = lof k ι (fun i => (Y i).carrier) i (((Y i).d ^ n) m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
    simp [sumD]

/-- The pieces of a direct sum: the vectors all of whose components have that degree. -/
def sumGrading (e : ℤ) : Submodule k (⨁ i, (Y i).carrier) :=
  ⨅ i, ((Y i).grading e).comap (component k ι (fun i => (Y i).carrier) i)

/-- Membership in a piece of a direct sum. -/
theorem mem_sumGrading {e : ℤ} {x : ⨁ i, (Y i).carrier} :
    x ∈ sumGrading Y e ↔ ∀ i, x i ∈ (Y i).grading e := by
  simp [sumGrading]
  rfl

/-- A homogeneous vector of a summand is homogeneous in the sum. -/
theorem lof_mem_sumGrading {e : ℤ} {i : ι} {m : (Y i).carrier} (hm : m ∈ (Y i).grading e) :
    lof k ι (fun i => (Y i).carrier) i m ∈ sumGrading Y e := by
  rw [mem_sumGrading]
  intro j
  rcases eq_or_ne i j with rfl | h
  · simpa [lof_eq_of] using hm
  · rw [lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h.symm]
    exact zero_mem _

/-- The direct sum of p-DG modules. -/
abbrev sum : Mod A where
  carrier := ⨁ i, (Y i).carrier
  grading := sumGrading Y
  d := sumD Y
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (fun e => Submodule.disjoint_def.2 fun x hx hx' => DFinsupp.ext fun i => ?_)
      (Submodule.eq_top_iff'.2 fun x => ?_)
    · have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
        (Y i).isInternal
      refine Submodule.disjoint_def.1 (h.1 e) _ ((mem_sumGrading Y).1 hx i) ?_
      have hle : (⨆ (j) (_ : j ≠ e), sumGrading Y j) ≤
          (⨆ (j) (_ : j ≠ e), (Y i).grading j).comap (component k ι (fun i => (Y i).carrier) i) :=
        iSup₂_le fun j hj y hy =>
          le_iSup₂ (f := fun j (_ : j ≠ e) => (Y i).grading j) j hj ((mem_sumGrading Y).1 hy i)
      exact hle hx'
    · induction x using DirectSum.induction_on with
      | zero => exact zero_mem _
      | add a b ha hb => exact add_mem ha hb
      | of i m =>
        have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
          (Y i).isInternal
        refine Submodule.iSup_induction _
          (motive := fun m => lof k ι (fun i => (Y i).carrier) i m ∈ ⨆ e, sumGrading Y e)
          (h.2 ▸ Submodule.mem_top : m ∈ ⨆ e, (Y i).grading e)
          (fun e m hm => Submodule.mem_iSup_of_mem e (lof_mem_sumGrading Y hm))
          (by simp only [map_zero, zero_mem]) fun a b ha hb => by
            rw [map_add]; exact add_mem ha hb
  smul_mem i j a x ha hx := (mem_sumGrading Y).2 fun l => by
    rw [DirectSum.smul_apply]
    exact (Y l).smul_mem ha ((mem_sumGrading Y).1 hx l)
  map_mem i x hx := (mem_sumGrading Y).2 fun l => by
    simpa [sumD] using (Y l).map_mem i _ ((mem_sumGrading Y).1 hx l)
  leibniz a x := DFinsupp.ext fun l => by
    simp only [sumD, DirectSum.lmap_apply, DirectSum.smul_apply, DirectSum.add_apply]
    exact (Y l).leibniz a (x l)
  pow_eq_zero := DirectSum.linearMap_ext k fun i => LinearMap.ext fun m => by
    simp [sumD_pow_lof, (Y i).pow_eq_zero]

/-- The inclusion of a summand. -/
def sumι (i : ι) : Y i ⟶ sum Y where
  toLinearMap := lof A.carrier ι (fun i => (Y i).carrier) i
  map_mem _ _ hm := lof_mem_sumGrading Y hm
  map_d m := (sumD_pow_lof Y 1 i m).symm

variable {Y}

/-- The morphism out of a sum with given restrictions to the summands. -/
def sumDesc {Z : Mod A} (f : ∀ i, Y i ⟶ Z) : sum Y ⟶ Z where
  toLinearMap := DirectSum.toModule A.carrier ι Z.carrier fun i => (f i).toLinearMap
  map_mem e x hx := by
    rw [← DirectSum.sum_support_of x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← DirectSum.lof_eq_of A.carrier]
    simpa using (f i).map_mem e _ ((mem_sumGrading Y).1 hx i)
  map_d x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of i m =>
      change toModule A.carrier ι Z.carrier _ (sumD Y (lof A.carrier ι _ i m)) = _
      have h : sumD Y (lof A.carrier ι (fun i => (Y i).carrier) i m) =
          lof A.carrier ι (fun i => (Y i).carrier) i ((Y i).d m) := sumD_pow_lof Y 1 i m
      rw [h]
      simp only [← lof_eq_of A.carrier, toModule_lof, (f i).map_d]

/-- The restriction to a summand. -/
@[simp]
theorem sumι_desc {Z : Mod A} (f : ∀ i, Y i ⟶ Z) (i : ι) : sumι Y i ≫ sumDesc f = f i := by
  ext m
  exact toModule_lof A.carrier (φ := fun i => (f i).toLinearMap) i m

end Mod

variable {Y}

/-- A map out of a sum is null-homotopic if its restrictions to the summands are. -/
theorem IsNullHomotopic.sum {Z : Mod A} {R : Type u} [Ring R] [∀ i, Module R (Y i).carrier]
    [Module R Z.carrier] (f : (⨁ i, (Y i).carrier) →+ Z.carrier)
    (hf : ∀ i, IsNullHomotopic R (M := Y i) (N := Z) fun m => f (of _ i m)) :
    @IsNullHomotopic k _ p δ A R _ (Mod.sum Y) Z
      (inferInstanceAs (_root_.Module R (⨁ i, (Y i).carrier))) _ f := by
  choose h hh hf using hf
  refine ⟨DirectSum.toModule R ι Z.carrier h, fun e x hx => ?_, fun x => ?_⟩
  · rw [← DirectSum.sum_support_of x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← DirectSum.lof_eq_of R]
    simpa using hh i e _ ((Mod.mem_sumGrading Y).1 hx i)
  · induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
    | of i m =>
      refine (hf i m).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      change h i _ = toModule R ι Z.carrier h ((Mod.sumD Y ^ _) (lof k ι _ i m))
      rw [Mod.sumD_pow_lof, lof_eq_of, ← lof_eq_of R, toModule_lof]

variable (Y)

/-- The direct sum as a cofan in the homotopy category. -/
def sumCofan : Cofan fun i => (toHomotopy A).obj (Y i) :=
  Cofan.mk ((toHomotopy A).obj (Mod.sum Y))
    fun i => (toHomotopy A).map (Mod.sumι Y i)

/-- The direct sum is a coproduct in the homotopy category. -/
def isColimitSumCofan : IsColimit (sumCofan Y) :=
  Cofan.IsColimit.mk _
    (fun c => (toHomotopy A).map (Mod.sumDesc fun i =>
      ((toHomotopy A).map_surjective (c.inj i)).choose))
    (fun c i => by
      exact ((toHomotopy A).map_comp _ _).symm.trans
        ((congrArg (toHomotopy A).map (Mod.sumι_desc _ i)).trans
          ((toHomotopy A).map_surjective (c.inj i)).choose_spec))
    fun c m hm => by
      obtain ⟨g, rfl⟩ := (toHomotopy A).map_surjective m
      refine (functor_map_eq_iff g _).2 ?_
      set d := fun i => ((toHomotopy A).map_surjective (c.inj i)).choose
      refine IsNullHomotopic.sum (R := A.carrier)
        (Z := c.pt.as)
        (g.toLinearMap.toAddMonoidHom - (Mod.sumDesc d).toLinearMap.toAddMonoidHom) fun i => ?_
      have h := ((toHomotopy A).map_comp (Mod.sumι Y i) g).trans
        ((hm i).trans ((toHomotopy A).map_surjective (c.inj i)).choose_spec.symm)
      refine ((functor_map_eq_iff _ _).1 h).congr fun m => ?_
      change _ = g.toLinearMap (lof A.carrier ι _ i m) -
        (Mod.sumι Y i ≫ Mod.sumDesc d).toLinearMap m
      rw [Mod.sumι_desc]
      rfl

instance : HasCoproducts.{u} (HomotopyCategory A) :=
  hasCoproducts_of_colimit_cofans (fun Z => sumCofan fun i => (Z i).as)
    fun Z => isColimitSumCofan fun i => (Z i).as

variable {Y} {Y' : ι → Mod A}

/-- The sum of a family of morphisms. -/
def Mod.sumMap (f : ∀ i, Y i ⟶ Y' i) : Mod.sum Y ⟶ Mod.sum Y' :=
  Mod.sumDesc fun i => f i ≫ Mod.sumι Y' i

/-- A sum of quasi-isomorphisms is a quasi-isomorphism. -/
theorem isQuasiIso_sumMap (f : ∀ i, Y i ⟶ Y' i) (hf : ∀ i, IsQuasiIso (f i)) :
    IsQuasiIso (Mod.sumMap f) := by
  choose g hg hgd hgf hfg using hf
  have hι (Y : ι → Mod A) (i : ι) (m : (Y i).carrier) :
      (Mod.sumι Y i).toLinearMap m = lof k ι (fun i => (Y i).carrier) i m := by
    simp [Mod.sumι, lof_eq_of]
  have hf' (i : ι) (m : (Y i).carrier) : (Mod.sumMap f).toLinearMap (of _ i m) =
      lof k ι (fun i => (Y' i).carrier) i ((f i).toLinearMap m) := by
    rw [← lof_eq_of A.carrier, ← hι]
    exact DirectSum.toModule_lof A.carrier
      (φ := fun i => (f i ≫ Mod.sumι Y' i).toLinearMap) i m
  refine ⟨DirectSum.lmap g, fun e x hx => (Mod.mem_sumGrading Y).2 fun i => by
    simpa using hg i e _ ((Mod.mem_sumGrading Y').1 hx i), fun x => ?_, ?_, ?_⟩
  · refine DFinsupp.ext fun i => ?_
    simp [Mod.sumD, hgd]
  · refine (IsNullHomotopic.sum (R := k) (Z := Mod.sum Y)
      ((DirectSum.lmap g).toAddMonoidHom.comp (Mod.sumMap f).toLinearMap.toAddMonoidHom -
        AddMonoidHom.id _) fun i => ?_)
    refine ((hgf i).comp_left (R := k) (lof k ι (fun i => (Y i).carrier) i)
      (fun _ _ h => Mod.lof_mem_sumGrading Y h) fun m => (Mod.sumD_pow_lof Y 1 i m).symm).congr
        fun m => ?_
    change lof k ι (fun i => (Y i).carrier) i (g i ((f i).toLinearMap m) - m) =
      DirectSum.lmap g ((Mod.sumMap f).toLinearMap (of (fun i => (Y i).carrier) i m)) - of _ i m
    rw [hf', DirectSum.lmap_lof, map_sub]
    rfl
  · refine (IsNullHomotopic.sum (R := k) (Z := Mod.sum Y')
      ((Mod.sumMap f).toLinearMap.toAddMonoidHom.comp (DirectSum.lmap g).toAddMonoidHom -
        AddMonoidHom.id _) fun i => ?_)
    refine ((hfg i).comp_left (R := k) (lof k ι (fun i => (Y' i).carrier) i)
      (fun _ _ h => Mod.lof_mem_sumGrading Y' h) fun m => (Mod.sumD_pow_lof Y' 1 i m).symm).congr
        fun m => ?_
    change lof k ι (fun i => (Y' i).carrier) i ((f i).toLinearMap (g i m) - m) =
      (Mod.sumMap f).toLinearMap (DirectSum.lmap g (of (fun i => (Y' i).carrier) i m)) - of _ i m
    rw [← lof_eq_of k, DirectSum.lmap_lof,
      show lof k ι (fun i => (Y i).carrier) i (g i m) = of (fun i => (Y i).carrier) i (g i m)
        from rfl, hf', map_sub]

end PDG
