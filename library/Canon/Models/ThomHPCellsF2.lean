import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Topology.Category.TopCat.Basic

noncomputable section

namespace Quaternion.ThomHPCellsF2

open CategoryTheory Limits Pretriangulated ZeroObject

/-- The homotopy category `K(𝔽₂)` of cochain complexes of `𝔽₂`-vector spaces. -/
abbrev KF2 : Type 1 := HomotopyCategory (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ)

/-- Mod-2 homology `H_k X = H^{-k}(X)` on `K(𝔽₂)`, as abelian groups. -/
abbrev homologyF2 (k : ℤ) : KF2 ⥤ AddCommGrpCat.{0} :=
  HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ) (-k) ⋙
    forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat

/-- The cochain complex with components `M i` and zero differential. -/
def zeroDiff (M : ℤ → ModuleCat.{0} (ZMod 2)) : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ where
  X := M
  d _ _ := 0

/-- The differential of `zeroDiff M` is zero. -/
@[simp] theorem zeroDiff_d (M : ℤ → ModuleCat.{0} (ZMod 2)) (i j : ℤ) : (zeroDiff M).d i j = 0 :=
  rfl

/-- Degree-0 `𝔽₂`-chains on the points of a space, as a cochain complex concentrated in degree 0. -/
def pointChainsCx : TopCat.{0} ⥤ CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ where
  obj Y := zeroDiff fun i => ModuleCat.of (ZMod 2) (PLift (i = 0) → (Y →₀ ZMod 2))
  map f :=
    { f := fun i => ModuleCat.ofHom
        (LinearMap.compLeft (Finsupp.lmapDomain (ZMod 2) (ZMod 2) f.hom) _)
      comm' := by intros; simp [zeroDiff] }
  map_id Y := by
    ext i x : 3
    simp only [TopCat.hom_id, ContinuousMap.coe_id, Finsupp.lmapDomain_id]
    rfl
  map_comp f g := by
    ext i x : 3
    funext j
    simp only [TopCat.hom_comp, ContinuousMap.coe_comp]
    exact Finsupp.mapDomain_comp

/-- `Σ^∞_+` with `𝔽₂` coefficients on `K(𝔽₂)`, on points: `Σ^∞_+(pt) = 𝔽₂` in degree 0. -/
def pointChainsF2 : TopCat.{0} ⥤ KF2 :=
  pointChainsCx ⋙ HomotopyCategory.quotient _ _

/-- Identity on common cells, zero elsewhere: `𝔽₂^p → 𝔽₂^q` for propositions `p`, `q`. -/
def cellLin (p q : Prop) [Decidable p] :
    (PLift p → ZMod 2) →ₗ[ZMod 2] (PLift q → ZMod 2) where
  toFun f _ := if h : p then f ⟨h⟩ else 0
  map_add' f g := by funext x; by_cases h : p <;> simp [h]
  map_smul' c f := by funext x; by_cases h : p <;> simp [h]

/-- The value of `cellLin p q f`. -/
theorem cellLin_apply (p q : Prop) [Decidable p] (f : PLift p → ZMod 2) (x : PLift q) :
    cellLin p q f x = if h : p then f ⟨h⟩ else 0 := rfl

/-- `cellLin p p` is the identity. -/
theorem cellLin_self (p : Prop) [Decidable p] : cellLin p p = LinearMap.id := by
  refine LinearMap.ext fun f => funext fun x => ?_
  simp [cellLin_apply, x.down]

/-- Two cell maps compose to one when the middle cell is present whenever both ends are. -/
theorem cellLin_comp {p q r : Prop} [Decidable p] [Decidable q] (h : p → r → q) :
    cellLin q r ∘ₗ cellLin p q = cellLin p r := by
  refine LinearMap.ext fun f => funext fun x => ?_
  by_cases hp : p
  · simp [cellLin_apply, hp, h hp x.down]
  · simp [cellLin_apply, hp]

/-- A cell map between disjoint cells is zero. -/
theorem cellLin_eq_zero {p q : Prop} [Decidable p] (h : p → ¬ q) : cellLin p q = 0 := by
  refine LinearMap.ext fun f => funext fun x => ?_
  have hp : ¬ p := fun hp => h hp x.down
  simp [cellLin_apply, hp]

/-- A cell `p` covered by two disjoint cells `q`, `r`: the two round trips sum to the identity. -/
theorem cellLin_split {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p → (q ∨ r)) (hqr : ¬ (q ∧ r)) :
    cellLin q p ∘ₗ cellLin p q + cellLin r p ∘ₗ cellLin p r = LinearMap.id := by
  refine LinearMap.ext fun f => funext fun x => ?_
  have hp := x.down
  rcases h hp with h1 | h1
  · have h2 : ¬ r := fun h2 => hqr ⟨h1, h2⟩
    simp [cellLin_apply, h1, h2, hp]
  · have h2 : ¬ q := fun h2 => hqr ⟨h2, h1⟩
    simp [cellLin_apply, h1, h2, hp]

/-- The complex with one `𝔽₂` in each degree `i` with `P i`, zero differential. -/
abbrev cellCx (P : ℤ → Prop) : CochainComplex (ModuleCat.{0} (ZMod 2)) ℤ :=
  zeroDiff fun i => ModuleCat.of (ZMod 2) (PLift (P i) → ZMod 2)

/-- The differential of `cellCx P` is zero. -/
theorem cellCx_d (P : ℤ → Prop) (i j : ℤ) : (cellCx P).d i j = 0 := rfl

/-- The chain map `cellCx P → cellCx Q`: identity on common cells, zero elsewhere. -/
def cellMap (P Q : ℤ → Prop) [DecidablePred P] : cellCx P ⟶ cellCx Q where
  f i := ModuleCat.ofHom (cellLin (P i) (Q i))
  comm' := by intros; exact comp_zero.trans zero_comp.symm

/-- The components of `cellMap P Q`. -/
theorem cellMap_f (P Q : ℤ → Prop) [DecidablePred P] (i : ℤ) :
    (cellMap P Q).f i = ModuleCat.ofHom (cellLin (P i) (Q i)) := rfl

/-- `cellMap P P` is the identity. -/
theorem cellMap_self (P : ℤ → Prop) [DecidablePred P] : cellMap P P = 𝟙 _ := by
  ext i : 2
  exact cellLin_self _

/-- Composition of cell maps through a middle set of cells containing the common ones. -/
theorem cellMap_comp {P Q R : ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → R i → Q i) : cellMap P Q ≫ cellMap Q R = cellMap P R := by
  ext i : 2
  exact cellLin_comp (h i)

/-- A cell map between disjoint sets of cells is zero. -/
theorem cellMap_eq_zero {P Q : ℤ → Prop} [DecidablePred P] (h : ∀ i, P i → ¬ Q i) :
    cellMap P Q = 0 := by
  ext i : 2
  exact cellLin_eq_zero (h i)

/-- Cells `P` covered by disjoint `Q` and `R`: the two round trips sum to the identity. -/
theorem cellMap_split {P Q R : ℤ → Prop} [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ i, P i → (Q i ∨ R i)) (hqr : ∀ i, ¬ (Q i ∧ R i)) :
    cellMap P Q ≫ cellMap Q P + cellMap P R ≫ cellMap R P = 𝟙 _ := by
  ext i : 2
  exact cellLin_split (h i) (hqr i)

/-- `cellCx P` in `K(𝔽₂)`. -/
abbrev cellD (P : ℤ → Prop) : KF2 := (HomotopyCategory.quotient _ _).obj (cellCx P)

/-- `cellMap P Q` in `K(𝔽₂)`. -/
abbrev qmap (P Q : ℤ → Prop) [DecidablePred P] : cellD P ⟶ cellD Q :=
  (HomotopyCategory.quotient _ _).map (cellMap P Q)

/-- `qmap P P` is the identity. -/
theorem qmap_self (P : ℤ → Prop) [DecidablePred P] : qmap P P = 𝟙 _ := by
  dsimp only [qmap]
  rw [cellMap_self, CategoryTheory.Functor.map_id]

/-- Composition of cell maps in `K(𝔽₂)`. -/
@[reassoc]
theorem qmap_comp {P Q R : ℤ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → R i → Q i) : qmap P Q ≫ qmap Q R = qmap P R := by
  dsimp only [qmap]
  rw [← CategoryTheory.Functor.map_comp, cellMap_comp h]

/-- A cell map between disjoint sets of cells is zero in `K(𝔽₂)`. -/
theorem qmap_eq_zero {P Q : ℤ → Prop} [DecidablePred P] (h : ∀ i, P i → ¬ Q i) :
    qmap P Q = 0 := by
  dsimp only [qmap]
  rw [cellMap_eq_zero h, CategoryTheory.Functor.map_zero]

/-- For the zero-differential `cellCx P`: `X_i ≅ H^i`. -/
def cellHomologyIso (P : ℤ → Prop) (i : ℤ) : (cellCx P).X i ≅ (cellCx P).homology i :=
  ((cellCx P).iCyclesIso i (i + 1) (CochainComplex.next ℤ i) (cellCx_d P _ _)).symm ≪≫
    (cellCx P).isoHomologyπ (i - 1) i (CochainComplex.prev ℤ i) (cellCx_d P _ _)

/-- `X_i ≅ H^i` is natural in cell maps. -/
theorem cellHomologyIso_naturality (P Q : ℤ → Prop) [DecidablePred P] (i : ℤ) :
    (cellHomologyIso P i).hom ≫ HomologicalComplex.homologyMap (cellMap P Q) i =
      (cellMap P Q).f i ≫ (cellHomologyIso Q i).hom := by
  have key : ((cellCx P).iCyclesIso i (i + 1) (CochainComplex.next ℤ i) (cellCx_d P _ _)).inv ≫
      HomologicalComplex.cyclesMap (cellMap P Q) i = (cellMap P Q).f i ≫
        ((cellCx Q).iCyclesIso i (i + 1) (CochainComplex.next ℤ i) (cellCx_d Q _ _)).inv := by
    rw [← cancel_mono ((cellCx Q).iCycles i)]
    simp
  simp only [cellHomologyIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.isoHomologyπ_hom,
    Category.assoc, HomologicalComplex.homologyπ_naturality]
  rw [reassoc_of% key]

/-- `H_k(cellD P) ≅ 𝔽₂^{P(-k)}` as abelian groups. -/
def cellHomologyF2 (P : ℤ → Prop) (k : ℤ) :
    (homologyF2 k).obj (cellD P) ≅
      (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).obj ((cellCx P).X (-k)) :=
  (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).mapIso
    ((HomotopyCategory.homologyFunctorFactors _ _ (-k)).app (cellCx P) ≪≫
      (cellHomologyIso P (-k)).symm)

/-- `H_k(cellD P) ≅ 𝔽₂^{P(-k)}` is natural in cell maps. -/
theorem cellHomologyF2_naturality (P Q : ℤ → Prop) [DecidablePred P] (k : ℤ) :
    (homologyF2 k).map (qmap P Q) ≫ (cellHomologyF2 Q k).hom =
      (cellHomologyF2 P k).hom ≫
        (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).map ((cellMap P Q).f (-k)) := by
  have h1 := (HomotopyCategory.homologyFunctorFactors (ModuleCat.{0} (ZMod 2))
    (ComplexShape.up ℤ) (-k)).hom.naturality (cellMap P Q)
  have h2 : HomologicalComplex.homologyMap (cellMap P Q) (-k) ≫ (cellHomologyIso Q (-k)).inv =
      (cellHomologyIso P (-k)).inv ≫ (cellMap P Q).f (-k) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, cellHomologyIso_naturality]
  simp only [Functor.comp_obj, Functor.comp_map, HomologicalComplex.homologyFunctor_map] at h1
  have key : (HomotopyCategory.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℤ)
      (-k)).map (qmap P Q) ≫ ((HomotopyCategory.homologyFunctorFactors _ _ (-k)).app (cellCx Q) ≪≫
        (cellHomologyIso Q (-k)).symm).hom =
      ((HomotopyCategory.homologyFunctorFactors _ _ (-k)).app (cellCx P) ≪≫
        (cellHomologyIso P (-k)).symm).hom ≫ (cellMap P Q).f (-k) := by
    exact (Category.assoc _ _ _).symm.trans ((h1 =≫ (cellHomologyIso Q (-k)).inv).trans
      ((Category.assoc _ _ _).trans ((_ ≫= h2).trans (Category.assoc _ _ _).symm)))
  change (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).map _ ≫
    (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat).map _ = _
  rw [← CategoryTheory.Functor.map_comp, key, CategoryTheory.Functor.map_comp]
  rfl

/-- A cell map that keeps the cell in degree `-k` (or its absence) is bijective on `H_k`. -/
theorem homologyF2_qmap_bijective (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] (k : ℤ)
    (h : P (-k) ↔ Q (-k)) : Function.Bijective ((homologyF2 k).map (qmap P Q)).hom := by
  have hiso : IsIso ((cellMap P Q).f (-k)) :=
    ⟨(cellMap Q P).f (-k),
      ModuleCat.hom_ext ((cellLin_comp fun hp _ => h.1 hp).trans (cellLin_self _)),
      ModuleCat.hom_ext ((cellLin_comp fun hq _ => h.2 hq).trans (cellLin_self _))⟩
  have : IsIso ((homologyF2 k).map (qmap P Q)) := by
    have e := cellHomologyF2_naturality P Q k
    rw [← Iso.eq_comp_inv] at e
    rw [e]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

/-- `H_k(cellD P) ≃+ 𝔽₂` when `P(-k)`. -/
def cellHomologyEquiv (P : ℤ → Prop) (k : ℤ) (h : P (-k)) :
    (homologyF2 k).obj (cellD P) ≃+ ZMod 2 :=
  letI : Unique (PLift (P (-k))) := { default := ⟨h⟩, uniq := fun _ => rfl }
  (cellHomologyF2 P k).addCommGroupIsoToAddEquiv.trans
    (LinearEquiv.funUnique (PLift (P (-k))) (ZMod 2) (ZMod 2)).toAddEquiv

/-- `H_k(cellD P) = 0` when there is no cell in degree `-k`. -/
theorem cellHomology_subsingleton (P : ℤ → Prop) (k : ℤ) (h : ¬ P (-k)) :
    Subsingleton ((homologyF2 k).obj (cellD P)) := by
  have : Subsingleton (PLift (P (-k)) → ZMod 2) := ⟨fun _ _ => funext fun x => absurd x.down h⟩
  exact Equiv.subsingleton (β := PLift (P (-k)) → ZMod 2)
    (cellHomologyF2 P k).addCommGroupIsoToAddEquiv.toEquiv

/-- The cells of `Thom(HP^∞, V)`: cochain degrees `-(4n + 3)`, `n ≥ 0`. -/
def thomCells (i : ℤ) : Prop := i ≤ -3 ∧ (i + 3) % 4 = 0

/-- Membership in `thomCells` is decidable. -/
scoped instance decThomCells : DecidablePred thomCells :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The cells of the skeleton `X^{4n+3}`: degrees `-(4m + 3)`, `m ≤ n`. -/
def skelCells (n : ℕ) (i : ℤ) : Prop := -(4 * (n : ℤ) + 3) ≤ i ∧ thomCells i

/-- Membership in `skelCells n` is decidable. -/
scoped instance decSkelCells (n : ℕ) : DecidablePred (skelCells n) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The single cell in degree `-m` (the `m`-sphere). -/
def sphereCell (m : ℤ) (i : ℤ) : Prop := i + m = 0

/-- Membership in `sphereCell m` is decidable. -/
scoped instance decSphereCell (m : ℤ) : DecidablePred (sphereCell m) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

/-- `Thom(HP^∞, V)` on mod-2 chains: one `𝔽₂` in each degree `-(4n + 3)`. -/
abbrev thomHPF2 : KF2 := cellD thomCells

/-- The sphere cell `cellD (sphereCell m) ≅ Σ^m Σ^∞_+(pt)`. -/
def sphereCellIso (m : ℤ) : cellD (sphereCell m) ≅ (pointChainsF2.obj (TopCat.of PUnit))⟦m⟧ :=
  (HomotopyCategory.quotient _ _).mapIso
    (HomologicalComplex.Hom.isoOfComponents
      (C₂ := (pointChainsCx.obj (TopCat.of PUnit))⟦m⟧)
      (fun i => LinearEquiv.toModuleIso (LinearEquiv.piCongrRight fun _ =>
        (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) PUnit.unit).symm))
      (by intros; simp [pointChainsCx])) ≪≫
    ((HomotopyCategory.quotient _ _).commShiftIso m).app _

/-- The cells of `X^{4n+7}` are those of `X^{4n+3}` and the cell `e^{4n+7}`. -/
theorem skel_split (n : ℕ) (i : ℤ) :
    skelCells (n + 1) i ↔ skelCells n i ∨ sphereCell (4 * n + 7) i := by
  simp only [skelCells, thomCells, sphereCell]; push_cast; omega

/-- A cell of `X^{4n+3}` is a cell of `X^{4n+7}`. -/
theorem skel_le (n : ℕ) (i : ℤ) (h : skelCells n i) : skelCells (n + 1) i :=
  (skel_split n i).2 (Or.inl h)

/-- The cell `e^{4n+7}` is a cell of `X^{4n+7}`. -/
theorem sphere_le (n : ℕ) (i : ℤ) (h : sphereCell (4 * n + 7) i) : skelCells (n + 1) i :=
  (skel_split n i).2 (Or.inr h)

/-- The cell `e^{4n+7}` is not a cell of `X^{4n+3}`. -/
theorem skel_sphere_disjoint (n : ℕ) (i : ℤ) (h : skelCells n i) :
    ¬ sphereCell (4 * n + 7) i := by
  simp only [skelCells, thomCells, sphereCell] at *; omega

/-- The cell `e^{4n+7}` is not a cell of `X^{4n+3}` (other order). -/
theorem sphere_skel_disjoint (n : ℕ) (i : ℤ) (h : sphereCell (4 * n + 7) i) :
    ¬ skelCells n i := fun h' => skel_sphere_disjoint n i h' h

/-- A cell of a skeleton is a cell of `Thom(HP^∞, V)`. -/
theorem skel_le_thom (n : ℕ) (i : ℤ) (h : skelCells n i) : thomCells i := h.2

/-- The skeleton `X^3` is the single cell `e^3`. -/
theorem skel_zero_iff (i : ℤ) : skelCells 0 i ↔ sphereCell 3 i := by
  simp only [skelCells, thomCells, sphereCell]; omega

/-- `X^{4n+3} → X^{4n+7} → X^{4n+3}` is the identity. -/
theorem skel_qmap_inl (n : ℕ) :
    qmap (skelCells n) (skelCells (n + 1)) ≫ qmap (skelCells (n + 1)) (skelCells n) = 𝟙 _ := by
  rw [qmap_comp fun i h _ => skel_le n i h, qmap_self]

/-- `X^{4n+3} → X^{4n+7} → e^{4n+7}` is zero. -/
theorem skel_qmap_inl_snd (n : ℕ) (f : cellD (sphereCell (4 * n + 7)) ⟶ pointChainsF2.obj
      (TopCat.of PUnit)⟦(4 * n + 7 : ℤ)⟧) :
    qmap (skelCells n) (skelCells (n + 1)) ≫ qmap (skelCells (n + 1)) (sphereCell (4 * n + 7)) ≫
      f = 0 := by
  rw [qmap_comp_assoc fun i h _ => skel_le n i h, qmap_eq_zero (skel_sphere_disjoint n),
    zero_comp]

/-- `X^{4n+7} ≅ X^{4n+3} ⊕ S^{4n+7}`. -/
def skelSplitIso (n : ℕ) : cellD (skelCells (n + 1)) ≅
    cellD (skelCells n) ⊞ (pointChainsF2.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧ where
  hom := biprod.lift (qmap _ (skelCells n))
    (qmap _ (sphereCell (4 * n + 7)) ≫ (sphereCellIso _).hom)
  inv := biprod.desc (qmap _ _) ((sphereCellIso _).inv ≫ qmap (sphereCell (4 * n + 7)) _)
  hom_inv_id := by
    rw [biprod.lift_desc, Category.assoc, Iso.hom_inv_id_assoc]
    dsimp only [qmap]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_add,
      cellMap_split (fun i h => (skel_split n i).1 h)
        (fun i h => skel_sphere_disjoint n i h.1 h.2), CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd,
        Category.assoc, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd]
    · exact skel_qmap_inl n
    · exact skel_qmap_inl_snd n _
    · rw [qmap_comp fun i h _ => sphere_le n i h, qmap_eq_zero (sphere_skel_disjoint n),
        comp_zero]
    · rw [qmap_comp_assoc fun i h _ => sphere_le n i h, qmap_self, Category.id_comp,
        Iso.inv_hom_id]

/-- Under `X^{4n+7} ≅ X^{4n+3} ⊕ S^{4n+7}` the skeleton inclusion is the first summand. -/
theorem skelSplitIso_inl (n : ℕ) :
    qmap (skelCells n) (skelCells (n + 1)) ≫ (skelSplitIso n).hom = biprod.inl := by
  apply biprod.hom_ext <;>
    simp only [skelSplitIso, Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_fst,
      biprod.inl_snd]
  · exact skel_qmap_inl n
  · exact skel_qmap_inl_snd n _

/-- The skeleton inclusions are compatible with the maps to `Thom(HP^∞, V)`. -/
theorem thom_skelMap_ι (n : ℕ) :
    qmap (skelCells n) (skelCells (n + 1)) ≫ qmap (skelCells (n + 1)) thomCells =
      qmap (skelCells n) thomCells :=
  qmap_comp fun i h _ => skel_le n i h

/-- The bottom cell: `X^3 ≅ S³ = Σ³ Σ^∞_+(pt)`. -/
def thomBottom : cellD (skelCells 0) ≅ (pointChainsF2.obj (TopCat.of PUnit))⟦(3 : ℤ)⟧ :=
  (HomotopyCategory.quotient _ _).mapIso
      { hom := cellMap (skelCells 0) (sphereCell 3)
        inv := cellMap (sphereCell 3) (skelCells 0)
        hom_inv_id := by
          rw [cellMap_comp fun i h _ => (skel_zero_iff i).1 h, cellMap_self]
        inv_hom_id := by
          rw [cellMap_comp fun i h _ => (skel_zero_iff i).2 h, cellMap_self] } ≪≫
    sphereCellIso 3

/-- One cell at each stage: a distinguished triangle `X^{4n+3} → X^{4n+7} → S^{4n+7} → …`. -/
theorem thom_attach (n : ℕ) : ∃ (g : cellD (skelCells (n + 1)) ⟶
      (pointChainsF2.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧)
    (δ : (pointChainsF2.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧ ⟶ (cellD (skelCells n))⟦(1 : ℤ)⟧),
    Triangle.mk (qmap (skelCells n) (skelCells (n + 1))) g δ ∈ distTriang KF2 :=
  ⟨(skelSplitIso n).hom ≫ biprod.snd, 0, isomorphic_distinguished _
    (binaryBiproductTriangle_distinguished _ _) _
    (Triangle.isoMk _ _ (Iso.refl _) (skelSplitIso n) (Iso.refl _)
      ((skelSplitIso_inl n).trans (Category.id_comp _).symm)
      (Category.comp_id _) (zero_comp.trans comp_zero.symm))⟩

/-- `X^{4n+3} → Thom(HP^∞, V)` is bijective on `H_k` for `k < 4n + 7`. -/
theorem thom_skelι_bijective (n : ℕ) (k : ℤ) (hk : k < 4 * n + 7) :
    Function.Bijective ((homologyF2 k).map (qmap (skelCells n) thomCells)).hom :=
  homologyF2_qmap_bijective _ _ k (by simp only [skelCells, thomCells]; omega)

/-- `H_{4n+3}(Thom(HP^∞, V)) ≅ 𝔽₂`. -/
theorem thom_cellHomology (n : ℕ) : Nonempty ((homologyF2 (4 * n + 3)).obj thomHPF2 ≃+ ZMod 2) :=
  ⟨cellHomologyEquiv _ _ (by simp only [thomCells]; omega)⟩

/-- `H_k(Thom(HP^∞, V)) = 0` for `k` not of the form `4n + 3`. -/
theorem thom_cellHomology_zero (k : ℤ) (hk : ∀ n : ℕ, k ≠ 4 * n + 3) :
    Subsingleton ((homologyF2 k).obj thomHPF2) :=
  cellHomology_subsingleton _ _ (by
    simp only [thomCells]
    intro h
    exact hk ((k - 3) / 4).toNat (by omega))

/-- `X^3 → Thom(HP^∞, V)` is not bijective on `H_7`: `H_7(X^3) = 0` while `H_7 = 𝔽₂`. -/
theorem thom_skelι_zero_not_bijective :
    ¬ Function.Bijective ((homologyF2 7).map (qmap (skelCells 0) thomCells)).hom := by
  intro hb
  have hs := cellHomology_subsingleton (skelCells 0) 7 (by simp only [skelCells, thomCells]; omega)
  obtain ⟨e⟩ := thom_cellHomology 1
  obtain ⟨a, ha⟩ := hb.2 (e.symm 1)
  obtain ⟨b, hb0⟩ := hb.2 (e.symm 0)
  have h01 : e.symm 1 = e.symm 0 := by rw [← ha, ← hb0, hs.elim a b]
  exact absurd (e.symm.injective h01) (by decide)

/-- Cells `P` covered by disjoint `Q` and `R`: `cellD P ≅ cellD Q ⊕ cellD R`. -/
def cellSplitIso (P Q R : ℤ → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ i, P i ↔ Q i ∨ R i) (hd : ∀ i, ¬ (Q i ∧ R i)) : cellD P ≅ cellD Q ⊞ cellD R where
  hom := biprod.lift (qmap P Q) (qmap P R)
  inv := biprod.desc (qmap Q P) (qmap R P)
  hom_inv_id := by
    rw [biprod.lift_desc]
    dsimp only [qmap]
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_add, cellMap_split (fun i h' => (h i).1 h') hd,
      CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst, biprod.lift_snd,
        Category.assoc, Category.comp_id, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd]
    · rw [qmap_comp fun i hq _ => (h i).2 (Or.inl hq), qmap_self]
    · rw [qmap_comp fun i hq _ => (h i).2 (Or.inl hq), qmap_eq_zero fun i hq hr => hd i ⟨hq, hr⟩]
    · rw [qmap_comp fun i hr _ => (h i).2 (Or.inr hr), qmap_eq_zero fun i hr hq => hd i ⟨hq, hr⟩]
    · rw [qmap_comp fun i hr _ => (h i).2 (Or.inr hr), qmap_self]

/-- Under `cellD P ≅ cellD Q ⊕ cellD R` the inclusion of the cells `Q` is the first summand. -/
theorem cellSplitIso_inl (P Q R : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ i, P i ↔ Q i ∨ R i) (hd : ∀ i, ¬ (Q i ∧ R i)) :
    qmap Q P ≫ (cellSplitIso P Q R h hd).hom = biprod.inl := by
  apply biprod.hom_ext <;>
    simp only [cellSplitIso, Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_fst,
      biprod.inl_snd]
  · rw [qmap_comp fun i hq _ => (h i).2 (Or.inl hq), qmap_self]
  · rw [qmap_comp fun i hq _ => (h i).2 (Or.inl hq), qmap_eq_zero fun i hq hr => hd i ⟨hq, hr⟩]

/-- Cells `P` covered by disjoint `Q` and `R`: `cellD Q → cellD P → cellD R → 0` is
distinguished (the cofibre of the inclusion of the cells `Q` is the complex of the cells `R`). -/
theorem cell_triangle_distinguished (P Q R : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ i, P i ↔ Q i ∨ R i) (hd : ∀ i, ¬ (Q i ∧ R i)) :
    Triangle.mk (qmap Q P) (qmap P R) 0 ∈ distTriang KF2 :=
  isomorphic_distinguished _ (binaryBiproductTriangle_distinguished (cellD Q) (cellD R)) _
    (Triangle.isoMk _ _ (Iso.refl _) (cellSplitIso P Q R h hd) (Iso.refl _)
      ((cellSplitIso_inl P Q R h hd).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (biprod.lift_snd _ _).symm)
      (zero_comp.trans comp_zero.symm))

/-- The two cells `e^{4n+7}`, `e^{4n+11}` of the subquotient `X^{4n+11} / X^{4n+3}`. -/
def subCells (n : ℕ) (i : ℤ) : Prop := i < -(4 * (n : ℤ) + 3) ∧ skelCells (n + 2) i

/-- Membership in `subCells n` is decidable. -/
scoped instance decSubCells (n : ℕ) : DecidablePred (subCells n) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The subquotient `X^{4n+11}_{4n+7}` is the cofibre of `X^{4n+3} → X^{4n+11}`. -/
theorem thom_subquotient_distinguished (n : ℕ) :
    Triangle.mk (qmap (skelCells n) (skelCells (n + 2))) (qmap (skelCells (n + 2)) (subCells n)) 0
      ∈ distTriang KF2 :=
  cell_triangle_distinguished _ _ _
    (fun i => by simp only [subCells, skelCells, thomCells]; push_cast; omega)
    (fun i => by simp only [subCells, skelCells, thomCells]; omega)

/-- The subquotient `X^{4n+11}_{4n+7}` has two cells: `H_k ≅ 𝔽₂` for `k = 4n + 7, 4n + 11`. -/
theorem thom_subquotient_homology (n : ℕ) (k : ℤ) (hk : k = 4 * n + 7 ∨ k = 4 * n + 11) :
    Nonempty ((homologyF2 k).obj (cellD (subCells n)) ≃+ ZMod 2) :=
  ⟨cellHomologyEquiv _ _ (by simp only [subCells, skelCells, thomCells]; push_cast; omega)⟩

/-- The subquotient `X^{4n+11}_{4n+7}` has no other cells: `H_k = 0` otherwise. -/
theorem thom_subquotient_homology_zero (n : ℕ) (k : ℤ) (hk : k ≠ 4 * n + 7)
    (hk' : k ≠ 4 * n + 11) : Subsingleton ((homologyF2 k).obj (cellD (subCells n))) :=
  cellHomology_subsingleton _ _ (by simp only [subCells, skelCells, thomCells]; push_cast; omega)

/-- A false homology theory on `K(𝔽₂)`: `H_k` is the constant `𝔽₂^{[k = 4n + 3]}`, ignoring the
object. -/
abbrev degH (k : ℤ) : KF2 ⥤ AddCommGrpCat.{0} :=
  (Functor.const KF2).obj (AddCommGrpCat.of (PLift (thomCells (-k)) → ZMod 2))

/-- A false `Σ^∞_+`: every space goes to the zero object. -/
abbrev degS : TopCat.{0} ⥤ KF2 := (Functor.const TopCat.{0}).obj 0

/-- The false bottom cell `0 ≅ Σ³ 0`. -/
def degBottom : (0 : KF2) ≅ (degS.obj (TopCat.of PUnit))⟦(3 : ℤ)⟧ :=
  (isZero_zero _).iso ((shiftFunctor KF2 (3 : ℤ)).map_isZero (isZero_zero _))

/-- The triangle `0 → 0 → Σ^{4n+7} 0 → 0` is distinguished. -/
theorem deg_attach (n : ℕ) : ∃ (g : (0 : KF2) ⟶ (degS.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧)
    (δ : (degS.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧ ⟶ (0 : KF2)⟦(1 : ℤ)⟧),
    Triangle.mk (0 : (0 : KF2) ⟶ 0) g δ ∈ distTriang KF2 := by
  have hz : IsZero ((degS.obj (TopCat.of PUnit))⟦(4 * n + 7 : ℤ)⟧) :=
    (shiftFunctor KF2 _).map_isZero (isZero_zero _)
  refine ⟨0, 0, isomorphic_distinguished _ (contractible_distinguished (0 : KF2)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (hz.iso (isZero_zero _)) ?_ ?_ ?_)⟩
  · exact (isZero_zero _).eq_of_src _ _
  · exact (isZero_zero _).eq_of_tgt _ _
  · exact hz.eq_of_src _ _

/-- Every map is bijective on the false homology theory. -/
theorem deg_bijective (k : ℤ) {Y Z : KF2} (f : Y ⟶ Z) : Function.Bijective ((degH k).map f).hom :=
  Function.bijective_id

/-- The false `H_{4n+3}` is `𝔽₂`. -/
theorem deg_cellHomology (n : ℕ) : Nonempty ((degH (4 * n + 3)).obj (0 : KF2) ≃+ ZMod 2) :=
  letI : Unique (PLift (thomCells (-(4 * (n : ℤ) + 3)))) :=
    { default := ⟨by simp only [thomCells]; omega⟩, uniq := fun _ => rfl }
  ⟨(LinearEquiv.funUnique _ (ZMod 2) (ZMod 2)).toAddEquiv⟩

/-- The false `H_k` vanishes for `k` not of the form `4n + 3`. -/
theorem deg_cellHomology_zero (k : ℤ) (hk : ∀ n : ℕ, k ≠ 4 * n + 3) :
    Subsingleton ((degH k).obj (0 : KF2)) :=
  ⟨fun a b => funext fun x => absurd x.down (by
    simp only [thomCells]; intro h; exact hk ((k - 3) / 4).toNat (by omega))⟩

end Quaternion.ThomHPCellsF2
