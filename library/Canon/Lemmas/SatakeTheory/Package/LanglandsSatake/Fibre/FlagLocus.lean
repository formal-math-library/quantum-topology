import Canon.Lemmas.LanglandsSatake.Fibre.FlagPivot
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Canon.Lemmas.LanglandsStatement.Satake.FrameChartPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.TorusMonodromic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The slot flag loci of a level

For a weight basis in each place, a cocharacter `γ` and a threshold `r` the slots of the rows with
`γ χ ≤ r` span a coordinate subspace of the window. The flag locus of a cocharacter `l` is the
closed set of the lattices whose subspaces have the dimensions of that of `t^l` and meet these
coordinate subspaces, `γ` dominant regular, in at least its dimensions.

## Main definitions

* `LanglandsSatake.flagDim`: the dimensions of the lattice of `t^l`.
* `LanglandsSatake.slotFlag`: the coordinate subspaces.
* `LanglandsSatake.flagLocus`: the closed set.

## Main results

* `LanglandsSatake.isClosed_flagLocus`.
* `LanglandsSatake.mem_flagLocus_iff`: the closed points, by their subspaces.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement Module
  LanglandsStatement.MatrixRealisation SatakePackage.LanglandsStatement.MatrixRealisation

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {ρ : MatrixRealisation k H}
  (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {N : ℕ}

/-- The dimension of the lattice of `t^l` in the rows satisfying `R`. -/
def flagDim (N : ℕ) (l : X →+ ℤ) (i : Fin ρ.count) (R : Fin (ρ.size i) → Prop)
    [DecidablePred R] : ℤ :=
  ∑ a ∈ Finset.univ.filter R, ((N : ℤ) - l ((F i).weight a))

/-- The vectors of a window that, in the weight basis, live in the rows satisfying `R`. -/
def slotFlag (N : ℕ) (i : Fin ρ.count) (R : Fin (ρ.size i) → Prop) :
    Submodule k (ρ.Slots i N → k) :=
  (supportedOn fun p : ρ.Slots i N => R p.down.1).comap
    (LanglandsStatement.slotShift N (F i).inv 0).vecMulLinear

/-- Pivot columns with the flags of `t^l`. -/
def HasFlags (N : ℕ) (l : X →+ ℤ) {d : ρ.AmbientDim N} (J : ∀ i, Fin (d i) → ρ.Slots i N) :
    Prop :=
  ∀ i, (d i : ℤ) = flagDim F N l i (fun _ => True) ∧
    ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ r : ℤ,
      flagDim F N l i (fun a => γ ((F i).weight a) ≤ r) ≤
        ((Finset.univ.filter fun b => γ ((F i).weight (J i b).down.1) ≤ r).card : ℤ)

/-- **The flag locus** of `l`: the points all of whose charts in weight bases have pivots with
the flags of `t^l`. -/
def flagLocus (N : ℕ) (l : X →+ ℤ) : Set (ρ.latticeAmbient N k).left :=
  {x | ∀ (d : ρ.AmbientDim N) (J : ∀ i, Fin (d i) → ρ.Slots i N)
    (hJ : ∀ i, Function.Injective (J i)),
      x ∈ Set.range (ρ.frameChart N k hJ (weightSlotFrame F N)) → HasFlags F N l J}

/-- The flag loci are closed. -/
theorem isClosed_flagLocus (N : ℕ) (l : X →+ ℤ) : IsClosed (flagLocus F N l) := by
  simp only [flagLocus, Set.ofPred_forall]
  refine isClosed_iInter fun d => isClosed_iInter fun J => isClosed_iInter fun hJ => ?_
  by_cases h : HasFlags F N l J
  · simp [h]
  · simp only [h, imp_false]
    exact (ρ.frameChart N k hJ (weightSlotFrame F N)).isOpenEmbedding.isOpen_range.isClosed_compl

variable {d : ρ.AmbientDim N} {J : ∀ i, Fin (d i) → ρ.Slots i N}
  (hJ : ∀ i, Function.Injective (J i))

omit [IsAlgClosed k] in
/-- A rational point of a chart has the row spans as subspaces. -/
theorem isPointOf_frameChart_pointToPoint
    (g : ∀ i, Matrix.GeneralLinearGroup (ρ.Slots i N) k)
    (y : Grassmannian.ProductVariables J → k) (i : Fin ρ.count) :
    IsPointOf ((Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) y).toRingHom) ≫
        ρ.frameChart N k hJ g) ≫ ρ.ambientFactor N k i)
      (Grassmannian.orth (Submodule.span k (Set.range
        (ρ.pointMatrix J y i * (g i : Matrix (ρ.Slots i N) (ρ.Slots i N) k)).row))) := by
  obtain ⟨J', hJ'⟩ := ρ.exists_minor_pointMatrix_mul hJ g y
  rw [ρ.map_aeval_frameChart hJ g y hJ', ambientPoint_factor, ← ker_mulVecLin_eq_orth]
  exact ⟨d i, ⟨Grassmannian.chartPoint (k := k) _ (J' i) (hJ' i), Grassmannian.point_toBase _ _ _
      _⟩,
    pointsEquiv_chartPoint _ _ _ _, rfl⟩

omit [IsAlgClosed k] in
/-- A rational point of a chart is one over the base. -/
theorem frameChart_aeval_hom (g : ∀ i, Matrix.GeneralLinearGroup (ρ.Slots i N) k)
    (y : Grassmannian.ProductVariables J → k) :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) y).toRingHom) ≫
        ρ.frameChart N k hJ g) ≫ (ρ.latticeAmbient N k).hom = 𝟙 _ := by
  rw [Category.assoc, frameChart_hom, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => MvPolynomial.aeval_C y c))

/-- The closed point of a rational point of a chart has its subspaces. -/
theorem span_row_eq_of_frameChart_eq (g : ∀ i, Matrix.GeneralLinearGroup (ρ.Slots i N) k)
    (y : Grassmannian.ProductVariables J → k)
    {z : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient N k).left}
    (hz : z ≫ (ρ.latticeAmbient N k).hom = 𝟙 _) {W : ∀ i, Submodule k (ρ.Slots i N → k)}
    (hW : ∀ i, IsPointOf (z ≫ ρ.ambientFactor N k i) (Grassmannian.orth (W i)))
    (h : z.base (IsLocalRing.closedPoint k) =
      ρ.frameChart N k hJ g (MvPolynomial.pointToPoint y)) (i : Fin ρ.count) :
    W i = Submodule.span k (Set.range
      (ρ.pointMatrix J y i * (g i : Matrix (ρ.Slots i N) (ρ.Slots i N) k)).row) := by
  have := LanglandsStatement.MatrixRealisation.smooth_latticeAmbient ρ N
  let z' := Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) y).toRingHom) ≫
    ρ.frameChart N k hJ g
  have hz' : z' ≫ (ρ.latticeAmbient N k).hom = 𝟙 _ := frameChart_aeval_hom hJ g y
  have e : z = z' := by
    refine congrArg Subtype.val ((pointEquivClosedPoint (ρ.latticeAmbient N k).hom).injective
      (a₁ := ⟨z, hz⟩) (a₂ := ⟨z', hz'⟩) (Subtype.ext ?_))
    refine h.trans ?_
    rw [← aeval_closedPoint]
    rfl
  have h' := hW i
  rw [e] at h'
  rw [← orth_orth (W i), h'.submodule_unique (isPointOf_frameChart_pointToPoint hJ g y i),
    orth_orth]

/-- In a chart in weight bases the subspaces are carried to the row spans. -/
theorem map_inv_span_row (y : Grassmannian.ProductVariables J → k) (i : Fin ρ.count) :
    (Submodule.span k (Set.range (ρ.pointMatrix J y i *
        (weightSlotFrame F N i : Matrix (ρ.Slots i N) (ρ.Slots i N) k)).row)).map
      (LanglandsStatement.slotShift N (F i).inv 0).vecMulLinear =
    Submodule.span k (Set.range (ρ.pointMatrix J y i).row) := by
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext b
  change Matrix.vecMul (Matrix.vecMul (ρ.pointMatrix J y i b)
      (LanglandsStatement.slotShift N (F i).basis 0))
    (LanglandsStatement.slotShift N (F i).inv 0) = _
  rw [Matrix.vecMul_vecMul, slotShift_mul_slotShift, (F i).inv_mul, slotShift_one,
    Matrix.vecMul_one]
  rfl

/-- The change to the weight basis keeps dimensions of intersections with flags. -/
theorem finrank_inf_slotFlag (i : Fin ρ.count) (V : Submodule k (ρ.Slots i N → k))
    (R : Fin (ρ.size i) → Prop) :
    finrank k ↥(V ⊓ slotFlag F N i R) =
      finrank k ↥(V.map (LanglandsStatement.slotShift N (F i).inv 0).vecMulLinear ⊓
        supportedOn fun p : ρ.Slots i N => R p.down.1) := by
  have hinj : Function.Injective (LanglandsStatement.slotShift N (F i).inv 0).vecMulLinear :=
      fun v w h => by
    have := congrArg (fun z => Matrix.vecMul z (LanglandsStatement.slotShift N (F i).basis 0)) h
    simpa [Matrix.vecMul_vecMul, slotShift_mul_slotShift, (F i).mul_inv, slotShift_one] using this
  have hmap : (V ⊓ slotFlag F N i R).map (LanglandsStatement.slotShift N (F i).inv 0).vecMulLinear =
      V.map (LanglandsStatement.slotShift N (F i).inv 0).vecMulLinear ⊓
        supportedOn fun p : ρ.Slots i N => R p.down.1 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, hv'⟩
    · rintro _ ⟨⟨v, hv, rfl⟩, hv'⟩
      exact ⟨v, ⟨hv, hv'⟩, rfl⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))

/-- **The closed points of a flag locus**, by their subspaces. -/
theorem mem_flagLocus_iff {l : X →+ ℤ}
    {z : Spec (CommRingCat.of k) ⟶ (ρ.latticeAmbient N k).left}
    (hz : z ≫ (ρ.latticeAmbient N k).hom = 𝟙 _) {W : ∀ i, Submodule k (ρ.Slots i N → k)}
    (hW : ∀ i, IsPointOf (z ≫ ρ.ambientFactor N k i) (Grassmannian.orth (W i))) :
    z.base (IsLocalRing.closedPoint k) ∈ flagLocus F N l ↔
      ∀ i, (finrank k (W i) : ℤ) = flagDim F N l i (fun _ => True) ∧
        ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ r : ℤ,
          flagDim F N l i (fun a => γ ((F i).weight a) ≤ r) ≤
            (finrank k ↥(W i ⊓ slotFlag F N i fun a => γ ((F i).weight a) ≤ r) : ℤ) := by
  classical
  have hclosed : IsClosed ({z.base (IsLocalRing.closedPoint k)} : Set _) :=
    (pointEquivClosedPoint (ρ.latticeAmbient N k).hom ⟨z, hz⟩).2
  constructor
  · intro hmem
    have key : ∀ R : ∀ j, ρ.Slots j N → Prop,
        ∃ (d : ρ.AmbientDim N) (J : ∀ j, Fin (d j) → ρ.Slots j N),
          HasFlags F N l J ∧ ∀ j, (d j : ℕ) = finrank k (W j) ∧
            (Finset.univ.filter fun b => R j (J j b)).card =
              finrank k ↥((W j).map (LanglandsStatement.slotShift N (F j).inv 0).vecMulLinear ⊓
                supportedOn (R j)) := by
      intro R
      have hdim : ∀ j,
          finrank k ↥((W j).map (LanglandsStatement.slotShift N (F j).inv 0).vecMulLinear) =
            finrank k (W j) := fun j => by
        refine (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (fun v w h => ?_) _)).symm
        have := congrArg (fun z => Matrix.vecMul z (LanglandsStatement.slotShift N (F j).basis 0)) h
        simpa [Matrix.vecMul_vecMul, slotShift_mul_slotShift, (F j).mul_inv, slotShift_one] using
            this
      choose J₀ M₀ hJ₀ hM₀ hspan₀ hcard₀ using fun j =>
        exists_pivot_supportedOn
            ((W j).map (LanglandsStatement.slotShift N (F j).inv 0).vecMulLinear) (R j)
      let d : ρ.AmbientDim N := fun j => ⟨_, Nat.lt_succ_of_le ((Submodule.finrank_le
        ((W j).map (LanglandsStatement.slotShift N (F j).inv 0).vecMulLinear)).trans_eq
          (finrank_fintype_fun_eq_card k))⟩
      let J : ∀ j, Fin (d j) → ρ.Slots j N := J₀
      have hJ : ∀ j, Function.Injective (J j) := hJ₀
      let y : Grassmannian.ProductVariables J → k := fun v => M₀ v.1 v.2.1 v.2.2.1
      have hy : ∀ j, ρ.pointMatrix J y j = M₀ j := fun j =>
        Grassmannian.map_productNormal J hJ _ (hM₀ j) fun p => by simp [y]
      refine ⟨d, J, hmem d J hJ ⟨MvPolynomial.pointToPoint y, ?_⟩, fun j => ⟨hdim j, hcard₀ j⟩⟩
      have e : z = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) y).toRingHom) ≫
          ρ.frameChart N k hJ (weightSlotFrame F N) := by
        refine ρ.ambient_hom_ext N ?_ fun j => (hW j).unique ?_
        · exact hz.trans (frameChart_aeval_hom hJ _ y).symm
        convert isPointOf_frameChart_pointToPoint hJ (weightSlotFrame F N) y j using 2
        rw [hy j]
        rw [show Submodule.span k (Set.range (M₀ j *
            (weightSlotFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).row) =
          (Submodule.span k (Set.range (M₀ j).row)).map
            (LanglandsStatement.slotShift N (F j).basis 0).vecMulLinear from by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl, hspan₀ j, ← Submodule.map_comp]
        refine (Submodule.map_id _).symm.trans (congrArg (Submodule.map · (W j)) ?_)
        refine LinearMap.ext fun v => ?_
        change v = Matrix.vecMul (Matrix.vecMul v (LanglandsStatement.slotShift N (F j).inv 0))
          (LanglandsStatement.slotShift N (F j).basis 0)
        rw [Matrix.vecMul_vecMul, slotShift_mul_slotShift, (F j).mul_inv, slotShift_one,
          Matrix.vecMul_one]
      rw [e, ← aeval_closedPoint]
      rfl
    intro i
    refine ⟨?_, fun γ hγ r => ?_⟩
    · obtain ⟨d, J, hflag, hd⟩ := key fun _ _ => True
      rw [← (hd i).1]
      exact (hflag i).1
    · obtain ⟨d, J, hflag, hd⟩ := key fun j p => γ ((F j).weight p.down.1) ≤ r
      rw [finrank_inf_slotFlag, ← (hd i).2]
      convert (hflag i).2 γ hγ r
  · intro h d J hJ hx i
    obtain ⟨y, hy⟩ := ρ.exists_eq_frameChart_pointToPoint hJ _ hclosed hx
    have hspan := span_row_eq_of_frameChart_eq hJ _ y hz hW hy i
    have hpiv : ∀ v ∈ Submodule.span k (Set.range (ρ.pointMatrix J y i).row),
        (∀ b, v (J i b) = 0) → v = 0 := by
      intro v hv hv0
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hv
      refine Finset.sum_eq_zero fun b _ => ?_
      have := hv0 b
      have hone := fun b' => congrFun (congrFun (ρ.pointMatrix_submatrix hJ y i) b') b
      simp only [Matrix.submatrix_apply, id] at hone
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row, hone, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at this
      rw [this, zero_smul]
    have hli : LinearIndependent k (ρ.pointMatrix J y i).row := by
      refine Fintype.linearIndependent_iff.2 fun c hc b => ?_
      have := congrFun hc (J i b)
      have hone := fun b' => congrFun (congrFun (ρ.pointMatrix_submatrix hJ y i) b') b
      simp only [Matrix.submatrix_apply, id] at hone
      simpa [Matrix.row, hone, Matrix.one_apply] using this
    have hmap := congrArg (Submodule.map (LanglandsStatement.slotShift N (F i).inv 0).vecMulLinear)
        hspan
    rw [map_inv_span_row F y i] at hmap
    obtain ⟨h1, h2⟩ := h i
    refine ⟨?_, fun γ hγ r => (h2 γ hγ r).trans ?_⟩
    · rw [← h1]
      have e := finrank_inf_slotFlag F i (W i) (fun _ => True)
      have htop : ∀ U : Submodule k (ρ.Slots i N → k),
          U ⊓ supportedOn (fun _ : ρ.Slots i N => True) = U := fun U =>
        inf_eq_left.2 fun v _ p hp => absurd trivial hp
      rw [show slotFlag F N i (fun _ => True) = ⊤ from eq_top_iff.2 fun v _ p hp =>
          absurd trivial hp,
        inf_top_eq, htop, hmap, finrank_span_eq_card hli, Fintype.card_fin] at e
      rw [e]
    · rw [finrank_inf_slotFlag, hmap]
      exact_mod_cast finrank_inf_supportedOn_le _ (J i) hpiv
        (fun p : ρ.Slots i N => γ ((F i).weight p.down.1) ≤ r)

end SatakePackage.LanglandsSatake

end
