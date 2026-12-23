/-
The values of the layers at one row as a homological functor.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.LineConvolutionExact
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.LayerInstance

/-!
# The values of the layers at one row as a homological functor

An object of the derived category of a row that fits is an object of the category of the row.  Read
so, the value of a word of layers is homological: each layer is a transform, or leads to a row that
does not fit and then every value is zero.

## Main definitions

* `KernelCalculus.CautisKamnitzer.rowLift`

## Main results

* `KernelCalculus.CautisKamnitzer.isHomological_totalValue`
* `KernelCalculus.CautisKamnitzer.isZero_along`
* `KernelCalculus.CautisKamnitzer.isHomological_rowLift_along`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram Diagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- An object of the derived category of a row that fits as an object of the row. -/
def rowLift {n : ℕ} (hn : n < N) : rowModules w N n ⟨hn⟩ ⥤ RowCategory w N n :=
  Functor.pi' fun _ => 𝟭 _

/-- An object of a row that fits is the lift of its component. -/
def rowEvalLiftIso {n : ℕ} (hn : n < N) : rowEval w N n hn ⋙ rowLift w hn ≅ 𝟭 _ :=
  NatIso.pi' fun _ => Functor.leftUnitor _ ≪≫ (Functor.leftUnitor _).symm

/-- A component of a lift. -/
def rowLiftEvalIso {n : ℕ} (hn : n < N) (h : PLift (n < N)) :
    rowLift w hn ⋙ Pi.eval (rowModules w N n) h ≅ 𝟭 _ :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The lift keeps the shift of the dots. -/
def rowLiftShiftIso {n : ℕ} (hn : n < N) :
    rowDotShift w N n ⟨hn⟩ ⋙ rowLift w hn ≅ rowLift w hn ⋙ rowShift w N n :=
  NatIso.pi' fun _ => Iso.refl _

variable (N) in
/-- A piece of the value at the point is homological. -/
theorem isHomological_pointPiece (i j : ℤ) : (pointPiece w N i j).IsHomological :=
  isHomological_comp_exact (DerivedCategory.homologyFunctor
      (chartDiagram (Nat.zero_le N) 2 w).Modules i)
    (ObjectProperty.ι _ ⋙ (evaluation (chartDiagram (Nat.zero_le N) 2 w).Site _).obj
      ⟨⟨Finset.univ, Finset.univ_nonempty⟩, j⟩)

/-- A direct sum of exact pairs of maps is exact. -/
theorem exact_directSum_lmap {ι R : Type*} [Ring R] [DecidableEq ι] {A B C : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module R (B i)] [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (f : ∀ i, A i →ₗ[R] B i) (g : ∀ i, B i →ₗ[R] C i) (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  classical
  refine fun v => ⟨fun hv => ?_, ?_⟩
  · have hp : ∀ i, ∃ u, f i u = v i := fun i => (h i (v i)).1
      ((DirectSum.lmap_apply g v i).symm.trans (congrArg (fun z : DirectSum ι C => z i) hv))
    choose u hu using hp
    refine ⟨∑ i ∈ DFinsupp.support v, DirectSum.lof R ι A i (u i), ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun i _ => (DirectSum.lmap_lof f i (u i)).trans
      (congrArg (DirectSum.lof R ι B i) (hu i))).trans (DirectSum.sum_support_of v)
  · rintro ⟨u, rfl⟩
    refine DirectSum.ext_component R fun i => ?_
    show DirectSum.lmap g (DirectSum.lmap f u) i = (0 : DirectSum ι C) i
    rw [DirectSum.lmap_apply, DirectSum.lmap_apply, (h i).apply_apply_eq_zero]
    rfl

variable (N) in
/-- The total value preserves zero maps. -/
theorem totalValue_map_zero (X Y : DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules) :
    (totalValue w N).map (0 : X ⟶ Y) = 0 := by
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext ℂ fun p => LinearMap.ext fun v => ?_)
  have := isHomological_pointPiece w N p.1 p.2
  refine (DirectSum.lmap_lof (M := pieceSpace w N X) (N := pieceSpace w N Y)
    (fun q => ((pointPiece w N q.1 q.2).map (0 : X ⟶ Y)).hom) p v).trans ?_
  rw [show (pointPiece w N p.1 p.2).map (0 : X ⟶ Y) = 0 from Functor.map_zero _ _ _]
  exact map_zero _

variable (N) in
/-- **The total value at the point is homological.** -/
theorem isHomological_totalValue : (totalValue w N).IsHomological := by
  have : (totalValue w N).PreservesZeroMorphisms := ⟨totalValue_map_zero w N⟩
  refine ⟨fun T hT => ?_⟩
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact exact_directSum_lmap _ _ fun p =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((isHomological_pointPiece w N p.1 p.2).exact T hT)

variable (hN : 0 < N)

/-- A composite vanishes where its first functor does. -/
theorem isZero_comp_obj {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [HasZeroMorphisms B] [HasZeroMorphisms C] (E : A ⥤ B) (F : B ⥤ C) [F.PreservesZeroMorphisms]
    {X : A} (hX : IsZero (E.obj X)) : IsZero ((E ⋙ F).obj X) :=
  F.map_isZero hX

/-- A transform between rows keeps zero objects. -/
theorem isZero_rowTransform {n m : ℕ} {K : ∀ (hn : n ≤ N) (hm : m ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules}
    {X : RowCategory w N n} (hX : ∀ h, IsZero (X h)) (h' : PLift (m < N)) :
    IsZero ((rowTransform w N n m K).obj X h') := by
  show IsZero ((guardedFunctor (n < N) fun h =>
    rowEval w N n h ⋙ kernelTransform w (K h.le h'.down.le)).obj X)
  rw [guardedFunctor]
  split_ifs with h
  · exact isZero_comp_obj (rowEval w N n h) (kernelTransform w (K h.le h'.down.le)) (hX ⟨h⟩)
  · exact isZero_zero _

/-- **A word that leads to no strands has zero value at a zero object.** -/
theorem isZero_along : ∀ (B : List LayerStep) (n : ℕ) (X : RowCategory w N n),
    IsLayerPath B n → (∀ h, IsZero (X h)) → IsZero (((layerFunctors w hN).along B n).obj X)
  | [], n, X, hB, hX => by
    obtain rfl : n = 0 := hB
    have := isHomological_totalValue w N
    exact (totalValue w N).map_isZero (hX ⟨hN⟩)
  | s :: B, n, X, hB, hX =>
    isZero_along B _ _ hB.tail fun h => isZero_rowTransform w hX h

/-- A layer at a row that fits, read in the derived categories. -/
def rowLiftStepIso (s : LayerStep) {n : ℕ} (hn : n < N) (hm : afterLayer s n < N) :
    rowLift w hn ⋙ (layerFunctors w hN).step s n ≅
      kernelTransform w (layerKernel w N s n hn.le hm.le) ⋙ rowLift w hm :=
  NatIso.pi' fun _ => Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (layerStepEvalIso w N s hn hm) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (rowLiftEvalIso w hn ⟨hn⟩) _ ≪≫ Functor.leftUnitor _ ≪≫
    (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ (rowLiftEvalIso w hm ⟨hm⟩).symm ≪≫
    (Functor.associator _ _ _).symm

/-- **The value of a word of layers at a row that fits is homological.** -/
theorem isHomological_rowLift_along : ∀ (B : List LayerStep) (n : ℕ) (hn : n < N),
    IsLayerPath B n → (rowLift w hn ⋙ (layerFunctors w hN).along B n).IsHomological
  | [], n, hn, hB => by
    obtain rfl : n = 0 := hB
    have := isHomological_totalValue w N
    exact Functor.IsHomological.of_iso (F₁ := totalValue w N)
      ((Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
        (rowLiftEvalIso w hn ⟨hn⟩).symm _ ≪≫ Functor.associator _ _ _)
  | s :: B, n, hn, hB => by
    let G := rowLift w hn ⋙ (layerFunctors w hN).along (s :: B) n
    by_cases hm : afterLayer s n < N
    · have := isHomological_rowLift_along B _ hm hB.tail
      exact Functor.IsHomological.of_iso
        (F₁ := kernelTransform w (layerKernel w N s n hn.le hm.le) ⋙
          (rowLift w hm ⋙ (layerFunctors w hN).along B _))
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (rowLiftStepIso w hN s hn hm).symm _ ≪≫ Functor.associator _ _ _)
    · have hz : ∀ X, IsZero (G.obj X) := fun X =>
        isZero_along w hN B _ _ hB.tail fun h => absurd h.down hm
      have : G.PreservesZeroMorphisms := ⟨fun _ Y => (hz Y).eq_of_tgt _ _⟩
      exact ⟨fun T _ => ShortComplex.exact_of_isZero_X₂ _ (hz _)⟩

end KernelCalculus.CautisKamnitzer

end
