/-
Layers carry towers over runs on, by the induced transforms.
-/
import Canon.Lemmas.FloerLinks.Homology.SplitTowerSingle
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RunTowers
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelTransform.Transform

/-!
# Layers carry towers over runs on

The transform of a layer is induced by a functor of complexes that respects connecting maps, so a
layer without crossing carries a tower over runs on, and the map of the two resolutions of a
crossing, represented by a map of complexes, doubles it.  Hence, layer by layer, the value of the
unoriented kernel of a diagram without ends is filtered by a tower over its states.

## Main results

* `KernelCalculus.KhovanovStudies.KernelTransform.built_flat`, `built_crossing`
* `KernelCalculus.KhovanovStudies.KernelTransform.built_unorientedKernel`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram Diagram.Layered

open CautisKamnitzer KernelCalculus.CautisKamnitzer StateLayers FlatResolution

open FloerLinks KernelCalculus.KhovanovStudies.KernelModels ZeroObject

namespace KernelCalculus.KhovanovStudies.KernelTransform

open _root_.KhovanovStudies.KernelTransform

open KernelCalculus

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N) {δ : ResolutionMaps w N}

/-- A kernel of a layer after a kernel of a diagram. -/
@[reducible] def followed {b : ℕ} (hb : b ≤ N) (K : KernelModels.Valued (N := N) w b) {c : ℕ}
    (R : ∀ (hn : b ≤ N) (hc : c ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules) :
    KernelModels.Valued (N := N) w c :=
  fun ha hc => kernelComp (R hb hc) (K ha hb)

section Transform

variable {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N}

/-- The transform of a kernel is induced. -/
def kernelInduced (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    Induced (kernelTransform w K) :=
  letI := wordOrder a
  representedInduced (DerivedCategory.Q.objObjPreimageIso K)

/-- The value of a composite of kernels, up to isomorphism of the second. -/
theorem nonempty_kernelComp_value_iso
    {K K' : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules} (e : K ≅ K')
    {A : DerivedCategory (chartDiagram hb 2 w).Modules}
    {X : DerivedCategory (chartDiagram ha 2 w).Modules} (v : A ≅ (kernelTransform w L).obj X) :
    Nonempty ((kernelTransform w K).obj A ≅ (kernelTransform w (kernelComp K' L)).obj X) := by
  obtain ⟨u⟩ := nonempty_kernelTransform_kernelComp_iso w K' L
  exact ⟨(kernelTransform w K).mapIso v ≪≫ (kernelTransformMapIso w e).app _ ≪≫
    (u.symm.app X)⟩

end Transform

section Flat

variable {m : ℕ} {hm : m < N} {n : ℕ} {word : (Fin n → Bool) → List LayerStep}
  {B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ} {s : LayerStep} {hm' : afterLayer s m < N}
  {F : DerivedCategory (chartDiagram hm.le 2 w).Modules ⥤
    DerivedCategory (chartDiagram hm'.le 2 w).Modules} [F.CommShift ℤ] [F.Additive]

/-- **The tower of an induced functor that does at the runs what a layer does.** -/
theorem nonempty_flatTower (t : Induced F)
    (ψ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m),
      F.obj (pointRun (w := w) hN W m hW ⟨hm⟩) ≅ pointRun hN (W ++ [s]) (afterLayer s m)
        (lastRow_append_singleton hW s) ⟨hm'⟩)
    (natural : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m)
      (hW' : lastRow afterLayer W' 0 = m) (f : pointRun (w := w) hN W m hW ⟶ pointRun hN W' m hW'),
      IsConjugate (ψ hW) (ψ hW') (F.map (f ⟨hm⟩)) (appendMap hN f s ⟨hm'⟩))
    (T : WordTower hN δ hm KernelModels.height word Adjacent B) :
    Nonempty (WordTower hN δ hm' KernelModels.height (fun σ => word σ ++ [s]) Adjacent
      (t.functor.obj B)) := by
  let π : ∀ x, DerivedCategory.Q.obj ((T.tower.map t.functor t.shortExact).piece x) ≅
      (pointRun hN (word x ++ [s]) (afterLayer s m)
        (lastRow_append_singleton (T.last x) s) ⟨hm'⟩)⟦-KernelModels.height x⟧ := fun x =>
    mappedPiece F (t.iso.app (T.tower.piece x)) (T.pieceIso x) (ψ (T.last x))
  have hcomp : ∀ x y, (t.iso.app (T.tower.piece x)).hom ≫
      (T.tower.map t.functor t.shortExact).component x y =
        F.map (T.tower.component x y) ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫
          (t.iso.app (T.tower.piece y)).hom⟦(1 : ℤ)⟧' := fun x y =>
    T.tower.map_component t.functor t.shortExact t.connecting t.iso.hom x y
  refine ⟨{ tower := T.tower.map t.functor t.shortExact
            last := fun x => lastRow_append_singleton (T.last x) s
            pieceIso := π
            support := fun x y hxy => T.support x y fun h0 => hxy ?_
            edge := fun x y hxy heq => ?_ }⟩
  · exact (cancel_epi (t.iso.app (T.tower.piece x)).hom).1 ((hcomp x y).trans
      (((congrArg (fun u => F.map u ≫ _) h0).trans ((congrArg (· ≫ _) (F.map_zero _ _)).trans
        zero_comp)).trans comp_zero.symm))
  · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy heq
    refine ⟨r, appendMap hN f s, hf.append hN s, ?_⟩
    rw [← natural (T.last x) (T.last y) f]
    exact mapped_eq_shiftEdge F (ψ (T.last x)) (ψ (T.last y)) (t.iso.app _) (t.iso.app _) hc
      (hcomp x y)

end Flat

/-- **A layer without crossing carries a tower on.** -/
theorem built_flat {n m : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {K : KernelModels.Valued (N := N) w m} (h : Built hN δ n word K) (s : LayerStep) (hm : m < N)
    (R : ∀ (hn : m ≤ N) (hc : afterLayer s m ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules)
    (hR : ∀ hn hc, Nonempty (layerKernel w N s m hn hc ≅ R hn hc)) :
    Built hN δ n (fun σ => word σ ++ [s]) (followed hm.le K R) := by
  intro hm'
  obtain ⟨B, ⟨T⟩, ⟨v⟩⟩ := h hm
  obtain ⟨e'⟩ := hR hm.le hm'.le
  let t := kernelInduced (layerKernel w N s m hm.le hm'.le)
  exact ⟨t.functor.obj B, nonempty_flatTower hN t (fun hW => pieceObjIso hN hW s hm hm')
    (fun _ _ f => append_app hN f s hm hm') T,
    (nonempty_kernelComp_value_iso e' v).map fun u => (t.iso.app B).symm ≪≫ u⟩

section Middle

/-- The middle of a step is given by a functor. -/
def IsMiddle {A A' : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* A']
    [Abelian A'] [HasDerivedCategory A'] (S : DerivedStep A A')
    (F : DerivedCategory A ⥤ DerivedCategory A') : Prop :=
  ∀ B : CochainComplex A ℤ,
    Nonempty (DerivedCategory.Q.obj (S.step.GX.obj B) ≅ F.obj (DerivedCategory.Q.obj B))

/-- The middle of the step of a map of kernels is given by the transform of the cone. -/
theorem isMiddle_representedStep {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type}
    [Preorder Q] {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
    {P₀ P₁ : CochainComplex (X.prod Y).Modules ℤ} {R₀ R₁ U : DerivedCategory (X.prod Y).Modules}
    (e₀ : DerivedCategory.Q.obj P₀ ≅ R₀) (e₁ : DerivedCategory.Q.obj P₁ ≅ R₁) (φ : P₀ ⟶ P₁)
    {γ : R₀ ⟶ R₁} (hφ : DerivedCategory.Q.map φ = e₀.hom ≫ γ ≫ e₁.inv)
    (hγ : ∃ (j : R₁ ⟶ U⟦(1 : ℤ)⟧) (p : U⟦(1 : ℤ)⟧ ⟶ R₀⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk γ j p ∈ distTriang _) :
    IsMiddle (representedStep e₀ e₁ φ hφ) ((fourierMukai X Y).obj U) :=
  nonempty_representedStep_iso e₀ e₁ φ hφ hγ

end Middle

section Step

variable {m : ℕ} {hm : m + 2 < N} {n : ℕ} {word : (Fin n → Bool) → List LayerStep}
  {B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ}

/-- **The tower of a step that induces at the runs what a crossing does**, over the value of the
functor that gives its middle. -/
theorem exists_crossingTower_of_step
    (S : DerivedStep (chartDiagram hm.le 2 w).Modules (chartDiagram hm.le 2 w).Modules)
    {F : DerivedCategory (chartDiagram hm.le 2 w).Modules ⥤
      DerivedCategory (chartDiagram hm.le 2 w).Modules} (hS : IsMiddle S F) (i : ℕ) (b : Bool)
    (ψ₀ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      S.F₀.obj (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≅ pointRun hN (W ++ [.inr ((b, false), i)])
        (m + 2) (lastRow_append_singleton hW (.inr ((b, false), i))) ⟨hm⟩)
    (ψ₁ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      S.F₁.obj (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≅ pointRun hN (W ++ [.inr ((!b, true), i)])
        (m + 2) (lastRow_append_singleton hW (.inr ((!b, true), i))) ⟨hm⟩)
    (natural₀ : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2)
      (hW' : lastRow afterLayer W' 0 = m + 2)
      (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW'),
      IsConjugate (ψ₀ hW) (ψ₀ hW') (S.F₀.map (f ⟨hm⟩)) (appendMap hN f (.inr ((b, false), i)) ⟨hm⟩))
    (natural₁ : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2)
      (hW' : lastRow afterLayer W' 0 = m + 2)
      (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW'),
      IsConjugate (ψ₁ hW) (ψ₁ hW') (S.F₁.map (f ⟨hm⟩)) (appendMap hN f (.inr ((!b, true), i)) ⟨hm⟩))
    (crossing : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      IsConjugate (ψ₀ hW) (ψ₁ hW) (S.θ.app (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩))
        (crossingMap hN δ hW i b ⟨hm⟩))
    (T : WordTower hN δ hm KernelModels.height word Adjacent B) :
    ∃ B' : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ,
      Nonempty (WordTower hN δ hm (SplitTower.stepHeight KernelModels.height)
        (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
          fun x => word x ++ [.inr ((!b, true), i)])
        (fun z z' => Adjacent ((stateSum n).symm z) ((stateSum n).symm z')) B') ∧
      Nonempty (DerivedCategory.Q.obj B' ≅ F.obj (DerivedCategory.Q.obj B)) := by
  have hlast : ∀ z, lastRow afterLayer (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
      (fun x => word x ++ [.inr ((!b, true), i)]) z) 0 = m + 2 := by
    rintro (x | x) <;> exact lastRow_append_singleton (T.last x) _
  let π : ∀ z, DerivedCategory.Q.obj ((T.tower.step S.step).piece z) ≅
      (pointRun hN (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
        (fun x => word x ++ [.inr ((!b, true), i)]) z) (m + 2) (hlast z)
          ⟨hm⟩)⟦-SplitTower.stepHeight KernelModels.height z⟧
    | .inl x => S.firstPiece T.tower (T.pieceIso x) (ψ₀ (T.last x))
    | .inr x => S.secondPiece T.tower (T.pieceIso x) (ψ₁ (T.last x))
        (show -KernelModels.height x + -1 = -(KernelModels.height x + 1) by ring)
  refine ⟨S.step.GX.obj B, ⟨{
    tower := T.tower.step S.step
    last := hlast
    pieceIso := π
    support := by
      rintro (x | x) (y | y) hxy <;> simp only [stateSum_symm_inl, stateSum_symm_inr,
        adjacent_snoc_iff, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
        and_false, or_false, false_or]
      · exact T.support x y fun h => hxy (S.component_first_eq_zero T.tower h)
      · by_contra hne
        exact hxy (T.tower.component_step_inl_inr_ne _ (Ne.symm hne))
      · exact hxy (T.tower.component_step_inr_inl _ x y)
      · exact T.support x y fun h => hxy (S.component_second_eq_zero T.tower h)
    edge := by
      rintro (x | x) (y | y) hxy heq <;> simp only [stateSum_symm_inl, stateSum_symm_inr,
        adjacent_snoc_iff, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
        and_false, or_false, false_or] at hxy
      · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy heq
        exact ⟨r, appendMap hN f (.inr ((b, false), i)), hf.append hN _,
          S.component_first T.tower (T.pieceIso x) (T.pieceIso y) _ _
            (natural₀ (T.last x) (T.last y) f) hc⟩
      · obtain rfl : y = x := hxy
        refine ⟨1, crossingMap hN δ (T.last y) i b, isRunEdge_crossing hN (T.last y) i b, ?_⟩
        rw [Units.val_one, one_smul]
        exact S.component_cross T.tower (T.pieceIso y) _ _ _ (crossing (T.last y))
      · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy (by
          change -(KernelModels.height y + 1) + 1 = -(KernelModels.height x + 1) at heq
          omega)
        refine ⟨(-1 : ℤ).negOnePow * r, appendMap hN f (.inr ((!b, true), i)),
          hf.append hN _, ?_⟩
        rw [Units.val_mul]
        exact S.component_second T.tower (T.pieceIso x) (T.pieceIso y) _ _ _ _
          (natural₁ (T.last x) (T.last y) f) hc }⟩, hS B⟩

end Step

section Kernels

variable {m : ℕ} {hm : m + 2 < N} {n : ℕ} {word : (Fin n → Bool) → List LayerStep}
  {B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ}
  {R₀ R₁ U : DerivedCategory ((chartDiagram hm.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}

/-- **The tower of a map of kernels that does at the runs what a crossing does**, over the
transform of the cone. -/
theorem exists_crossingTower {γ : R₀ ⟶ R₁}
    (hγ : ∃ (j : R₁ ⟶ U⟦(1 : ℤ)⟧) (p : U⟦(1 : ℤ)⟧ ⟶ R₀⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk γ j p ∈ distTriang _)
    (i : ℕ) (b : Bool)
    (ψ₀ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      (kernelTransform w R₀).obj (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≅
        pointRun hN (W ++ [.inr ((b, false), i)]) (m + 2)
          (lastRow_append_singleton hW (.inr ((b, false), i))) ⟨hm⟩)
    (ψ₁ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      (kernelTransform w R₁).obj (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≅
        pointRun hN (W ++ [.inr ((!b, true), i)]) (m + 2)
          (lastRow_append_singleton hW (.inr ((!b, true), i))) ⟨hm⟩)
    (natural₀ : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2)
      (hW' : lastRow afterLayer W' 0 = m + 2)
      (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW'),
      IsConjugate (ψ₀ hW) (ψ₀ hW') ((kernelTransform w R₀).map (f ⟨hm⟩))
        (appendMap hN f (.inr ((b, false), i)) ⟨hm⟩))
    (natural₁ : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2)
      (hW' : lastRow afterLayer W' 0 = m + 2)
      (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW'),
      IsConjugate (ψ₁ hW) (ψ₁ hW') ((kernelTransform w R₁).map (f ⟨hm⟩))
        (appendMap hN f (.inr ((!b, true), i)) ⟨hm⟩))
    (crossing : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      IsConjugate (ψ₀ hW) (ψ₁ hW)
        ((KernelModels.transformMap γ).app (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩))
        (crossingMap hN δ hW i b ⟨hm⟩))
    (T : WordTower hN δ hm KernelModels.height word Adjacent B) :
    ∃ B' : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ,
      Nonempty (WordTower hN δ hm (SplitTower.stepHeight KernelModels.height)
        (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
          fun x => word x ++ [.inr ((!b, true), i)])
        (fun z z' => Adjacent ((stateSum n).symm z) ((stateSum n).symm z')) B') ∧
      Nonempty (DerivedCategory.Q.obj B' ≅
        (kernelTransform w U).obj (DerivedCategory.Q.obj B)) := by
  let _ := wordOrder (m + 2)
  obtain ⟨P₀, P₁, e₀, e₁, φ, hφ⟩ := exists_complexes_map γ
  exact exists_crossingTower_of_step hN (representedStep e₀ e₁ φ hφ)
    (isMiddle_representedStep e₀ e₁ φ hφ hγ) i b ψ₀ ψ₁ natural₀ natural₁ crossing T

end Kernels

/-- The evaluation of a map carried over a resolution of a crossing. -/
theorem resolution_app {W W' : List LayerStep} {m : ℕ} {hW : lastRow afterLayer W 0 = m + 2}
    {hW' : lastRow afterLayer W' 0 = m + 2}
    (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW') {i : ℕ} (hi : i < m + 1)
    (b e : Bool) (hm : m + 2 < N) {h : m + 2 ≤ N} :
    IsConjugate (crossingObjIso hN hW hi b e hm (h := h)) (crossingObjIso hN hW' hi b e hm (h := h))
      ((kernelTransform w (resolutionKernel w h b e ⟨i, hi⟩)).map (f ⟨hm⟩))
      (appendMap hN f (.inr ((b, e), i)) ⟨hm⟩) :=
  isConjugate_evalObjIso (C := rowModules w N (m + 2)) (D := rowModules w N (m + 2)) (i := ⟨hm⟩)
    (j := ⟨hm⟩) (T := kernelTransform w (ha := h) (hb := h) (resolutionKernel w h b e ⟨i, hi⟩))
    (crossingStepEvalIso w hi b e hm) (runIso hN hW (.inr ((b, e), i)))
    (runIso hN hW' (.inr ((b, e), i))) f

/-- **A crossing carries a tower on.** -/
theorem built_crossing {n m : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {K : KernelModels.Valued (N := N) w (m + 2)} (h : Built hN δ n word K) (hm : m + 2 < N)
    (hδ : δ.HasCrossingCones) (b : Bool) (i : Fin (m + 1)) :
    Built hN δ (n + 1)
      (fun σ => word (Fin.init σ) ++
        [.inr ((bif σ (Fin.last n) then !b else b, σ (Fin.last n)), i.val)])
      (followed hm.le K fun _ hc =>
        unorientedCrossingKernel w hc (crossingType false false (!b)) i) := by
  intro hm'
  obtain rfl : hm = hm' := rfl
  obtain ⟨B, ⟨T⟩, ⟨v⟩⟩ := h hm
  obtain ⟨B', ⟨T'⟩, ⟨u⟩⟩ := exists_crossingTower hN (hδ m hm.le b i) i.val b
    (fun hW => crossingObjIso hN hW i.2 b false hm)
    (fun hW => crossingObjIso hN hW i.2 (!b) true hm)
    (fun _ _ f => resolution_app hN f i.2 b false hm)
    (fun _ _ f => resolution_app hN f i.2 (!b) true hm)
    (fun hW => crossing_app hN hW i.2 b hm) T
  refine ⟨B', ⟨T'.renumber (stateSum n) ?_ ?_ fun σ σ' => ?_⟩,
    (nonempty_kernelComp_value_iso (Iso.refl _) v).map fun u' => u ≪≫ u'⟩
  · intro σ
    obtain ⟨τ, s, rfl⟩ : ∃ τ s, σ = Fin.snoc τ s := ⟨_, _, (Fin.snoc_init_self σ).symm⟩
    cases s <;> simp [stateSum, height_snoc]
  · intro σ
    cases hσ : σ (Fin.last n) <;> simp [stateSum, hσ]
  · simp

/-- A crossing carries a tower on, for any name of its kernel. -/
theorem built_crossing_eq {n m : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {K : KernelModels.Valued (N := N) w (m + 2)} (h : Built hN δ n word K) (hm : m + 2 < N)
    (hδ : δ.HasCrossingCones) (b : Bool) (i : Fin (m + 1))
    {R : ∀ (_ : m + 2 ≤ N) (hc : m + 2 ≤ N),
      DerivedCategory ((chartDiagram hm.le 2 w).prod (chartDiagram hc 2 w)).Modules}
    (hR : ∀ hb hc, R hb hc = unorientedCrossingKernel w hc (crossingType false false (!b)) i) :
    Built hN δ (n + 1)
      (fun σ => word (Fin.init σ) ++
        [.inr ((bif σ (Fin.last n) then !b else b, σ (Fin.last n)), i.val)])
      (followed hm.le K R) := by
  obtain rfl : R = fun _ hc => unorientedCrossingKernel w hc (crossingType false false (!b)) i :=
    funext fun hb => funext (hR hb)
  exact built_crossing hN h hm hδ b i

/-- The empty diagram has one piece. -/
theorem built_nil :
    Built hN δ 0 (fun _ => [])
      (fun ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w)) := by
  intro hm
  generalize hle : hm.le = h
  obtain rfl : h = Nat.zero_le N := rfl
  let _ := wordOrder 0
  obtain ⟨e⟩ := nonempty_transform_flatKernel_nil w (N := N)
  let B := DerivedCategory.Q.objPreimage (pointUnit w N)
  let π : DerivedCategory.Q.obj B ≅ pointUnit w N := DerivedCategory.Q.objObjPreimageIso _
  refine ⟨B, ⟨{ tower := SplitTower.single (Fin 0 → Bool) B
                last := fun _ => rfl
                pieceIso := fun x => π ≪≫
                  ((shiftFunctorZero' _ (-KernelModels.height x)
                    (by simp [KernelModels.height])).app _).symm
                support := fun x y h => (h (SplitTower.component_single _ B x y)).elim
                edge := fun _ _ h _ => h.choose.elim0 }⟩, ⟨π ≪≫ e.symm⟩⟩

/-- The value of no layer carries a tower. -/
theorem built_one {k : ℕ} (hk : k = 0)
    (e : (∀ (ha : k ≤ N) (hb : k ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) =
        KernelModels.Valued (N := N) w k) :
    Built hN δ 0 (fun _ => [])
      (_root_.cast e fun ha _ =>
        (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w)) := by
  subst hk
  exact built_nil hN

variable {hN} in
/-- Renaming both rows of a value keeps what it does to towers. -/
theorem built_followed_cast {n n' : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {word' : (Fin n' → Bool) → List LayerStep} {a a' b b' : ℕ} (ea : a = a') (eb : b = b')
    {y : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (hy : ∀ K : KernelModels.Valued (N := N) w a, Built hN δ n word K → ∀ ha : a < N,
      Built hN δ n' word' (followed ha.le K y))
    {K : KernelModels.Valued (N := N) w a'} (h : Built hN δ n word K) (ha : a' < N) :
    Built hN δ n' word' (followed ha.le K
      (_root_.cast (congrArg₂ (fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
        DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) ea eb) y)) := by
  subst ea eb
  exact hy K h ha

/-- The smoothing of a crossing is the layer of its state. -/
theorem smoothing_eq_layerStep (i : ℕ) (s x y o : Bool) :
    (Sum.inr ((bif s then !!o else !o, s), i) : LayerStep) =
      layerStep i s (.inr (.inr (.inr (x, y, o)))) := by
  cases s <;> cases o <;> rfl

/-- The composition of the values of layers, where the row between them fits. -/
theorem conv_eq_kernelComp {a b c : ℕ} (hb : b ≤ N)
    (Q : ∀ (hn : b ≤ N) (hc : c ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules)
    (P : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    (fun ha hc => if hb : b ≤ N then
      letI := wordOrder b
      ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
        (Q hb hc)).obj (P ha hb) else 0) = fun ha hc => kernelComp (Q hb hc) (P ha hb) :=
  funext fun _ => funext fun _ => dif_pos hb

/-- The value of a sequence of layers, from its first layer. -/
theorem layersKernel_cons
    (T : ∀ (_ : Fin 4) (a : ℕ) (ha₂ : a + 2 ≤ N) (_ : Fin (a + 1)),
      DerivedCategory ((chartDiagram ha₂ 2 w).prod (chartDiagram ha₂ 2 w)).Modules)
    {u : List Bool} {l : TangleLayer} {ls : List TangleLayer} (h : IsTanglePath u (l :: ls) [])
    (hm : (l.cod opposite PEmpty.elim).length ≤ N) :
    layersKernel w T u (l :: ls) [] h = _root_.cast
      (congrArg (KernelModels.Valued (N := N) w) (congrArg List.length h.1).symm)
      (followed hm (layersKernel w T _ ls [] h.2) (TangleDiagram.layerValue
        (K := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
          DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
        (fun _ i ha ha₂ => capKernel w ha ha₂ i) (fun _ i ha₂ ha => cupKernel w ha₂ ha i)
        (fun l a i ha₂ _ => T l a ha₂ i) l)) :=
  congrArg (_root_.cast _) (conv_eq_kernelComp (a := ([] : List Bool).length) hm _ _)

/-- **The tower over the states of a sequence of layers.** -/
theorem built_layersKernel (hδ : δ.HasCrossingCones) :
    ∀ (u : List Bool) (ls : List TangleLayer) (h : IsTanglePath u ls []),
      (∀ l ∈ ls, (l.cod opposite PEmpty.elim).length < N) →
        Built (m := u.length) hN δ (crossings ls) (fun σ => stateWord ls (bit σ))
          (layersKernel w (fun l _ ha₂ i => unorientedCrossingKernel (N := N) w ha₂ l i) u ls [] h)
    := by
  intro u ls
  induction ls generalizing u with
  | nil =>
    intro h _
    simp only [layersKernel, TangleDiagram.pathValue]
    exact built_one hN (congrArg List.length (h : u = [])) _
  | cons l ls ih =>
    intro h hw
    have hm : (l.cod opposite PEmpty.elim).length < N := hw l (by simp)
    have hK := ih _ h.2 fun l' hl' => hw l' (by simp [hl'])
    rw [layersKernel_cons _ h hm.le]
    refine Built.cast hN (congrArg List.length h.1).symm ?_
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    · have e : crossings ((p, .inr (.inl x), q) :: ls) = crossings ls := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_followed_cast
        (TangleDiagram.length_append_nil p q).symm
        (TangleDiagram.length_append_pair p q (opposite x) x).symm
        (fun K hK ha => built_flat hN hK (.inl (false, p.length)) ha _ fun hn hc =>
          ⟨eqToIso (layerKernel_cap w (Nat.le_add_right _ _) hn hc)⟩) hK hm)
      simp only [stateWord, layerStep]
      rw [stateWord_congr ls fun k hk => ?_]
      simp [bit, hk, e]
    · have e : crossings ((p, .inr (.inr (.inl x)), q) :: ls) = crossings ls := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_followed_cast
        (TangleDiagram.length_append_pair p q x (opposite x)).symm
        (TangleDiagram.length_append_nil p q).symm
        (fun K hK ha => built_flat hN hK (.inl (true, p.length)) ha _ fun hn hc =>
          ⟨eqToIso (layerKernel_cup w (Nat.le_add_right _ _) hn hc)⟩) hK hm)
      simp only [stateWord, layerStep]
      rw [stateWord_congr ls fun k hk => ?_]
      simp [bit, hk, e]
    · have e : crossings ((p, .inr (.inr (.inr (x, y, o))), q) :: ls) = crossings ls + 1 := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_followed_cast
        (TangleDiagram.length_append_pair p q y x).symm
        (TangleDiagram.length_append_pair p q x y).symm
        (fun K hK ha => built_crossing_eq hN hK ha hδ (!o) ⟨p.length, by omega⟩
          fun hb hc => (unorientedCrossingKernel_crossingType w hc _ _ _ _).trans
            ((congrArg (fun c => unorientedCrossingKernel w hc (crossingType false false c) _)
              (Bool.not_not o)).trans (unorientedCrossingKernel_crossingType w hc _ _ _ _)).symm) hK
                hm)
      simp only [stateWord, smoothing_eq_layerStep (x := x) (y := y)]
      rw [stateWord_congr ls fun k hk => ?_]
      · congr 2
        simp [bit, e, Fin.last]
      · simp [bit, hk, e, hk.trans (Nat.lt_succ_self _), Fin.init]

/-- **The tower over the states of a diagram without ends.** -/
theorem built_unorientedKernel (hδ : δ.HasCrossingCones) (D : TangleDiagram [] [])
    (hD : D.width < N) :
    Built hN δ (crossings D.1) (fun σ => stateWord D.1 (bit σ))
      (fun ha hb => unorientedKernel (u := []) w D N ha hb : KernelModels.Valued (N := N) w 0) := by
  refine built_layersKernel hN hδ [] D.1 D.2 fun l hl => lt_of_le_of_lt ?_ hD
  exact le_max_of_le_right (List.le_max_of_le (List.mem_map_of_mem hl) le_rfl)

end KernelCalculus.KhovanovStudies.KernelTransform

end
