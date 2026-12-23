/-
The edges at a crossing are large on the rows of the layers, checked cheaply.
-/
import Canon.Lemmas.Diagram.StepEdges
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.EdgeLarge
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RowObjects

/-!
# The edges at a crossing on the rows

As in `Kh/EdgeLargeRows`: if the crossing kernel next to a map `δ` of the two resolutions exchanges
the dots at the places of the crossing, and the vertical resolution keeps them, the edge by `δ`
kills only what their sum kills, or reaches all that it reaches.  The maps of rows are compared
with transforms through predicates on functors and natural maps that are variables, so that the
kernel does not unfold transforms.

## Main definitions

* `KernelCalculus.KhovanovStudies.KernelModels.transformMap`,
  `KernelCalculus.KhovanovStudies.KernelModels.crossingStepEvalIso`
* `KernelCalculus.KhovanovStudies.KernelModels.IsConjugateAt`: a map of rows is the conjugate of one of
  transforms.

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.isConjugateAt_trans`
* `KernelCalculus.KhovanovStudies.KernelModels.ker_crossingEdge_le`, `range_crossingEdge_le`
-/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

/-- A factorisation of a natural morphism behind a map passes to isomorphic objects. -/
theorem exists_app_eq_comp_of_iso {C : Type*} [Category* C] {S : C ⥤ C} (τ : 𝟭 C ⟶ S)
    {X X' Z Z' : C} (e : X ≅ Z) (e' : X' ≅ Z') {f : Z ⟶ Z'} {η : X ⟶ X'}
    (hη : η = e.hom ≫ f ≫ e'.inv) (h : ∃ g, τ.app Z = f ≫ g) : ∃ g, τ.app X = η ≫ g := by
  obtain ⟨g, hg⟩ := h
  refine ⟨e'.hom ≫ g ≫ S.map e.inv, ?_⟩
  have hn := τ.naturality e.inv
  simp only [Functor.id_map, Functor.id_obj] at hn
  rw [hη, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc f, ← hg, ← hn,
    Iso.hom_inv_id_assoc]

/-- A factorisation of a natural morphism in front of a map passes to isomorphic objects. -/
theorem exists_app_eq_map_of_iso {C : Type*} [Category* C] {S : C ⥤ C} (τ : 𝟭 C ⟶ S)
    {X X' Z Z' : C} (e : X ≅ Z) (e' : X' ≅ Z') {f : Z ⟶ Z'} {η : X ⟶ X'}
    (hη : η = e.hom ≫ f ≫ e'.inv) (h : ∃ g, τ.app Z' = g ≫ S.map f) :
    ∃ g, τ.app X' = g ≫ S.map η := by
  obtain ⟨g, hg⟩ := h
  refine ⟨e'.hom ≫ g ≫ S.map e.inv, ?_⟩
  have hn := τ.naturality e'.inv
  simp only [Functor.id_map, Functor.id_obj] at hn
  rw [hη, S.map_comp, S.map_comp, Category.assoc, Category.assoc, ← Category.assoc (S.map e.inv),
    ← S.map_comp, Iso.inv_hom_id, S.map_id, Category.id_comp, ← Category.assoc g, ← hg, ← hn,
    Iso.hom_inv_id_assoc]

section Functors

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {R : Type u₁} [Category.{v₁} R] {D : Type u₂} [Category.{v₂} D] {D' : Type u₃}
  [Category.{v₃} D']

/-- A natural morphism at the values of a functor factors behind a map out of it. -/
def FactorsBehindAt {S : D' ⥤ D'} (τ : 𝟭 D' ⟶ S) {G G' : D ⥤ D'} (φ : G ⟶ G') (Y : D) : Prop :=
  ∃ g, τ.app (G.obj Y) = φ.app Y ≫ g

/-- A natural morphism at the values of a functor factors in front of a map into it. -/
def FactorsBeforeAt {S : D' ⥤ D'} (τ : 𝟭 D' ⟶ S) {G G' : D ⥤ D'} (φ : G ⟶ G') (Y : D) : Prop :=
  ∃ g, τ.app (G'.obj Y) = g ≫ S.map (φ.app Y)

/-- A map between values of two functors is, after a third, the conjugate of a natural map. -/
def IsConjugateAt {F F' : R ⥤ R} {E : R ⥤ D'} {E₀ : R ⥤ D} {U U' : D ⥤ D'} (e : F ⋙ E ≅ E₀ ⋙ U)
    (e' : F' ⋙ E ≅ E₀ ⋙ U') (φ : U ⟶ U') {Y : R} (η : F.obj Y ⟶ F'.obj Y) : Prop :=
  E.map η = e.hom.app Y ≫ φ.app (E₀.obj Y) ≫ e'.inv.app Y

variable {F F' : R ⥤ R} {E : R ⥤ D'} {E₀ : R ⥤ D} {U U' : D ⥤ D'} {e : F ⋙ E ≅ E₀ ⋙ U}
  {e' : F' ⋙ E ≅ E₀ ⋙ U'} {φ : U ⟶ U'} {S : D' ⥤ D'} {τ : 𝟭 D' ⟶ S} {Y : R}
  {η : F.obj Y ⟶ F'.obj Y}

/-- A factorisation of a natural morphism behind a map passes to a conjugate map. -/
theorem IsConjugateAt.exists_eq_comp (hη : IsConjugateAt e e' φ η)
    (h : FactorsBehindAt τ φ (E₀.obj Y)) : ∃ g, τ.app (E.obj (F.obj Y)) = E.map η ≫ g :=
  exists_app_eq_comp_of_iso τ (e.app Y) (e'.app Y) hη h

/-- A factorisation of a natural morphism in front of a map passes to a conjugate map. -/
theorem IsConjugateAt.exists_eq_map (hη : IsConjugateAt e e' φ η)
    (h : FactorsBeforeAt τ φ (E₀.obj Y)) :
    ∃ g, τ.app (E.obj (F'.obj Y)) = g ≫ S.map (E.map η) :=
  exists_app_eq_map_of_iso τ (e.app Y) (e'.app Y) hη h

/-- Two maps correspond under equalities of their ends. -/
def CorrespondUnder {C : Type u₁} [Category.{v₁} C] {T T' U U' : C} (h : T = U) (h' : T' = U')
    (ψ : T ⟶ T') (φ : U ⟶ U') : Prop :=
  ψ ≫ eqToHom h' = eqToHom h ≫ φ

/-- A natural map of functors of families whose component at one place is compared with transforms
is the conjugate of the transform, after the transports along equalities of the transforms. -/
theorem isConjugateAt_trans {T T' : D ⥤ D'} {t : F ⟶ F'} {ψ : T ⟶ T'} {e : F ⋙ E ≅ E₀ ⋙ T}
    {e' : F' ⋙ E ≅ E₀ ⋙ T'} {h : T = U} {h' : T' = U'} (hk : CorrespondUnder h h' ψ φ)
    (h₀ : Functor.whiskerRight t E ≫ e'.hom = e.hom ≫ Functor.whiskerLeft E₀ ψ) (Y : R) :
    IsConjugateAt (e ≪≫ Functor.isoWhiskerLeft E₀ (eqToIso h))
      (e' ≪≫ Functor.isoWhiskerLeft E₀ (eqToIso h')) φ (t.app Y) := by
  subst h h'
  unfold CorrespondUnder at hk
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hk
  subst hk
  have h₁ := NatTrans.congr_app h₀ Y
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h₁
  simp [IsConjugateAt, ← reassoc_of% h₁]

end Functors

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The morphism of the unit direction at a place. -/
@[reducible] def placeTheta {n : ℕ} (hn : n < N) (a : ℕ) :=
  directionTheta hn 2 w (Pi.single a 1)

variable {w}

/-- The dots at two neighbouring places add up to the difference of their morphisms, up to
sign. -/
theorem rowDot_add_apply {n : ℕ} (i : ℕ) (X : RowCategory w N n) (h : PLift (n < N)) :
    ((rowDot w N n i).app X + (rowDot w N n (i + 1)).app X) h =
      ((-1 : ℤ) ^ i) • (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X h) := by
  show ((-1 : ℤ) ^ i) • (placeTheta w h.down i).app (X h) +
    ((-1 : ℤ) ^ (i + 1)) • (placeTheta w h.down (i + 1)).app (X h) = _
  rw [NatTrans.app_sub, smul_sub, pow_succ, mul_neg_one, neg_smul, sub_eq_add_neg]

/-- The sum of two dots factors behind a map if it does on the rows that fit. -/
theorem exists_rowDot_add_eq_comp {n : ℕ} (i : ℕ) {X X' : RowCategory w N n} (η : X ⟶ X')
    (h : ∀ h : PLift (n < N), ∃ g, (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X h) =
      η h ≫ g) :
    ∃ g : X' ⟶ (rowShift w N n).obj X,
      (rowDot w N n i).app X + (rowDot w N n (i + 1)).app X = η ≫ g := by
  choose g hg using h
  refine ⟨fun h' => ((-1 : ℤ) ^ i) • g h', funext fun h' => ?_⟩
  show _ = η h' ≫ (((-1 : ℤ) ^ i) • g h')
  rw [rowDot_add_apply, hg h', Preadditive.comp_zsmul]

/-- The sum of two dots factors in front of a map if it does on the rows that fit. -/
theorem exists_rowDot_add_eq_map {n : ℕ} (i : ℕ) {X X' : RowCategory w N n} (η : X ⟶ X')
    (h : ∀ h : PLift (n < N), ∃ g,
      (placeTheta w h.down i - placeTheta w h.down (i + 1)).app (X' h) =
        g ≫ (rowDotShift w N n h).map (η h)) :
    ∃ g : X' ⟶ (rowShift w N n).obj X,
      (rowDot w N n i).app X' + (rowDot w N n (i + 1)).app X' = g ≫ (rowShift w N n).map η := by
  choose g hg using h
  refine ⟨fun h' => ((-1 : ℤ) ^ i) • g h', funext fun h' => ?_⟩
  show _ = (((-1 : ℤ) ^ i) • g h') ≫ (rowDotShift w N n h').map (η h')
  rw [rowDot_add_apply, hg h', Preadditive.zsmul_comp]

/-- The sum of additive functors to modules is additive on maps. -/
theorem ofHom_lmap_map_add {C : Type*} [Category* C] [Preadditive C] {I : Type}
    [DecidableEq I] (F : I → C ⥤ ModuleCat.{0} ℂ) (hF : ∀ i, (F i).Additive) {X Y : C}
    (f g : X ⟶ Y) :
    ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map (f + g)).hom) =
      ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map f).hom) +
        ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map g).hom) := by
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext ℂ fun p => LinearMap.ext fun v => ?_)
  have := hF p
  simp [Functor.map_add]

/-- The total cohomology at the point is additive. -/
instance totalValue_additive : (totalValue w N).Additive where
  map_add {_ _ f g} :=
    ofHom_lmap_map_add (fun p : ℤ × ℤ => pointPiece w N p.1 p.2) (fun _ => inferInstance) f g

/-- The values of the words of layers are additive. -/
instance layerFunctors_along_additive (hN : 0 < N) : ∀ (B : List LayerStep) (n : ℕ),
    ((layerFunctors w hN).along B n).Additive
  | [], 0 => ⟨fun {_ _ f g} => (totalValue w N).map_add (f := f ⟨hN⟩) (g := g ⟨hN⟩)⟩
  | [], _ + 1 => ⟨fun {_ _ _ _} => ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Subsingleton.elim (α := PUnit) _ _)⟩
  | s :: B, n => by
    have := layerFunctors_along_additive hN B (afterLayer s n)
    exact inferInstanceAs (layerStepFunctor w N s n ⋙ (layerFunctors w hN).along B _).Additive

section Transform

/-- A map of kernels gives a map of their transforms. -/
def transformMap {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    {K L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (g : K ⟶ L) : kernelTransform w K ⟶ kernelTransform w L :=
  letI := wordOrder a
  (fourierMukai (chartDiagram ha 2 w) (chartDiagram hb 2 w)).map g

variable {n : ℕ} {hn : n + 2 ≤ N} {Y : DerivedCategory (chartDiagram hn 2 w).Modules}
  {θ θ' : 𝟭 (DerivedCategory (chartDiagram hn 2 w).Modules) ⟶ dotShift hn 2 w}
  {K A B : DerivedCategory (crossingProduct hn 2 w).Modules}

/-- **The difference of the dots factors behind a map of kernels**, after a kernel that exchanges
the dots and out of one that keeps them. -/
theorem factorsBehindAt_transformMap {q : K ⟶ A} {δ : A ⟶ B} {h : B ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk q δ h ∈ distTriang _)
    (hK : TransformsDot hn 2 w K θ θ' Y ∧ TransformsDot hn 2 w K θ' θ Y)
    (hA : TransformsDot hn 2 w A θ θ Y) (hA' : TransformsDot hn 2 w A θ' θ' Y) :
    FactorsBehindAt (θ - θ') (transformMap δ) Y :=
  exists_app_eq_map_comp hT hK.1 hK.2 hA hA'

/-- **The difference of the dots factors in front of a map of kernels**, into a kernel that keeps
the dots and before one that exchanges them. -/
theorem factorsBeforeAt_transformMap {δ : A ⟶ B} {j : B ⟶ K} {h : K ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk δ j h ∈ distTriang _)
    (hK : TransformsDot hn 2 w K θ θ' Y ∧ TransformsDot hn 2 w K θ' θ Y)
    (hB : TransformsDot hn 2 w B θ θ Y) (hB' : TransformsDot hn 2 w B θ' θ' Y) :
    FactorsBeforeAt (θ - θ') (transformMap δ) Y :=
  exists_app_eq_comp_map hT hK.1 hK.2 hB hB'

end Transform

variable {m i : ℕ}

variable (w) in
/-- The kernel of a resolved layer at a crossing is that of the resolution. -/
theorem layerKernel_crossing {h : m + 2 ≤ N} (hi : i < m + 1) (b e : Bool) :
    layerKernel w N (.inr ((b, e), i)) (m + 2) h h = resolutionKernel w h b e ⟨i, hi⟩ :=
  layerKernel_resolution w b e (Nat.le_of_lt_succ hi) h

variable (w) in
/-- A resolved layer at a crossing acts on a row that fits by the transform of its kernel. -/
def crossingStepEvalIso (hi : i < m + 1) (b e : Bool) (hm : m + 2 < N) :
    layerStepFunctor w N (.inr ((b, e), i)) (m + 2) ⋙ rowEval w N (m + 2) hm ≅
      rowEval w N (m + 2) hm ⋙ kernelTransform w (resolutionKernel w hm.le b e ⟨i, hi⟩) :=
  layerStepEvalIso w N (.inr ((b, e), i)) hm hm ≪≫ Functor.isoWhiskerLeft _
    (eqToIso (congrArg (fun K => kernelTransform w K) (layerKernel_crossing w hi b e)))

variable (hN : 0 < N) (hi : i < m + 1) {B : List LayerStep}
  {Y : RowCategory w N (m + 2)}

/-- **An edge out of the vertical resolution is large**: it kills only what the sum of the two dots
above the crossing kills. -/
theorem ker_crossingEdge_le
    {η : (layerStepFunctor w N (.inr ((false, false), i)) (m + 2)).obj Y ⟶
      (layerStepFunctor w N (.inr ((true, true), i)) (m + 2)).obj Y}
    {δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le false false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le true true ⟨i, hi⟩}
    (hη : ∀ hm : m + 2 < N, IsConjugateAt (crossingStepEvalIso w hi false false hm)
      (crossingStepEvalIso w hi true true hm) (transformMap (δ hm)) η)
    {K : ∀ hm : m + 2 < N, DerivedCategory (crossingProduct hm.le 2 w).Modules}
    {q : ∀ hm, K hm ⟶ resolutionKernel w hm.le false false ⟨i, hi⟩}
    {p : ∀ hm, resolutionKernel w hm.le true true ⟨i, hi⟩ ⟶ (K hm)⟦(1 : ℤ)⟧}
    (hT : ∀ hm, Triangle.mk (q hm) (δ hm) (p hm) ∈ distTriang _)
    (hK : ∀ hm, TransformsDot hm.le 2 w (K hm) (placeTheta w hm i) (placeTheta w hm (i + 1))
        (Y ⟨hm⟩) ∧ TransformsDot hm.le 2 w (K hm) (placeTheta w hm (i + 1)) (placeTheta w hm i)
        (Y ⟨hm⟩))
    (hA : ∀ (hm : m + 2 < N) (a : ℕ), TransformsDot hm.le 2 w
      (resolutionKernel w hm.le false false ⟨i, hi⟩) (placeTheta w hm a) (placeTheta w hm a)
      (Y ⟨hm⟩)) :
    LinearMap.ker (((layerFunctors w hN).along B (m + 2)).map η).hom ≤
      LinearMap.ker
        ((layerFunctors w hN).dotEnd (.inr ((false, false), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((false, false), i) :: B) Y (B.length, i + 1)) := by
  obtain ⟨g, hg⟩ := exists_rowDot_add_eq_comp i η fun hm => (hη hm.down).exists_eq_comp
    (factorsBehindAt_transformMap (hT hm.down) (hK hm.down) (hA hm.down i) (hA hm.down (i + 1)))
  rw [StepFunctors.dotEnd_cons _ B Y le_rfl, StepFunctors.dotEnd_cons _ B Y le_rfl]
  exact StepFunctors.ker_map_le_ker_dotEnd_add (F := layerFunctors w hN) B hg

/-- **An edge into the vertical resolution is large**: it reaches all that the sum of the two dots
above the crossing reaches. -/
theorem range_crossingEdge_le
    {η : (layerStepFunctor w N (.inr ((true, false), i)) (m + 2)).obj Y ⟶
      (layerStepFunctor w N (.inr ((false, true), i)) (m + 2)).obj Y}
    {δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le true false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le false true ⟨i, hi⟩}
    (hη : ∀ hm : m + 2 < N, IsConjugateAt (crossingStepEvalIso w hi true false hm)
      (crossingStepEvalIso w hi false true hm) (transformMap (δ hm)) η)
    {K : ∀ hm : m + 2 < N, DerivedCategory (crossingProduct hm.le 2 w).Modules}
    {j : ∀ hm, resolutionKernel w hm.le false true ⟨i, hi⟩ ⟶ K hm}
    {p : ∀ hm, K hm ⟶ (resolutionKernel w hm.le true false ⟨i, hi⟩)⟦(1 : ℤ)⟧}
    (hT : ∀ hm, Triangle.mk (δ hm) (j hm) (p hm) ∈ distTriang _)
    (hK : ∀ hm, TransformsDot hm.le 2 w (K hm) (placeTheta w hm i) (placeTheta w hm (i + 1))
        (Y ⟨hm⟩) ∧ TransformsDot hm.le 2 w (K hm) (placeTheta w hm (i + 1)) (placeTheta w hm i)
        (Y ⟨hm⟩))
    (hB : ∀ (hm : m + 2 < N) (a : ℕ), TransformsDot hm.le 2 w
      (resolutionKernel w hm.le false true ⟨i, hi⟩) (placeTheta w hm a) (placeTheta w hm a)
      (Y ⟨hm⟩)) :
    LinearMap.range
        ((layerFunctors w hN).dotEnd (.inr ((false, true), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((false, true), i) :: B) Y (B.length, i + 1)) ≤
      LinearMap.range (((layerFunctors w hN).along B (m + 2)).map η).hom := by
  obtain ⟨g, hg⟩ := exists_rowDot_add_eq_map i η fun hm => (hη hm.down).exists_eq_map
    (factorsBeforeAt_transformMap (hT hm.down) (hK hm.down) (hB hm.down i) (hB hm.down (i + 1)))
  rw [StepFunctors.dotEnd_cons _ B Y le_rfl, StepFunctors.dotEnd_cons _ B Y le_rfl]
  exact StepFunctors.range_dotEnd_add_le_range_map (F := layerFunctors w hN) B hg

end KernelCalculus.KhovanovStudies.KernelModels

end
