/-
The edges between the layers of the two resolutions of a crossing, checked cheaply.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.Glue
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.EdgeRows
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.RowGrading
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelShift.Dots

/-!
# The edges between the layers of the two resolutions of a crossing

Maps of the kernels of the two resolutions of a crossing give a natural map between the functors of
the two layers that keeps the shift, and so maps between the values of the words over them.  These
commute with the dots above, keep the shift and the degrees, and are edges of Khovanov's cube if
the maps of the kernels have the unoriented kernels of the crossings as cones and the kernels
exchange the dots.  The results are those of `Kh/LayerEdges`, with the comparisons of transforms
made on functors that are variables, so that the kernel does not unfold the transforms.

## Main definitions

* `KernelCalculus.KhovanovStudies.KernelModels.CommutesAt`: a map of functors that keep a shift keeps
  it at an object.
* `KernelCalculus.KhovanovStudies.KernelModels.layerStepEdge`,
  `KernelCalculus.KhovanovStudies.KernelModels.layerEdge`

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.layerStepEdge_app`,
  `KernelCalculus.KhovanovStudies.KernelModels.layerEdge_shift`
* `KernelCalculus.KhovanovStudies.KernelModels.exists_hasCrossingCones`
* `KernelCalculus.KhovanovStudies.KernelModels.isLayerEdges_layerEdge`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Diagram

open CautisKamnitzer KernelCalculus.CautisKamnitzer KhovanovStudies.KernelShift
  KernelCalculus.KhovanovStudies.KernelShift

open ZeroObject

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

section Guard

variable {A B : Type*} [Category* A] [Category* B] [HasZeroObject B] {p : Prop} [Decidable p]
  {F G : p → A ⥤ B}

/-- Maps under the condition give a map of the functors that vanish otherwise. -/
def guardedMap (g : ∀ h, F h ⟶ G h) : guardedFunctor p F ⟶ guardedFunctor p G :=
  if h : p then (guardedFunctorIso h).hom ≫ g h ≫ (guardedFunctorIso h).inv
  else eqToHom ((dif_neg h : guardedFunctor p F = (Functor.const A).obj (0 : B)).trans
    (dif_neg h : guardedFunctor p G = (Functor.const A).obj (0 : B)).symm)

theorem guardedMap_comp_iso (g : ∀ h, F h ⟶ G h) (h : p) (X : A) :
    (guardedMap g).app X ≫ (guardedFunctorIso h).hom.app X =
      (guardedFunctorIso h).hom.app X ≫ (g h).app X := by
  rw [guardedMap, dif_pos h]
  simp

/-- A map of functors commutes at `X` with isomorphisms by which they keep a shift. -/
def CommutesAt {A B : Type*} [Category* A] [Category* B] {S : A ⥤ A} {T : B ⥤ B} {F G : A ⥤ B}
    (eF : S ⋙ F ≅ F ⋙ T) (eG : S ⋙ G ≅ G ⋙ T) (τ : F ⟶ G) (X : A) : Prop :=
  τ.app (S.obj X) ≫ eG.hom.app X = eF.hom.app X ≫ T.map (τ.app X)

/-- It commutes with endofunctors as the maps under the condition do. -/
theorem guardedMap_comm [HasZeroMorphisms B] {S : A ⥤ A} {T : B ⥤ B}
    [T.PreservesZeroMorphisms] (g : ∀ h, F h ⟶ G h) (eF : ∀ h, S ⋙ F h ≅ F h ⋙ T)
    (eG : ∀ h, S ⋙ G h ≅ G h ⋙ T) (X : A) (hg : ∀ h, CommutesAt (eF h) (eG h) (g h) X) :
    CommutesAt (guardedFunctorCommIso eF) (guardedFunctorCommIso eG) (guardedMap g) X := by
  unfold CommutesAt at hg ⊢
  by_cases h : p
  · rw [guardedMap, dif_pos h, guardedFunctorCommIso_eq eG h, guardedFunctorCommIso_eq eF h]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom,
      Category.assoc, Functor.map_comp, Iso.inv_hom_id_app_assoc]
    rw [reassoc_of% hg h]
    simp [← Functor.map_comp]
  · refine IsZero.eq_of_tgt ?_ _ _
    have : guardedFunctor p G = (Functor.const A).obj 0 := dif_neg h
    rw [this]
    exact T.map_isZero (isZero_zero B)

/-- A family of maps commutes with families of isomorphisms if each of its maps does. -/
theorem commutesAt_pi' {I A : Type*} [Category* A] {C : I → Type*} [∀ i, Category* (C i)]
    {S : A ⥤ A} {T : ∀ i, C i ⥤ C i} {F G : ∀ i, A ⥤ C i} {eF : ∀ i, S ⋙ F i ≅ F i ⋙ T i}
    {eG : ∀ i, S ⋙ G i ≅ G i ⋙ T i} {τ : ∀ i, F i ⟶ G i} {X : A}
    (h : ∀ i, CommutesAt (eF i) (eG i) (τ i) X) :
    CommutesAt (T := Functor.pi T) (F := Functor.pi' F) (G := Functor.pi' G) (NatIso.pi' eF)
      (NatIso.pi' eG) (NatTrans.pi' τ) X :=
  funext h

/-- A map that keeps a shift at one place of a family keeps that of the family. -/
theorem commutesAt_piEvalCommIso {I : Type*} {C : I → Type*} [∀ i, Category* (C i)] {D : Type*}
    [Category* D] {S : ∀ i, C i ⥤ C i} (i : I) {F G : C i ⥤ D} {T : D ⥤ D}
    {eF : S i ⋙ F ≅ F ⋙ T} {eG : S i ⋙ G ≅ G ⋙ T} {τ : F ⟶ G} {X : ∀ i, C i}
    (h : CommutesAt eF eG τ (X i)) :
    CommutesAt (S := Functor.pi S) (piEvalCommIso i eF) (piEvalCommIso i eG)
      (Functor.whiskerLeft (Pi.eval C i) τ) X :=
  h

/-- An isomorphism in the first place of a bifunctor is natural there. -/
theorem commutesAt_appRight {A B C : Type*} [Category* A] [Category* B] [Category* C] {S : B ⥤ B}
    {F : A ⥤ B ⥤ C} {T : C ⥤ C}
    (e : F ⋙ (Functor.whiskeringLeft B B C).obj S ≅ F ⋙ (Functor.whiskeringRight B C C).obj T)
    {x y : A} (g : x ⟶ y) (X : B) : CommutesAt (e.appRight x) (e.appRight y) (F.map g) X :=
  NatTrans.congr_app (e.hom.naturality g) X

/-- A component of a map of families of functors under the condition. -/
theorem guardedPi_hom {I : Type*} {C : I → Type*} [∀ i, Category* (C i)] [∀ i, HasZeroObject (C i)]
    {F G : ∀ i, p → A ⥤ C i} (g : ∀ i h, F i h ⟶ G i h) (i : I) (h : p) :
    Functor.whiskerRight (NatTrans.pi' fun i => guardedMap (g i) :
        Functor.pi' (fun i => guardedFunctor p (F i)) ⟶
          Functor.pi' fun i => guardedFunctor p (G i)) (Pi.eval C i) ≫
        (Functor.pi'CompEval (fun i => guardedFunctor p (G i)) i ≪≫ guardedFunctorIso h).hom =
      (Functor.pi'CompEval (fun i => guardedFunctor p (F i)) i ≪≫ guardedFunctorIso h).hom ≫
        g i h := by
  ext X
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
    ((guardedMap_comp_iso (g i) h X).trans (congrArg (· ≫ _) (Category.id_comp _).symm))

end Guard

variable {w : Fin 2 → ℤ} {N : ℕ}

section Along

universe u₀ v₀ v₁ u₁

variable {K : Type u₀} [CommRing K] {C : ℕ → Type u₁} [∀ n, Category.{v₀} (C n)]
  {F : LayerFunctors.{u₀, v₀, v₁} K C} {σ τ : (Bool × Bool) × ℕ} {B : List LayerStep} {k : ℕ}

/-- It commutes with the dots above. -/
theorem edgeAlong_above (η : F.step (.inr σ) k ⟶ F.step (.inr τ) k) {t : ℕ} (a : ℕ)
    (ht : t ≤ B.length) (Y : C k) :
    (Functor.whiskerRight η (F.along B k)).app Y ≫ (F.dotAt (.inr τ :: B) k (t, a)).app Y =
      (F.dotAt (.inr σ :: B) k (t, a)).app Y ≫ (Functor.whiskerRight η (F.along B k)).app Y := by
  rw [F.dotAt_above _ B k a ht, F.dotAt_above _ B k a ht]
  exact (F.dotAt B k (t, a)).naturality (η.app Y)

/-- It keeps the shift if the map of the layers does. -/
theorem edgeAlong_shift (η : F.step (.inr σ) k ⟶ F.step (.inr τ) k) (Y : C k)
    (h : η.app ((F.shift k).obj Y) ≫ (F.stepShift (.inr τ) k).hom.app Y =
      (F.stepShift (.inr σ) k).hom.app Y ≫ (F.shift k).map (η.app Y)) :
    (Functor.whiskerRight η (F.along B k)).app ((F.shift k).obj Y) ≫
        (F.alongShift (.inr τ :: B) k).hom.app Y =
      (F.alongShift (.inr σ :: B) k).hom.app Y ≫ (Functor.whiskerRight η (F.along B k)).app Y := by
  rw [F.alongShift_cons_app, F.alongShift_cons_app]
  show (F.along B k).map (η.app ((F.shift k).obj Y)) ≫
      (F.along B k).map ((F.stepShift (.inr τ) k).hom.app Y) ≫
        (F.alongShift B k).hom.app ((F.step (.inr τ) k).obj Y) =
    ((F.along B k).map ((F.stepShift (.inr σ) k).hom.app Y) ≫
      (F.alongShift B k).hom.app ((F.step (.inr σ) k).obj Y)) ≫ (F.along B k).map (η.app Y)
  refine (((F.along B k).map_comp_assoc _ _ _).symm.trans
    ((congrArg (fun t => (F.along B k).map t ≫ (F.alongShift B k).hom.app _) h).trans ?_))
  refine ((F.along B k).map_comp_assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun t => (F.along B k).map ((F.stepShift (.inr σ) k).hom.app Y) ≫ t)
    ((F.alongShift B k).hom.naturality (η.app Y))

end Along

section Lift

universe u₀ v₀ v₁ u₁

variable {L : Type*} {K : Type u₀} [CommRing K] {C : ℕ → Type u₁} [∀ n, Category.{v₀} (C n)]
  {next : L → ℕ → ℕ} {F : StepFunctors.{u₀, v₀, v₁} K C next} {I : Type*}
  {part : ∀ n, I → ∀ X : C n, Submodule K ((F.value n).obj X)} {M M' : List L} {k : ℕ}

/-- A lifted map keeps the parts if the map does. -/
theorem liftNat_mem_alongPart {e : F.along M k ⟶ F.along M' k}
    (he : ∀ i Y, ∀ v ∈ F.alongPart part M k i Y,
      (e.app Y).hom v ∈ F.alongPart part M' k i Y) :
    ∀ (A : List L) (n : ℕ) (hA : lastRow next A n = k) (i : I) (X : C n),
      ∀ v ∈ F.alongPart part (A ++ M) n i X,
        ((StepFunctors.liftNat (F := F) e A n hA).app X).hom v ∈ F.alongPart part (A ++ M') n i X
  | [], n, hA, i, X, v, hv => by
    obtain rfl : n = k := hA
    exact he i X v hv
  | r :: A, n, hA, i, X, v, hv => liftNat_mem_alongPart he A _ hA i ((F.step r n).obj X) v hv

end Lift

section Transform

variable {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
  {K L : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}

/-- The transform of a map of kernels keeps shifts and twists. -/
theorem transformMap_shift (s m : ℤ) (g : K ⟶ L)
    (X : DerivedCategory (chartDiagram ha 2 w).Modules) :
    CommutesAt (kernelTransformShiftIso w s m K) (kernelTransformShiftIso w s m L)
      (transformMap g) X :=
  letI := wordOrder a
  commutesAt_appRight
    (fourierMukaiObjectTwistShiftIso s m (chartDiagram ha 2 w) (chartDiagram hb 2 w)) g X

/-- Conjugate maps of kernels have conjugate transforms. -/
theorem correspondUnder_transformMap
    {K' L' : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    {g : K ⟶ K'} {γ : L ⟶ L'} (hK : K = L) (hK' : K' = L')
    (hg : g = eqToHom hK ≫ γ ≫ eqToHom hK'.symm) :
    CorrespondUnder (congrArg (fun K => kernelTransform w K) hK)
      (congrArg (fun K => kernelTransform w K) hK') (transformMap g) (transformMap γ) := by
  subst hK hK' hg
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Transform

section Rows

variable {n m : ℕ} {K L : ∀ (hn : n ≤ N) (hm : m ≤ N),
  DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules}

/-- Maps of kernels give maps of the transforms between rows. -/
def rowMap (g : ∀ hn hm, K hn hm ⟶ L hn hm) :
    rowTransform w N n m K ⟶ rowTransform w N n m L :=
  NatTrans.pi' fun h' => guardedMap fun h =>
    Functor.whiskerLeft (rowEval w N n h) (transformMap (g h.le h'.down.le))

/-- A component of the map of transforms between rows. -/
theorem rowMap_comp_evalIso (g : ∀ hn hm, K hn hm ⟶ L hn hm) (hn : n < N) (hm : m < N) :
    Functor.whiskerRight (rowMap g) (rowEval w N m hm) ≫ (rowTransformEvalIso hn hm).hom =
      (rowTransformEvalIso hn hm).hom ≫
        Functor.whiskerLeft (rowEval w N n hn) (transformMap (g hn.le hm.le)) :=
  guardedPi_hom (C := rowModules w N m) _ _ hn

/-- The map of transforms between rows keeps the shift. -/
theorem rowMap_shift (g : ∀ hn hm, K hn hm ⟶ L hn hm) (X : RowCategory w N n) :
    CommutesAt (rowTransformShiftIso K) (rowTransformShiftIso L) (rowMap g) X :=
  commutesAt_pi' fun h' => guardedMap_comm (S := rowShift w N n) (T := rowDotShift w N m h') _ _ _ X
    fun h => commutesAt_piEvalCommIso (S := rowDotShift w N n) ⟨h⟩
      (transformMap_shift 2 (-2) (g h.le h'.down.le) (X ⟨h⟩))

/-- It keeps the shift also for functors and maps given as equal to these. -/
theorem rowMap_shift_of_eq (g : ∀ hn hm, K hn hm ⟶ L hn hm) {m' : ℕ} (hm : m' = m)
    {P Q : RowCategory w N n ⥤ RowCategory w N m'}
    (hP : HEq P (rowTransform w N n m K)) (hQ : HEq Q (rowTransform w N n m L))
    {τ : P ⟶ Q} (hτ : HEq τ (rowMap g))
    {eP : rowShift w N n ⋙ P ≅ P ⋙ rowShift w N m'} (heP : HEq eP (rowTransformShiftIso K))
    {eQ : rowShift w N n ⋙ Q ≅ Q ⋙ rowShift w N m'} (heQ : HEq eQ (rowTransformShiftIso L))
    (X : RowCategory w N n) :
    τ.app ((rowShift w N n).obj X) ≫ eQ.hom.app X =
      eP.hom.app X ≫ (rowShift w N m').map (τ.app X) := by
  subst hm
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hτ
  obtain rfl := eq_of_heq heP
  obtain rfl := eq_of_heq heQ
  exact rowMap_shift g X

end Rows

/-- Maps of the kernels of the two resolutions at the two heights of each crossing. -/
@[reducible] def ResolutionMaps (w : Fin 2 → ℤ) (N : ℕ) : Type 1 :=
  ∀ (a : ℕ) (ha₂ : a + 2 ≤ N) (b : Bool) (i : Fin (a + 1)),
    resolutionKernel w ha₂ b false i ⟶ resolutionKernel w ha₂ (!b) true i

variable (δ : ResolutionMaps w N)

/-- The kernel of a layer over a crossing, on the square of its row. -/
@[reducible]
def crossingLayerKernel (w : Fin 2 → ℤ) (N : ℕ) (σ : (Bool × Bool) × ℕ) (k : ℕ) (hn hm : k ≤ N) :
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules :=
  layerKernel w N (.inr σ) k hn hm

/-- The maps of the kernels of the two layers of a crossing, zero where it does not fit. -/
def layerKernelEdge : ∀ (k i : ℕ) (b : Bool) (hn : k ≤ N) (hm : k ≤ N),
    crossingLayerKernel w N ((b, false), i) k hn hm ⟶
      crossingLayerKernel w N ((!b, true), i) k hn hm
  | 0, _, _, _, _ => 0
  | 1, _, _, _, _ => 0
  | a + 2, i, b, hn, _ =>
    if h : i < a + 1 then
      eqToHom (layerKernel_resolution w b false (Nat.le_of_lt_succ h) hn) ≫ δ a hn b ⟨i, h⟩ ≫
        eqToHom (layerKernel_resolution w (!b) true (Nat.le_of_lt_succ h) hn).symm
    else 0

/-- The map between the layers of the two resolutions of a crossing. -/
def layerStepEdge (k i : ℕ) (b : Bool) :
    layerStepFunctor w N (.inr ((b, false), i)) k ⟶ layerStepFunctor w N (.inr ((!b, true), i)) k :=
  rowMap fun hn hm => layerKernelEdge δ k i b hn hm

variable (hN : 0 < N)

/-- **The edge between the words over the two resolutions of a crossing.** -/
def layerEdge (B : List LayerStep) (k i : ℕ) (b : Bool) :
    (layerFunctors w hN).along (.inr ((b, false), i) :: B) k ⟶
      (layerFunctors w hN).along (.inr ((!b, true), i) :: B) k :=
  Functor.whiskerRight (layerStepEdge δ k i b) ((layerFunctors w hN).along B k)

/-- **The edges commute with the dots above the crossing.** -/
theorem layerEdge_above {B : List LayerStep} {k i : ℕ} {b : Bool} {t a : ℕ} (ht : t ≤ B.length)
    (Y : RowCategory w N k) :
    (layerEdge δ hN B k i b).app Y ≫
        ((layerFunctors w hN).dotAt (.inr ((!b, true), i) :: B) k (t, a)).app Y =
      ((layerFunctors w hN).dotAt (.inr ((b, false), i) :: B) k (t, a)).app Y ≫
        (layerEdge δ hN B k i b).app Y :=
  edgeAlong_above _ a ht Y

/-- **The edges keep the shift.** -/
theorem layerEdge_shift {B : List LayerStep} {k i : ℕ} {b : Bool} (Y : RowCategory w N k) :
    (layerEdge δ hN B k i b).app (((layerFunctors w hN).shift k).obj Y) ≫
        ((layerFunctors w hN).alongShift (.inr ((!b, true), i) :: B) k).hom.app Y =
      ((layerFunctors w hN).alongShift (.inr ((b, false), i) :: B) k).hom.app Y ≫
        (layerEdge δ hN B k i b).app Y :=
  edgeAlong_shift _ Y (rowMap_shift_of_eq (m := k) (m' := k)
    (K := crossingLayerKernel w N ((b, false), i) k)
    (L := crossingLayerKernel w N ((!b, true), i) k)
    (P := layerStepFunctor w N (.inr ((b, false), i)) k)
    (Q := layerStepFunctor w N (.inr ((!b, true), i)) k)
    (fun hn hm => layerKernelEdge δ k i b hn hm) rfl HEq.rfl HEq.rfl (τ := layerStepEdge δ k i b)
    HEq.rfl (eP := layerStepShiftIso w N (.inr ((b, false), i)) k) HEq.rfl
    (eQ := layerStepShiftIso w N (.inr ((!b, true), i)) k) HEq.rfl Y)

/-- The unoriented kernels of the crossings, shifted by one, are cones of the maps. -/
def ResolutionMaps.HasCrossingCones (δ : ResolutionMaps w N) : Prop :=
  ∀ (a : ℕ) (ha₂ : a + 2 ≤ N) (b : Bool) (i : Fin (a + 1)),
    ∃ (j : resolutionKernel w ha₂ (!b) true i ⟶
        (unorientedCrossingKernel w ha₂ (crossingType false false (!b)) i)⟦(1 : ℤ)⟧)
      (p : (unorientedCrossingKernel w ha₂ (crossingType false false (!b)) i)⟦(1 : ℤ)⟧ ⟶
        (resolutionKernel w ha₂ b false i)⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk (δ a ha₂ b i) j p ∈ distTriang _

variable (w N) in
/-- There are maps with the crossings as cones. -/
theorem exists_hasCrossingCones : ∃ δ : ResolutionMaps w N, δ.HasCrossingCones := by
  have h : ∀ (a : ℕ) (ha₂ : a + 2 ≤ N) (b : Bool) (i : Fin (a + 1)),
      ∃ δ : resolutionKernel w ha₂ b false i ⟶ resolutionKernel w ha₂ (!b) true i, ∃ j p,
        Pretriangulated.Triangle.mk δ (j : _ ⟶
          (unorientedCrossingKernel w ha₂ (crossingType false false (!b)) i)⟦(1 : ℤ)⟧) p ∈
            distTriang _ := fun a ha₂ b i => by
    cases b
    · exact exists_distTriang_resolution w ha₂ false false true i
    · exact exists_distTriang_resolution w ha₂ false false false i
  choose δ j p h using h
  exact ⟨δ, fun a ha₂ b i => ⟨j a ha₂ b i, p a ha₂ b i, h a ha₂ b i⟩⟩

/-- The component of the map between the layers is the transform of the map of the kernels. -/
theorem layerStepEdge_app {m i : ℕ} (b : Bool) (hi : i < m + 1) (hm : m + 2 < N)
    (Y : RowCategory w N (m + 2)) :
    IsConjugateAt (crossingStepEvalIso w hi b false hm) (crossingStepEvalIso w hi (!b) true hm)
      (transformMap (δ m hm.le b ⟨i, hi⟩)) ((layerStepEdge δ (m + 2) i b).app Y) :=
  isConjugateAt_trans
    (correspondUnder_transformMap (γ := δ m hm.le b ⟨i, hi⟩) (layerKernel_crossing w hi b false)
      (layerKernel_crossing w hi (!b) true) (dif_pos hi))
    (rowMap_comp_evalIso (layerKernelEdge δ (m + 2) i b) hm hm) Y

section Crossing

/-- A distinguished triangle turned back has the same middle map. -/
theorem exists_invRotate_mk {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {A B K : C}
    {δ : A ⟶ B} {j : B ⟶ K} {p : K ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk δ j p ∈ distTriang C) :
    ∃ (q : K⟦(-1 : ℤ)⟧ ⟶ A) (r : B ⟶ (K⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧),
      Triangle.mk q δ r ∈ distTriang C :=
  ⟨_, _, inv_rot_of_distTriang _ h⟩

variable {m : ℕ} {hm : m + 2 < N} {i : Fin (m + 1)}

/-- The crossing swaps the unit directions at its two places. -/
theorem swapDirection_single (i : Fin (m + 1)) :
    (swapDirection i (fun k : Fin (m + 2) => (Pi.single i.val 1 : ℕ → ℂ) k) =
        fun k : Fin (m + 2) => (Pi.single (i.val + 1) 1 : ℕ → ℂ) k) ∧
      swapDirection i (fun k : Fin (m + 2) => (Pi.single (i.val + 1) 1 : ℕ → ℂ) k) =
        fun k : Fin (m + 2) => (Pi.single i.val 1 : ℕ → ℂ) k := by
  constructor <;> funext k <;>
    simp only [swapDirection, Function.comp_apply, Equiv.swap_apply_def, Pi.single_apply] <;>
    split_ifs <;> simp_all [Fin.ext_iff]

/-- **The shifts of the unoriented kernel of a crossing exchange its two dots.** -/
theorem unorientedCrossing_exchanges (hlift : LiftsExchange w N) (o : Bool) {s : ℤ}
    {K : DerivedCategory (crossingProduct hm.le 2 w).Modules}
    (e : K ≅ (unorientedCrossingKernel w hm.le (crossingType false false o) i)⟦s⟧)
    {A : DerivedCategory (chartDiagram hm.le 2 w).Modules} (hA : isBoundedCoherent _ A) :
    TransformsDot hm.le 2 w K (placeTheta w hm i.val) (placeTheta w hm (i.val + 1)) A ∧
      TransformsDot hm.le 2 w K (placeTheta w hm (i.val + 1)) (placeTheta w hm i.val) A := by
  have hK : ∀ c : Fin (m + 2) → ℂ, ExchangesDots w hm hm K c (swapDirection i c) A := fun c =>
    exchangesDots_of_iso (exchangesDots_shift
      (exchangesDots_unorientedCrossingKernel hlift hm (crossingType false false o) i c hA) s)
      e.symm
  obtain ⟨h₁, h₂⟩ := swapDirection_single i
  have hi := hK fun k : Fin (m + 2) => (Pi.single i.val 1 : ℕ → ℂ) k
  have hj := hK fun k : Fin (m + 2) => (Pi.single (i.val + 1) 1 : ℕ → ℂ) k
  rw [h₁] at hi
  rw [h₂] at hj
  exact ⟨hi, hj⟩

end Crossing

section Large

variable {m i : ℕ} (hi : i < m + 1) {B : List LayerStep} {Y : RowCategory w N (m + 2)}

/-- An edge out of the vertical resolution is large, the height above given by an equation. -/
theorem ker_crossingEdge_le_of_eq {b' : Bool} (hb : b' = true)
    {η : (layerStepFunctor w N (.inr ((false, false), i)) (m + 2)).obj Y ⟶
      (layerStepFunctor w N (.inr ((b', true), i)) (m + 2)).obj Y}
    {δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le false false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le b' true ⟨i, hi⟩}
    (hη : ∀ hm : m + 2 < N, IsConjugateAt (crossingStepEvalIso w hi false false hm)
      (crossingStepEvalIso w hi b' true hm) (transformMap (δ hm)) η)
    {K : ∀ hm : m + 2 < N, DerivedCategory (crossingProduct hm.le 2 w).Modules}
    {q : ∀ hm, K hm ⟶ resolutionKernel w hm.le false false ⟨i, hi⟩}
    {p : ∀ hm, resolutionKernel w hm.le b' true ⟨i, hi⟩ ⟶ (K hm)⟦(1 : ℤ)⟧}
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
  subst hb
  exact ker_crossingEdge_le hN hi hη hT hK hA

/-- An edge into the vertical resolution is large, the height above given by an equation. -/
theorem range_crossingEdge_le_of_eq {b' : Bool} (hb : b' = false)
    {η : (layerStepFunctor w N (.inr ((true, false), i)) (m + 2)).obj Y ⟶
      (layerStepFunctor w N (.inr ((b', true), i)) (m + 2)).obj Y}
    {δ : ∀ hm : m + 2 < N, resolutionKernel w hm.le true false ⟨i, hi⟩ ⟶
      resolutionKernel w hm.le b' true ⟨i, hi⟩}
    (hη : ∀ hm : m + 2 < N, IsConjugateAt (crossingStepEvalIso w hi true false hm)
      (crossingStepEvalIso w hi b' true hm) (transformMap (δ hm)) η)
    {K : ∀ hm : m + 2 < N, DerivedCategory (crossingProduct hm.le 2 w).Modules}
    {j : ∀ hm, resolutionKernel w hm.le b' true ⟨i, hi⟩ ⟶ K hm}
    {p : ∀ hm, K hm ⟶ (resolutionKernel w hm.le true false ⟨i, hi⟩)⟦(1 : ℤ)⟧}
    (hT : ∀ hm, Triangle.mk (δ hm) (j hm) (p hm) ∈ distTriang _)
    (hK : ∀ hm, TransformsDot hm.le 2 w (K hm) (placeTheta w hm i) (placeTheta w hm (i + 1))
        (Y ⟨hm⟩) ∧ TransformsDot hm.le 2 w (K hm) (placeTheta w hm (i + 1)) (placeTheta w hm i)
        (Y ⟨hm⟩))
    (hB : ∀ (hm : m + 2 < N) (a : ℕ), TransformsDot hm.le 2 w
      (resolutionKernel w hm.le b' true ⟨i, hi⟩) (placeTheta w hm a) (placeTheta w hm a)
      (Y ⟨hm⟩)) :
    LinearMap.range
        ((layerFunctors w hN).dotEnd (.inr ((b', true), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((b', true), i) :: B) Y (B.length, i + 1)) ≤
      LinearMap.range (((layerFunctors w hN).along B (m + 2)).map η).hom := by
  subst hb
  exact range_crossingEdge_le hN hi hη hT hK hB

end Large

/-- **An edge out of the vertical resolution is large.** -/
theorem ker_layerEdge_le (hE : HasDotExchanges w N) (hlift : LiftsExchange w N)
    (hδ : δ.HasCrossingCones) {B : List LayerStep} {m i : ℕ} (hi : i < m + 1)
    {Y : RowCategory w N (m + 2)} (hY : boundedRows w N (m + 2) Y) :
    LinearMap.ker ((layerEdge δ hN B (m + 2) i false).app Y).hom ≤
      LinearMap.ker
        ((layerFunctors w hN).dotEnd (.inr ((false, false), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((false, false), i) :: B) Y (B.length, i + 1)) := by
  choose j p hd using fun hm : m + 2 < N => hδ m hm.le false ⟨i, hi⟩
  choose q r hr using fun hm => exists_invRotate_mk (hd hm)
  exact ker_crossingEdge_le_of_eq hN hi Bool.not_false
    (fun hm => layerStepEdge_app δ false hi hm Y) hr
    (fun hm => unorientedCrossing_exchanges hlift (!false) (i := ⟨i, hi⟩) (s := 0)
      ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).app _ ≪≫
        ((shiftFunctorZero _ ℤ).app _).symm) (hY ⟨hm⟩))
    fun hm a => hE.still hm ⟨i, hi⟩ false _ (hY ⟨hm⟩)

/-- **An edge into the vertical resolution is large.** -/
theorem range_layerEdge_le (hE : HasDotExchanges w N) (hlift : LiftsExchange w N)
    (hδ : δ.HasCrossingCones) {B : List LayerStep} {m i : ℕ} (hi : i < m + 1)
    {Y : RowCategory w N (m + 2)} (hY : boundedRows w N (m + 2) Y) :
    LinearMap.range
        ((layerFunctors w hN).dotEnd (.inr ((false, true), i) :: B) Y (B.length, i) +
          (layerFunctors w hN).dotEnd (.inr ((false, true), i) :: B) Y (B.length, i + 1)) ≤
      LinearMap.range ((layerEdge δ hN B (m + 2) i true).app Y).hom := by
  choose j p hd using fun hm : m + 2 < N => hδ m hm.le true ⟨i, hi⟩
  exact range_crossingEdge_le_of_eq hN hi Bool.not_true
    (fun hm => layerStepEdge_app δ true hi hm Y) hd
    (fun hm => unorientedCrossing_exchanges hlift (!true) (i := ⟨i, hi⟩) (Iso.refl _) (hY ⟨hm⟩))
    fun hm a => hE.still hm ⟨i, hi⟩ true _ (hY ⟨hm⟩)

/-- **The edges from maps with the crossings as cones are edges of Khovanov's cube.** -/
theorem isLayerEdges_layerEdge (hδ : δ.HasCrossingCones) (hE : HasDotExchanges w N)
    (hlift : LiftsExchange w N) :
    StateLayers.IsLayerEdges (layerFunctors w hN) (boundedRows w N) (layerEdge δ hN) where
  good s n Y hY h' := good_layerStep w s n Y hY h'
  above _ ht Y := layerEdge_above δ hN ht Y
  shift _ Y := layerEdge_shift δ hN Y
  large {B k i b} hp := by
    have hk : i + 2 ≤ k := hp.1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    refine ⟨(B.length, i), (B.length, i + 1), Or.inl rfl, by simp, Or.inl rfl, by simp, ?_⟩
    have hi : i < m + 1 := by omega
    cases b
    · exact Or.inl fun Y hY => ker_layerEdge_le δ hN hE hlift hδ hi hY
    · exact Or.inr fun Y hY => range_layerEdge_le δ hN hE hlift hδ hi hY

open StateLayers FlatResolution Layered Sliced FoamCat in
/-- **The lifted edges keep the degrees.** -/
theorem liftMap_layerEdge_mem_stateDegreePart {D : TangleDiagram [] []} {X : RowCategory w N 0}
    {st st' : (toPD D.toSliced).State} {A B : List LayerStep} {k i : ℕ} {b : Bool}
    (hW : stateWord D.1 (stateBit st) = A ++ .inr ((b, false), i) :: B)
    (hW' : stateWord D.1 (stateBit st') = A ++ .inr ((!b, true), i) :: B)
    (hA : lastRow afterLayer A 0 = k) (q : ℤ) (v : stateSpace (layerFunctors w hN) D X st)
    (hv : v ∈ stateDegreePart w hN D X st q) :
    StepFunctors.liftMap (layerEdge δ hN B k i b) A hW hW' hA X v ∈
      stateDegreePart w hN D X st' q := by
  unfold stateDegreePart stateSpace at *
  revert v
  generalize hU : stateWord D.1 (stateBit st) = U at hW
  generalize hU' : stateWord D.1 (stateBit st') = U' at hW'
  subst hW hW'
  intro v hv
  rw [StepFunctors.liftMap_self]
  exact liftNat_mem_alongPart (fun q Y v hv =>
    StepFunctors.map_mem_alongPart (map_mem_rowPart hN) B k q
      ((layerStepEdge δ k i b).app Y) v hv) A 0 hA q X v hv

end KernelCalculus.KhovanovStudies.KernelModels

end
