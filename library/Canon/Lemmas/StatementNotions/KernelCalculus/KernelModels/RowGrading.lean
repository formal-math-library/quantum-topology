/-
The grading of the values of the layers of the states, with short kernel checks.
-/
import Canon.Lemmas.Diagram.StepGrading
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.LayerInstance
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.StateEdges
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CapCupComponent
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.TransformComposite
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformShiftTwist
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.BubbleBasics

/-!
# The grading of the values of the layers of the states

Along the layers of a word the object of the point stays a shift by a height and the opposite twist
of the value of a flat word: each layer puts its turns under the word, and one at height one raises
the height by one.  So the total cohomology at the end of the layers of a state is graded with the
dimensions of the labellings by quantum degree, and every dot lowers the degree by two.  This is
the part of `Kh/LayerGrading` and `Kh/StateValues` that the comparison uses, proved on transforms
that are variables.

## Main definitions

* `KernelCalculus.KhovanovStudies.KernelModels.Valued`,
  `KernelCalculus.KhovanovStudies.KernelModels.pointRow`, `KhovanovStudies.KernelModels.boundedRows`
* `KernelCalculus.KhovanovStudies.KernelModels.rowPart`,
  `KernelCalculus.KhovanovStudies.KernelModels.stateDegreePart`

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.IsRowValue.step`
* `KernelCalculus.KhovanovStudies.KernelModels.stateDegreePart_properties`,
  `KhovanovStudies.KernelModels.finrank_stateSpace`
* `KernelCalculus.KhovanovStudies.KernelModels.endDot_mem_stateDegreePart`
-/

open CategoryTheory Limits AlgebraicGeometry KernelCalculus.AlgebraicGeometry GradedRingDiagram
  Diagram

open Diagram.Layered Diagram.Sliced FoamCat CautisKamnitzer KernelCalculus.CautisKamnitzer

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The values on diagrams of `b` ends below and none above. -/
@[reducible] def Valued (b : ℕ) : Type _ :=
  ∀ (ha : 0 ≤ N) (hb : b ≤ N),
    DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules

/-- The objects of the rows with bounded coherent components. -/
@[reducible] def boundedRows (w : Fin 2 → ℤ) (N n : ℕ) (Y : RowCategory w N n) : Prop :=
  ∀ h, isBoundedCoherent _ (Y h)

/-- The point as an object of the empty row. -/
@[reducible] def pointRow (w : Fin 2 → ℤ) (N : ℕ) : RowCategory w N 0 := fun _ => pointUnit w N

/-- A cap after its cup is the component of the crossing over the cap, twisted up. -/
theorem nonempty_capKernel_cupKernel_iso {k : ℕ} (hk : k ≤ N) (hk₂ : k + 2 ≤ N) (i : Fin (k + 1)) :
    Nonempty (kernelComp (capKernel w hk hk₂ i) (cupKernel w hk₂ hk i) ≅
      (shiftTwist _ 0 1).obj (inDegreeZero hk₂ 2 w (capComponentSheaf hk₂ 2 w i))) := by
  obtain ⟨e⟩ := nonempty_capObject_conv_cupObject hk₂ hk 2 w i
  exact ⟨((kernelConvolution _ _ _ 2 w).obj _).mapIso ((shiftTwistZeroIso _).app _).symm ≪≫
    kernelCompCapCupIso w hk₂ hk i (s := 0) (m := 0) (k := 1) (by omega) ≪≫
    (shiftTwist _ 0 1).mapIso (e ≪≫ (shiftTwistZeroIso _).app _)⟩

/-- The value of a word is bounded coherent. -/
theorem isBoundedCoherent_transformValue (W : List (Bool × ℕ)) {n : ℕ} (hn : n ≤ N) :
    isBoundedCoherent _ (transformValue w W n hn) := by
  have hu : isBoundedCoherent _ (pointUnit w N) :=
    (isBoundedCoherent _).prop_of_iso ((shiftTwistZeroIso _).app _)
      (isBoundedCoherent_shiftTwist_unit w (N := N) 0 0)
  let := wordOrder 0
  exact isBoundedCoherent_fourierMukai (Nat.zero_le N) 2 w
    (isPolynomialLocalization_chartDiagram hn 2 w) (isBoundedCoherent_flatKernel w W n hn) hu

/-- A functor is the composite of one isomorphic to the identity and itself, at an object. -/
def objIsoCompObj {A B : Type*} [Category* A] [Category* B] {F : A ⥤ A} (e : F ≅ 𝟭 A) (G : A ⥤ B)
    (X : A) : G.obj X ≅ (F ⋙ G).obj X :=
  G.mapIso (e.app X).symm

/-- A sheaf twisted is its shift by zero and twist. -/
def shiftedSheafIso {P : Type} [Preorder P] {Z : GradedRingDiagram P} (M : Z.Modules) (k : ℤ) :
    shiftedSheaf M 0 k ≅
      (Z.shiftTwist 0 k).obj ((DerivedCategory.singleFunctor Z.Modules 0).obj M) :=
  objIsoCompObj (shiftFunctorZero _ ℤ) (Z.derivedTwist k) _

/-- The resolution that does not turn, without height, is the diagonal. -/
theorem resolutionKernel_low_false {k : ℕ} (hk₂ : k + 2 ≤ N) (i : Fin (k + 1)) :
    resolutionKernel w hk₂ false false i =
      (DerivedCategory.singleFunctor (crossingProduct hk₂ 2 w).Modules 0).obj
        (diagonalSheaf hk₂ 2 w) :=
  rfl

/-- The resolution that turns, without height, is the component over the cap, twisted up. -/
theorem resolutionKernel_low_true {k : ℕ} (hk₂ : k + 2 ≤ N) (i : Fin (k + 1)) :
    resolutionKernel w hk₂ true false i = shiftedSheaf (capComponentSheaf hk₂ 2 w i) 0 1 :=
  rfl

/-- The steps of a flat word that a layer gives. -/
def layerFlat : LayerStep → List (Bool × ℕ)
  | .inl (b, i) => [(!b, i)]
  | .inr ((true, _), i) => [(true, i), (false, i)]
  | .inr ((false, _), _) => []

/-- Whether a layer stands at height one of the cube. -/
def isHigh : LayerStep → Bool := Sum.elim (fun _ => false) fun s => s.1.2

/-- The flat word of a word of layers read downwards. -/
def layersFlat (A : List LayerStep) : List (Bool × ℕ) :=
  A.reverse.flatMap layerFlat

variable {w}

/-- **The diagonal keeps the value of a word.** -/
theorem nonempty_diagonal_iso (W : List (Bool × ℕ)) {k : ℕ} (hk : k ≤ N)
    {K : DerivedCategory ((chartDiagram hk 2 w).prod (chartDiagram hk 2 w)).Modules}
    (hK : K = (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hk 2 w)) :
    Nonempty ((kernelTransform w K).obj (transformValue w W k hk) ≅ transformValue w W k hk) := by
  subst hK
  let _ := wordOrder k
  exact ⟨(fourierMukaiDiagonalSheafIso hk 2 w).app ⟨_, isBoundedCoherent_transformValue w W hk⟩⟩

/-- A functor that is a composite takes an object where the second functor takes its middle
value. -/
theorem nonempty_obj_iso_of_comp {A B C : Type*} [Category* A] [Category* B]
    [Category* C] {F : A ⥤ C} {G : A ⥤ B} {H : B ⥤ C} (a : F ≅ G ⋙ H) {X : A} {Y : B} {Z : C}
    (f : Y ≅ G.obj X) (g : Z ≅ H.obj Y) : Nonempty (F.obj X ≅ Z) :=
  ⟨a.app X ≪≫ H.mapIso f.symm ≪≫ g.symm⟩

/-- **A cap after a cup puts a turn under a word.** -/
theorem nonempty_turn_iso (W : List (Bool × ℕ)) {k : ℕ} (hk : k ≤ N) (hk₂ : k + 2 ≤ N)
    (i : Fin (k + 1))
    {K : DerivedCategory ((chartDiagram hk₂ 2 w).prod (chartDiagram hk₂ 2 w)).Modules}
    (q : K ≅ kernelComp (capKernel w hk hk₂ i) (cupKernel w hk₂ hk i)) :
    Nonempty ((kernelTransform w K).obj (transformValue w W (k + 2) hk₂) ≅
      transformValue w ((true, i.val) :: (false, i.val) :: W) (k + 2) hk₂) := by
  let _ := wordOrder (k + 2)
  let _ := wordOrder k
  obtain ⟨f⟩ := nonempty_transform_flatKernel_false w W hk hk₂ i.2
  obtain ⟨g⟩ := nonempty_transform_flatKernel_true w ((false, i.val) :: W) hk hk₂ i.2
  exact nonempty_obj_iso_of_comp
    ((fourierMukai (chartDiagram hk₂ 2 w) (chartDiagram hk₂ 2 w)).mapIso q ≪≫
      fourierMukaiConvolutionObjIso (chartDiagram hk₂ 2 w) (chartDiagram hk 2 w)
        (chartDiagram hk₂ 2 w) _ _) f g

/-- The transform of a kernel of a layer at an object is the value of a word at a height. -/
def PutsUnder (r : ℤ) (W : List (Bool × ℕ)) (m n : ℕ) (hm : m ≤ N) (hn : n ≤ N)
    (K : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules)
    (X : DerivedCategory (chartDiagram hm 2 w).Modules) : Prop :=
  Nonempty ((kernelTransform w K).obj X ≅
    (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W n hn))

/-- A shift and a twist of a kernel shift and twist its transform. -/
theorem nonempty_transform_shiftTwist {m n : ℕ} {hm : m ≤ N} {hn : n ≤ N}
    (K : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules) (s t : ℤ)
    (X : DerivedCategory (chartDiagram hm 2 w).Modules) :
    Nonempty ((kernelTransform w ((GradedRingDiagram.shiftTwist _ s t).obj K)).obj X ≅
      (GradedRingDiagram.shiftTwist _ s t).obj ((kernelTransform w K).obj X)) :=
  letI := wordOrder m
  ⟨fourierMukaiShiftTwistAppIso _ _ _ s t X⟩

/-- A kernel that puts steps under a word does so at each height, and one higher after its shift
by one and twist down by one. -/
theorem nonempty_kernelTransform_iso {m n : ℕ} {hm : m ≤ N} {hn : n ≤ N}
    {K : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules}
    {A : DerivedCategory (chartDiagram hm 2 w).Modules}
    {B : DerivedCategory (chartDiagram hn 2 w).Modules}
    (hK : Nonempty ((kernelTransform w K).obj A ≅ B))
    {r : ℤ} {X : DerivedCategory (chartDiagram hm 2 w).Modules}
    (e : X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj A) :
    Nonempty ((kernelTransform w K).obj X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj B) ∧
      Nonempty ((kernelTransform w ((GradedRingDiagram.shiftTwist _ 1 (-1)).obj K)).obj X ≅
        (GradedRingDiagram.shiftTwist _ (r + 1) (-(r + 1))).obj B) := by
  obtain ⟨f⟩ := hK
  let a : (kernelTransform w K).obj X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj B :=
    (kernelTransform w K).mapIso e ≪≫ (kernelTransformShiftTwistIso w K r (-r)).app A ≪≫
      (GradedRingDiagram.shiftTwist _ r (-r)).mapIso f
  refine ⟨⟨a⟩, ?_⟩
  obtain ⟨b⟩ := nonempty_transform_shiftTwist K 1 (-1) X
  exact ⟨b ≪≫ (GradedRingDiagram.shiftTwist _ 1 (-1)).mapIso a ≪≫
    (shiftTwistAddIso _ (s := r) (s' := 1) rfl (show -r + -1 = -(r + 1) by omega)).app B⟩

variable (w)

/-- The object is the value of the word, shifted by the height and twisted down by it. -/
def IsRowValue (r : ℤ) (W : List (Bool × ℕ)) {n : ℕ} (h : n < N) (X : RowCategory w N n) : Prop :=
  Nonempty (X ⟨h⟩ ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W n h.le))

/-- The point begins the empty word at height zero. -/
theorem isRowValue_nil (hN : 0 < N) {X : RowCategory w N 0} (e : X ⟨hN⟩ ≅ pointUnit w N) :
    IsRowValue w 0 [] hN X := by
  obtain ⟨f⟩ := nonempty_transform_flatKernel_nil w (N := N)
  exact ⟨e ≪≫ f.symm ≪≫ ((shiftTwistZeroIso _).app _).symm⟩

variable {w}

/-- Values at equal words and heights, of the transforms of equal kernels. -/
theorem PutsUnder.congr {m n : ℕ} {hm : m ≤ N} {hn : n ≤ N}
    {K K' : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules}
    {X : DerivedCategory (chartDiagram hm 2 w).Modules} {r r' : ℤ} {W W' : List (Bool × ℕ)}
    (h : PutsUnder r W m n hm hn K X) (hK : K' = K) (hr : r = r') (hW : W = W') :
    PutsUnder r' W' m n hm hn K' X := by
  subst hK hr hW
  exact h

/-- A kernel that puts steps under a word does so at each height, and one higher after its shift
by one and twist down by one. -/
theorem putsUnder_shift {m n : ℕ} {hm : m ≤ N} {hn : n ≤ N}
    {K : DerivedCategory ((chartDiagram hm 2 w).prod (chartDiagram hn 2 w)).Modules}
    {W V : List (Bool × ℕ)} {r : ℤ}
    (hK : Nonempty ((kernelTransform w K).obj (transformValue w W m hm) ≅ transformValue w V n hn))
    {X : DerivedCategory (chartDiagram hm 2 w).Modules}
    (e : X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W m hm)) :
    PutsUnder r V m n hm hn K X ∧
      PutsUnder (r + 1) V m n hm hn ((GradedRingDiagram.shiftTwist _ 1 (-1)).obj K) X :=
  nonempty_kernelTransform_iso hK e

/-- The kernel of a cap layer puts a maximum under the word. -/
theorem putsUnder_capKernel {r : ℤ} {W : List (Bool × ℕ)} {n i : ℕ} (hi : i < n + 1)
    (hn : n ≤ N) (hn₂ : n + 2 ≤ N) {X : DerivedCategory (chartDiagram hn 2 w).Modules}
    (e : X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W n hn)) :
    PutsUnder r ((true, i) :: W) n (n + 2) hn hn₂ (capKernel w hn hn₂ ⟨i, hi⟩) X :=
  (nonempty_transform_flatKernel_true w W hn hn₂ hi).elim fun f =>
    (putsUnder_shift ⟨f.symm⟩ e).1

/-- The kernel of a cup layer puts a minimum under the word. -/
theorem putsUnder_cupKernel {r : ℤ} {W : List (Bool × ℕ)} {k i : ℕ} (hi : i < k + 1)
    (hk : k ≤ N) (hk₂ : k + 2 ≤ N) {X : DerivedCategory (chartDiagram hk₂ 2 w).Modules}
    (e : X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W (k + 2) hk₂)) :
    PutsUnder r ((false, i) :: W) (k + 2) k hk₂ hk (cupKernel w hk₂ hk ⟨i, hi⟩) X :=
  (nonempty_transform_flatKernel_false w W hk hk₂ hi).elim fun f =>
    (putsUnder_shift ⟨f.symm⟩ e).1

/-- The kernel of a resolution puts its turns under the word and raises the height by its own. -/
theorem putsUnder_resolutionKernel {r : ℤ} {W : List (Bool × ℕ)} {k : ℕ} (i : Fin (k + 1))
    (hk₂ : k + 2 ≤ N) (t b : Bool) {X : DerivedCategory (chartDiagram hk₂ 2 w).Modules}
    (e : X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W (k + 2) hk₂)) :
    PutsUnder (r + if b then 1 else 0)
      ((if t then [(true, i.val), (false, i.val)] else []) ++ W) _ _ hk₂ hk₂
      (resolutionKernel w hk₂ t b i) X := by
  have hb (t : Bool) {V : List (Bool × ℕ)} (hV : Nonempty ((kernelTransform w
      (resolutionKernel w hk₂ t false i)).obj (transformValue w W (k + 2) hk₂) ≅
        transformValue w V (k + 2) hk₂)) :
      PutsUnder (r + if b then 1 else 0) V _ _ hk₂ hk₂ (resolutionKernel w hk₂ t b i) X := by
    cases b
    · exact (putsUnder_shift hV e).1.congr rfl (by simp) rfl
    · exact (putsUnder_shift hV e).2.congr (resolutionKernel_height w hk₂ t i) (by simp) rfl
  cases t
  · exact hb false (nonempty_diagonal_iso W hk₂ ((resolutionKernel_low_false w hk₂ i).trans
      (congrArg (fun F => F.obj (diagonalSheaf hk₂ 2 w))
        (rfl : DerivedCategory.singleFunctor (crossingProduct hk₂ 2 w).Modules 0 =
          DerivedCategory.singleFunctor
            ((chartDiagram hk₂ 2 w).prod (chartDiagram hk₂ 2 w)).Modules 0))))
  · have hk : k ≤ N := by omega
    obtain ⟨q⟩ := nonempty_capKernel_cupKernel_iso w hk hk₂ i
    exact hb true (nonempty_turn_iso W hk hk₂ i
      (eqToIso (resolutionKernel_low_true w hk₂ i) ≪≫ shiftedSheafIso _ 1 ≪≫ q.symm))

/-- The transform of the kernel of a layer puts its steps under the word at each height. -/
theorem putsUnder_layerKernel {r : ℤ} {W : List (Bool × ℕ)} {n : ℕ} (hn : n ≤ N)
    {s : LayerStep} {A : List LayerStep} (hA : IsLayerPath (s :: A) n)
    (hm : afterLayer s n ≤ N) {X : DerivedCategory (chartDiagram hn 2 w).Modules}
    (e : X ≅ (GradedRingDiagram.shiftTwist _ r (-r)).obj (transformValue w W n hn)) :
    PutsUnder (r + if isHigh s then 1 else 0) (layerFlat s ++ W) n (afterLayer s n) hn hm
      (layerKernel w N s n hn hm) X := by
  match s, n, hA with
  | .inl (false, i), n, hA =>
    have hi : i < n + 1 := Nat.lt_succ_iff.2 hA.1.1
    exact (putsUnder_capKernel hi hn hm e).congr (dif_pos hi) (add_zero r).symm rfl
  | .inl (true, i), n, hA =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := hA.1.1; omega⟩
    have hi : i < k + 1 := by have := hA.1.1; omega
    exact (putsUnder_cupKernel hi hm hn e).congr (dif_pos hi) (add_zero r).symm rfl
  | .inr ((t, b), i), n, hA =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := hA.1; simp only at this; omega⟩
    have hi : i < k + 1 := by have := hA.1; simp only at this; omega
    exact (putsUnder_resolutionKernel ⟨i, hi⟩ hn t b e).congr (dif_pos hi) rfl
      (by cases t <;> rfl)

/-- **A layer puts its steps under the word and raises the height by its own.** -/
theorem IsRowValue.step {r : ℤ} {W : List (Bool × ℕ)} {n : ℕ} {hn : n < N} {s : LayerStep}
    {A : List LayerStep} (hA : IsLayerPath (s :: A) n) (hm : afterLayer s n < N)
    {X : RowCategory w N n} (h : IsRowValue w r W hn X) :
    IsRowValue w (r + if isHigh s then 1 else 0) (layerFlat s ++ W) hm
      ((layerStepFunctor w N s n).obj X) := by
  obtain ⟨e⟩ := h
  exact Nonempty.map
    ((layerStepEvalIso w N s hn hm).app X ≪≫ ·) (putsUnder_layerKernel hn.le hA hm.le e)

variable (hN : 0 < N)

variable (w) in
/-- The degree parts of the values of the rows: all of the trivial ones. -/
def rowPart : ∀ n, ℤ → ∀ X : RowCategory w N n, Submodule ℂ ((rowValue w hN n).obj X)
  | 0, q, X => degreePart w 0 (X ⟨hN⟩) q
  | _ + 1, _, _ => ⊤

/-- Morphisms keep the parts of the rows. -/
theorem map_mem_rowPart : ∀ n q (X Y : RowCategory w N n) (f : X ⟶ Y), ∀ v ∈ rowPart w hN n q X,
    ((rowValue w hN n).map f).hom v ∈ rowPart w hN n q Y
  | 0, _, _, _, f, _, hv => map_mem_totalPart w (f ⟨hN⟩) hv
  | _ + 1, _, _, _, _, _, _ => Submodule.mem_top

/-- Forgetting the shift of the dots lowers the degree by two. -/
theorem valueShift_mem_rowPart : ∀ n q (X : RowCategory w N n),
    ∀ v ∈ rowPart w hN n q ((rowShift w N n).obj X),
      ((rowValueShiftIso w hN n).hom.app X).hom v ∈ rowPart w hN n (q - 2) X
  | 0, q, X, _, hv => by
    have h := totalShiftIso_mem_totalPart w (-2) 2 (X ⟨hN⟩) hv
    rw [show ((2 : ℤ) + (0 - q), -q - -2) = (0 - (q - 2), -(q - 2)) from
      Prod.ext (by omega) (by omega)] at h
    exact h
  | _ + 1, _, _, _, _ => Submodule.mem_top

/-- A property of all values of one height and word holds at the end of the layers. -/
theorem alongPart_induction_rowValue {R : ℤ} {V : List (Bool × ℕ)}
    (P : ∀ M : ModuleCat.{0} ℂ, (ℤ → Submodule ℂ M) → Prop)
    (h₀ : ∀ X : RowCategory w N 0, IsRowValue w R V hN X →
      P ((rowValue w hN 0).obj X) fun q => rowPart w hN 0 q X) :
    ∀ (A : List LayerStep) {n : ℕ}, IsLayerPath A n →
      (∀ B, B <+: A → lastRow afterLayer B n < N) →
      ∀ {r W} (hn : n < N) {X : RowCategory w N n}, IsRowValue w r W hn X →
        r + A.countP isHigh = R → layersFlat A ++ W = V →
        P (((layerFunctors w hN).along A n).obj X) fun q =>
          StepFunctors.alongPart (layerFunctors w hN) (rowPart w hN) A n q X
  | [], n, hA, _, r, W, hn, X, hX, hR, hV => by
    obtain rfl : n = 0 := hA
    obtain rfl : r = R := by simpa using hR
    obtain rfl : W = V := by simpa [layersFlat] using hV
    exact h₀ X hX
  | s :: A, n, hA, hrows, r, W, hn, X, hX, hR, hV =>
    have hm : afterLayer s n < N := hrows [s] (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
    alongPart_induction_rowValue P h₀ A hA.tail
      (fun B hB => hrows (s :: B) (List.cons_prefix_cons.2 ⟨rfl, hB⟩)) hm (hX.step hA hm)
      (by rw [← hR, List.countP_cons]; split_ifs <;> push_cast <;> ring)
      (by rw [← hV]; simp [layersFlat])

open StateLayers FlatResolution

/-- The layers of a state stay in the rows of the diagram. -/
theorem lastRow_prefix_stateWord_lt : ∀ {ls : List TangleLayer} {u v : List Bool} (σ : ℕ → Bool),
    IsTanglePath u ls v → u.length < N → (∀ l ∈ ls, (l.cod Bool.not PEmpty.elim).length < N) →
      ∀ B, B <+: stateWord ls σ → lastRow afterLayer B v.length < N
  | [], u, v, _, h, hu, _, B, hB => by
    obtain rfl : B = [] := List.prefix_nil.1 hB
    exact (congrArg List.length h : u.length = v.length) ▸ hu
  | l :: ls, u, v, σ, h, hu, hl, B, hB => by
    obtain ⟨rfl, h'⟩ := h
    rcases List.prefix_concat_iff.1 (show B <+: stateWord ls σ ++ [_] from hB) with rfl | hB
    · show lastRow afterLayer (stateWord (l :: ls) σ) v.length < N
      rw [lastRow_stateWord (ls := l :: ls) (u := l.dom Bool.not PEmpty.elim) σ ⟨rfl, h'⟩]
      exact hu
    · exact lastRow_prefix_stateWord_lt σ h' (hl l List.mem_cons_self)
        (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl')) B hB

/-- The flat word of the layers of a state is the flat word of the state. -/
theorem layersFlat_stateWord (σ : ℕ → Bool) :
    ∀ ls : List TangleLayer, layersFlat (stateWord ls σ) = flatWord ls σ
  | [] => rfl
  | l :: ls => by
    have ih := layersFlat_stateWord σ ls
    simp only [layersFlat] at ih ⊢
    rw [stateWord, flatWord, List.reverse_append, List.flatMap_append, ih]
    congr 1
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals simp [layerStep, layerFlat, pieceSteps]
    split_ifs <;> simp [*]

/-- The layers at height one of a state are those of its crossings at one. -/
theorem countP_isHigh_stateWord (σ : ℕ → Bool) :
    ∀ ls : List TangleLayer, (stateWord ls σ).countP isHigh =
      ((Finset.range (crossings ls)).filter fun n => σ n = true).card
  | [] => rfl
  | l :: ls => by
    rw [stateWord, List.countP_append, countP_isHigh_stateWord σ ls]
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals simp [crossings, layerStep, isHigh, List.countP_cons, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs <;> simp [*]

/-- The height of the layers of a state. -/
theorem countP_isHigh_eq_stateHeight (D : TangleDiagram [] []) (st : (toPD D.toSliced).State) :
    ((stateWord D.1 (stateBit st)).countP isHigh : ℤ) = KhovanovB.stateHeight st := by
  rw [countP_isHigh_stateWord, KhovanovB.stateHeight, ← numCrossings_toPD D, Nat.cast_inj,
    ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  simp only [stateBit]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨⟨n, h⟩, by simpa [dif_pos h] using hn, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c.isLt, by simpa [c.isLt] using hc⟩

/-- The choices of `±(1, 1)` with a given total are the labellings of a given degree. -/
theorem shiftCount_eq_card_qDegree {P : PD} (s : P.State) {m : ℕ}
    (hm : Fintype.card (P.Circle s) = m) (k : ℤ) :
    FlatWord.shiftCount ((1, 1) : ℤ × ℤ) (-1, -1) m (k, k) =
      Fintype.card {ℓ : P.Circle s → Bool //
        (⟨s, ℓ⟩ : KhovanovB.EnhancedState P).qDegree = KhovanovB.stateHeight s - k} := by
  let e := Fintype.equivFinOfCardEq hm
  refine Fintype.card_congr
    (Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) fun f => ?_)
  have hsum : (∑ c, if f c = true then ((1, 1) : ℤ × ℤ) else (-1, -1)) =
      (((Finset.univ.filter fun C => f (e C) = true).card : ℤ) -
          (Finset.univ.filter fun C => f (e C) = false).card,
        ((Finset.univ.filter fun C => f (e C) = true).card : ℤ) -
          (Finset.univ.filter fun C => f (e C) = false).card) := by
    rw [← e.sum_comp (fun c => if f c = true then ((1, 1) : ℤ × ℤ) else (-1, -1)), Finset.sum_ite]
    simp [sub_eq_add_neg]
  rw [hsum]
  simp only [Prod.mk.injEq, and_self, KhovanovB.EnhancedState.qDegree,
    KhovanovB.EnhancedState.height, KhovanovB.stateHeight, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Equiv.symm_symm, Function.comp_apply, id_eq]
  omega

/-- **The bigraded pieces of the object of a state have the dimensions of its labellings.** -/
theorem finrank_pointPiece_of_isRowValue {D : TangleDiagram [] []} (hD : D.width < N)
    (st : (toPD D.toSliced).State) {X : RowCategory w N 0}
    (h : IsRowValue w (KhovanovB.stateHeight st) (flatWord D.1 (stateBit st)) hN X) (i j : ℤ) :
    Module.Finite ℂ ((pointPiece w N i j).obj (X ⟨hN⟩)) ∧
      Module.finrank ℂ ((pointPiece w N i j).obj (X ⟨hN⟩)) =
        if i - j = 0 then Fintype.card {ℓ : (toPD D.toSliced).Circle st → Bool //
          (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = -j} else 0 := by
  obtain ⟨f⟩ := h
  set r := KhovanovB.stateHeight st
  obtain ⟨hF, hr⟩ := finrank_pointPiece_flatKernel w (isPath_flatWord (stateBit st) D.2)
    (fits_flatWord (stateBit st) D.2 (Nat.zero_le N)
      fun l hl => le_trans (D.length_cod_le_width l hl) hD.le) (r + i) (r + j)
  let g := ((pointPiece w N i j).mapIso (f ≪≫
    (((chartDiagram (Nat.zero_le N) 2 w).derivedTwist (-r)).commShiftIso r).app _) ≪≫
    (pointPieceShiftIso w (-r) r i j (r + i) (r + j) rfl (by omega)).app _).toLinearEquiv
  refine ⟨Module.Finite.equiv g.symm, g.finrank_eq.trans (hr.trans ?_)⟩
  split_ifs with hij
  · rw [show r + j = r + i by omega,
      shiftCount_eq_card_qDegree st (card_circle_eq_numCircles D st) (r + i),
      show -j = r - (r + i) by omega]
  · exact shiftCount_eq_zero_of_ne _ (by omega)

variable (w) in
/-- The part of the degree `q` of the value of the layers of a state at an object. -/
def stateDegreePart (D : TangleDiagram [] []) (X : RowCategory w N 0)
    (st : (toPD D.toSliced).State) (q : ℤ) :
    Submodule ℂ (stateSpace (layerFunctors w hN) D X st) :=
  StepFunctors.alongPart (layerFunctors w hN) (rowPart w hN) (stateWord D.1 (stateBit st)) 0 q X

/-- **The values of the layers of the states at the point are graded with the dimensions of the
labellings.** -/
theorem stateDegreePart_properties {D : TangleDiagram [] []} (hD : D.width < N)
    {X : RowCategory w N 0} (e : X ⟨hN⟩ ≅ pointUnit w N) (st : (toPD D.toSliced).State) :
    iSupIndep (stateDegreePart w hN D X st) ∧ iSup (stateDegreePart w hN D X st) = ⊤ ∧
      ∀ q, Module.Finite ℂ (stateDegreePart w hN D X st q) ∧
        Module.finrank ℂ (stateDegreePart w hN D X st q) =
          Fintype.card {ℓ : (toPD D.toSliced).Circle st → Bool //
            (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = q} :=
  alongPart_induction_rowValue hN
    (fun M part => iSupIndep part ∧ iSup part = ⊤ ∧ ∀ q, Module.Finite ℂ (part q) ∧
      Module.finrank ℂ (part q) = Fintype.card {ℓ : (toPD D.toSliced).Circle st → Bool //
        (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = q})
    (R := KhovanovB.stateHeight st) (V := flatWord D.1 (stateBit st))
    (fun X₀ hX₀ => degreePart_properties w
      (fun q => Fintype.card {ℓ : (toPD D.toSliced).Circle st → Bool //
        (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = q})
      (finrank_pointPiece_of_isRowValue hN hD st hX₀))
    (stateWord D.1 (stateBit st)) (by simpa using isLayerPath_stateWord (stateBit st) D.2 [] rfl)
    (lastRow_prefix_stateWord_lt (stateBit st) D.2 hN
      fun l hl => (D.length_cod_le_width l hl).trans_lt hD)
    hN (isRowValue_nil w hN e) (by rw [zero_add, countP_isHigh_eq_stateHeight])
    (by rw [List.append_nil, layersFlat_stateWord])

/-- The value of the layers of a state at the point has a dimension for each labelling. -/
theorem finrank_stateSpace {D : TangleDiagram [] []} (hD : D.width < N)
    {X : RowCategory w N 0} (e : X ⟨hN⟩ ≅ pointUnit w N) (st : (toPD D.toSliced).State) :
    Module.finrank ℂ (stateSpace (layerFunctors w hN) D X st) =
      2 ^ Fintype.card ((toPD D.toSliced).Circle st) := by
  classical
  obtain ⟨hind, htop, hd⟩ := stateDegreePart_properties hN hD e st
  let deg : ((toPD D.toSliced).Circle st → Bool) → ℤ := fun ℓ =>
    (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree
  have b : ∀ q, Module.Basis {ℓ // deg ℓ = q} ℂ (stateDegreePart w hN D X st q) := fun q =>
    haveI := (hd q).1
    (Module.finBasisOfFinrankEq ℂ _ (hd q).2).reindex (Fintype.equivFin _).symm
  rw [Module.finrank_eq_card_basis (((DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    hind htop).collectedBasis b).reindex (Equiv.sigmaFiberEquiv deg)), Fintype.card_fun,
    Fintype.card_bool]

/-- **The operators of the ends lower the degree by two.** -/
theorem endDot_mem_stateDegreePart {D : TangleDiagram [] []} {X : RowCategory w N 0}
    (st : (toPD D.toSliced).State) (p : ℕ × ℕ) (q : ℤ) (u : stateSpace (layerFunctors w hN) D X st)
    (hu : u ∈ stateDegreePart w hN D X st q) :
    endDot (layerFunctors w hN) D (stateBit st) X p u ∈ stateDegreePart w hN D X st (q - 2) :=
  StepFunctors.dotAt_mem_alongPart (F := layerFunctors w hN) (part := rowPart w hN)
    (map_mem_rowPart hN) (e := fun q => q - 2) (valueShift_mem_rowPart hN) _ 0 _
    (by rw [length_stateWord]; exact Nat.sub_le _ _) q X u hu

end KernelCalculus.KhovanovStudies.KernelModels

end
