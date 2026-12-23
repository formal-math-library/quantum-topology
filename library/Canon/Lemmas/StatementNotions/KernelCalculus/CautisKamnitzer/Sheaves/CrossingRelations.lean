/-
The second and third Reidemeister moves for the kernels of crossings.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Diagram
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelSheavesCoherent
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelForms

/-!
# The second and third Reidemeister moves for the kernels of crossings

Convolution of kernels being associative, with the diagonal as unit on bounded coherent objects,
the kernels of the two crossings of any orientations are inverse to each other as soon as a crossing
of the types 3 and 4 absorbs the cap below it and `C * U` is a twist of `Q`.  With the two
pitchfork moves for one orientation the kernels also satisfy the third Reidemeister move for all
orientations: these are the moves of Cautis and Kamnitzer, Theorem 4.2.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_crossingKernel_inverse`: the second move.
* `KernelCalculus.CautisKamnitzer.nonempty_crossingKernel_braid`: the third move.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

variable {N : ℕ} {w : Fin 2 → ℤ}

/-- Shifts and twists of both kernels of a composite add. -/
def kernelShiftTwistIso {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {d s m s' m' t k : ℤ}
    (ht : s' + s = t) (hk : m' + m = k)
    (K : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) :
    kernelComp ((shiftTwist _ s m).obj K) ((shiftTwist _ s' m').obj L) ≅ (shiftTwist _ t k).obj
        (kernelComp K L) :=
  kernelShiftTwistLeftIso ha hb hc d w s m K _ ≪≫
    (shiftTwist _ s m).mapIso (kernelShiftTwistRightIso ha hb hc d w s' m' K L) ≪≫
    (shiftTwistAddIso _ ht hk).app _

variable {n : ℕ} {hn : n + 2 ≤ N}

/-- A coherent sheaf in degree zero is bounded coherent, the object named. -/
theorem isBoundedCoherent_of_eq_single {P : Type} [Preorder P] (X : GradedRingDiagram P)
    {M : X.Modules} (hM : IsCoherent M) {A : DerivedCategory X.Modules}
    (hA : A = (DerivedCategory.singleFunctor X.Modules 0).obj M) : isBoundedCoherent X A :=
  hA ▸ isBoundedCoherent_singleFunctor hM 0

/-- A twist of a coherent sheaf in degree zero is bounded coherent, the objects named. -/
theorem isBoundedCoherent_of_eq_single_twist {P : Type} [Preorder P] (X : GradedRingDiagram P)
    {M M' : X.Modules} (hM : IsCoherent M) (m : ℤ) (hM' : M' = (X.twist m).obj M)
    {A : DerivedCategory X.Modules} (hA : A = (DerivedCategory.singleFunctor X.Modules 0).obj M') :
    isBoundedCoherent X A := by
  subst hA hM'
  exact (isBoundedCoherent _).prop_of_iso ((derivedTwistSingleIso X m 0).app _)
    (isBoundedCoherent_derivedTwist (isBoundedCoherent_singleFunctor hM 0) m)

/-- The sheaves `T` and `Z` in degree zero are bounded coherent. -/
theorem isBoundedCoherent_twistedObject (i : Fin (n + 1)) :
    isBoundedCoherent _ (twistedObject hn 2 w i) :=
  isBoundedCoherent_of_eq_single_twist (crossingProduct hn 2 w)
    (isCoherent_twistedCrossingSheaf _ _ _ i) (M' := normalisedTwistedCrossing hn 2 w i) 2 rfl rfl

variable (hn) in
/-- The diagonal, in degree zero, is bounded coherent. -/
theorem isBoundedCoherent_diagonalObject : isBoundedCoherent _ (diagonalObject hn 2 w) :=
  isBoundedCoherent_of_eq_single (crossingProduct hn 2 w) (isCoherent_diagonalSheaf hn 2 w) rfl

/-- `O_Z` in degree zero is bounded coherent. -/
theorem isBoundedCoherent_crossingObject (i : Fin (n + 1)) :
    isBoundedCoherent _ (crossingObject hn 2 w i) :=
  isBoundedCoherent_of_eq_single (crossingProduct hn 2 w) (isCoherent_crossingSheaf _ _ _ i) rfl

variable {hn' : n ≤ N} {e : ℤ}
  (assoc : ∀ {a b c e : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {he : e ≤ N}
    (K : DerivedCategory ((chartDiagram hc 2 w).prod (chartDiagram he 2 w)).Modules)
    (L : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)).Modules)
    (M : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules),
      Nonempty (kernelComp (kernelComp K L) M ≅ kernelComp K (kernelComp L M)))
  (oneL : ∀ {a : ℕ} {ha : a ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hn 2 w)).Modules),
      isBoundedCoherent _ K → Nonempty (kernelComp (diagonalObject hn 2 w) K ≅ K))
  (oneR : ∀ {c : ℕ} {hc : c ≤ N}
    (K : DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules),
      isBoundedCoherent _ K → Nonempty (kernelComp K (diagonalObject hn 2 w) ≅ K))
  (hQ : ∀ j : Fin (n + 1), Nonempty (kernelComp (capObject hn hn' 2 w j) (cupObject hn hn' 2 w j) ≅
    (shiftTwist _ 0 e).obj (inDegreeZero hn 2 w (capComponentSheaf hn 2 w j))))
  (kinkTwo : ∀ j : Fin (n + 1), Nonempty (kernelComp (crossingKernel w hn 2 j)
      (capKernel w hn' hn j) ≅
    capKernel w hn' hn j))
  (kinkThree : ∀ j : Fin (n + 1), Nonempty (kernelComp (crossingKernel w hn 3 j)
      (capKernel w hn' hn j) ≅
    capKernel w hn' hn j))

include kinkTwo in
/-- `Z * C` from the kink of the crossing of type 3. -/
theorem nonempty_crossingObject_conv_capObject (j : Fin (n + 1)) :
    Nonempty (kernelComp (crossingObject hn 2 w j) (capObject hn hn' 2 w j) ≅
      (shiftTwist _ 1 (-2)).obj (capObject hn hn' 2 w j)) :=
  nonempty_iso_of_shiftTwist_iso (s := -1) (m := 2 + -(j.val : ℤ)) (s' := 0)
    (m' := -(j.val : ℤ)) (by ring) (by ring)
    ⟨(kernelShiftTwistIso (by ring) (by ring) _ _).symm ≪≫
      ((kernelConvolution hn' hn hn 2 w).mapIso (crossingKernelTwoIso w hn j).symm).app _ ≪≫
      ((kernelConvolution hn' hn hn 2 w).obj _).mapIso (capKernelIso w hn hn' j).symm ≪≫
      (kinkTwo j).some ≪≫ capKernelIso w hn hn' j⟩

include kinkThree in
/-- `T * C` from the kink of the crossing of type 4. -/
theorem nonempty_twistedObject_conv_capObject (j : Fin (n + 1)) :
    Nonempty (kernelComp (twistedObject hn 2 w j) (capObject hn hn' 2 w j) ≅
      (shiftTwist _ (-1) 2).obj (capObject hn hn' 2 w j)) :=
  nonempty_iso_of_shiftTwist_iso (s := 1) (m := -2 + -(j.val : ℤ)) (s' := 0)
    (m' := -(j.val : ℤ)) (by ring) (by ring)
    ⟨(kernelShiftTwistIso (by ring) (by ring) _ _).symm ≪≫
      ((kernelConvolution hn' hn hn 2 w).mapIso (crossingKernelThreeIso w hn j).symm).app _ ≪≫
      ((kernelConvolution hn' hn hn 2 w).obj _).mapIso (capKernelIso w hn hn' j).symm ≪≫
      (kinkThree j).some ≪≫ capKernelIso w hn hn' j⟩

include assoc oneR hQ kinkTwo kinkThree in
/-- `T` and `Z` are inverse to each other. -/
theorem nonempty_twistedObject_inverse (j : Fin (n + 1)) :
    Nonempty (kernelComp (twistedObject hn 2 w j) (crossingObject hn 2 w j) ≅ diagonalObject hn 2
        w) ∧
      Nonempty (kernelComp (crossingObject hn 2 w j) (twistedObject hn 2 w j) ≅ diagonalObject hn 2
          w) :=
  ⟨nonempty_conv_twisted_crossing_iso_diagonal (hQ j)
      (nonempty_crossingObject_conv_capObject kinkTwo j)
      (nonempty_twistedObject_conv_capObject kinkThree j)
      (oneR _ (isBoundedCoherent_twistedObject j)) (assoc _ _ _) (assoc _ _ _),
    nonempty_conv_crossing_twisted_iso_diagonal (hQ j)
      (nonempty_crossingObject_conv_capObject kinkTwo j)
      (nonempty_twistedObject_conv_capObject kinkThree j)
      (oneR _ (isBoundedCoherent_crossingObject j)) (assoc _ _ _) (assoc _ _ _)⟩

/-- A composite of shifted objects whose numbers cancel. -/
theorem nonempty_conv_of_cancel {s m s' m' : ℤ} (hs : s' + s = 0) (hm : m' + m = 0)
    {A B : DerivedCategory (crossingProduct hn 2 w).Modules}
    (h : Nonempty (kernelComp A B ≅ diagonalObject hn 2 w))
    {K L : DerivedCategory (crossingProduct hn 2 w).Modules}
    (k : K ≅ (shiftTwist _ s m).obj A) (l : L ≅ (shiftTwist _ s' m').obj B) :
    Nonempty (kernelComp K L ≅ diagonalObject hn 2 w) :=
  ⟨((kernelConvolution hn hn hn 2 w).mapIso k).app _ ≪≫
    ((kernelConvolution hn hn hn 2 w).obj _).mapIso l ≪≫ kernelShiftTwistIso hs hm _ _ ≪≫
    (shiftTwist _ 0 0).mapIso h.some ≪≫ (shiftTwistZeroIso _).app _⟩

include assoc oneR hQ kinkTwo kinkThree in
/-- **The second Reidemeister move for the kernels.** -/
theorem nonempty_crossingKernel_inverse (j : Fin (n + 1)) (x y o : Bool) :
    Nonempty (kernelComp (crossingKernel w hn (crossingType x y o) j)
      (crossingKernel w hn (crossingType y x (!o)) j) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn 2 w)) := by
  obtain ⟨h, h'⟩ := nonempty_twistedObject_inverse assoc oneR hQ kinkTwo kinkThree j
  rw [← inDegreeZero_eq]
  cases x <;> cases y <;> cases o
  all_goals first
    | exact nonempty_conv_of_cancel (by ring) (by ring) h' (crossingKernelZeroIso w hn j)
        (crossingKernelOneIso w hn j)
    | exact nonempty_conv_of_cancel (by ring) (by ring) h (crossingKernelOneIso w hn j)
        (crossingKernelZeroIso w hn j)
    | exact nonempty_conv_of_cancel (by ring) (by ring) h' (crossingKernelTwoIso w hn j)
        (crossingKernelThreeIso w hn j)
    | exact nonempty_conv_of_cancel (by ring) (by ring) h (crossingKernelThreeIso w hn j)
        (crossingKernelTwoIso w hn j)

variable {i i' : Fin (n + 1)}
  (pitch : Nonempty (kernelComp (crossingKernel w hn 3 i') (capKernel w hn' hn i) ≅
    kernelComp (crossingKernel w hn 0 i) (capKernel w hn' hn i')))
  (pitchCup : Nonempty (kernelComp (cupKernel w hn hn' i') (crossingKernel w hn 3 i) ≅
    kernelComp (cupKernel w hn hn' i) (crossingKernel w hn 0 i')))
  (hi : i'.val = i.val + 1)

include pitch hi in
/-- The pitchfork of a cap for the sheaves. -/
theorem nonempty_pitchfork_capObject :
    Nonempty (kernelComp (twistedObject hn 2 w i') (capObject hn hn' 2 w i) ≅
      (shiftTwist _ 0 0).obj (kernelComp (crossingObject hn 2 w i) (capObject hn hn' 2 w i'))) :=
  nonempty_iso_of_shiftTwist_iso (s := 1) (m := -2 + -(i.val : ℤ)) (s' := 1)
    (m' := -1 + -(i'.val : ℤ)) (zero_add 1) (by omega)
    ⟨(kernelShiftTwistIso (by ring) (by ring) _ _).symm ≪≫
      ((kernelConvolution hn' hn hn 2 w).mapIso (crossingKernelThreeIso w hn i').symm).app _ ≪≫
      ((kernelConvolution hn' hn hn 2 w).obj _).mapIso (capKernelIso w hn hn' i).symm ≪≫
      pitch.some ≪≫
      ((kernelConvolution hn' hn hn 2 w).obj _).mapIso (capKernelIso w hn hn' i') ≪≫
      ((kernelConvolution hn' hn hn 2 w).mapIso (crossingKernelZeroIso w hn i)).app _ ≪≫
      kernelShiftTwistIso (by ring) (by ring) _ _⟩

include pitchCup hi in
/-- The pitchfork of a cup for the sheaves. -/
theorem nonempty_pitchfork_cupObject :
    Nonempty (kernelComp (cupObject hn hn' 2 w i) (crossingObject hn 2 w i') ≅
      (shiftTwist _ 0 (-0)).obj (kernelComp (cupObject hn hn' 2 w i') (twistedObject hn 2 w i))) :=
  nonempty_iso_of_shiftTwist_iso (s := 1) (m := -1 + ((i.val : ℤ) + 1)) (s' := 1)
    (m' := -2 + ((i'.val : ℤ) + 1)) (zero_add 1) (by omega)
    ⟨(kernelShiftTwistIso (by ring) (by ring) _ _).symm ≪≫
      ((kernelConvolution hn hn hn' 2 w).mapIso (cupKernelIso w hn hn' i).symm).app _ ≪≫
      ((kernelConvolution hn hn hn' 2 w).obj _).mapIso (crossingKernelZeroIso w hn i').symm ≪≫
      pitchCup.some.symm ≪≫
      ((kernelConvolution hn hn hn' 2 w).obj _).mapIso (crossingKernelThreeIso w hn i) ≪≫
      ((kernelConvolution hn hn hn' 2 w).mapIso (cupKernelIso w hn hn' i')).app _ ≪≫
      kernelShiftTwistIso (by ring) (by ring) _ _⟩

/-- A braid relation is kept by shifts and twists. -/
theorem nonempty_braid_of_forms {A B : DerivedCategory (crossingProduct hn 2 w).Modules}
    (assoc₀ : Nonempty (kernelComp (kernelComp A B) A ≅ kernelComp A (kernelComp B A)))
    (assoc₁ : Nonempty (kernelComp (kernelComp B A) B ≅ kernelComp B (kernelComp A B)))
    (h : Nonempty (kernelComp (kernelComp A B) A ≅ kernelComp (kernelComp B A) B)) {s₁ s₂ s₃ m₁ m₂
        m₃ : ℤ}
    {K₁ K₂ K₃ L₁ L₂ L₃ : DerivedCategory (crossingProduct hn 2 w).Modules}
    (k₁ : K₁ ≅ (shiftTwist _ s₁ m₁).obj A) (k₂ : K₂ ≅ (shiftTwist _ s₂ m₂).obj B)
    (k₃ : K₃ ≅ (shiftTwist _ s₃ m₃).obj A) (l₃ : L₃ ≅ (shiftTwist _ s₃ m₃).obj B)
    (l₂ : L₂ ≅ (shiftTwist _ s₂ m₂).obj A) (l₁ : L₁ ≅ (shiftTwist _ s₁ m₁).obj B) :
    Nonempty (kernelComp K₁ (kernelComp K₂ K₃) ≅ kernelComp L₃ (kernelComp L₂ L₁)) :=
  ⟨((kernelConvolution hn hn hn 2 w).mapIso k₁).app _ ≪≫
    ((kernelConvolution hn hn hn 2 w).obj _).mapIso
      (((kernelConvolution hn hn hn 2 w).mapIso k₂).app _ ≪≫
        ((kernelConvolution hn hn hn 2 w).obj _).mapIso k₃ ≪≫ kernelShiftTwistIso rfl rfl _ _) ≪≫
    kernelShiftTwistIso rfl rfl _ _ ≪≫
    (shiftTwist _ _ _).mapIso (assoc₀.some.symm ≪≫ h.some ≪≫ assoc₁.some) ≪≫
    (kernelShiftTwistIso (by ring) (by ring) _ _).symm ≪≫
    ((kernelConvolution hn hn hn 2 w).obj _).mapIso ((kernelShiftTwistIso rfl rfl _ _).symm ≪≫
      ((kernelConvolution hn hn hn 2 w).obj _).mapIso l₁.symm ≪≫
      ((kernelConvolution hn hn hn 2 w).mapIso l₂.symm).app _) ≪≫
    ((kernelConvolution hn hn hn 2 w).mapIso l₃.symm).app _⟩

include assoc oneL oneR hQ kinkTwo kinkThree pitch pitchCup hi in
/-- **The third Reidemeister move for the kernels.** -/
theorem nonempty_crossingKernel_braid (x y z o : Bool) :
    Nonempty (kernelComp (crossingKernel w hn (crossingType x y o) i)
      (kernelComp (crossingKernel w hn (crossingType x z o) i') (crossingKernel w hn
          (crossingType y z o) i)) ≅
      kernelComp (crossingKernel w hn (crossingType y z o) i')
      (kernelComp (crossingKernel w hn (crossingType x z o) i)
      (crossingKernel w hn (crossingType x y o) i'))) := by
  have hC (j : Fin (n + 1)) : isBoundedCoherent _ (capObject hn hn' 2 w j) :=
    isBoundedCoherent_singleFunctor (isCoherent_capSheaf _ _ _ _ j) 0
  have hU (j : Fin (n + 1)) : isBoundedCoherent _ (cupObject hn hn' 2 w j) :=
    isBoundedCoherent_singleFunctor (isCoherent_cupSheaf _ _ _ _ j) 0
  have inv := fun j => (nonempty_twistedObject_inverse assoc oneR hQ kinkTwo kinkThree j).1
  have inv' := fun j => (nonempty_twistedObject_inverse assoc oneR hQ kinkTwo kinkThree j).2
  have oneT := fun j => oneL _ (isBoundedCoherent_twistedObject (hn := hn) (w := w) j)
  have oneZ := fun j => oneL _ (isBoundedCoherent_crossingObject (hn := hn) (w := w) j)
  have oneC := fun j => oneL _ (hC j)
  have oneΔ := oneL _ (isBoundedCoherent_diagonalObject (w := w) hn)
  have Tone := fun j => oneR _ (isBoundedCoherent_twistedObject (hn := hn) (w := w) j)
  have Uone := fun j => oneR _ (hU j)
  have hP := nonempty_pitchfork_capObject pitch hi
  have hP' := nonempty_pitchfork_cupObject pitchCup hi
  have hT := nonempty_braid_twisted_iso assoc hQ inv inv' oneT oneZ oneC oneΔ Tone Uone hP hP'
  have hZ := nonempty_braid_crossing_iso assoc hQ inv inv' oneT oneZ oneC oneΔ Tone Uone hP hP'
    fun j => oneR _ (isBoundedCoherent_crossingObject (hn := hn) (w := w) j)
  cases o
  · have key (x y : Bool) (j : Fin (n + 1)) : crossingKernel w hn (crossingType x y false) j ≅
        (shiftTwist _ (if x = y then -1 else 1) (if x = y then 1 else -2)).obj
          (twistedObject hn 2 w j) := by
      cases x <;> cases y
      all_goals first
        | exact crossingKernelOneIso w hn j
        | exact crossingKernelThreeIso w hn j
    exact nonempty_braid_of_forms (assoc _ _ _) (assoc _ _ _) hT (key x y i) (key x z i')
      (key y z i) (key y z i') (key x z i) (key x y i')
  · have key (x y : Bool) (j : Fin (n + 1)) : crossingKernel w hn (crossingType x y true) j ≅
        (shiftTwist _ (if x = y then 1 else -1) (if x = y then -1 else 2)).obj
          (crossingObject hn 2 w j) := by
      cases x <;> cases y
      all_goals first
        | exact crossingKernelZeroIso w hn j
        | exact crossingKernelTwoIso w hn j
    exact nonempty_braid_of_forms (assoc _ _ _) (assoc _ _ _) hZ (key x y i) (key x z i')
      (key y z i) (key y z i') (key x z i) (key x y i')

end KernelCalculus.CautisKamnitzer

end
