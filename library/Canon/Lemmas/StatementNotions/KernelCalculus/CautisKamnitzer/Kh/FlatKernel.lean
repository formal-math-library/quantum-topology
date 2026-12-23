/-
The kernel of a flat word and its changes under exchanges, zigzags and bubbles.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.ConvolutionCoherent
import Canon.Lemmas.Diagram.FlatWord
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.Components
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.KernelsCoherent
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CapExchange
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CupCapConvolution
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelAssociativity
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.Zigzag

/-!
# The kernel of a flat word

A word of maxima and minima, read from the bottom up, gives the composite of the kernels of the
caps and cups, from the point to the variety of the strands it starts from.  An exchange of heights
or a zigzag does not change it, and a bubble makes it an extension of its shift by one, twisted
down, and its shift by minus one, twisted up.

## Main results

* `KernelCalculus.CautisKamnitzer.flatKernel`,
  `KernelCalculus.CautisKamnitzer.isBoundedCoherent_flatKernel`
* `KernelCalculus.CautisKamnitzer.nonempty_flatKernel_exchange_left`,
  `CautisKamnitzer.nonempty_flatKernel_exchange_right`, `CautisKamnitzer.nonempty_flatKernel_zigzag`
* `KernelCalculus.CautisKamnitzer.isBubbleExtension_flatKernel`
-/

open CategoryTheory KernelCalculus.CategoryTheory Limits Pretriangulated AlgebraicGeometry
  GradedRingDiagram KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open Diagram.FlatWord (IsPath)

open ZeroObject

noncomputable section

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The composite of the kernels of the maxima and minima of a word, read from the bottom up from
`n` strands, to none; zero if the word does not fit. -/
def flatKernel : ∀ (_ : List (Bool × ℕ)) (n : ℕ) (hn : n ≤ N),
    DerivedCategory ((chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram hn 2 w)).Modules
  | [], 0, _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf (Nat.zero_le N) 2 w)
  | [], _ + 1, _ => 0
  | (true, i) :: W, m + 2, hn =>
    if hi : i < m + 1 then
      kernelComp (capKernel w (show m ≤ N by omega) hn ⟨i, hi⟩)
        (flatKernel W m (show m ≤ N by omega))
    else 0
  | (true, _) :: _, 0, _ => 0
  | (true, _) :: _, 1, _ => 0
  | (false, i) :: W, n, hn =>
    if h : i < n + 1 ∧ n + 2 ≤ N then
      kernelComp (cupKernel w h.2 hn ⟨i, h.1⟩) (flatKernel W (n + 2) h.2)
    else 0

/-- The kernel of a word that starts with a maximum. -/
theorem flatKernel_true (W : List (Bool × ℕ)) {m i : ℕ} (hm : m ≤ N) (hm₂ : m + 2 ≤ N)
    (hi : i < m + 1) :
    flatKernel w ((true, i) :: W) (m + 2) hm₂ =
      kernelComp (capKernel w hm hm₂ ⟨i, hi⟩) (flatKernel w W m hm) := by
  rw [flatKernel, dif_pos hi]

/-- The kernel of a word that starts with a minimum. -/
theorem flatKernel_false (W : List (Bool × ℕ)) {n i : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N)
    (hi : i < n + 1) :
    flatKernel w ((false, i) :: W) n hn =
      kernelComp (cupKernel w hn₂ hn ⟨i, hi⟩) (flatKernel w W (n + 2) hn₂) := by
  rw [flatKernel, dif_pos ⟨hi, hn₂⟩]

/-- **The kernel of a word is bounded coherent.** -/
theorem isBoundedCoherent_flatKernel : ∀ (W : List (Bool × ℕ)) (n : ℕ) (hn : n ≤ N),
    isBoundedCoherent _ (flatKernel w W n hn)
  | [], 0, hn => by
    rw [flatKernel]
    exact isBoundedCoherent_singleFunctor
      (X := (chartDiagram (Nat.zero_le N) 2 w).prod (chartDiagram hn 2 w))
      (isCoherent_diagonalSheaf (Nat.zero_le N) 2 w) 0
  | [], _ + 1, _ => by
    rw [flatKernel]
    exact (isBoundedCoherent _).prop_of_isZero (isZero_zero _)
  | (true, i) :: W, m + 2, hn => by
    rw [flatKernel]
    split_ifs with hi
    · let := wordOrder m
      exact isBoundedCoherent_convolution _ 2 w (isPolynomialLocalization_chartDiagram _ 2 w)
        (isPolynomialLocalization_chartDiagram hn 2 w) (isBoundedCoherent_capKernel w _ hn _)
        (isBoundedCoherent_flatKernel W m _)
    · exact (isBoundedCoherent _).prop_of_isZero (isZero_zero _)
  | (true, _) :: _, 0, _ => by
    rw [flatKernel]
    exact (isBoundedCoherent _).prop_of_isZero (isZero_zero _)
  | (true, _) :: _, 1, _ => by
    rw [flatKernel]
    exact (isBoundedCoherent _).prop_of_isZero (isZero_zero _)
  | (false, i) :: W, n, hn => by
    rw [flatKernel]
    split_ifs with h
    · let := wordOrder (n + 2)
      exact isBoundedCoherent_convolution _ 2 w (isPolynomialLocalization_chartDiagram _ 2 w)
        (isPolynomialLocalization_chartDiagram hn 2 w) (isBoundedCoherent_cupKernel w _ hn _)
        (isBoundedCoherent_flatKernel W _ _)
    · exact (isBoundedCoherent _).prop_of_isZero (isZero_zero _)

/-- Words with isomorphic kernels at the line where a prefix ends have isomorphic kernels with
this prefix. -/
theorem nonempty_flatKernel_append_iso {C C' : List (Bool × ℕ)} :
    ∀ (A : List (Bool × ℕ)) (n : ℕ) (hn : n ≤ N),
      (∀ m (hm : m ≤ N), IsPath n A m →
        Nonempty (flatKernel w C m hm ≅ flatKernel w C' m hm)) →
      Nonempty (flatKernel w (A ++ C) n hn ≅ flatKernel w (A ++ C') n hn)
  | [], n, hn, h => h n hn rfl
  | (true, i) :: A, m + 2, hn, h => by
    simp only [List.cons_append, flatKernel]
    split_ifs with hi
    · obtain ⟨e⟩ := nonempty_flatKernel_append_iso A m (by omega)
        fun k hk hA => h k hk ⟨by omega, hA⟩
      exact ⟨((kernelConvolution _ _ _ 2 w).obj _).mapIso e⟩
    · exact ⟨Iso.refl _⟩
  | (true, _) :: _, 0, _, _ => by
    simp only [List.cons_append, flatKernel]
    exact ⟨Iso.refl _⟩
  | (true, _) :: _, 1, _, _ => by
    simp only [List.cons_append, flatKernel]
    exact ⟨Iso.refl _⟩
  | (false, i) :: A, n, hn, h => by
    simp only [List.cons_append, flatKernel]
    split_ifs with hi
    · obtain ⟨e⟩ := nonempty_flatKernel_append_iso A (n + 2) hi.2
        fun k hk hA => h k hk ⟨by omega, hA⟩
      exact ⟨((kernelConvolution _ _ _ 2 w).obj _).mapIso e⟩
    · exact ⟨Iso.refl _⟩

/-- Two composable kernels with isomorphic composites, followed by a third. -/
theorem nonempty_kernelComp_kernelComp_iso {a b b' c e : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    {hb' : b' ≤ N} {hc : c ≤ N} {he : e ≤ N}
    {K : DerivedCategory ((chartDiagram hb 2 w).prod (chartDiagram he 2 w)).Modules}
    {L : DerivedCategory ((chartDiagram hc 2 w).prod (chartDiagram hb 2 w)).Modules}
    {K' : DerivedCategory ((chartDiagram hb' 2 w).prod (chartDiagram he 2 w)).Modules}
    {L' : DerivedCategory ((chartDiagram hc 2 w).prod (chartDiagram hb' 2 w)).Modules}
    (h : Nonempty (kernelComp K L ≅ kernelComp K' L'))
    (M : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hc 2 w)).Modules) :
    Nonempty (kernelComp K (kernelComp L M) ≅ kernelComp K' (kernelComp L' M)) := by
  obtain ⟨u⟩ := nonempty_kernelComp_assoc K L M
  obtain ⟨v⟩ := nonempty_kernelComp_assoc K' L' M
  obtain ⟨f⟩ := h
  exact ⟨u.symm ≪≫ ((kernelConvolution _ _ _ 2 w).mapIso f).app M ≪≫ v⟩

/-- **A maximum may be moved up past a minimum on its left.** -/
theorem nonempty_flatKernel_exchange_left (C : List (Bool × ℕ)) {i j m : ℕ} (hm : m ≤ N)
    (hm₂ : m + 2 ≤ N) (hji : j ≤ i) (hi : i + 2 ≤ m) :
    Nonempty (flatKernel w ((false, j) :: (true, i + 2) :: C) m hm ≅
      flatKernel w ((true, i) :: (false, j) :: C) m hm) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [flatKernel_false w _ hm hm₂ (by omega), flatKernel_true w _ hm hm₂ (by omega),
    flatKernel_true w _ (by omega : k ≤ N) hm (by omega),
    flatKernel_false w _ (by omega : k ≤ N) hm (by omega)]
  exact nonempty_kernelComp_kernelComp_iso w
    (nonempty_cupKernel_capKernel (by omega : k ≤ N) hm hm₂ w ⟨j, by omega⟩ ⟨i, by omega⟩ hji) _

/-- **A maximum may be moved up past a minimum on its right.** -/
theorem nonempty_flatKernel_exchange_right (C : List (Bool × ℕ)) {i j m : ℕ} (hm : m ≤ N)
    (hm₂ : m + 2 ≤ N) (hij : i ≤ j) (hj : j + 2 ≤ m) :
    Nonempty (flatKernel w ((false, j + 2) :: (true, i) :: C) m hm ≅
      flatKernel w ((true, i) :: (false, j) :: C) m hm) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [flatKernel_false w _ hm hm₂ (by omega), flatKernel_true w _ hm hm₂ (by omega),
    flatKernel_true w _ (by omega : k ≤ N) hm (by omega),
    flatKernel_false w _ (by omega : k ≤ N) hm (by omega)]
  obtain ⟨e⟩ := nonempty_capKernel_cupKernel (by omega : k ≤ N) hm hm₂ w ⟨i, by omega⟩
    ⟨j, by omega⟩ hij
  exact nonempty_kernelComp_kernelComp_iso w ⟨e.symm⟩ _

/-- **A zigzag may be removed.** -/
theorem nonempty_flatKernel_zigzag (C : List (Bool × ℕ)) {j m : ℕ} (hm : m ≤ N)
    (hm₂ : m + 2 ≤ N) (hj : j < m) :
    Nonempty (flatKernel w ((false, j) :: (true, j + 1) :: C) m hm ≅ flatKernel w C m hm) ∧
      Nonempty (flatKernel w ((false, j + 1) :: (true, j) :: C) m hm ≅ flatKernel w C m hm) := by
  rw [flatKernel_false w _ hm hm₂ (by omega), flatKernel_false w _ hm hm₂ (by omega),
    flatKernel_true w _ hm hm₂ (by omega), flatKernel_true w _ hm hm₂ (by omega)]
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := nonempty_cupKernel_conv_capKernel hm hm₂ w hj
  obtain ⟨u⟩ := nonempty_kernelComp_diagonalSheaf_left hm 2 w _
    (isBoundedCoherent_flatKernel w C m hm)
  obtain ⟨a₁⟩ := nonempty_kernelComp_assoc (cupKernel w hm₂ hm ⟨j, by omega⟩)
    (capKernel w hm hm₂ ⟨j + 1, by omega⟩) (flatKernel w C m hm)
  obtain ⟨a₂⟩ := nonempty_kernelComp_assoc (cupKernel w hm₂ hm ⟨j + 1, by omega⟩)
    (capKernel w hm hm₂ ⟨j, by omega⟩) (flatKernel w C m hm)
  exact ⟨⟨a₁.symm ≪≫ ((kernelConvolution _ _ _ 2 w).mapIso e₁).app _ ≪≫ u⟩,
    ⟨a₂.symm ≪≫ ((kernelConvolution _ _ _ 2 w).mapIso e₂).app _ ≪≫ u⟩⟩

/-- An object that is an extension of `Y` shifted by minus one and twisted up by `Y` shifted by one
and twisted down. -/
def IsBubbleExtension {P : Type} [Preorder P] {X : GradedRingDiagram P}
    (K Y : DerivedCategory X.Modules) : Prop :=
  ∃ T ∈ distTriang (DerivedCategory X.Modules),
    Nonempty (T.obj₁ ≅ (X.shiftTwist 1 (-1)).obj Y) ∧ Nonempty (T.obj₂ ≅ K) ∧
      Nonempty (T.obj₃ ≅ (X.shiftTwist (-1) 1).obj Y)

/-- A triangulated functor that keeps shifts and twists keeps such extensions. -/
theorem IsBubbleExtension.map {P P' : Type} [Preorder P] [Preorder P'] {X : GradedRingDiagram P}
    {X' : GradedRingDiagram P'} {K Y : DerivedCategory X.Modules}
    (F : DerivedCategory X.Modules ⥤ DerivedCategory X'.Modules) [F.CommShift ℤ] [F.IsTriangulated]
    (e : ∀ s m, F.obj ((X.shiftTwist s m).obj Y) ≅ (X'.shiftTwist s m).obj (F.obj Y))
    (h : IsBubbleExtension K Y) : IsBubbleExtension (F.obj K) (F.obj Y) := by
  obtain ⟨T, hT, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := h
  exact ⟨F.mapTriangle.obj T, F.map_distinguished _ hT, ⟨F.mapIso a ≪≫ e 1 (-1)⟩, ⟨F.mapIso b⟩,
    ⟨F.mapIso c ≪≫ e (-1) 1⟩⟩

/-- Such extensions are kept by isomorphisms. -/
theorem IsBubbleExtension.of_iso {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {K K' Y Y' : DerivedCategory X.Modules} (h : IsBubbleExtension K Y) (e : K ≅ K')
    (e' : Y ≅ Y') : IsBubbleExtension K' Y' := by
  obtain ⟨T, hT, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := h
  exact ⟨T, hT, ⟨a ≪≫ Functor.mapIso _ e'⟩, ⟨b ≪≫ e⟩, ⟨c ≪≫ Functor.mapIso _ e'⟩⟩

section Twists

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- The twist of a sheaf in degree `n` is that in degree zero, shifted by `s` and twisted. -/
def twistSingleShiftIso (M : X.Modules) {n s : ℤ} (h : s = -n) (m : ℤ) :
    (X.derivedTwist m).obj ((DerivedCategory.singleFunctor X.Modules n).obj M) ≅
      (X.shiftTwist s m).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M) := by
  subst h
  exact derivedTwistSingleShiftIso X M n m

/-- A triangle from a twisted sheaf in degree minus one to the sheaf in degree one, twisted by
one. -/
theorem isBubbleExtension_of_triangle {D : X.Modules} {K K' L : DerivedCategory X.Modules}
    (h : ∃ T ∈ distTriang (DerivedCategory X.Modules),
      Nonempty (T.obj₁ ≅
        (X.derivedTwist (-2)).obj ((DerivedCategory.singleFunctor _ (-1)).obj D)) ∧
      Nonempty (T.obj₂ ≅ K) ∧ Nonempty (T.obj₃ ≅ L))
    (hL : Nonempty (L ≅ ((DerivedCategory.singleFunctor _ 0).obj D)⟦(-1 : ℤ)⟧))
    (hK : Nonempty (K' ≅ (X.derivedTwist 1).obj K)) :
    IsBubbleExtension K' ((DerivedCategory.singleFunctor _ 0).obj D) := by
  obtain ⟨T, hT, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ := h
  obtain ⟨p⟩ := hL
  obtain ⟨q⟩ := hK
  exact ⟨(X.derivedTwist 1).mapTriangle.obj T, (X.derivedTwist 1).map_distinguished _ hT,
    ⟨(X.derivedTwist 1).mapIso a ≪≫
      (derivedTwistAddIso X (show (-2 : ℤ) + 1 = -1 by norm_num)).appCompLeft _ ≪≫
      twistSingleShiftIso D (show (1 : ℤ) = -(-1) by norm_num) (-1)⟩,
    ⟨(X.derivedTwist 1).mapIso b ≪≫ q.symm⟩, ⟨(X.derivedTwist 1).mapIso (c ≪≫ p)⟩⟩

/-- The twists of two kernels come out of their composite. -/
def kernelCompTwistsIso {a b c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hc : c ≤ N} {d : ℤ} {w : Fin 2 → ℤ}
    {s t u : ℤ} (h : t + s = u)
    (K : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules)
    (L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules) :
    kernelComp ((derivedTwist _ s).obj K) ((derivedTwist _ t).obj L) ≅
      (derivedTwist _ u).obj (kernelComp K L) :=
  letI := wordOrder b
  Iso.appAppLeft (K := kernelConvolution ha hb hc d w) (convolutionTwistLeftIso _ _ _ s) K _ ≪≫
    (derivedTwist _ s).mapIso
      (Iso.appAppRight (K := kernelConvolution ha hb hc d w) (convolutionTwistRightIso _ _ _ t)
        K L) ≪≫
    (derivedTwistAddIso _ h).appCompLeft _

/-- The value of a bifunctor at two objects in degree zero. -/
def singlesApp {A B C : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* B]
    [Abelian B] [HasDerivedCategory B] [Category* C]
    (F : DerivedCategory A ⥤ DerivedCategory B ⥤ C) (M : A) (M' : B) : C :=
  (F.obj ((DerivedCategory.singleFunctor A 0).obj M)).obj
    ((DerivedCategory.singleFunctor B 0).obj M')

end Twists

attribute [local instance] wordOrder in
/-- The composite of the sheaves of a cap and of its cup, as one of kernels. -/
theorem cupCapConvolution_eq {m : ℕ} (hm : m ≤ N) (hm₂ : m + 2 ≤ N) (j : Fin (m + 1)) :
    cupCapConvolution hm₂ hm 2 w j =
      kernelComp ((DerivedCategory.singleFunctor _ 0).obj (cupSheaf hm 2 w hm₂ j))
        ((DerivedCategory.singleFunctor _ 0).obj (capSheaf hm 2 w hm₂ j)) :=
  show singlesApp (convolution (chartDiagram hm 2 w) (chartDiagram hm₂ 2 w) (chartDiagram hm 2 w))
      (cupSheaf hm 2 w hm₂ j) (capSheaf hm 2 w hm₂ j) =
    singlesApp (kernelConvolution hm hm₂ hm 2 w) (cupSheaf hm 2 w hm₂ j) (capSheaf hm 2 w hm₂ j)
  from rfl

attribute [local instance] wordOrder in
/-- **A cup after its cap is an extension of two shifted diagonals.** -/
theorem isBubbleExtension_cupKernel_capKernel {m : ℕ} (hm : m ≤ N) (hm₂ : m + 2 ≤ N)
    (j : Fin (m + 1)) :
    IsBubbleExtension (kernelComp (cupKernel w hm₂ hm j) (capKernel w hm hm₂ j))
      ((DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hm 2 w)) := by
  refine isBubbleExtension_of_triangle (exists_triangle_cupCapConvolution hm₂ hm 2 w j)
    (nonempty_pushforwardSnd_bubbleTwistSheaf_iso hm₂ hm 2 w j) ?_
  rw [cupCapConvolution_eq, cupKernel, capKernel]
  exact ⟨kernelCompTwistsIso (show -(j.val : ℤ) + ((j.val : ℤ) + 1) = 1 by ring) _ _⟩

/-- **A bubble makes the kernel of a word such an extension.** -/
theorem isBubbleExtension_flatKernel (C : List (Bool × ℕ)) (j : ℕ) :
    ∀ (A : List (Bool × ℕ)) (n : ℕ) (hn : n ≤ N),
      (∀ m, IsPath n A m → m + 2 ≤ N ∧ j ≤ m) → ∀ {m}, IsPath n A m →
      IsBubbleExtension (flatKernel w (A ++ (false, j) :: (true, j) :: C) n hn)
        (flatKernel w (A ++ C) n hn)
  | [], n, hn, h, _, _ => by
    obtain ⟨hn₂, hj⟩ := h n rfl
    simp only [List.nil_append]
    rw [flatKernel_false w _ hn hn₂ (by omega), flatKernel_true w _ hn hn₂ (by omega)]
    obtain ⟨u⟩ := nonempty_kernelComp_diagonalSheaf_left hn 2 w _
      (isBoundedCoherent_flatKernel w C n hn)
    obtain ⟨a⟩ := nonempty_kernelComp_assoc (cupKernel w hn₂ hn ⟨j, by omega⟩)
      (capKernel w hn hn₂ ⟨j, by omega⟩) (flatKernel w C n hn)
    let _ := wordOrder n
    exact ((isBubbleExtension_cupKernel_capKernel w hn hn₂ ⟨j, by omega⟩).map
      ((kernelConvolution _ _ _ 2 w).flip.obj (flatKernel w C n hn))
      fun s t => kernelShiftTwistLeftIso _ _ _ 2 w s t _ _).of_iso a u
  | (true, i) :: A, 0, hn, _, _, hA => absurd hA.1 (by omega)
  | (true, i) :: A, 1, hn, _, _, hA => absurd hA.1 (by omega)
  | (true, i) :: A, k + 2, hn, h, m, hA => by
    have hi : i + 2 ≤ k + 2 := hA.1
    simp only [List.cons_append]
    rw [flatKernel_true w _ (by omega : k ≤ N) hn (by omega),
      flatKernel_true w _ (by omega : k ≤ N) hn (by omega)]
    let _ := wordOrder k
    exact (isBubbleExtension_flatKernel C j A k (by omega)
      (fun m' hm' => h m' ⟨hi, hm'⟩) hA.2).map
      ((kernelConvolution _ _ _ 2 w).obj (capKernel w (by omega : k ≤ N) hn ⟨i, by omega⟩))
      fun s t => kernelShiftTwistRightIso _ _ _ 2 w s t _ _
  | (false, i) :: A, n, hn, h, m, hA => by
    have hi : i ≤ n := hA.1
    simp only [List.cons_append]
    by_cases hn₂ : n + 2 ≤ N
    · rw [flatKernel_false w _ hn hn₂ (by omega), flatKernel_false w _ hn hn₂ (by omega)]
      let _ := wordOrder (n + 2)
      exact (isBubbleExtension_flatKernel C j A (n + 2) hn₂
        (fun m' hm' => h m' ⟨hi, hm'⟩) hA.2).map
        ((kernelConvolution _ _ _ 2 w).obj (cupKernel w hn₂ hn ⟨i, by omega⟩))
        fun s t => kernelShiftTwistRightIso _ _ _ 2 w s t _ _
    · have hz : ∀ W, flatKernel w ((false, i) :: W) n hn = 0 := fun W => by
        rw [flatKernel, dif_neg fun h' => hn₂ h'.2]
      rw [hz, hz]
      exact ⟨contractibleTriangle 0, contractible_distinguished 0,
        ⟨(isZero_zero _).iso (Functor.map_isZero _ (isZero_zero _))⟩, ⟨Iso.refl _⟩,
        ⟨(isZero_zero _).iso (Functor.map_isZero _ (isZero_zero _))⟩⟩

end KernelCalculus.CautisKamnitzer

end
