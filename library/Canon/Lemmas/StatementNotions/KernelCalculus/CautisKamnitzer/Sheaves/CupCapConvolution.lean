/-
The convolution of a cap with its cup.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.TwoDegrees
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.BubbleTensor
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.BubbleTwistPushforward
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.KernelConvolution

/-!
# The convolution of a cap with its cup

The kernel of a cap composed with that of its cup is an extension of the derived pushforward of
`O_W ⊗ E_i ⊗ E_{i+1}^∨` by the structure sheaf of the diagonal in degree minus one, twisted by the
weight of `z`, with `W` the locus of the bubble.  The first is the structure sheaf of the diagonal
in degree one, so the composite has cohomology in the degrees `-1` and `1` alone.

## Main results

* `KernelCalculus.CautisKamnitzer.cupCapConvolution`,
  `KernelCalculus.CautisKamnitzer.exists_triangle_cupCapConvolution`
* `KernelCalculus.CautisKamnitzer.homology_cupCapConvolution`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram DerivedCategory

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

section Map

variable {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A] [Category B] [Abelian B]
  [HasDerivedCategory B] (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ]
  [F.IsTriangulated]

/-- The value of a triangulated functor at an object with cohomology in two degrees only lies in a
triangle with the values at its cohomology. -/
theorem exists_triangle_map_of_two_degrees {K : DerivedCategory A} {a b : ℤ} (hab : a < b)
    (h : ∀ k, k ≠ a → k ≠ b → IsZero ((homologyFunctor A k).obj K)) {M M' : A}
    (hM : Nonempty ((homologyFunctor A a).obj K ≅ M))
    (hM' : Nonempty ((homologyFunctor A b).obj K ≅ M')) :
    ∃ T ∈ distTriang (DerivedCategory B),
      Nonempty (T.obj₁ ≅ F.obj ((singleFunctor A a).obj M)) ∧ Nonempty (T.obj₂ ≅ F.obj K) ∧
        Nonempty (T.obj₃ ≅ F.obj ((singleFunctor A b).obj M')) := by
  obtain ⟨T, hT, h₂, ⟨e₁⟩, ⟨e₃⟩⟩ := exists_triangle_of_two_degrees K hab h
  obtain ⟨u⟩ := hM
  obtain ⟨v⟩ := hM'
  exact ⟨F.mapTriangle.obj T, F.map_distinguished _ hT,
    ⟨F.mapIso (e₁ ≪≫ (singleFunctor A a).mapIso u)⟩, ⟨F.mapIso (eqToIso h₂)⟩,
    ⟨F.mapIso (e₃ ≪≫ (singleFunctor A b).mapIso v)⟩⟩

/-- So it has no cohomology where these two values have none. -/
theorem isZero_homology_map_of_two_degrees {K : DerivedCategory A} {a b : ℤ} (hab : a < b)
    (h : ∀ k, k ≠ a → k ≠ b → IsZero ((homologyFunctor A k).obj K)) {M M' : A}
    (hM : Nonempty ((homologyFunctor A a).obj K ≅ M))
    (hM' : Nonempty ((homologyFunctor A b).obj K ≅ M')) {k : ℤ}
    (h₁ : IsZero ((homologyFunctor B k).obj (F.obj ((singleFunctor A a).obj M))))
    (h₃ : IsZero ((homologyFunctor B k).obj (F.obj ((singleFunctor A b).obj M')))) :
    IsZero ((homologyFunctor B k).obj (F.obj K)) := by
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_triangle_map_of_two_degrees F hab h hM hM'
  exact ((HomologySequence.exact₂ T hT k).isZero_X₂
    ((h₁.of_iso ((homologyFunctor B k).mapIso e₁)).eq_of_src _ _)
    ((h₃.of_iso ((homologyFunctor B k).mapIso e₃)).eq_of_tgt _ _)).of_iso
      ((homologyFunctor B k).mapIso e₂.symm)

end Map

/-- The cohomology of the middle term of a triangle whose outer terms lie in single degrees that
are not neighbours. -/
theorem homology_of_triangle {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) {K : DerivedCategory C} {D M : C}
    {p q : ℤ} (hpq : p + 1 < q) (h₁ : Nonempty (T.obj₁ ≅ (singleFunctor C p).obj D))
    (h₂ : Nonempty (T.obj₂ ≅ K)) (h₃ : Nonempty (T.obj₃ ≅ (singleFunctor C q).obj M)) :
    Nonempty ((homologyFunctor C p).obj K ≅ D) ∧ Nonempty ((homologyFunctor C q).obj K ≅ M) ∧
      ∀ k : ℤ, k ≠ p → k ≠ q → IsZero ((homologyFunctor C k).obj K) := by
  obtain ⟨a⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨b⟩ := h₃
  have : T.obj₁.IsGE p := TStructure.t.isGE_of_iso a.symm _
  have : T.obj₁.IsLE p := TStructure.t.isLE_of_iso a.symm _
  have : T.obj₃.IsGE q := TStructure.t.isGE_of_iso b.symm _
  have : T.obj₃.IsLE q := TStructure.t.isLE_of_iso b.symm _
  have z₁ {k : ℤ} (hk : k ≠ p) : IsZero ((homologyFunctor C k).obj T.obj₁) :=
    hk.lt_or_gt.elim (fun h => isZero_of_isGE _ p k h) fun h => isZero_of_isLE _ p k h
  have z₃ {k : ℤ} (hk : k ≠ q) : IsZero ((homologyFunctor C k).obj T.obj₃) :=
    hk.lt_or_gt.elim (fun h => isZero_of_isGE _ q k h) fun h => isZero_of_isLE _ q k h
  obtain ⟨u⟩ := nonempty_homology_iso₁_of_isZero hT (z₃ (k := p) (by omega)) (z₃ (by omega))
  obtain ⟨v⟩ := nonempty_homology_iso₃_of_isZero hT (z₁ (k := q) (by omega)) (z₁ (by omega))
  refine ⟨⟨(homologyFunctor C p).mapIso e₂.symm ≪≫ u.symm ≪≫
      (homologyFunctor C p).mapIso a ≪≫ (singleFunctorCompHomologyFunctorIso C p).app D⟩,
    ⟨(homologyFunctor C q).mapIso e₂.symm ≪≫ v ≪≫ (homologyFunctor C q).mapIso b ≪≫
      (singleFunctorCompHomologyFunctorIso C q).app M⟩, fun k h h' => ?_⟩
  exact ((HomologySequence.exact₂ T hT k).isZero_X₂ ((z₁ h).eq_of_src _ _)
    ((z₃ h').eq_of_tgt _ _)).of_iso ((homologyFunctor C k).mapIso e₂.symm)

section Twist

variable {ι Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- The twist of a sheaf in degree `n`. -/
def derivedTwistSingleObjIso {P : Type} [Preorder P] (Z : GradedRingDiagram P) (m n : ℤ)
    (M : Z.Modules) : (Z.derivedTwist m).obj ((singleFunctor _ n).obj M) ≅
      (singleFunctor _ n).obj ((Z.twist m).obj M) :=
  (derivedTwistSingleIso Z m n).app M

/-- The pushforward of a twisted sheaf in degree minus one. -/
theorem nonempty_pushforwardSnd_twist_iso (m : ℤ) {M : (X.prod Y).Modules} {M' : Y.Modules}
    (h : Nonempty ((derivedPushforwardSnd X Y).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ 0).obj M')) :
    Nonempty ((derivedPushforwardSnd X Y).obj
        ((singleFunctor _ (-1)).obj (((X.prod Y).twist m).obj M)) ≅
      (Y.derivedTwist m).obj ((singleFunctor _ (-1)).obj M')) := by
  obtain ⟨e⟩ := h
  let F := derivedPushforwardSnd X Y
  let a := ((singleFunctors (X.prod Y).Modules).shiftIso 1 (-1) 0 (by omega)).app M
  let b := ((singleFunctors Y.Modules).shiftIso 1 (-1) 0 (by omega)).app M'
  exact ⟨F.mapIso ((derivedTwistSingleIso _ m (-1)).app M).symm ≪≫
    (derivedTwistPushforwardSndIso m X Y).app _ ≪≫
    (Y.derivedTwist m).mapIso (F.mapIso a.symm ≪≫
      (F.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e ≪≫ b)⟩

end Twist

variable {N n : ℕ} (hN : n + 2 ≤ N) (hn : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))
  [LinearOrder (Fin (n + 2) → Fin 2)]

/-- The composite of the sheaves of a cap and of its cup in degree zero. -/
@[reducible] def cupCapConvolution :
    DerivedCategory ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules :=
  ((convolution (chartDiagram hn d w) (chartDiagram hN d w) (chartDiagram hn d w)).obj
    ((singleFunctor _ 0).obj (cupSheaf hn d w hN i))).obj
      ((singleFunctor _ 0).obj (capSheaf hn d w hN i))

/-- The pushforward of the twisted structure sheaf of the bubble in degree minus one. -/
theorem nonempty_pushforwardSnd_twist_bubbleSheaf_iso :
    Nonempty ((derivedPushforwardSnd (chartDiagram hN d w)
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).obj
          ((singleFunctor _ (-1)).obj
            (((bubbleDiagram hN hn d w).twist (-d)).obj (bubbleSheaf hN hn d w i))) ≅
      (((chartDiagram hn d w).prod (chartDiagram hn d w)).derivedTwist (-d)).obj
        ((singleFunctor _ (-1)).obj (diagonalSheaf hn d w))) := by
  refine nonempty_iso_of_eq ?_ ?_ (nonempty_pushforwardSnd_twist_iso (chartDiagram hN d w)
    ((chartDiagram hn d w).prod (chartDiagram hn d w)) (-d) (M := bubbleSheaf hN hn d w i)
    (M' := diagonalSheaf hn d w) ?_)
  · exact congr rfl (congr rfl (congr rfl (congr rfl rfl)))
  · exact congr rfl (congr rfl rfl)
  · refine nonempty_iso_of_eq ?_ ?_
      (nonempty_pushforwardSnd_bubbleSheaf_iso hN hn d w (i := i) (Nat.le_of_lt_succ i.2))
    · exact congr rfl (congr rfl rfl)
    · exact congr rfl rfl

/-- **The triangle of a cap composed with its cup.** -/
theorem exists_triangle_cupCapConvolution :
    ∃ T ∈ distTriang (DerivedCategory ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules),
      Nonempty (T.obj₁ ≅ (((chartDiagram hn d w).prod (chartDiagram hn d w)).derivedTwist (-d)).obj
        ((singleFunctor _ (-1)).obj (diagonalSheaf hn d w))) ∧
      Nonempty (T.obj₂ ≅ cupCapConvolution hN hn d w i) ∧
      Nonempty (T.obj₃ ≅ (derivedPushforwardSnd (chartDiagram hN d w)
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).obj
          ((singleFunctor _ 0).obj (bubbleTwistSheaf hN hn d w i))) := by
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_triangle_map_of_two_degrees
    (derivedPushforwardSnd (chartDiagram hN d w)
      ((chartDiagram hn d w).prod (chartDiagram hn d w))) (K := bubbleTensor hN hn d w i)
    (show (-1 : ℤ) < 0 by omega) (fun k h₁ h₀ => isZero_homology_bubbleTensor hN hn d w i h₀ h₁)
    (nonempty_homology_neg_one_bubbleTensor hN hn d w i)
    (nonempty_homology_zero_bubbleTensor hN hn d w i)
  obtain ⟨p⟩ := nonempty_pushforwardSnd_twist_bubbleSheaf_iso hN hn d w i
  obtain ⟨c⟩ := nonempty_bubbleTensor_iso hN hn d w i
  refine ⟨T, hT, ⟨e₁ ≪≫ p⟩, nonempty_iso_of_eq rfl ?_
    ⟨e₂ ≪≫ (derivedPushforwardSnd (chartDiagram hN d w)
      ((chartDiagram hn d w).prod (chartDiagram hn d w))).mapIso c.symm⟩, ⟨e₃⟩⟩
  refine (convolution_obj_obj (chartDiagram hn d w) (chartDiagram hN d w) (chartDiagram hn d w)
    _ _).trans ?_
  exact congr rfl (congr (congrArg (fun G => Functor.obj G) (congr rfl (congr rfl (congr rfl rfl))))
    (congr rfl (congr rfl rfl)))

/-- If the pushforward of `O_W ⊗ E_i ⊗ E_{i+1}^∨` is `M` in degree one, the composite has the
twisted diagonal in degree minus one, `M` in degree one and no other cohomology. -/
theorem homology_cupCapConvolution_of_pushforward
    {M : ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules}
    (e : (derivedPushforwardSnd (chartDiagram hN d w)
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).obj
          ((singleFunctor _ 0).obj (bubbleTwistSheaf hN hn d w i)) ≅ (singleFunctor _ 1).obj M) :
    Nonempty ((homologyFunctor _ (-1)).obj (cupCapConvolution hN hn d w i) ≅
        (((chartDiagram hn d w).prod (chartDiagram hn d w)).twist (-d)).obj
          (diagonalSheaf hn d w)) ∧
      Nonempty ((homologyFunctor _ 1).obj (cupCapConvolution hN hn d w i) ≅ M) ∧
      ∀ k : ℤ, k ≠ -1 → k ≠ 1 →
        IsZero ((homologyFunctor _ k).obj (cupCapConvolution hN hn d w i)) := by
  obtain ⟨T, hT, ⟨e₁⟩, e₂, ⟨e₃⟩⟩ := exists_triangle_cupCapConvolution hN hn d w i
  exact homology_of_triangle hT (by omega) ⟨e₁ ≪≫ derivedTwistSingleObjIso _ (-d) (-1) _⟩ e₂
    ⟨e₃ ≪≫ e⟩

/-- **Degrees minus one and one.**  The composite has the diagonal twisted by `-d` in degree minus
one, the diagonal in degree one and no other cohomology. -/
theorem homology_cupCapConvolution :
    Nonempty ((homologyFunctor _ (-1)).obj (cupCapConvolution hN hn d w i) ≅
        (((chartDiagram hn d w).prod (chartDiagram hn d w)).twist (-d)).obj
          (diagonalSheaf hn d w)) ∧
      Nonempty ((homologyFunctor _ 1).obj (cupCapConvolution hN hn d w i) ≅
        diagonalSheaf hn d w) ∧
      ∀ k : ℤ, k ≠ -1 → k ≠ 1 →
        IsZero ((homologyFunctor _ k).obj (cupCapConvolution hN hn d w i)) := by
  obtain ⟨e⟩ := nonempty_pushforwardSnd_bubbleTwistSheaf_iso hN hn d w i
  exact homology_cupCapConvolution_of_pushforward hN hn d w i
    (e ≪≫ ((singleFunctors _).shiftIso (-1) 1 0 rfl).app _)

end KernelCalculus.CautisKamnitzer

end
