/-
The triangles of a crossing and the inverse of its kernel.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingHoms
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistInverse
import Canon.Lemmas.CategoryTheory.Triangulated.ExtensionTwist
import Canon.Lemmas.StatementNotions.KernelCalculus.Abstract.FunctorValue

/-!
# The triangles of a crossing

The two short exact sequences of a crossing give triangles `Q → O_Z → O_Δ` and
`O_Δ → (O_Z ⊗ E^∨ ⊗ E'){d} → Q{d}`, where `{d}` raises weights by `d`.  By the vanishing of
morphisms between the two components a triangulated functor that sends `O_Δ` to the twisted kernel
and `Q` to the shift of `Q{d}` by minus one sends `O_Z` to `O_Δ`, and the same holds with the two
kernels exchanged.  This is the second Reidemeister move of Cautis and Kamnitzer, for convolution
with one of the kernels.

## Main results

* `KernelCalculus.CautisKamnitzer.exists_distTriang_crossing`,
  `KernelCalculus.CautisKamnitzer.exists_distTriang_twistedCrossing`
* `KernelCalculus.CautisKamnitzer.nonempty_obj_crossing_iso_diagonal`,
  `CautisKamnitzer.nonempty_obj_twistedCrossing_iso_diagonal`
-/

noncomputable section

open KernelCalculus.StatementNotions CategoryTheory Limits Pretriangulated AlgebraicGeometry
  GradedRingDiagram DerivedCategory

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

/-- A short exact sequence gives a triangle on its three objects. -/
theorem exists_distTriang_of_shortExact {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K L M : C} {f : K ⟶ L} {g : L ⟶ M} {h : f ≫ g = 0}
    (hS : (ShortComplex.mk f g h).ShortExact) :
    ∃ (ι : (singleFunctor C 0).obj K ⟶ (singleFunctor C 0).obj L)
      (π : (singleFunctor C 0).obj L ⟶ (singleFunctor C 0).obj M)
      (δ : (singleFunctor C 0).obj M ⟶ ((singleFunctor C 0).obj K)⟦(1 : ℤ)⟧),
      Triangle.mk ι π δ ∈ distTriang _ :=
  ⟨_, _, _, hS.singleTriangle_distinguished⟩

/-- A short exact sequence gives a triangle on any object isomorphic to its first. -/
theorem exists_distTriang_of_iso_left {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {S : ShortComplex C} (hS : S.ShortExact) {M : C} (e : S.X₁ ≅ M) :
    ∃ (ι : (singleFunctor C 0).obj M ⟶ (singleFunctor C 0).obj S.X₂)
      (π : (singleFunctor C 0).obj S.X₂ ⟶ (singleFunctor C 0).obj S.X₃)
      (δ : (singleFunctor C 0).obj S.X₃ ⟶ ((singleFunctor C 0).obj M)⟦(1 : ℤ)⟧),
      Triangle.mk ι π δ ∈ distTriang _ :=
  ⟨_, _, _, (ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₂ := ShortComplex.mk (e.inv ≫ S.f) S.g (by simp)) e (Iso.refl _)
      (Iso.refl _) (by simp) (by simp)) hS).singleTriangle_distinguished⟩

/-- An exact functor takes a short exact sequence to a triangle on any object isomorphic to the
value at its first. -/
theorem exists_distTriang_map_of_iso_left {C D : Type*} [Category* C] [Abelian C] [Category* D]
    [Abelian D] [HasDerivedCategory D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K L M : C) {f : K ⟶ L} {g : L ⟶ M}
    {h : f ≫ g = 0} (hS : (ShortComplex.mk f g h).ShortExact) {K' L' M' : D} (e : F.obj K ≅ K')
    (hL : F.obj L = L') (hM : F.obj M = M') :
    ∃ (ι : (singleFunctor D 0).obj K' ⟶ (singleFunctor D 0).obj L')
      (π : (singleFunctor D 0).obj L' ⟶ (singleFunctor D 0).obj M')
      (δ : (singleFunctor D 0).obj M' ⟶ ((singleFunctor D 0).obj K')⟦(1 : ℤ)⟧),
      Triangle.mk ι π δ ∈ distTriang _ := by
  subst hL hM
  exact exists_distTriang_of_iso_left (hS.map_of_exact F) e

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ) (i : Fin (n + 1))

/-- A kernel in degree zero. -/
@[reducible] def inDegreeZero (M : (crossingProduct hn d w).Modules) :
    DerivedCategory (crossingProduct hn d w).Modules :=
  (singleFunctor (crossingProduct hn d w).Modules 0).obj M

/-- It is the sheaf in degree zero on the product of the two varieties. -/
theorem inDegreeZero_eq (M : (crossingProduct hn d w).Modules) :
    inDegreeZero hn d w M =
      (singleFunctor ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0).obj M :=
  (functorValue_eq (singleFunctor (crossingProduct hn d w).Modules 0) M).symm.trans
    (functorValue_eq (singleFunctor ((chartDiagram hn d w).prod (chartDiagram hn d w)).Modules 0) M)

/-- The twisted kernel `O_Z ⊗ E^∨ ⊗ E'` with all weights raised by `d`, so that it begins with
`O_Δ`. -/
@[reducible] def normalisedTwistedCrossing : (crossingProduct hn d w).Modules :=
  ((crossingProduct hn d w).twist d).obj (twistedCrossingSheaf d w hn i)

/-- The end of the normalised twisted kernel: `Q` with all weights raised by `d`. -/
@[reducible] def normalisedCapComponent : (crossingProduct hn d w).Modules :=
  ((crossingProduct hn d w).twist d).obj (capComponentSheaf hn d w i)

/-- **The triangle `Q → O_Z → O_Δ`.** -/
theorem exists_distTriang_crossing :
    ∃ (j : inDegreeZero hn d w (capComponentSheaf hn d w i) ⟶
        inDegreeZero hn d w (crossingSheaf d w hn i))
      (p : inDegreeZero hn d w (crossingSheaf d w hn i) ⟶
        inDegreeZero hn d w (diagonalSheaf hn d w))
      (δ : inDegreeZero hn d w (diagonalSheaf hn d w) ⟶
        (inDegreeZero hn d w (capComponentSheaf hn d w i))⟦(1 : ℤ)⟧),
      Triangle.mk j p δ ∈ distTriang _ := by
  obtain ⟨f, g, h, hS⟩ := shortExact_crossingSheaf hn d w i
  exact exists_distTriang_of_shortExact hS

/-- **The triangle `O_Δ → (O_Z ⊗ E^∨ ⊗ E'){d} → Q{d}`.** -/
theorem exists_distTriang_twistedCrossing :
    ∃ (ι : inDegreeZero hn d w (diagonalSheaf hn d w) ⟶
        inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
      (π : inDegreeZero hn d w (normalisedTwistedCrossing hn d w i) ⟶
        inDegreeZero hn d w (normalisedCapComponent hn d w i))
      (δ : inDegreeZero hn d w (normalisedCapComponent hn d w i) ⟶
        (inDegreeZero hn d w (diagonalSheaf hn d w))⟦(1 : ℤ)⟧),
      Triangle.mk ι π δ ∈ distTriang _ :=
  exists_distTriang_map_of_iso_left ((crossingProduct hn d w).twist d)
    (((crossingProduct hn d w).twist (-d)).obj (diagonalSheaf hn d w))
    (twistedCrossingSheaf d w hn i) (capComponentSheaf hn d w i)
    (shortExact_twistedCrossingSheaf hn d w i)
    (twistTwistIso (diagonalSheaf hn d w) (add_neg_cancel d)) rfl rfl

/-- There is no morphism `Q → O_Δ`. -/
theorem capComponent_hom_diagonal_eq_zero
    (f : inDegreeZero hn d w (capComponentSheaf hn d w i) ⟶
      inDegreeZero hn d w (diagonalSheaf hn d w)) : f = 0 := by
  refine DerivedCategory.single_hom_eq_zero (fun g => ?_) f
  rw [← cancel_mono (twistZeroIso (diagonalSheaf hn d w)).inv, zero_comp]
  exact hom_capComponentSheaf_diagonalSheaf_eq_zero hn d w i 0 _

/-- There is no morphism `O_Δ → Q{d}`. -/
theorem diagonal_hom_normalisedCapComponent_eq_zero
    (f : inDegreeZero hn d w (diagonalSheaf hn d w) ⟶
      inDegreeZero hn d w (normalisedCapComponent hn d w i)) : f = 0 := by
  refine DerivedCategory.single_hom_eq_zero (fun g => eq_zero_of_twist_map_eq_zero (-d) ?_) f
  rw [← cancel_mono (twistTwistIso (capComponentSheaf hn d w i) (neg_add_cancel d)).hom, zero_comp]
  exact hom_diagonalSheaf_capComponentSheaf_eq_zero hn d w i (-d) _

/-- The nonzero endomorphisms of `Q{d}` are invertible. -/
theorem isIso_normalisedCapComponent
    (f : inDegreeZero hn d w (normalisedCapComponent hn d w i) ⟶
      inDegreeZero hn d w (normalisedCapComponent hn d w i)) (hf : f ≠ 0) : IsIso f := by
  refine DerivedCategory.isIso_of_single_end (fun g hg => ?_) f hf
  let e := twistTwistIso (capComponentSheaf hn d w i) (neg_add_cancel d)
  obtain ⟨c, hc⟩ := exists_eq_smul_id_capComponentSheaf hn d w i
    (e.inv ≫ ((crossingProduct hn d w).twist (-d)).map g ≫ e.hom)
  have hg' : g = c • 𝟙 _ := by
    refine sub_eq_zero.1 (eq_zero_of_twist_map_eq_zero (-d) ?_)
    rw [Functor.map_sub, sub_eq_zero]
    calc _ = e.hom ≫ (e.inv ≫ ((crossingProduct hn d w).twist (-d)).map g ≫ e.hom) ≫ e.inv := by
          simp
      _ = c • 𝟙 _ := by rw [hc]; simp
      _ = _ := by ext; rfl
  rcases eq_or_ne c 0 with rfl | h0
  · exact absurd (hg'.trans (zero_smul ℂ _)) hg
  · exact ⟨c⁻¹ • 𝟙 _, by simp [hg', smul_smul, h0], by simp [hg', smul_smul, h0]⟩

section Inverse

variable {D : Type*} [Category* D] [Preadditive D]
  (F : DerivedCategory (crossingProduct hn d w).Modules ⥤
    DerivedCategory (crossingProduct hn d w).Modules) [F.CommShift ℤ] [F.IsTriangulated]
  (G : DerivedCategory (crossingProduct hn d w).Modules ⥤ D) [G.Additive]

/-- **The second Reidemeister move, first order of the kernels**: a functor with the values of the
convolution with the twisted kernel on `O_Δ` and `Q` sends `O_Z` to `O_Δ`. -/
theorem nonempty_obj_crossing_iso_diagonal
    (u : F.obj (inDegreeZero hn d w (diagonalSheaf hn d w)) ≅
      inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))
    (k : (F.obj (inDegreeZero hn d w (capComponentSheaf hn d w i)))⟦(1 : ℤ)⟧ ≅
      inDegreeZero hn d w (normalisedCapComponent hn d w i))
    (hG : ¬ IsZero (G.obj (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))))
    (h : ∀ f : G.obj (F.obj (inDegreeZero hn d w (crossingSheaf d w hn i))) ⟶
      G.obj (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)), f = 0) :
    Nonempty (F.obj (inDegreeZero hn d w (crossingSheaf d w hn i)) ≅
      inDegreeZero hn d w (diagonalSheaf hn d w)) := by
  obtain ⟨j, p, δ', hT⟩ := exists_distTriang_crossing hn d w i
  obtain ⟨ι, π, δ, hU⟩ := exists_distTriang_twistedCrossing hn d w i
  exact nonempty_obj_iso_of_extensions hU hT F u k
    (diagonal_hom_normalisedCapComponent_eq_zero hn d w i)
    (isIso_normalisedCapComponent hn d w i) G hG h

/-- **The second Reidemeister move, second order of the kernels**: a functor with the values of the
convolution with the kernel `O_Z` on `O_Δ` and `Q{d}` sends the twisted kernel to `O_Δ`. -/
theorem nonempty_obj_twistedCrossing_iso_diagonal
    (u : F.obj (inDegreeZero hn d w (diagonalSheaf hn d w)) ≅
      inDegreeZero hn d w (crossingSheaf d w hn i))
    (k : F.obj (inDegreeZero hn d w (normalisedCapComponent hn d w i)) ≅
      (inDegreeZero hn d w (capComponentSheaf hn d w i))⟦(1 : ℤ)⟧)
    (hG : ¬ IsZero (G.obj (inDegreeZero hn d w (crossingSheaf d w hn i))))
    (h : ∀ f : G.obj (inDegreeZero hn d w (crossingSheaf d w hn i)) ⟶
      G.obj (F.obj (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))), f = 0) :
    Nonempty (F.obj (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)) ≅
      inDegreeZero hn d w (diagonalSheaf hn d w)) := by
  obtain ⟨j, p, δ', hT⟩ := exists_distTriang_crossing hn d w i
  obtain ⟨ι, π, δ, hU⟩ := exists_distTriang_twistedCrossing hn d w i
  exact nonempty_obj_iso_of_extensions' hU hT F u k
    (capComponent_hom_diagonal_eq_zero hn d w i)
    (isIso_single_capComponentSheaf hn d w i) G hG h

end Inverse

end KernelCalculus.CautisKamnitzer

end
