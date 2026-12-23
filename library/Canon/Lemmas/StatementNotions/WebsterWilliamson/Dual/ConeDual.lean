import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FixedEigenvectors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The eigenvalues on the dual of a cone

Let `X ⟶ X'` be a map over `M`. Let `C` be its cone, and let `A` and `A'` be the cones of `X ⟶ M`
and `X' ⟶ M`. The weights of the stalks of the dual of `C` are among those of the duals of `A` and
`A'`, in the degrees above those of the dual of `A'`.

## Main results

* `WebsterWilliamson.HasEigenvaluesIn.of_distTriang`
-/

open CategoryTheory Limits Pretriangulated Polynomial

noncomputable section

namespace WebsterWilliamson

section

variable {T : Type*} [Category* T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] {K : Type} [Field K]
  (D : T ⥤ (Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ))ᵒᵖ) [D.IsHomological]

/-- The exact sequence of a triangle, for a contravariant homological functor. -/
theorem exact_unop_map {Δ : Triangle T} (hΔ : Δ ∈ distTriang T) :
    Function.Exact (D.map Δ.mor₂).unop.hom (D.map Δ.mor₁).unop.hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((D.map_distinguished_exact Δ hΔ).unop.map (forget₂ (Rep.{1} K _) (ModuleCat.{1} K)))

variable {X X' M A A' C : T} {f : X ⟶ X'} {p : X' ⟶ C} {q : C ⟶ X⟦(1 : ℤ)⟧}
  (hf : Triangle.mk f p q ∈ distTriang T) {a : X ⟶ M} {b : M ⟶ A} {c : A ⟶ X⟦(1 : ℤ)⟧}
  (ha : Triangle.mk a b c ∈ distTriang T) {a' : X' ⟶ M} {b' : M ⟶ A'} {c' : A' ⟶ X'⟦(1 : ℤ)⟧}
  (ha' : Triangle.mk a' b' c' ∈ distTriang T) (h : f ≫ a' = a)

include hf ha ha' h

/-- The eigenvalues on the dual of the cone of a map over `M`. -/
theorem HasEigenvaluesIn.of_distTriang {s : Set K} (hA : HasEigenvaluesIn s (D.obj A).unop)
    (hA' : IsKilledBy s (D.obj A').unop) (h₀ : IsZero (D.obj (A'⟦(-1 : ℤ)⟧))) :
    HasEigenvaluesIn s (D.obj C).unop := by
  obtain ⟨g, hp, hq⟩ := complete_distinguished_triangle_morphism _ _ hf ha (𝟙 X) a'
    (h.trans (Category.id_comp a).symm)
  obtain ⟨g', -, hc⟩ := complete_distinguished_triangle_morphism _ _ ha ha' f (𝟙 M)
    ((Category.comp_id a).trans h.symm)
  replace hq : q = g ≫ c := (Category.comp_id q).symm.trans
    ((congrArg (q ≫ ·) ((shiftFunctor T (1 : ℤ)).map_id X).symm).trans hq)
  obtain ⟨P, -, hP, hP'⟩ := hA'
  let φ {X Y : T} (u : X ⟶ Y) := (D.map u).unop.hom
  have hφ {X Y Z : T} (u : X ⟶ Y) (v : Y ⟶ Z) {w : X ⟶ Z} (h : w = u ≫ v) (x) :
      φ w x = φ u (φ v x) :=
    congr((Quiver.Hom.unop $((congrArg D.map h).trans (D.map_comp u v))).hom x)
  have h₁ {X Y : T} (u : X ⟶ Y) (x) : φ u (aeval ((D.obj Y).unop.ρ (.ofAdd 1, 1)) P x) =
      aeval ((D.obj X).unop.ρ (.ofAdd 1, 1)) P (φ u x) :=
    congr($(comp_aeval_eq ((φ u).isIntertwining' (.ofAdd 1, 1)) P) x)
  refine hA.of_surjective (g := (D.map g).unop) (fun y ↦ ?_) (p := P * P) (fun x hx ↦ ?_)
    fun α hα ↦ hP α ((root_mul.1 hα).elim id id)
  · obtain ⟨m, hm⟩ := (exact_unop_map D (inv_rot_of_distTriang _ ha') (φ p y)).1
      congr(($(h₀.unop.eq_of_src (𝟙 _) 0)).hom _)
    obtain ⟨x, hx⟩ : ∃ x, φ b x = m := (exact_unop_map D ha m).1 ((hφ f a' h.symm m).trans
      ((congrArg (φ f) hm).trans ((exact_unop_map D hf).apply_apply_eq_zero y)))
    obtain ⟨t, ht⟩ : ∃ t, φ q t = y - φ g x := (exact_unop_map D (rot_of_distTriang _ hf) _).1
      ((map_sub (φ p) _ _).trans (sub_eq_zero.2 (hm.symm.trans ((congrArg (φ a') hx.symm).trans
        ((hφ a' b hp x).symm.trans (hφ p g rfl x))))))
    exact ⟨x + φ c t, (map_add (φ g) _ _).trans
      (eq_sub_iff_add_eq'.1 ((hφ g c hq t).symm.trans ht))⟩
  · obtain ⟨z, hz⟩ : ∃ z, φ b' z = φ b x := (exact_unop_map D ha' (φ b x)).1
      ((hφ a' b hp x).symm.trans ((hφ p g rfl x).trans ((congrArg (φ p) hx).trans (map_zero _))))
    obtain ⟨y, hy⟩ : ∃ y, φ c y = aeval ((D.obj A).unop.ρ (.ofAdd 1, 1)) P x :=
      (exact_unop_map D (rot_of_distTriang _ ha) _).1 ((h₁ b x).trans ((congrArg _ hz.symm).trans
        ((h₁ b' z).symm.trans ((congrArg (φ b') congr($hP' z)).trans (map_zero _)))))
    obtain ⟨z', hz'⟩ : ∃ z', φ (-f⟦(1 : ℤ)⟧' ) z' = y :=
      (exact_unop_map D (rot_of_distTriang _ (rot_of_distTriang _ hf)) y).1
        ((hφ g c hq y).trans ((congrArg (φ g) hy).trans ((h₁ g x).trans
          ((congrArg _ hx).trans (map_zero _)))))
    have h₂ : c ≫ (-f⟦(1 : ℤ)⟧' ) = g' ≫ (-c') := (Preadditive.comp_neg c _).trans
      ((congrArg Neg.neg hc).trans (Preadditive.comp_neg (C := T) g' c').symm)
    have h₃ : φ g' (φ (-c') z') = aeval ((D.obj A).unop.ρ (.ofAdd 1, 1)) P x :=
      (hφ g' (-c') h₂ z').symm.trans ((hφ c _ rfl z').trans ((congrArg (φ c) hz').trans hy))
    rw [map_mul]
    exact (congrArg _ h₃.symm).trans ((h₁ g' _).symm.trans
      ((congrArg (φ g') congr($hP' _)).trans (map_zero _)))

end

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {X X' M A A' C : RationalComplex S F E} {f : X ⟶ X'} {p : X' ⟶ C} {q : C ⟶ X⟦(1 : ℤ)⟧}
  (hf : Triangle.mk f p q ∈ distTriang _) {a : X ⟶ M} {b : M ⟶ A} {c : A ⟶ X⟦(1 : ℤ)⟧}
  (ha : Triangle.mk a b c ∈ distTriang _) {a' : X' ⟶ M} {b' : M ⟶ A'} {c' : A' ⟶ X'⟦(1 : ℤ)⟧}
  (ha' : Triangle.mk a' b' c' ∈ distTriang _) (h : f ≫ a' = a)

include hf ha ha' h

/-- The weights of the stalks of the dual of the cone of a map over `M`. -/
theorem hasEigenvaluesIn_largeDual_of_distTriang {P : GeometricPoint S F} {v t : ℤ}
    (hA' : HasDualBounds P t v A') {r : ℕ} {φ : frobeniusPoint^[r] P.toPoint ≅ P.toPoint}
    (hr : r ≠ 0) {j : ℤ} (hj : t ≤ j)
    (hA : HasEigenvaluesIn {α | ∃ u ≤ -v + j, IsWeilNumber (Nat.card k ^ r) u α}
      ((largeDual E φ j).obj ((toLarge S F E).obj A)).unop) :
    HasEigenvaluesIn {α | ∃ u ≤ -v + j, IsWeilNumber (Nat.card k ^ r) u α}
      ((largeDual E φ j).obj ((toLarge S F E).obj C)).unop := by
  obtain ⟨i⟩ := nonempty_shift_largeDual_iso E φ (show j + 1 + -1 = j by lia)
  refine .of_distTriang (toLarge S F E ⋙ largeDual E φ j) hf ha ha' h hA (hA'.isKilledBy φ hr j) ?_
  exact (hA'.isZero φ (j := j + 1) (by lia)).op.of_iso ((largeDual E φ j).mapIso
    (((toLarge S F E).commShiftIso (-1)).app A') ≪≫ i.app _)

end WebsterWilliamson
