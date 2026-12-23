/-
Cocycles on the homotopy colimit of a diagram of complexes.
-/
import Canon.Lemmas.StatementNotions.HomotopyColimit.Differential
import Canon.Lemmas.FieldTheoryResults.BlobGluing.Hocolim

/-!
# Degree one of a homotopy colimit

A family of chain maps `F x ⟶ T` for the pairs `x ≤ y` that is additive along `x ≤ y ≤ z` gives a
map out of degree one of the homotopy colimit of `F` that vanishes on boundaries.

## Main results

* `ChainFactorization.hocolim.exists_cocycle`.
-/

open CategoryTheory Limits

universe w

noncomputable section

namespace ChainFactorization.hocolim

variable {P : Type} [Preorder P] {K : Type w} [CommRing K]
  (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ) {T : ChainComplex (ModuleCat.{w} K) ℕ}

/-- Maps out of degree two of the homotopy colimit are determined on the sequences. -/
theorem hom_ext_two {A : ModuleCat.{w} K} {f g : (hocolim F).X 2 ⟶ A}
    (h : ∀ {q m : ℕ} (hn : q + m = 2) (σ : Fin (m + 1) →o P),
      ι F σ q hn ≫ f = ι F σ q hn ≫ g) : f = g := by
  refine HomologicalComplex₂.total.hom_ext _ fun q m hn => ?_
  refine FieldTheoryResults.BlobGluing.sequenceTerm_hom_ext q fun σ => ?_
  exact (Category.assoc _ _ _).symm.trans ((h hn σ).trans (Category.assoc _ _ _))

/-- Maps for the pairs `x ≤ y` that are additive along sequences give a map out of degree one of the
homotopy colimit that vanishes on boundaries. -/
theorem exists_cocycle (φ : ∀ {x y : P}, x ≤ y → (F.obj x ⟶ T))
    (hφ : ∀ {x y z : P} (h : x ≤ y) (h' : y ≤ z),
      φ (h.trans h') = φ h + F.map (homOfLE h) ≫ φ h') (hT : T.d 1 0 = 0) :
    ∃ Φ : (hocolim F).X 1 ⟶ T.X 0, (hocolim F).d 2 1 ≫ Φ = 0 ∧
      ∀ {x y : P} (h : x ≤ y), ι₁ F h ≫ Φ = (φ h).f 0 := by
  let g : ∀ q m, q + m = 1 → (((bicomplex F).X q).X m ⟶ T.X 0)
    | 0, 1, _ => (Sigma.desc fun σ : Fin 2 →o P => φ (σ.monotone (Fin.zero_le 1))).f 0
    | _, _, _ => 0
  let Φ : (hocolim F).X 1 ⟶ T.X 0 := (bicomplex F).totalDesc (c₁₂ := ComplexShape.down ℕ) g
  have h1 {x y : P} (h : x ≤ y) : ι₁ F h ≫ Φ = (φ h).f 0 := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((bicomplex F).ι_totalDesc
      (c₁₂ := ComplexShape.down ℕ) g 0 1 rfl)).trans ?_)
    exact (HomologicalComplex.comp_f _ _ 0).symm.trans
      (congrArg (fun f => HomologicalComplex.Hom.f f 0) (Sigma.ι_desc _ (pair h)))
  have h0 (x : P) : ι₀ F x 1 ≫ Φ = 0 :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((bicomplex F).ι_totalDesc
      (c₁₂ := ComplexShape.down ℕ) g 1 0 rfl)).trans comp_zero)
  refine ⟨Φ, hom_ext_two F fun {q m} hn σ => ?_, h1⟩
  rw [comp_zero, ← Category.assoc]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : q = 0 ∧ m = 2 ∨ q = 1 ∧ m = 1 ∨ q = 2 ∧ m = 0 := by
    omega
  · obtain ⟨x, y, z, h, h', rfl⟩ : ∃ x y z, ∃ (h : x ≤ y) (h' : y ≤ z), σ = triple h h' :=
      ⟨_, _, _, σ.monotone (by decide : (0 : Fin 3) ≤ 1), σ.monotone (by decide : (1 : Fin 3) ≤ 2),
        OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)⟩
    have key : ((F.map (homOfLE h)).f 0 ≫ ι₁ F h' - ι₁ F (h.trans h') + ι₁ F h) ≫ Φ = 0 := by
      rw [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, h1, h1, h1, hφ h h',
        HomologicalComplex.add_f_apply, HomologicalComplex.comp_f]
      abel
    exact (congrArg (· ≫ Φ) (ι_triple_d_zero F h h')).trans key
  · obtain ⟨x, y, h, rfl⟩ : ∃ x y, ∃ h : x ≤ y, σ = pair h :=
      ⟨_, _, σ.monotone (by decide : (0 : Fin 2) ≤ 1),
        OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)⟩
    have key : ((F.obj x).d 1 0 ≫ ι₁ F h + (-1 : ℤ) ^ 1 •
        ((F.map (homOfLE h)).f 1 ≫ ι₀ F y 1 - ι₀ F x 1)) ≫ Φ = 0 := by
      rw [Preadditive.add_comp, Category.assoc, h1, ← (φ h).comm, hT, comp_zero, zero_add,
        Preadditive.zsmul_comp, Preadditive.sub_comp, Category.assoc, h0, h0, comp_zero, sub_zero,
        smul_zero]
    exact (congrArg (· ≫ Φ) (ι_pair_d F h 0)).trans key
  · obtain ⟨x, rfl⟩ : ∃ x, σ = point x :=
      ⟨σ 0, OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)⟩
    exact (congrArg (· ≫ Φ) (ι_point_d F x 1)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (h0 x)).trans comp_zero))

end ChainFactorization.hocolim

end
