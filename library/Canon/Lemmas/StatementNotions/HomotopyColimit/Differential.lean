/-
The graded pieces and the differential of a homotopy colimit.
-/
import Canon.ChainFactorization.HomotopyColimit

/-!
# The differential of a homotopy colimit

## Main results

* `ChainFactorization.hocolim.existsUnique_desc`: in each degree the homotopy colimit is the sum
  over the sequences.
* `ChainFactorization.hocolim.ι_d`, `ChainFactorization.hocolim.ι_d_zero`: the differential on a
  sequence with more than one term.
* `ChainFactorization.hocolim.ι_point_d`, `ChainFactorization.hocolim.ι_pair_d`,
  `ChainFactorization.hocolim.ι_pair_d_zero`, `ChainFactorization.hocolim.ι_triple_d_zero`: the
  differential on sequences with one, two and three terms.
-/

universe v u

noncomputable section

namespace ChainFactorization.hocolim

open CategoryTheory Limits HomologicalComplex₂

variable {P : Type} [Preorder P] {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ J : Type, HasColimitsOfShape (Discrete J) C] (F : P ⥤ ChainComplex C ℕ)

/-- The bicomplex: internal degree, then length. -/
abbrev bicomplex : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  HomologicalComplex₂.flip ((AlgebraicTopology.alternatingFaceMapComplex _).obj (sequenceObject F))

/-- The sequence `x ≤ y`. -/
abbrev pair {x y : P} (h : x ≤ y) : Fin 2 →o P :=
  ⟨![x, y], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The sequence `x`. -/
abbrev point (x : P) : Fin 1 →o P := OrderHom.const _ x

/-- The sequence `x ≤ y ≤ z`. -/
abbrev triple {x y z : P} (h : x ≤ y) (h' : y ≤ z) : Fin 3 →o P :=
  ⟨![x, y, z], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [h.trans h']⟩

/-- The sequence `σ` without its term number `i`. -/
abbrev without {m : ℕ} (σ : Fin (m + 2) →o P) (i : Fin (m + 2)) : Fin (m + 1) →o P :=
  σ.comp i.succAboveOrderEmb.toOrderHom

/-- The inclusion at a sequence with one term. -/
abbrev ι₀ (x : P) (q : ℕ) : (F.obj x).X q ⟶ (hocolim F).X q := ι F (point x) q rfl

/-- The inclusion at a sequence `x ≤ y` in internal degree `0`. -/
abbrev ι₁ {x y : P} (h : x ≤ y) : (F.obj x).X 0 ⟶ (hocolim F).X 1 := ι F (pair h) 0 rfl

/-- In degree `n` the homotopy colimit is the sum of one copy of the degree `q` part of `F x₀` for
each sequence `x₀ ≤ ⋯ ≤ xₘ` with `q + m = n`. -/
theorem existsUnique_desc {n : ℕ} {Z : C}
    (f : ∀ (q m : ℕ) (_ : q + m = n) (σ : Fin (m + 1) →o P), (F.obj (σ 0)).X q ⟶ Z) :
    ∃! p : (hocolim F).X n ⟶ Z, ∀ q m h σ, ι F σ q h ≫ p = f q m h σ := by
  let c (q m : ℕ) := isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval C _ q) _ _
    (coproductIsCoproduct fun σ : Fin ((SimplexCategory.mk m).len + 1) →o P => F.obj (σ 0))
  refine ⟨(bicomplex F).totalDesc (c₁₂ := ComplexShape.down ℕ) fun q m h =>
    Cofan.IsColimit.desc (c q m) (f q m h), fun q m h σ => ?_, fun p hp => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg _ ((bicomplex F).ι_totalDesc _ q m h)).trans
      (Cofan.IsColimit.fac (c q m) (f q m h) σ))
  · refine HomologicalComplex₂.total.hom_ext _ fun q m h => ?_
    refine Eq.trans ?_ ((bicomplex F).ι_totalDesc _ q m h).symm
    refine Cofan.IsColimit.hom_ext (c q m) _ _ fun σ => ?_
    exact ((Category.assoc _ _ _).symm.trans (hp q m h σ)).trans
      (Cofan.IsColimit.fac (c q m) (f q m h) σ).symm

section Faces

variable {m : ℕ} (σ : Fin (m + 2) →o P) (q : ℕ) {n : ℕ} (h : q + m = n)

/-- The face of a sequence that omits the term number `i`. -/
abbrev face (i : Fin (m + 2)) : (F.obj (σ 0)).X q ⟶ (hocolim F).X n :=
  (F.map (homOfLE (σ.monotone (Fin.zero_le (i.succAbove 0))))).f q ≫ ι F (without σ i) q h

/-- The alternating sum of the faces of a sequence. -/
abbrev faces : (F.obj (σ 0)).X q ⟶ (hocolim F).X n :=
  ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • face F σ q h i

set_option backward.isDefEq.respectTransparency false in
theorem ι_d₂ : (Sigma.ι (fun τ : Fin ((SimplexCategory.mk (m + 1)).len + 1) →o P => F.obj (τ 0))
    σ).f q ≫ (bicomplex F).d₂ (ComplexShape.down ℕ) q (m + 1) n = (-1 : ℤ) ^ q • faces F σ q h := by
  have key (i : Fin (m + 2)) : (Sigma.ι (fun τ : Fin ((SimplexCategory.mk (m + 1)).len + 1) →o P =>
        F.obj (τ 0)) σ).f q ≫ ((sequenceObject F).δ i).f q =
      (F.map (homOfLE (σ.monotone (Fin.zero_le (i.succAbove 0))))).f q ≫
        (Sigma.ι (fun τ : Fin ((SimplexCategory.mk m).len + 1) →o P => F.obj (τ 0))
          (without σ i)).f q := by
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f]
    exact congrArg (fun f => HomologicalComplex.Hom.f f q) (Sigma.ι_desc _ _)
  have e : (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • (sequenceObject F).δ i).f q =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • ((sequenceObject F).δ i).f q :=
    map_sum (HomologicalComplex.Hom.fAddMonoidHom (C₁ := (sequenceObject F).obj
      (Opposite.op (SimplexCategory.mk (m + 1)))) q) _ _
  rw [d₂_eq (i₂' := m) (h := by simp) (h' := by simp [h])]
  simp [AlgebraicTopology.AlternatingFaceMapComplex.objD]
  rw [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, e,
    Preadditive.sum_comp, Preadditive.comp_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, reassoc_of% key i]
  rfl

end Faces

set_option backward.isDefEq.respectTransparency false in
/-- The **differential** at a sequence with more than one term, from internal degree `q + 1`. -/
theorem ι_d {m : ℕ} (σ : Fin (m + 2) →o P) (q : ℕ) {n : ℕ} (h : q + 1 + m = n) :
    ι F σ (q + 1) (n := n + 1) (by omega) ≫ (hocolim F).d (n + 1) n =
      (F.obj (σ 0)).d (q + 1) q ≫ ι F σ q (by omega) +
        (-1 : ℤ) ^ (q + 1) • faces F σ (q + 1) h := by
  rw [← ι_d₂]
  show ((Sigma.ι (fun τ : Fin ((SimplexCategory.mk (m + 1)).len + 1) →o P => F.obj (τ 0)) σ).f
      (q + 1) ≫ (bicomplex F).ιTotal (ComplexShape.down ℕ) (q + 1) (m + 1) (n + 1) _) ≫
    ((bicomplex F).D₁ _ (n + 1) n + (bicomplex F).D₂ _ (n + 1) n) = _
  rw [Category.assoc, Preadditive.comp_add, ι_D₁, ι_D₂, Preadditive.comp_add,
    d₁_eq (i₁' := q) (h := by simp) (h' := by simp; omega)]
  refine congrArg (· + _) ?_
  simp
  exact HomologicalComplex.Hom.comm_assoc _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The **differential** at a sequence with more than one term, from internal degree `0`. -/
theorem ι_d_zero {m : ℕ} (σ : Fin (m + 2) →o P) :
    ι F σ 0 (n := m + 1) (by omega) ≫ (hocolim F).d (m + 1) m = faces F σ 0 (by omega) := by
  have h := ι_d₂ F σ 0 (n := m) (by omega)
  rw [pow_zero, one_smul] at h
  rw [← h]
  show ((Sigma.ι (fun τ : Fin ((SimplexCategory.mk (m + 1)).len + 1) →o P => F.obj (τ 0)) σ).f 0 ≫
      (bicomplex F).ιTotal (ComplexShape.down ℕ) 0 (m + 1) (m + 1) _) ≫
    ((bicomplex F).D₁ _ (m + 1) m + (bicomplex F).D₂ _ (m + 1) m) = _
  rw [Category.assoc, Preadditive.comp_add, ι_D₁, ι_D₂,
    HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_add]

set_option backward.isDefEq.respectTransparency false in
/-- On a sequence with one term the differential is that of the complex. -/
theorem ι_point_d (x : P) (q : ℕ) :
    ι₀ F x (q + 1) ≫ (hocolim F).d (q + 1) q = (F.obj x).d (q + 1) q ≫ ι₀ F x q := by
  have hz : (bicomplex F).d₂ (ComplexShape.down ℕ) (q + 1) 0 q = 0 :=
    HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp)
  show ((Sigma.ι (fun τ : Fin ((SimplexCategory.mk 0).len + 1) →o P => F.obj (τ 0)) (point x)).f
      (q + 1) ≫ (bicomplex F).ιTotal (ComplexShape.down ℕ) (q + 1) 0 (q + 1) rfl) ≫
    ((bicomplex F).D₁ _ (q + 1) q + (bicomplex F).D₂ _ (q + 1) q) = _
  rw [Category.assoc, Preadditive.comp_add, ι_D₁, ι_D₂, hz, add_zero,
    d₁_eq (i₁' := q) (h := by simp) (h' := by simp)]
  simp
  exact HomologicalComplex.Hom.comm_assoc _ _ _ _

theorem ι_congr {a : P} {m q n : ℕ} {τ τ' : Fin (m + 1) →o P} (e : τ = τ') (h : a ≤ τ 0)
    (h' : a ≤ τ' 0) (hn : q + m = n) :
    (F.map (homOfLE h)).f q ≫ ι F τ q hn = (F.map (homOfLE h')).f q ≫ ι F τ' q hn := by
  subst e; rfl

omit [∀ J : Type, HasColimitsOfShape (Discrete J) C] in
theorem map_le_rfl_comp (x : P) (q : ℕ) {Z : C} (f : (F.obj x).X q ⟶ Z) :
    (F.map (homOfLE (le_refl x))).f q ≫ f = f :=
  (congrArg (fun g => HomologicalComplex.Hom.f g q ≫ f) (F.map_id x)).trans (Category.id_comp _)

/-- The faces of a sequence `x ≤ y`. -/
theorem faces_pair {x y : P} (h : x ≤ y) (q : ℕ) :
    faces F (pair h) q rfl = (F.map (homOfLE h)).f q ≫ ι₀ F y q - ι₀ F x q := by
  have e0 : without (pair h) 0 = point y := OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)
  have e1 : without (pair h) 1 = point x := OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)
  have h0 : face F (pair h) q rfl 0 = (F.map (homOfLE h)).f q ≫ ι₀ F y q := ι_congr F e0 _ h rfl
  have h1 : face F (pair h) q rfl 1 = ι₀ F x q :=
    (ι_congr F e1 _ le_rfl rfl).trans (map_le_rfl_comp F x q _)
  rw [faces, Fin.sum_univ_two, h0, h1]
  simp
  abel

/-- The differential on a sequence `x ≤ y`, from internal degree `q + 1`. -/
theorem ι_pair_d {x y : P} (h : x ≤ y) (q : ℕ) :
    ι F (pair h) (q + 1) (n := q + 2) rfl ≫ (hocolim F).d (q + 2) (q + 1) =
      (F.obj x).d (q + 1) q ≫ ι F (pair h) q rfl +
        (-1 : ℤ) ^ (q + 1) • ((F.map (homOfLE h)).f (q + 1) ≫ ι₀ F y (q + 1) - ι₀ F x (q + 1)) :=
  (ι_d F (pair h) q rfl).trans (congrArg (_ + _ • ·) (faces_pair F h (q + 1)))

/-- The differential from internal degree `0` on a sequence `x ≤ y`. -/
theorem ι_pair_d_zero {x y : P} (h : x ≤ y) :
    ι₁ F h ≫ (hocolim F).d 1 0 = (F.map (homOfLE h)).f 0 ≫ ι₀ F y 0 - ι₀ F x 0 :=
  (ι_d_zero F (pair h)).trans (faces_pair F h 0)

/-- The differential from internal degree `0` on a sequence `x ≤ y ≤ z`: the signs alternate and
only the face omitting `x` applies the map. -/
theorem ι_triple_d_zero {x y z : P} (h : x ≤ y) (h' : y ≤ z) :
    ι F (triple h h') 0 (n := 2) rfl ≫ (hocolim F).d 2 1 =
      (F.map (homOfLE h)).f 0 ≫ ι₁ F h' - ι₁ F (h.trans h') + ι₁ F h := by
  have e0 : without (triple h h') 0 = pair h' :=
    OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)
  have e1 : without (triple h h') 1 = pair (h.trans h') :=
    OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)
  have e2 : without (triple h h') 2 = pair h :=
    OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)
  have h0 : face F (triple h h') 0 (n := 1) rfl 0 = (F.map (homOfLE h)).f 0 ≫ ι₁ F h' :=
    ι_congr F e0 _ h rfl
  have h1 : face F (triple h h') 0 (n := 1) rfl 1 = ι₁ F (h.trans h') :=
    (ι_congr F e1 _ le_rfl rfl).trans (map_le_rfl_comp F x 0 _)
  have h2 : face F (triple h h') 0 (n := 1) rfl 2 = ι₁ F h :=
    (ι_congr F e2 _ le_rfl rfl).trans (map_le_rfl_comp F x 0 _)
  refine (ι_d_zero F (triple h h')).trans ?_
  rw [faces, Fin.sum_univ_three, h0, h1, h2]
  simp
  abel

end ChainFactorization.hocolim

end
