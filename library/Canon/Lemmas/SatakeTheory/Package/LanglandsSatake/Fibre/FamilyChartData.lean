import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyPairChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyShear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameChartImmersion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GraphTranslations

/-!
# The charts of the family of pairs

Let `F` be frames with a root over `R`, where `Spec R` is a chart `W` of the windows times the
line of roots, and let a chart of the graphs over an open `U` be the jets grafted with `F` over
`W`.  The map to pairs is there the shear of the second lattice by the jets, the projection
forgetting the jets and the action of the rows of `F`: so the family of pairs has a chart over `U`
whose target is closed, and a module invariant under the jets on the second factor satisfies its
hypothesis.

## Main definitions

* `LanglandsSatake.jetVariety`, `LanglandsSatake.jetActMap`, `LanglandsSatake.jetShear`
* `LanglandsSatake.chartGraft`
* `LanglandsSatake.FrameRows.rowsMap`, `LanglandsSatake.FrameRows.pairChart`

## Main results

* `LanglandsSatake.FrameRows.isClosedImmersion_pairChart_ι`
* `LanglandsSatake.FrameRows.nonempty_pairChart_invariance`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

open scoped Polynomial

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc
  prod.map_fst prod.map_snd prod.map_fst_assoc prod.map_snd_assoc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N a : ℕ}

section Jets

variable {Z : Over (Spec (CommRingCat.of k))}

/-- A lattice moved by matrices over the jets of a point. -/
def shearHom (j₀ : Z ⟶ baseOver k (JetAlgebra k H (2 * a)))
    (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) (JetAlgebra k H (2 * a)))
    (hC : ∀ j, ∃ D, C j * D = 1) : Z ⨯ ρ.latticeAmbient a k ⟶ Z ⨯ ρ.latticeAmbient a k :=
  prod.lift prod.fst (latticeShear ρ (prod.fst ≫ j₀) prod.snd C hC)

/-- Moving by matrices and then by inverse ones changes nothing. -/
theorem shearHom_comp (j₀ : Z ⟶ baseOver k (JetAlgebra k H (2 * a)))
    {C D : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) (JetAlgebra k H (2 * a))}
    (hC : ∀ j, ∃ E, C j * E = 1) (hD : ∀ j, ∃ E, D j * E = 1) (h : ∀ j, C j * D j = 1) :
    shearHom j₀ C hC ≫ shearHom j₀ D hD = 𝟙 _ := by
  refine Limits.prod.hom_ext (by simp [shearHom]) ?_
  refine Eq.trans ?_ (((latticeShear_latticeShear ρ
    (prod.fst ≫ j₀ : Z ⨯ ρ.latticeAmbient a k ⟶ _) prod.snd hC hD h)).trans
      (Category.id_comp _).symm)
  simp [shearHom, latticeShear, prod.comp_lift_assoc]

/-- The shear keeps the point. -/
@[reassoc]
theorem shearHom_jet_fst (j₀ : Z ⟶ affineJetScheme k H (2 * a)) :
    shearHom j₀ (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫ prod.fst =
      prod.fst :=
  prod.lift_fst _ _

/-- The lattice after the shear by jets is that moved by the jet. -/
@[reassoc]
theorem shearHom_jet_snd (j₀ : Z ⟶ affineJetScheme k H (2 * a)) :
    shearHom j₀ (fun j => ρ.jetMatrix j a) (fun j => ρ.jetMatrix_rightInverse j a) ≫ prod.snd =
      prod.lift (prod.fst ≫ j₀ ≫ jetGraph ρ a) prod.snd ≫ graphAct ρ a a := by
  refine (prod.lift_snd _ _).trans (congrArg (· ≫ graphAct ρ a a) ?_)
  exact congrArg (fun v => prod.lift v prod.snd) (Category.assoc _ _ _)

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))]

variable (k H a) in
/-- The jets of order `2a` as a smooth variety. -/
abbrev jetVariety : SmoothVariety k :=
  parameterVariety k (JetAlgebra k H (2 * a))

variable (ρ a) in
/-- The jets acting on the windows. -/
def jetActMap : prodVariety (jetVariety k H a) (ambientVariety ρ a) ⟶ ambientVariety ρ a :=
  ObjectProperty.homMk (prod.map (jetGraph ρ a) (𝟙 _) ≫ graphAct ρ a a)

variable (ρ) in
/-- **The shear of a lattice by the jets of a point.** -/
def jetShear {Z : SmoothVariety k} (j₀ : Z ⟶ jetVariety k H a) :
    prodVariety Z (ambientVariety ρ a) ≅ prodVariety Z (ambientVariety ρ a) where
  hom := ObjectProperty.homMk
    (shearHom j₀.hom (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a)
  inv := ObjectProperty.homMk (shearHom j₀.hom (fun j => (ρ.jetMatrix j a)⁻¹) fun j =>
    ⟨_, Matrix.nonsing_inv_mul _ (isUnit_det_jetMatrix ρ a j)⟩)
  hom_inv_id := ObjectProperty.hom_ext _ (shearHom_comp j₀.hom _ _ fun j =>
    Matrix.mul_nonsing_inv _ (isUnit_det_jetMatrix ρ a j))
  inv_hom_id := ObjectProperty.hom_ext _ (shearHom_comp j₀.hom _ _ fun j =>
    Matrix.nonsing_inv_mul _ (isUnit_det_jetMatrix ρ a j))

end Jets

section Category

variable {C : Type*} [Category C] [HasBinaryProducts C] {Z S J W R A L M X Y B : C}

/-- A map on a chart times a line: a map of the chart beside the coordinates of the line,
followed by a map out of both. -/
def chartGraft (j : Z ⟶ J) (x : Z ⟶ W) (θ : W ⨯ S ≅ R) (G : J ⨯ R ⟶ A) : Z ⨯ S ⟶ A :=
  prod.lift (prod.fst ≫ j) (prod.map x (𝟙 S) ≫ θ.hom) ≫ G

/-- A graft over a line, multiplied with an identity. -/
theorem parameterProdMap_chartGraft {j : Z ⟶ J} {x : Z ⟶ W} {θ : W ⨯ S ≅ R} {G : J ⨯ R ⟶ A ⨯ S}
    {g : Z ⨯ S ⟶ A ⨯ S} (hg' : g = chartGraft j x θ G) (hg : g ≫ prod.snd = prod.snd) :
    parameterProdMap g (𝟙 (L ⨯ S)) =
      prod.lift
        (prod.lift ((prod.map prod.fst (𝟙 S) ≫
          prod.lift (prod.fst ≫ j) (prod.map x (𝟙 S) ≫ θ.hom)) ≫ G ≫ prod.fst)
          (prod.fst ≫ prod.snd))
        ((prod.map prod.fst (𝟙 S) ≫
          prod.lift (prod.fst ≫ j) (prod.map x (𝟙 S) ≫ θ.hom)) ≫ G ≫ prod.snd) := by
  have e : (prod.map prod.fst (𝟙 S) ≫ prod.lift (prod.fst ≫ j) (prod.map x (𝟙 S) ≫ θ.hom)) ≫ G =
      (prod.map prod.fst (𝟙 S) : (Z ⨯ L) ⨯ S ⟶ _) ≫ g := by
    rw [hg', chartGraft, Category.assoc]
  rw [← Category.assoc _ G, ← Category.assoc _ G, e, Category.assoc, Category.assoc, hg,
    prod.map_snd, Category.comp_id, parameterProdMap, Category.id_comp, prod.map_fst]

/-- The parameters of a chart moved to the last place. -/
def baseExchange (θ : W ⨯ S ≅ R) (V : C) : (W ⨯ V) ⨯ S ≅ V ⨯ R where
  hom := prod.lift (prod.fst ≫ prod.snd) (prod.map prod.fst (𝟙 _) ≫ θ.hom)
  inv := prod.lift (prod.lift (prod.snd ≫ θ.inv ≫ prod.fst) prod.fst)
    (prod.snd ≫ θ.inv ≫ prod.snd)
  hom_inv_id := by
    apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext <;> simp
    · simp
  inv_hom_id := by
    apply Limits.prod.hom_ext
    · simp
    · have e : prod.lift (prod.lift (prod.snd ≫ θ.inv ≫ prod.fst) prod.fst)
          (prod.snd ≫ θ.inv ≫ prod.snd) ≫ prod.map prod.fst (𝟙 S) =
          (prod.snd : V ⨯ R ⟶ _) ≫ θ.inv := by
        apply Limits.prod.hom_ext <;> simp
      simp [reassoc_of% e]

/-- A map over the parameters of a chart, on the chart times a line. -/
def baseExchangeMap (θ : W ⨯ S ≅ R) (f : L ⨯ R ⟶ M ⨯ R) : (W ⨯ L) ⨯ S ⟶ (W ⨯ M) ⨯ S :=
  (baseExchange θ L).hom ≫ f ≫ (baseExchange θ M).inv

/-- It keeps the chart and the parameter. -/
theorem baseExchangeMap_map_fst (θ : W ⨯ S ≅ R) {f : L ⨯ R ⟶ M ⨯ R} (hf : f ≫ prod.snd = prod.snd) :
    baseExchangeMap θ f ≫ prod.map prod.fst (𝟙 S) = prod.map prod.fst (𝟙 S) := by
  have e : (baseExchange θ M).inv ≫ prod.map prod.fst (𝟙 S) = prod.snd ≫ θ.inv := by
    apply Limits.prod.hom_ext <;> simp [baseExchange]
  rw [baseExchangeMap, Category.assoc, Category.assoc, e, reassoc_of% hf]
  simp [baseExchange]

/-- A map to pairs over a parameter is determined by its two parts. -/
theorem parameterPair_hom_ext {f g : A ⟶ (Y ⨯ M) ⨯ S}
    (h₁ : f ≫ prod.map prod.fst (𝟙 S) = g ≫ prod.map prod.fst (𝟙 S))
    (h₂ : f ≫ prod.fst ≫ prod.snd = g ≫ prod.fst ≫ prod.snd) : f = g := by
  have h₃ := congrArg (· ≫ prod.fst) h₁
  have h₄ := congrArg (· ≫ prod.snd) h₁
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext
    · simpa using h₃
    · simpa using h₂
  · simpa using h₄

/-- **The map to pairs on a chart.**  If on a graft the second part of `π` is an action `α`
followed by `f`, then on the graft `π` is the shear `t` by `α`, the projection to the parameters,
`f` and the first part. -/
theorem parameterProdMap_comp_pair {j : Z ⟶ J} {x : Z ⟶ W} {θ : W ⨯ S ≅ R} {G : J ⨯ R ⟶ A ⨯ S}
    {g : Z ⨯ S ⟶ A ⨯ S} (hg' : g = chartGraft j x θ G) (hg : g ≫ prod.snd = prod.snd)
    {π : (A ⨯ L) ⨯ S ⟶ (Y ⨯ M) ⨯ S} {q : A ⨯ S ⟶ Y ⨯ S}
    (hπ : π ≫ prod.map prod.fst (𝟙 S) = prod.map prod.fst (𝟙 S) ≫ q)
    {c : J ⟶ B} {α : B ⨯ L ⟶ L} {f : L ⨯ R ⟶ M ⨯ R} (hf : f ≫ prod.snd = prod.snd)
    (hs : ∀ (p : (Z ⨯ L) ⨯ S ⟶ J ⨯ R) (w : (Z ⨯ L) ⨯ S ⟶ L),
      prod.lift (prod.lift (p ≫ G ≫ prod.fst) w) (p ≫ G ≫ prod.snd) ≫ π ≫ prod.fst ≫ prod.snd =
        prod.lift (prod.lift (p ≫ prod.fst ≫ c) w ≫ α) (p ≫ prod.snd) ≫ f ≫ prod.fst)
    {t : Z ⨯ L ⟶ Z ⨯ L} (h₁ : t ≫ prod.fst = prod.fst)
    (h₂ : t ≫ prod.snd = prod.lift (prod.fst ≫ j ≫ c) prod.snd ≫ α)
    {e : X ⨯ S ⟶ Y ⨯ S} (he : e ≫ prod.snd = prod.snd) {u : W ⟶ X} {y : Z ⟶ X} (hx : x ≫ u = y)
    (hγ : g ≫ q = prod.map y (𝟙 S) ≫ e) :
    parameterProdMap g (𝟙 (L ⨯ S)) ≫ π =
      prod.map t (𝟙 S) ≫ prod.map (prod.map x (𝟙 L)) (𝟙 S) ≫ baseExchangeMap θ f ≫
        parameterProdMap (prod.map u (𝟙 S) ≫ e) (𝟙 (M ⨯ S)) := by
  subst hx
  refine parameterPair_hom_ext ?_ ?_
  · have hu : (prod.map u (𝟙 S) ≫ e) ≫ prod.snd = prod.snd := by
      rw [Category.assoc, he, prod.map_snd, Category.comp_id]
    have h : prod.map t (𝟙 S) ≫ prod.map (prod.map x (𝟙 L)) (𝟙 S) ≫ prod.map prod.fst (𝟙 S) =
        prod.map prod.fst (𝟙 S) ≫ prod.map x (𝟙 S) := by
      simp only [prod.map_map, Category.comp_id, prod.map_fst, reassoc_of% h₁]
    simp only [Category.assoc]
    rw [hπ, parameterProdMap_map_fst_assoc hg, hγ, parameterProdMap_map_fst hu,
      ← Category.assoc (baseExchangeMap θ f), baseExchangeMap_map_fst θ hf, ← Category.assoc _ _ e,
      prod.map_comp_id, ← Category.assoc, ← Category.assoc, ← h]
    simp only [Category.assoc]
  · have hM : parameterProdMap (prod.map u (𝟙 S) ≫ e) (𝟙 (M ⨯ S)) ≫ prod.fst ≫ prod.snd =
        prod.fst ≫ prod.snd := by
      simp [parameterProdMap]
    have hi : (baseExchange θ M).inv ≫ prod.fst ≫ prod.snd = prod.fst := by
      simp [baseExchange]
    rw [parameterProdMap_chartGraft hg' hg, Category.assoc, hs]
    simp only [Category.assoc, hM, baseExchangeMap, hi]
    rw [← Category.assoc _ _ (f ≫ _), ← Category.assoc _ _ (f ≫ _)]
    refine congrArg (· ≫ f ≫ prod.fst) ?_
    apply Limits.prod.hom_ext
    · simp [baseExchange, h₂, prod.comp_lift_assoc]
    · simp [baseExchange, reassoc_of% h₁]

end Category

/-- The map to pairs on a chart, for smooth varieties whose schemes are given up to equality. -/
theorem prodVarietyParameterMap_comp_pair {Z S W A L M X Y : SmoothVariety k}
    {J R B S' A' L' M' Y' : Over (Spec (CommRingCat.of k))} (hS : S.obj = S') (hA : A.obj = A')
    (hL : L.obj = L') (hM : M.obj = M') (hY : Y.obj = Y') {j : Z.obj ⟶ J} {x : Z ⟶ W}
    {θ : W.obj ⨯ S' ≅ R} {G : J ⨯ R ⟶ A' ⨯ S'} {g : prodVariety Z S ⟶ prodVariety A S}
    (hg' : HEq g.hom (chartGraft j x.hom θ G))
    (hg : g ≫ prodVarietySnd A S = prodVarietySnd Z S)
    {π : prodVariety (prodVariety A L) S ⟶ prodVariety (prodVariety Y M) S}
    {π' : (A' ⨯ L') ⨯ S' ⟶ (Y' ⨯ M') ⨯ S'} (hπ' : HEq π.hom π')
    {q : prodVariety A S ⟶ prodVariety Y S} (hπ : π ≫ parameterFst Y M S = parameterFst A L S ≫ q)
    {c : J ⟶ B} {α : B ⨯ L' ⟶ L'} {f : L' ⨯ R ⟶ M' ⨯ R} (hf : f ≫ prod.snd = prod.snd)
    (hs : ∀ (p : (Z.obj ⨯ L') ⨯ S' ⟶ J ⨯ R) (w : (Z.obj ⨯ L') ⨯ S' ⟶ L'),
      prod.lift (prod.lift (p ≫ G ≫ prod.fst) w) (p ≫ G ≫ prod.snd) ≫ π' ≫ prod.fst ≫ prod.snd =
        prod.lift (prod.lift (p ≫ prod.fst ≫ c) w ≫ α) (p ≫ prod.snd) ≫ f ≫ prod.fst)
    {t : prodVariety Z L ⟶ prodVariety Z L} {t' : Z.obj ⨯ L' ⟶ Z.obj ⨯ L'} (ht : HEq t.hom t')
    (h₁ : t' ≫ prod.fst = prod.fst)
    (h₂ : t' ≫ prod.snd = prod.lift (prod.fst ≫ j ≫ c) prod.snd ≫ α)
    {r : prodVariety (prodVariety W L) S ⟶ prodVariety (prodVariety W M) S}
    (hr : HEq r.hom (baseExchangeMap θ f))
    {e : prodVariety X S ⟶ prodVariety Y S} (he : e ≫ prodVarietySnd Y S = prodVarietySnd X S)
    {u : W ⟶ X} {y : Z ⟶ X} (hx : x ≫ u = y) (hγ : g ≫ q = prodVarietyMap y S ≫ e)
    {σ : prodVariety (prodVariety Z L) S ⟶ prodVariety (prodVariety A L) S}
    (hσ : σ = prodVarietyParameterMap g (𝟙 (prodVariety L S)))
    {τ : prodVariety (prodVariety Z L) S ⟶ prodVariety (prodVariety Z L) S}
    (hτ : τ = prodVarietyMap t S)
    {ε : prodVariety (prodVariety W M) S ⟶ prodVariety (prodVariety Y M) S}
    (hε : ε = prodVarietyParameterMap (prodVarietyMap u S ≫ e) (𝟙 (prodVariety M S))) :
    σ ≫ π = τ ≫ prodVarietyMap (prodVarietyMap x L) S ≫ r ≫ ε := by
  subst hS hA hL hM hY hσ hτ hε
  cases hπ'
  cases ht
  obtain rfl : r = ObjectProperty.homMk (baseExchangeMap θ f) :=
    ObjectProperty.hom_ext _ (eq_of_heq hr)
  exact ObjectProperty.hom_ext _ (parameterProdMap_comp_pair (eq_of_heq hg')
    (congrArg (fun m => m.hom) hg) (congrArg (fun m => m.hom) hπ) hf hs h₁ h₂
    (congrArg (fun m => m.hom) he) (congrArg (fun m => m.hom) hx) (congrArg (fun m => m.hom) hγ))

/-- The second lattice of the map to pairs of a family. -/
theorem familyRootPair_fst_snd {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) {a : ℕ} {R : Type u} [CommRing R] [Algebra k R] (s : R) (B : ℕ)
    (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyRootPair ρ s B f hf hfa ≫ prod.fst ≫ prod.snd =
      pairShift ρ s B ≫ prod.fst ≫ graphAct ρ a B := by
  have h : familyPair ρ B f hf hfa ≫ prod.fst ≫ prod.snd = prod.fst ≫ graphAct ρ a B :=
    (prod.lift_fst_assoc _ _ _).trans (prod.lift_snd _ _)
  rw [familyRootPair_eq, Category.assoc, h]

/-- An exchange of a closed immersion is one. -/
theorem isClosedImmersion_baseExchangeMap {W S R L M : Over (Spec (CommRingCat.of k))}
    (θ : W ⨯ S ≅ R)
    (f : L ⨯ R ⟶ M ⨯ R) [IsClosedImmersion f.left] : IsClosedImmersion
        (baseExchangeMap θ f).left := by
  have h₁ : IsIso (baseExchange θ L).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (baseExchange θ L).hom))
  have h₂ : IsIso (baseExchange θ M).inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (baseExchange θ M).inv))
  exact inferInstanceAs (IsClosedImmersion ((baseExchange θ L).hom.left ≫ f.left ≫
    (baseExchange θ M).inv.left))

namespace FrameRows

variable {R : Type u} [CommRing R] [Algebra k R] (F : FrameRows ρ N a R)

section Rows

variable {W : Over (Spec (CommRingCat.of k))} (θ : W ⨯ baseOver k k[X] ≅ baseOver k R)

/-- The action of the rows of a chart. -/
def rowsHom : (W ⨯ ρ.latticeAmbient a k) ⨯ baseOver k k[X] ⟶
    (W ⨯ ρ.latticeAmbient (N + a) k) ⨯ baseOver k k[X] :=
  baseExchangeMap θ (familyActHom ρ F.rows F.exists_rightInverse_rows)

/-- The rows are a closed immersion. -/
theorem isClosedImmersion_rowsHom : IsClosedImmersion (F.rowsHom θ).left := by
  have := isClosedImmersion_familyActHom ρ F.rows F.exists_rightInverse_rows
  exact isClosedImmersion_baseExchangeMap θ _

end Rows

attribute [local instance] smooth_line

section Rows

variable {W : SmoothVariety k} (θ : W.obj ⨯ baseOver k k[X] ≅ baseOver k R)

/-- **The action of the rows of a chart.** -/
def rowsMap :
    prodVariety (prodVariety W (ambientVariety ρ a)) (parameterVariety k k[X]) ⟶
      prodVariety (prodVariety W (ambientVariety ρ (N + a))) (parameterVariety k k[X]) :=
  ObjectProperty.homMk (F.rowsHom θ)

/-- The rows keep the chart and the parameter. -/
theorem rowsMap_fst :
    F.rowsMap θ ≫ parameterFst W (ambientVariety ρ (N + a)) (parameterVariety k k[X]) =
      parameterFst W (ambientVariety ρ a) (parameterVariety k k[X]) :=
  ObjectProperty.hom_ext _
    (baseExchangeMap_map_fst θ (familyActHom_snd ρ F.rows F.exists_rightInverse_rows))

instance : IsClosedImmersion (toSchemeHom (F.rowsMap θ)) :=
  F.isClosedImmersion_rowsHom θ

end Rows

/-- The point and the lattice after the shear are those of the action of the jets. -/
theorem map_shear_point {Z X' S : Over (Spec (CommRingCat.of k))}
    (j₀ : Z ⟶ affineJetScheme k H (2 * a)) (r : Z ⟶ X') :
    prod.map (shearHom j₀ (fun j => ρ.jetMatrix j a) fun j => ρ.jetMatrix_rightInverse j a)
        (𝟙 S) ≫ prod.fst ≫ prod.map r (𝟙 _) =
      prod.lift (prod.fst ≫ prod.fst ≫ r) (prod.fst ≫ prod.map j₀ (𝟙 (ρ.latticeAmbient a k))) ≫
        prod.map (𝟙 X') (prod.map (jetGraph ρ a) (𝟙 _) ≫ graphAct ρ a a) := by
  apply Limits.prod.hom_ext <;>
    simp [shearHom_jet_fst_assoc, shearHom_jet_snd, prod.comp_lift_assoc]
  rw [← Category.assoc prod.fst (prod.map _ _)]
  congr 1
  apply Limits.prod.hom_ext <;> simp

/-- The point and the lattice are those of the projection from the jets. -/
theorem map_point {Z X' S : Over (Spec (CommRingCat.of k))}
    (j₀ : Z ⟶ affineJetScheme k H (2 * a)) (r : Z ⟶ X') :
    (prod.fst : (Z ⨯ ρ.latticeAmbient a k) ⨯ S ⟶ _) ≫ prod.map r (𝟙 _) =
      prod.lift (prod.fst ≫ prod.fst ≫ r) (prod.fst ≫ prod.map j₀ (𝟙 (ρ.latticeAmbient a k))) ≫
        prod.map (𝟙 X') prod.snd := by
  apply Limits.prod.hom_ext <;> simp

variable (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

/-- The graphs keep the parameter. -/
theorem rootLatticeMap_snd :
    rootLatticeMap (N := N) ρ a hf hfa ≫ prodVarietySnd _ _ = prodVarietySnd _ _ :=
  ObjectProperty.hom_ext _ (prod.lift_snd _ _)

/-- The windows keep the parameter. -/
theorem rootInclusionMap_snd :
    rootInclusionMap (N := N) ρ a hf hfa ≫ prodVarietySnd _ _ = prodVarietySnd _ _ :=
  ObjectProperty.hom_ext _ (familyActHom_snd ρ _ _)

/-- The second lattice of the map to pairs, over the coordinate `t`. -/
theorem familyRootPair_second :
    CategoryStruct.comp (X := (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ⨯ baseOver k k[X])
        (Y := (ρ.latticeAmbient (N + a) k ⨯ ρ.latticeAmbient (N + a) k) ⨯ baseOver k k[X])
        (familyRootPair ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa) (prod.fst ≫ prod.snd) =
      CategoryStruct.comp
        (X := (graphAmbient ρ a (N + a) ⨯ ρ.latticeAmbient a k) ⨯ baseOver k k[X])
        (pairShift ρ (X : k[X]) (N + a)) (prod.fst ≫ graphAct ρ a (N + a)) :=
  square_of_maps_heq (familyRootPair_fst_snd ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
    rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- The second lattice of the pairs of the grafted jets. -/
theorem graphMap_familyRootPair {Z : Over (Spec (CommRingCat.of k))}
    (p : Z ⟶ affineJetScheme k H (2 * a) ⨯ baseOver k R) (w : Z ⟶ ρ.latticeAmbient a k) :
    prod.lift (prod.lift (p ≫ F.graphMap ≫ prod.fst) w) (p ≫ F.graphMap ≫ prod.snd) ≫
        CategoryStruct.comp
          (Y := (ρ.latticeAmbient (N + a) k ⨯ ρ.latticeAmbient (N + a) k) ⨯ baseOver k k[X])
          (familyRootPair ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
          (prod.fst ≫ prod.snd) =
      prod.lift (prod.lift (p ≫ prod.fst ≫ jetGraph ρ a) w ≫ graphAct ρ a a) (p ≫ prod.snd) ≫
        familyActHom ρ F.rows F.exists_rightInverse_rows ≫ prod.fst := by
  rw [familyRootPair_second]
  exact F.graphMap_rootShift_act_of p w

/-- The map to pairs lies over the lattice of the graph. -/
theorem familyRootPairMap_parameterFst :
    familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa ≫
        parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
          (parameterVariety k k[X]) =
      parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a) (parameterVariety k k[X]) ≫
        rootLatticeMap ρ a hf hfa :=
  (familyRootPairMap_first ρ X (N + a) (rootPolynomial X a) hf hfa).trans
    (square_of_hom_heq (insertFactor_map_fst (R := k[X]) (ρ.latticeAmbient a k)
      (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa) (prod.lift_snd _ _))
      rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl)

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))] {W : SmoothVariety k}
  (θ : W.obj ⨯ baseOver k k[X] ≅ baseOver k R)
  {D : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left.Opens}
  {off U : (ambientVariety ρ N).obj.left.Opens}
  (Γ : SourceChart (rootLatticeMap (N := N) ρ a hf hfa) (rootInclusionMap ρ a hf hfa) D off U)
  (j₀ : Γ.source ⟶ jetVariety k H a) (x₀ : Γ.source ⟶ W)
  (hΓ : (Γ.γ ≫ openInclusion _ _).hom = chartGraft j₀.hom x₀.hom θ F.graphMap)
  (u : W ⟶ ambientVariety ρ N) (hx : x₀ ≫ u = Γ.point₀)

/-- The shear of the second lattice over the parameters. -/
def chartShear :
    prodVariety (prodVariety Γ.source (ambientVariety ρ a)) (parameterVariety k k[X]) ≅
      prodVariety (prodVariety Γ.source (ambientVariety ρ a)) (parameterVariety k k[X]) where
  hom := prodVarietyMap (jetShear ρ j₀).hom _
  inv := prodVarietyMap (jetShear ρ j₀).inv _
  hom_inv_id := ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id, Category.comp_id]
    exact prod.map_id_id))
  inv_hom_id := ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (by
    rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id, Category.comp_id]
    exact prod.map_id_id))

include hΓ hx in
/-- **The map to pairs on the chart.** -/
theorem pairSource_familyRootPairMap
    (π : prodVariety (prodVariety (graphVariety ρ a (N + a)) (ambientVariety ρ a))
        (parameterVariety k k[X]) ⟶
      prodVariety (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)))
        (parameterVariety k k[X]))
    (hπhom : π.hom = familyRootPair ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
    (hπ : π ≫ parameterFst _ _ _ = parameterFst _ _ _ ≫ rootLatticeMap ρ a hf hfa) :
    Γ.pairSource (ambientVariety ρ a) ≫ π =
      (chartShear hf hfa Γ j₀).hom ≫
        prodVarietyMap (prodVarietyMap x₀ (ambientVariety ρ a)) (parameterVariety k k[X]) ≫
          F.rowsMap θ ≫
            pairTarget (rootInclusionMap ρ a hf hfa) (ambientVariety ρ (N + a)) u := by
  have hq := rootLatticeMap_snd (ρ := ρ) (N := N) hf hfa
  have he := rootInclusionMap_snd (ρ := ρ) (N := N) hf hfa
  exact prodVarietyParameterMap_comp_pair (σ := Γ.pairSource (ambientVariety ρ a))
    (τ := (chartShear hf hfa Γ j₀).hom) (r := F.rowsMap θ)
    (ε := pairTarget (rootInclusionMap ρ a hf hfa) (ambientVariety ρ (N + a)) u)
    (J := affineJetScheme k H (2 * a))
    (S' := baseOver k k[X]) (A' := graphAmbient ρ a (N + a)) (L' := ρ.latticeAmbient a k)
    (M' := ρ.latticeAmbient (N + a) k) (Y' := ρ.latticeAmbient (N + a) k) rfl rfl rfl rfl rfl
    (heq_of_eq hΓ) (Γ.γ_snd hq he)
    (heq_of_eq hπhom) hπ (familyActHom_snd ρ F.rows F.exists_rightInverse_rows)
    (F.graphMap_familyRootPair hf hfa) HEq.rfl (shearHom_jet_fst j₀.hom)
    (shearHom_jet_snd j₀.hom) HEq.rfl he hx
    ((Category.assoc _ _ _).trans Γ.γ_comp) rfl rfl rfl

omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The map `q` of pairs is that of the graphs with an identity. -/
theorem familyQMap_eq :
    familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) hf hfa =
      prodVarietyParameterMap (rootLatticeMap (N := N) ρ a hf hfa)
        (𝟙 (prodVariety (ambientVariety ρ a) (parameterVariety k k[X]))) :=
  ObjectProperty.hom_ext _ (familyQ_eq_parameterProdMap ρ (rootPolynomial (X : k[X]) a) hf hfa)

omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The map `e` of pairs is that of the windows with an identity. -/
theorem familyEMap_eq :
    familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) =
      prodVarietyParameterMap (rootInclusionMap (N := N) ρ a hf hfa)
        (𝟙 (prodVariety (ambientVariety ρ a) (parameterVariety k k[X]))) :=
  ObjectProperty.hom_ext _ (insertFactor_eq_parameterProdMap (R := k[X]) (ρ.latticeAmbient a k)
    (familyInclusion ρ (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa))

variable [IsOpenImmersion (toSchemeHom u)] (hu : Set.range (toSchemeHom u) = U)

/-- **The chart of the family of pairs.** -/
def pairChart :
    FamilyChart (prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
        (parameterVariety k k[X]))
      (familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))
      (familyQMap ρ a (N + a) (rootPolynomial X a) hf hfa)
      (toSchemeHom (parameterFst _ _ _) ⁻¹ᵁ D) (toSchemeHom (prodVarietyFst _ _) ⁻¹ᵁ off)
      (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
      (prodVarietySnd _ _)
      (parameterFst (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))
        (parameterVariety k k[X]))
      (rootInclusionMap ρ a hf hfa) (prodVarietyFst _ _) U :=
  Γ.pairChart (rootLatticeMap_snd hf hfa) (rootInclusionMap_snd hf hfa)
    (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)
    (familyRootPairMap_parameterFst hf hfa) u hu (prodVarietyMap x₀ _) (chartShear hf hfa Γ j₀)
    (F.rowsMap θ) (F.rowsMap_fst θ) (F.pairSource_familyRootPairMap hf hfa θ Γ j₀ x₀ hΓ u hx
      (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa) rfl
      (familyRootPairMap_parameterFst hf hfa))
    (familyQMap_eq hf hfa) (familyEMap_eq hf hfa)

/-- **Its target is closed in the open.** -/
theorem isClosedImmersion_pairChart_ι :
    IsClosedImmersion (toSchemeHom (F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).ι) :=
  Γ.isClosedImmersion_pairChart_ι _ _ _ _ u hu _ _ _ _ _ _ _

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {M : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}

include I in
/-- **Invariance under the jets on the second factor gives the invariance of the chart.** -/
theorem nonempty_pairChart_invariance
    (hM : Nonempty ((P.holPull (ObjectProperty.homMk
        (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
          prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
            prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M ≅
      (P.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
        (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
          prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
            prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M)) :
    Nonempty ((P.holPull ((F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).τ.inv ≫
          (F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).forget ≫
          (F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).point₀)).obj M ≅
      (P.holPull ((F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).forget ≫
          (F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu).point₀)).obj M) := by
  let C := F.pairChart hf hfa θ Γ j₀ x₀ hΓ u hx hu
  let g : prodVariety (prodVariety Γ.source (ambientVariety ρ a)) (parameterVariety k k[X]) ⟶
      prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) :=
    ObjectProperty.homMk (prod.lift (prod.fst ≫ prod.fst ≫ Γ.point₀.hom)
      (prod.fst ≫ prod.map j₀.hom (𝟙 _)))
  refine C.nonempty_pull_invariance P I g ?_ ?_ hM
  · exact ObjectProperty.hom_ext _ (map_shear_point (ρ := ρ) (a := a) j₀.hom Γ.point₀.hom)
  · exact ObjectProperty.hom_ext _ (map_point (ρ := ρ) (a := a) j₀.hom Γ.point₀.hom)

end FrameRows

end SatakePackage.LanglandsSatake

end
