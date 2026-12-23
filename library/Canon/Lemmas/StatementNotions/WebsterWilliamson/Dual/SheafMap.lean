import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LocalSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.OutsideMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci
import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# Maps from a sheaf that is constant over a closed subset

Let sections on a scheme `p` represent the sections of the levels of a sheaf `G` near the points
over a closed subset `D`. Let the sheaf `W` vanish outside `D`. Then the maps from `G` to `W` over
`p` are the compatible maps from the modules of these sections to the sections of `W`.

## Main definitions and results

* `WebsterWilliamson.VanishesOutside D W`: the sheaf `W` has no sections outside `D`.
* `WebsterWilliamson.existsUnique_presheafHom`: the maps from `G` to `W`.
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {p : LisseEtale S F} {q q' : Chart S F}
  {i n : ℕ}

/-- The maps between the charts of a scheme of different levels are monomorphisms. -/
theorem comp_chartMap_injective {f g : q ⟶ p.toChart i} {h : i ≤ n}
    (e : f ≫ chartMap (𝟙 p) h = g ≫ chartMap (𝟙 p) h) : f = g := by
  have h₀ (f : q ⟶ p.toChart i) : (f ≫ chartMap (𝟙 p) h).translation = f.translation :=
    (congrArg (· * f.translation) (map_one (mapGroup f.algHom))).trans (one_mul _)
  have h₁ : f.power + 0 = g.power + 0 := congrArg Chart.Hom.power e
  have h₂ (a : p.ring) : f.algHom a = g.algHom a := congr(($e).algHom a)
  refine Chart.Hom.ext (AlgHom.ext h₂) (add_right_cancel h₁) ?_
  rw [← h₀, ← h₀, e]

/-- A map to a chart of a scheme comes from a map to the chart of the same level. -/
theorem exists_comp_chartMap_eq (x : q ⟶ p.toChart n) : ∃ x' : q ⟶ p.toChart q.level,
    x' ≫ chartMap (𝟙 p) x.level_le = x := by
  refine ⟨q.toScheme x.power le_rfl ≫ chartMap (Chart.ofScheme x rfl) le_rfl, ?_⟩
  have h := q.toScheme_level x.power le_rfl x.level_le
  rw [Category.assoc, chartMap_comp, Category.comp_id, ← Category.id_comp (Chart.ofScheme x rfl),
    ← chartMap_comp _ _ x.level_le le_rfl, ← Category.assoc, h, Chart.toScheme_comp]

/-- A map to the chart of a scheme, as a map to the chart of the same level. -/
def toLevel (x : q ⟶ p.toChart n) : q ⟶ p.toChart q.level :=
  (exists_comp_chartMap_eq x).choose

theorem toLevel_comp (x : q ⟶ p.toChart n) : toLevel x ≫ chartMap (𝟙 p) x.level_le = x :=
  (exists_comp_chartMap_eq x).choose_spec

theorem comp_toLevel (y : q' ⟶ q) (x : q ⟶ p.toChart n) :
    y ≫ toLevel x = toLevel (y ≫ x) ≫ chartMap (𝟙 p) y.level_le := by
  refine comp_chartMap_injective (h := x.level_le) ?_
  rw [Category.assoc, toLevel_comp, Category.assoc, chartMap_comp, Category.comp_id]
  exact (toLevel_comp _).symm

/-- The levels of the charts. -/
def chartLevel (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] : Chart S F ⥤ ℕ where
  obj q := q.level
  map f := homOfLE f.level_le

/-- The modules of a projective system at the levels of the charts over `c`. -/
abbrev levelModules (N : ℕᵒᵖ ⥤ ModuleCat.{0} R) (c : Chart S F) : (Over c)ᵒᵖ ⥤ ModuleCat.{0} R :=
  (Over.forget c ⋙ chartLevel S F).op ⋙ N

/-- A sheaf vanishes outside a subset `D` of a scheme: it has no sections on the charts over the
scheme that do not meet `D`. -/
def VanishesOutside (D : Set (PrimeSpectrum p.ring)) (W : Charts.WeilSheaf S F R) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃q : Chart S F⦄ (x : q ⟶ p.toChart n),
    (∀ T : PrimeSpectrum q.ring, T.comap x.algHom.toRingHom ∉ D) → Subsingleton (W.obj.obj (op q))

theorem comap_toLevel (x : q ⟶ p.toChart n) (T : PrimeSpectrum q.ring) :
    T.comap (toLevel x).algHom.toRingHom = T.comap x.algHom.toRingHom := by
  have h (a : p.ring) : (toLevel x).algHom a = x.algHom a := congr(($(toLevel_comp x)).algHom a)
  exact PrimeSpectrum.ext (Ideal.ext fun a ↦ iff_of_eq (congrArg (· ∈ T.asIdeal) (h a)))

theorem comap_left {c : Chart S F} {X Y : Over c} (f : Y ⟶ X) (T : PrimeSpectrum Y.left.ring) :
    (T.comap f.left.algHom.toRingHom).comap X.hom.algHom.toRingHom =
      T.comap Y.hom.algHom.toRingHom := by
  have h (a : c.ring) : f.left.algHom (X.hom.algHom a) = Y.hom.algHom a :=
    congr(($(Over.w f)).algHom a)
  exact PrimeSpectrum.ext (Ideal.ext fun a ↦ iff_of_eq (congrArg (· ∈ T.asIdeal) (h a)))

section

variable {G W : Charts.WeilSheaf S F R} {N : ℕᵒᵖ ⥤ ModuleCat.{0} R}
  {σ : ∀ i ≤ n, N.obj (op i) ⟶ G.obj.obj (op (p.toChart i))}
  (hσ : IsCompatible σ)

/-- Compatible sections of a sheaf on the charts of a scheme. -/
def levelSections : levelModules N (p.toChart n) ⟶ (Over.forget (p.toChart n)).op ⋙ G.obj where
  app X := σ X.unop.left.level X.unop.hom.level_le ≫ G.obj.map (toLevel X.unop.hom).op
  naturality X Y f := by
    have h₁ := comp_toLevel f.unop.left X.unop.hom
    have h₂ : f.unop.left ≫ X.unop.hom = Y.unop.hom := Over.w f.unop
    rw [h₂] at h₁
    have h₃ : G.obj.map (chartMap (𝟙 p) f.unop.left.level_le).op ≫
        G.obj.map (toLevel Y.unop.hom).op =
          G.obj.map (toLevel X.unop.hom).op ≫ G.obj.map f.unop.left.op := by
      rw [← Functor.map_comp, ← op_comp, ← h₁, op_comp, Functor.map_comp]
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ G.obj.map (toLevel Y.unop.hom).op)
      (hσ _ _ f.unop.left.level_le X.unop.hom.level_le)).trans ((Category.assoc ..).trans ?_))
    exact (congrArg (σ X.unop.left.level X.unop.hom.level_le ≫ ·) h₃).trans
      (Category.assoc ..).symm

variable {D : Set (PrimeSpectrum p.ring)} (hD : IsClosed D)
  (hσ' : ∀ i h, RepresentsOver (levelSheaf G i) D (σ i h))

include hσ' hD in
/-- The sections that represent those of `G` over `D` give a map that is bijective outside the
charts that do not meet `D`. -/
theorem isIsoOutside_levelSections : IsIsoOutside ((etaleTopology S F).over (p.toChart n))
    (fun X ↦ ∀ T : PrimeSpectrum X.left.ring, T.comap X.hom.algHom.toRingHom ∉ D)
    (levelSections hσ) where
  exists_map_eq_zero {X} v hv := by
    refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun Y f _ ↦ or_iff_not_imp_left.2 fun h ↦ ?_⟩
    push Not at h
    obtain ⟨T, hT⟩ := h
    rw [← comap_left f, ← comap_toLevel] at hT
    have h₀ {s : G.obj.obj (op X.left)} (h : s = 0) :
        VanishesAt G (0 - s) (T.comap f.left.algHom.toRingHom) := by
      rw [h, sub_zero]
      exact (vanishing G _).zero_mem
    have h₂ := ((hσ' X.left.level X.hom.level_le).existsUnique (toLevel X.hom) rfl hT 0).unique
      (y₁ := v) (y₂ := 0) (h₀ hv)
        (h₀ (map_zero (σ X.left.level X.hom.level_le ≫ G.obj.map (toLevel X.hom).op).hom))
    exact (congrArg ((levelModules N (p.toChart n)).map f.op) h₂).trans (map_zero _)
  exists_app_eq {X} t := by
    let G' := (Over.forget (p.toChart n)).op ⋙ G.obj
    have h₁ {Y Z : Over (p.toChart n)} (g : Z ⟶ Y) (v) := 
      congr($((levelSections hσ).naturality g.op) v)
    let V : Sieve X :=
      { arrows Y f := (∀ T : PrimeSpectrum Y.left.ring, T.comap Y.hom.algHom.toRingHom ∉ D) ∨
          ∃ v, (levelSections hσ).app (op Y) v = G'.map f.op t
        downward_closed := by
          rintro Y Z f (h | ⟨v, hv⟩) g
          · exact .inl fun T ↦ comap_left g T ▸ h _
          · exact .inr ⟨_, (h₁ g v).trans ((congrArg (G'.map g.op) hv).trans
              congr($(G'.map_comp f.op g.op) t).symm)⟩ }
    refine ⟨V, fun T ↦ ?_, fun Y f h ↦ h⟩
    by_cases hT : T.comap X.hom.algHom.toRingHom ∈ D
    · rw [← comap_toLevel] at hT
      obtain ⟨v, ⟨q, f, hf, hT, hq⟩, -⟩ :=
        (hσ' X.left.level X.hom.level_le).existsUnique (toLevel X.hom) rfl hT t
      refine ⟨q, f, (Sieve.overEquiv_iff _ _).2 (.inr ⟨_, (h₁ (Over.homMk f) v).trans ?_⟩), hf, hT⟩
      exact (sub_eq_zero.1 ((map_sub (G.obj.map f.op).hom _ _).symm.trans hq)).symm
    · obtain ⟨q, f, hf, hT, h⟩ := Chart.exists_isEtale_of_isOpen
        (hD.isOpen_compl.preimage (PrimeSpectrum.continuous_comap X.hom.algHom.toRingHom)) hT
      exact ⟨q, f, (Sieve.overEquiv_iff _ _).2 (.inl fun T ↦
        comap_left (Over.homMk f : Over.mk (f ≫ X.hom) ⟶ X) T ▸ h ⟨T, rfl⟩), hf, hT⟩

omit hσ in
theorem toLevel_chartMap {i : ℕ} (h : i ≤ n) : toLevel (chartMap (𝟙 p) h) = 𝟙 (p.toChart i) :=
  comp_chartMap_injective (h := h) ((toLevel_comp _).trans (Category.id_comp _).symm)

theorem levelSections_app {i : ℕ} (h : i ≤ n) :
    (levelSections hσ).app (op (Over.mk (chartMap (𝟙 p) h))) = σ i h := by
  refine (congrArg (fun f ↦ σ i h ≫ G.obj.map (Quiver.Hom.op f)) (toLevel_chartMap h)).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- A map between the restrictions of two sheaves, on the sections that represent the first. -/
theorem levelSections_comp_eq_iff {τ : ∀ i ≤ n, N.obj (op i) ⟶ W.obj.obj (op (p.toChart i))}
    (hτ : IsCompatible τ) (φ : (presheafHom G.obj W.obj).obj (op (p.toChart n))) :
    levelSections hσ ≫ φ = levelSections hτ ↔
      ∀ i h, σ i h ≫ φ.app (op (Over.mk (chartMap (𝟙 p) h))) = τ i h := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ NatTrans.ext (funext fun X ↦ ?_)⟩
  · have := congr(($h).app (op (Over.mk (chartMap (𝟙 p) hi))))
    exact (congrArg (· ≫ _) (levelSections_app hσ hi).symm).trans
      (this.trans (levelSections_app hτ hi))
  · have h₁ : toLevel X.unop.hom ≫ (Over.mk (chartMap (𝟙 p) X.unop.hom.level_le)).hom =
      X.unop.hom := toLevel_comp X.unop.hom
    let g : X.unop ⟶ Over.mk (chartMap (𝟙 p) X.unop.hom.level_le) :=
      Over.homMk (toLevel X.unop.hom) h₁
    exact ModuleCat.hom_ext (LinearMap.ext fun v ↦
      (congr($(φ.naturality g.op) (σ X.unop.left.level X.unop.hom.level_le v))).trans
        (congrArg (W.obj.map (toLevel X.unop.hom).op) congr($(h _ X.unop.hom.level_le) v)))

include hσ hσ' hD in
/-- The maps from `G` to a sheaf that vanishes outside `D` are the compatible maps from the modules
that represent the sections of `G`. -/
theorem existsUnique_presheafHom (hW : VanishesOutside D W)
    {τ : ∀ i ≤ n, N.obj (op i) ⟶ W.obj.obj (op (p.toChart i))}
    (hτ : IsCompatible τ) :
    ∃! φ : (presheafHom G.obj W.obj).obj (op (p.toChart n)),
      ∀ i h, σ i h ≫ φ.app (op (Over.mk (chartMap (𝟙 p) h))) = τ i h := by
  simp only [← levelSections_comp_eq_iff hσ hτ]
  exact (isIsoOutside_levelSections hσ hD hσ').existsUnique_comp_eq
    (W := (Sheaf.over W (p.toChart n))) (fun X hX ↦ hW X.hom hX)
    (fun f h T ↦ comap_left f T ▸ h _) (levelSections hτ)

end

end WebsterWilliamson
