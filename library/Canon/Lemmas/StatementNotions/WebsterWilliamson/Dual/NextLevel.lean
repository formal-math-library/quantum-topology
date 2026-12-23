import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSheaves

/-!
# Charts of other levels

The functors that change the levels of the charts are continuous and cocontinuous.

## Main definitions

* `WebsterWilliamson.QuotientStack.changeLevel S F g`: the functor that takes a chart of level `i`
  to the same chart with the level `g i`.
* `WebsterWilliamson.QuotientStack.nextLevel S F`: the functor to the charts of the next level.
* `WebsterWilliamson.QuotientStack.toNextLevel S F`: the map from a chart to that of the next level.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

namespace Chart

variable {p q r : Chart S F} {l m n : ℕ}

variable (p m) in
/-- The same chart with the level `m`. -/
def atLevel : Chart S F := .mk p.ring p.point p.isSmooth m

section

variable (f : p ⟶ q) (h : m ≤ n)

include h in
theorem exists_levelMap : ∃ g : p.atLevel m ⟶ q.atLevel n, g.algHom = f.algHom ∧
    g.power = f.power ∧ g.translation = f.translation :=
  ⟨.mk (p := p.atLevel m) (q := q.atLevel n) f.algHom f.power f.algHom_frobenius f.translation
    f.translation_smul h, Hom.algHom_mk .., Hom.power_mk .., Hom.translation_mk ..⟩

/-- A map of charts as a map of the charts with other levels. -/
def levelMap : p.atLevel m ⟶ q.atLevel n := (exists_levelMap f h).choose

theorem algHom_levelMap : (levelMap f h).algHom = f.algHom := (exists_levelMap f h).choose_spec.1

theorem power_levelMap : (levelMap f h).power = f.power := (exists_levelMap f h).choose_spec.2.1

theorem translation_levelMap : (levelMap f h).translation = f.translation :=
  (exists_levelMap f h).choose_spec.2.2

end

theorem levelMap_self (f : p ⟶ q) : levelMap f f.level_le = f :=
  Hom.ext (algHom_levelMap f f.level_le) (power_levelMap f f.level_le)
    (translation_levelMap f f.level_le)

theorem levelMap_id : levelMap (𝟙 p) (le_refl m) = 𝟙 (p.atLevel m) := by
  refine Hom.ext ?_ ?_ ?_
  · rw [algHom_levelMap, algHom_id, algHom_id]
    rfl
  · rw [power_levelMap, power_id, power_id]
  · rw [translation_levelMap, translation_id, translation_id]
    rfl

theorem levelMap_comp (f : p ⟶ q) (g : q ⟶ r) (h : l ≤ m) (h' : m ≤ n) :
    levelMap f h ≫ levelMap g h' = levelMap (f ≫ g) (h.trans h') := by
  refine Hom.ext ((algHom_comp _ _).trans ?_) ?_ ((translation_comp _ _).trans ?_)
  · rw [algHom_levelMap, algHom_levelMap, algHom_levelMap, algHom_comp]
    rfl
  · rw [power_comp, power_levelMap, power_levelMap, power_levelMap, power_comp]
  · rw [translation_levelMap, translation_levelMap, translation_levelMap, translation_comp,
      algHom_levelMap]
    rfl

theorem exists_levelMap_eq (h : p.level ≤ q.level) (h' : m ≤ n) (f : p.atLevel m ⟶ q.atLevel n) :
    ∃ g : p ⟶ q, levelMap g h' = f := by
  obtain ⟨a, t, c, hc, -⟩ := f
  exact ⟨⟨a, t, c, hc, h⟩, Hom.ext (algHom_levelMap _ _) (power_levelMap _ _)
    (translation_levelMap _ _)⟩

variable (p) in
/-- The map to the same chart with a higher level. -/
def raise (h : p.level ≤ m) : p ⟶ p.atLevel m := levelMap (𝟙 p) h

theorem comp_raise (f : p ⟶ q) (h : p.level ≤ m) (h' : q.level ≤ n) (h'' : m ≤ n) :
    f ≫ q.raise h' = p.raise h ≫ levelMap f h'' := by
  have h₁ := levelMap_comp f (𝟙 q) f.level_le h'
  have h₂ := levelMap_comp (𝟙 p) f h h''
  rw [levelMap_self, Category.comp_id] at h₁
  rw [Category.id_comp] at h₂
  exact h₁.trans h₂.symm

end Chart

open LisseEtale Chart

variable (S F) in
/-- The functor that takes a chart of level `i` to the same chart with the level `g i`. -/
def changeLevel (g : ℕ →o ℕ) : Chart S F ⥤ Chart S F where
  obj p := p.atLevel (g p.level)
  map f := levelMap f (g.monotone f.level_le)
  map_id _ := levelMap_id
  map_comp f g := (levelMap_comp f g _ _).symm

instance (g : ℕ →o ℕ) :
    (changeLevel S F g).IsCocontinuous (etaleTopology S F) (etaleTopology S F) where
  cover_lift {p T} hT P := by
    obtain ⟨q, f, hf, hf', hP⟩ := hT P
    obtain ⟨q, hq, rfl⟩ : ∃ q' : Chart S F, q'.level = p.level ∧ q'.atLevel (g q'.level) = q :=
      ⟨q.atLevel p.level, rfl, congrArg q.atLevel hf'.level_eq.symm⟩
    obtain ⟨a, rfl⟩ := exists_levelMap_eq hq.le (g.monotone hq.le) f
    have ha := algHom_levelMap a (g.monotone hq.le)
    exact ⟨q, a, hf, ⟨(power_levelMap a _).symm.trans hf'.power_eq, hq,
      ha.subst (motive := fun a ↦ a.toRingHom.Etale) hf'.etale⟩,
        ha.subst (motive := fun a ↦ P ∈ Set.range (PrimeSpectrum.comap a.toRingHom)) hP⟩

theorem levelMap_chartMap {p q : LisseEtale S F} (f : p ⟶ q) {i j m n : ℕ} (h : i ≤ j)
    (h' : m ≤ n) : levelMap (chartMap f h) h' = chartMap f h' :=
  Chart.Hom.ext (algHom_levelMap _ _) (power_levelMap _ _) (translation_levelMap _ _)

instance (g : ℕ →o ℕ) :
    (changeLevel S F g).IsContinuous (etaleTopology S F) (etaleTopology S F) where
  op_comp_isSheaf_of_types P := isSheaf_of_charts fun i ↦ by
    let e : (charts S F (g i)).op ⋙ P.obj ≅ (charts S F i).op ⋙ (changeLevel S F g).op ⋙ P.obj :=
      NatIso.ofComponents (fun p ↦ Iso.refl (P.obj.obj (op (p.unop.toChart (g i)))))
        fun {p q} f ↦ by
          have h := congrArg
            (fun a : q.unop.toChart (g i) ⟶ p.unop.toChart (g i) ↦ P.obj.map a.op)
            (levelMap_chartMap f.unop (le_refl i) (le_refl (g i)))
          exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
    exact Presieve.isSheaf_iso _ e
      ((charts S F (g i)).op_comp_isSheaf_of_types _ (etaleTopology S F) P)

variable (S F) in
/-- The maps from charts to the same charts with higher levels. -/
def toHigherLevel {g g' : ℕ →o ℕ} (h : g ≤ g') : changeLevel S F g ⟶ changeLevel S F g' where
  app p := levelMap (𝟙 p) (h p.level)
  naturality p q f := by
    refine (levelMap_comp f (𝟙 q) (g.monotone f.level_le) (h q.level)).trans
      (Eq.trans ?_ (levelMap_comp (𝟙 p) f (h p.level) (g'.monotone f.level_le)).symm)
    rw [Category.comp_id, Category.id_comp]

variable (S F) in
/-- The functor that takes a chart to the same chart with the next level. -/
abbrev nextLevel : Chart S F ⥤ Chart S F :=
  changeLevel S F ⟨Nat.succ, fun _ _ ↦ Nat.succ_le_succ⟩

variable (S F) in
/-- The map from a chart to the chart of the next level. -/
def toNextLevel : 𝟭 _ ⟶ nextLevel S F where
  app p := p.raise p.level.le_succ
  naturality _ _ f := comp_raise f _ _ (Nat.succ_le_succ f.level_le)

end WebsterWilliamson.QuotientStack
