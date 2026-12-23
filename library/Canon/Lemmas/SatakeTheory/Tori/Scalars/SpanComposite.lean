import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Composites of maps of families over spans of operators

The map of families over a span of operators may be followed by another such map, where the
operators of the first are sent to those of the second.  The composite is the map of families over
the composite span: the positions that are kept are those that both keep, and the points over an
operation go through the two maps of spaces.

## Main definitions and results

* `SatakeTheory.IsCompositeEmbedding`: the positions that are kept twice.
* `SatakeTheory.compositePoints`: the composite of the maps of spaces.
* `SatakeTheory.span_span`: the composite of the maps of families.
* `SatakeTheory.span_keep`, `SatakeTheory.snd_keep`: restriction to some of the colours.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

section Composite

variable {O O₁ O₂ O₃ P : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂]
  [Category.{0} O₃] [Category.{0} P] {G : O ⥤ P} {Φ₁ : P ⥤ O₂} {Φ₂ : P ⥤ O₃}
  {π₂ : O₂ ⥤ FinPtd.{w}} {π₃ : O₃ ⥤ FinPtd.{w}}

/-- Maps of operations with the same maps before and after and equal outputs. -/
lemma heq_operationHom {π : O ⥤ FinPtd.{w}} {a b a' b' : O} {g : a ⟶ b} {g' : a' ⟶ b'}
    {r s : Fin (π.obj b).card} {r' s' : Fin (π.obj b').card} (h : r = s) (h' : r' = s')
    {f : (⟨a, b, g, r⟩ : Operation π) ⟶ ⟨a', b', g', r'⟩}
    {f' : (⟨a, b, g, s⟩ : Operation π) ⟶ ⟨a', b', g', s'⟩} (hpre : f.pre = f'.pre)
    (hpost : f.post = f'.post) : HEq f f' := by
  subst h h'
  exact heq_of_eq (Operation.Hom.ext hpre hpost)

section Operations

variable {π : O ⥤ FinPtd.{w}} (ι₁ : PositionEmbedding (G ⋙ Φ₁) π π₂)
  (ι₂ : PositionEmbedding Φ₂ (Φ₁ ⋙ π₂) π₃) (ι₃ : PositionEmbedding (G ⋙ Φ₂) π π₃)

/-- The positions that are kept twice. -/
def _root_.InfinityCat.PositionEmbedding.comp : PositionEmbedding (G ⋙ Φ₂) π π₃ where
  toFun X a := ι₁.toFun X (ι₂.toFun (G.obj X) a)
  strictMono X := (ι₁.strictMono X).comp (ι₂.strictMono (G.obj X))
  map_eq_some f p b := by
    refine (ι₁.map_eq_some f p _).trans ⟨?_, ?_⟩
    · rintro ⟨a, rfl, h⟩
      obtain ⟨c, rfl, h'⟩ := (ι₂.map_eq_some (G.map f) a b).1 h
      exact ⟨c, rfl, h'⟩
    · rintro ⟨c, rfl, h⟩
      exact ⟨_, rfl, (ι₂.map_eq_some (G.map f) _ b).2 ⟨c, rfl, h⟩⟩

/-- The positions that are kept are those that are kept twice. -/
def IsCompositeEmbedding : Prop :=
  ∀ X a, ι₃.toFun X a = ι₁.toFun X (ι₂.toFun (G.obj X) a)

variable {ι₁ ι₂ ι₃} (h : IsCompositeEmbedding ι₁ ι₂ ι₃)

include h in
lemma IsCompositeEmbedding.map_root {κ κ' : KeptOperation ι₃} (f : κ ⟶ κ') :
    positionMap π f.post (ι₁.toFun _ (ι₂.toFun _ κ'.root)) =
      some (ι₁.toFun _ (ι₂.toFun _ κ.root)) := by
  have e := f.map_root
  exact h κ'.tgt κ'.root ▸ h κ.tgt κ.root ▸ e

/-- An operation whose output is kept twice, with the output that is kept at first. -/
def IsCompositeEmbedding.first : KeptOperation ι₃ ⥤ KeptOperation ι₁ where
  obj κ := ⟨κ.src, κ.tgt, κ.hom, ι₂.toFun _ κ.root⟩
  map f := ⟨f.pre, f.post, f.fac, h.map_root f⟩

/-- Its value, with the output that is kept afterwards. -/
def IsCompositeEmbedding.second : KeptOperation ι₃ ⥤ KeptOperation ι₂ where
  obj κ := ⟨G.obj κ.src, G.obj κ.tgt, G.map κ.hom, κ.root⟩
  map f :=
    { pre := G.map f.pre
      post := G.map f.post
      fac := by rw [← G.map_comp, ← G.map_comp, f.fac]
      map_root := by
        obtain ⟨a, ha, hb⟩ := (ι₁.map_eq_some _ _ _).1 (h.map_root f)
        obtain rfl := (ι₁.strictMono _).injective ha
        exact hb }
  map_id _ := Operation.Hom.ext (G.map_id _) (G.map_id _)
  map_comp _ _ := Operation.Hom.ext (G.map_comp _ _) (G.map_comp _ _)

lemma IsCompositeEmbedding.first_toWhole :
    h.first ⋙ KeptOperation.toWhole ι₁ = KeptOperation.toWhole ι₃ :=
  CategoryTheory.Functor.hext
    (fun κ => congrArg (Operation.mk κ.src κ.tgt κ.hom) (h κ.tgt κ.root).symm)
    fun κ κ' _ => heq_operationHom (h κ.tgt κ.root).symm (h κ'.tgt κ'.root).symm rfl rfl

end Operations

variable {Ψ₁ : O ⥤ O₁} {π₁ : O₁ ⥤ FinPtd.{w}} {ι₁ : PositionEmbedding (G ⋙ Φ₁) (Ψ₁ ⋙ π₁) π₂}
  {ι₂ : PositionEmbedding Φ₂ (Φ₁ ⋙ π₂) π₃} {ι₃ : PositionEmbedding (G ⋙ Φ₂) (Ψ₁ ⋙ π₁) π₃}
  (h : IsCompositeEmbedding ι₁ ι₂ ι₃) {B E W₁ W₂ W₃ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {ω₃ : W₃ ⟶ nerve (Operation π₃)} {β₃ : W₃ ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  (α₁ : pullback (nerveMap (KeptOperation.toKept ι₁)) ω₂ ⟶ W₁)
  (hω₁ : α₁ ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₁ ⋙ Operation.along Ψ₁ π₁))
  (hβ₁ : α₁ ≫ β₁ = pullback.snd _ _ ≫ β₂)
  (α₂ : pullback (nerveMap (KeptOperation.toKept ι₂)) ω₃ ⟶ W₂)
  (hω₂ : α₂ ≫ ω₂ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₂ ⋙ Operation.along Φ₁ π₂))
  (hβ₂ : α₂ ≫ β₂ = pullback.snd _ _ ≫ β₃)

/-- Points over the operations whose output is kept twice, for the second functor. -/
def secondPoints : pullback (nerveMap (KeptOperation.toKept ι₃)) ω₃ ⟶ W₂ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap h.second) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition) ≫ α₂

/-- The composite of the maps of spaces. -/
def compositePoints : pullback (nerveMap (KeptOperation.toKept ι₃)) ω₃ ⟶ W₁ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap h.first) (secondPoints h α₂) (by
    rw [secondPoints, Category.assoc, Category.assoc, hω₂, pullback.lift_fst_assoc, Category.assoc]
    rfl) ≫ α₁

include hω₁ in
/-- It lies over the operations. -/
lemma compositePoints_operation : compositePoints h α₁ α₂ hω₂ ≫ ω₁ =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₃ ⋙ Operation.along Ψ₁ π₁) := by
  rw [compositePoints, Category.assoc, hω₁, pullback.lift_fst_assoc, Category.assoc]
  exact congrArg (fun F => pullback.fst _ _ ≫ nerveMap (F ⋙ Operation.along Ψ₁ π₁)) h.first_toWhole

include hβ₁ hβ₂ in
/-- It keeps the base. -/
lemma compositePoints_base :
    compositePoints h α₁ α₂ hω₂ ≫ β₁ = pullback.snd _ _ ≫ β₃ := by
  rw [compositePoints, Category.assoc, hβ₁, pullback.lift_snd_assoc, secondPoints, Category.assoc,
    hβ₂, pullback.lift_snd_assoc]

/-- The maps of the points over the parts of a chain. -/
lemma partPoints_span_span {n : ℕ} (σ : ComposableArrows O n) :
    partPoints.span ι₂ α₂ hω₂ (σ ⋙ G) ≫ partPoints.span ι₁ α₁ hω₁ σ =
      partPoints.span ι₃ (compositePoints h α₁ α₂ hω₂)
        (compositePoints_operation h α₁ hω₁ α₂ hω₂) σ := by
  have e : SubOperation.span ι₂ (σ ⋙ G) ⋙ SubOperation.span ι₁ σ = SubOperation.span ι₃ σ :=
    CategoryTheory.Functor.ext (fun x => congrArg
      (SubOperation.mk x.first x.level x.last x.first_le x.le_last) (h _ x.root).symm)
      fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  let A : partPoints ω₃ (σ ⋙ G ⋙ Φ₂) ⟶ partPoints ω₂ (σ ⋙ G ⋙ Φ₁) :=
    partPoints.span ι₂ α₂ hω₂ (σ ⋙ G)
  let B : partPoints ω₂ (σ ⋙ G ⋙ Φ₁) ⟶ partPoints ω₁ (σ ⋙ Ψ₁) := partPoints.span ι₁ α₁ hω₁ σ
  have hA₁ : A ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (SubOperation.span ι₂ (σ ⋙ G)) :=
    partPoints.span_fst _ _ _ _
  have hA₂ : A ≫ pullback.snd _ _ = partPoints.toKept ι₂ (σ ⋙ G) ≫ α₂ := partPoints.span_snd _ _ _ _
  have hB₁ : B ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (SubOperation.span ι₁ σ) :=
    partPoints.span_fst _ _ _ _
  have hB₂ : B ≫ pullback.snd _ _ = partPoints.toKept ι₁ σ ≫ α₁ := partPoints.span_snd _ _ _ _
  have k₃ : partPoints.toKept ι₃ σ ≫ pullback.fst _ ω₃ =
    pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation ι₃ σ) := pullback.lift_fst _ _ _
  change A ≫ B = _
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, hB₁, reassoc_of% hA₁]
    refine Eq.trans ?_ (partPoints.span_fst _ _ _ _).symm
    exact congrArg (fun F => pullback.fst _ _ ≫ nerveMap F) e
  · rw [Category.assoc, hB₂]
    refine Eq.trans ?_ (partPoints.span_snd _ _ _ _).symm
    rw [compositePoints, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ α₁) (pullback.hom_ext ?_ ?_)
    · have k₁ : partPoints.toKept ι₁ σ ≫ pullback.fst _ ω₂ =
        pullback.fst _ _ ≫ nerveMap (SubOperation.toKeptOperation ι₁ σ) := pullback.lift_fst _ _ _
      rw [Category.assoc, k₁, reassoc_of% hA₁, Category.assoc, pullback.lift_fst, reassoc_of% k₃]
      rfl
    · have k₁ : partPoints.toKept ι₁ σ ≫ pullback.snd _ ω₂ = pullback.snd _ _ :=
        pullback.lift_snd _ _ _
      rw [Category.assoc, k₁, hA₂, Category.assoc, pullback.lift_snd, secondPoints,
        ← Category.assoc]
      refine congrArg (· ≫ α₂) (pullback.hom_ext ?_ ?_)
      · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        rw [pullback.lift_fst, reassoc_of% k₃]
        rfl
      · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        rw [pullback.lift_snd]
        exact (pullback.lift_snd _ _ _).symm

/-- **The map of families over a span followed by another one** is that over the composite span. -/
theorem span_span :
    pullback.lift (pullback.fst _ _ ≫ nerveMap G) (correspondenceFamily.span ι₁ p α₁ hω₁ hβ₁)
        (Category.assoc _ _ _) ≫ correspondenceFamily.span ι₂ p α₂ hω₂ hβ₂ =
      correspondenceFamily.span ι₃ p (compositePoints h α₁ α₂ hω₂)
        (compositePoints_operation h α₁ hω₁ α₂ hω₂) (compositePoints_base h α₁ hβ₁ α₂ hω₂ hβ₂) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows O d.unop.len :=
    (pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app d y
  have hσ := CorrespondenceSimplex.fst_comp p y
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap Ψ₁)
    (correspondenceFamily.proj ω₁ β₁ p)).app _ y = x := ⟨_, rfl⟩
  rw [hx] at hσ
  change σ ⋙ Ψ₁ = τ at hσ
  subst hσ
  let L := pullback.lift (f := nerveMap Φ₁) (g := correspondenceFamily.proj ω₂ β₂ p)
    (pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p) ≫ nerveMap G)
    (correspondenceFamily.span ι₁ p α₁ hω₁ hβ₁) (Category.assoc _ _ _)
  have L₁ : L ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap G := pullback.lift_fst _ _ _
  have L₂ : L ≫ pullback.snd _ _ = correspondenceFamily.span ι₁ p α₁ hω₁ hβ₁ :=
    pullback.lift_snd _ _ _
  have h₁ := correspondenceFamily.span_app ι₁ p α₁ hω₁ hβ₁ y σ rfl s hx
  have h₂ : (pullback.fst (nerveMap Φ₁) (correspondenceFamily.proj ω₂ β₂ p)).app d (L.app d y) =
      σ ⋙ G :=
    ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d) y
  have h₃ : (pullback.snd (nerveMap Φ₁) (correspondenceFamily.proj ω₂ β₂ p)).app d (L.app d y) =
      _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₂ d) y).trans h₁
  refine (correspondenceFamily.span_app ι₂ p α₂ hω₂ hβ₂ (L.app d y) (σ ⋙ G) h₂ _ h₃).trans
    (Eq.trans ?_ (correspondenceFamily.span_app ι₃ p _ _ _ y σ rfl s hx).symm)
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ s.1) (partPoints_span_span h α₁ hω₁ α₂ hω₂ σ))

end Composite

section

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {Φ : O ⥤ O'}
  {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')

/-- Restriction to some of the colours as a map of families over a span. -/
lemma lift_span_eq_keep :
    pullback.lift (correspondenceFamily.proj ω β p ≫ nerveMap (𝟭 O)) (𝟙 _)
        ((Category.assoc _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)) ≫
      correspondenceFamily.span (Ψ₁ := 𝟭 O) ι p α hω hβ =
      correspondenceFamily.keep ι p α hω hβ := by
  let L := pullback.lift (f := nerveMap (𝟭 O)) (g := correspondenceFamily.proj ω β p)
    (correspondenceFamily.proj ω β p ≫ nerveMap (𝟭 O)) (𝟙 _)
    ((Category.assoc _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  have L₁ : L ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  have L₂ : L ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨σ, s⟩ => ?_)
  exact correspondenceFamily.span_app (Ψ₁ := 𝟭 O) ι p α hω hβ (L.app d ⟨σ, s⟩) σ
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d) ⟨σ, s⟩) s
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₂ d) ⟨σ, s⟩)

end

variable {O O₁ O₂ O₃ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂]
  [Category.{0} O₃] {Ψ₁ : O ⥤ O₁} {Ψ₂ : O ⥤ O₂} {Φ : O₂ ⥤ O₃}
  {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}} {π₃ : O₃ ⥤ FinPtd.{w}}
  {ι₁ : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂}
  {ι₂ : PositionEmbedding Φ π₂ π₃} {ι₃ : PositionEmbedding (Ψ₂ ⋙ Φ) (Ψ₁ ⋙ π₁) π₃}
  (h : IsCompositeEmbedding (Φ₁ := 𝟭 O₂) ι₁ ι₂ ι₃) {B E W₁ W₂ W₃ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  {ω₃ : W₃ ⟶ nerve (Operation π₃)} {β₃ : W₃ ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  (α₁ : pullback (nerveMap (KeptOperation.toKept ι₁)) ω₂ ⟶ W₁)
  (hω₁ : α₁ ≫ ω₁ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₁ ⋙ Operation.along Ψ₁ π₁))
  (hβ₁ : α₁ ≫ β₁ = pullback.snd _ _ ≫ β₂)
  (α₂ : pullback (nerveMap (KeptOperation.toKept ι₂)) ω₃ ⟶ W₂)
  (hω₂ : α₂ ≫ ω₂ = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₂))
  (hβ₂ : α₂ ≫ β₂ = pullback.snd _ _ ≫ β₃)

/-- **The map of families over a span restricted to some of the colours.** -/
theorem span_keep : correspondenceFamily.span ι₁ p α₁ hω₁ hβ₁ ≫
    correspondenceFamily.keep ι₂ p α₂ hω₂ hβ₂ =
      correspondenceFamily.span ι₃ p (compositePoints h α₁ α₂ hω₂)
        (compositePoints_operation h α₁ hω₁ α₂ hω₂) (compositePoints_base h α₁ hβ₁ α₂ hω₂ hβ₂) := by
  refine Eq.trans ?_ (span_span h p α₁ hω₁ hβ₁ α₂ hω₂ hβ₂)
  rw [← lift_span_eq_keep, ← Category.assoc]
  refine congrArg (· ≫ correspondenceFamily.span (Ψ₁ := 𝟭 O₂) ι₂ p α₂ hω₂ hβ₂)
    (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (correspondenceFamily.span ι₁ p α₁ hω₁ hβ₁ ≫ ·)
      (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (correspondenceFamily.span ι₁ p α₁ hω₁ hβ₁ ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((Category.comp_id _).trans (pullback.lift_snd _ _ _).symm))

/-- The positions that are kept of the values of a functor. -/
def _root_.InfinityCat.PositionEmbedding.comap (ι : PositionEmbedding Φ π₂ π₃) (G : O ⥤ O₂) :
    PositionEmbedding (G ⋙ Φ) (G ⋙ π₂) π₃ where
  toFun X := ι.toFun (G.obj X)
  strictMono X := ι.strictMono (G.obj X)
  map_eq_some f := ι.map_eq_some (G.map f)

/-- The values of operations whose output is kept. -/
def comapOperation (ι : PositionEmbedding Φ π₂ π₃) (G : O ⥤ O₂) :
    KeptOperation (ι.comap G) ⥤ KeptOperation ι where
  obj κ := ⟨G.obj κ.src, G.obj κ.tgt, G.map κ.hom, κ.root⟩
  map f := (Operation.along G π₂).map f
  map_id _ := (Operation.along G π₂).map_id _
  map_comp _ _ := (Operation.along G π₂).map_comp _ _

/-- Points over these operations. -/
def comapPoints (G : O ⥤ O₂) : pullback (nerveMap (KeptOperation.toKept (ι₂.comap G))) ω₃ ⟶ W₂ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (comapOperation ι₂ G)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition) ≫ α₂

include hω₂ in
lemma comapPoints_operation (G : O ⥤ O₂) : comapPoints α₂ G ≫ ω₂ = pullback.fst _ _ ≫
    nerveMap (KeptOperation.toWhole (ι₂.comap G) ⋙ Operation.along G π₂) := by
  rw [comapPoints, Category.assoc, hω₂, pullback.lift_fst_assoc, Category.assoc]
  rfl

include hβ₂ in
lemma comapPoints_base (G : O ⥤ O₂) : comapPoints α₂ G ≫ β₂ = pullback.snd _ _ ≫ β₃ := by
  rw [comapPoints, Category.assoc, hβ₂, pullback.lift_snd_assoc]

/-- **Restriction to some of the colours** of the values of a functor. -/
theorem snd_keep (G : O ⥤ O₂) : pullback.snd (nerveMap G) (correspondenceFamily.proj ω₂ β₂ p) ≫
    correspondenceFamily.keep ι₂ p α₂ hω₂ hβ₂ =
      correspondenceFamily.span (ι₂.comap G) p (comapPoints α₂ G)
        (comapPoints_operation α₂ hω₂ G) (comapPoints_base α₂ hβ₂ G) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows O d.unop.len :=
    (pullback.fst (nerveMap G) (correspondenceFamily.proj ω₂ β₂ p)).app d y
  have hσ := CorrespondenceSimplex.fst_comp p y
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap G)
    (correspondenceFamily.proj ω₂ β₂ p)).app _ y = x := ⟨_, rfl⟩
  rw [hx] at hσ
  change σ ⋙ G = τ at hσ
  subst hσ
  refine (congrArg ((correspondenceFamily.keep ι₂ p α₂ hω₂ hβ₂).app d) hx).trans
    (Eq.trans ?_ (correspondenceFamily.span_app (ι₂.comap G) p _ _ _ y σ rfl s hx).symm)
  refine congrArg (Sigma.mk _) (Subtype.ext (congrArg (· ≫ s.1) (pullback.hom_ext ?_ ?_)))
  · exact (partPoints.keep_fst _ _ _ _).trans (partPoints.span_fst (ι₂.comap G) _ _ _).symm
  · refine (partPoints.keep_snd ι₂ α₂ hω₂ (σ ⋙ G)).trans
      (Eq.trans ?_ (partPoints.span_snd (ι₂.comap G) _ _ _).symm)
    rw [comapPoints, ← Category.assoc]
    refine congrArg (· ≫ α₂) (pullback.hom_ext ?_ ?_)
    · have k : partPoints.toKept (ι₂.comap G) σ ≫ pullback.fst _ ω₃ = pullback.fst _ _ ≫
        nerveMap (SubOperation.toKeptOperation (ι₂.comap G) σ) := pullback.lift_fst _ _ _
      refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [pullback.lift_fst, reassoc_of% k]
      rfl
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [pullback.lift_snd]
      exact (pullback.lift_snd _ _ _).symm

end SatakeTheory

end
