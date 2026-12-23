import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SheavesAtLabels

/-!
# Products of sheaves where labels are changed

The product of two sheaves with the same labels goes to the product of their restrictions along a
map of the labels.

## Main results

* `CategoryTheory.TensorPullback.diagonalProduct_restrict`: restrictions of exterior products to
  diagonals are compatible with pullbacks.
* `SatakeTheory.SheafColours.fuse_restrict_diagonal`: the convolution of two colours, restricted to
  the diagonal, is natural in the labels.
* `SatakeTheory.SheafColours.inTurn_restrict`: products of sheaves with the same labels.
-/

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement MonoidalCategory Opposite
  SatakeTheory.CoarseFunctor Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

noncomputable section

namespace CategoryTheory.TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {Y Y' Z Z' : S} {σ : Y' ⟶ Y} {p : Y ⟶ Z} {p' : Y' ⟶ Z'} {υ : Z' ⟶ Z} {τ : Y' ⟶ Z}

/-- The pullback of a sheaf to the diagonal is compatible with pullbacks. -/
theorem squareArrow_restrict {g : Z ⟶ Y} {g' : Z' ⟶ Y'} (hg : p ≫ g = 𝟙 Y) (hg' : p' ≫ g' = 𝟙 Y')
    (e : υ ≫ g = g' ≫ σ) (w₁ : σ ≫ p = τ) (w₂ : p' ≫ υ = τ) (B : 𝒜 Y) :
    ((F.map p').map (squareArrow e (𝟙 ((F.map σ).obj B))) ≫ (F.comp w₂).hom.app _) ≫
        (F.comp w₁).inv.app _ ≫ (F.map σ).map ((F.comp hg).hom.app B ≫ (F.idIso B).inv) =
      (F.comp hg').hom.app ((F.map σ).obj B) ≫ (F.idIso ((F.map σ).obj B)).inv := by
  have w₃ : τ ≫ g = σ := by rw [← w₁, Category.assoc, hg, Category.comp_id]
  have h₁ := map_squareArrow (F := F) e (𝟙 ((F.map σ).obj B)) hg' w₂ w₃ (Category.id_comp σ)
  have h₂ : (F.map σ).map (F.idIso B).inv = (F.comp (Category.comp_id σ)).hom.app B := by
    rw [← cancel_epi ((F.map σ).map (F.idIso B).hom), F.map_idIso σ, ← Functor.map_comp,
      Iso.hom_inv_id, Functor.map_id]
  have h₃ : (F.idIso ((F.map σ).obj B)).inv = (F.comp (Category.id_comp σ)).hom.app B := by
    rw [← cancel_epi (F.idIso ((F.map σ).obj B)).hom, F.idIso_comp σ, Iso.hom_inv_id]
  rw [Functor.map_comp, h₂, F.comp_assoc w₁ hg (Category.comp_id σ) w₃, h₃]
  simpa using h₁

/-- **Restrictions of exterior products to diagonals** are compatible with pullbacks. -/
theorem diagonalProduct_restrict {f g : Z ⟶ Y} {f' g' : Z' ⟶ Y'} (hf : p ≫ f = 𝟙 Y)
    (hg : p ≫ g = 𝟙 Y) (hf' : p' ≫ f' = 𝟙 Y') (hg' : p' ≫ g' = 𝟙 Y') (ef : υ ≫ f = f' ≫ σ)
    (eg : υ ≫ g = g' ≫ σ) (w₁ : σ ≫ p = τ) (w₂ : p' ≫ υ = τ) (A B : 𝒜 Y) :
    (F.map p').map ((squareArrow eg (𝟙 ((F.map σ).obj B)) ⊗ₘ
        squareArrow ef (𝟙 ((F.map σ).obj A))) ≫ μ (F.map υ) _ _) ≫ (F.comp w₂).hom.app _ ≫
          (F.comp w₁).inv.app _ ≫ (F.map σ).map (F.diagonalProduct hf hg A B).hom =
      (F.diagonalProduct hf' hg' ((F.map σ).obj A) ((F.map σ).obj B)).hom ≫ μ (F.map σ) A B := by
  have h₁ := congrArg (· ≫ μ (F.map τ) _ _) (F.map_tensorHom_μ w₂
    (squareArrow eg (𝟙 ((F.map σ).obj B))) (squareArrow ef (𝟙 ((F.map σ).obj A))))
  have h₂ : μ (F.map τ) _ _ ≫ (F.comp w₁).inv.app ((F.map g).obj B ⊗ (F.map f).obj A) =
      ((F.comp w₁).inv.app _ ⊗ₘ (F.comp w₁).inv.app _) ≫ μ (F.map σ) _ _ ≫
        (F.map σ).map (μ (F.map p) _ _) := by
    rw [← cancel_mono ((F.comp w₁).hom.app ((F.map g).obj B ⊗ (F.map f).obj A)), Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id, Category.assoc, ← comp_μ,
      NatTrans.IsMonoidal.tensor (τ := (F.comp w₁).hom), tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp]
  have h₃ : (F.map σ).map (μ (F.map p) ((F.map g).obj B) ((F.map f).obj A)) ≫
      (F.map σ).map (δ (F.map p) _ _) = 𝟙 _ := by
    rw [← Functor.map_comp, μ_δ, Functor.map_id]
  simp only [Category.assoc, δ_μ, Category.comp_id] at h₁
  simp only [diagonalProduct, Iso.trans_hom, Iso.symm_hom, μIso_inv, tensorIso_hom, Iso.app_hom]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← squareArrow_restrict hg hg' eg w₁ w₂ B,
    ← squareArrow_restrict hf hf' ef w₁ w₂ A, Functor.map_comp, Functor.map_comp, reassoc_of% h₃,
    ← μ_natural_assoc, Functor.LaxBraided.braided]
  simp only [tensorHom_comp_tensorHom_assoc, Category.assoc]

end CategoryTheory.TensorPullback

namespace SatakeTheory

open NewLabels

/-- Labels are joined before or after they are changed. -/
theorem NewLabels.joinMarks_comp {n m : ℕ}
    (s : (⟨n, Fin.elim0⟩ : NewLabels.{w} 0) ⟶ ⟨m, Fin.elim0⟩) :
    (joinMarks n).app (allMarked n) ≫ s =
      union.map ((s, s) : ((⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) : NewLabels.{w} 0 × NewLabels.{w} 0) ⟶
        (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) ≫ (joinMarks m).app (allMarked m) := by
  let S : ((⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) : NewLabels.{w} 0 × NewLabels.{w} 0) ⟶
    (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩) := (s, s)
  refine Hom.ext (funext fun i => ?_)
  obtain ⟨i | i, rfl⟩ := (unionLabels n n).surjective i
  · have h : (unionLabels m m).symm (Hom.label (union.map S) (unionLabels n n (.inl i))) =
        .inl (Hom.label s i) := (Equiv.symm_apply_eq _).2 (union_map_left S i)
    exact (congrArg (fun j => Hom.label s (Sum.elim id id j))
      (Equiv.symm_apply_apply (unionLabels n n) (.inl i))).trans (congrArg (Sum.elim id id) h).symm
  · have h : (unionLabels m m).symm (Hom.label (union.map S) (unionLabels n n (.inr i))) =
        .inr (Hom.label s i) := (Equiv.symm_apply_eq _).2 (union_map_right S i)
    exact (congrArg (fun j => Hom.label s (Sum.elim id id j))
      (Equiv.symm_apply_apply (unionLabels n n) (.inr i))).trans (congrArg (Sum.elim id id) h).symm

namespace SheafColours

/-- A composite is moved along squares. -/
private theorem comp_of_squares {𝒳 : Type*} [Category* 𝒳] {T T' c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c : 𝒳}
    {f : T ⟶ c₁} {r : c₁ ⟶ c₂} {d : c₂ ⟶ c₃} {q : c₃ ⟶ c₄} {q' : c₂ ⟶ c₅} {d' : c₅ ⟶ c₄}
    (h₁ : d ≫ q = q' ≫ d') {u : c₁ ⟶ c₆} {v : c₆ ⟶ c₇} {x : c₇ ⟶ c₅} (h₂ : r ≫ q' = u ≫ v ≫ x)
    {t : T ⟶ T'} {f' : T' ⟶ c₈} {e : c₈ ⟶ c₆} (h₃ : f ≫ u = t ≫ f' ≫ e) {v' : c₈ ⟶ c₉}
    {e' : c₉ ⟶ c₇} (h₄ : e ≫ v = v' ≫ e') {y : c₉ ⟶ c} {m : c ⟶ c₄}
    (h₅ : e' ≫ x ≫ d' = y ≫ m) : (f ≫ r ≫ d) ≫ q = t ≫ (f' ≫ v' ≫ y) ≫ m := by
  simp only [Category.assoc]
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅]

section

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {S : Type u₁}
  [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {Y : (NewLabels.{w} 0)ᵒᵖ ⥤ S}
  {first : union.op ⋙ Y ⟶ (CategoryTheory.Prod.fst _ _).op ⋙ Y}
  {second : union.op ⋙ Y ⟶ (CategoryTheory.Prod.snd _ _).op ⋙ Y}
  (K : SheafColours P F Y first second) {Q Q₁ Q₂ Q' : NewLabels.{w} 0}

/-- **Restrictions in two steps** with one composite. -/
theorem restrict_square {s₁ : Q ⟶ Q₁} {s₂ : Q₁ ⟶ Q'} {s₃ : Q ⟶ Q₂} {s₄ : Q₂ ⟶ Q'}
    (h : s₁ ≫ s₂ = s₃ ≫ s₄) {τ : Y.obj (op Q') ⟶ Y.obj (op Q)}
    (w₁ : Y.map s₂.op ≫ Y.map s₁.op = τ) (w₂ : Y.map s₄.op ≫ Y.map s₃.op = τ)
    (C : 𝒜 (Y.obj (op Q))) : (K.restrict s₁).app C ≫ (K.restrict s₂).app _ =
      (K.restrict s₃).app C ≫ (K.restrict s₄).app _ ≫
        (K.colour Q').map ((F.comp w₂).hom.app C ≫ (F.comp w₁).inv.app C) := by
  have key {Q₁ : NewLabels.{w} 0} {s : Q ⟶ Q₁} {s' : Q₁ ⟶ Q'} {t : Q ⟶ Q'} (h : s ≫ s' = t)
      (e : Y.map s'.op ≫ Y.map s.op = Y.map t.op) : (K.restrict s).app C ≫ (K.restrict s').app _ ≫
        (K.colour Q').map ((F.comp e).hom.app C) = (K.restrict t).app C := by
    subst h
    exact K.restrict_comp s s' C
  obtain rfl : τ = Y.map (s₁ ≫ s₂).op := w₁.symm.trans (Y.map_comp _ _).symm
  have h₁ := congrArg (· ≫ (K.colour Q').map ((F.comp w₁).inv.app C))
    ((key rfl w₁).trans (key h.symm w₂).symm)
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at h₁
  refine Eq.trans ?_ h₁
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((K.colour Q').map_id _)).trans
    (Category.comp_id _))).symm

/-- **The convolution of two colours, restricted to the diagonal**, is natural in the labels. -/
theorem fuse_restrict_diagonal (s : Q ⟶ Q') {j : union.obj (Q, Q) ⟶ Q}
    {j' : union.obj (Q', Q') ⟶ Q'} (hj : j ≫ s = union.map ((s, s) : (Q, Q) ⟶ (Q', Q')) ≫ j')
    (hf : Y.map j.op ≫ first.app (op (Q, Q)) = 𝟙 _)
    (hg : Y.map j.op ≫ second.app (op (Q, Q)) = 𝟙 _)
    (hf' : Y.map j'.op ≫ first.app (op (Q', Q')) = 𝟙 _)
    (hg' : Y.map j'.op ≫ second.app (op (Q', Q')) = 𝟙 _) {A B : 𝒜 (Y.obj (op Q))} {T T' : 𝒳}
    {a : T ⟶ (K.colour Q).obj A} {b : T ⟶ (K.colour Q).obj B}
    {a' : T' ⟶ (K.colour Q').obj ((F.map (Y.map s.op)).obj A)}
    {b' : T' ⟶ (K.colour Q').obj ((F.map (Y.map s.op)).obj B)}
    (ha : P.IsStronglyCocartesian (keepLabels.app (Q, Q)) a)
    (hb : P.IsStronglyCocartesian (keepFurther.app (Q, Q)) b)
    (ha' : P.IsStronglyCocartesian (keepLabels.app (Q', Q')) a')
    (hb' : P.IsStronglyCocartesian (keepFurther.app (Q', Q')) b') {t : T ⟶ T'}
    (h : a ≫ (K.restrict s).app A = t ≫ a') (h' : b ≫ (K.restrict s).app B = t ≫ b') :
    (K.fuse ha hb ≫ (K.restrict j).app _ ≫ (K.colour Q).map (F.diagonalProduct hf hg A B).hom) ≫
        (K.restrict s).app (A ⊗ B) =
      t ≫ (K.fuse ha' hb' ≫ (K.restrict j').app _ ≫
        (K.colour Q').map (F.diagonalProduct hf' hg' _ _).hom) ≫
          (K.colour Q').map (μ (F.map (Y.map s.op)) A B) := by
  have w : Y.map j'.op ≫ Y.map (union.map ((s, s) : (Q, Q) ⟶ (Q', Q'))).op =
      Y.map s.op ≫ Y.map j.op := by
    rw [← Y.map_comp, ← Y.map_comp, ← op_comp, ← op_comp, hj]
  have h₁ := F.diagonalProduct_restrict hf hg hf' hg'
    (first.naturality (Quiver.Hom.op ((s, s) : (Q, Q) ⟶ (Q', Q'))))
    (second.naturality (Quiver.Hom.op ((s, s) : (Q, Q) ⟶ (Q', Q')))) rfl w A B
  refine comp_of_squares ((K.restrict s).naturality _) (K.restrict_square hj rfl w _)
    (K.fuse_restrict s s ha hb ha' hb' h h') ((K.restrict j').naturality _)
      (Eq.trans ?_ ((K.colour Q').map_comp _ _))
  refine Eq.trans ?_ (congrArg (K.colour Q').map h₁)
  refine ((congrArg (_ ≫ ·) ((K.colour Q').map_comp _ _)).symm.trans
    ((K.colour Q').map_comp _ _).symm).trans (congrArg (fun f => (K.colour Q').map (_ ≫ f)) ?_)
  exact Category.assoc _ _ _

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {n m : ℕ}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒜 : Prestack k → Type u₂}
  [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
  {F : TensorPullback 𝒜}
  (K : SheafColours P F (labelledSpreads X W) (firstLabels X W) (secondLabels X W))
  (s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩)
  {A B : 𝒜 ((labelledSpreads X W).obj (op ⟨n, Fin.elim0⟩))} {T T' : 𝒳}
  {a : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A} {b : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj B}
  {a' : T' ⟶ (K.colour ⟨m, Fin.elim0⟩).obj ((F.map ((labelledSpreads X W).map s.op)).obj A)}
  {b' : T' ⟶ (K.colour ⟨m, Fin.elim0⟩).obj ((F.map ((labelledSpreads X W).map s.op)).obj B)}
  (ha : P.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a)
  (hb : P.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b)
  (ha' : P.IsStronglyCocartesian (keepLabels.app (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) a')
  (hb' : P.IsStronglyCocartesian (keepFurther.app (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) b')

/-- **Products of two sheaves where labels are changed** are those of the restrictions. -/
theorem inTurn_restrict {t : T ⟶ T'} (h : a ≫ (K.restrict s).app A = t ≫ a')
    (h' : b ≫ (K.restrict s).app B = t ≫ b') :
    K.inTurn ha hb ≫ (K.restrict s).app (A ⊗ B) =
      t ≫ K.inTurn ha' hb' ≫ (K.colour ⟨m, Fin.elim0⟩).map
        (μ (F.map ((labelledSpreads X W).map s.op)) A B) :=
  K.fuse_restrict_diagonal s (joinMarks_comp s) (joinMarks_firstLabels X W n)
    (joinMarks_secondLabels X W n) (joinMarks_firstLabels X W m) (joinMarks_secondLabels X W m)
    ha hb ha' hb' h h'

end SheafColours

end SatakeTheory

end
