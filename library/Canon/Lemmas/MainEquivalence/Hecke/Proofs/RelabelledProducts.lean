import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ComparedProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FollowedComparisons
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FurtherProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.RestrictedSheaves

/-!
# Products of comparisons where labels are changed

Let sheaves with the same labels be compared, as colours.  Comparisons of their restrictions along a
map of the labels have products, too, and these commute with the restrictions.

## Main result

* `SatakeTheory.MainEquivalence.ColourComparison.IsProduct.commutes_restrict`
-/

universe v₂ u₂ u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
  LanglandsStatement.HeckeActionOperad MonoidalCategory Opposite SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory (IsNodeBijective)

noncomputable section

namespace SatakeTheory.MainEquivalence.ColourComparison

open NewLabels

variable {k : Type u} [Field k] [CharZero k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂]
  {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}} {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings hlift hfac P₁} {R₂ : ColourReadings hlift hfac P₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := hlift) (hfac := hfac)
      (ModuleOperation.toOperation.map o)).IsEquivalence)
  (H₁ : R₁.IsRead) (H₂ : R₂.IsRead) (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁)
  (hP₂ : SplitsColours P₂)
  {X : Over (Spec (CommRingCat.of k))} {W₁ W₂ : Prestack k} {n m : ℕ} {𝒜 : Prestack k → Type u₂}
  [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)]
  {F : TensorPullback 𝒜}
  {K₁ : SheafColours P₁ F (labelledSpreads X W₁) (firstLabels X W₁) (secondLabels X W₁)}
  {K₂ : SheafColours P₂ F (labelledSpreads X W₂) (firstLabels X W₂) (secondLabels X W₂)}
  (s : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ ⟨m, Fin.elim0⟩)
  {A₁ B₁ : 𝒜 ((labelledSpreads X W₁).obj (op ⟨n, Fin.elim0⟩))}
  {A₂ B₂ : 𝒜 ((labelledSpreads X W₂).obj (op ⟨n, Fin.elim0⟩))}
  {c : SheafComparison R₁ R₂ K₁ K₂ A₁ A₂} {c' : SheafComparison R₁ R₂ K₁ K₂ B₁ B₂} {d}
  {e : SheafComparison R₁ R₂ K₁ K₂ ((F.map ((labelledSpreads X W₁).map s.op)).obj A₁)
    ((F.map ((labelledSpreads X W₂).map s.op)).obj A₂)}
  {e' : SheafComparison R₁ R₂ K₁ K₂ ((F.map ((labelledSpreads X W₁).map s.op)).obj B₁)
    ((F.map ((labelledSpreads X W₂).map s.op)).obj B₂)} {f}

omit [CharZero k] in
/-- Pairs of sheaves map to the pairs of their restrictions. -/
theorem exists_restrictPair {T T' : 𝒳₁} (hP₁ : SplitsColours P₁)
    {a : T ⟶ (K₁.colour ⟨n, Fin.elim0⟩).obj A₁} {b : T ⟶ (K₁.colour ⟨n, Fin.elim0⟩).obj B₁}
    {a' : T' ⟶ (K₁.colour ⟨m, Fin.elim0⟩).obj ((F.map ((labelledSpreads X W₁).map s.op)).obj A₁)}
    {b' : T' ⟶ (K₁.colour ⟨m, Fin.elim0⟩).obj ((F.map ((labelledSpreads X W₁).map s.op)).obj B₁)}
    (ha : P₁.IsStronglyCocartesian (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) a)
    (hb : P₁.IsStronglyCocartesian (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)) b)
    (ha' : P₁.IsStronglyCocartesian (keepLabels.app (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) a')
    (hb' : P₁.IsStronglyCocartesian (keepFurther.app (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩)) b') :
    ∃ t : T ⟶ T', P₁.IsHomLift ((besideColour ⋙ LabelledOperator.colours).map ((s, s) :
        ((⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0) ⟶
          (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩))) t ∧
      a ≫ (K₁.restrict s).app A₁ = t ≫ a' ∧ b ≫ (K₁.restrict s).app B₁ = t ≫ b' := by
  let g : ((⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) : NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0) ⟶
          (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩) := (s, s)
  have h₁ := (K₁.isStronglyCocartesian_restrict s A₁).toIsHomLift
  have h₂ := (K₁.isStronglyCocartesian_restrict s B₁).toIsHomLift
  have e₁ := keepLabels.naturality g
  have e₂ := keepFurther.naturality g
  have h₃ := ha.toIsHomLift
  have h₄ := hb.toIsHomLift
  have i₁ : P₁.IsHomLift (keepLabels.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) ≫ colour.map s)
    (a ≫ (K₁.restrict s).app A₁) := inferInstance
  have i₂ : P₁.IsHomLift (keepFurther.app (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩) ≫ colour.map s)
    (b ≫ (K₁.restrict s).app B₁) := inferInstance
  obtain ⟨t, ⟨ht, h, h'⟩, -⟩ := hP₁.existsUnique ha' hb'
    ((besideColour ⋙ LabelledOperator.colours).map g) (e₁.symm ▸ i₁) (e₂.symm ▸ i₂)
  exact ⟨t, ht, h.symm, h'.symm⟩

include hE H₁ H₂ hP hP₁ hP₂ in
/-- **Products of comparisons where the labels are changed.** -/
theorem IsProduct.commutes_restrict (h : IsProduct c c' d) (h' : IsProduct e e' f)
    (hc : c.Commutes e ((K₁.restrict s).app A₁) ((K₂.restrict s).app A₂))
    (hc' : c'.Commutes e' ((K₁.restrict s).app B₁) ((K₂.restrict s).app B₂)) :
    d.Commutes ((ofMap K₁ (δ _ A₁ B₁)).trans (f.trans (ofMap K₂ (μ _ A₂ B₂))))
      ((K₁.restrict s).app (A₁ ⊗ B₁)) ((K₂.restrict s).app (A₂ ⊗ B₂)) := by
  obtain ⟨T₁, a₁, b₁, ha₁, hb₁⟩ := hP₁.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K₁.obj_colour A₁) (K₁.obj_colour B₁)
  obtain ⟨T₂, a₂, b₂, ha₂, hb₂⟩ := hP₂.exists_parts (⟨n, Fin.elim0⟩, ⟨n, Fin.elim0⟩)
    (K₂.obj_colour A₂) (K₂.obj_colour B₂)
  obtain ⟨T₁', a₁', b₁', ha₁', hb₁'⟩ := hP₁.exists_parts (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩)
    (K₁.obj_colour ((F.map ((labelledSpreads X W₁).map s.op)).obj A₁))
    (K₁.obj_colour ((F.map ((labelledSpreads X W₁).map s.op)).obj B₁))
  obtain ⟨T₂', a₂', b₂', ha₂', hb₂'⟩ := hP₂.exists_parts (⟨m, Fin.elim0⟩, ⟨m, Fin.elim0⟩)
    (K₂.obj_colour ((F.map ((labelledSpreads X W₂).map s.op)).obj A₂))
    (K₂.obj_colour ((F.map ((labelledSpreads X W₂).map s.op)).obj B₂))
  obtain ⟨t₁, ht₁, e₁, e₁'⟩ := exists_restrictPair s hP₁ ha₁ hb₁ ha₁' hb₁'
  obtain ⟨t₂, ht₂, e₂, e₂'⟩ := exists_restrictPair s hP₂ ha₂ hb₂ ha₂' hb₂'
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := existsUnique_pair ha₁ hb₁ ha₂ hb₂ c c' hE H₁ H₂
  obtain ⟨r, ⟨hr, hr'⟩, -⟩ := existsUnique_pair ha₁' hb₁' ha₂' hb₂' e e' hE H₁ H₂
  have hi {l : ℕ} (i) : (((joinMarked l).app (allMarked.{u + 1} l)).index i).isSome :=
    (congrArg Option.isSome (index_joinMarked (allMarked l) i)).trans rfl
  have hs (i) : (colour.map s).index i = some (0 : Fin 1) := match i with
    | (0 : Fin 1) => rfl
  have hs' (i) : ((colour.map s).index i).isSome := hs i ▸ rfl
  have hk₁ := (K₁.isStronglyCocartesian_restrict s A₁).toIsHomLift
  have hk₁' := (K₁.isStronglyCocartesian_restrict s B₁).toIsHomLift
  have hk₂ := (K₂.isStronglyCocartesian_restrict s A₂).toIsHomLift
  have hk₂' := (K₂.isStronglyCocartesian_restrict s B₂).toIsHomLift
  have h₁ : p.Commutes r t₁ t₂ := by
    refine commutes_pair ha₁' hb₁' ha₂' hb₂' hE H₂ hr hr' ?_ ?_
    · rw [← e₁, ← e₂]
      exact fun {_ _} => hp.comp hc ha₁.toIsHomLift ha₂.toIsHomLift hk₁ hk₂ hs'
    · rw [← e₁', ← e₂']
      exact fun {_ _} => hp'.comp hc' hb₁.toIsHomLift hb₂.toIsHomLift hk₁' hk₂' hs'
  have h₂ : p.Commutes f (t₁ ≫ K₁.inTurn ha₁' hb₁') (t₂ ≫ K₂.inTurn ha₂' hb₂') :=
    h₁.comp (h' ha₁' hb₁' ha₂' hb₂' hr hr') ht₁ ht₂
      (K₁.isStronglyCocartesian_inTurn ha₁' hb₁').toIsHomLift
        (K₂.isStronglyCocartesian_inTurn ha₂' hb₂').toIsHomLift hi
  have w₁ := K₁.inTurn_restrict s ha₁ hb₁ ha₁' hb₁' e₁ e₁'
  have w₂ := K₂.inTurn_restrict s ha₂ hb₂ ha₂' hb₂' e₂ e₂'
  have hμ := K₂.isHomLift_map (μ (F.map ((labelledSpreads X W₂).map s.op)) A₂ B₂)
  have hδ := K₁.isHomLift_map (δ (F.map ((labelledSpreads X W₁).map s.op)) A₁ B₁)
  have h₃ : p.Commutes (f.trans (ofMap K₂ (μ (F.map ((labelledSpreads X W₂).map s.op)) A₂ B₂)))
      (K₁.inTurn ha₁ hb₁ ≫ (K₁.restrict s).app (A₁ ⊗ B₁) ≫ (K₁.colour ⟨m, Fin.elim0⟩).map
        (δ (F.map ((labelledSpreads X W₁).map s.op)) A₁ B₁))
      (K₂.inTurn ha₂ hb₂ ≫ (K₂.restrict s).app (A₂ ⊗ B₂)) := by
    have h : p.Commutes (f.trans (ofMap K₂ (μ (F.map ((labelledSpreads X W₂).map s.op)) A₂ B₂)))
      (t₁ ≫ K₁.inTurn ha₁' hb₁') ((t₂ ≫ K₂.inTurn ha₂' hb₂') ≫ _) := h₂.trans_ofHom hμ
    have i₁ : K₁.inTurn ha₁ hb₁ ≫ (K₁.restrict s).app (A₁ ⊗ B₁) ≫ (K₁.colour ⟨m, Fin.elim0⟩).map
        (δ (F.map ((labelledSpreads X W₁).map s.op)) A₁ B₁) = t₁ ≫ K₁.inTurn ha₁' hb₁' := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w₁).trans ?_)
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, Functor.Monoidal.μ_δ,
        CategoryTheory.Functor.map_id]
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    rw [i₁, w₂, ← Category.assoc]
    exact fun {_ _} => h
  have hr₁ := K₁.isStronglyCocartesian_restrict s (A₁ ⊗ B₁)
  have hr₂ := K₂.isStronglyCocartesian_restrict s (A₂ ⊗ B₂)
  exact fun {_ _} => Commutes.ofHom_trans (Commutes.of_comp hE H₁ H₂ hP
    (h ha₁ hb₁ ha₂ hb₂ hp hp') h₃ (fun i => index_joinMarked (allMarked n) i)
      (K₁.isStronglyCocartesian_inTurn ha₁ hb₁)
        (K₂.isStronglyCocartesian_inTurn ha₂ hb₂).toIsHomLift hs hr₁ hr₂.toIsHomLift hδ) hδ

end SatakeTheory.MainEquivalence.ColourComparison

end
