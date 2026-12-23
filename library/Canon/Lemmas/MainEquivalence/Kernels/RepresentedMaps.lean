import Canon.Lemmas.MainEquivalence.Kernels.LargestParts

/-!
# Maps of values from those at representatives

Let the maps between the objects `p` and `E q` of a category come from maps of the objects `q`, at
least for those `q` that represent an object `p`.  Then natural maps between values at the objects
`q` are maps between values at the objects `p`.  If the first ones are products, so are the others.

## Main results

* `CategoryTheory.exists_map_of_representatives`
* `CategoryTheory.ValueTensor.CrossTensor.commSq_of_representatives`
-/

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {𝒱 𝒬 𝒟 : Type*} [Category* 𝒱] [Category* 𝒬] [Category* 𝒟] {E : 𝒬 ⥤ 𝒱}

/-- **Maps of values from those at representatives** `E q ≅ p`. -/
theorem exists_map_of_representatives {A : 𝒱ᵒᵖ ⥤ 𝒟} {G : 𝒬ᵒᵖ ⥤ 𝒟} (κ : E.op ⋙ A ⟶ G) {p : 𝒱}
    {B : 𝒟} {S : 𝒬 → Sort*} {τ : ∀ {q} (_ : E.obj q ⟶ p) (_ : S q), B ⟶ G.obj (op q)}
    (hτ : ∀ {q q'} (g : q' ⟶ q) (i : E.obj q ⟶ p) (s : S q) (s' : S q'),
      τ (E.map g ≫ i) s' = τ i s ≫ G.map g.op) {q : 𝒬} (i : E.obj q ≅ p) (s : S q)
    (hi : IsIso (τ i.hom s)) (hE : ∀ {q'} (_ : S q') (f : E.obj q' ⟶ E.obj q), ∃ g, E.map g = f) :
    ∃ l : A.obj (op p) ⟶ B, ∀ {q'} (i' : E.obj q' ⟶ p) (s' : S q'),
      l ≫ τ i' s' = A.map i'.op ≫ κ.app (op q') := by
  refine ⟨A.map i.hom.op ≫ κ.app (op q) ≫ inv (τ i.hom s), fun {q'} i' s' => ?_⟩
  obtain ⟨g, hg⟩ := hE s' (i' ≫ i.inv)
  obtain rfl : E.map g ≫ i.hom = i' := by rw [hg, Category.assoc, i.inv_hom_id, Category.comp_id]
  have h := κ.naturality g.op
  rw [hτ g i.hom s s']
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← h, op_comp, A.map_comp, Category.assoc]
  rfl

/-- These maps are natural. -/
theorem commSq_of_representative {A : 𝒱ᵒᵖ ⥤ 𝒟} {p p' q : 𝒱} {i : q ⟶ p} {f : p ⟶ p'} {B B' G : 𝒟}
    {β : B' ⟶ B} {τ : B ⟶ G} {τ' : B' ⟶ G} [Mono τ] (hτ : β ≫ τ = τ') {x : A.obj (op p) ⟶ B}
    {x' : A.obj (op p') ⟶ B'} {y : A.obj (op q) ⟶ G} (h : x ≫ τ = A.map i.op ≫ y)
    (h' : x' ≫ τ' = A.map (i ≫ f).op ≫ y) : CommSq x' (A.map f.op) β x :=
  ⟨(cancel_mono τ).1 (by rw [Category.assoc, hτ, h', Category.assoc, h, op_comp, A.map_comp_assoc])⟩

variable {𝒮₁ 𝒮₂ : Type*} [MonoidalCategory 𝒱] [MonoidalCategory 𝒬] [Category* 𝒮₁]
  [MonoidalCategory 𝒮₁] [Category* 𝒮₂] [MonoidalCategory 𝒮₂] {𝒦₁ : 𝒮₁ ⥤ 𝒟} {𝒦₂ : 𝒮₂ ⥤ 𝒟}
  {m : ValueTensor 𝒦₁} (t : m.CrossTensor 𝒦₂) [E.Monoidal] {F : 𝒱ᵒᵖ ⥤ 𝒮₁} [F.Monoidal]
  {G : 𝒬ᵒᵖ ⥤ 𝒮₂} [G.Monoidal]

/-- **Products of maps of values from those at representatives.** -/
theorem ValueTensor.CrossTensor.commSq_of_representatives {U p : 𝒱} {q q' : 𝒬} {i : E.obj q ⟶ U}
    {i' : E.obj q' ⟶ p} {B B' B'' : 𝒮₂} {τ : B ⟶ G.obj (op q)} {τ' : B' ⟶ G.obj (op q')}
    {τ'' : B'' ⟶ G.obj (op (q ⊗ q'))} [Mono (𝒦₂.map τ'')] {β : B ⊗ B' ⟶ B''}
    (hβ : CommSq (τ ⊗ₘ τ') β (μ G (op q) (op q')) τ'')
    -- the maps at the objects
    {x : 𝒦₁.obj (F.obj (op U)) ⟶ 𝒦₂.obj B} {x' : 𝒦₁.obj (F.obj (op p)) ⟶ 𝒦₂.obj B'}
    {x'' : 𝒦₁.obj (F.obj (op (U ⊗ p))) ⟶ 𝒦₂.obj B''}
    -- the maps at their representatives
    {y : 𝒦₁.obj (F.obj (op (E.obj q))) ⟶ 𝒦₂.obj (G.obj (op q))}
    {y' : 𝒦₁.obj (F.obj (op (E.obj q'))) ⟶ 𝒦₂.obj (G.obj (op q'))}
    {y'' : 𝒦₁.obj (F.obj (op (E.obj (q ⊗ q')))) ⟶ 𝒦₂.obj (G.obj (op (q ⊗ q')))}
    (h : x ≫ 𝒦₂.map τ = 𝒦₁.map (F.map i.op) ≫ y) (h' : x' ≫ 𝒦₂.map τ' = 𝒦₁.map (F.map i'.op) ≫ y')
    (h'' : x'' ≫ 𝒦₂.map τ'' = 𝒦₁.map (F.map (δ E q q' ≫ (i ⊗ₘ i')).op) ≫ y'')
    (hy : t.tensor y y' ≫ 𝒦₂.map (μ G (op q) (op q')) =
      𝒦₁.map (μ F (op (E.obj q)) (op (E.obj q')) ≫ F.map (δ E q q').op) ≫ y'') :
    CommSq (t.tensor x x') (𝒦₁.map (μ F (op U) (op p))) (𝒦₂.map β) x'' := by
  refine ⟨(cancel_mono (𝒦₂.map τ'')).1 ?_⟩
  have h₁ : μ F (op U) (op p) ≫ F.map (δ E q q' ≫ (i ⊗ₘ i')).op =
      (F.map i.op ⊗ₘ F.map i'.op) ≫ μ F _ _ ≫ F.map (δ E q q').op := by
    rw [op_comp, F.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (μ_natural F i.op i'.op).symm
  rw [Category.assoc, Category.assoc, h'', ← 𝒦₂.map_comp, ← hβ.w, 𝒦₂.map_comp,
    reassoc_of% t.tensor_comp_map, h, h', ← t.comp_tensor, Category.assoc, hy, m.tensor_map,
    ← 𝒦₁.map_comp_assoc, ← 𝒦₁.map_comp_assoc, h₁]

end CategoryTheory
