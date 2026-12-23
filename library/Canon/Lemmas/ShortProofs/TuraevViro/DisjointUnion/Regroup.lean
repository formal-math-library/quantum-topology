/-
A disjoint union of three triangulated surfaces in either grouping.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Assoc
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.IteratedBands

/-!
# Regrouping a disjoint union of three surfaces

A disjoint union of a surface and the union of two others is the disjoint union of the union of
the first two and the third, when an increasing map of vertices of the one grouping carries each
of the two first surfaces to itself.  The unions of three states in the two groupings agree.

## Main results

* `ShortProofs.TuraevViro.IsDisjointUnion.regroup`: the other grouping.
* `ShortProofs.TuraevViro.IsDisjointUnion.spaceUnion_assoc`: the unions of states agree.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory TensorCat PreAbstractSimplicialComplex
open _root_.TuraevViro
open scoped TensorProduct

variable {n n₁ n₂ n₃ n₄ n₅ : ℕ} {ι ι₁ ι₂ ι₃ ι₄ ι₅ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {K₄ : PreAbstractSimplicialComplex (Fin n₄)} {P₄ : Set (Fin 3 → Fin n₄)} {v₄ : ι₄ → Fin n₄}
  {K₅ : PreAbstractSimplicialComplex (Fin n₅)} {P₅ : Set (Fin 3 → Fin n₅)} {v₅ : ι₅ → Fin n₅}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {S₃ : DiscClosure K₃ P₃ v₃} {S₄ : DiscClosure K₄ P₄ v₄} {S₅ : DiscClosure K₅ P₅ v₅}

/-- A part of a part is a part. -/
theorem IsPart.comp {i : Fin n₁ → Fin n} {j : ι₁ → ι} {i' : Fin n₂ → Fin n₁} {j' : ι₂ → ι₁}
    (h : IsPart S S₁ i j) (h' : IsPart S₁ S₂ i' j') : IsPart S S₂ (i ∘ i') (j ∘ j') where
  strictMono := h.strictMono.comp h'.strictMono
  image_mem s hs := by
    rw [← Finset.image_image]
    exact h.image_mem _ (h'.image_mem s hs)
  orientation t := (h.orientation (h'.mapTriangle t)).trans (h'.orientation t)
  rot d d' hd := by
    rw [h.rot (h'.mapDart d) d' hd, h'.rot d (h'.mapDart d) rfl]
    rfl
  discBase a := by
    rw [Function.comp_apply, h.discBase, h'.discBase]
    rfl

/-- A union of two surfaces is a part where both are, on the same vertices. -/
theorem IsDisjointUnion.isPart {i₁ : Fin n₁ → Fin n₄} {i₂ : Fin n₂ → Fin n₄} {j₁ : ι₁ → ι₄}
    {j₂ : ι₂ → ι₄} (h : IsDisjointUnion S₄ S₁ S₂ i₁ i₂ j₁ j₂) {φ : Fin n₄ → Fin n}
    {ψ : ι₄ → ι} (hφ : StrictMono φ) (h₁ : IsPart S S₁ (φ ∘ i₁) (ψ ∘ j₁))
    (h₂ : IsPart S S₂ (φ ∘ i₂) (ψ ∘ j₂)) : IsPart S S₄ φ ψ where
  strictMono := hφ
  image_mem s hs := by
    rcases h.cover s hs with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rw [Finset.image_image]
    exacts [h₁.image_mem a ha, h₂.image_mem a ha]
  orientation t := by
    obtain ⟨x | x, rfl⟩ := h.bijective_triangle.2 t
    · exact (h₁.orientation x).trans (h.left.orientation x).symm
    · exact (h₂.orientation x).trans (h.right.orientation x).symm
  rot d d' hd := by
    rcases h.cover _ d.2.2 with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (he ▸ by simp : d.1.1 ∈ a.image i₁)
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he ▸ by simp : d.1.2 ∈ a.image i₁)
      have hxy : {x, y} ∈ K₁.faces := by
        rwa [show ({x, y} : Finset _) = a from Finset.image_injective h.left.strictMono.injective
          (by rw [he, Finset.image_insert, Finset.image_singleton, hx, hy])]
      let d₁ : K₁.Dart := ⟨(x, y), fun e => d.2.1 (hx.symm.trans ((congrArg i₁ e).trans hy)), hxy⟩
      rw [h.left.rot d₁ d (Prod.ext hx.symm hy.symm), h₁.rot d₁ d' (hd.trans
        (Prod.ext (congrArg φ hx.symm) (congrArg φ hy.symm)))]
      rfl
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (he ▸ by simp : d.1.1 ∈ a.image i₂)
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he ▸ by simp : d.1.2 ∈ a.image i₂)
      have hxy : {x, y} ∈ K₂.faces := by
        rwa [show ({x, y} : Finset _) = a from Finset.image_injective h.right.strictMono.injective
          (by rw [he, Finset.image_insert, Finset.image_singleton, hx, hy])]
      let d₂ : K₂.Dart := ⟨(x, y), fun e => d.2.1 (hx.symm.trans ((congrArg i₂ e).trans hy)), hxy⟩
      rw [h.right.rot d₂ d (Prod.ext hx.symm hy.symm), h₂.rot d₂ d' (hd.trans
        (Prod.ext (congrArg φ hx.symm) (congrArg φ hy.symm)))]
      rfl
  discBase a := by
    obtain ⟨x | x, rfl⟩ := h.discs.2 a
    · show (S.discBase ((ψ ∘ j₁) x)).1 = _
      rw [h₁.discBase, Sum.elim_inl, h.left.discBase]
      rfl
    · show (S.discBase ((ψ ∘ j₂) x)).1 = _
      rw [h₂.discBase, Sum.elim_inr, h.right.discBase]
      rfl

variable {a₁ : Fin n₁ → Fin n₄} {a₂ : Fin n₂ → Fin n₄} {p₁ : ι₁ → ι₄} {p₂ : ι₂ → ι₄}
  (ha : IsDisjointUnion S₄ S₁ S₂ a₁ a₂ p₁ p₂)
  {b₂ : Fin n₂ → Fin n₅} {b₃ : Fin n₃ → Fin n₅} {q₂ : ι₂ → ι₅} {q₃ : ι₃ → ι₅}
  (hb : IsDisjointUnion S₅ S₂ S₃ b₂ b₃ q₂ q₃)
  {d₁ : Fin n₁ → Fin n} {d₅ : Fin n₅ → Fin n} {s₁ : ι₁ → ι} {s₅ : ι₅ → ι}
  (hd : IsDisjointUnion S S₁ S₅ d₁ d₅ s₁ s₅)
  {c₄ : Fin n₄ → Fin n} {t₄ : ι₄ → ι} (h₁ : c₄ ∘ a₁ = d₁) (h₂ : c₄ ∘ a₂ = d₅ ∘ b₂)
  (g₁ : t₄ ∘ p₁ = s₁) (g₂ : t₄ ∘ p₂ = s₅ ∘ q₂)

include ha hb hd h₁ h₂ g₁ g₂ in
/-- **The other grouping.** -/
theorem IsDisjointUnion.regroup (hc : StrictMono c₄) :
    IsDisjointUnion S S₄ S₃ c₄ (d₅ ∘ b₃) t₄ (s₅ ∘ q₃) where
  left := ha.isPart hc (by rw [h₁, g₁]; exact hd.left)
    (by rw [h₂, g₂]; exact hd.right.comp hb.left)
  right := hd.right.comp hb.right
  disjoint x y := by
    obtain ⟨x | x, rfl⟩ := ha.bijective_vert.2 x
    · rw [Sum.elim_inl, ← Function.comp_apply (f := c₄), h₁]
      exact hd.disjoint _ _
    · rw [Sum.elim_inr, ← Function.comp_apply (f := c₄), h₂]
      exact fun e => hb.disjoint _ _ (hd.right.strictMono.injective e)
  cover s hs := by
    rcases hd.cover s hs with ⟨a, ha', rfl⟩ | ⟨a, ha', rfl⟩
    · exact Or.inl ⟨a.image a₁, ha.left.image_mem a ha', by rw [Finset.image_image, h₁]⟩
    · rcases hb.cover a ha' with ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩
      · exact Or.inl ⟨b.image a₂, ha.right.image_mem b hb', by
          rw [Finset.image_image, Finset.image_image, h₂]⟩
      · exact Or.inr ⟨b, hb', by rw [Finset.image_image]⟩
  discs := by
    refine ⟨fun x y e => ?_, fun z => ?_⟩
    · have hs := hd.discs.1
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at e
      · obtain ⟨x | x, rfl⟩ := ha.discs.2 x <;> obtain ⟨y | y, rfl⟩ := ha.discs.2 y <;>
          simp only [Sum.elim_inl, Sum.elim_inr, ← Function.comp_apply (f := t₄), g₁, g₂] at e
        · exact congrArg _ (congrArg p₁ (Sum.inl.inj (hs (a₁ := .inl x) (a₂ := .inl y) e)))
        · exact absurd (hs (a₁ := .inl x) (a₂ := .inr (q₂ y)) e) Sum.inl_ne_inr
        · exact absurd (hs (a₁ := .inr (q₂ x)) (a₂ := .inl y) e) Sum.inr_ne_inl
        · exact congrArg _ (congrArg p₂ (Sum.inl.inj (hb.discs.1 (a₁ := .inl x) (a₂ := .inl y)
            (Sum.inr.inj (hs (a₁ := .inr (q₂ x)) (a₂ := .inr (q₂ y)) e)))))
      · obtain ⟨x | x, rfl⟩ := ha.discs.2 x <;>
          simp only [Sum.elim_inl, Sum.elim_inr, ← Function.comp_apply (f := t₄), g₁, g₂] at e
        · exact absurd (hs (a₁ := .inl x) (a₂ := .inr (q₃ y)) e) Sum.inl_ne_inr
        · exact absurd (hb.discs.1 (a₁ := .inl x) (a₂ := .inr y)
            (Sum.inr.inj (hs (a₁ := .inr (q₂ x)) (a₂ := .inr (q₃ y)) e))) Sum.inl_ne_inr
      · obtain ⟨y | y, rfl⟩ := ha.discs.2 y <;>
          simp only [Sum.elim_inl, Sum.elim_inr, ← Function.comp_apply (f := t₄), g₁, g₂] at e
        · exact absurd (hs (a₁ := .inr (q₃ x)) (a₂ := .inl y) e) Sum.inr_ne_inl
        · exact absurd (hb.discs.1 (a₁ := .inr x) (a₂ := .inl y)
            (Sum.inr.inj (hs (a₁ := .inr (q₃ x)) (a₂ := .inr (q₂ y)) e))) Sum.inr_ne_inl
      · exact congrArg _ (Sum.inr.inj (hb.discs.1 (a₁ := .inr x) (a₂ := .inr y)
          (Sum.inr.inj (hs (a₁ := .inr (q₃ x)) (a₂ := .inr (q₃ y)) e))))
    · obtain ⟨z | z, rfl⟩ := hd.discs.2 z
      · exact ⟨Sum.inl (p₁ z), congrFun g₁ z⟩
      · obtain ⟨z | z, rfl⟩ := hb.discs.2 z
        · exact ⟨Sum.inl (p₂ z), congrFun g₂ z⟩
        · exact ⟨Sum.inr z, rfl⟩

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
  (hc' : IsDisjointUnion S S₄ S₃ c₄ (d₅ ∘ b₃) t₄ (s₅ ∘ q₃))

include g₁ in
/-- The colours of the first surface in the two groupings. -/
theorem colours_regroup_first {α : Type*} (Y : ι → α) : (Y ∘ t₄) ∘ p₁ = Y ∘ s₁ :=
  (Function.comp_assoc Y t₄ p₁).trans (congrArg (Y ∘ ·) g₁)

include g₂ in
/-- The colours of the second surface in the two groupings. -/
theorem colours_regroup_second {α : Type*} (Y : ι → α) : (Y ∘ t₄) ∘ p₂ = (Y ∘ s₅) ∘ q₂ :=
  (Function.comp_assoc Y t₄ p₂).trans ((congrArg (Y ∘ ·) g₂).trans rfl)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- A union with the first state carried to equal colours, read off the cells. -/
theorem IsDisjointUnion.spaceUnion_spaceCast {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n}
    {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {Z : ι₁ → Center C}
    (e : Z = Y ∘ j₁) (x : S₁.space k Z) (z : S₂.space k (Y ∘ j₂)) :
    h.spaceUnion k Y (Excision.spaceCast k S₁ e x ⊗ₜ z) =
      CellEmbedding.spaceUnion h.isUnion_embedding k
        (fun f => (congrArg (S₁.colours · f) e).trans (h.left.colours_eq Y f))
        (h.right.colours_eq Y) (x ⊗ₜ z) := by
  subst e
  rfl

include ha hb hd h₁ h₂ in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- **The unions of three states in the two groupings agree.** -/
theorem IsDisjointUnion.spaceUnion_assoc (x : S₁.space k ((Y ∘ t₄) ∘ p₁))
    (y : S₂.space k ((Y ∘ t₄) ∘ p₂)) (z : S₃.space k ((Y ∘ s₅) ∘ q₃)) :
    hc'.spaceUnion k Y (ha.spaceUnion k (Y ∘ t₄) (x ⊗ₜ y) ⊗ₜ z) =
      hd.spaceUnion k Y (Excision.spaceCast k S₁ (colours_regroup_first g₁ Y) x ⊗ₜ
        hb.spaceUnion k (Y ∘ s₅)
          (Excision.spaceCast k S₂ (colours_regroup_second g₂ Y) y ⊗ₜ z)) := by
  rw [hd.spaceUnion_spaceCast k Y, hb.spaceUnion_spaceCast k (Y ∘ s₅)]
  refine CellEmbedding.spaceUnion_assoc ha.isUnion_embedding hb.isUnion_embedding
    hc'.isUnion_embedding hd.isUnion_embedding (fun e => ?_) (fun e => ?_) (fun _ => rfl)
    (fun f => ?_) (fun f => ?_) (fun f => ?_) k _ _ _ _ _ _ _ _ x y z
  · exact Subtype.ext (Prod.ext (congrFun h₁ _) (congrFun h₁ _))
  · exact Subtype.ext (Prod.ext (congrFun h₂ _) (congrFun h₂ _))
  · rcases f with f | f
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrFun h₁ _)
        (Prod.ext (congrFun h₁ _) (congrFun h₁ _))))
    · exact congrArg Sum.inr (congrFun g₁ f)
  · rcases f with f | f
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrFun h₂ _)
        (Prod.ext (congrFun h₂ _) (congrFun h₂ _))))
    · exact congrArg Sum.inr (congrFun g₂ f)
  · rcases f with f | f <;> rfl

end ShortProofs.TuraevViro
