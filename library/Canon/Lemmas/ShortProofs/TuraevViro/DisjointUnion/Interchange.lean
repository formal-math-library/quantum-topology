/-
A disjoint union of four triangulated surfaces in two pairings.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.InterchangeCells
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Regroup

/-!
# Pairing a disjoint union of four surfaces

A disjoint union of the unions of two pairs of surfaces is the disjoint union of the two unions
across the pairs, when increasing maps of vertices carry these into the whole compatibly.  The
unions of four states in the two pairings agree.

## Main results

* `ShortProofs.TuraevViro.IsDisjointUnion.interchange`: the other pairing.
* `ShortProofs.TuraevViro.IsDisjointUnion.spaceUnion_interchange`: the unions of states agree.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

open CategoryTheory TensorCat PreAbstractSimplicialComplex
open _root_.TuraevViro
open scoped TensorProduct

variable {n n₁ n₂ n₃ n₄ n₅ n₆ n₇ n₈ : ℕ} {ι ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ ι₈ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {K₄ : PreAbstractSimplicialComplex (Fin n₄)} {P₄ : Set (Fin 3 → Fin n₄)} {v₄ : ι₄ → Fin n₄}
  {K₅ : PreAbstractSimplicialComplex (Fin n₅)} {P₅ : Set (Fin 3 → Fin n₅)} {v₅ : ι₅ → Fin n₅}
  {K₆ : PreAbstractSimplicialComplex (Fin n₆)} {P₆ : Set (Fin 3 → Fin n₆)} {v₆ : ι₆ → Fin n₆}
  {K₇ : PreAbstractSimplicialComplex (Fin n₇)} {P₇ : Set (Fin 3 → Fin n₇)} {v₇ : ι₇ → Fin n₇}
  {K₈ : PreAbstractSimplicialComplex (Fin n₈)} {P₈ : Set (Fin 3 → Fin n₈)} {v₈ : ι₈ → Fin n₈}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {S₃ : DiscClosure K₃ P₃ v₃} {S₄ : DiscClosure K₄ P₄ v₄} {S₅ : DiscClosure K₅ P₅ v₅}
  {S₆ : DiscClosure K₆ P₆ v₆} {S₇ : DiscClosure K₇ P₇ v₇} {S₈ : DiscClosure K₈ P₈ v₈}
  {a₁ : Fin n₁ → Fin n₅} {a₂ : Fin n₂ → Fin n₅} {x₁ : ι₁ → ι₅} {x₂ : ι₂ → ι₅}
  (ha : IsDisjointUnion S₅ S₁ S₂ a₁ a₂ x₁ x₂)
  {b₃ : Fin n₃ → Fin n₆} {b₄ : Fin n₄ → Fin n₆} {y₃ : ι₃ → ι₆} {y₄ : ι₄ → ι₆}
  (hb : IsDisjointUnion S₆ S₃ S₄ b₃ b₄ y₃ y₄)
  {c₅ : Fin n₅ → Fin n} {c₆ : Fin n₆ → Fin n} {t₅ : ι₅ → ι} {t₆ : ι₆ → ι}
  (hc : IsDisjointUnion S S₅ S₆ c₅ c₆ t₅ t₆)
  {p₁ : Fin n₁ → Fin n₇} {p₃ : Fin n₃ → Fin n₇} {z₁ : ι₁ → ι₇} {z₃ : ι₃ → ι₇}
  (hp : IsDisjointUnion S₇ S₁ S₃ p₁ p₃ z₁ z₃)
  {q₂ : Fin n₂ → Fin n₈} {q₄ : Fin n₄ → Fin n₈} {w₂ : ι₂ → ι₈} {w₄ : ι₄ → ι₈}
  (hq : IsDisjointUnion S₈ S₂ S₄ q₂ q₄ w₂ w₄)
  {d₇ : Fin n₇ → Fin n} {d₈ : Fin n₈ → Fin n} {t₇ : ι₇ → ι} {t₈ : ι₈ → ι}
  (h₁ : d₇ ∘ p₁ = c₅ ∘ a₁) (h₃ : d₇ ∘ p₃ = c₆ ∘ b₃) (h₂ : d₈ ∘ q₂ = c₅ ∘ a₂)
  (h₄ : d₈ ∘ q₄ = c₆ ∘ b₄) (g₁ : t₇ ∘ z₁ = t₅ ∘ x₁) (g₃ : t₇ ∘ z₃ = t₆ ∘ y₃)
  (g₂ : t₈ ∘ w₂ = t₅ ∘ x₂) (g₄ : t₈ ∘ w₄ = t₆ ∘ y₄)

include ha hb hc hp hq h₁ h₂ h₃ h₄ g₁ g₂ g₃ g₄ in
/-- **The other pairing.** -/
theorem IsDisjointUnion.interchange (hd₇ : StrictMono d₇) (hd₈ : StrictMono d₈) :
    IsDisjointUnion S S₇ S₈ d₇ d₈ t₇ t₈ where
  left := hp.isPart hd₇ (by rw [h₁, g₁]; exact hc.left.comp ha.left)
    (by rw [h₃, g₃]; exact hc.right.comp hb.left)
  right := hq.isPart hd₈ (by rw [h₂, g₂]; exact hc.left.comp ha.right)
    (by rw [h₄, g₄]; exact hc.right.comp hb.right)
  disjoint x y := by
    obtain ⟨x | x, rfl⟩ := hp.bijective_vert.2 x <;>
      obtain ⟨y | y, rfl⟩ := hq.bijective_vert.2 y <;>
      simp only [Sum.elim_inl, Sum.elim_inr, ← Function.comp_apply (f := d₇),
        ← Function.comp_apply (f := d₈), h₁, h₂, h₃, h₄]
    · exact fun e => ha.disjoint _ _ (hc.left.strictMono.injective e)
    · exact hc.disjoint _ _
    · exact fun e => hc.disjoint _ _ e.symm
    · exact fun e => hb.disjoint _ _ (hc.right.strictMono.injective e)
  cover s hs := by
    rcases hc.cover s hs with ⟨a, ha', rfl⟩ | ⟨a, ha', rfl⟩
    · rcases ha.cover a ha' with ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩
      · exact Or.inl ⟨_, hp.left.image_mem b hb', by
          rw [Finset.image_image, Finset.image_image, h₁]⟩
      · exact Or.inr ⟨_, hq.left.image_mem b hb', by
          rw [Finset.image_image, Finset.image_image, h₂]⟩
    · rcases hb.cover a ha' with ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩
      · exact Or.inl ⟨_, hp.right.image_mem b hb', by
          rw [Finset.image_image, Finset.image_image, h₃]⟩
      · exact Or.inr ⟨_, hq.right.image_mem b hb', by
          rw [Finset.image_image, Finset.image_image, h₄]⟩
  discs := by
    let ea := Equiv.ofBijective _ hp.discs
    let eb := Equiv.ofBijective _ hq.discs
    have key : Sum.elim t₇ t₈ ∘ Sum.map (Sum.elim z₁ z₃) (Sum.elim w₂ w₄) =
        Sum.elim t₅ t₆ ∘ Sum.map (Sum.elim x₁ x₂) (Sum.elim y₃ y₄) ∘
          Equiv.sumSumSumComm ι₁ ι₃ ι₂ ι₄ := by
      funext z
      rcases z with (z | z) | (z | z)
      exacts [congrFun g₁ z, congrFun g₃ z, congrFun g₂ z, congrFun g₄ z]
    have hbij : Function.Bijective
        (Sum.elim t₇ t₈ ∘ Sum.map (Sum.elim z₁ z₃) (Sum.elim w₂ w₄)) := by
      rw [key]
      exact hc.discs.comp ((ha.discs.sumMap hb.discs).comp (Equiv.bijective _))
    exact (Function.Bijective.of_comp_iff _ (hp.discs.sumMap hq.discs)).1 hbij

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)
  (hd : IsDisjointUnion S S₇ S₈ d₇ d₈ t₇ t₈)

/-- Colours in the two pairings. -/
theorem colours_pairing {α β γ δ ε : Type*} (Y : δ → ε) {f : α → β} {g : β → δ} {f' : α → γ}
    {g' : γ → δ} (h : g' ∘ f' = g ∘ f) : (Y ∘ g) ∘ f = (Y ∘ g') ∘ f' :=
  funext fun a => (congrArg Y (congrFun h a)).symm

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- A union with both states carried to equal colours, read off the cells. -/
theorem IsDisjointUnion.spaceUnion_spaceCast₂ {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n}
    {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {Z : ι₁ → Center C}
    (e : Z = Y ∘ j₁) {Z' : ι₂ → Center C} (e' : Z' = Y ∘ j₂) (x : S₁.space k Z)
    (z : S₂.space k Z') :
    h.spaceUnion k Y (Excision.spaceCast k S₁ e x ⊗ₜ Excision.spaceCast k S₂ e' z) =
      CellEmbedding.spaceUnion h.isUnion_embedding k
        (fun f => (congrArg (S₁.colours · f) e).trans (h.left.colours_eq Y f))
        (fun f => (congrArg (S₂.colours · f) e').trans (h.right.colours_eq Y f)) (x ⊗ₜ z) := by
  subst e e'
  rfl

include ha hb hc hp hq h₁ h₂ h₃ h₄ in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- **The unions of four states in the two pairings agree.** -/
theorem IsDisjointUnion.spaceUnion_interchange (x : S₁.space k ((Y ∘ t₅) ∘ x₁))
    (y : S₂.space k ((Y ∘ t₅) ∘ x₂)) (z : S₃.space k ((Y ∘ t₆) ∘ y₃))
    (w : S₄.space k ((Y ∘ t₆) ∘ y₄)) :
    hc.spaceUnion k Y (ha.spaceUnion k (Y ∘ t₅) (x ⊗ₜ y) ⊗ₜ
        hb.spaceUnion k (Y ∘ t₆) (z ⊗ₜ w)) =
      hd.spaceUnion k Y
        (hp.spaceUnion k (Y ∘ t₇) (Excision.spaceCast k S₁ (colours_pairing Y g₁) x ⊗ₜ
            Excision.spaceCast k S₃ (colours_pairing Y g₃) z) ⊗ₜ
          hq.spaceUnion k (Y ∘ t₈) (Excision.spaceCast k S₂ (colours_pairing Y g₂) y ⊗ₜ
            Excision.spaceCast k S₄ (colours_pairing Y g₄) w)) := by
  rw [hp.spaceUnion_spaceCast₂ k (Y ∘ t₇), hq.spaceUnion_spaceCast₂ k (Y ∘ t₈)]
  refine CellEmbedding.spaceUnion_interchange ha.isUnion_embedding hb.isUnion_embedding
    hc.isUnion_embedding k _ _ _ _ _ _ _ _ _ _ _ _ hp.isUnion_embedding hq.isUnion_embedding
    hd.isUnion_embedding (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun e => ?_) (fun f => ?_)
    (fun f => ?_) (fun f => ?_) (fun f => ?_) x y z w
  · exact Subtype.ext (Prod.ext (congrFun h₁ _).symm (congrFun h₁ _).symm)
  · exact Subtype.ext (Prod.ext (congrFun h₂ _).symm (congrFun h₂ _).symm)
  · exact Subtype.ext (Prod.ext (congrFun h₃ _).symm (congrFun h₃ _).symm)
  · exact Subtype.ext (Prod.ext (congrFun h₄ _).symm (congrFun h₄ _).symm)
  · rcases f with f | f
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrFun h₁ _).symm
        (Prod.ext (congrFun h₁ _).symm (congrFun h₁ _).symm)))
    · exact congrArg Sum.inr (congrFun g₁ f).symm
  · rcases f with f | f
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrFun h₂ _).symm
        (Prod.ext (congrFun h₂ _).symm (congrFun h₂ _).symm)))
    · exact congrArg Sum.inr (congrFun g₂ f).symm
  · rcases f with f | f
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrFun h₃ _).symm
        (Prod.ext (congrFun h₃ _).symm (congrFun h₃ _).symm)))
    · exact congrArg Sum.inr (congrFun g₃ f).symm
  · rcases f with f | f
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext (congrFun h₄ _).symm
        (Prod.ext (congrFun h₄ _).symm (congrFun h₄ _).symm)))
    · exact congrArg Sum.inr (congrFun g₄ f).symm

end ShortProofs.TuraevViro
