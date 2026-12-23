/-
The other grouping of a union of three surfaces closed by discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Regroup
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Split

/-!
# The other grouping exists

When the first summand of a disjoint union is a disjoint union itself, its second part and the
second summand make up a part of the whole.

## Main results

* `ShortProofs.TuraevViro.IsPart.of_comp`: a part inside a part.
* `ShortProofs.TuraevViro.IsDisjointUnion.exists_regroup`: **the second grouping.**
-/

noncomputable section

namespace ShortProofs.TuraevViro

open PreAbstractSimplicialComplex Function
open _root_.TuraevViro

variable {n n₁ n₂ n₃ n₄ : ℕ} {ι ι₁ ι₂ ι₃ ι₄ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {P₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {K₄ : PreAbstractSimplicialComplex (Fin n₄)} {P₄ : Set (Fin 3 → Fin n₄)} {v₄ : ι₄ → Fin n₄}
  {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
  {S₃ : DiscClosure K₃ P₃ v₃} {S₄ : DiscClosure K₄ P₄ v₄}

/-- A part that lies in another part is a part of it. -/
theorem IsPart.of_comp {φ : Fin n₄ → Fin n} {ψ : ι₄ → ι} {i : Fin n₁ → Fin n₄} {j : ι₁ → ι₄}
    (h : IsPart S S₁ (φ ∘ i) (ψ ∘ j)) (h₄ : IsPart S S₄ φ ψ)
    (hmem : ∀ s : Finset (Fin n₄), s.image φ ∈ K.faces → s ∈ K₄.faces) :
    IsPart S₄ S₁ i j := by
  have hi : StrictMono i := fun a b hab => h₄.strictMono.lt_iff_lt.1 (h.strictMono hab)
  have him : ∀ s ∈ K₁.faces, s.image i ∈ K₄.faces := fun s hs =>
    hmem _ (by rw [Finset.image_image]; exact h.image_mem s hs)
  refine ⟨hi, him, fun t => ?_, fun d d' hd => ?_, fun a => ?_⟩
  · exact (h₄.orientation (RelativeComplex.mapTriangle i hi him t)).symm.trans (h.orientation t)
  · have he : (h₄.mapDart d').1 = (φ (i d.1.1), φ (i d.1.2)) :=
      congrArg (Prod.map φ φ) hd
    exact h₄.strictMono.injective.prodMap h₄.strictMono.injective
      ((h₄.rot d' (h₄.mapDart d') rfl).symm.trans (h.rot d (h₄.mapDart d') he))
  · exact h₄.strictMono.injective.prodMap h₄.strictMono.injective
      ((h₄.discBase (j a)).symm.trans (h.discBase a))

/-- **The second grouping of a union of three.** -/
theorem IsDisjointUnion.exists_regroup {a₁ : Fin n₁ → Fin n₄} {a₂ : Fin n₂ → Fin n₄}
    {p₁ : ι₁ → ι₄} {p₂ : ι₂ → ι₄} {c₄ : Fin n₄ → Fin n} {c₃ : Fin n₃ → Fin n} {t₄ : ι₄ → ι}
    {s₃ : ι₃ → ι} (hc : IsDisjointUnion S S₄ S₃ c₄ c₃ t₄ s₃)
    (ha : IsDisjointUnion S₄ S₁ S₂ a₁ a₂ p₁ p₂) :
    ∃ (n₅ : ℕ) (K₅ : PreAbstractSimplicialComplex (Fin n₅)) (P₅ : Set (Fin 3 → Fin n₅))
      (v₅ : ι₂ ⊕ ι₃ → Fin n₅) (S₅ : DiscClosure K₅ P₅ v₅) (b₂ : Fin n₂ → Fin n₅)
      (b₃ : Fin n₃ → Fin n₅) (d₅ : Fin n₅ → Fin n),
      IsDisjointUnion S₅ S₂ S₃ b₂ b₃ Sum.inl Sum.inr ∧
        IsDisjointUnion S S₁ S₅ (c₄ ∘ a₁) d₅ (t₄ ∘ p₁) (Sum.elim (t₄ ∘ p₂) s₃) ∧
        d₅ ∘ b₂ = c₄ ∘ a₂ ∧ d₅ ∘ b₃ = c₃ := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter fun x => x ∉ Set.range (c₄ ∘ a₁)
  let d₅ : Fin U.card → Fin n := U.orderEmbOfFin rfl
  have hd : ∀ x, x ∈ Set.range d₅ ↔ x ∉ Set.range (c₄ ∘ a₁) := fun x => by
    rw [show Set.range d₅ = ↑U from U.range_orderEmbOfFin rfl]
    simp [U]
  have hm₂ : ∀ z, c₄ (a₂ z) ∉ Set.range (c₄ ∘ a₁) := fun z ⟨y, hy⟩ =>
    ha.disjoint y z (hc.left.strictMono.injective hy)
  have hm₃ : ∀ z, c₃ z ∉ Set.range (c₄ ∘ a₁) := fun z ⟨y, hy⟩ => hc.disjoint (a₁ y) z hy
  have hp₁ := hc.left.comp ha.left
  have hclosed : ∀ s ∈ K.faces, ∀ x ∈ s, x ∈ Set.range d₅ → ∀ y ∈ s, y ∈ Set.range d₅ := by
    intro s hs x hx hxr y hy
    rw [hd] at hxr ⊢
    rcases hc.cover s hs with ⟨t, ht, rfl⟩ | ⟨t, -, rfl⟩
    · rcases ha.cover t ht with ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
      · rw [Finset.image_image] at hx
        obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hx
        exact absurd ⟨z, hz⟩ hxr
      · rw [Finset.image_image] at hy
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
        exact hm₂ z
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
      exact hm₃ z
  have hmark₄ : ∀ a, v (t₄ a) = c₄ (v₄ a) := fun a =>
    (S.vert_discBase _).symm.trans ((congrArg Prod.fst (hc.left.discBase a)).trans
      (congrArg c₄ (S₄.vert_discBase a)))
  have hmark₁ : ∀ a, v (t₄ (p₁ a)) = c₄ (a₁ (v₁ a)) := fun a =>
    (hmark₄ _).trans (congrArg c₄ ((S₄.vert_discBase _).symm.trans
      ((congrArg Prod.fst (ha.left.discBase a)).trans (congrArg a₁ (S₁.vert_discBase a)))))
  have hmark₅ : ∀ a, v (Sum.elim (t₄ ∘ p₂) s₃ a) ∉ Set.range (c₄ ∘ a₁) := by
    rintro (a | a)
    · rw [Sum.elim_inl, Function.comp_apply, hmark₄, ← S₄.vert_discBase,
        congrArg Prod.fst (ha.right.discBase a)]
      exact hm₂ _
    · rw [Sum.elim_inr, ← S.vert_discBase, congrArg Prod.fst (hc.right.discBase a)]
      exact hm₃ _
  choose v₅ hv₅ using fun a => (hd _).2 (hmark₅ a)
  have hinj : Injective (Sum.elim (t₄ ∘ p₂) s₃) := by
    rintro (a | a) (b | b) e
    · exact congrArg _ (Sum.inr_injective (ha.discs.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b)
        (Sum.inl_injective (hc.discs.1 (a₁ := Sum.inl (p₂ a)) (a₂ := Sum.inl (p₂ b)) e))))
    · exact absurd (hc.discs.1 (a₁ := Sum.inl (p₂ a)) (a₂ := Sum.inr b) e) Sum.inl_ne_inr
    · exact absurd (hc.discs.1 (a₁ := Sum.inr a) (a₂ := Sum.inl (p₂ b)) e) Sum.inr_ne_inl
    · exact congrArg _ (Sum.inr_injective
        (hc.discs.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) e))
  have hrange : ∀ a, a ∈ Set.range (Sum.elim (t₄ ∘ p₂) s₃) ↔ v a ∈ Set.range d₅ := by
    refine fun a => ⟨fun ⟨b, hb⟩ => hb ▸ (hd _).2 (hmark₅ b), fun h => ?_⟩
    obtain ⟨b | b, rfl⟩ := hc.discs.2 a
    · obtain ⟨b | b, rfl⟩ := ha.discs.2 b
      · exact absurd ⟨v₁ b, (hmark₁ b).symm⟩ ((hd _).1 h)
      · exact ⟨Sum.inl b, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩
  obtain ⟨S₅, h₅⟩ := exists_isPart S (U.orderEmbOfFin rfl).strictMono hclosed hinj hrange
    (v₁ := v₅) hv₅
  choose b₂ hb₂ using fun z => (hd _).2 (hm₂ z)
  choose b₃ hb₃ using fun z => (hd _).2 (hm₃ z)
  have hp₂ : IsPart S₅ S₂ b₂ Sum.inl := IsPart.of_comp
    (by rw [show d₅ ∘ b₂ = c₄ ∘ a₂ from funext hb₂]; exact hc.left.comp ha.right) h₅
    fun _ hs => hs
  have hp₃ : IsPart S₅ S₃ b₃ Sum.inr := IsPart.of_comp
    (by rw [show d₅ ∘ b₃ = c₃ from funext hb₃]; exact hc.right) h₅ fun _ hs => hs
  refine ⟨U.card, _, _, v₅, S₅, b₂, b₃, d₅, ⟨hp₂, hp₃, fun x y e => ?_, fun s hs => ?_, ?_⟩,
    ⟨hp₁, h₅, fun x y e => ?_, fun s hs => ?_, ?_⟩, funext hb₂, funext hb₃⟩
  · exact hc.disjoint (a₂ x) y ((hb₂ x).symm.trans ((congrArg d₅ e).trans (hb₃ y)))
  · have hd₅ : Injective d₅ := (U.orderEmbOfFin rfl).injective
    rcases hc.cover _ hs with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · rcases ha.cover t ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · obtain ⟨x, hx⟩ := (K₁.isRelLowerSet_faces hu).1
        obtain ⟨y, -, hy⟩ := Finset.mem_image.1
          (he ▸ Finset.mem_image_of_mem c₄ (Finset.mem_image_of_mem a₁ hx))
        exact absurd ⟨x, hy.symm⟩ ((hd _).1 ⟨y, rfl⟩)
      · refine Or.inl ⟨u, hu, Finset.image_injective hd₅ ?_⟩
        rw [Finset.image_image, show d₅ ∘ b₂ = c₄ ∘ a₂ from funext hb₂, ← Finset.image_image]
        exact he
    · refine Or.inr ⟨t, ht, Finset.image_injective hd₅ ?_⟩
      rw [Finset.image_image, show d₅ ∘ b₃ = c₃ from funext hb₃]
      exact he
  · exact ⟨Sum.inl_injective.sumElim Sum.inr_injective fun _ _ => Sum.inl_ne_inr,
      fun x => ⟨x, by rcases x with x | x <;> rfl⟩⟩
  · exact (hd _).1 ⟨y, rfl⟩ ⟨x, e⟩
  · rcases hc.cover s hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rcases ha.cover t ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨u, hu, by rw [Finset.image_image]⟩
      · refine Or.inr ⟨u.image b₂, hp₂.image_mem u hu, ?_⟩
        rw [Finset.image_image, show d₅ ∘ b₂ = c₄ ∘ a₂ from funext hb₂, Finset.image_image]
    · refine Or.inr ⟨t.image b₃, hp₃.image_mem t ht, ?_⟩
      rw [Finset.image_image, show d₅ ∘ b₃ = c₃ from funext hb₃]
  · refine ⟨Injective.sumElim (fun a b e => ?_) hinj fun a b e => ?_,
      fun z => ?_⟩
    · exact Sum.inl_injective (ha.discs.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b)
        (Sum.inl_injective (hc.discs.1 (a₁ := Sum.inl (p₁ a)) (a₂ := Sum.inl (p₁ b)) e)))
    · exact hmark₅ b ⟨v₁ a, (hmark₁ a).symm.trans (congrArg v e)⟩
    · obtain ⟨z | z, rfl⟩ := hc.discs.2 z
      · obtain ⟨z | z, rfl⟩ := ha.discs.2 z
        exacts [⟨Sum.inl z, rfl⟩, ⟨Sum.inr (Sum.inl z), rfl⟩]
      · exact ⟨Sum.inr (Sum.inr z), rfl⟩

end ShortProofs.TuraevViro

end
