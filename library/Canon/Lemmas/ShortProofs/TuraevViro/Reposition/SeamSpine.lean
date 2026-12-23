/-
The spine of a seamed surface read on its parts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PartTurns

/-!
# The spine of a seamed surface

The spine of a surface seamed from three parts along two upright edges consists of chosen darts
of the parts and the upright edges.  As the vertices of the parts are apart, the darts of a part
in it are those chosen there.

## Main results

* `seam_spine`: **the spine read on the three parts.**
-/

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex Function

variable {n n₀ n₁ n₂ : ℕ} {ι ι₀ ι₁ ι₂ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂} {S : _root_.TuraevViro.DiscClosure K P v}
  {S₀ : _root_.TuraevViro.DiscClosure K₀ P₀ v₀} {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁}
  {S₂ : _root_.TuraevViro.DiscClosure K₂ P₂ v₂} {i₀ : Fin n₀ → Fin n} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} (f₀ : IsTurnPart S S₀ i₀) (f₁ : IsTurnPart S S₁ i₁)
  (f₂ : IsTurnPart S S₂ i₂)

/-- **The spine read on the parts.**  Its darts in a part are those chosen there, all others are
the upright edges, and these are in it. -/
theorem seam_spine (hd₀₁ : ∀ x y, i₀ x ≠ i₁ y) (hd₀₂ : ∀ x y, i₀ x ≠ i₂ y)
    (hd₁₂ : ∀ x y, i₁ x ≠ i₂ y) {Q₀ : K₀.Dart → Prop} {Q₁ : K₁.Dart → Prop} {Q₂ : K₂.Dart → Prop}
    {Γ : Set K.OrdEdge} {u₁ u₂ : K.Dart} (hu₁ : u₁.1.1 ∈ Set.range i₀ ∧ u₁.1.2 ∈ Set.range i₁)
    (hu₂ : u₂.1.1 ∈ Set.range i₀ ∧ u₂.1.2 ∈ Set.range i₂)
    (hΓ : ∀ x : K.Dart, S.toMap.edge x ∈ Γ ↔ (∃ z, Q₀ z ∧ f₀.dart z = x) ∨
      (∃ z, Q₁ z ∧ f₁.dart z = x) ∨ (∃ z, Q₂ z ∧ f₂.dart z = x) ∨
      x ∈ [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂]) :
    (∀ z, S.toMap.edge (f₀.dart z) ∈ Γ ↔ Q₀ z) ∧ (∀ z, S.toMap.edge (f₁.dart z) ∈ Γ ↔ Q₁ z) ∧
      (∀ z, S.toMap.edge (f₂.dart z) ∈ Γ ↔ Q₂ z) ∧
      (∀ d, S.toMap.edge d ∈ Γ → (d ∈ Set.range f₀.dart ∨ d ∈ Set.range f₁.dart ∨
        d ∈ Set.range f₂.dart) ∨ d ∈ [u₁, S.toMap.flip u₁, u₂, S.toMap.flip u₂]) ∧
      S.toMap.edge u₁ ∈ Γ ∧ S.toMap.edge u₂ ∈ Γ := by
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := hu₁
  obtain ⟨⟨a₂, ha₂⟩, b₂, hb₂⟩ := hu₂
  have hflip : ∀ d : K.Dart, (S.toMap.flip d).1 = (d.1.2, d.1.1) := fun d => rfl
  refine ⟨fun z => ⟨fun hz => ?_, fun hz => (hΓ _).2 (Or.inl ⟨z, hz, rfl⟩)⟩,
    fun z => ⟨fun hz => ?_, fun hz => (hΓ _).2 (Or.inr (Or.inl ⟨z, hz, rfl⟩))⟩,
    fun z => ⟨fun hz => ?_, fun hz => (hΓ _).2 (Or.inr (Or.inr (Or.inl ⟨z, hz, rfl⟩)))⟩,
    fun d hd => ?_, (hΓ _).2 (by simp), (hΓ _).2 (by simp)⟩
  · rcases (hΓ _).1 hz with ⟨z', hz', e⟩ | ⟨z', -, e⟩ | ⟨z', -, e⟩ | e
    · exact f₀.dart_injective e ▸ hz'
    · exact absurd (congrArg (fun d : K.Dart => d.1.1) e).symm (hd₀₁ _ _)
    · exact absurd (congrArg (fun d : K.Dart => d.1.1) e).symm (hd₀₂ _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e <;>
        simp only [Subtype.ext_iff, hflip, IsTurnPart.dart_val, Prod.ext_iff, ← hb₁, ← hb₂] at e
      exacts [absurd e.2 (hd₀₁ _ _), absurd e.1 (hd₀₁ _ _), absurd e.2 (hd₀₂ _ _),
        absurd e.1 (hd₀₂ _ _)]
  · rcases (hΓ _).1 hz with ⟨z', -, e⟩ | ⟨z', hz', e⟩ | ⟨z', -, e⟩ | e
    · exact absurd (congrArg (fun d : K.Dart => d.1.1) e) (hd₀₁ _ _)
    · exact f₁.dart_injective e ▸ hz'
    · exact absurd (congrArg (fun d : K.Dart => d.1.1) e).symm (hd₁₂ _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e <;>
        simp only [Subtype.ext_iff, hflip, IsTurnPart.dart_val, Prod.ext_iff, ← ha₁, ← ha₂] at e
      exacts [absurd e.1.symm (hd₀₁ _ _), absurd e.2.symm (hd₀₁ _ _), absurd e.1.symm (hd₀₁ _ _),
        absurd e.2.symm (hd₀₁ _ _)]
  · rcases (hΓ _).1 hz with ⟨z', -, e⟩ | ⟨z', -, e⟩ | ⟨z', hz', e⟩ | e
    · exact absurd (congrArg (fun d : K.Dart => d.1.1) e) (hd₀₂ _ _)
    · exact absurd (congrArg (fun d : K.Dart => d.1.1) e) (hd₁₂ _ _)
    · exact f₂.dart_injective e ▸ hz'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e <;>
        simp only [Subtype.ext_iff, hflip, IsTurnPart.dart_val, Prod.ext_iff, ← ha₁, ← ha₂] at e
      exacts [absurd e.1.symm (hd₀₂ _ _), absurd e.2.symm (hd₀₂ _ _), absurd e.1.symm (hd₀₂ _ _),
        absurd e.2.symm (hd₀₂ _ _)]
  · rcases (hΓ _).1 hd with ⟨z, -, e⟩ | ⟨z, -, e⟩ | ⟨z, -, e⟩ | e
    exacts [.inl (.inl ⟨z, e⟩), .inl (.inr (.inl ⟨z, e⟩)), .inl (.inr (.inr ⟨z, e⟩)), .inr e]

end ShortProofs.TuraevViroExtended
