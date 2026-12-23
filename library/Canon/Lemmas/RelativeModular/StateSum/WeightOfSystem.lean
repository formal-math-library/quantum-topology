/-
The weights of a state sum on the representatives of one system.
-/
import Canon.Lemmas.RelativeModular.StateSum.Multiplicity

/-!
# Weights on one system of representatives

A state sum weight is a function on all generic simple objects, with a multiplicative law for every
system of representatives. The source fixes one system and has a function on its members. That is
the same: such a function extends to a weight in one and only one way.

## Main results

* `RelativeModular.RepresentativeSystem.isStateSumWeight_iff`: the laws of one system are enough.
* `RelativeModular.RepresentativeSystem.exists_isStateSumWeight`: the extension.
-/

open CategoryTheory MonoidalCategory

universe w₁ w v u

namespace RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}

/-- The sum over the members of a generic degree of a function invariant under isomorphism is the
same for any two systems. -/
theorem RepresentativeSystem.sum_eq_sum (A A' : RepresentativeSystem k 𝒞 X) {g : G} (hg : g ∉ X)
    {f : C → k} (hf : ∀ V W : C, IsGenericSimple k 𝒞 X V → (V ≅ W) → f V = f W) :
    ∑ V ∈ (A.finite g hg).toFinset, f V = ∑ V ∈ (A'.finite g hg).toFinset, f V := by
  have h (B B' : RepresentativeSystem k 𝒞 X) (V : C) (hV : V ∈ (B.finite g hg).toFinset) :
      ∃ W ∈ (B'.finite g hg).toFinset, Nonempty (V ≅ W) := by
    have hV := B.mem g V (by simpa using hV)
    obtain ⟨W, hW, e⟩ := B'.exists_iso g hg V hV.1 hV.2
    exact ⟨W, by simpa using hW, e⟩
  choose r hr e using h
  refine Finset.sum_bij (r A A') (hr A A') (fun V hV W hW hVW => ?_) (fun W hW => ?_) fun V hV => ?_
  · exact A.eq_of_iso g V (by simpa using hV) W (by simpa using hW)
      ((e A A' V hV).some ≪≫ eqToIso hVW ≪≫ (e A A' W hW).some.symm)
  · have hV := hr A' A W hW
    exact ⟨r A' A W hW, hV, A'.eq_of_iso g _ (by simpa using hr A A' _ hV) W (by simpa using hW)
      ((e A A' _ hV).some.symm ≪≫ (e A' A W hW).some.symm)⟩
  · have hm := A.mem g V (by simpa using hV)
    exact hf _ _ ⟨hm.2, g, hg, hm.1⟩ (e A A' V hV).some

/-- **One system is enough.** A function on the generic simple objects that is invariant under
isomorphism is a state sum weight as soon as it has the two laws of the source on the members of one
system of representatives. -/
theorem RepresentativeSystem.isStateSumWeight_iff (A : RepresentativeSystem k 𝒞 X) {b : C → k}
    (hb : ∀ V W : C, IsGenericSimple k 𝒞 X V → (V ≅ W) → b V = b W) :
    IsStateSumWeight k 𝒞 X b ↔
      (∀ g, g ∉ X → ∀ V ∈ A.reps g, ∀ W ∈ A.reps (-g), Nonempty ((Vᘁ : C) ≅ W) → b W = b V) ∧
      ∀ (g g₁ g₂ : G) (h₁ : g₁ ∉ X) (h₂ : g₂ ∉ X), g ∉ X → g + g₁ + g₂ = 0 → ∀ V ∈ A.reps g,
        b V = ∑ V₁ ∈ (A.finite g₁ h₁).toFinset, ∑ V₂ ∈ (A.finite g₂ h₂).toFinset,
          b V₁ * b V₂ * (Module.finrank k (𝟙_ C ⟶ V ⊗ V₁ ⊗ V₂) : k) := by
  obtain ⟨d, hA⟩ := A.exists_isRelativeSpherical
  have hX (g : G) (hg : g ∉ X) : -g ∉ X := fun h => hg (hA.small.1.subset (Set.mem_neg.2 h))
  have hm {B : RepresentativeSystem k 𝒞 X} {g : G} (hg : g ∉ X) {V : C} (hV : V ∈ B.reps g) :
      IsGenericSimple k 𝒞 X V := ⟨(B.mem g V hV).2, g, hg, (B.mem g V hV).1⟩
  refine ⟨fun h => ⟨fun g hg V hV W hW ⟨e⟩ => ?_,
    fun g g₁ g₂ h₁ h₂ hg h0 V hV => (isStateSumWeight_iff_multiplicity.1 h).2.2 A g g₁ g₂ h₁ h₂ hg
      h0 V hV⟩, fun ⟨hd, hf⟩ => isStateSumWeight_iff_multiplicity.2 ⟨hb, fun V hV => ?_, ?_⟩⟩
  · rw [hb W _ (hm (hX g hg) hW) e.symm, h.rightDual V (hm hg hV)]
  · obtain ⟨hs, g, hg, hVg⟩ := hV
    obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_iso g hg V hVg hs
    obtain ⟨W', hW', ⟨e'⟩⟩ := A.exists_dual g W hW
    let p : ExactPairing V (Wᘁ : C) := exactPairingCongrLeft e
    let e'' : (Vᘁ : C) ≅ (Wᘁ : C) := rightDualIso inferInstance p
    rw [hb V W ⟨hs, g, hg, hVg⟩ e, ← hd g hg W hW W' hW' ⟨e'⟩]
    exact (hb W' _ (hm (hX g hg) hW') (e'' ≪≫ e').symm).symm
  · intro A' g g₁ g₂ h₁ h₂ hg h0 V hV
    obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_iso g hg V (A'.mem g V hV).1 (A'.mem g V hV).2
    rw [hb V W (hm hg hV) e, hf g g₁ g₂ h₁ h₂ hg h0 W hW]
    have hc {V₁ W₁ V₂ W₂ : C} (e₁ : V₁ ≅ W₁) (e₂ : V₂ ≅ W₂) :
        Module.finrank k (𝟙_ C ⟶ V ⊗ V₁ ⊗ V₂) = Module.finrank k (𝟙_ C ⟶ W ⊗ W₁ ⊗ W₂) :=
      (Linear.homCongr k (Iso.refl _) (e ⊗ᵢ e₁ ⊗ᵢ e₂)).finrank_eq
    rw [A.sum_eq_sum A' h₁ fun V₁ W₁ hV₁ e₁ => Finset.sum_congr rfl fun V₂ _ => ?_]
    · refine Finset.sum_congr rfl fun V₁ hV₁ => ?_
      rw [A.sum_eq_sum A' h₂ fun V₂ W₂ hV₂ e₂ => ?_]
      · exact Finset.sum_congr rfl fun V₂ _ => by rw [hc (Iso.refl V₁) (Iso.refl V₂)]
      · rw [hb V₂ W₂ hV₂ e₂, ← hc (Iso.refl V₁) (Iso.refl V₂), hc (Iso.refl V₁) e₂]
    · rw [hb V₁ W₁ hV₁ e₁, ← hc (Iso.refl V₁) (Iso.refl V₂), hc e₁ (Iso.refl V₂)]

open Classical in
/-- **The extension.** A function on the generic members of one system with the two laws of the
source is the restriction of a state sum weight, and of only one: any two such weights have the same
value on every generic simple object. -/
theorem RepresentativeSystem.exists_isStateSumWeight (A : RepresentativeSystem k 𝒞 X) {b₀ : C → k}
    (hd : ∀ g, g ∉ X → ∀ V ∈ A.reps g, ∀ W ∈ A.reps (-g), Nonempty ((Vᘁ : C) ≅ W) → b₀ W = b₀ V)
    (hf : ∀ (g g₁ g₂ : G) (h₁ : g₁ ∉ X) (h₂ : g₂ ∉ X), g ∉ X → g + g₁ + g₂ = 0 → ∀ V ∈ A.reps g,
      b₀ V = ∑ V₁ ∈ (A.finite g₁ h₁).toFinset, ∑ V₂ ∈ (A.finite g₂ h₂).toFinset,
        b₀ V₁ * b₀ V₂ * (Module.finrank k (𝟙_ C ⟶ V ⊗ V₁ ⊗ V₂) : k)) :
    (∃ b : C → k, IsStateSumWeight k 𝒞 X b ∧ ∀ g, g ∉ X → ∀ V ∈ A.reps g, b V = b₀ V) ∧
    ∀ b b' : C → k, IsStateSumWeight k 𝒞 X b → IsStateSumWeight k 𝒞 X b' →
      (∀ g, g ∉ X → ∀ V ∈ A.reps g, b V = b₀ V) → (∀ g, g ∉ X → ∀ V ∈ A.reps g, b' V = b₀ V) →
      ∀ V : C, IsGenericSimple k 𝒞 X V → b V = b' V := by
  have key {g g' : G} {V W : C} (hV : V ∈ A.reps g) (hW : W ∈ A.reps g') (e : V ≅ W) : V = W :=
    congrArg (fun i : Σ g, A.reps g => (i.2 : C))
      (A.index_eq_of_iso (i := ⟨g, V, hV⟩) (j := ⟨g', W, hW⟩) e)
  let P (V W : C) : Prop := (∃ g, g ∉ X ∧ W ∈ A.reps g) ∧ Nonempty (V ≅ W)
  let b (V : C) : k := if h : ∃ W, P V W then b₀ h.choose else 0
  have hi (V W : C) (_ : IsGenericSimple k 𝒞 X V) (e : V ≅ W) : b V = b W := by
    have hP : P V = P W := funext fun U => propext (and_congr_right fun _ =>
      ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩)
    simp only [b, hP]
  have hr (g : G) (hg : g ∉ X) (V : C) (hV : V ∈ A.reps g) : b V = b₀ V := by
    have h : ∃ W, P V W := ⟨V, ⟨g, hg, hV⟩, ⟨Iso.refl V⟩⟩
    obtain ⟨⟨g', -, hW⟩, ⟨e⟩⟩ := h.choose_spec
    exact (dif_pos h).trans (congrArg b₀ (key hV hW e).symm)
  have hX (g : G) (hg : g ∉ X) : -g ∉ X := by
    obtain ⟨d, hA⟩ := A.exists_isRelativeSpherical
    exact fun h => hg (hA.small.1.subset (Set.mem_neg.2 h))
  refine ⟨⟨b, (A.isStateSumWeight_iff hi).2 ⟨fun g hg V hV W hW e => ?_,
    fun g g₁ g₂ h₁ h₂ hg h0 V hV => ?_⟩, hr⟩, fun b b' hb hb' h h' V ⟨hs, g, hg, hV⟩ => ?_⟩
  · rw [hr g hg V hV, hr (-g) (hX g hg) W hW, hd g hg V hV W hW e]
  · rw [hr g hg V hV, hf g g₁ g₂ h₁ h₂ hg h0 V hV]
    refine Finset.sum_congr rfl fun V₁ hV₁ => Finset.sum_congr rfl fun V₂ hV₂ => ?_
    rw [hr g₁ h₁ V₁ (by simpa using hV₁), hr g₂ h₂ V₂ (by simpa using hV₂)]
  · obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_iso g hg V hV hs
    rw [hb.eq_of_iso V W ⟨hs, g, hg, hV⟩ e, hb'.eq_of_iso V W ⟨hs, g, hg, hV⟩ e, h g hg W hW,
      h' g hg W hW]

end RelativeModular
