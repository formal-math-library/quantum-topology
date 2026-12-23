import Canon.Lemmas.InfinityCat.HomotopyIndex

/-!
# Functors that keep strongly cocartesian arrows out of one object

A functor over a base keeps the strongly cocartesian arrows out of an object over an arrow of the
base together with those over composites, and out of a retract together with the object.

## Main definitions and results

* `SatakeTheory.HasLifts`: strongly cocartesian lifts exist.
* `SatakeTheory.KeepsAt`: the strongly cocartesian arrows over an arrow out of an object are kept.
* `SatakeTheory.KeepsAt.comp`, `SatakeTheory.KeepsAt.of_comp`: composites.
* `SatakeTheory.KeepsAt.of_retract`: retracts.
* `SatakeTheory.KeepsAt.of_detects`: arrows to an object of the base on which some arrows out of it
  detect isomorphisms.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor InfinityCat

namespace SatakeTheory

variable {𝒳 : Type u₁} {𝒴 : Type u₂} {𝒮 : Type u₃} [Category.{v₁} 𝒳] [Category.{v₂} 𝒴]
  [Category.{v₃} 𝒮] (P : 𝒳 ⥤ 𝒮) (Q : 𝒴 ⥤ 𝒮) (Φ : 𝒳 ⥤ 𝒴)

/-- Every arrow of the base out of the image of an object has a strongly cocartesian lift. -/
def HasLifts : Prop :=
  ∀ ⦃R S : 𝒮⦄ (f : R ⟶ S) ⦃x : 𝒳⦄, P.obj x = R → ∃ (y : 𝒳) (φ : x ⟶ y),
    P.IsStronglyCocartesian f φ

/-- A functor keeps the strongly cocartesian arrows over an arrow of the base out of an object. -/
def KeepsAt {R S : 𝒮} (f : R ⟶ S) (x : 𝒳) : Prop :=
  ∀ ⦃y : 𝒳⦄ (φ : x ⟶ y), P.IsStronglyCocartesian f φ → Q.IsStronglyCocartesian f (Φ.map φ)

/-- Some arrows out of an object of the base detect isomorphisms: an arrow over its identity is
invertible if its composites with strongly cocartesian arrows over each of them are strongly
cocartesian. -/
def Detects {S : 𝒮} {ι : Type*} {W : ι → 𝒮} (i : ∀ j, S ⟶ W j) : Prop :=
  ∀ ⦃a b : 𝒴⦄ (d : a ⟶ b) [Q.IsHomLift (𝟙 S) d], (∀ j, ∃ (c : 𝒴) (β : b ⟶ c),
    Q.IsStronglyCocartesian (i j) β ∧ Q.IsStronglyCocartesian (i j) (d ≫ β)) → IsIso d

variable {P Q Φ} {R S T : 𝒮} {f : R ⟶ S} {g : S ⟶ T} {x y : 𝒳}

/-- An object whose arrows over two successive arrows are kept. -/
theorem KeepsAt.comp (φ : x ⟶ y) [P.IsStronglyCocartesian f φ] (hf : KeepsAt P Q Φ f x)
    (hg : KeepsAt P Q Φ g y) : KeepsAt P Q Φ (f ≫ g) x := by
  intro z ψ hψ
  let χ := IsStronglyCocartesian.map P f φ (g := g) rfl ψ
  have h : φ ≫ χ = ψ := IsStronglyCocartesian.fac P f φ rfl ψ
  have hψ' : P.IsStronglyCocartesian (f ≫ g) (φ ≫ χ) := h ▸ hψ
  have := hf φ inferInstance
  have := hg χ (IsStronglyCocartesian.of_comp (p := P) (f := f) (φ := φ))
  rw [← h, Φ.map_comp]
  infer_instance

/-- The later of two successive arrows. -/
theorem KeepsAt.of_comp (hΦ : Φ ⋙ Q = P) (φ : x ⟶ y) [P.IsStronglyCocartesian f φ]
    (hf : KeepsAt P Q Φ f x) (hfg : KeepsAt P Q Φ (f ≫ g) x) : KeepsAt P Q Φ g y := by
  subst hΦ
  intro z χ hχ
  have := hf φ inferInstance
  have h := hfg (φ ≫ χ) inferInstance
  rw [Φ.map_comp] at h
  have := isHomLift_map_of_comp Φ Q g χ
  exact IsStronglyCocartesian.of_comp (p := Q) (f := f) (φ := Φ.map φ)

/-- An object with a retraction from one whose arrows are kept. -/
theorem KeepsAt.of_retract (hΦ : Φ ⋙ Q = P) (hP : HasLifts P) (i : y ⟶ x) (r : x ⟶ y)
    [P.IsHomLift (𝟙 R) i] [P.IsHomLift (𝟙 R) r] (h : i ≫ r = 𝟙 y) (hf : KeepsAt P Q Φ f x) :
    KeepsAt P Q Φ f y := by
  subst hΦ
  intro y' φ' hφ'
  obtain ⟨x', φ, hφ⟩ := hP f (IsHomLift.domain_eq (Φ ⋙ Q) (𝟙 R) r)
  have := hf φ hφ
  let i' := IsStronglyCocartesian.map (Φ ⋙ Q) f φ' (g := 𝟙 S) (f' := 𝟙 R ≫ f) (by simp) (i ≫ φ)
  let r' := IsStronglyCocartesian.map (Φ ⋙ Q) f φ (g := 𝟙 S) (f' := 𝟙 R ≫ f) (by simp) (r ≫ φ')
  have hi : φ' ≫ i' = i ≫ φ := IsStronglyCocartesian.fac _ _ _ _ _
  have hr : φ ≫ r' = r ≫ φ' := IsStronglyCocartesian.fac _ _ _ _ _
  have h' : i' ≫ r' = 𝟙 y' := by
    have : (Φ ⋙ Q).IsHomLift (𝟙 S) (i' ≫ r') := Category.comp_id (𝟙 S) ▸ inferInstance
    have := IsHomLift.id (IsHomLift.codomain_eq (Φ ⋙ Q) f φ')
    refine IsStronglyCocartesian.ext (Φ ⋙ Q) f φ' (𝟙 S) ?_
    rw [← Category.assoc, hi, Category.assoc, hr, ← Category.assoc, h]
    simp
  have := isHomLift_map_of_comp Φ Q f φ'
  have := isHomLift_map_of_comp Φ Q (𝟙 R) r
  have := isHomLift_map_of_comp Φ Q (𝟙 S) i'
  have := isHomLift_map_of_comp Φ Q (𝟙 S) r'
  refine { universal_property' := fun {c} g τ hτ => ?_ }
  have hτ' : Q.IsHomLift (f ≫ g) (Φ.map r ≫ τ) := by
    simpa using (inferInstance : Q.IsHomLift (𝟙 R ≫ f ≫ g) (Φ.map r ≫ τ))
  let χ := IsStronglyCocartesian.map Q f (Φ.map φ) (g := g) rfl (Φ.map r ≫ τ)
  have hχ : Φ.map φ ≫ χ = Φ.map r ≫ τ := IsStronglyCocartesian.fac _ _ _ _ _
  refine ⟨Φ.map i' ≫ χ, ⟨?_, ?_⟩, fun χ' ⟨hχ'g, hχ'⟩ => ?_⟩
  · simpa using (inferInstance : Q.IsHomLift (𝟙 S ≫ g) (Φ.map i' ≫ χ))
  · rw [← Category.assoc, ← Φ.map_comp, hi, Φ.map_comp, Category.assoc, hχ, ← Category.assoc,
      ← Φ.map_comp, h, Φ.map_id, Category.id_comp]
  · have hg' : Q.IsHomLift g (Φ.map r' ≫ χ') := by
      simpa using (inferInstance : Q.IsHomLift (𝟙 S ≫ g) (Φ.map r' ≫ χ'))
    have key : Φ.map r' ≫ χ' = χ := by
      refine IsStronglyCocartesian.ext Q f (Φ.map φ) g ?_
      rw [hχ, ← Category.assoc, ← Φ.map_comp, hr, Φ.map_comp, Category.assoc, hχ']
    rw [← key, ← Category.assoc, ← Φ.map_comp, h', Φ.map_id, Category.id_comp]

/-- An object whose arrows are kept over composites with arrows that detect isomorphisms. -/
theorem KeepsAt.of_detects (hΦ : Φ ⋙ Q = P) (hP : HasLifts P) (hQ : HasLifts Q) {ι : Type*}
    {W : ι → 𝒮} {i : ∀ j, S ⟶ W j} (hi : Detects Q i)
    (hif : ∀ j, KeepsAt P Q Φ (f ≫ i j) x)
    (hfi : ∀ j y (φ : x ⟶ y), P.IsStronglyCocartesian f φ → KeepsAt P Q Φ (i j) y) :
    KeepsAt P Q Φ f x := by
  subst hΦ
  intro y φ hφ
  have hφ' := isHomLift_map_of_comp Φ Q f φ
  obtain ⟨w, ψ, hψ⟩ := hQ f (IsHomLift.domain_eq Q f (Φ.map φ))
  let d := IsStronglyCocartesian.map Q f ψ (g := 𝟙 S) (Category.comp_id f).symm (Φ.map φ)
  have hd : ψ ≫ d = Φ.map φ := IsStronglyCocartesian.fac _ _ _ _ _
  have : IsIso d := hi d fun j => by
    obtain ⟨z, β, hβ⟩ := hP (i j) (IsHomLift.codomain_eq (Φ ⋙ Q) f φ)
    have h₁ := hfi j y φ hφ β hβ
    have h₂ := hif j (φ ≫ β) inferInstance
    refine ⟨_, Φ.map β, h₁, ?_⟩
    have : Q.IsHomLift (i j) (d ≫ Φ.map β) := by
      simpa using (inferInstance : Q.IsHomLift (𝟙 _ ≫ i j) (d ≫ Φ.map β))
    rw [Φ.map_comp, ← hd, Category.assoc] at h₂
    exact IsStronglyCocartesian.of_comp (p := Q) (f := f) (φ := ψ)
  rw [← hd]
  simpa using (inferInstance : Q.IsStronglyCocartesian (f ≫ 𝟙 S) (ψ ≫ d))

end SatakeTheory
