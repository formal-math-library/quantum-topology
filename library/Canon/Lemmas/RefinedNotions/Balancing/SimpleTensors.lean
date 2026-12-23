import Canon.CategoryTheory.Presentable.DGCategory.Balancing
import Canon.Lemmas.RefinedNotions.Balancing.Deloop

/-!
# A universal balanced functor whose values do not determine the functors out of it

A commutative group `Γ`, as a discrete monoidal category, acts trivially on the point.  A balanced
functor from the only pair of points to a category is an object with a homomorphism from `Γ` to its
endomorphisms, so the classifying space `BΓ` is universal among them.  The only value of `pair` is
the object of `BΓ`, and functors out of `BΓ` that agree there need not be equivalent.

## Main results

* `RefinedNotions.SimpleTensors.balancing`: the balancing of `pair`.
* `RefinedNotions.SimpleTensors.isUniversal`: it is universal among balanced functors to categories.
* `RefinedNotions.SimpleTensors.not_isUniversal_trivialBalancing`: the point is not.
* `RefinedNotions.SimpleTensors.not_isUniversal_unitBalancing`: over the trivial group `BΓ` is not.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace RefinedNotions.SimpleTensors

variable {D : Type} [SmallCategory D] (Γ : Type) [CommGroup Γ]

/-- The balancing of `pair`: an element of the group moves across as itself. -/
def balancing :
    ComplementaryLemmas.Balancing (symmetry Γ) (trivialAction Γ) (trivialAction Γ) (pair Γ) where
  hom := moveAcross Γ
  invertible := AdditionalLemmas.NerveAction.componentwiseInvertible_homotopyOn _
    (asIso (automorphisms Γ)) rfl rfl
  unit c d := (isLoop_moveAcross (const (multiplication Γ).unit) (lift c d)).isComposite
    (isLoop_pair Γ _) (isLoop_pair Γ _) fun k => one_mul (M := Γ) _
  tensor {K} v w c d := by
    have H := isLoop_moveAcross (lift v w ≫ (multiplication Γ).tensor) (lift c d)
    refine ⟨_, _, _, (isLoop_pair Γ _).isComposite (isLoop_moveAcross v _)
      (isLoop_moveAcross v (lift c d)) fun k => mul_one (M := Γ) _,
      (isLoop_moveAcross v (lift c d)).isComposite (isLoop_moveAcross w _) H
        fun k => mul_comm (G := Γ) _ _,
      H.isComposite (isLoop_pair Γ _) H fun k => one_mul (M := Γ) _,
      H.isComposite (isLoop_pair Γ _) H fun k => one_mul (M := Γ) _⟩

section Universal

open ComplementaryLemmas.NerveMonoidal

variable {Γ}

/-- A balancing of a functor on the only pair is a homomorphism from the group. -/
theorem exists_functor {x : D} (γ : ComplementaryLemmas.Balancing (symmetry Γ) (trivialAction Γ)
    (trivialAction Γ) (const (nerveEquiv.symm x) : point ⊗ point ⟶ nerve D)) :
    ∃ φ : Γ → (x ⟶ x), φ 1 = 𝟙 x ∧ (∀ g h, φ (g * h) = φ g ≫ φ h) ∧
      ∀ y : (discrete Γ ⊗ point ⊗ point) _⦋0⦌,
        (γ.hom.component y).edge = ComposableArrows.mk₁ (φ y.1) := by
  have H (y : (discrete Γ ⊗ point ⊗ point) _⦋0⦌) :
      ∃ f : x ⟶ x, (γ.hom.component y).edge = ComposableArrows.mk₁ f := by
    obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (x := x) (y := x) (γ.hom.component y)
    exact ⟨f, congrArg Edge.edge hf.symm⟩
  choose ψ hψ using H
  have L (v : point ⟶ discrete Γ) : IsLoop x (fun k => ψ (v.app _ k, ⟨⟩, ⟨⟩))
      (lift v (lift (𝟙 point) (𝟙 point)) ▷ Δ[1] ≫ γ.hom.h) :=
    isLoop_homotopy (comp_const _ _) (comp_const _ _) γ.hom ψ hψ
      (lift v (lift (𝟙 point) (𝟙 point)))
  have C (f : point ⊗ Δ[1] ⟶ point ⊗ point) : IsLoop x (fun _ : point _⦋0⦌ => 𝟙 x)
      (f ≫ (const (nerveEquiv.symm x) : point ⊗ point ⟶ nerve D)) := by
    have h : f ≫ (const (nerveEquiv.symm x) : point ⊗ point ⟶ nerve D) =
      const (nerveEquiv.symm x) := comp_const _ _
    exact h ▸ isLoop_const
  refine ⟨fun g => ψ (g, ⟨⟩, ⟨⟩), ?_, fun g h => ?_, hψ⟩
  · have := (L (const (multiplication Γ).unit)).comp_eq (C _) (C _) (γ.unit (𝟙 _) (𝟙 _)) ⟨⟩
    exact (Category.comp_id _).symm.trans this
  · obtain ⟨p, q, r, h₁, h₂, h₃, h₄⟩ := γ.tensor (const (g : Γ)) (const (h : Γ)) (𝟙 _) (𝟙 _)
    have h₅ := componentAt_of_isComposite h₁ ((C _).component ⟨⟩) ((L _).component ⟨⟩)
    have h₆ := componentAt_of_isComposite h₂ h₅ ((L _).component ⟨⟩)
    have h₇ := componentAt_of_isComposite h₃ ((L _).component ⟨⟩) ((C _).component ⟨⟩)
    have h₈ := componentAt_of_isComposite h₄ h₇ ((C _).component ⟨⟩)
    have h₉ : nerve.edgeMk ((𝟙 x ≫ ψ (g, ⟨⟩, ⟨⟩)) ≫ ψ (h, ⟨⟩, ⟨⟩)) =
      nerve.edgeMk ((ψ (g * h, ⟨⟩, ⟨⟩) ≫ 𝟙 x) ≫ 𝟙 x) := Edge.ext (h₆.symm.trans h₈)
    have := (nerve.homEquiv_edgeMk _).symm.trans
      ((congrArg nerve.homEquiv h₉).trans (nerve.homEquiv_edgeMk _))
    rw [Category.id_comp, Category.comp_id, Category.comp_id] at this
    exact this.symm

/-- Every balanced functor to a category is one out of `BΓ`. -/
theorem factor (G : point ⊗ point ⟶ nerve D)
    (γ : ComplementaryLemmas.Balancing (symmetry Γ) (trivialAction Γ) (trivialAction Γ) G) :
    ∃ (F : nerve (SingleObj Γ) ⟶ nerve D) (θ : Homotopy (pair Γ ≫ F) G),
      θ.ComponentwiseInvertible ∧ ((balancing Γ).comp F).IsMap γ θ := by
  obtain ⟨x, rfl⟩ := exists_eq_const G
  obtain ⟨φ, h₁, h₂, hφ⟩ := exists_functor γ
  have e : pair Γ ≫ nerveMap (ofHom φ h₁ h₂) = const (nerveEquiv.symm x) :=
    (const_comp _ _).trans (congrArg const (ComposableArrows.ext₀ rfl))
  refine ⟨nerveMap (ofHom φ h₁ h₂), constHomotopy e, componentwiseInvertible_constHomotopy e,
    fun v c d => ?_⟩
  have H := isLoop_homotopy (comp_const _ _) (comp_const _ _) γ.hom (fun y => φ y.1) hφ
    (lift v (lift c d))
  exact ⟨_, ((isLoop_moveAcross v (lift c d)).map (ofHom φ h₁ h₂)).isComposite
    (isLoop_constHomotopy e _) H fun k => Category.comp_id _,
    (isLoop_constHomotopy e _).isComposite H H fun k => Category.id_comp _⟩

/-- The functor out of `BΓ` is unique. -/
theorem unique {F F' : nerve (SingleObj Γ) ⟶ nerve D} (θ : Homotopy (pair Γ ≫ F) (pair Γ ≫ F'))
    (hθ : θ.ComponentwiseInvertible) (h : ((balancing Γ).comp F).IsMap ((balancing Γ).comp F') θ) :
    ∃ H : Homotopy F F', H.ComponentwiseInvertible := by
  obtain ⟨S, rfl⟩ : ∃ S : SingleObj Γ ⥤ D, nerveMap S = F :=
    (nerveFunctor.map_surjective (X := Cat.of (SingleObj Γ)) (Y := Cat.of D) F).imp' _ fun _ h => h
  obtain ⟨T, rfl⟩ : ∃ T : SingleObj Γ ⥤ D, nerveMap T = F' :=
    (nerveFunctor.map_surjective (X := Cat.of (SingleObj Γ)) (Y := Cat.of D) F').imp' _ fun _ h => h
  have e (S : SingleObj Γ ⥤ D) :
      pair Γ ≫ nerveMap S = const (nerveEquiv.symm (S.obj (SingleObj.star Γ))) :=
    (const_comp _ _).trans (congrArg const (ComposableArrows.ext₀ rfl))
  obtain ⟨a, ha⟩ := exists_iso (e S) (e T) θ hθ
  let α : S ≅ T := NatIso.ofComponents (fun _ => a) fun {_ _} g => by
    obtain ⟨r, h₁, h₂⟩ := h (const (g : Γ)) (𝟙 point) (𝟙 point)
    have L := isLoop_moveAcross (const (g : Γ) : point ⟶ discrete Γ) (lift (𝟙 point) (𝟙 point))
    have h₃ := componentAt_of_isComposite h₁ ((L.map S).component ⟨⟩)
      ((componentAt_whisker θ _ rfl).trans (ha _))
    have h₄ := componentAt_of_isComposite h₂ ((componentAt_whisker θ _ rfl).trans (ha _))
      ((L.map T).component ⟨⟩)
    have h₅ : nerve.edgeMk _ = nerve.edgeMk _ := Edge.ext (h₃.symm.trans h₄)
    exact (nerve.homEquiv_edgeMk _).symm.trans
      ((congrArg nerve.homEquiv h₅).trans (nerve.homEquiv_edgeMk _))
  exact ⟨_, AdditionalLemmas.NerveAction.componentwiseInvertible_homotopyOn (𝟙 _) α
    (Category.id_comp _) (Category.id_comp _)⟩

variable (Γ) in
/-- The functor `pair` is universal among the balanced functors to categories. -/
theorem isUniversal : (balancing Γ).IsUniversal
    (fun E => ∃ (D : Type) (_ : SmallCategory D), E = nerve D) ⊤ where
  factor := by
    rintro _ ⟨D, _, rfl⟩ G - - γ
    obtain ⟨F, θ, hθ, h⟩ := factor G γ
    exact ⟨F, θ, trivial, hθ, h⟩
  unique := by
    rintro _ ⟨D, _, rfl⟩ F F' - - θ hθ h
    exact unique θ hθ h

end Universal

/-- The only balancing of `pt × pt → pt`. -/
noncomputable def trivialBalancing :
    ComplementaryLemmas.Balancing (symmetry Γ) (trivialAction Γ) (trivialAction Γ) toPoint where
  hom := constHomotopy rfl
  invertible := componentwiseInvertible_constHomotopy _
  unit _ _ := ⟨{ app _ := ↾fun _ => PUnit.unit }, rfl, rfl, rfl⟩
  tensor {K} _ _ _ _ := ⟨{ app _ := ↾fun _ => PUnit.unit }, { app _ := ↾fun _ => PUnit.unit },
    { app _ := ↾fun _ => PUnit.unit }, ⟨{ app _ := ↾fun _ => PUnit.unit }, rfl, rfl, rfl⟩,
    ⟨{ app _ := ↾fun _ => PUnit.unit }, rfl, rfl, rfl⟩,
    ⟨{ app _ := ↾fun _ => PUnit.unit }, rfl, rfl, rfl⟩,
    ⟨{ app _ := ↾fun _ => PUnit.unit }, rfl, rfl, rfl⟩⟩

/-- **The point is not universal**: an element `g ≠ 1` moves across `pt × pt → BΓ` as itself, and no
functor from the point gives that. -/
theorem not_isUniversal_trivialBalancing [Nontrivial Γ] {P : SSet.{0} → Prop}
    (hP : P (nerve (SingleObj Γ))) : ¬ (trivialBalancing Γ).IsUniversal P ⊤ := fun h => by
  obtain ⟨F, θ, -, -, hm⟩ := h.factor hP (fun _ => trivial) (fun _ => trivial) (balancing Γ)
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  let v : point ⟶ discrete Γ := { app _ := ↾fun _ => g }
  obtain ⟨r, h₁, h₂⟩ := hm v (𝟙 point) (𝟙 point)
  obtain ⟨t, ht⟩ := exists_isLoop (lift (𝟙 point) (𝟙 point) ▷ Δ[1] ≫ θ.h)
  obtain ⟨s, hs⟩ := exists_isLoop r
  have hc : IsLoop (SingleObj.star Γ) (fun _ => 𝟙 _)
      (lift v (lift (𝟙 point) (𝟙 point)) ▷ Δ[1] ≫ ((trivialBalancing Γ).comp F).hom.h) := by
    have e : lift v (lift (𝟙 point) (𝟙 point)) ▷ Δ[1] ≫ ((trivialBalancing Γ).comp F).hom.h =
        const (base Γ) := by
      have : ((trivialBalancing Γ).comp F).hom.h = (trivialBalancing Γ).hom.h ≫ F := rfl
      rw [this, eq_const F, comp_const, comp_const]
    exact e ▸ isLoop_const
  have e₁ := hc.comp_eq ht hs h₁ PUnit.unit
  have e₂ := ht.comp_eq (isLoop_moveAcross v _) hs h₂ PUnit.unit
  exact hg (mul_eq_right.1 (e₂.trans (e₁.symm.trans (Category.id_comp _))))

/-- The trivial group moves across `pt × pt → BΓ`. -/
def unitBalancing :
    ComplementaryLemmas.Balancing (symmetry PUnit) (trivialAction PUnit) (trivialAction PUnit)
      (pair Γ) where
  hom := constHomotopy rfl
  invertible := componentwiseInvertible_constHomotopy _
  unit c d := (isLoop_constHomotopy rfl (lift c d)).isComposite (isLoop_pair Γ _) (isLoop_pair Γ _)
    fun _ => Category.id_comp _
  tensor {K} v w c d := by
    have L : IsLoop (SingleObj.star Γ) (fun _ : K _⦋0⦌ => 𝟙 _)
      (const (nerveEquiv.symm (SingleObj.star Γ))) := isLoop_const
    have C := L.isComposite L L fun _ => Category.id_comp _
    exact ⟨_, _, _, C, C, C, C⟩

/-- **Over the trivial group `BΓ` is not universal**. -/
theorem not_isUniversal_unitBalancing [Nontrivial Γ] {P : SSet.{0} → Prop}
    (hP : P (nerve (SingleObj Γ))) : ¬ (unitBalancing Γ).IsUniversal P ⊤ := fun h => by
  obtain ⟨H, -⟩ := h.unique hP trivial trivial (constHomotopy (pair_comp_id Γ))
    (componentwiseInvertible_constHomotopy _) fun {K} v c d => by
      have L : IsLoop (SingleObj.star Γ) (fun _ : K _⦋0⦌ => 𝟙 _)
        (const (nerveEquiv.symm (SingleObj.star Γ))) := isLoop_const
      have C := L.isComposite L L fun _ => Category.id_comp _
      exact ⟨_, C, C⟩
  exact (isEmpty_homotopy_const Γ).false H

end RefinedNotions.SimpleTensors

end
