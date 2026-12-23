import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.CartesianCylinder

/-!
# Transport along transformations of operations

A transformation of functors to operations gives paths of operations.  Points of the spaces over the
operations are carried forwards along them, and backwards where paths lift, and nothing happens
where the transformation is the identity.

## Main results

* `SatakeTheory.exists_backward`, `SatakeTheory.exists_forward`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsTheory

noncomputable section

namespace SatakeTheory

section

variable {J D : Type u} [Category.{0} J] [Category.{0} D] {F G : J ⥤ D} (τ : F ⟶ G)

/-- The arrows of a natural transformation. -/
def arrowsOf : J ⥤ Arrow D where
  obj j := Arrow.mk (τ.app j)
  map f := Arrow.homMk (F.map f) (G.map f) (τ.naturality f)

/-- The cylinder of the arrows of a natural transformation. -/
theorem nerveArrowCylinder_arrowsOf {C : SSet.{u}} (j : C ⟶ nerve J) :
    nerveArrowCylinder (j ≫ nerveMap (arrowsOf τ)) = j ▷ Δ[1] ≫ nerveHomotopy τ := by
  rw [nerveArrowCylinder, comp_whiskerRight, Category.assoc, nerveMap_whiskerRight_nerveHomotopy]
  exact congrArg (j ▷ Δ[1] ≫ ·) (nerveHomotopy_congr rfl rfl fun _ => HEq.rfl)

/-- Chains of one arrow given by equal arrows. -/
theorem mk₁_congr {a b a' b' : D} {f : a ⟶ b} {g : a' ⟶ b'} (h : Arrow.mk f = Arrow.mk g) :
    ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := by
  obtain ⟨h₀, h₁, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  exact ComposableArrows.ext₁ h₀ h₁ e

/-- A natural transformation is constant where its arrows are identities. -/
theorem whiskerRight_nerveHomotopy_of_id {C : SSet.{u}} (j : C ⟶ nerve J)
    (h : ∀ c : C _⦋0⦌, Arrow.mk (τ.app (nerveEquiv (j.app _ c))) =
      Arrow.mk (𝟙 (G.obj (nerveEquiv (j.app _ c))))) :
    j ▷ Δ[1] ≫ nerveHomotopy τ = fst _ _ ≫ j ≫ nerveMap G := by
  have key : ∀ {x y x' y' : D} {m : x ⟶ y} {m' : x' ⟶ y'} {f : x ⟶ x'} {g : y ⟶ y'},
      Arrow.mk m = Arrow.mk (𝟙 y) → Arrow.mk m' = Arrow.mk (𝟙 y') → f ≫ m' = m ≫ g →
        ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := by
    intro x y x' y' m m' f g hm hm' w
    obtain ⟨rfl, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 hm
    obtain ⟨rfl, _, e'⟩ := (Arrow.mk_eq_mk_iff _ _).1 hm'
    rw [e, e'] at w
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at w
    rw [w]
  have hF : j ≫ nerveMap F = j ≫ nerveMap G := by
    refine hom_ext_of_app_one fun z => ?_
    let x : ComposableArrows J 1 := j.app _ z
    have h₀ : Arrow.mk (τ.app (x.obj 0)) = Arrow.mk (𝟙 (G.obj (x.obj 0))) := by
      have := h (C.δ 1 z)
      rwa [δ_naturality_apply] at this
    have h₁ : Arrow.mk (τ.app (x.obj 1)) = Arrow.mk (𝟙 (G.obj (x.obj 1))) := by
      have := h (C.δ 0 z)
      rwa [δ_naturality_apply] at this
    have e := key h₀ h₁ (τ.naturality (x.map (homOfLE (Fin.zero_le 1))))
    refine Eq.trans ?_ (e.trans ?_)
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine cylinder_hom_ext ?_ ?_ fun c => ?_
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, hF, ι₀_fst_assoc]
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, ι₁_fst_assoc]
  · rw [← nerveArrowCylinder_arrowsOf, arrowCylinder_component]
    refine (mk₁_congr (h c)).trans (Eq.trans ?_ (σ_naturality_apply (j ≫ nerveMap G) 0 c).symm)
    refine (nerve.σ₀_mk₀_eq _).symm.trans (congrArg ((nerve D).σ 0) ?_)
    exact ComposableArrows.ext₀ rfl

end

variable {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {B W : SSet.{u}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {J : Type u} [Category.{0} J] {F G : J ⥤ Operation π}
  (τ : F ⟶ G) {C : SSet.{u}} (j : C ⟶ nerve J) (A : C.Subcomplex)
  (hA : ∀ c ∈ A.obj (op ⦋0⦌), Arrow.mk (τ.app (nerveEquiv (j.app _ c))) =
    Arrow.mk (𝟙 (G.obj (nerveEquiv (j.app _ c)))))

include hA

/-- **Backward transport** along a transformation of operations. -/
theorem exists_backward {P : Arrow (Operation π) → Prop} (h : LiftsBackwardsAlong ω β P)
    (hP : ∀ c : C _⦋0⦌, P (Arrow.mk (τ.app (nerveEquiv (j.app _ c))))) {w : C ⟶ W}
    (hw : w ≫ ω = j ≫ nerveMap G) :
    ∃ l : C ⊗ Δ[1] ⟶ W, ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
      l ≫ ω = j ▷ Δ[1] ≫ nerveHomotopy τ ∧ l ≫ β = fst _ _ ≫ w ≫ β := by
  have hc := whiskerRight_nerveHomotopy_of_id τ (A.ι ≫ j) fun c => hA _ c.2
  obtain ⟨l, h₁, h₂, h₃, h₄⟩ := h (j ≫ nerveMap (arrowsOf τ)) hP A w hw (by
    rw [nerveArrowCylinder_arrowsOf, hw, ← Category.assoc, ← comp_whiskerRight, hc, Category.assoc])
  exact ⟨l, h₁, h₂, h₃.trans (nerveArrowCylinder_arrowsOf τ j), h₄⟩

/-- **Forward transport** along a transformation of operations. -/
theorem exists_forward (hW : leftFibrations (lift ω β)) {w : C ⟶ W}
    (hw : w ≫ ω = j ≫ nerveMap F) :
    ∃ l : C ⊗ Δ[1] ⟶ W, ι₀ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
      l ≫ ω = j ▷ Δ[1] ≫ nerveHomotopy τ ∧ l ≫ β = fst _ _ ≫ w ≫ β := by
  have hc := whiskerRight_nerveHomotopy_of_id τ (A.ι ≫ j) fun c => hA _ c.2
  have hc₀ : A.ι ≫ w ≫ ω = A.ι ≫ j ≫ nerveMap G := by
    have := ι₀ ≫= hc
    rw [ι₀_comp_assoc, ι₀_nerveHomotopy, ι₀_fst_assoc] at this
    simpa [hw] using this
  let K : C ⊗ Δ[1] ⟶ nerve (Operation π) ⊗ B := lift (j ▷ Δ[1] ≫ nerveHomotopy τ) (fst _ _ ≫ w ≫ β)
  have e₀ : w ≫ lift ω β = ι₀ ≫ K := by
    rw [comp_lift, comp_lift, ι₀_comp_assoc, ι₀_nerveHomotopy, ι₀_fst_assoc, hw]
  have e₁ : (fst _ _ ≫ A.ι ≫ w) ≫ lift ω β = A.ι ▷ Δ[1] ≫ K := by
    rw [comp_lift, comp_lift, whiskerRight_fst_assoc, ← Category.assoc (A.ι ▷ _),
      ← comp_whiskerRight, hc]
    simp only [Category.assoc, hc₀]
  obtain ⟨l, h₁, h₂, h₃⟩ := hW.exists_homotopy_lift A.ι K (fst _ _ ≫ A.ι ≫ w) w e₁ e₀
    (by rw [ι₀_fst_assoc])
  exact ⟨l, h₃, h₂, by simpa [K] using h₁ =≫ fst _ _, by simpa [K] using h₁ =≫ snd _ _⟩

end SatakeTheory

end
