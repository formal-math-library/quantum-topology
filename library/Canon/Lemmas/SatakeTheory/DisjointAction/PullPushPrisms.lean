import Canon.Lemmas.LanglandsTheory.Hecke.SquaresAgree
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus
import Canon.SatakeTheory.PullPush

/-!
# Prisms between canonical equivalences

Over a coCartesian transformation along the first side of a triangle every coCartesian
transformation along the long side with the same start factors through a coCartesian one along the
second side.  A canonical equivalence is the end of a coCartesian transformation of its transports.
So after a map of families that keeps coCartesian edges, the transformations of two canonical
equivalences with the same first side are the long sides of two prisms with one first side.

## Main results

* `SatakeTheory.exists_prism_of_isCoCartesianTransformation`
* `SatakeTheory.CanonicalEquivalence.exists_isComparison`
* `SatakeTheory.CanonicalEquivalence.exists_prisms`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory

variable {X Y S K : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {s t t' v w w' : S _⦋0⦌}

/-- **CoCartesian transformations factor**: one along the long side of a triangle is one along the
first side followed by one along the second side. -/
theorem exists_prism_of_isCoCartesianTransformation [Quasicategory S] [InnerFibration q]
    {f : Edge s t} {g : Edge t v} {e : Edge s v} (σ : Edge.CompStruct f g e)
    {b c : K ⊗ Δ[1] ⟶ Y} (hb : IsCoCartesianTransformation q f.edge b)
    (hc : IsCoCartesianTransformation q e.edge c) (h : ι₀ ≫ b = ι₀ ≫ c) :
    ∃ z : K ⊗ Δ[2] ⟶ Y, z ≫ q = snd _ _ ≫ yonedaEquiv.symm σ.simplex ∧
      K ◁ stdSimplex.δ 2 ≫ z = b ∧ K ◁ stdSimplex.δ 1 ≫ z = c ∧
        IsCoCartesianTransformation q g.edge (K ◁ stdSimplex.δ 0 ≫ z) := by
  have hside : ∀ i, K ◁ stdSimplex.δ i ≫ snd K Δ[2] ≫ yonedaEquiv.symm σ.simplex =
      snd K Δ[1] ≫ yonedaEquiv.symm (S.δ i σ.simplex) := fun i => by
    rw [whiskerLeft_snd_assoc]
    refine congrArg (_ ≫ ·) (yonedaEquiv.injective ?_)
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨z, h₂, h₁, hz⟩ := exists_prism_of_coCartesian inferInstance b c h hb.2
    (snd K Δ[2] ≫ yonedaEquiv.symm σ.simplex) (by rw [hside, σ.d₂, hb.1])
    (by rw [hside, σ.d₁, hc.1])
  have hcomp : ∀ k i, Y.δ i (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ z)) =
      yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ z) := fun k i => by
    rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
  refine ⟨z, hz, h₂, h₁, by rw [Category.assoc, hz, hside, σ.d₀], fun k => ?_⟩
  rw [← hcomp]
  exact IsCoCartesianEdge.second_of_triangle inferInstance _ (by rw [hcomp, h₂]; exact hb.2 k)
    (by rw [hcomp, h₁]; exact hc.2 k)

variable {f : Edge s t} {g : Edge t v} {e : Edge s v} {f' : Edge s t'} {g' : Edge t' v}
  {σ : Edge.CompStruct f g e} {σ' : Edge.CompStruct f' g' e}

/-- **A canonical equivalence is the end of a transformation of its transports**, and this has
coCartesian components. -/
theorem CanonicalEquivalence.exists_isComparison [Quasicategory S] [InnerFibration p]
    (E : CanonicalEquivalence p σ σ') :
    ∃ c, E.IsComparison c ∧ IsCoCartesianTransformation p e.edge c := by
  obtain ⟨ρ, hρ, h₂, h₀, h₁⟩ := E.isComparison
  obtain ⟨hE, hE₀, -⟩ :=
    LanglandsTheory.isCoCartesianTransformation_of_isCompositeTransport E.isComposite
  have hE' := (LanglandsTheory.isCoCartesianTransformation_of_isCompositeTransport E.isComposite').1
  let c : ((fibre p s : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X :=
    (α_ _ Δ[1] Δ[1]).hom ≫ _ ◁ squareToTriangle ≫ ρ
  have c₀ : ι₀ ▷ Δ[1] ≫ c = E.transport := by
    rw [← h₂]
    ext m q
    exact congrArg (ρ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) 0 a =
        (2 : Fin 3).succAbove a) (stdSimplex.asOrderHom q.2 l)))
  have c₁ : ι₁ ▷ Δ[1] ≫ c = E.transport' := by
    rw [← h₁]
    ext m q
    exact congrArg (ρ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) 1 a =
        (1 : Fin 3).succAbove a) (stdSimplex.asOrderHom q.2 l)))
  refine ⟨c, ⟨c₀, c₁, ?_, ?_⟩, ?_, ?_⟩
  · rw [← hE₀, ← h₂]
    ext m q
    exact congrArg (ρ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 0 =
        (2 : Fin 3).succAbove 0) (stdSimplex.asOrderHom q.2 l)))
  · rw [← h₀]
    ext m q
    exact congrArg (ρ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a 1 =
        (0 : Fin 3).succAbove a) (stdSimplex.asOrderHom q.2 l)))
  · have hsq : squareToTriangle ≫ stdSimplex.σ 1 = snd (Δ[1] : SSet.{u}) Δ[1] := by
      ext m q
      exact SSet.stdSimplex.ext _ _ fun l =>
        (by decide : ∀ a b : Fin 2, Fin.predAbove (1 : Fin 2)
          ((![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a b) = b) (stdSimplex.asOrderHom q.1 l)
            (stdSimplex.asOrderHom q.2 l)
    simp only [c, Category.assoc, hρ]
    rw [whiskerLeft_snd_assoc, ← stdSimplex.σ_comp_yonedaEquiv_symm, reassoc_of% hsq,
      associator_hom_snd_snd_assoc]
  · rintro ⟨k, i⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · have h := hE.2 k
      rw [← c₀, lift_whiskerRight_assoc] at h
      exact h
    · have h := hE'.2 k
      rw [← c₁, lift_whiskerRight_assoc] at h
      exact h

variable {d : Edge t w} {x : Edge s w} {b : Edge s w'} {i : Edge w' w} {τ : Edge.CompStruct f d x}
  {τ' : Edge.CompStruct b i x}

/-- **Two canonical equivalences with the same first side span two prisms.**  Let `R` be a map of
families that keeps coCartesian edges, and let the second side of a triangle over `τ` be Cartesian
whenever the other two sides are images of coCartesian edges.  Then the transformations that end in
the two canonical equivalences are the long sides of prisms over `σ` and `τ` with one first side,
and the second side is coCartesian in the one prism and Cartesian in the other. -/
theorem CanonicalEquivalence.exists_prisms [Quasicategory S] [InnerFibration p]
    {R : Under (Over.mk p)} [InnerFibration R.right.hom]
    (hR : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge R.right.hom (R.hom.left.app _ e))
    (hd : ∀ z : R.right.left _⦋2⦌, R.right.hom.app _ z = τ.simplex →
      (∃ a, IsCoCartesianEdge p a ∧ R.hom.left.app _ a = R.right.left.δ 2 z) →
      (∃ a, IsCoCartesianEdge p a ∧ R.hom.left.app _ a = R.right.left.δ 1 z) →
      IsCartesianEdge R.right.hom (R.right.left.δ 0 z))
    (E : CanonicalEquivalence p σ σ') (D : CanonicalEquivalence p τ τ') :
    ∃ a c, D.IsComparison a ∧ E.IsComparison c ∧
      ∃ y z : ((fibre p s : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[2] ⟶ R.right.left,
        y ≫ R.right.hom = snd _ _ ≫ yonedaEquiv.symm τ.simplex ∧
        z ≫ R.right.hom = snd _ _ ≫ yonedaEquiv.symm σ.simplex ∧
        _ ◁ stdSimplex.δ 1 ≫ y = a ≫ R.hom.left ∧ _ ◁ stdSimplex.δ 1 ≫ z = c ≫ R.hom.left ∧
        _ ◁ stdSimplex.δ 2 ≫ y = _ ◁ stdSimplex.δ 2 ≫ z ∧
        IsCoCartesianTransformation R.right.hom g.edge (_ ◁ stdSimplex.δ 0 ≫ z) ∧
        ∀ k, IsCartesianEdge R.right.hom
          (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ _ ◁ stdSimplex.δ 0 ≫ y)) := by
  have hr : R.hom.left ≫ R.right.hom = p := Over.w R.hom
  obtain ⟨a, ha, ha'⟩ := D.exists_isComparison
  obtain ⟨c, hc, hc'⟩ := E.exists_isComparison
  obtain ⟨-, h, -, hh, hh₀, -⟩ := E.isComposite
  have hf' : IsCoCartesianTransformation p f.edge (fst (fibre p s : SSet.{u}) Δ[1] ▷ Δ[1] ≫ h) :=
    isCoCartesianTransformation_comp_left hh _
  have hf := isCoCartesianTransformation_comp hr hR hf'
  have h₀ : ∀ {m : ((fibre p s : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X},
      ι₀ ≫ m = fst _ _ ≫ (fibre p s).ι →
        ι₀ ≫ (fst _ Δ[1] ▷ Δ[1] ≫ h) ≫ R.hom.left = ι₀ ≫ m ≫ R.hom.left :=
    fun {m} hm => by
      rw [← Category.assoc ι₀ m, hm, ← hh₀, Category.assoc, ι₀_comp_assoc]
      simp only [Category.assoc]
  obtain ⟨y, hy, y₂, y₁, y₀⟩ := exists_prism_of_isCoCartesianTransformation τ hf
    (isCoCartesianTransformation_comp hr hR ha') (h₀ ha.2.2.1)
  obtain ⟨z, hz, z₂, z₁, z₀⟩ := exists_prism_of_isCoCartesianTransformation σ hf
    (isCoCartesianTransformation_comp hr hR hc') (h₀ hc.2.2.1)
  refine ⟨a, c, ha, hc, y, z, hy, hz, y₁, z₁, y₂.trans z₂.symm, z₀, fun k => ?_⟩
  have hcomp : ∀ i, R.right.left.δ i (yonedaEquiv (lift (const k) (𝟙 Δ[2]) ≫ y)) =
      yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ _ ◁ stdSimplex.δ i ≫ y) := fun i => by
    rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
  rw [← hcomp]
  refine hd _ ?_ ⟨_, hf'.2 k, ?_⟩ ⟨_, ha'.2 k, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hy, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  · rw [hcomp, y₂, ← SSet.yonedaEquiv_comp, Category.assoc]
  · rw [hcomp, y₁, ← SSet.yonedaEquiv_comp, Category.assoc]

end SatakeTheory

end
