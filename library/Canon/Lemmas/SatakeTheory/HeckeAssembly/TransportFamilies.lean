import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.SatakeTheory.TransportPrisms

/-!
# Families of transports

For a coCartesian fibration a family of objects over the start of an edge, with any simplicial set
of parameters, has a transport along the edge.  Transports compose, are unique up to natural
equivalence and may be changed by natural equivalences at both ends.

## Main definitions and results

* `SatakeTheory.IsTransport p f a b h`: the family `h` of coCartesian edges over `f` leads from `a`
  to `b`.
* `SatakeTheory.exists_isTransport`, `SatakeTheory.IsTransport.exists_comp`,
  `SatakeTheory.IsTransport.areNaturallyEquivalent`, `SatakeTheory.IsTransport.exists_of_target`,
  `SatakeTheory.IsTransport.exists_of_source`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

variable {X S K : SSet.{u}} {p : X ⟶ S} {s t v : S _⦋0⦌}

/-- The family `h` of edges with coCartesian components over `f` leads from the family `a` of
objects over the start of `f` to the family `b` over its end. -/
def IsTransport (p : X ⟶ S) (f : Edge s t) (a : K ⟶ (fibre p s : SSet.{u}))
    (b : K ⟶ (fibre p t : SSet.{u})) (h : K ⊗ Δ[1] ⟶ X) : Prop :=
  IsCoCartesianTransformation p f.edge h ∧ ι₀ ≫ h = a ≫ (fibre p s).ι ∧
    ι₁ ≫ h = b ≫ (fibre p t).ι

/-- The sides of a prism over a triangle of the base lie over the sides of the triangle. -/
theorem prism_side_comp {ρ : K ⊗ Δ[2] ⟶ X} {x : S _⦋2⦌}
    (hρ : ρ ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm x) (i : Fin 3) :
    (K ◁ SSet.stdSimplex.δ i ≫ ρ) ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm (S.δ i x) := by
  rw [Category.assoc, hρ, prism_face]

/-- The component of a side of a prism is the face of the component of the prism. -/
theorem prism_side_component (ρ : K ⊗ Δ[2] ⟶ X) (k : K _⦋0⦌) (i : Fin 3) :
    X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ ρ)) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ SSet.stdSimplex.δ i ≫ ρ) := by
  rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), SSet.stdSimplex.yonedaEquiv_δ_comp]

/-- The corners of a prism, read on its sides. -/
theorem prism_side_corners (ρ : K ⊗ Δ[2] ⟶ X) :
    ι₀ ≫ K ◁ SSet.stdSimplex.δ 1 ≫ ρ = ι₀ ≫ K ◁ SSet.stdSimplex.δ 2 ≫ ρ ∧
      ι₁ ≫ K ◁ SSet.stdSimplex.δ 2 ≫ ρ = ι₀ ≫ K ◁ SSet.stdSimplex.δ 0 ≫ ρ ∧
      ι₁ ≫ K ◁ SSet.stdSimplex.δ 1 ≫ ρ = ι₁ ≫ K ◁ SSet.stdSimplex.δ 0 ≫ ρ := by
  simp only [← Category.assoc]
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, ι₁_snd_assoc, SSet.const_comp]
    exact congrArg SSet.const (SSet.stdSimplex.ext _ _ fun l => rfl)

/-- **Families have transports.** -/
theorem exists_isTransport (hp : IsCoCartesianFibration p) (f : Edge s t)
    (a : K ⟶ (fibre p s : SSet.{u})) : ∃ b h, IsTransport p f a b h := by
  obtain ⟨F, h, ⟨hh, hc⟩, h₀, h₁⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp f
  refine ⟨a ≫ F, a ▷ Δ[1] ≫ h, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hh, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

/-- **Transports compose** over a triangle of the base. -/
theorem IsTransport.exists_comp [Quasicategory S] (hp : InnerFibration p) {f : Edge s t}
    {g : Edge t v} {e : Edge s v} (σ : Edge.CompStruct f g e) {a : K ⟶ (fibre p s : SSet.{u})}
    {b : K ⟶ (fibre p t : SSet.{u})} {c : K ⟶ (fibre p v : SSet.{u})} {h j : K ⊗ Δ[1] ⟶ X}
    (hh : IsTransport p f a b h) (hj : IsTransport p g b c j) :
    ∃ τ : K ⊗ Δ[2] ⟶ X, τ ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm σ.simplex ∧
      K ◁ stdSimplex.δ 2 ≫ τ = h ∧ K ◁ stdSimplex.δ 0 ≫ τ = j ∧
        IsTransport p e a c (K ◁ stdSimplex.δ 1 ≫ τ) := by
  obtain ⟨⟨hhp, hhc⟩, hh₀, hh₁⟩ := hh
  obtain ⟨⟨hjp, hjc⟩, hj₀, hj₁⟩ := hj
  obtain ⟨τ, h₂, h₀, hτ⟩ := exists_prism_over (q := p) h j (hh₁.trans hj₀.symm)
    (snd _ _ ≫ SSet.yonedaEquiv.symm σ.simplex) (by rw [prism_face, σ.d₂, hhp])
    (by rw [prism_face, σ.d₀, hjp])
  obtain ⟨hs, -, ht⟩ := prism_side_corners τ
  refine ⟨τ, hτ, h₂, h₀, ⟨(prism_side_comp hτ 1).trans (by rw [σ.d₁]), fun k => ?_⟩, ?_, ?_⟩
  · have hlong := IsCoCartesianEdge.long_of_triangle (p := p) hp
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ τ))
      (by rw [prism_side_component, h₂]; exact hhc k)
      (by rw [prism_side_component, h₀]; exact hjc k)
    rwa [prism_side_component] at hlong
  · rw [hs, h₂, hh₀]
  · rw [ht, h₀, hj₁]

/-- A natural equivalence in a fibre is a transport along the degenerate edge. -/
theorem exists_isTransport_id [Quasicategory S] (hp : InnerFibration p)
    {b b' : K ⟶ (fibre p t : SSet.{u})} (h : AreNaturallyEquivalent b b') :
    ∃ j, IsTransport p (Edge.id t) b b' j := by
  obtain ⟨η, h₀, h₁, hη⟩ := h
  have : Quasicategory X := quasicategory_of_innerFibration p
  refine ⟨η ≫ (fibre p t).ι, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, fibre_ι_comp, comp_const]
    have e : SSet.yonedaEquiv.symm (S.σ 0 t) = (SSet.const t : Δ[1] ⟶ S) :=
      (Equiv.symm_apply_eq _).2
        (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op t) (Subsingleton.elim _ _))
    rw [Edge.id_edge, e, comp_const]
  · have e := isCoCartesianEdge_of_isInvertibleEdge hp _
      ((isInvertibleEdge_iff_edge _).1 ((hη k).map (fibre p t).ι))
    rwa [Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc] at e
  · rw [← Category.assoc, h₀]
  · rw [← Category.assoc, h₁]

/-- **The end of a transport may be changed** by a natural equivalence. -/
theorem IsTransport.exists_of_target [Quasicategory S] (hp : InnerFibration p) {f : Edge s t}
    {a : K ⟶ (fibre p s : SSet.{u})} {b b' : K ⟶ (fibre p t : SSet.{u})} {h : K ⊗ Δ[1] ⟶ X}
    (hh : IsTransport p f a b h) (e : AreNaturallyEquivalent b b') :
    ∃ h', IsTransport p f a b' h' := by
  obtain ⟨j, hj⟩ := exists_isTransport_id hp e
  obtain ⟨τ, -, -, -, hτ⟩ := hh.exists_comp hp (Edge.CompStruct.compId f) hj
  exact ⟨_, hτ⟩

/-- **The start of a transport may be changed** by a natural equivalence. -/
theorem IsTransport.exists_of_source [Quasicategory S] (hp : InnerFibration p) {f : Edge s t}
    {a a' : K ⟶ (fibre p s : SSet.{u})} {b : K ⟶ (fibre p t : SSet.{u})} {h : K ⊗ Δ[1] ⟶ X}
    (hh : IsTransport p f a b h) (e : AreNaturallyEquivalent a' a) :
    ∃ h', IsTransport p f a' b h' := by
  obtain ⟨j, hj⟩ := exists_isTransport_id hp e
  obtain ⟨τ, -, -, -, hτ⟩ := hj.exists_comp hp (Edge.CompStruct.idComp f) hh
  exact ⟨_, hτ⟩

/-- **Transports are unique** up to natural equivalence. -/
theorem IsTransport.areNaturallyEquivalent (hp : IsCoCartesianFibration p) {f : Edge s t}
    {a : K ⟶ (fibre p s : SSet.{u})} {b b' : K ⟶ (fibre p t : SSet.{u})} {h h' : K ⊗ Δ[1] ⟶ X}
    (hh : IsTransport p f a b h) (hh' : IsTransport p f a b' h') : AreNaturallyEquivalent b b' :=
  Straightening.areNaturallyEquivalent_of_transformations hp f.tgt_eq hh.1 hh'.1
    (hh.2.1.trans hh'.2.1.symm) hh.2.2 hh'.2.2

end SatakeTheory
