/-
Chains of systems of circles realised by balanced diagrams.
-/
import Canon.Lemmas.FloerAnalysis.ISO.AmbientTransfer
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Sutured.Slides.SystemTransport
import Canon.Sutured.DiagramMove

/-!
# Realised systems of circles

A system of circles on the surface of a balanced diagram is realised for one of its families when
isotopies and handleslides lead to a diagram with the same surface in which that family is the
system moved by an isotopy of compact support and the other family keeps its circles.  If single
steps between systems are realised, so is every chain of them, since the isotopies compose.  Two
diagrams with the same surface are then joined: when both families of the second are realised
one after the other, a last isotopy takes back the two isotopies of the surface.

## Main definitions

* `Sutured.BalancedDiagram.Realises fam oth D δ`.

## Main results

* `Sutured.BalancedDiagram.realises_of_systemsJoined`: chains of steps.
* `Sutured.BalancedDiagram.exists_renumbered`: the circles of a diagram can be renumbered.
* `Sutured.BalancedDiagram.exists_joined_of_realises`: the diagrams are joined.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology FloerAnalysis

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Circles of a surface and their images under an isotopy of it are isotopic families. -/
theorem isCircleIsotopy_of_ambientIsotopy {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ι : X → M} (hι : IsEmbedding ι) {P : Set X}
    (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P) {n : ℕ} {δ : Fin n → Circle → X}
    (hδ : ∀ i, IsEmbedding (δ i)) (hd : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j)))
    {a b : Fin n → Circle → M} (ha : ∀ i, range (a i) = ι '' (Φ.map 1 '' range (δ i)))
    (hb : ∀ i, range (b i) = ι '' range (δ i)) :
    Manifold3.IsCircleIsotopy (range ι) ∅ a b := by
  refine ⟨fun i p => ι (Φ.map (1 - (p.1 : ℝ)) (δ i p.2)), fun i => ?_, fun i => ?_, fun i => ?_,
    fun t => ⟨fun i => ⟨show IsEmbedding ((ι ∘ (Φ.map (1 - (t : ℝ))).toHomeomorph) ∘ δ i) from
      (hι.comp (Φ.map _).toHomeomorph.isEmbedding).comp (hδ i), ?_⟩,
      fun i j hij => ?_⟩⟩
  · exact hι.continuous.comp (Φ.contMDiff_map.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        ((hδ i).continuous.comp continuous_snd)))
  · rw [ha, ← range_comp, ← range_comp]
    simp [comp_def]
  · rw [hb, ← range_comp]
    simp [comp_def, Φ.map_zero]
  · rw [sdiff_empty]
    rintro _ ⟨u, rfl⟩
    exact mem_range_self _
  · show Disjoint (range ((ι ∘ Φ.map (1 - (t : ℝ))) ∘ δ i))
      (range ((ι ∘ Φ.map (1 - (t : ℝ))) ∘ δ j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff (hι.injective.comp (Φ.map _).injective)).2 (hd hij)

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace BalancedDiagram

/-- Isotopies and handleslides lead from `D` to a diagram with the same surface whose circles of
the family `oth` are those of `D` and whose circles of the family `fam` are the circles `δ` moved
by an isotopy of compact support. -/
def Realises (fam oth : ∀ E : BalancedDiagram γ, Fin E.size → Circle → E.Surface)
    (D : BalancedDiagram γ) {n : ℕ} (δ : Fin n → Circle → D.Surface) : Prop :=
  ∃ E : BalancedDiagram γ,
    Relation.ReflTransGen (fun A B : BalancedDiagram γ => A.IsIsotopy B ∨ A.IsHandleslide B) D E ∧
    range E.inclusion = range D.inclusion ∧
    (∃ π : Fin E.size ≃ Fin D.size,
      ∀ i, E.inclusion '' range (oth E i) = D.inclusion '' range (oth D (π i))) ∧
    ∃ L : Set D.Surface, IsCompact L ∧
      ∃ (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) (σ : Fin E.size ≃ Fin n),
        ∀ i, E.inclusion '' range (fam E i) = D.inclusion '' (Φ.map 1 '' range (δ (σ i)))

variable {fam oth : ∀ E : BalancedDiagram γ, Fin E.size → Circle → E.Surface}

/-- **Chains of steps are realised** when single steps are. -/
theorem realises_of_systemsJoined (hfam : ∀ E, Slides.IsCompleteSystem (fam E))
    (hreal : ∀ (E : BalancedDiagram γ) (δ : Fin E.size → Circle → E.Surface),
      Slides.IsSystemStep (fam E) δ → Realises fam oth E δ)
    {D : BalancedDiagram γ} {n : ℕ} {δ : Fin n → Circle → D.Surface}
    (h : Slides.SystemsJoined (fam D) δ) : Realises fam oth D δ := by
  suffices key : ∀ η, Relation.ReflTransGen Slides.IsSystemStep (fam D) η →
      Realises fam oth D η by
    obtain ⟨σ₀, h⟩ := h
    obtain ⟨E, hm, hr, hπ, L, hL, Φ, σ, hσ⟩ := key _ h
    exact ⟨E, hm, hr, hπ, L, hL, Φ, σ.trans σ₀, hσ⟩
  intro η hη
  induction hη with
  | refl => exact ⟨D, .refl, rfl, ⟨Equiv.refl _, fun i => rfl⟩, ∅, isCompact_empty,
      FloerAnalysis.Isotopy.AmbientIsotopy.refl, Equiv.refl _, fun i => by
        simp [FloerAnalysis.Isotopy.AmbientIsotopy.refl]⟩
  | @tail η η' _ hstep ih =>
    obtain ⟨D₁, hm, hr, ⟨π, hπ⟩, L, hL, Φ, σ, hσ⟩ := ih
    have := D.isEmbedding.t2Space
    have := D₁.isEmbedding.t2Space
    have := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
    have := HeegaardFloer.SmoothEmbedding.isManifold_real D₁.Surface
    obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq D.contMDiff D₁.contMDiff
      D.isEmbedding D₁.isEmbedding D.injective_mfderiv D₁.injective_mfderiv hr.symm
    -- the step on the surface of the diagram reached so far
    have hstep' : Slides.IsSystemStep (fam D₁) fun i => (Φ.map 1).trans e ∘ η' (σ i) := by
      refine ((hstep.map ((Φ.map 1).trans e)).comp σ).congr_left (hfam D₁) fun i => ?_
      refine D₁.isEmbedding.injective.image_injective ((hσ i).trans ?_)
      simp only [comp_apply, range_comp, image_image, Diffeomorph.coe_trans, he]
    obtain ⟨D₂, hm', hr', ⟨π', hπ'⟩, L', hL', Φ', σ', hσ'⟩ := hreal D₁ _ hstep'
    obtain ⟨L'', hL'', -, Φ'', hΦ''⟩ := Φ'.exists_transfer D₁.contMDiff D.contMDiff D₁.isEmbedding
      D.isEmbedding D₁.injective_mfderiv D.injective_mfderiv isOpen_univ (by rw [hr]) hL'
      (subset_univ _)
    obtain ⟨Ψ, hΨ⟩ := FloerAnalysis.Isotopy.AmbientIsotopy.exists_trans (P' := (L ∪ L'')ᶜ)
      Subset.rfl (Φ.restrict (compl_subset_compl.2 subset_union_left))
      (Φ''.restrict (compl_subset_compl.2 subset_union_right))
    refine ⟨D₂, hm.trans hm', hr'.trans hr, ⟨π'.trans π, fun i => (hπ' i).trans (hπ _)⟩, L ∪ L'',
      hL.union hL'', Ψ, σ'.trans σ, fun i => (hσ' i).trans ?_⟩
    simp only [range_comp, image_image, Equiv.trans_apply, Diffeomorph.coe_trans, comp_apply]
    refine image_congr fun x _ => ?_
    rw [(hΨ x).1]
    exact (hΦ'' 1 (e (Φ.map 1 x)) (Φ.map 1 x) (he _).symm).symm

/-- The circles of each family of a balanced diagram can be renumbered. -/
theorem exists_renumbered (D : BalancedDiagram γ) {n : ℕ} (σ τ : Fin n ≃ Fin D.size) :
    ∃ (E : BalancedDiagram γ) (h : E.size = n), range E.inclusion = range D.inclusion ∧
      (∀ i, E.lowerInM i = D.lowerInM (σ (Fin.cast h i))) ∧
      ∀ i, E.upperInM i = D.upperInM (τ (Fin.cast h i)) := by
  obtain ⟨hw, hf, ⟨ha, hb, hab⟩, hzero, hlz, huz, hlev, hinc, hbd⟩ := D.isGradientLike
  have hl : Manifold3.circleSet (D.lower ∘ σ) = Manifold3.circleSet D.lower :=
    σ.surjective.iUnion_comp fun i => range (D.lower i)
  have hu : Manifold3.circleSet (D.upper ∘ τ) = Manifold3.circleSet D.upper :=
    τ.surjective.iUnion_comp fun i => range (D.upper i)
  refine ⟨{ D with
    size := n
    lower := D.lower ∘ σ
    upper := D.upper ∘ τ
    lowerZero := D.lowerZero ∘ σ
    upperZero := D.upperZero ∘ τ
    isGradientLike := ⟨hw, hf, ⟨ha.comp σ.injective, hb.comp τ.injective, by
      rwa [σ.surjective.range_comp, τ.surjective.range_comp]⟩, fun q => by
      rw [σ.surjective.range_comp, τ.surjective.range_comp]; exact hzero q,
      fun i => hlz _, fun j => huz _, hlev, hinc, hbd⟩
    lower_isSmoothEmbedding := fun i => D.lower_isSmoothEmbedding _
    upper_isSmoothEmbedding := fun j => D.upper_isSmoothEmbedding _
    range_lower := fun i => D.range_lower _
    range_upper := fun j => D.range_upper _
    transverse := fun i j s t => D.transverse _ _ s t
    lower_reaches := fun p hp => by rw [hl] at hp ⊢; exact D.lower_reaches p hp
    upper_reaches := fun p hp => by rw [hu] at hp ⊢; exact D.upper_reaches p hp }, rfl, rfl,
    fun i => rfl, fun i => rfl⟩

/-- **Diagrams with one surface are joined** when the families of the second are realised, first
the lower one from the first diagram, then the upper one from every diagram on the surface: a
chain of moves ends at the second diagram with its circles renumbered. -/
theorem exists_joined_of_realises {D D' : BalancedDiagram γ}
    {δ : Fin D'.size → Circle → D.Surface} (hδ : ∀ j, D.inclusion ∘ δ j = D'.lowerInM j)
    (hδc : Slides.IsCompleteSystem δ)
    (hlow : Realises (fun E => E.lower) (fun E => E.upper) D δ)
    (hupp : ∀ E : BalancedDiagram γ, range E.inclusion = range D.inclusion →
      ∃ ε : Fin D'.size → Circle → E.Surface, (∀ j, E.inclusion ∘ ε j = D'.upperInM j) ∧
        Slides.IsCompleteSystem ε ∧ Realises (fun E => E.upper) (fun E => E.lower) E ε)
    (h : range D'.inclusion = range D.inclusion) :
    ∃ D'' : BalancedDiagram γ,
      Relation.ReflTransGen (fun A B : BalancedDiagram γ => A.IsIsotopy B ∨ A.IsHandleslide B)
        D D'' ∧ range D''.inclusion = range D'.inclusion ∧
        ∃ σ τ : Fin D''.size ≃ Fin D'.size, ∀ i,
          D''.lowerInM i = D'.lowerInM (σ i) ∧ D''.upperInM i = D'.upperInM (τ i) := by
  obtain ⟨D₁, hm₁, hr₁, -, L, -, Φ, σ₁, hσ₁⟩ := hlow
  obtain ⟨ε, hε, hεc, D₂, hm₂, hr₂, ⟨π, hπ⟩, L', -, Φ', τ, hτ⟩ := hupp D₁ hr₁
  obtain ⟨E, hE, hrE, hEl, hEu⟩ := D'.exists_renumbered (π.trans σ₁) τ
  have hiso : D₂.IsIsotopy E := by
    refine ⟨hE, (hrE.trans h).trans (hr₁.symm.trans hr₂.symm), ?_, ?_⟩
    · rw [hr₂, hr₁]
      refine isCircleIsotopy_of_ambientIsotopy D.isEmbedding Φ
        (δ := fun i => δ ((π.trans σ₁) i)) (fun i => (hδc.isSmoothEmbedding _).isEmbedding)
        (hδc.disjoint.comp_of_injective (Equiv.injective _)) (fun i => ?_) fun i => ?_
      · rw [lowerInM, range_comp]
        exact (hπ i).trans (hσ₁ (π i))
      · show range (E.lowerInM (Fin.cast hE.symm i)) = _
        rw [hEl, ← range_comp, hδ]
        simp
    · rw [hr₂]
      refine isCircleIsotopy_of_ambientIsotopy D₁.isEmbedding Φ'
        (δ := fun i => ε (τ i)) (fun i => (hεc.isSmoothEmbedding _).isEmbedding)
        (hεc.disjoint.comp_of_injective τ.injective) (fun i => ?_) fun i => ?_
      · rw [upperInM, range_comp]
        exact hτ i
      · show range (E.upperInM (Fin.cast hE.symm i)) = _
        rw [hEu, ← range_comp, hε]
        simp
  exact ⟨E, (hm₁.trans hm₂).tail (Or.inl hiso), hrE, (finCongr hE).trans (π.trans σ₁),
    (finCongr hE).trans τ, fun i => ⟨hEl i, hEu i⟩⟩

end BalancedDiagram

end Sutured

end
