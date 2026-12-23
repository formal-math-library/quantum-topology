/-
The Torelli group of a surface with one boundary circle as a group of automorphisms.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.ModEquiv
import Canon.Lemmas.StableMappingClass.Kernel.GenusThree.Span
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Rigidity
import Canon.Surface.JohnsonHomomorphism.Proofs.TauGlue
import Canon.Surface.Torelli

/-!
# The Torelli group in a marking

Let `S` be a surface of genus `g` with one boundary circle.  Its fundamental group at a point
of the circle is free on `a i`, `b i`, the circle being the product of the commutators
`⁅a i, b i⁆`, and the mapping class group is the group of the automorphisms that fix this word.
The Torelli group, of the classes that act trivially on `H₁(S; ℤ)`, corresponds to the
automorphisms that fix the word and all exponent vectors.

## Main results

* `Published3.Links.WordTorelli.exists_torelliEquiv`: the isomorphism with the word Torelli group.
* `Published3.Links.WordTorelli.exists_map_torelli_eq_torelliThree`: in genus three, inside the
  stabiliser of the word.
-/

open CategoryTheory AlgebraicTopology
open Set Function FundamentalGroup StableMappingClass
open scoped Manifold ContDiff
open Surface (Mod diffeoGroup surfaceRelator torelli torelliGroup homologyAction)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Johnson (wordTorelli)

noncomputable section

namespace Published3.Links.WordTorelli

section Empty

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- Without marked points the action on the homology of the complement is the action on the
homology of the surface. -/
private theorem homologyAction_empty_iff (f : diffeoGroup o (∅ : Set S)) :
    homologyAction o ∅ f = 𝟙 _ ↔
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S))) = 𝟙 _ := by
  let i : TopCat.of ↥(∅ : Set S)ᶜ ≅ .of S :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ S))
  have hsq : TopCat.ofHom (Homeomorph.complRestrict (f : S ≃ₜ S) f.2.2) ≫ i.hom =
      i.hom ≫ TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)) := rfl
  have h := congrArg ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map hsq
  rw [Functor.map_comp, Functor.map_comp] at h
  unfold homologyAction
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · rw [hf, Category.id_comp] at h
    exact (cancel_epi _).1 (h.symm.trans (Category.comp_id _).symm)
  · rw [hf, Category.comp_id] at h
    exact (cancel_mono _).1 (h.trans (Category.id_comp _).symm)

/-- Without marked points the Torelli group is the kernel of the action on the homology of the
surface. -/
theorem torelli_empty : torelli o (∅ : Set S) = torelliGroup o := by
  ext φ
  constructor
  · rintro ⟨f, rfl, hf⟩
    exact Aut.ext ((homologyAction_empty_iff o f).1 hf)
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact fun hf => ⟨f, rfl, (homologyAction_empty_iff o f).2 (congrArg Iso.hom hf)⟩

end Empty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}

/-- A diffeomorphism that is the identity near the boundary circle and keeps the loops at one of its
points keeps all paths between its points. -/
private theorem keepsPaths [CompactSpace S] {c : C(Circle, S)} (hc : range c = (𝓡∂ 2).boundary S)
    (hc1 : c 1 ∈ (𝓡∂ 2).boundary S) {k : nearFixing o}
    (hk : boundaryAction (o := o) hc1 (DiscFilling.classHom o k) = 1) :
    StatementNotions.OpenModuli.KeepsPaths (k : S ≃ₜ S) := by
  have harc : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ u : Path (c 1) x, ∀ t, (k : S ≃ₜ S) (u t) = u t := by
    rintro x hx
    obtain ⟨z, rfl⟩ := hc.ge hx
    exact ⟨(PathConnectedSpace.somePath 1 z).map c.continuous,
      fun t => k.2.1.1.2 _ (hc.le ⟨_, rfl⟩)⟩
  intro x hx y hy hkx hky P
  obtain ⟨u, hu⟩ := harc x hx
  obtain ⟨v, hv⟩ := harc y hy
  have h1 := k.2.1.1.2 _ hc1
  have hA := mapClass_eq_self ((k : S ≃ₜ S) : C(S, S)) u hu h1 hkx
  have hB := mapClass_eq_self ((k : S ≃ₜ S) : C(S, S)) v hv h1 hky
  generalize Path.Homotopic.Quotient.mk u = A at hA
  generalize Path.Homotopic.Quotient.mk v = B at hB
  have h : mapClass ((k : S ≃ₜ S) : C(S, S)) h1 h1 ((A.trans P).trans B.symm) =
      (A.trans P).trans B.symm :=
    congrArg toPath ((mapOfEq_eq_mapClass _ h1 _).symm.trans
      (DFunLike.congr_fun hk (fromPath ((A.trans P).trans B.symm))))
  rw [mapClass_trans _ h1 hky h1, mapClass_trans _ h1 hkx hky, mapClass_symm _ h1 hky, hA, hB] at h
  have h2 := congrArg (fun Q => A.symm.trans (Q.trans B)) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.symm_trans_trans] using h2

/-- In every genus a mapping class is determined by its action on the fundamental group at a point
of the boundary circle. -/
private theorem injective_markedAction_of_circle (hS : Surface.IsOfType S g 1 0) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) {G : Type*} [Group G] (μ : FundamentalGroup S x₀ ≃* G)
    {c : C(Circle, S)} (hc : c 1 = x₀) (hrange : range c = (𝓡∂ 2).boundary S) :
    Injective (markedAction (o := o) hx₀ μ) := by
  have := hS.t2Space
  have := hS.compactSpace
  subst hc
  refine (MulAut.congr μ).injective.comp ((injective_iff_map_eq_one _).2 fun φ hφ => ?_)
  obtain ⟨k, rfl⟩ := exists_mem_nearFixing_mk_eq φ
  exact (keepsPaths hrange hx₀ hφ).classHom_eq_one 0 hS

/-- **The Torelli group as automorphisms of a free group.**  Let `S` have genus `g` and one boundary
circle `c`, and let a marking take the class of `c` to the surface word.  Then the action of mapping
classes on the fundamental group is an isomorphism of the Torelli group of `S` with the group of
automorphisms that fix the surface word and every exponent vector. -/
theorem exists_torelliEquiv (hS : Surface.IsOfType S g 1 0) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Injective c)
    (hrange : range c = (𝓡∂ 2).boundary S)
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      surfaceRelator g) :
    ∃ e : torelli o (∅ : Set S) ≃* wordTorelli g,
      ∀ φ, (e φ : MulAut (FreeGroup (Fin g ⊕ Fin g))) =
        markedAction hx₀ μ (φ : Mod o (∅ : Set S)) := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have hr : (markedAction (o := o) hx₀ μ).range = wordStabilizer g := by
    rcases g.eq_zero_or_pos with rfl | hg
    · exact Subsingleton.elim _ _
    · exact range_markedAction hS hg hx₀ μ c hc hci hrange (ε := 1) (by simpa)
  have hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g :=
    fun φ => hr.le ⟨φ, rfl⟩
  exact ⟨(MulEquiv.subgroupCongr (torelli_empty o)).trans (MulEquiv.ofBijective _
    (Johnson.markedTorelli_bijective hx₀ hz
      (injective_markedAction_of_circle hS hx₀ μ hc hrange) hr.ge)), fun _ => rfl⟩

/-- **Genus three.**  A marking of a surface of genus three with one boundary circle identifies
the mapping class group with the stabiliser of the surface word, and the Torelli group with the
part of the stabiliser that fixes every exponent vector. -/
theorem exists_map_torelli_eq_torelliThree (hS : Surface.IsOfType S 3 1 0) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin 3 ⊕ Fin 3))
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Injective c)
    (hrange : range c = (𝓡∂ 2).boundary S)
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      surfaceRelator 3) :
    ∃ e : Mod o (∅ : Set S) ≃* wordStabilizer 3,
      (∀ φ, (e φ : MulAut (FreeGroup (Fin 3 ⊕ Fin 3))) = markedAction hx₀ μ φ) ∧
        (torelli o (∅ : Set S)).map e.toMonoidHom = Kernel.torelliThree := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  obtain ⟨e, he⟩ := exists_modEquiv (o := o) hS (by omega) hx₀ μ c hc hci hrange (ε := 1) (by simpa)
  have hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer 3 :=
    fun φ => he φ ▸ (e φ).2
  refine ⟨e, he, ?_⟩
  rw [torelli_empty]
  ext α
  obtain ⟨φ, rfl⟩ := e.surjective α
  rw [Kernel.torelliThree, Subgroup.mem_subgroupOf, he, ← Johnson.mem_torelliGroup_iff hx₀ hz]
  exact Subgroup.mem_map_iff_mem e.injective

end Published3.Links.WordTorelli
