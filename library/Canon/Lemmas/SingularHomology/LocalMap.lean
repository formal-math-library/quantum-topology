/-
Maps of local homology induced by injective maps, and locally consistent families under open
embeddings.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily

/-!
# Maps of local homology

An injective continuous map `f : W → X` sends the complement of a point `x` into the complement
of `f x`, so it induces maps `H_i(W | x; R) → H_i(X | f x; R)` of local homology.  For an open
embedding into a space with closed points these maps are bijective, and locally consistent
families of classes (`AlgebraicTopology.IsLocallyConsistent`) can be carried forward and pulled
back along it.

## Main definitions

* `AlgebraicTopology.homologyAlong.map R f hf hi x i`: the map
  `f_* : H_i(W | x; R) → H_i(X | f x; R)`.

## Main results

* `AlgebraicTopology.relativeHomology.map_map_eq_map_map`: two composites of maps of pairs with
  the same underlying map induce the same map of relative homology.
* `AlgebraicTopology.homologyAlong.map_map`, `AlgebraicTopology.homologyAlong.map_eq_of_eq_id`:
  functoriality.
* `AlgebraicTopology.homologyAlong.bijective_map`: an open embedding into a space with closed
  points induces bijections of local homology.
* `AlgebraicTopology.IsLocallyConsistent.exists_of_map_eq`: a family which an open embedding
  carries to the values of a family of the target is locally consistent at the image points as
  soon as the family of the source is.
* `AlgebraicTopology.IsLocallyConsistent.of_map_eq`: a family of the source which an open
  embedding into a regular space carries to a locally consistent family is locally consistent.
* `AlgebraicTopology.IsLocallyConsistent.eq_of_eqOn_dense`: two locally consistent families on a
  manifold which agree on a dense set are equal.
* `AlgebraicTopology.homologyAlong.exists_map_eq`: every family of the target is the image of a
  family of the source.
-/

open CategoryTheory Set Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Square

variable {X Y₁ Y₂ Z : Type u} [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  [TopologicalSpace Z]

/-- Two composites of maps of pairs with the same underlying continuous map induce the same map
of relative homology, on classes. -/
theorem relativeHomology.map_map_eq_map_map {A B : Set X} {A₁ B₁ : Set Y₁} {A₂ B₂ : Set Y₂}
    {A' B' : Set Z} (f₁ : C(X, Y₁)) (g₁ : C(Y₁, Z)) (f₂ : C(X, Y₂)) (g₂ : C(Y₂, Z))
    (hfg : g₁.comp f₁ = g₂.comp f₂) (h : B ⊆ A) (h₁ : B₁ ⊆ A₁) (h₂ : B₂ ⊆ A₂) (h' : B' ⊆ A')
    (hA₁ : MapsTo f₁ A A₁) (hB₁ : MapsTo f₁ B B₁) (hA₁' : MapsTo g₁ A₁ A')
    (hB₁' : MapsTo g₁ B₁ B') (hA₂ : MapsTo f₂ A A₂) (hB₂ : MapsTo f₂ B B₂)
    (hA₂' : MapsTo g₂ A₂ A') (hB₂' : MapsTo g₂ B₂ B') (n : ℕ)
    (α : relativeHomology R A B h n) :
    (relativeHomology.map R g₁ h₁ h' hA₁' hB₁' n).hom
        ((relativeHomology.map R f₁ h h₁ hA₁ hB₁ n).hom α) =
      (relativeHomology.map R g₂ h₂ h' hA₂' hB₂' n).hom
        ((relativeHomology.map R f₂ h h₂ hA₂ hB₂ n).hom α) := by
  have e₁ := relativeHomology.map_comp R f₁ g₁ h h₁ h' hA₁ hB₁ hA₁' hB₁' n
  have e₂ := relativeHomology.map_comp R f₂ g₂ h h₂ h' hA₂ hB₂ hA₂' hB₂' n
  have e := relativeHomology.map_congr R hfg h h' (hA₁'.comp hA₁) (hB₁'.comp hB₁)
    (hA₂'.comp hA₂) (hB₂'.comp hB₂) n
  exact congrArg (fun φ => φ.hom α) (e₁.symm.trans (e.trans e₂))

end Square

section Map

variable {W X Y : Type u} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `f_* : H_i(W | x; R) → H_i(X | f x; R)` induced on the local homology at a point `x`
by an injective continuous map `f : W → X`: such a map sends the complement of `x` into the
complement of `f x`, and `f_*` is the induced map of the relative singular homology of the pairs
`(W, W ∖ {x})` and `(X, X ∖ {f x})`. -/
noncomputable def homologyAlong.map (f : W → X) (hf : Continuous f) (hi : Function.Injective f)
    (x : W) (i : ℕ) : homologyAlong R ({x} : Set W) i ⟶ homologyAlong R ({f x} : Set X) i :=
  relativeHomology.map R (⟨f, hf⟩ : C(W, X)) (subset_univ ({x}ᶜ : Set W))
    (subset_univ ({f x}ᶜ : Set X)) (mapsTo_univ _ _) (fun _ hy h => hy (hi h)) i

/-- The maps of local homology compose. -/
theorem homologyAlong.map_map (f : W → X) (hf : Continuous f) (hfi : Function.Injective f)
    (g : X → Y) (hg : Continuous g) (hgi : Function.Injective g) (x : W) (i : ℕ)
    (α : homologyAlong R ({x} : Set W) i) :
    (homologyAlong.map R g hg hgi (f x) i).hom ((homologyAlong.map R f hf hfi x i).hom α) =
      (homologyAlong.map R (g ∘ f) (hg.comp hf) (hgi.comp hfi) x i).hom α :=
  (congrArg (fun φ => φ.hom α) (relativeHomology.map_comp R (⟨f, hf⟩ : C(W, X))
    (⟨g, hg⟩ : C(X, Y)) (subset_univ ({x}ᶜ : Set W)) (subset_univ ({f x}ᶜ : Set X))
    (subset_univ ({g (f x)}ᶜ : Set Y)) (mapsTo_univ _ _) (fun _ hy h => hy (hfi h))
    (mapsTo_univ _ _) (fun _ hy h => hy (hgi h)) i)).symm

/-- A map which is the identity induces the identity of local homology: it carries each value of
a family of classes to the value at the image point. -/
theorem homologyAlong.map_eq_of_eq_id (f : X → X) (hf : Continuous f)
    (hi : Function.Injective f) (hid : ∀ x, f x = x) {i : ℕ}
    (ν : ∀ x : X, homologyAlong R ({x} : Set X) i) (x : X) :
    (homologyAlong.map R f hf hi x i).hom (ν x) = ν (f x) := by
  obtain rfl : f = id := funext hid
  exact congrArg (fun φ => φ.hom (ν x)) (relativeHomology.map_id R (subset_univ ({x}ᶜ : Set X))
    (mapsTo_univ _ _) (fun _ hy => hy) i)

/-- **Local homology is carried by open embeddings.**  An open embedding `g : W → X` into a space
with closed points induces bijections `H_i(W | w; R) → H_i(X | g w; R)`. -/
theorem homologyAlong.bijective_map [T1Space X] (g : W → X) (hg : IsOpenEmbedding g) (w : W)
    (i : ℕ) :
    Function.Bijective (homologyAlong.map R g hg.continuous hg.injective w i).hom :=
  homologyAlong.bijective_map_singleton_of_isOpenEmbedding R (⟨g, hg.continuous⟩ : C(W, X)) hg w
    isClosed_singleton (fun _ hy h => hy (hg.injective h)) i

end Map

section Family

variable {R} {W X : Type u} [TopologicalSpace W] [TopologicalSpace X] {i : ℕ}

/-- **A locally consistent family carried forward by an open embedding.**  Let `g : W → X` be an
open embedding, `μ` a locally consistent family of classes of `W` and `ν` a family of classes of
`X` with `g_* μ_w = ν_(g w)` for every point `w` of `W`.  Then every point `g w` has an open
neighbourhood in `X` with a class along it that restricts to the values of `ν`. -/
theorem IsLocallyConsistent.exists_of_map_eq (g : W → X) (hg : IsOpenEmbedding g)
    {μ : ∀ w : W, homologyAlong R ({w} : Set W) i} (hμ : IsLocallyConsistent R i μ)
    {ν : ∀ x : X, homologyAlong R ({x} : Set X) i}
    (hμν : ∀ w, (homologyAlong.map R g hg.continuous hg.injective w i).hom (μ w) = ν (g w))
    (w : W) :
    ∃ U : Set X, IsOpen U ∧ g w ∈ U ∧ ∃ z : homologyAlong R U i,
      ∀ y (hy : y ∈ U), (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom z = ν y := by
  obtain ⟨U, hU, hwU, z, hz⟩ := hμ w
  have hm : MapsTo (⟨g, hg.continuous⟩ : C(W, X)) Uᶜ (g '' U)ᶜ := by
    rintro v hv ⟨u, hu, huv⟩
    exact hv (hg.injective huv ▸ hu)
  refine ⟨g '' U, hg.isOpenMap _ hU, mem_image_of_mem g hwU,
    (relativeHomology.map R (⟨g, hg.continuous⟩ : C(W, X)) (subset_univ Uᶜ)
      (subset_univ (g '' U)ᶜ) (mapsTo_univ _ _) hm i).hom z, fun y hy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hy
  rw [← hμν u, ← hz u hu]
  exact relativeHomology.map_map_eq_map_map R (⟨g, hg.continuous⟩ : C(W, X))
    (ContinuousMap.id X) (ContinuousMap.id W) (⟨g, hg.continuous⟩ : C(W, X)) rfl _ _ _ _ _ _ _ _
    _ _ _ _ i z

/-- **A locally consistent family carried forward by a homeomorphism.**  If a surjective open
embedding `g : W → X` carries the values of a locally consistent family `μ` of `W` to the values
of a family `ν` of `X`, then `ν` is locally consistent. -/
theorem IsLocallyConsistent.of_map_eq_of_surjective (g : W → X) (hg : IsOpenEmbedding g)
    (hs : Function.Surjective g) {μ : ∀ w : W, homologyAlong R ({w} : Set W) i}
    (hμ : IsLocallyConsistent R i μ) {ν : ∀ x : X, homologyAlong R ({x} : Set X) i}
    (hμν : ∀ w, (homologyAlong.map R g hg.continuous hg.injective w i).hom (μ w) = ν (g w)) :
    IsLocallyConsistent R i ν := by
  intro x
  obtain ⟨w, rfl⟩ := hs x
  exact hμ.exists_of_map_eq g hg hμν w

/-- **A locally consistent family pulled back along an open embedding.**  Let `g : W → X` be an
open embedding into a regular space with closed points, `ν` a locally consistent family of
classes of `X` and `μ` a family of classes of `W` with `g_* μ_w = ν_(g w)` for every point `w`.
Then `μ` is locally consistent: a class of `X` along a small closed neighbourhood inside the
range of `g` comes from `W` by excision. -/
theorem IsLocallyConsistent.of_map_eq [T1Space X] [RegularSpace X] (g : W → X)
    (hg : IsOpenEmbedding g) {ν : ∀ x : X, homologyAlong R ({x} : Set X) i}
    (hν : IsLocallyConsistent R i ν) {μ : ∀ w : W, homologyAlong R ({w} : Set W) i}
    (hμν : ∀ w, (homologyAlong.map R g hg.continuous hg.injective w i).hom (μ w) = ν (g w)) :
    IsLocallyConsistent R i μ := by
  intro w₀
  obtain ⟨U, hU, hgU, z, hz⟩ := hν (g w₀)
  have hmem : U ∩ range g ∈ 𝓝 (g w₀) :=
    Filter.inter_mem (hU.mem_nhds hgU) (hg.isOpen_range.mem_nhds (mem_range_self w₀))
  obtain ⟨A, ⟨hA, hAcl⟩, hAsub⟩ := (closed_nhds_basis (g w₀)).mem_iff.1 hmem
  have hAU : A ⊆ U := fun a ha => (hAsub ha).1
  have hAg : A ⊆ range g := fun a ha => (hAsub ha).2
  have hm : MapsTo (⟨g, hg.continuous⟩ : C(W, X)) (g ⁻¹' A)ᶜ Aᶜ := fun _ hw => hw
  have hiso := relativeHomology.isIso_map_of_isOpenEmbedding R (⟨g, hg.continuous⟩ : C(W, X)) hg
    hAcl hAg rfl hm i
  obtain ⟨z', hz'⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map R
    (⟨g, hg.continuous⟩ : C(W, X)) (subset_univ (g ⁻¹' A)ᶜ) (subset_univ Aᶜ) (mapsTo_univ _ _)
    hm i)).2 ((homologyAlong.restrict R hAU i).hom z)
  refine ⟨interior (g ⁻¹' A), isOpen_interior,
    mem_interior_iff_mem_nhds.2 (hg.continuous.continuousAt.preimage_mem_nhds hA),
    (homologyAlong.restrict R interior_subset i).hom z', fun w hw => ?_⟩
  have hwA : g w ∈ A := (interior_subset hw : w ∈ g ⁻¹' A)
  apply (homologyAlong.bijective_map R g hg w i).1
  rw [hμν w, ← hz (g w) (hAU hwA), homologyAlong.restrict_restrict,
    ← homologyAlong.restrict_restrict R hAU (singleton_subset_iff.2 hwA), ← hz']
  exact relativeHomology.map_map_eq_map_map R (ContinuousMap.id W)
    (⟨g, hg.continuous⟩ : C(W, X)) (⟨g, hg.continuous⟩ : C(W, X)) (ContinuousMap.id X) rfl _ _ _
    _ _ _ _ _ _ _ _ _ i z'

/-- **Locally consistent families are determined on a dense set.**  On a Hausdorff space in which
every point lies in the domain of a chart with values in a finite-dimensional real normed space,
two locally consistent families of local homology classes which agree at the points of a dense
set agree at every point. -/
theorem IsLocallyConsistent.eq_of_eqOn_dense [T2Space X] {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X E, x ∈ e.source)
    {μ ν : ∀ x : X, homologyAlong R ({x} : Set X) i} (hμ : IsLocallyConsistent R i μ)
    (hν : IsLocallyConsistent R i ν) {D : Set X} (hD : Dense D) (h : ∀ y ∈ D, μ y = ν y)
    (x : X) : μ x = ν x := by
  obtain ⟨e, he⟩ := hchart x
  obtain ⟨U₁, hU₁, hx₁, z₁, hz₁⟩ := hμ x
  obtain ⟨U₂, hU₂, hx₂, z₂, hz₂⟩ := hν x
  have hmem : {y | y ∈ U₁ ∧ y ∈ U₂ ∧ ∀ (hy₁ : y ∈ U₁) (hy₂ : y ∈ U₂),
      ((homologyAlong.restrict R (singleton_subset_iff.2 hy₁) i).hom z₁ =
          (homologyAlong.restrict R (singleton_subset_iff.2 hy₂) i).hom z₂ ↔
        (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds (hU₁.mem_nhds hx₁)))
            i).hom z₁ =
          (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds (hU₂.mem_nhds hx₂)))
            i).hom z₂)} ∈ 𝓝 x := by
    filter_upwards [homologyAlong.eventually_restrict_eq_iff R e he (hU₁.mem_nhds hx₁)
      (hU₂.mem_nhds hx₂) z₁ z₂, hU₁.mem_nhds hx₁, hU₂.mem_nhds hx₂] with y hy h1 h2
    exact ⟨h1, h2, hy⟩
  obtain ⟨y, hyD, hy₁, hy₂, hy⟩ := hD.inter_nhds_nonempty hmem
  rw [← hz₁ x hx₁, ← hz₂ x hx₂]
  refine (hy hy₁ hy₂).1 ?_
  rw [hz₁ y hy₁, hz₂ y hy₂]
  exact h y hyD

/-- Every family of classes of the target of an open embedding `g : W → X` into a space with
closed points is the image of a family of classes of the source. -/
theorem homologyAlong.exists_map_eq [T1Space X] (g : W → X) (hg : IsOpenEmbedding g)
    (ν : ∀ x : X, homologyAlong R ({x} : Set X) i) :
    ∃ μ : ∀ w : W, homologyAlong R ({w} : Set W) i,
      ∀ w, (homologyAlong.map R g hg.continuous hg.injective w i).hom (μ w) = ν (g w) :=
  ⟨fun w => ((homologyAlong.bijective_map R g hg w i).2 (ν (g w))).choose,
    fun w => ((homologyAlong.bijective_map R g hg w i).2 (ν (g w))).choose_spec⟩

/-- An open embedding into a space with closed points carries free generators of the local
homology to free generators, and back. -/
theorem homologyAlong.bijective_smul_map_iff [T1Space X] (g : W → X) (hg : IsOpenEmbedding g)
    (w : W) (α : homologyAlong R ({w} : Set W) i) :
    (Function.Bijective fun r : R =>
        r • (homologyAlong.map R g hg.continuous hg.injective w i).hom α) ↔
      Function.Bijective fun r : R => r • α :=
  bijective_smul_apply_iff _ (homologyAlong.bijective_map R g hg w i) α

end Family

end AlgebraicTopology
