/-
Gluing manifolds built from matching parts of blueprints.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintStars
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps

/-!
# Matching parts

If homeomorphisms of cores with matching labels and pairs extend to the built manifolds, so does a
homeomorphism of parts of two cores whose blueprints are what remains outside the other labels.

## Main results

* `LowDimensionalTopology.Blueprint.nonempty_homeomorph_of_parts`.
-/

open AlgebraicTopology Set Topology Function
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {n : ℕ}
  {O : singularChain M n → M → Prop} {P : singularChain N n → N → Prop}

/-- The inverse of a map that keeps the orientations keeps them. -/
theorem mapsOrientation_of_inverse (hO : IsOrientation O) (hP : IsOrientation P) {f : C(M, N)}
    {g : C(N, M)} (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (h : MapsOrientation f O P) :
    MapsOrientation g P O := fun z y hz => by
  obtain ⟨A, hA, z₀, -, hz₀⟩ := hO.exists_nhds (g y)
  have h0 := hz₀ _ (mem_of_mem_nhds hA)
  have h1 := h z₀ _ h0
  rw [hfg] at h1
  have h2 := (hP.homologousRel h1 hz).singularChainPush_compl
    (f := g) (LeftInverse.injective hfg)
  rw [image_singleton, ← singularChainPush_comp,
    show g.comp f = ContinuousMap.id M from ContinuousMap.ext hgf] at h2
  have hid : singularSimplexMap n (ContinuousMap.id M) = id :=
    funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
  rw [singularChainPush, Finsupp.lmapDomain_apply, hid, Finsupp.mapDomain_id] at h2
  exact hO.of_homologousRel h0 h2

namespace Blueprint

variable {ι κ X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Gluing: a homeomorphism of cores with one sign and matching labels and pairs gives one of
the built manifolds. -/
abbrev Glues (hX : IsTopologicalManifoldWithBoundary 3 X)
    (O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop) (col : ι → Set X)
    (hY : IsTopologicalManifoldWithBoundary 3 Y)
    (O' : singularChain (manifoldInterior 3 Y) 3 → manifoldInterior 3 Y → Prop)
    (col' : κ → Set Y) : Prop :=
  ∀ (K L V W : Type) [TopologicalSpace K] [TopologicalSpace L] [Finite V] [Finite W]
    (P : Blueprint K V ι) (Q : Blueprint L W κ) (h : K ≃ₜ L) (σ : V ≃ W) (e : ℤˣ),
    P.IsProper → Q.IsProper → P.IsBuilt hX O col → Q.IsBuilt hY O' col' →
      HasOrientationSign (interiorMap h) P.orient Q.orient e →
      (∀ v, h '' P.vert v = Q.vert (σ v)) → Q.edges = P.edges.map (Prod.map σ σ) →
        Nonempty (X ≃ₜ Y)

variable {K K₁ V V₁ : Type} [TopologicalSpace K] [TopologicalSpace K₁]

/-- The part of a blueprint as a space. -/
def IsPart.homeomorph {P : Blueprint K V ι} {P₁ : Blueprint K₁ V₁ ι} {j : C(K₁, K)} {w : V₁ → V}
    {B : V → Set K} {S : Set V} (h : IsPart P P₁ j w B S) : K₁ ≃ₜ ↥(⋃ b ∈ S, B b)ᶜ :=
  h.isOpenEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)

/-- It is the given map. -/
theorem IsPart.coe_homeomorph {P : Blueprint K V ι} {P₁ : Blueprint K₁ V₁ ι} {j : C(K₁, K)}
    {w : V₁ → V} {B : V → Set K} {S : Set V} (h : IsPart P P₁ j w B S) (x : K₁) :
    (h.homeomorph x : K) = j x := rfl

/-- The part keeps the orientation. -/
theorem IsPart.mapsOrientation {P : Blueprint K V ι} {P₁ : Blueprint K₁ V₁ ι} {j : C(K₁, K)}
    {w : V₁ → V} {B : V → Set K} {S : Set V} (h : IsPart P P₁ j w B S)
    (hS : IsOpen (⋃ b ∈ S, B b)ᶜ) :
    MapsOrientation (interiorMap h.homeomorph) P₁.orient
      (pullbackOrientation (subInteriorMap hS) P.orient) :=
  mapsOrientation_pullback (isOpenEmbedding_subInteriorMap hS).injective
    (hasOrientationSign_one_iff.1 (h.sign _ fun _ => rfl))

variable {L L₁ W W₁ : Type} [TopologicalSpace L] [TopologicalSpace L₁] [Finite V₁] [Finite W₁]

/-- **Manifolds built from matching parts are homeomorphic.** -/
theorem nonempty_homeomorph_of_parts {hX : IsTopologicalManifoldWithBoundary 3 X}
    {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}
    {hY : IsTopologicalManifoldWithBoundary 3 Y}
    {O' : singularChain (manifoldInterior 3 Y) 3 → manifoldInterior 3 Y → Prop} {col' : κ → Set Y}
    (hglue : Glues hX O col hY O' col')
    {P : Blueprint K V ι} {P₁ : Blueprint K₁ V₁ ι} {j : C(K₁, K)} {w : V₁ → V} {B : V → Set K}
    {S : Set V} (hpP : IsPart P P₁ j w B S) (hP₁ : P₁.IsProper) (hbP : P₁.IsBuilt hX O col)
    {Q : Blueprint L W κ} {Q₁ : Blueprint L₁ W₁ κ} {j' : C(L₁, L)} {w' : W₁ → W} {B' : W → Set L}
    {T : Set W} (hpQ : IsPart Q Q₁ j' w' B' T) (hQ₁ : Q₁.IsProper) (hbQ : Q₁.IsBuilt hY O' col')
    (hQ : Q.IsProper) (hS : IsOpen (⋃ b ∈ S, B b)ᶜ) (hT : IsOpen (⋃ b ∈ T, B' b)ᶜ)
    (h : ↥(⋃ b ∈ S, B b)ᶜ ≃ₜ ↥(⋃ b ∈ T, B' b)ᶜ) {e : ℤˣ}
    (hsign : HasOrientationSign (interiorMap h) (pullbackOrientation (subInteriorMap hS) P.orient)
      (pullbackOrientation (subInteriorMap hT) Q.orient) e)
    (f : V → W) (hf : BijOn f Sᶜ Tᶜ)
    (hvert : ∀ v ∉ S, ∀ x, (h x : L) ∈ Q.vert (f v) ↔ (x : K) ∈ P.vert v)
    (hedges : Q₁.edges.map (Prod.map w' w') =
      (P₁.edges.map (Prod.map w w)).map (Prod.map f f)) : Nonempty (X ≃ₜ Y) := by
  have hget : ∀ v : V₁, ∃ u : W₁, w' u = f (w v) := fun v =>
    hpQ.range_label.ge (hf.mapsTo (hpP.range_label.le ⟨v, rfl⟩))
  choose g hg using hget
  have hginj : Injective g := fun a b e => hpP.injective (hf.injOn (hpP.range_label.le ⟨a, rfl⟩)
    (hpP.range_label.le ⟨b, rfl⟩) (by rw [← hg a, ← hg b, e]))
  have hgsurj : Surjective g := fun u => by
    obtain ⟨v, hv, e⟩ := hf.surjOn (hpQ.range_label.le ⟨u, rfl⟩)
    obtain ⟨a, rfl⟩ := hpP.range_label.ge hv
    exact ⟨a, hpQ.injective ((hg a).trans e)⟩
  let k : K₁ ≃ₜ L₁ := (hpP.homeomorph.trans h).trans hpQ.homeomorph.symm
  have hk : ∀ x, j' (k x) = (h (hpP.homeomorph x) : L) := fun x => by
    rw [← hpQ.coe_homeomorph]
    exact congrArg Subtype.val (hpQ.homeomorph.apply_symm_apply _)
  have := hQ.isManifold.t2Space
  have hsym : MapsOrientation (interiorMap hpQ.homeomorph.symm)
      (pullbackOrientation (subInteriorMap hT) Q.orient) Q₁.orient :=
    mapsOrientation_of_inverse (f := interiorMap hpQ.homeomorph) hQ₁.isOrientation
      (hQ.isOrientation.pullback (isOpenEmbedding_subInteriorMap hT).isLocalHomeomorph)
      (fun x => Subtype.ext (hpQ.homeomorph.symm_apply_apply (x : L₁)))
      (fun x => Subtype.ext (hpQ.homeomorph.apply_symm_apply (x : ↥(⋃ b ∈ T, B' b)ᶜ)))
      (hpQ.mapsOrientation hT)
  have hksign : HasOrientationSign (interiorMap k) P₁.orient Q₁.orient e := by
    have h1 := ((hasOrientationSign_one_iff.2 (hpP.mapsOrientation hS)).comp hsign).comp
      (hasOrientationSign_one_iff.2 hsym)
    rw [one_mul, mul_one] at h1
    rwa [interiorMap_trans, interiorMap_trans]
  refine hglue K₁ L₁ V₁ W₁ P₁ Q₁ k (Equiv.ofBijective g ⟨hginj, hgsurj⟩) e hP₁ hQ₁ hbP hbQ
    hksign (fun v => ?_) ?_
  · show k '' P₁.vert v = Q₁.vert (g v)
    ext y
    obtain ⟨x, rfl⟩ := k.surjective y
    rw [k.injective.mem_set_image, hpQ.vert_eq, hpP.vert_eq, mem_preimage, mem_preimage, hk, hg,
      hvert _ (hpP.range_label.le ⟨v, rfl⟩), hpP.coe_homeomorph]
  · refine Multiset.map_injective (hpQ.injective.prodMap hpQ.injective) ?_
    rw [hedges, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => Prod.ext (hg x.1).symm (hg x.2).symm

end Blueprint

end LowDimensionalTopology
