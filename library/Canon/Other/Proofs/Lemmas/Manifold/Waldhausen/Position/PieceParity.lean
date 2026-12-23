import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.SpanningChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DeformToSubspace
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphereParity
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# The points enclosed by a piece and a sheet

A compact part of a surface that retracts from a neighbourhood carries a chain with boundary in its
frontier. Lifted into a covering without second homotopy in which the frontier lies on a sheet with
the group of the covering, it is homologous into the sheet, and the local class of the chain between
encloses a set of points that is locally constant off the part and the sheet, lies in a compact set
and off the boundary, and changes across the part.

## Main results

* `Canon.exists_pieceParity`
-/

noncomputable section

open Finsupp Set Filter Topology Function
open scoped Topology.Homotopy

namespace Canon

/-- A compact part `K` of a surface `T` with a retraction to it, lifted by `G` into a covering
without second homotopy so that its frontier `F` lies on a sheet `A` with the group of the covering,
encloses with the sheet a set of points which changes across every inner point of the part. -/
theorem exists_pieceParity {M X : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    [PathConnectedSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hπ₂ : ∀ x : X, Subsingleton (π_ 2 X x)) {T K F : Set M}
    (hT : IsTopologicalManifoldWithBoundary 2 T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hint : IsOpen (Subtype.val ⁻¹' (K \ F) : Set T))
    (hbd : ∀ y : T, y ∈ manifoldBoundary 2 T → (y : M) ∈ K → (y : M) ∈ F)
    {V : Set T} {r : C(V, T)} (hV : IsOpen V) (hKV : Subtype.val ⁻¹' K ⊆ V)
    (hrK : ∀ z, (r z : M) ∈ K) (hr : ∀ z : V, ((z : T) : M) ∈ K → r z = z)
    (hrF : ∀ z : V, ((z : T) : M) ∉ K \ F → (r z : M) ∈ F)
    {π : X → M} {G : M → X} (hG : ContinuousOn G K)
    (hπG : ∀ z ∈ K, π (G z) = z)
    {A : Set X} (hAc : IsClosed A) (hApc : IsPathConnected A) (hFA : ∀ z ∈ F, G z ∈ A)
    (hKA : ∀ z ∈ K \ F, G z ∉ A) {a : A}
    (hbij : Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a)) :
    ∃ D C : Set X, IsCompact C ∧ D ⊆ C \ manifoldBoundary 3 X ∧ Disjoint D (G '' K ∪ A) ∧
      (∀ x ∉ G '' K ∪ A, ∀ᶠ w in 𝓝 x, w ∈ D ↔ x ∈ D) ∧
      ∀ y ∈ K \ F, ∀ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), G y ∈ φ.source →
        (∀ x ∈ φ.source, x ∈ G '' K ∪ A ↔ φ x 0 = 0) →
        ∃ U ∈ 𝓝 (G y), ∀ v ∈ U, ∀ w ∈ U, 0 < φ v 0 → φ w 0 < 0 → (v ∈ D ↔ w ∉ D) := by
  have := hX.t2Space
  have := hT.t2Space
  set K' : Set T := Subtype.val ⁻¹' K with hK'def
  set F' : Set T := Subtype.val ⁻¹' F
  have hK' : IsCompact K' := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKT]
    exact hK
  obtain ⟨c, hc, hdc, hcn⟩ := hT.exists_chain_of_retraction (m := 0) (K := K') (F := F') hK' hV hKV
    (fun y hy => hbd y hy.1 hy.2) (by rwa [← preimage_sdiff]) r (fun z => hrK z)
    (fun z hz => hr z hz) fun z hz => hrF z hz
  -- the chain on the part itself
  obtain ⟨c₀, rfl⟩ := exists_pushTwisted_eq hc
  rw [← chainBoundary_pushTwisted] at hdc
  have hdc₀ := mem_twistedWithin_of_pushTwisted Subtype.val_injective hdc
  let f : C(K', X) := ⟨fun z => G (z : T), hG.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2⟩
  have hfinj : Injective f := fun z z' h => by
    have := congrArg π h
    simp only [f, ContinuousMap.coe_mk, hπG _ z.2, hπG _ z'.2] at this
    exact Subtype.ext (Subtype.ext this)
  have hfA : MapsTo f (Subtype.val ⁻¹' F' : Set K') A := fun z hz => hFA _ hz
  have hdĉ : chainBoundary X (ZMod 2) 1 (pushTwisted (ZMod 2) f 2 c₀) ∈
      twistedWithin (ZMod 2) A 1 := by
    rw [← chainBoundary_pushTwisted]
    exact pushTwisted_mem_within f hfA hdc₀
  obtain ⟨w, hw⟩ := exists_sub_boundary_mem_twistedWithin_of_piTwo hπ₂ hbij hApc a.2 subset_rfl hdĉ
  obtain ⟨a₀, ha₀⟩ := exists_pushTwisted_eq hw
  -- the closed set that carries the boundary
  set S' : Set X := G '' K ∪ A
  have hS' : IsClosed S' := ((hK.image_of_continuousOn hG).isClosed).union hAc
  let j : C(K', S') := ⟨fun z => ⟨f z, .inl (mem_image_of_mem G z.2)⟩, f.continuous.subtype_mk _⟩
  let i : C(A, S') := ⟨fun z => ⟨z, .inr z.2⟩, continuous_subtype_val.subtype_mk _⟩
  set d : TwistedChains S' (ZMod 2) 2 :=
    pushTwisted (ZMod 2) j 2 c₀ - pushTwisted (ZMod 2) i 2 a₀
  have he : chainBoundary X (ZMod 2) 2 w = pushTwisted (ZMod 2) (subtypeInclusion S') 2 d := by
    rw [map_sub, pushTwisted_pushTwisted, pushTwisted_pushTwisted,
      show (subtypeInclusion S').comp j = f from rfl,
      show (subtypeInclusion S').comp i = subtypeInclusion A from rfl, ha₀, sub_sub_cancel]
  obtain ⟨D, C, hC, hD, hdis, hloc, hflip⟩ := hX.exists_parity_set_of_boundary hS' he
  refine ⟨D, C, hC, hD, hdis, hloc, fun y hy φ hyφ hφ => ?_⟩
  have hyS : G y ∈ S' := .inl (mem_image_of_mem G hy.1)
  refine hflip φ hφ (G y) hyφ hyS fun hnull => ?_
  -- a null class there makes the chain on the part null there
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'
  let P' : Set K' := Subtype.val ⁻¹' (Subtype.val ⁻¹' (K \ F) : Set T)
  have hP' : IsOpen P' := hint.preimage continuous_subtype_val
  let y' : K' := ⟨⟨y, hKT hy.1⟩, hy.1⟩
  let ι : C(P', K') := subtypeInclusion P'
  have hι : IsOpenEmbedding ι := hP'.isOpenEmbedding_subtypeVal
  have hcyc : IsRelCycle ∅ {y'} c₀ := by
    rw [IsRelCycle, awayChains_empty_left]
    exact twistedWithin_mono (fun z hz (h : z = y') => hy.2 (by subst h; exact hz)) hdc₀
  rw [show ({y'} : Set K') = ι '' {⟨y', hy⟩} from by rw [image_singleton]; rfl] at hcyc
  obtain ⟨z, hz, hcz⟩ := exists_pushTwisted_isRelNull_sub ι hι
    (by rw [image_singleton]; exact isClosed_singleton) hcyc
  rw [preimage_empty] at hz
  rw [image_singleton] at hcz
  have hjinj : Injective j := fun u v h => hfinj (congrArg Subtype.val h)
  have hji : IsOpenEmbedding (j.comp ι) := by
    refine ⟨((j.continuous.isClosedEmbedding hjinj).isEmbedding).comp hι.isEmbedding, ?_⟩
    rw [show range (j.comp ι) = Subtype.val ⁻¹' Aᶜ from ?_]
    · exact hAc.isOpen_compl.preimage continuous_subtype_val
    refine Subset.antisymm (range_subset_iff.2 fun u => hKA _ u.2) fun u (hu : (u : X) ∉ A) => ?_
    obtain ⟨v, hv, hvu⟩ := u.2.resolve_right hu
    exact ⟨⟨⟨⟨v, hKT hv⟩, hv⟩, hv, fun hF => hu (hvu ▸ hFA v hF)⟩, Subtype.ext hvu⟩
  let s' : S' := ⟨G y, hyS⟩
  have hi : IsRelNull ∅ {s'} (pushTwisted (ZMod 2) i 2 a₀) := isRelNull_of_mem <|
    Submodule.mem_sup_left <| pushTwisted_mem_within i (A := univ) (B := {s'}ᶜ)
      (fun u _ (h : i u = s') => hKA y hy
        (mem_of_eq_of_mem (congrArg Subtype.val h : (u : X) = G y).symm u.2))
      (by rw [twistedWithin_univ]; trivial)
  have h1 : IsRelNull ∅ {s'} (pushTwisted (ZMod 2) (j.comp ι) 2 z) := by
    have h2 : IsRelNull ∅ {s'} (pushTwisted (ZMod 2) j 2 c₀) := by simpa [d] using hnull.add hi
    have h3 := hcz.pushTwisted j (B' := ∅) (L := {s'}) (mapsTo_empty _ _)
      fun u hu (h : j u = s') => hu (hjinj (a₂ := y') h)
    rw [← pushTwisted_pushTwisted]
    simpa using h2.sub h3
  have hpre : (j.comp ι) '' {⟨y', hy⟩} = {s'} := by rw [image_singleton]; rfl
  have hzn := isRelNull_of_pushTwisted (j.comp ι) hji (K := {⟨y', hy⟩}) (B := ∅)
    (by rw [hpre]; exact isClosed_singleton) (by rwa [preimage_empty]) (by rwa [hpre])
  rw [preimage_empty] at hzn
  have hc0 : IsRelNull ∅ {y'} c₀ := by
    have h := hcz.add (hzn.pushTwisted ι (B' := ∅) (L := {y'}) (mapsTo_empty _ _)
      fun u hu (h : ι u = y') => hu (Subtype.ext h))
    rwa [sub_add_cancel] at h
  refine hcn (y' : T) hy ?_
  exact hc0.pushTwisted (subtypeInclusion K') (B' := ∅) (L := {(y' : T)}) (mapsTo_empty _ _)
    fun u hu (h : (u : T) = y') => hu (Subtype.ext h)

end Canon

end
