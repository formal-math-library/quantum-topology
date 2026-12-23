/-
Manifolds with matching blueprints are homeomorphic.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintNormal
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BlueprintParts
import Canon.Lemmas.LowDimensionalTopology.Topology.OrientationSign
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected

/-!
# Matching blueprints

Two connected manifolds built from blueprints are homeomorphic when, outside labels that bound
balls, the cores are homeomorphic with one sign, labels and colours correspond, and each colour
has as many independent cycles of pairs on both sides.

## Main results

* `LowDimensionalTopology.Blueprint.nonempty_homeomorph_of_matching`.
-/

open AlgebraicTopology Set Topology Function Metric
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)

noncomputable section

namespace LowDimensionalTopology.Blueprint

variable {X Y K L V W ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  [TopologicalSpace L] {hX : IsTopologicalManifoldWithBoundary 3 X}
  {O : singularChain (manifoldInterior 3 X) 3 → manifoldInterior 3 X → Prop} {col : ι → Set X}
  {hY : IsTopologicalManifoldWithBoundary 3 Y}
  {O' : singularChain (manifoldInterior 3 Y) 3 → manifoldInterior 3 Y → Prop} {col' : κ → Set Y}
  [Finite V] [Finite W] [Finite ι] [Finite κ] [PreconnectedSpace X] [PreconnectedSpace Y]

/-- **Matching blueprints give homeomorphic manifolds.** -/
theorem nonempty_homeomorph_of_matching (hSX : Slides hX O col) (hAX : Absorbs hX O col)
    (hSY : Slides hY O' col') (hAY : Absorbs hY O' col')
    (hglue : Glues hX O col hY O' col')
    (hc : IsBoundaryColouring col) (hcon : ∀ j, IsPreconnected (col j))
    (hc' : IsBoundaryColouring col') (hcon' : ∀ j, IsPreconnected (col' j))
    {P : Blueprint K V ι} (hP : P.IsProper) (hbP : P.IsBuilt hX O col)
    {Q : Blueprint L W κ} (hQ : Q.IsProper) (hbQ : Q.IsBuilt hY O' col')
    [Nonempty V] [Nonempty W]
    {S : Set V} {B : V → Set K} (hball : ∀ b ∈ S, P.IsBallPart b (B b))
    (hPcover : ∀ x : K, ∃ v, (connectedComponent x ∩ P.vert v).Nonempty)
    {T : Set W} {B' : W → Set L} (hball' : ∀ b ∈ T, Q.IsBallPart b (B' b))
    (hQcover : ∀ x : L, ∃ w, (connectedComponent x ∩ Q.vert w).Nonempty)
    (hS : IsOpen (⋃ b ∈ S, B b)ᶜ) (hT : IsOpen (⋃ b ∈ T, B' b)ᶜ)
    (h : ↥(⋃ b ∈ S, B b)ᶜ ≃ₜ ↥(⋃ b ∈ T, B' b)ᶜ) {e : ℤˣ}
    (hsign : HasOrientationSign (interiorMap h) (pullbackOrientation (subInteriorMap hS) P.orient)
      (pullbackOrientation (subInteriorMap hT) Q.orient) e)
    (f : V → W) (hf : BijOn f Sᶜ Tᶜ)
    (hvert : ∀ v ∉ S, ∀ x, (h x : L) ∈ Q.vert (f v) ↔ (x : K) ∈ P.vert v)
    (τ : ι ≃ κ) (hcol : ∀ v ∉ S, Q.colour (f v) = τ (P.colour v))
    [DecidableEq ι] [DecidableEq κ]
    (hrank : ∀ i, P.edges.countP (fun e => P.colour e.1 = i) +
        Nat.card {w // Q.colour w = τ i} =
      Q.edges.countP (fun e => Q.colour e.1 = τ i) + Nat.card {v // P.colour v = i}) :
    Nonempty (X ≃ₜ Y) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hrank
  by_cases hne : ∃ v, v ∉ S
  · obtain ⟨a, ha⟩ := hne
    have hb : f a ∉ T := hf.mapsTo ha
    have hex : ∀ v, ∃ u, u ∉ S ∧ P.colour u = P.colour v := fun v => by
      by_contra! hall
      exact hall a ha (hbP.colour_eq_of_balls hP
        (fun u hu => hball u (by_contra fun h => hall u h hu)) rfl a)
    have hex' : ∀ w, ∃ u, u ∉ T ∧ Q.colour u = Q.colour w := fun w => by
      by_contra! hall
      exact hall (f a) hb (hbQ.colour_eq_of_balls hQ
        (fun u hu => hball' u (by_contra fun h => hall u h hu)) rfl (f a))
    let hub : ι → V := fun i => if hi : ∃ u, u ∉ S ∧ P.colour u = i then hi.choose else a
    have hhub : ∀ v, hub (P.colour v) ∉ S ∧ P.colour (hub (P.colour v)) = P.colour v := fun v => by
      simp only [hub, dif_pos (hex v)]
      exact (hex v).choose_spec
    let hub' : κ → W := fun i => f (hub (τ.symm i))
    have hpre : ∀ w, ∃ v, v ∉ S ∧ τ (P.colour v) = Q.colour w := fun w => by
      obtain ⟨u, hu, e⟩ := hex' w
      obtain ⟨v, hv, rfl⟩ := hf.surjOn hu
      exact ⟨v, hv, (hcol v hv).symm.trans e⟩
    have hhub' : ∀ w, hub' (Q.colour w) ∉ T ∧ Q.colour (hub' (Q.colour w)) = Q.colour w :=
      fun w => by
      obtain ⟨v, hv, e⟩ := hpre w
      rw [← e]
      simp only [hub', Equiv.symm_apply_apply]
      exact ⟨hf.mapsTo (hhub v).1, by rw [hcol _ (hhub v).1, (hhub v).2]⟩
    obtain ⟨K₁, V₁, _, _, P₁, j, w, M, hP₁, hb₁, hpart, hM, heP, hcP⟩ :=
      exists_normal hSX hAX hP hc hcon hbP hub (fun v => (hhub v).2) B S.toFinset
        (fun b hb => ⟨fun e => (hhub b).1 (e ▸ Set.mem_toFinset.1 hb),
          hball b (Set.mem_toFinset.1 hb)⟩)
        fun v hv => (hhub v).1 (Set.mem_toFinset.1 hv)
    obtain ⟨L₁, W₁, _, _, Q₁, j', w', M', hQ₁, hb₁', hpart', hM', heQ, hcQ⟩ :=
      exists_normal hSY hAY hQ hc' hcon' hbQ hub' (fun v => (hhub' v).2) B' T.toFinset
        (fun b hb => ⟨fun e => (hhub' b).1 (e ▸ Set.mem_toFinset.1 hb),
          hball' b (Set.mem_toFinset.1 hb)⟩)
        fun v hv => (hhub' v).1 (Set.mem_toFinset.1 hv)
    simp only [Set.coe_toFinset] at hpart hpart'
    refine nonempty_homeomorph_of_parts hglue hpart hP₁ hb₁ hpart' hQ₁ hb₁' hQ hS hT h hsign f hf
      hvert ?_
    have hMS : ∀ v ∈ M, v ∉ S := fun v hv => hM v hv ▸ (hhub v).1
    have hfh : ∀ v ∉ S, hub' (Q.colour (f v)) = f (hub (P.colour v)) := fun v hv => by
      simp only [hub', hcol v hv, Equiv.symm_apply_apply]
    have hMM : M.map f = M' := by
      refine EdgeSlides.eq_loops_of_countP_eq (c := Q.colour) (hub := hub') (fun v hv => ?_) hM'
        fun i => ?_
      · obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hv
        rw [hfh u (hMS u hu), ← hM u hu]
      · obtain ⟨i, rfl⟩ := τ.surjective i
        rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
        rw [Multiset.countP_congr rfl (p' := fun v => P.colour v = i) fun v hv => by
          rw [hcol v (hMS v hv), τ.injective.eq_iff]]
        have h1 := hcP i
        have h2 := hcQ (τ i)
        have h3 := hrank i
        by_cases hi : ∃ v, P.colour v = i
        · obtain ⟨v, hv⟩ := hi
          obtain ⟨u, hu, huc⟩ := hex v
          have hw : Q.colour (f u) = τ i := by rw [hcol u hu, huc, hv]
          have h4 := card_nonhub_add_one (P := P) hub (fun v => (hhub v).2) hv
          have h5 := card_nonhub_add_one (P := Q) hub' (fun v => (hhub' v).2) hw
          omega
        · push Not at hi
          rw [Multiset.countP_eq_zero.2 fun v _ => hi v, Multiset.countP_eq_zero.2 fun w _ hw => ?_]
          obtain ⟨v, -, e⟩ := hpre w
          exact hi v (τ.injective (e.trans hw))
    rw [heP, heQ, Multiset.map_add, Multiset.map_map, Multiset.map_map, ← hMM, Multiset.map_map]
    simp only [Set.mem_toFinset]
    refine congrArg₂ (· + ·) ?_ rfl
    have himg : (Finset.univ.filter fun v => v ≠ hub' (Q.colour v) ∧ v ∉ T).val =
        (Finset.univ.filter fun v => v ≠ hub (P.colour v) ∧ v ∉ S).val.map f := by
      rw [← Finset.image_val_of_injOn (hf.injOn.mono fun v hv =>
        ((Finset.mem_filter.1 hv).2).2)]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hw, hwT⟩ => ?_, ?_⟩
      · obtain ⟨v, hv, rfl⟩ := hf.surjOn hwT
        exact ⟨v, ⟨fun e => hw ((congrArg f e).trans (hfh v hv).symm), hv⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hvS⟩, rfl⟩
        exact ⟨fun e => hv (hf.injOn hvS (hhub v).1 (e.trans (hfh v hvS))), hf.mapsTo hvS⟩
    rw [himg, Multiset.map_map]
    exact Multiset.map_congr rfl fun v hv => Prod.ext
      (hfh v ((Finset.mem_filter.1 hv).2).2) rfl
  · push Not at hne
    have hne' : ∀ w, w ∈ T := fun w => by_contra fun hw => by
      obtain ⟨v, hv, -⟩ := hf.surjOn hw
      exact hv (hne v)
    obtain ⟨a⟩ := ‹Nonempty V›
    obtain ⟨b⟩ := ‹Nonempty W›
    have hone : ∀ v, P.colour v = P.colour a := fun v =>
      hbP.colour_eq_of_balls hP (fun u _ => hball u (hne u)) rfl v
    have hone' : ∀ v, Q.colour v = Q.colour b := fun v =>
      hbQ.colour_eq_of_balls hQ (fun u _ => hball' u (hne' u)) rfl v
    have htot : P.edges.card + Fintype.card W = Q.edges.card + Fintype.card V := by
      have hfull : ∀ (i : ι), P.colour a = i → P.edges.countP (fun e => P.colour e.1 = i) =
          P.edges.card ∧ (Finset.univ.filter fun v => P.colour v = i).card = Fintype.card V :=
        fun i hi => ⟨Multiset.countP_eq_card.2 fun x _ => (hone x.1).trans hi, by
          simp [hone, hi]⟩
      have hnone : ∀ (k : κ), Q.colour b ≠ k → Q.edges.countP (fun e => Q.colour e.1 = k) = 0 ∧
          (Finset.univ.filter fun v => Q.colour v = k).card = 0 := fun k hk =>
        ⟨Multiset.countP_eq_zero.2 fun x _ h => hk ((hone' x.1).symm.trans h), by
          simp [hone', hk]⟩
      have h0 := hrank (P.colour a)
      rw [(hfull _ rfl).1, (hfull _ rfl).2] at h0
      by_cases hτ : Q.colour b = τ (P.colour a)
      · rw [Multiset.countP_eq_card.2 fun x _ => (hone' x.1).trans hτ] at h0
        simpa [hone', hτ] using h0
      · rw [(hnone _ hτ).1, (hnone _ hτ).2] at h0
        have hne2 : P.colour a ≠ τ.symm (Q.colour b) := fun e => hτ (by simp [e])
        have h1 := hrank (τ.symm (Q.colour b))
        have hP0 : P.edges.countP (fun e => P.colour e.1 = τ.symm (Q.colour b)) = 0 :=
          Multiset.countP_eq_zero.2 fun x _ h => hne2 ((hone x.1).symm.trans h)
        rw [Equiv.apply_symm_apply, hP0, Multiset.countP_eq_card.2 fun x _ => hone' x.1] at h1
        simp [hone', hone, hne2] at h1
        omega
    obtain ⟨K₁, V₁, _, _, P₁, j, w, M, hP₁, hb₁, hpart, hM, heP, hcP⟩ :=
      exists_normal hSX hAX hP hc hcon hbP (fun _ => a) (fun v => (hone v).symm) B
        (Finset.univ.erase a)
        (fun b hb => ⟨(Finset.mem_erase.1 hb).1, hball b (hne b)⟩)
        fun v hv => (Finset.mem_erase.1 hv).1 rfl
    obtain ⟨L₁, W₁, _, _, Q₁, j', w', M', hQ₁, hb₁', hpart', hM', heQ, hcQ⟩ :=
      exists_normal hSY hAY hQ hc' hcon' hbQ (fun _ => b) (fun v => (hone' v).symm) B'
        (Finset.univ.erase b)
        (fun c hc => ⟨(Finset.mem_erase.1 hc).1, hball' c (hne' c)⟩)
        fun v hv => (Finset.mem_erase.1 hv).1 rfl
    -- each normal core is one ball
    have hlab : ∀ u, w u = a := fun u => by
      have := hpart.range_label.le ⟨u, rfl⟩
      simpa using this
    have hlab' : ∀ u, w' u = b := fun u => by
      have := hpart'.range_label.le ⟨u, rfl⟩
      simpa using this
    have hr : range j = B a := by
      rw [hpart.range_eq]
      ext x
      refine ⟨fun hx => ?_, fun hx hm => ?_⟩
      · obtain ⟨v, hv⟩ := hPcover x
        have hxv := (hball v (hne v)).mem_of_connectedComponent hv
        by_cases hva : v = a
        · exact hva ▸ hxv
        · exact absurd (mem_iUnion₂.2 ⟨v, by simp [hva], hxv⟩) hx
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 ((hball a (hne a)).disjoint hP (hball v (hne v))
          fun e => by simp [← e] at hv) hx hxv
    have hr' : range j' = B' b := by
      rw [hpart'.range_eq]
      ext x
      refine ⟨fun hx => ?_, fun hx hm => ?_⟩
      · obtain ⟨v, hv⟩ := hQcover x
        have hxv := (hball' v (hne' v)).mem_of_connectedComponent hv
        by_cases hva : v = b
        · exact hva ▸ hxv
        · exact absurd (mem_iUnion₂.2 ⟨v, by simp [hva], hxv⟩) hx
      · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 ((hball' b (hne' b)).disjoint hQ (hball' v (hne' v))
          fun e => by simp [← e] at hv) hx hxv
    obtain ⟨eB⟩ := (hball a (hne a)).nonempty_homeomorph
    obtain ⟨eB'⟩ := (hball' b (hne' b)).nonempty_homeomorph
    let k : K₁ ≃ₜ L₁ := ((hpart.isOpenEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hr)).trans (eB.trans eB'.symm)).trans
        ((hpart'.isOpenEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr')).symm)
    have : PreconnectedSpace K₁ := ⟨by
      have hpc := (hball a (hne a)).isPreconnected
      rw [← hr, ← image_univ] at hpc
      exact hpart.isOpenEmbedding.isInducing.isPreconnected_image.1 hpc⟩
    have := hP₁.isManifold.t2Space
    have := hQ₁.isManifold.t2Space
    have : PreconnectedSpace (manifoldInterior 3 K₁) :=
      isPreconnected_iff_preconnectedSpace.1 hP₁.isManifold.isPreconnected_manifoldInterior
    obtain ⟨u₀, hu₀⟩ : ∃ u, w u = a := hpart.range_label.ge (by simp)
    obtain ⟨u₀', hu₀'⟩ : ∃ u, w' u = b := hpart'.range_label.ge (by simp)
    have : Unique V₁ := ⟨⟨u₀⟩, fun u => hpart.injective ((hlab u).trans hu₀.symm)⟩
    have : Unique W₁ := ⟨⟨u₀'⟩, fun u => hpart'.injective ((hlab' u).trans hu₀'.symm)⟩
    have : Nonempty (manifoldInterior 3 K₁) := by
      obtain ⟨x, -⟩ := (hP₁.isConnected default).nonempty
      have : Nonempty K₁ := ⟨x⟩
      exact hP₁.isManifold.dense_manifoldInterior.nonempty.to_subtype
    obtain ⟨u, hu⟩ := exists_hasOrientationSign hP₁.isOrientation hQ₁.isOrientation
      (by norm_num) (isOpenEmbedding_interiorMap k)
    refine hglue K₁ L₁ V₁ W₁ P₁ Q₁ k (Equiv.ofUnique V₁ W₁) u hP₁ hQ₁ hb₁ hb₁' hu (fun v => ?_) ?_
    · have hall : ∀ {A U : Type} [TopologicalSpace A] [Unique U] (R : Blueprint A U ι),
          R.IsProper → R.vert default = manifoldBoundary 3 A := fun R hR => by
        rw [← hR.isColouring.iUnion_eq]
        ext x
        rw [mem_iUnion, Unique.exists_iff]
      have hall' : Q₁.vert default = manifoldBoundary 3 L₁ := by
        rw [← hQ₁.isColouring.iUnion_eq]
        ext x
        rw [mem_iUnion, Unique.exists_iff]
      rw [Unique.eq_default v, Unique.eq_default (Equiv.ofUnique V₁ W₁ _), hall P₁ hP₁, hall',
        Canon.image_manifoldBoundary]
    · have hcard : P₁.edges.card = Q₁.edges.card := by
        have e1 := congrArg Multiset.card heP
        have e2 := congrArg Multiset.card heQ
        simp only [Multiset.card_map, Multiset.card_add] at e1 e2
        have z1 : (Finset.univ.filter fun v => v ≠ a ∧ v ∉ Finset.univ.erase a).val.card = 0 := by
          simp +contextual
        have z2 : (Finset.univ.filter fun v => v ≠ b ∧ v ∉ Finset.univ.erase b).val.card = 0 := by
          simp +contextual
        have h1 := hcP (P.colour a)
        have h2 := hcQ (Q.colour b)
        have h4 := card_nonhub_add_one (P := P) (fun _ => a) (fun v => (hone v).symm) (a := a) rfl
        have h5 := card_nonhub_add_one (P := Q) (fun _ => b) (fun v => (hone' v).symm) (a := b) rfl
        simp only [hone, hone', and_true, Finset.filter_true, Finset.card_univ,
          Multiset.countP_True] at h1 h2 h4 h5
        omega
      refine Multiset.ext.2 fun p => ?_
      rw [show p = (default, default) from Prod.ext (Unique.eq_default _) (Unique.eq_default _)]
      have key : ∀ {U : Type} [Unique U] [DecidableEq U] (G : Multiset (U × U)),
          G.count (default, default) = G.card := fun G =>
        Multiset.count_eq_card.2 fun x _ =>
          Prod.ext (Unique.eq_default _).symm (Unique.eq_default _).symm
      rw [key, key, Multiset.card_map, hcard]

end LowDimensionalTopology.Blueprint
