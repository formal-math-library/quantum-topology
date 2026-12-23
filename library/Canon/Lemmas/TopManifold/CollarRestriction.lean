/-
Restrictions of relative top classes near a collared boundary.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.SingularHomology.SideExcision
import Canon.Lemmas.TopManifold.InteriorDetection
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Restrictions of relative classes near a collared boundary

Let `k` be a collar of a subset `Y` of `X` and `x` the point at height one half over `y`.  The
connecting map of the pair identifies `H_{i+1}(X | x)` with `H_i(Y | y)`, so a class of
`H_{i+1}(X, Y)` restricts to a generator at `x` when its boundary restricts to one at `y`.
Generating the local homology is moreover locally constant in the interior of a manifold.

## Main results

* `TopManifold.exists_collarPush_map`: maps sliding along a collar.
* `TopManifold.span_pairRestriction_collar_eq_top`: the restriction at a collar point generates.
* `TopManifold.span_pairRestriction_eq_top_of_isPreconnected`: it then generates everywhere.
-/

open AlgebraicTopology CategoryTheory Set Topology
open scoped unitInterval

namespace AlgebraicTopology

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- Relative homology vanishes when the identity is homotopic, through maps of pairs, to a map
into the subset. -/
theorem relativeHomology.subsingleton_of_homotopy_into {B : Set X} (G : C(X × I, X))
    (h0 : ∀ x, G (x, 0) = x) (h1 : ∀ x, G (x, 1) ∈ B) (hG : ∀ x ∈ B, ∀ t, G (x, t) ∈ B) (n : ℕ) :
    Subsingleton (relativeHomology R (univ : Set X) B (subset_univ B) n) := by
  let g : C(X, X) := G.comp ⟨fun x => (x, 1), by fun_prop⟩
  have hg : MapsTo g B B := fun x hx => hG x hx 1
  have hid : MapsTo (ContinuousMap.id X) B B := mapsTo_id B
  have e := relativeHomology.map_eq_of_homotopy R (f := ContinuousMap.id X) (g := g) hid hg G h0
    (fun _ => rfl) hG n
  have hfac := relativeHomology.map_comp R g (ContinuousMap.id X) (subset_univ B)
    (Subset.rfl : B ⊆ B) (subset_univ B) (fun x _ => h1 x) hg (mapsTo_univ _ B) hid n
  refine subsingleton_of_forall_eq 0 fun z => ?_
  have := relativeHomology.subsingleton_of_subset R (Subset.rfl : B ⊆ B) Subset.rfl n
  have hz : (relativeHomology.map R g (subset_univ B) (Subset.rfl : B ⊆ B) (fun x _ => h1 x) hg
      n).hom z = 0 := Subsingleton.elim _ _
  calc z = (relativeHomology.map R (ContinuousMap.id X) (subset_univ B) (subset_univ B)
        (mapsTo_univ _ _) hid n).hom z := by
        rw [relativeHomology.map_id]; rfl
    _ = (relativeHomology.map R g (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hg n).hom z :=
        congrArg (fun φ => φ.hom z) e
    _ = 0 := by
        refine (congrArg (fun φ => φ.hom z) hfac).trans ?_
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero]

end AlgebraicTopology

namespace TopManifold

section Push

variable {X : Type*} [TopologicalSpace X] {Y : Set X} {k : C(Y × I, X)}

/-- A change of height which fixes the height one extends to a map of the whole space that
changes nothing outside the open collar. -/
theorem exists_collarPush_map (hk : IsClosedEmbedding k) (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1}))
    (φ : C(I × I, I)) (hφ : ∀ s, φ (1, s) = 1) :
    ∃ G : C(X × I, X), (∀ q τ s, G (k (q, τ), s) = k (q, φ (τ, s))) ∧
      ∀ x, x ∉ range k → ∀ s, G (x, s) = x := by
  classical
  set F : X × I → X := Function.extend (Prod.map k id)
    (fun w : (Y × I) × I => k (w.1.1, φ (w.1.2, w.2))) Prod.fst with hF
  have hinj : Function.Injective (Prod.map k (id : I → I)) :=
    hk.injective.prodMap Function.injective_id
  have hFk : ∀ q τ s, F (k (q, τ), s) = k (q, φ (τ, s)) := fun q τ s =>
    hinj.extend_apply _ _ ((q, τ), s)
  have hFout : ∀ x, x ∉ range k → ∀ s, F (x, s) = x := fun x hx s =>
    Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hx ⟨w.1, congrArg Prod.fst hw⟩
  have h1 : ContinuousOn F (range k ×ˢ univ) := by
    have e : range k ×ˢ (univ : Set I) = Prod.map k id '' univ := by
      rw [image_univ, range_prodMap, range_id]
    rw [e, (hk.isInducing.prodMap IsInducing.id).continuousOn_image_iff,
      continuousOn_univ]
    have : Continuous fun w : (Y × I) × I => k (w.1.1, φ (w.1.2, w.2)) := by fun_prop
    refine this.congr fun w => ?_
    show _ = F (k w.1, w.2)
    exact (hFk w.1.1 w.1.2 w.2).symm
  have h2 : ContinuousOn F ((k '' {p | (p.2 : ℝ) < 1})ᶜ ×ˢ univ) := by
    refine continuous_fst.continuousOn.congr ?_
    rintro ⟨x, s⟩ ⟨hx, -⟩
    by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, τ⟩, rfl⟩ := hxr
      have hτ : τ = 1 := Subtype.ext (le_antisymm τ.2.2 (not_lt.1 fun h => hx ⟨(q, τ), h, rfl⟩))
      subst hτ
      rw [hFk, hφ]
    · exact hFout x hxr s
  refine ⟨⟨F, continuousOn_univ.1 ((h1.union_of_isClosed h2
    (hk.isClosed_range.prod isClosed_univ) (hop.isClosed_compl.prod isClosed_univ)).mono ?_)⟩,
    hFk, hFout⟩
  rintro ⟨x, s⟩ -
  by_cases hx : x ∈ k '' {p | (p.2 : ℝ) < 1}
  · exact Or.inl ⟨image_subset_range _ _ hx, trivial⟩
  · exact Or.inr ⟨hx, trivial⟩

/-- The collar points of height below a level less than one form an open set. -/
theorem isOpen_image_collar_lt (hk : IsClosedEmbedding k)
    (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) {a : ℝ} (ha : a ≤ 1) :
    IsOpen (k '' {p | (p.2 : ℝ) < a}) := by
  have e : k '' {p | (p.2 : ℝ) < a} =
      (k '' {p | (p.2 : ℝ) < 1}) \ k '' {p | a ≤ (p.2 : ℝ)} := by
    rw [← image_sdiff hk.injective]
    congr 1
    ext p
    simp only [mem_ofPred_eq, mem_sdiff, not_le]
    exact ⟨fun h => ⟨h.trans_le ha, h⟩, fun h => h.2⟩
  rw [e]
  exact hop.sdiff (hk.isClosedMap _
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)))

end Push

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] {Y : Set X} {k : C(Y × I, X)}

/-- **The restriction at a collar point.**  Let `k` be a collar of `Y` and `z` a class of
`H_{i+1}(X, Y)` whose boundary generates `H_i(Y | y)`.  Then the restriction of `z` to the point
at height one half over `y` generates `H_{i+1}(X | k (y, 1/2))`. -/
theorem span_pairRestriction_collar_eq_top [T1Space X] (hk : IsClosedEmbedding k)
    (hk0 : ∀ q, k (q, 0) = q) (hop : IsOpen (k '' {p | (p.2 : ℝ) < 1})) (i : ℕ)
    (z : relativeHomology R (univ : Set X) Y (subset_univ _) (i + 1)) (y : Y) {τ : I}
    (hτ : (τ : ℝ) = 1 / 2) (hx : k (y, τ) ∉ Y)
    (hgen : Submodule.span R {(relativeHomology.fromAbsolute R Y (Y \ {(y : X)}) sdiff_subset i).hom
      ((relativeHomology.boundary R univ Y (subset_univ _) i).hom z)} = ⊤) :
    Submodule.span R
      {(pairRestriction R Y (k (y, τ)) hx : _ ⟶ homologyAlong R _ (i + 1)).hom z} = ⊤ := by
  set x : X := k (y, τ) with hxdef
  set L : Set X := k '' {p | p.1 = y ∧ (p.2 : ℝ) ≤ 1 / 2} with hL
  set E : Set X := k '' {p | p.1 = y ∧ 1 / 2 ≤ (p.2 : ℝ)} with hE
  set V : Set X := k '' {p | (p.2 : ℝ) < 3 / 4} with hVdef
  have hxL : x ∈ L := ⟨(y, τ), ⟨rfl, hτ.le⟩, rfl⟩
  have hcl : ∀ (P : ℝ → Prop), IsClosed {r | P r} →
      IsClosed (k '' {p | p.1 = y ∧ P (p.2 : ℝ)}) := fun P hP => hk.isClosedMap _
    (((isClosed_singleton (x := (y : Y))).preimage continuous_fst).inter
      (hP.preimage (continuous_subtype_val.comp continuous_snd)))
  have hLc : IsClosed L := hcl _ isClosed_Iic
  have hEc : IsClosed E := hcl _ isClosed_Ici
  have hVo : IsOpen V := isOpen_image_collar_lt hk hop (by norm_num)
  have hSx : Lᶜ ⊆ ({x}ᶜ : Set X) := fun w hw hwx => hw ((show w = x from hwx) ▸ hxL)
  have hmemL : ∀ q r, k (q, r) ∈ L ↔ q = y ∧ (r : ℝ) ≤ 1 / 2 := fun q r =>
    hk.injective.mem_set_image
  have hmemE : ∀ q r, k (q, r) ∈ E ↔ q = y ∧ 1 / 2 ≤ (r : ℝ) := fun q r =>
    hk.injective.mem_set_image
  have hmemV : ∀ q r, k (q, r) ∈ V ↔ (r : ℝ) < 3 / 4 := fun q r => hk.injective.mem_set_image
  -- the pair `(X, X ∖ L)` is acyclic
  have hzero : ∀ j, Subsingleton (relativeHomology R (univ : Set X) Lᶜ (subset_univ _) j) := by
    obtain ⟨G, hGk, hGout⟩ := exists_collarPush_map hk hop
      ⟨fun p => ⟨(p.1 : ℝ) + (p.2 : ℝ) * max 0 (3 / 4 - (p.1 : ℝ)), ⟨add_nonneg p.1.2.1
        (mul_nonneg p.2.2.1 (le_max_left _ _)), by
          rcases max_cases (0 : ℝ) (3 / 4 - (p.1 : ℝ)) with h | h <;>
            nlinarith [p.2.2.1, p.2.2.2, p.1.2.2, h.1]⟩⟩, by fun_prop⟩
      (fun s => Subtype.ext (by
        show (1 : ℝ) + (s : ℝ) * max 0 (3 / 4 - 1) = 1
        norm_num))
    intro j
    refine relativeHomology.subsingleton_of_homotopy_into R G (fun w => ?_) (fun w => ?_)
      (fun w hw s => ?_) j
    · by_cases hw : w ∈ range k
      · obtain ⟨⟨q, r⟩, rfl⟩ := hw
        rw [hGk]
        exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp))
      · exact hGout w hw 0
    · by_cases hw : w ∈ range k
      · obtain ⟨⟨q, r⟩, rfl⟩ := hw
        rw [hGk]
        intro h
        have h' : (r : ℝ) + 1 * max 0 (3 / 4 - (r : ℝ)) ≤ 1 / 2 := ((hmemL _ _).1 h).2
        linarith [le_max_right (0 : ℝ) (3 / 4 - (r : ℝ))]
      · rw [hGout w hw 1]
        exact fun h => hw (image_subset_range _ _ h)
    · by_cases hw' : w ∈ range k
      · obtain ⟨⟨q, r⟩, rfl⟩ := hw'
        rw [hGk]
        intro h
        obtain ⟨h1, h2⟩ := (hmemL _ _).1 h
        have h3 : (r : ℝ) + s * max 0 (3 / 4 - (r : ℝ)) ≤ 1 / 2 := h2
        exact hw ((hmemL _ _).2 ⟨h1, le_trans (le_add_of_nonneg_right
          (mul_nonneg s.2.1 (le_max_left _ _))) h3⟩)
      · rwa [hGout w hw' s]
  -- the composite connecting map of the pair is injective
  have hinj : ∀ w : relativeHomology R (univ : Set X) {x}ᶜ (subset_univ _) (i + 1),
      (relativeHomology.fromAbsolute R ({x}ᶜ : Set X) Lᶜ hSx i).hom
        ((relativeHomology.boundary R univ {x}ᶜ (subset_univ _) i).hom w) = 0 → w = 0 := by
    intro w hw
    obtain ⟨v, hv⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R _ _ hSx i _).1 hw
    have h1 : (inclusionHomologyMap R univ Lᶜ (subset_univ _) i).hom v = 0 := by
      rw [← inclusionHomologyMap_inclusionHomologyMap R (subset_univ ({x}ᶜ : Set X)) hSx, hv]
      exact (relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _ (subset_univ _) i _).2 ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff R _ _ _ i v).1 h1
    have hv0 : v = 0 := by
      rw [← hu, (hzero (i + 1)).elim u 0, map_zero]
    have h2 : (relativeHomology.boundary R univ {x}ᶜ (subset_univ _) i).hom w = 0 := by
      rw [← hv, hv0, map_zero]
    obtain ⟨u', hu'⟩ := (relativeHomology.boundary_eq_zero_iff R _ _ _ i w).1 h2
    obtain ⟨v', hv'⟩ := (relativeHomology.fromAbsolute_eq_zero_iff R univ Lᶜ (subset_univ _)
      (i + 1) u').1 ((hzero (i + 1)).elim _ _)
    rw [← hu', ← hv']
    exact fromAbsolute_compl_singleton_inclusionHomologyMap R (show x ∉ Lᶜ from fun h => h hxL)
      (i + 1) v'
  -- the boundary points near `y` carry all of `H_i(X ∖ x, X ∖ L)`
  have hm1 : MapsTo (ContinuousMap.id X) Y ({x}ᶜ : Set X) := fun w hw hwx =>
    hx ((show w = x from hwx) ▸ hw)
  have hm2 : MapsTo (ContinuousMap.id X) (Y \ {(y : X)}) Lᶜ := by
    rintro w ⟨hw, hwy⟩ h
    rw [← show k (⟨w, hw⟩, 0) = w from hk0 _] at h
    exact hwy (congrArg Subtype.val ((hmemL _ _).1 h).1)
  have hsurj : Function.Surjective (relativeHomology.map R (ContinuousMap.id X)
      (sdiff_subset : Y \ {(y : X)} ⊆ Y) hSx hm1 hm2 i).hom := by
    set A₁ : Set X := V \ E with hA₁
    set B₁ : Set X := V \ (L ∪ E) with hB₁
    have hBA : B₁ ⊆ A₁ := fun w hw => ⟨hw.1, fun h => hw.2 (Or.inr h)⟩
    have hYA : Y ⊆ A₁ := fun w hw => by
      rw [← show k (⟨w, hw⟩, 0) = w from hk0 _, hA₁, mem_sdiff, hmemV, hmemE]
      exact ⟨by norm_num, fun h => by norm_num at h⟩
    have hYB : Y \ {(y : X)} ⊆ B₁ := by
      rintro w ⟨hw, hwy⟩
      rw [← show k (⟨w, hw⟩, 0) = w from hk0 _, hB₁, mem_sdiff, hmemV, mem_union, hmemL, hmemE]
      exact ⟨by norm_num, fun h => hwy
        (congrArg Subtype.val (h.elim (fun h => h.1) fun h => h.1))⟩
    have hexc : IsIso (relativeHomology.map R (ContinuousMap.id X) hBA hSx
        (fun w hw hwx => hw.2 ((show w = x from hwx) ▸ ⟨(y, τ), ⟨rfl, hτ.ge⟩, rfl⟩))
        (fun w hw h => hw.2 (Or.inl h)) i) := by
      refine relativeHomology.isIso_map_excision' R (Z := ((Vᶜ ∪ E) \ {x})) (O := Lᶜ) hSx hBA ?_ ?_
        hLc.isOpen_compl ?_ (fun w hw => hw.1) _ _ i
      · ext w
        simp only [hA₁, mem_sdiff, mem_compl_iff, mem_singleton_iff, mem_union]
        refine ⟨fun h => ⟨fun he => h.2 (he ▸ ⟨(y, τ), ⟨rfl, hτ.ge⟩, rfl⟩), by tauto⟩, by tauto⟩
      · ext w
        simp only [hB₁, mem_sdiff, mem_compl_iff, mem_singleton_iff, mem_union]
        have hwx : w = x → w ∈ L := fun he => he ▸ hxL
        tauto
      · rintro w ⟨hw, hwx⟩ hwL
        have hcl' : closure ((Vᶜ ∪ E) \ {x}) ⊆ Vᶜ ∪ E :=
          closure_minimal sdiff_subset (hVo.isClosed_compl.union hEc)
        obtain ⟨⟨q, r⟩, ⟨rfl, hr⟩, rfl⟩ := hwL
        rcases hcl' hw with h | h
        · exact h ((hmemV _ _).2 (lt_of_le_of_lt hr (by norm_num)))
        · exact hwx (congrArg (fun r => k (q, r))
            (Subtype.ext (le_antisymm (hτ ▸ hr) (hτ ▸ ((hmemE _ _).1 h).2))))
    have hretr : ∀ (Q : Set Y) (P : Set (Y × I)), (∀ p ∈ P, p.1 ∈ Q) →
        (∀ p ∈ P, ∀ r : I, (r : ℝ) ≤ p.2 → (p.1, r) ∈ P) → (∀ q ∈ Q, (q, 0) ∈ P) →
        ∀ hm : MapsTo (ContinuousMap.id X) (Subtype.val '' Q) (k '' P),
          QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X) hm)) := by
      intro Q P hPQ hdown hQP hm
      have hinj : Function.Injective (Prod.map k (id : ℝ → ℝ)) :=
        hk.injective.prodMap Function.injective_id
      let G : X × ℝ → X := Function.extend (Prod.map k id)
        (fun w : (Y × I) × ℝ => k (w.1.1, Set.projIcc 0 1 zero_le_one ((w.1.2 : ℝ) * w.2)))
        Prod.fst
      have hG : ∀ p s, G (k p, s) = k (p.1, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) * s)) :=
        fun p s => hinj.extend_apply _ _ (p, s)
      refine quasiIso_inclusion_of_deformation R hm G ?_ ?_ ?_ ?_ ?_
      · have e : (k '' P) ×ˢ (univ : Set ℝ) = Prod.map k id '' (P ×ˢ univ) := by
          rw [prodMap_image_prod, image_id]
        rw [e, (hk.isInducing.prodMap IsInducing.id).continuousOn_image_iff]
        have : Continuous fun w : (Y × I) × ℝ =>
            k (w.1.1, Set.projIcc 0 1 zero_le_one ((w.1.2 : ℝ) * w.2)) := by
          exact k.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
            (continuous_projIcc.comp ((continuous_subtype_val.comp
              (continuous_snd.comp continuous_fst)).mul continuous_snd)))
        exact this.continuousOn.congr fun w _ => hG w.1 w.2
      · rintro _ ⟨p, -, rfl⟩
        rw [hG, mul_one, Set.projIcc_val]
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨p.1, hPQ p hp, ?_⟩
        rw [hG, mul_zero, Set.projIcc_left]
        exact (hk0 _).symm
      · rintro _ ⟨p, hp, rfl⟩ s hs
        refine ⟨_, hdown p hp _ ?_, (hG p s).symm⟩
        rw [Set.projIcc_of_mem _ ⟨mul_nonneg p.2.2.1 hs.1,
          (mul_le_of_le_one_right p.2.2.1 hs.2).trans p.2.2.2⟩]
        exact mul_le_of_le_one_right p.2.2.1 hs.2
      · rintro _ ⟨q, -, rfl⟩ s -
        rw [← hk0 q, hG]
        simp
    have hPA : A₁ = k '' {p | (p.2 : ℝ) < 3 / 4 ∧ (p.1 = y → (p.2 : ℝ) < 1 / 2)} := by
      rw [hA₁, hVdef, hE, ← image_sdiff hk.injective]
      congr 1
      ext p
      simp only [mem_sdiff, mem_ofPred_eq, not_and, not_le]
    have hPB : B₁ = k '' {p | (p.2 : ℝ) < 3 / 4 ∧ p.1 ≠ y} := by
      rw [hB₁, hVdef, hL, hE, ← image_union, ← image_sdiff hk.injective]
      congr 1
      ext p
      simp only [mem_sdiff, mem_union, mem_ofPred_eq]
      refine and_congr_right fun _ => ⟨fun h he => h ?_, fun h h' => h (h'.elim (·.1) (·.1))⟩
      exact (le_total (p.2 : ℝ) (1 / 2)).imp (fun hl => ⟨he, hl⟩) fun hl => ⟨he, hl⟩
    have hiso : IsIso (relativeHomology.map R (ContinuousMap.id X)
        (sdiff_subset : Y \ {(y : X)} ⊆ Y) hBA (fun _ hw => hYA hw) (fun _ hw => hYB hw) i) := by
      refine relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _ ?_ ?_ i
      · have conv : ∀ {S S' T T' : Set X} (_ : S = S') (_ : T = T')
            (hm : MapsTo (ContinuousMap.id X) S T) (hm' : MapsTo (ContinuousMap.id X) S' T'),
            QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X) hm)) →
            QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X) hm')) := by
          rintro _ _ _ _ rfl rfl _ _ h; exact h
        refine conv (by rw [image_univ, Subtype.range_coe]) hPA.symm
          (hm := fun w hw => hPA ▸ hYA (by rwa [image_univ, Subtype.range_coe] at hw)) _
          (hretr univ {p | (p.2 : ℝ) < 3 / 4 ∧ (p.1 = y → (p.2 : ℝ) < 1 / 2)}
            (fun _ _ => trivial) (fun p hp r hr => ⟨lt_of_le_of_lt hr hp.1,
            fun he => lt_of_le_of_lt hr (hp.2 he)⟩) (fun q _ => ⟨by norm_num, fun _ => by norm_num⟩)
            _)
      · have e : Subtype.val '' ({y}ᶜ : Set Y) = Y \ {(y : X)} := by
          rw [compl_eq_univ_sdiff, image_sdiff Subtype.val_injective, image_univ,
            Subtype.range_coe, image_singleton]
        have conv : ∀ {S S' T T' : Set X} (_ : S = S') (_ : T = T')
            (hm : MapsTo (ContinuousMap.id X) S T) (hm' : MapsTo (ContinuousMap.id X) S' T'),
            QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X) hm)) →
            QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X) hm')) := by
          rintro _ _ _ _ rfl rfl _ _ h; exact h
        refine conv e hPB.symm (hm := fun w hw => hPB ▸ hYB (e ▸ hw)) _
          (hretr {y}ᶜ {p | (p.2 : ℝ) < 3 / 4 ∧ p.1 ≠ y} (fun p hp => hp.2)
            (fun p hp r hr => ⟨lt_of_le_of_lt hr hp.1, hp.2⟩)
            (fun q hq => ⟨by norm_num, hq⟩) _)
    intro t
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map R
      (ContinuousMap.id X) hBA hSx
      (fun w hw hwx => hw.2 ((show w = x from hwx) ▸ ⟨(y, τ), ⟨rfl, hτ.ge⟩, rfl⟩))
      (fun w hw h => hw.2 (Or.inl h)) i)).2 t
    obtain ⟨b, hb⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map R
      (ContinuousMap.id X) (sdiff_subset : Y \ {(y : X)} ⊆ Y) hBA
      (fun _ hw => hYA hw) (fun _ hw => hYB hw) i)).2 a
    refine ⟨b, ?_⟩
    rw [← ha, ← hb]
    exact (congrArg (fun φ => φ.hom b) (relativeHomology.map_id_comp_map_id R
      (sdiff_subset : Y \ {(y : X)} ⊆ Y) hBA hSx (fun _ hw => hYA hw) (fun _ hw => hYB hw)
      (fun w hw hwx => hw.2 ((show w = x from hwx) ▸ ⟨(y, τ), ⟨rfl, hτ.ge⟩, rfl⟩))
      (fun w hw h => hw.2 (Or.inl h)) hm1 hm2 i)).symm
  -- compare the two classes
  set rz := (pairRestriction R Y x hx : _ ⟶ homologyAlong R _ (i + 1)).hom z with hrz
  set bz := (relativeHomology.boundary R univ Y (subset_univ _) i).hom z with hbz
  have e1 : (relativeHomology.boundary R univ {x}ᶜ (subset_univ _) i).hom rz =
      (HomologicalComplex.homologyMap (singularChainMap R
        (restrictPair (ContinuousMap.id X) hm1)) i).hom bz :=
    (congrArg (fun φ => φ.hom z) (relativeHomology.boundary_naturality R (ContinuousMap.id X)
      (subset_univ Y) (subset_univ ({x}ᶜ : Set X)) (mapsTo_univ _ _) hm1 i)).symm
  have e2 : (relativeHomology.fromAbsolute R ({x}ᶜ : Set X) Lᶜ hSx i).hom
      ((relativeHomology.boundary R univ {x}ᶜ (subset_univ _) i).hom rz) =
      (relativeHomology.map R (ContinuousMap.id X) (sdiff_subset : Y \ {(y : X)} ⊆ Y) hSx hm1 hm2
        i).hom ((relativeHomology.fromAbsolute R Y (Y \ {(y : X)}) sdiff_subset i).hom bz) := by
    rw [e1]
    exact (congrArg (fun φ => φ.hom bz) (relativeHomology.fromAbsolute_naturality R
      (ContinuousMap.id X) (sdiff_subset : Y \ {(y : X)} ⊆ Y) hSx hm1 hm2 i)).symm
  refine LinearMap.span_singleton_eq_top_of_apply
    ((relativeHomology.boundary R univ ({x}ᶜ : Set X) (subset_univ _) i ≫
      relativeHomology.fromAbsolute R ({x}ᶜ : Set X) Lᶜ hSx i).hom)
    ((injective_iff_map_eq_zero _).2 hinj) ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, e2]
  exact LinearMap.span_singleton_apply_eq_top _ hsurj hgen

variable {M : Type} [TopologicalSpace M] {n : ℕ} [NeZero n]

/-- An interior point has a neighbourhood in the interior on which a class restricts to a
generator at every point or at none. -/
theorem exists_nhds_span_pairRestriction_iff (hM : IsTopologicalManifold n M) {x : M}
    (hx : x ∉ boundary n M) (hB : IsClosed (boundary n M))
    (z : relativeHomology R (univ : Set M) (boundary n M) (subset_univ _) n) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∃ hy : y ∉ boundary n M,
      Submodule.span R {(pairRestriction R (boundary n M) y hy).hom z} = ⊤ ↔
        Submodule.span R {(pairRestriction R (boundary n M) x hx).hom z} = ⊤ := by
  have := hM.t2Space
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Ψ.source := by
    by_contra h
    exact hx ((hM.mem_boundary_iff x).2 h)
  obtain ⟨A, hA, hAW, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict R Ψ hΨ
    (hB.isOpen_compl.mem_nhds hx)
  let zA : homologyAlong R A n := (relativeHomology.map R (ContinuousMap.id M)
    (subset_univ (boundary n M)) (subset_univ Aᶜ) (mapsTo_univ _ _)
    (fun w hw hwA => hAW hwA hw) n).hom z
  have key : ∀ w (hw : w ∈ A), Submodule.span R
      {(pairRestriction R (boundary n M) w (hAW hw)).hom z} = ⊤ ↔
        Submodule.span R {zA} = ⊤ := by
    intro w hw
    have hfac : (homologyAlong.restrict R (singleton_subset_iff.2 hw) n).hom zA =
        (pairRestriction R (boundary n M) w (hAW hw)).hom z :=
      congrArg (fun φ => φ.hom z) (relativeHomology.map_id_comp_map_id R (subset_univ _)
        (subset_univ Aᶜ) (subset_univ ({w}ᶜ : Set M)) (mapsTo_univ _ _)
        (fun v hv hvA => hAW hvA hv) (mapsTo_univ _ _)
        (fun _ hv => compl_subset_compl.2 (singleton_subset_iff.2 hw) hv) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val ⟨w, hAW hw⟩) n)
    have := hiso w hw n
    have hbij := ConcreteCategory.bijective_of_isIso
      (homologyAlong.restrict R (singleton_subset_iff.2 hw) n)
    rw [← hfac]
    exact ⟨LinearMap.span_singleton_eq_top_of_apply _ hbij.1,
      LinearMap.span_singleton_apply_eq_top _ hbij.2⟩
  exact ⟨A, hA, fun y hy => ⟨hAW hy, (key y hy).trans (key x (mem_of_mem_nhds hA)).symm⟩⟩

/-- On a preconnected interior, a class which restricts to a generator at one point does so at
every point. -/
theorem span_pairRestriction_eq_top_of_isPreconnected (hM : IsTopologicalManifold n M)
    (hB : IsClosed (boundary n M)) (hconn : IsPreconnected (boundary n M)ᶜ)
    (z : relativeHomology R (univ : Set M) (boundary n M) (subset_univ _) n) {x₀ : M}
    (hx₀ : x₀ ∉ boundary n M)
    (h₀ : Submodule.span R {(pairRestriction R (boundary n M) x₀ hx₀).hom z} = ⊤) (x : M)
    (hx : x ∉ boundary n M) :
    Submodule.span R {(pairRestriction R (boundary n M) x hx).hom z} = ⊤ := by
  let P : Set M := {y | ∃ hy : y ∉ boundary n M,
    Submodule.span R {(pairRestriction R (boundary n M) y hy).hom z} = ⊤}
  let N : Set M := {y | ∃ hy : y ∉ boundary n M,
    Submodule.span R {(pairRestriction R (boundary n M) y hy).hom z} ≠ ⊤}
  have hP : IsOpen P := isOpen_iff_mem_nhds.2 fun y ⟨hy, h⟩ => by
    obtain ⟨V, hV, hiff⟩ := exists_nhds_span_pairRestriction_iff R hM hy hB z
    refine Filter.mem_of_superset hV fun w hw => ?_
    obtain ⟨hw', hwiff⟩ := hiff w hw
    exact ⟨hw', hwiff.2 h⟩
  have hN : IsOpen N := isOpen_iff_mem_nhds.2 fun y ⟨hy, h⟩ => by
    obtain ⟨V, hV, hiff⟩ := exists_nhds_span_pairRestriction_iff R hM hy hB z
    refine Filter.mem_of_superset hV fun w hw => ?_
    obtain ⟨hw', hwiff⟩ := hiff w hw
    exact ⟨hw', fun h' => h (hwiff.1 h')⟩
  by_contra hne
  obtain ⟨w, -, ⟨hw, hw0⟩, ⟨_, hw1⟩⟩ := hconn P N hP hN (fun w hw => by
    by_cases h : Submodule.span R {(pairRestriction R (boundary n M) w hw).hom z} = ⊤
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩) ⟨x₀, hx₀, hx₀, h₀⟩ ⟨x, hx, hx, hne⟩
  exact hw1 hw0

end TopManifold
