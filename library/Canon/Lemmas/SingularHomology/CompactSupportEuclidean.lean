/-
Cohomology with compact supports of a finite-dimensional normed space.
-/
import Canon.Lemmas.LinearAlgebra.FunctionalRelation
import Canon.Lemmas.SingularHomology.DetectionInterior
import Canon.Lemmas.SingularHomology.PairIsoNaturality

/-!
# Cohomology with compact supports of a normed space

For a proper real normed space `E` and coefficients in a vector space `π` over a field `k`, the
colimit defining cohomology with compact supports `H_c^q(E; π) = colim_K H^q(E, E ∖ K; π)` is
attained at the origin: the canonical map `H^q(E, E ∖ 0; π) → H_c^q(E; π)` is an isomorphism.

Every compact subset lies in a closed ball about the origin, the restriction
`H_q(E, E ∖ B; k) → H_q(E, E ∖ 0; k)` is an isomorphism for such a ball `B`, and over a field a
chain map which is bijective on homology in degree `q` is bijective on the cohomology of the
cochains in degree `q`.

## Main results

* `ChainComplex.bijective_homologyMap_homCochainComplexPrecomp`: over a field, precomposition with
  a chain map which is bijective on `H_q` is bijective on `H^q`.
* `TopCat.isIso_ι_singleton_zero_compactlySupportedCohomology`: `H^q(E, E ∖ 0; π) → H_c^q(E; π)`
  is an isomorphism.
-/

open CategoryTheory Limits

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

/-- An element killed by the differential is the underlying element of a cycle. -/
theorem exists_iCycles_eq {j j' : ι} (hj : c.next j = j') (x : K.X j)
    (hx : (K.d j j').hom x = 0) : ∃ z : K.cycles j, (K.iCycles j).hom z = x := by
  let f : ModuleCat.of R R ⟶ K.X j := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X j) x)
  have hf : f ≫ K.d j j' = 0 := by
    ext
    simpa [f] using hx
  refine ⟨(K.liftCycles f j' hj hf).hom 1, ?_⟩
  have h := ConcreteCategory.congr_hom (K.liftCycles_i f j' hj hf) 1
  exact h.trans (one_smul R x)

/-- The class of a cycle is zero exactly when the cycle is a boundary. -/
theorem homologyπ_apply_eq_zero_iff {i j : ι} (hi : c.prev j = i) (z : K.cycles j) :
    (K.homologyπ j).hom z = 0 ↔ ∃ w, (K.d i j).hom w = (K.iCycles j).hom z := by
  let S := ShortComplex.mk (K.toCycles i j) (K.homologyπ j) (K.toCycles_comp_homologyπ i j)
  have hS : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel i j hi)
  have hd (w : K.X i) : (K.iCycles j).hom ((K.toCycles i j).hom w) = (K.d i j).hom w :=
    ConcreteCategory.congr_hom (K.toCycles_i i j) w
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS z h
    exact ⟨w, (hd w).symm.trans (congrArg _ hw)⟩
  · rintro ⟨w, hw⟩
    have he : (K.toCycles i j).hom w = z :=
      (ModuleCat.mono_iff_injective (K.iCycles j)).1 inferInstance ((hd w).trans hw)
    rw [← he]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i j) w

variable {K} {L : HomologicalComplex (ModuleCat.{u} R) c} (φ : K ⟶ L)

/-- The map on homology sends the class of a cycle to the class of its image. -/
theorem homologyMap_homologyπ_apply {j : ι} (z : K.cycles j) :
    (homologyMap φ j).hom ((K.homologyπ j).hom z) =
      (L.homologyπ j).hom ((cyclesMap φ j).hom z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality φ j) z

/-- The underlying element of the image of a cycle is the image of the underlying element. -/
theorem iCycles_cyclesMap_apply {j : ι} (z : K.cycles j) :
    (L.iCycles j).hom ((cyclesMap φ j).hom z) = (φ.f j).hom ((K.iCycles j).hom z) :=
  ConcreteCategory.congr_hom (cyclesMap_i φ j) z

/-- A map is injective on homology exactly when a cycle with a boundary as image is itself a
boundary. -/
theorem injective_homologyMap_iff {i j j' : ι} (hi : c.prev j = i) (hj : c.next j = j') :
    Function.Injective (homologyMap φ j).hom ↔
      ∀ x, (K.d j j').hom x = 0 → ∀ w, (L.d i j).hom w = (φ.f j).hom x →
        ∃ v, (K.d i j).hom v = x := by
  constructor
  · intro h x hx w hw
    obtain ⟨z, rfl⟩ := K.exists_iCycles_eq hj x hx
    refine (K.homologyπ_apply_eq_zero_iff hi z).1 (h ?_)
    rw [homologyMap_homologyπ_apply, map_zero, L.homologyπ_apply_eq_zero_iff hi]
    exact ⟨w, hw.trans (iCycles_cyclesMap_apply φ z).symm⟩
  · intro h
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).1 inferInstance a
    rw [homologyMap_homologyπ_apply, L.homologyπ_apply_eq_zero_iff hi] at ha
    obtain ⟨w, hw⟩ := ha
    rw [K.homologyπ_apply_eq_zero_iff hi]
    exact h _ (ConcreteCategory.congr_hom (K.iCycles_d j j') z) w
      (hw.trans (iCycles_cyclesMap_apply φ z))

/-- A map is surjective on homology exactly when every cycle of the target is, up to a boundary,
the image of a cycle. -/
theorem surjective_homologyMap_iff {i j j' : ι} (hi : c.prev j = i) (hj : c.next j = j') :
    Function.Surjective (homologyMap φ j).hom ↔
      ∀ y, (L.d j j').hom y = 0 → ∃ x w, (K.d j j').hom x = 0 ∧
        (φ.f j).hom x + (L.d i j).hom w = y := by
  constructor
  · intro h y hy
    obtain ⟨z, rfl⟩ := L.exists_iCycles_eq hj y hy
    obtain ⟨a, ha⟩ := h ((L.homologyπ j).hom z)
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).1 inferInstance a
    rw [homologyMap_homologyπ_apply, eq_comm, ← sub_eq_zero, ← map_sub,
      L.homologyπ_apply_eq_zero_iff hi] at ha
    obtain ⟨w, hw⟩ := ha
    refine ⟨(K.iCycles j).hom x, w, ConcreteCategory.congr_hom (K.iCycles_d j j') x, ?_⟩
    rw [hw, map_sub, iCycles_cyclesMap_apply, add_sub_cancel]
  · intro h b
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ j)).1 inferInstance b
    obtain ⟨x, w, hx, hxw⟩ := h _ (ConcreteCategory.congr_hom (L.iCycles_d j j') z)
    obtain ⟨a, rfl⟩ := K.exists_iCycles_eq hj x hx
    refine ⟨(K.homologyπ j).hom a, ?_⟩
    rw [homologyMap_homologyπ_apply, eq_comm, ← sub_eq_zero, ← map_sub,
      L.homologyπ_apply_eq_zero_iff hi]
    refine ⟨w, ?_⟩
    rw [map_sub, iCycles_cyclesMap_apply]
    exact eq_sub_of_add_eq' hxw

end HomologicalComplex

namespace ChainComplex

variable {k : Type u} [Field k] {C D : ChainComplex (ModuleCat.{u} k) ℤ}

/-- Over a field, if a chain map `φ : C → D` is bijective on `H_q`, then precomposition with `φ`
is bijective on `H^q` of the cochains with values in any vector space. -/
theorem bijective_homologyMap_homCochainComplexPrecomp (φ : C ⟶ D) (π : ModuleCat.{u} k)
    {q : ℤ} (h : Function.Bijective (HomologicalComplex.homologyMap φ q).hom) :
    Function.Bijective
      (HomologicalComplex.homologyMap (homCochainComplexPrecomp φ π) q).hom := by
  have hprev : (ComplexShape.down ℤ).prev q = q + 1 := ChainComplex.prev ℤ q
  have hnext : (ComplexShape.down ℤ).next q = q - 1 :=
    ComplexShape.next_eq' _ (sub_add_cancel q 1)
  have hprev' : (ComplexShape.up ℤ).prev q = q - 1 := CochainComplex.prev ℤ q
  have hnext' : (ComplexShape.up ℤ).next q = q + 1 := CochainComplex.next ℤ q
  have hinj := (HomologicalComplex.injective_homologyMap_iff φ hprev hnext).1 h.1
  have hsurj := (HomologicalComplex.surjective_homologyMap_iff φ hprev hnext).1 h.2
  -- a cocycle of degree `q` is a functional which vanishes on the boundaries
  have hcoc : ∀ {X : ChainComplex (ModuleCat.{u} k) ℤ} (f : X.X q →ₗ[k] π),
      ((X.homCochainComplex π).d q (q + 1)).hom f = 0 ↔
        f ∘ₗ (X.d (q + 1) q).hom = 0 := fun {X} f => by
    change (q.negOnePow : ℤ) • (f ∘ₗ (X.d (q + 1) q).hom) = 0 ↔ _
    rcases Int.units_eq_one_or q.negOnePow with hs | hs <;> simp [hs]
  -- a functional factors through the differential up to sign exactly when it factors
  have hbd : ∀ {X : ChainComplex (ModuleCat.{u} k) ℤ} (f : X.X q →ₗ[k] π),
      (∃ l, ((X.homCochainComplex π).d (q - 1) q).hom l = f) ↔
        ∃ l : X.X (q - 1) →ₗ[k] π, l ∘ₗ (X.d q (q - 1)).hom = f := fun {X} f => by
    change (∃ l : X.X (q - 1) →ₗ[k] π,
      ((q - 1).negOnePow : ℤ) • (l ∘ₗ (X.d q (q - 1)).hom) = f) ↔ _
    rcases Int.units_eq_one_or (q - 1).negOnePow with hs | hs
    · simp [hs]
    · refine ⟨fun ⟨l, hl⟩ => ⟨-l, ?_⟩, fun ⟨l, hl⟩ => ⟨-l, ?_⟩⟩ <;>
        simpa [hs, LinearMap.neg_comp] using hl
  have hI : ∀ (g : D.X q →ₗ[k] π) (l : C.X (q - 1) →ₗ[k] π),
      g ∘ₗ (D.d (q + 1) q).hom = 0 → l ∘ₗ (C.d q (q - 1)).hom = g ∘ₗ (φ.f q).hom →
        ∃ m, m ∘ₗ (D.d q (q - 1)).hom = g := fun g l hg hl => by
    refine LinearMap.exists_comp_eq_of_ker_le _ _ fun y hy => ?_
    obtain ⟨x, v, hx, rfl⟩ := hsurj y hy
    have e₁ : g ((φ.f q).hom x) = 0 := by
      have e := LinearMap.congr_fun hl x
      simp only [LinearMap.comp_apply, hx, map_zero] at e
      exact e.symm
    have e₂ : g ((D.d (q + 1) q).hom v) = 0 := LinearMap.congr_fun hg v
    exact LinearMap.mem_ker.2 (by rw [map_add, e₁, e₂, add_zero])
  have hS : ∀ f : C.X q →ₗ[k] π, f ∘ₗ (C.d (q + 1) q).hom = 0 →
      ∃ (g : D.X q →ₗ[k] π) (l : C.X (q - 1) →ₗ[k] π), g ∘ₗ (D.d (q + 1) q).hom = 0 ∧
        l ∘ₗ (C.d q (q - 1)).hom = f - g ∘ₗ (φ.f q).hom := fun f hf => by
    let Z := LinearMap.ker (C.d q (q - 1)).hom
    let Ψ : Z × D.X (q + 1) →ₗ[k] D.X q :=
      LinearMap.coprod ((φ.f q).hom ∘ₗ Z.subtype) (D.d (q + 1) q).hom
    have hΨ : LinearMap.ker Ψ ≤
        LinearMap.ker (f ∘ₗ Z.subtype ∘ₗ LinearMap.fst k Z (D.X (q + 1))) := by
      rintro ⟨⟨x, hx⟩, w⟩ hxw
      have e : (D.d (q + 1) q).hom (-w) = (φ.f q).hom x := by
        rw [map_neg, neg_eq_iff_add_eq_zero]
        exact (add_comm _ _).trans hxw
      obtain ⟨v, rfl⟩ := hinj x hx (-w) e
      exact LinearMap.congr_fun hf v
    obtain ⟨g, hg⟩ := LinearMap.exists_comp_eq_of_ker_le Ψ _ hΨ
    have hgφ : ∀ x ∈ Z, g ((φ.f q).hom x) = f x := fun x hx => by
      simpa [Ψ] using LinearMap.congr_fun hg (⟨x, hx⟩, 0)
    obtain ⟨l, hl⟩ := LinearMap.exists_comp_eq_of_ker_le (C.d q (q - 1)).hom
      (f - g ∘ₗ (φ.f q).hom) fun x hx => LinearMap.mem_ker.2 (by
        rw [LinearMap.sub_apply, LinearMap.comp_apply, hgφ x hx, sub_self])
    exact ⟨g, l, LinearMap.ext fun w => by simpa [Ψ] using LinearMap.congr_fun hg (0, w), hl⟩
  refine ⟨(HomologicalComplex.injective_homologyMap_iff _ hprev' hnext').2 fun g hg w hw => ?_,
    (HomologicalComplex.surjective_homologyMap_iff _ hprev' hnext').2 fun f hf => ?_⟩
  · obtain ⟨l, hl⟩ := (hbd _).1 ⟨w, hw⟩
    exact (hbd g).2 (hI g l ((hcoc g).1 hg) hl)
  · obtain ⟨g, l, hg, hl⟩ := hS f ((hcoc f).1 hf)
    obtain ⟨w, hw⟩ := (hbd _).2 ⟨l, hl⟩
    refine ⟨g, w, (hcoc g).2 hg, ?_⟩
    rw [hw]
    exact add_sub_cancel (g ∘ₗ (φ.f q).hom) f

end ChainComplex

namespace TopCat

open Opposite TopologicalSpace

/-- For a bounded convex set `C` of a normed space and a point `a` of `C`, the restriction
`H_i(E, E ∖ C; R) → H_i(E, E ∖ a; R)` of normalized chains is bijective in every degree. -/
theorem bijective_relativeSingularHomologyFunctor_map_pairRestrict_of_convex (R : Type)
    [CommRing R] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) (hCb : Bornology.IsBounded C) {a : E} (haC : a ∈ C) (i : ℤ) :
    Function.Bijective ((relativeSingularHomologyFunctor R i).map (pairRestrict (of E)
      (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 haC) : Cᶜ ⊆ ({a} : Set E)ᶜ))).hom := by
  rcases lt_or_ge i 0 with hi | hi
  · have : ∀ A : Set (of E), Subsingleton ((relativeSingularHomologyFunctor R i).obj
        (pair (of E) A)) := fun A =>
      ModuleCat.subsingleton_of_isZero
        (isZero_relativeSingularHomologyFunctor_obj_pair_of_neg R _ A hi)
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hm : Set.MapsTo (ContinuousMap.id E) Cᶜ ({a} : Set E)ᶜ := fun x hx =>
      Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 haC) hx
    have := AlgebraicTopology.relativeHomology.isIso_map_compl_of_convex R hC hCb haC hm m
    have : IsIso ((relativeSingularHomologyFunctor R (m : ℤ)).map (pairRestrict (of E)
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 haC) :
          Cᶜ ⊆ ({a} : Set E)ᶜ))) := by
      have e := relativeSingularHomologyPairIso_hom_naturality R (of E)
        (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 haC) :
          Cᶜ ⊆ ({a} : Set E)ᶜ) m
      exact IsIso.of_isIso_fac_right e
    exact ConcreteCategory.bijective_of_isIso _

variable (k : Type) [Field k] (π : ModuleCat.{0} k)

/-- For a bounded convex set `C` of a normed space and a point `a` of `C`, the map
`H^q(E, E ∖ a; π) → H^q(E, E ∖ C; π)` is an isomorphism over a field. -/
theorem isIso_relativeSingularCohomologyFunctor_map_pairRestrict_of_convex {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
    (hCb : Bornology.IsBounded C) {a : E} (haC : a ∈ C) (q : ℤ) :
    IsIso ((relativeSingularCohomologyFunctor k π q).map (pairRestrict (of E)
      (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 haC) :
        Cᶜ ⊆ ({a} : Set E)ᶜ)).op) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (ChainComplex.bijective_homologyMap_homCochainComplexPrecomp _ π
      (bijective_relativeSingularHomologyFunctor_map_pairRestrict_of_convex k hC hCb haC q))

/-- Over a field the colimit defining `H_c^q(E; π)` of a proper normed space is attained at the
origin: `H^q(E, E ∖ 0; π) → H_c^q(E; π)` is an isomorphism. -/
theorem isIso_ι_singleton_zero_compactlySupportedCohomology (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (q : ℤ) :
    IsIso (colimit.ι (compactComplementPairs (of E) ⋙ relativeSingularCohomologyFunctor k π q)
      ({(0 : E)} : Compacts E)) := by
  set F := compactComplementPairs (of E) ⋙ relativeSingularCohomologyFunctor k π q
  let K₀ : Compacts (of E) := ({(0 : E)} : Compacts E)
  let B (r : {r : ℝ // 0 ≤ r}) : Compacts (of E) :=
    ⟨Metric.closedBall (0 : E) r.1, isCompact_closedBall _ _⟩
  have h₀ (r : {r : ℝ // 0 ≤ r}) : K₀ ≤ B r :=
    Set.singleton_subset_iff.2 (Metric.mem_closedBall_self r.2)
  have hiso : ∀ r, IsIso (F.map (homOfLE (h₀ r))) := fun r =>
    isIso_relativeSingularCohomologyFunctor_map_pairRestrict_of_convex k π
      (convex_closedBall 0 r.1) Metric.isBounded_closedBall (Metric.mem_closedBall_self r.2) q
  have hmono {r s : {r : ℝ // 0 ≤ r}} (h : r ≤ s) : B r ≤ B s :=
    Metric.closedBall_subset_closedBall h
  have hex (K : Compacts (of E)) : ∃ r : {r : ℝ // 0 ≤ r}, K ≤ B r := by
    obtain ⟨r, hr⟩ := (K.isCompact : IsCompact (K : Set E)).isBounded.subset_closedBall (0 : E)
    exact ⟨⟨max r 0, le_max_right _ _⟩,
      hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  choose ρ hρ using hex
  -- the composite through a larger ball is the same
  have hind {K : Compacts (of E)} {r s : {r : ℝ // 0 ≤ r}} (hK : K ≤ B r) (h : r ≤ s) :
      F.map (homOfLE hK) ≫ inv (F.map (homOfLE (h₀ r))) =
        F.map (homOfLE (hK.trans (hmono h))) ≫ inv (F.map (homOfLE (h₀ s))) := by
    rw [IsIso.eq_comp_inv, Category.assoc, ← homOfLE_comp hK (hmono h), F.map_comp,
      ← homOfLE_comp (h₀ r) (hmono h), F.map_comp, IsIso.inv_hom_id_assoc]
  let g : Cocone F :=
    { pt := F.obj K₀
      ι :=
        { app := fun K => F.map (homOfLE (hρ K)) ≫ inv (F.map (homOfLE (h₀ (ρ K))))
          naturality := fun K L f => by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            rw [hind (hρ K) (le_max_left (ρ K) (ρ L)), hind (hρ L) (le_max_right (ρ K) (ρ L)),
              ← Category.assoc, ← F.map_comp]
            rfl } }
  refine ⟨colimit.desc F g, ?_, ?_⟩
  · rw [colimit.ι_desc]
    exact IsIso.hom_inv_id (F.map (homOfLE (h₀ (ρ K₀))))
  · refine colimit.hom_ext fun K => ?_
    rw [colimit.ι_desc_assoc, Category.comp_id]
    change (F.map (homOfLE (hρ K)) ≫ inv (F.map (homOfLE (h₀ (ρ K))))) ≫ colimit.ι F K₀ = _
    rw [← colimit.w F (homOfLE (h₀ (ρ K))), Category.assoc, IsIso.inv_hom_id_assoc,
      colimit.w F (homOfLE (hρ K))]

end TopCat
