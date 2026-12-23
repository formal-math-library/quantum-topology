/-
The degree of chains at a point with a hyperbolic chart.
-/
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Links3.Hyperbolic.TrivialStructure
import Canon.Manifold3.GromovNorm.Proofs.LocalClass
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The local degree of chains

At a point with a chart in hyperbolic space the chains of dimension three have a degree.  It counts
the small straight tetrahedra of the chart with their signs, and it vanishes on boundaries and on
the chains that miss the point.  The degree of a chain is constant on each connected chart that
misses the boundary of the chain.

## Main results

* `RefinedNotions.exists_localDegree`: the degree at a point.
* `RefinedNotions.localDegree_eq`: it is constant on a chart.
-/

noncomputable section

open Set Finsupp Topology Filter SingularSubdivision AlgebraicTopology Manifold3.Straighten
open Manifold3.GromovThurston
open Hyperbolic (trivialStructure)

universe u

namespace RefinedNotions

/-- The sign of a straight tetrahedron is the same at nearby points. -/
theorem eventually_orientSign_eq {v : Fin 4 → Hyperbolic.UpperHalfSpace}
    {q : Hyperbolic.UpperHalfSpace} (h : orientSign v q ≠ 0) :
    ∀ᶠ r in 𝓝 q, orientSign v r = orientSign v q := by
  have hav := avoidsFaces_of_orientSign_ne_zero h
  have hli : LinearIndependent ℝ fun i => Hyperbolic.UpperHalfSpace.toHyperboloid (v i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (orientSign_ne_zero_iff.1 h).1
  obtain ⟨t, ht⟩ := mem_range_of_orientSign_ne_zero h
  have ht' : ∀ i, t i ≠ 0 := fun i hi => by
    obtain ⟨s, hs⟩ : t ∈ range (stdFace (n := 2) i) := by
      rw [range_stdFace]
      exact hi
    exact hav i s ((congrArg (straightSimplex v) hs).trans ht)
  have h1 : range (straightSimplex v) ∈ 𝓝 q := mem_of_superset
    ((isOpen_straightSimplex_interior hli).mem_nhds ⟨t, ht', ht⟩) (image_subset_range _ _)
  have h2 : ∀ᶠ r in 𝓝 q, AvoidsFaces v r := Filter.eventually_all.2 fun i => by
    have hc : IsClosed (range fun s => straightSimplex v (face 2 i s)) :=
      (isCompact_range (by fun_prop)).isClosed
    filter_upwards [hc.isOpen_compl.mem_nhds (by rintro ⟨s, hs⟩; exact hav i s hs)] with r hr s hs
    exact hr ⟨s, hs⟩
  filter_upwards [h1, h2] with r hr hr'
  rw [orientSign_eq_sign (orientSign_ne_zero_of_mem hr' hr), orientSign_eq_sign h]

section Chains

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The sums of a boundary and a chain that misses the point `y`. -/
def nullChains (y : Y) : Submodule ℤ (SChain Y 3) :=
  LinearMap.range (sbdry Y 3) ⊔ Finsupp.supported ℤ ℤ {τ : C(Splx 3, Y) | y ∉ range τ}

/-- Injective maps carry these chains to such chains. -/
theorem push_mem_nullChains {f : C(X, Y)} (hf : Function.Injective f) {x : X} {z : SChain X 3}
    (hz : z ∈ nullChains x) : push f 3 z ∈ nullChains (f x) := by
  classical
  obtain ⟨_, ⟨b, rfl⟩, e, he, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, push_sbdry]
  refine Submodule.add_mem_sup ⟨_, rfl⟩ fun τ hτ => ?_
  obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  rintro ⟨t, ht⟩
  exact he hτ' ⟨t, hf ht⟩

end Chains

/-- A relative cycle with a multiple of the class of another one. -/
theorem sub_smul_mem_nullChains_iff {Y : Type u} [TopologicalSpace Y] {y : Y} {z z' : SChain Y 3}
    (hz : ∀ τ ∈ (sbdry Y 2 z).support, range τ ⊆ ({y}ᶜ : Set Y))
    (hz' : ∀ τ ∈ (sbdry Y 2 z').support, range τ ⊆ ({y}ᶜ : Set Y)) (k : ℤ) :
    z - k • z' ∈ nullChains y ↔ relativeClass ({y}ᶜ : Set Y) z = k • relativeClass {y}ᶜ z' := by
  classical
  have hk : ∀ τ ∈ (sbdry Y 2 (k • z')).support, range τ ⊆ ({y}ᶜ : Set Y) := fun τ hτ =>
    hz' τ (Finsupp.support_smul (by rwa [map_zsmul] at hτ))
  rw [← sub_eq_zero, ← relativeClass_zsmul k z' hz', ← relativeClass_sub z _ hz hk,
    relativeClass_eq_zero_iff _ fun τ hτ => by
      rw [map_sub] at hτ
      exact (Finset.mem_union.1 (Finsupp.support_sub hτ)).elim (hz τ) (hk τ),
    nullChains, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, e, he, h⟩
    exact ⟨b, e, h.symm, fun τ hτ => subset_compl_singleton_iff.2 (he hτ)⟩
  · rintro ⟨b, e, h, he⟩
    exact ⟨_, ⟨b, rfl⟩, e, fun τ hτ h => he τ hτ h rfl, h.symm⟩

variable {O : Set Hyperbolic.UpperHalfSpace} {q : O} {u v : Fin 4 → Hyperbolic.UpperHalfSpace}
  {σ τ : C(Splx 3, O)}

/-- A straight tetrahedron of a chart is a relative cycle off its faces. -/
theorem range_subset_of_straight {Y : Type*} [TopologicalSpace Y] {f : C(O, Y)}
    (hf : Function.Injective f) (hv : AvoidsFaces v q)
    (hσ : ∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t) :
    ∀ ξ ∈ (sbdry Y 2 (single (f.comp σ) 1)).support, range ξ ⊆ ({f q}ᶜ : Set Y) := fun ξ hξ => by
  obtain ⟨i, rfl⟩ := exists_face_of_mem_support_sbdry_single hξ
  rintro _ ⟨t, rfl⟩ h
  exact hv i t ((hσ _).symm.trans (congrArg Subtype.val (hf h)))

/-- Near a point a straight tetrahedron is, up to its sign, one positive tetrahedron. -/
theorem sub_smul_mem_nullChains (hO : IsOpen O) (hu : orientSign u q = 1) (hv : AvoidsFaces v q)
    (hσ : ∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t)
    (hτ : ∀ t, (τ t : Hyperbolic.UpperHalfSpace) = straightSimplex u t) :
    single σ 1 - orientSign v q • single τ 1 ∈ nullChains q := by
  have hu' : AvoidsFaces u q := avoidsFaces_of_orientSign_ne_zero (by rw [hu]; exact one_ne_zero)
  let ι : C(O, Hyperbolic.UpperHalfSpace) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hO.isOpenEmbedding_subtypeVal
  have hσq : ∀ ξ ∈ (sbdry O 2 (single σ 1)).support, range ξ ⊆ ({q}ᶜ : Set O) :=
    range_subset_of_straight (f := .id O) Function.injective_id hv hσ
  have hτq : ∀ ξ ∈ (sbdry O 2 (single τ 1)).support, range ξ ⊆ ({q}ᶜ : Set O) :=
    range_subset_of_straight (f := .id O) Function.injective_id hu' hτ
  rw [sub_smul_mem_nullChains_iff hσq hτq]
  have hm : MapsTo ι ({q}ᶜ : Set O) ({ι q}ᶜ : Set Hyperbolic.UpperHalfSpace) :=
    fun _ hx h => hx (hι.injective h)
  obtain ⟨κ, hκ⟩ := exists_localClass_eq q.1
  have h1 : ∀ {w : Fin 4 → Hyperbolic.UpperHalfSpace} {ρ : C(Splx 3, O)},
      (∀ ξ ∈ (sbdry O 2 (single ρ 1)).support, range ξ ⊆ ({q}ᶜ : Set O)) → AvoidsFaces w q →
      (∀ t, (ρ t : Hyperbolic.UpperHalfSpace) = straightSimplex w t) →
      (relativeHomology.map ℤ ι (subset_univ ({q}ᶜ : Set O))
        (subset_univ ({ι q}ᶜ : Set Hyperbolic.UpperHalfSpace)) (mapsTo_univ _ _) hm 3).hom
        (relativeClass {q}ᶜ (single ρ 1)) = orientSign w q • κ := fun hρ hw h => by
    rw [map_relativeClass ι hm _ hρ, push_single, ← hκ _ hw]
    exact congrArg (fun ξ => relativeClass _ (single ξ 1)) (ContinuousMap.ext h)
  refine (homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ ι hι q isClosed_singleton
    hm 3).1 ((h1 hσq hv hσ).trans ?_)
  rw [map_zsmul]
  refine Eq.symm ((congrArg (orientSign v q • ·) (h1 hτq hu' hτ)).trans ?_)
  simp only [hu, one_smul]

variable {X : Type u} [TopologicalSpace X] [T2Space X] {J : C(O, X)}

/-- A small positive tetrahedron about a point of a chart generates the local homology. -/
theorem bijective_zsmul_relativeClass (hO : IsOpen O) (hJ : IsOpenEmbedding J)
    (hv : orientSign v q = 1)
    (hσ : ∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t) :
    Function.Bijective fun k : ℤ =>
      k • relativeClass ({J q}ᶜ : Set X) (single (J.comp σ) 1) := by
  let e : ULift.{u} Hyperbolic.UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace := Homeomorph.ulift
  have hav : AvoidsFaces v q := avoidsFaces_of_orientSign_ne_zero (by rw [hv]; exact one_ne_zero)
  -- the generator in a copy of hyperbolic space
  obtain ⟨u, hu, -, hgen⟩ := exists_small_generator (trivialStructure.transport e) q.1
  have hau : AvoidsFaces u q := avoidsFaces_of_orientSign_ne_zero (by rw [hu]; exact one_ne_zero)
  let f : C((univ : Set Hyperbolic.UpperHalfSpace), ULift.{u} Hyperbolic.UpperHalfSpace) :=
    ⟨fun p => e.symm p.1, by fun_prop⟩
  have hf : Function.Injective f := e.symm.injective.comp Subtype.val_injective
  let ρ (w : Fin 4 → Hyperbolic.UpperHalfSpace) :
      C(Splx 3, (univ : Set Hyperbolic.UpperHalfSpace)) :=
    ⟨fun t => ⟨straightSimplex w t, trivial⟩, (straightSimplex w).continuous.subtype_mk _⟩
  have hclass : relativeClass {e.symm q}ᶜ (single (f.comp (ρ v)) 1) =
      relativeClass {e.symm q}ᶜ (single (f.comp (ρ u)) 1) := by
    have := push_mem_nullChains hf (sub_smul_mem_nullChains (O := univ) (q := ⟨q, trivial⟩)
      isOpen_univ hu hav (σ := ρ v) (τ := ρ u) (fun _ => rfl) fun _ => rfl)
    rw [map_sub, map_zsmul, push_single, push_single, sub_smul_mem_nullChains_iff
      (range_subset_of_straight hf hav fun _ => rfl) (range_subset_of_straight hf hau fun _ => rfl),
      hv, one_smul] at this
    exact this
  -- the part over the open set
  let U : Set (ULift.{u} Hyperbolic.UpperHalfSpace) := e ⁻¹' O
  let ι : C(U, ULift.{u} Hyperbolic.UpperHalfSpace) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := (hO.preimage e.continuous).isOpenEmbedding_subtypeVal
  let k : U ≃ₜ O := e.subtype fun _ => Iff.rfl
  let g : C(U, X) := ⟨fun x => J (k x), by fun_prop⟩
  have hg : IsOpenEmbedding g := hJ.comp k.isOpenEmbedding
  let τ : C(Splx 3, U) := ⟨fun t => k.symm (σ t), by fun_prop⟩
  have hgτ : g.comp τ = J.comp σ := ContinuousMap.ext fun t => congrArg J (k.apply_symm_apply _)
  have hιτ : ι.comp τ = f.comp (ρ v) := ContinuousMap.ext fun t => congrArg e.symm (hσ t)
  have hface : ∀ (i : Fin 4) (s : stdSimplex ℝ (Fin 3)), τ (stdFace i s) ≠ k.symm q :=
    fun i s h => hav i s ((hσ _).symm.trans (congrArg Subtype.val (k.symm.injective h)))
  rw [relativeClass_single, ← hgτ]
  refine (bijective_zsmul_ofSimplex_comp_iff g hg (congrArg J (k.apply_symm_apply q)) τ hface).2
    ((bijective_zsmul_ofSimplex_comp_iff ι hι rfl τ hface).1 ?_)
  rw [hιτ, ← relativeClass_single]
  show Function.Bijective fun k : ℤ => k • relativeClass {e.symm q}ᶜ (single (f.comp (ρ v)) 1)
  rw [hclass]
  exact hgen

/-- Every point of an open set is in a small positive tetrahedron. -/
theorem exists_small_straight (hO : IsOpen O) (q : O) :
    ∃ (u : Fin 4 → Hyperbolic.UpperHalfSpace) (τ : C(Splx 3, O)), orientSign u q = 1 ∧
      ∀ t, (τ t : Hyperbolic.UpperHalfSpace) = straightSimplex u t := by
  obtain ⟨u, huO, hu⟩ := exists_orientSign_eq_one q.1 (hO.mem_nhds q.2)
  exact ⟨u, ⟨fun t => ⟨_, huO (mem_range_self t)⟩, (straightSimplex u).continuous.subtype_mk _⟩,
    hu, fun _ => rfl⟩

/-- **The local degree of chains.** -/
theorem exists_localDegree (y : X) : ∃ L : SChain X 3 →ₗ[ℤ] ℝ,
    (∀ c : SChain X 4, L (sbdry X 3 c) = 0) ∧
    (∀ e : SChain X 3, (∀ τ ∈ e.support, y ∉ range τ) → L e = 0) ∧
    ∀ (O : Set Hyperbolic.UpperHalfSpace) (J : C(O, X)) (q : O), IsOpen O → IsOpenEmbedding J →
      J q = y → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ (v : Fin 4 → Hyperbolic.UpperHalfSpace) (σ : C(Splx 3, O)),
          (∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t) → AvoidsFaces v q →
            L (single (J.comp σ) 1) = s * orientSign v q := by
  by_cases hy : ∃ (O : Set Hyperbolic.UpperHalfSpace) (J : C(O, X)) (q : O),
    IsOpen O ∧ IsOpenEmbedding J ∧ J q = y
  swap
  · exact ⟨0, fun _ => rfl, fun _ _ => rfl, fun O J q hO hJ hq => (hy ⟨O, J, q, hO, hJ, hq⟩).elim⟩
  obtain ⟨O₀, J₀, q₀, hO₀, hJ₀, rfl⟩ := hy
  obtain ⟨u₀, τ₀, hu₀, hτ₀⟩ := exists_small_straight hO₀ q₀
  have hcyc : ∀ {O : Set Hyperbolic.UpperHalfSpace} {J : C(O, X)} {q : O}
      {u : Fin 4 → Hyperbolic.UpperHalfSpace} {τ : C(Splx 3, O)}, IsOpenEmbedding J →
      orientSign u q = 1 → (∀ t, (τ t : Hyperbolic.UpperHalfSpace) = straightSimplex u t) →
      ∀ ξ ∈ (sbdry X 2 (single (J.comp τ) 1)).support, range ξ ⊆ ({J q}ᶜ : Set X) :=
    fun hJ hu hτ => range_subset_of_straight hJ.injective
      (avoidsFaces_of_orientSign_ne_zero (by rw [hu]; exact one_ne_zero)) hτ
  have hbij := bijective_zsmul_relativeClass hO₀ hJ₀ hu₀ hτ₀
  -- the degree is one on one tetrahedron
  let N := nullChains (J₀ q₀)
  let c₀ : SChain X 3 := single (J₀.comp τ₀) 1
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible ℝ).extension_property
    (LinearMap.toSpanSingleton ℤ (SChain X 3 ⧸ N) (N.mkQ c₀))
    ((injective_iff_map_eq_zero _).2 fun k hk => by
      have hk' : c₀ - (1 - k) • c₀ ∈ N := by
        rw [sub_smul, one_smul, sub_sub_cancel, ← Submodule.Quotient.mk_eq_zero N]
        exact hk
      have := hbij.1 ((one_smul ℤ _).trans
        ((sub_smul_mem_nullChains_iff (hcyc hJ₀ hu₀ hτ₀) (hcyc hJ₀ hu₀ hτ₀) _).1 hk'))
      omega) (LinearMap.toSpanSingleton ℤ ℝ 1)
  have hN : ∀ z ∈ N, h (N.mkQ z) = 0 := fun z hz => by
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 hz, map_zero]
  have h1 : h (N.mkQ c₀) = 1 := by simpa using LinearMap.congr_fun hh 1
  refine ⟨h ∘ₗ N.mkQ, fun c => hN _ (Submodule.mem_sup_left ⟨c, rfl⟩),
    fun e he => hN _ (Submodule.mem_sup_right he), fun O J q hO hJ hq => ?_⟩
  obtain ⟨u, τ, hu, hτ⟩ := exists_small_straight hO q
  have hsub : ∀ {z z' : SChain X 3} {k : ℤ}, z - k • z' ∈ N → h (N.mkQ z) = k * h (N.mkQ z') :=
    fun {z z' k} hz => by
      have := hN _ hz
      rwa [map_sub, map_sub, map_zsmul, map_zsmul, sub_eq_zero, zsmul_eq_mul] at this
  have hJτ := hcyc hJ hu hτ
  have hb := bijective_zsmul_relativeClass hO hJ hu hτ
  rw [hq] at hJτ hb
  obtain ⟨k, hk⟩ := hb.2 (relativeClass {J₀ q₀}ᶜ c₀)
  obtain ⟨k', hk'⟩ := hbij.2 (relativeClass {J₀ q₀}ᶜ (single (J.comp τ) 1))
  have e1 := hsub ((sub_smul_mem_nullChains_iff (hcyc hJ₀ hu₀ hτ₀) hJτ k).2 hk.symm)
  have e2 := hsub ((sub_smul_mem_nullChains_iff hJτ (hcyc hJ₀ hu₀ hτ₀) k').2 hk'.symm)
  rw [h1, mul_one] at e2
  rw [h1, e2] at e1
  refine ⟨k', ?_, fun v σ hσ hv => ?_⟩
  · have : k' * k = 1 := by
      have : (k * k' : ℝ) = 1 := e1.symm
      rw [mul_comm]
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with rfl | rfl <;> simp
  · have := push_mem_nullChains hJ.injective (sub_smul_mem_nullChains hO hu hv hσ hτ)
    rw [map_sub, map_zsmul, push_single, push_single, hq] at this
    rw [LinearMap.comp_apply, hsub this, e2, mul_comm]

/-- **The degree of a chain is constant** on a connected chart that misses its boundary. -/
theorem localDegree_eq (hO : IsOpen O) (hconn : IsPreconnected O) (hJ : IsOpenEmbedding J)
    {L : O → SChain X 3 →ₗ[ℤ] ℝ} (hL : ∀ q (c : SChain X 4), L q (sbdry X 3 c) = 0)
    (hL₀ : ∀ (q : O) (e : SChain X 3), (∀ τ ∈ e.support, J q ∉ range τ) → L q e = 0)
    (hL₁ : ∀ (q : O) v (σ : C(Splx 3, O)),
      (∀ t, (σ t : Hyperbolic.UpperHalfSpace) = straightSimplex v t) → AvoidsFaces v q →
        L q (single (J.comp σ) 1) = orientSign v q) {z : SChain X 3}
    (hz : ∀ τ ∈ (sbdry X 2 z).support, Disjoint (range J) (range τ)) (q q' : O) :
    L q z = L q' z := by
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hconn
  suffices h : IsLocallyConstant fun q => L q z from h.apply_eq_of_preconnectedSpace q q'
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun q => ?_
  obtain ⟨u, τ, hu, hτ⟩ := exists_small_straight hO q
  have hne : orientSign u q ≠ 0 := by rw [hu]; exact one_ne_zero
  obtain ⟨k, hk⟩ := (bijective_zsmul_relativeClass hO hJ hu hτ).2 (relativeClass {J q}ᶜ z)
  obtain ⟨_, ⟨b, rfl⟩, e, he, hbe⟩ := Submodule.mem_sup.1 ((sub_smul_mem_nullChains_iff
    (fun ξ hξ x hx h => disjoint_left.1 (hz ξ hξ) ⟨q, h.symm⟩ hx) (range_subset_of_straight
      hJ.injective (avoidsFaces_of_orientSign_ne_zero hne) hτ) k).2 hk.symm)
  have key : ∀ᶠ r in 𝓝 q, L r z = k := by
    have h1 : ∀ᶠ r : O in 𝓝 q, ∀ ξ ∈ e.support, J r ∉ range ξ :=
      (Filter.eventually_all_finset _).2 fun ξ hξ => J.continuous.continuousAt.eventually
        ((isCompact_range ξ.continuous).isClosed.isOpen_compl.mem_nhds (he hξ))
    filter_upwards [h1, continuousAt_subtype_val.eventually (eventually_orientSign_eq hne)]
      with r hr hr'
    have h2 : orientSign u r = 1 := hr'.trans hu
    rw [← sub_add_cancel z (k • single (J.comp τ) 1), ← hbe, map_add, map_add, hL, hL₀ r e hr,
      map_zsmul, hL₁ r u τ hτ (avoidsFaces_of_orientSign_ne_zero (by rw [h2]; exact one_ne_zero)),
      h2]
    simp
  filter_upwards [key] with r hr
  rw [hr, key.self_of_nhds]

end RefinedNotions
