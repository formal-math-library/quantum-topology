/-
The intersection form of a compact oriented manifold, with or without boundary.
-/
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Manifold.FundamentalCycleCorners
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.SignatureUniqueCorners
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.MixedLemmas.Duality.Number

/-!
# The intersection form of a compact manifold with boundary

Let `M` be a compact oriented smooth manifold, possibly with boundary or corners.  Every homology
class of `M` can be pushed into the interior, where it is dual to a cocycle with compact support;
by excision that cocycle extends to a relative cocycle of `(M, ∂M)`.  So every class is the cap
product of a fundamental cycle with a relative cocycle.  Fundamental cycles differ by boundaries
and chains in `∂M`, and in dimension `2k` the manifold has exactly one intersection form.

## Main results

* `Manifold.IsFundamentalCycle.exists_isCapClass`: Lefschetz duality is onto.
* `Manifold.existsUnique_isHomologyIntersectionForm_of_compactSpace`: the intersection form.
-/

open AlgebraicTopology CategoryTheory Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- Two chains which represent the orientation on a compact set of interior points are homologous
relative to the complement of the set. -/
theorem homologousRel_compl_of_isLocalCycleAt [IsManifold I 1 M] {o : Orientation I M} {n : ℕ}
    (hn : finrank ℝ E = n) {A : Set M} (hA : IsCompact A) (hi : ∀ x ∈ A, I.IsInteriorPoint x)
    {z z' : singularChain M n} (hz : singularChainBoundary M n z ∈ singularChainsIn M Aᶜ (n - 1))
    (hz' : singularChainBoundary M n z' ∈ singularChainsIn M Aᶜ (n - 1))
    (hl : ∀ x ∈ A, IsLocalCycleAt o z x) (hl' : ∀ x ∈ A, IsLocalCycleAt o z' x) :
    HomologousRel Aᶜ z z' :=
  HomologousRel.of_sub ((isLocallyDetected_of_isInteriorPoint hn hA hi).2 (z' - z)
    (by rw [map_sub]; exact Submodule.sub_mem _ hz' hz) fun x hx => by
      obtain ⟨e, u, hu, he⟩ := IsLocalCycleAt.homologousRel hn (hi x hx) (hl x hx) (hl' x hx)
      exact ⟨-e, -u, Submodule.neg_mem _ hu, by rw [map_neg, he]; abel⟩)

/-- The cap product of a relative coboundary with a relative cycle is a boundary. -/
theorem exists_boundary_eq_capChain_of_mem_relativeCoboundaries {X : Type} [TopologicalSpace X]
    {S : Set X} {p q n : ℕ} (hn : p + q = n) {γ : singularCochain X ℤ q}
    (hγ : γ ∈ relativeCoboundaries ℤ X ℤ S q) {ν : singularChain X n}
    (hν : singularChainBoundary X n ν ∈ singularChainsIn X S (n - 1)) :
    ∃ e, singularChainBoundary X (p + 1) e = capChain p q n γ ν := by
  cases q with
  | zero =>
    rw [show γ = 0 from hγ, capChain_zero_left]
    exact ⟨0, map_zero _⟩
  | succ q =>
    obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 hγ
    refine ⟨(-1 : ℤ) ^ (p + 1) • capChain (p + 1) q n η ν, ?_⟩
    rw [map_smul, singularChainBoundary_capChain p q n (by omega) η ν,
      capChain_eq_zero_of_mem_relativeCochains hη hν, zero_add, smul_smul, ← mul_pow]
    simp

/-- A cocycle with compact support in an open subset extends, up to a coboundary with the same
support, to a cocycle of the space. -/
theorem exists_relativeCocycle_sub_mem {X : Type} [TopologicalSpace X] [T2Space X]
    (U : TopologicalSpace.Opens X) {K : Set U} (hK : IsCompact K) {q : ℕ}
    {α : singularCochain U ℤ q} (hα : α ∈ relativeCocycles ℤ U ℤ Kᶜ q) :
    ∃ β ∈ relativeCocycles ℤ X ℤ (Subtype.val '' K)ᶜ q,
      singularCochainMap ℤ ℤ q ⟨Subtype.val, continuous_subtype_val⟩ β - α ∈
        relativeCoboundaries ℤ U ℤ Kᶜ q := by
  let ι : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hV : ι ⁻¹' (Subtype.val '' K)ᶜ = Kᶜ := by
    rw [preimage_compl]
    exact congrArg _ (preimage_image_eq K Subtype.val_injective)
  rw [← hV] at hα ⊢
  have hc : IsClosed (Subtype.val '' K : Set X) := (hK.image continuous_subtype_val).isClosed
  obtain ⟨b, hb⟩ := (relativeCohomology.bijective_map_excision ℤ ℤ ι
    Topology.IsEmbedding.subtypeVal (Subtype.val '' K)ᶜ (by
      rw [hc.isOpen_compl.interior_eq, show range ι = (U : Set X) from Subtype.range_coe,
        U.isOpen.interior_eq]
      refine eq_univ_of_forall fun x => (em (x ∈ (Subtype.val '' K : Set X))).imp ?_ id
      rintro ⟨y, -, rfl⟩
      exact y.2) q fun _ h => h).2 (Submodule.Quotient.mk ⟨α, hα⟩)
  obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact ⟨β.1, β.2, (Submodule.Quotient.eq ((relativeCoboundaries ℤ U ℤ _ q).submoduleOf _)).1 hb⟩

variable [IsManifold I ∞ M] [CompactSpace M]

variable (I) in
/-- Every homology class of a compact manifold is the class of a cycle in the interior. -/
theorem exists_chainClass_push_eq (U : TopologicalSpace.Opens M) (hU : I.interior M ⊆ U) {p : ℕ}
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    ∃ c : singularChain U p, singularChainBoundary U p c = 0 ∧
      MixedLemmas.chainClass (singularChainPush p ⟨Subtype.val, continuous_subtype_val⟩ c) = x := by
  obtain ⟨g, hg, hg0, -, hgi⟩ := exists_inward_push (I := I) (M := M) isCompact_univ
  have hgc : Continuous fun z : ℝ × M => g z.1 z.2 := hg.continuous
  let f : C(M, U) := ⟨fun x => ⟨g 1 x, hU (hgi 1 one_pos x trivial)⟩,
    (hgc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (ModuleCat.of ℤ (ULift.{0} ℤ))
  have hι : F.map (TopCat.ofHom f) ≫ F.map (TopCat.ofHom ι) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    refine singularHomologyFunctor_map_eq_of_homotopic _ p (.symm ⟨⟨⟨fun z => g z.1 z.2,
      hgc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
      hg0, fun x => rfl⟩⟩)
  obtain ⟨c, hc, h⟩ := MixedLemmas.exists_chainClass_eq ((F.map (TopCat.ofHom f)).hom x)
  refine ⟨c, hc, (MixedLemmas.map_chainClass ι hc).symm.trans ?_⟩
  rw [h]
  exact congrArg (fun φ => φ.hom x) hι

/-- **Lefschetz duality is onto.**  Every homology class of a compact oriented manifold is the cap
product of a fundamental cycle with a relative cocycle. -/
theorem IsFundamentalCycle.exists_isCapClass {o : Orientation I M} {p q : ℕ} (h0 : p + q ≠ 0)
    {μ : singularChain M (p + q)} (hμ : IsFundamentalCycle o μ)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    ∃ α : relativeCocycles ℤ M ℤ (I.boundary M) q,
      IsHomologyIntersectionForm.IsCapClass μ α.1 x := by
  let U : TopologicalSpace.Opens M := ⟨I.interior M, I.isOpen_interior (n := ∞) (by simp)⟩
  let ι : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨c, hc, rfl⟩ := exists_chainClass_push_eq I U subset_rfl x
  have hU : ∀ x : U, I.IsInteriorPoint x := fun x => x.2
  obtain ⟨α, K, hK, -, hα, ν, -, hν, e, -, he⟩ := (MixedLemmas.Duality.hasDuality_of_isOpen
    (isOrientation_isLocalCycleAt (o.restrictOpens U) hμ.1 h0 hU) h0 isOpen_univ).exists_isDual rfl
    c ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _) hc
  obtain ⟨β, hβ, hβα⟩ := exists_relativeCocycle_sub_mem U hK hα
  have hi : ∀ x ∈ (Subtype.val '' K : Set M), I.IsInteriorPoint x := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hb : I.boundary M ⊆ (Subtype.val '' K)ᶜ := fun x hx h =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hi x h) hx
  have hμb := singularChainsIn_mono hb _ hμ.2.1
  have hνb : singularChainBoundary M (p + q) (singularChainPush (p + q) ι ν) ∈
      singularChainsIn M (Subtype.val '' K)ᶜ (p + q - 1) :=
    hν.singularChainBoundary_singularChainPush_mem (f := ι) Subtype.val_injective
  -- the two fundamental chains agree near the support
  obtain ⟨w, u, hu, hw⟩ := homologousRel_compl_of_isLocalCycleAt hμ.1
    (hK.image continuous_subtype_val) hi hνb hμb (o := o) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hν.2 x hx).push hμ.1 ι (hU x) x.2
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        (o.restrictOpens_preserves U x) fun y hy => Subtype.ext hy) fun x hx => hμ.2.2 x (hi x hx)
  have hβ' : β ∈ relativeCocycles ℤ M ℤ (I.boundary M) q :=
    ⟨relativeCochains_le_of_subset hb q hβ.1, hβ.2⟩
  refine ⟨⟨β, hβ'⟩, (IsHomologyIntersectionForm.isCapClass_iff hβ' hμ.2.1).2 ?_⟩
  refine .trans ?_ (cycleClass_capChain_eq_of_sub_sub_mem hβ hμb hνb hu hw).symm
  obtain ⟨a, ha⟩ := exists_boundary_eq_capChain_of_mem_relativeCoboundaries rfl hβα hν.1 (p := p)
  refine (cycleClass_symm_eq_iff _ _
    (by rw [singularChainBoundary_singularChainPush, hc, map_zero])
    (singularChainBoundary_capChain_of_mem_relativeCocycles p q _ rfl hβ hνb)).2
    ⟨-singularChainPush (p + 1) ι (e + a), ?_⟩
  have h := capChain_add_left p q (p + q) α (singularCochainMap ℤ ℤ q ι β - α) ν
  rw [add_sub_cancel] at h
  rw [map_neg, singularChainBoundary_singularChainPush, map_add, capChain_singularChainPush, h,
    ← ha, he, ← map_sub, ← map_neg]
  congr 1
  abel

/-- **The intersection form.**  A compact oriented manifold of positive dimension `2k`, with or
without boundary, has exactly one intersection form `Manifold.IsHomologyIntersectionForm` on
`H_k(M; ℤ)`. -/
theorem existsUnique_isHomologyIntersectionForm_of_compactSpace (o : Orientation I M) {k : ℕ}
    (hk : k ≠ 0) (hn : finrank ℝ E = k + k) :
    ∃! Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)), IsHomologyIntersectionForm o Q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨μ, hμ⟩ := exists_isFundamentalCycle_of_corners o hn
  refine existsUnique_isHomologyIntersectionForm (fun z z' hz hz' => ?_) hμ
    fun x => hμ.exists_isCapClass (by omega) x
  obtain ⟨w, u, hu, hw⟩ := IsFundamentalCycle.homologousRel_boundary_of_corners (n := k + 1 + k)
    hz' hz
  exact ⟨u, hu, w, hw⟩

end Manifold
