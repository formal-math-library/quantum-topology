/-
The homology of the branched cover of a filling along a slice disc.
-/
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Coefficients
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Finite
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.BranchMeridian
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.InteriorCover
import Canon.Lemmas.TopologicalTheories.CG.Lifts.Unimodular
import Canon.Lemmas.TopologicalTheories.CG.Piece.TowerAction

/-!
# The branched cover of a filling, counted and spanned

Let `Q` be a filling of the sphere with a slice disc and with the second homology of a solution
that lies off the disc.  In the interior of the branched cover of prime power degree the lifts of
the Lagrangian and of its duals have unimodular intersection numbers, and there are no more classes
modulo the prime than they allow.  So the first homology of the cover is finite and they span the
second.

## Main results

* `FarTopology.CG.finite_and_exists_unimodular_filling`: the branched cover.
-/

open Set Topology CategoryTheory AlgebraicTopology CassonGordon TopManifold SingularHomology
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.CG

variable {Q : Type} [TopologicalSpace Q] [CompactSpace Q] {D : Set Q} {B : Set Q} {Y : Type}
  [MetricSpace Y] {e : C(Y, Q)}

/-- **The branched cover of the filling.** -/
theorem finite_and_exists_unimodular_filling (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D B) (h1 : Subsingleton (integralH1 Q))
    {N W : Type} [TopologicalSpace N] [ConnectedSpace N] [CompactSpace N] [TopologicalSpace W]
    {m : ℕ} (hm : 2 ≤ m) {i : C(N, W)} (hi : IsSolution m i) (ι : C(W, Q))
    (hι : IsOpenEmbedding fun x : ↥(boundary 4 W)ᶜ => ι x) (hdisj : Disjoint (range ι) D)
    (hH : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)))
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {π : E → ↥Dᶜ} {τ : E ≃ₜ E}
    (hb : IsTotallyBranched π τ) (hπ : IsCoveringMap π) {n : ℕ} (hn : IsPrimePow n)
    (hcard : ∀ y, Nat.card (π ⁻¹' {y}) = n) {M : Type} [TopologicalSpace M]
    (Φ : C(M, Completion π)) (hΦ : range Φ ⊆ boundary 4 (Completion π)) :
    Finite (integralH1 (Completion π)) ∧
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (z : κ → singularChain (Completion π) 2)
      (ζ : κ → singularCochain (Completion π) ℤ 2),
      (∀ a, singularCoboundary ℤ (Completion π) ℤ 2 (ζ a) = 0) ∧
      (∀ a, singularCochainMap ℤ ℤ 2 Φ (ζ a) = 0) ∧
      IsUnit (Matrix.of fun a b => linearCombination ℤ (ζ b) (z a)).det ∧
      ∀ c : singularChain (Completion π) 2, singularChainBoundary (Completion π) 2 c = 0 →
        ∃ (N : ℤ) (a : κ → ℤ) (C : singularChain (Completion π) 3), N ≠ 0 ∧
          singularChainBoundary (Completion π) 3 C = N • c - ∑ l, a l • z l := by
  classical
  obtain ⟨p, a, hp, -, rfl⟩ := hn
  have hp' : p.Prime := hp.nat_prime
  have : Fact p.Prime := ⟨hp'⟩
  have hn0 : 0 < p ^ a := pow_pos hp'.pos a
  have : NeZero (p ^ a) := ⟨hn0.ne'⟩
  have := hQ.t2Space
  have hS := hD.isProperSubmanifold
  have hV := hb.isTopologicalManifold hπ hn0 hcard hQ hS
  have := hV.t2Space
  have := compactSpace_completion hS.2.1 hπ fun y =>
    (Nat.card_pos_iff.1 ((hcard y).symm ▸ hn0)).2
  have hbd := hb.mem_boundary_iff hπ hn0 hcard hQ hS
  have hopen : IsOpen (boundary 4 Q)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hQ.exists_halfSpace_chart).isOpen_compl
  have hopenV : IsOpen (boundary 4 (Completion π))ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hV.exists_halfSpace_chart).isOpen_compl
  obtain ⟨f, f', E₀, _, _, π₀, G, h, hf, hfr, hflat, hf', hfr', hflat', hcov, hsurj, hG, hfib,
    hGn, hfree, hproj⟩ := exists_interiorCover hQ he heb hD hb hπ hn0 hcard
  obtain ⟨e₁, -⟩ := exists_natural_homologyEquiv 1
  obtain ⟨e₂, -⟩ := exists_natural_homologyEquiv 2
  have := subsingleton_homologyOne_interior hQ he heb h1
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(boundary 4 Q)ᶜ)) := (e₁ _).symm.injective.subsingleton
  -- the interior of the solution
  let M₂ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  obtain ⟨⟨hW, hWc, -, -⟩, -⟩ := hi.isH1Bordism
  have := Supplements.isTorsionFree_of_isSolution hi
  have := finite_homology hW 2
  let b := Module.finBasis ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W))
  have hWo : IsOpen (boundary 4 W)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hW.exists_halfSpace_chart).isOpen_compl
  have hnb : ∀ x : ↥(boundary 4 W)ᶜ, ι x ∉ boundary 4 Q := fun x hx => by
    have h' := (mem_boundary_iff_of_isOpenEmbedding hι x).1 hx
    rw [boundary_subtype_of_isOpen hWo] at h'
    exact x.2 h'
  let j : C(↥(boundary 4 W)ᶜ, ↥(range f)ᶜ) := ⟨fun x => ⟨⟨ι x, hnb x⟩,
    fun hx => disjoint_left.1 hdisj (mem_range_self _) (hfr.subset hx)⟩, by fun_prop⟩
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp j
    hf.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    (IsOpenEmbedding.of_comp (fun x : ↥(boundary 4 W)ᶜ => (⟨ι x, hnb x⟩ : ↥(boundary 4 Q)ᶜ))
      hopen.isOpenEmbedding_subtypeVal hι)
  have hH' := (bijective_homologyMap_ulift_iff 2 ι).1 hH
  have hWi := bijective_homologyMap_interior hW (ModuleCat.of ℤ ℤ) 2
  have hQi := bijective_homologyMap_interior hQ (ModuleCat.of ℤ ℤ) 2
  have h₂ : Function.Surjective (M₂.map (TopCat.ofHom (complIncl f))).hom := fun x => by
    obtain ⟨w, hw⟩ := hH'.2 ((M₂.map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 4 Q)ᶜ, Q)))).hom x)
    obtain ⟨z, rfl⟩ := hWi.2 w
    refine ⟨(M₂.map (TopCat.ofHom j)).hom z, hQi.1 ?_⟩
    rw [← hw, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  obtain ⟨d, hd⟩ := exists_bijective_degree hf hflat h₂
  -- the generators of the second homology
  let b' := ((b.map (e₂ (TopCat.of W))).map (LinearEquiv.ofBijective _ hH')).map
    (LinearEquiv.ofBijective _ hQi).symm
  have hgen : ∀ x, ∃ c : Fin _ → ℤ, x = ∑ l, c l • b' l := fun x =>
    ⟨fun l => b'.repr x l, (b'.sum_repr x).symm.trans
      (Finset.sum_congr rfl fun l _ => (int_smul_eq_zsmul inferInstance _ _))⟩
  -- finiteness in the interior upstairs
  have hfin : ∀ k', Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) k').obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(boundary 4 (Completion π))ᶜ)) := fun k' => by
    obtain ⟨ek, -⟩ := exists_natural_homologyEquiv k'
    have := finite_homology_interior hV k'
    exact Module.Finite.equiv (ek _)
  have := hfin 1
  obtain ⟨μ, hμ, hdμ⟩ := exists_branchMeridian hopen hf hfr hflat hb hπ hn0 hcard
    (fun v hv h' => hv ((hbd v).1 h')) hfr' h hproj d hd.2
  obtain ⟨hfin₁, s, hs, hcov₂⟩ := finite_and_card_branched_cover hf hflat b' hgen d hd.2 G hcov
    hsurj hG hfib hGn hfree hf' hflat' h μ hμ hdμ
  -- transfer to the whole cover
  let incl : C(↥(boundary 4 (Completion π))ᶜ, Completion π) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨?_, ?_⟩
  · exact Finite.of_equiv _ (((Equiv.ofBijective _
      (bijective_homologyMap_interior hV (ModuleCat.of ℤ ℤ) 1)).trans
        (e₁ (TopCat.of (Completion π))).symm.toEquiv))
  let := generatorAction G hGn
  have hq := isQuotientCoveringMap_of_generator hGn hcov hsurj hG hfib hfree
  have : ContinuousConstSMul (Multiplicative (ZMod (p ^ a))) E₀ := ⟨hq.continuous_const_smul⟩
  let eV : C(E₀, Completion π) := incl.comp ((complIncl f').comp (h : C(E₀, ↥(range f')ᶜ)))
  have heV : IsOpenEmbedding eV := hopenV.isOpenEmbedding_subtypeVal.comp
    (hf'.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding)
  have hje : Disjoint (range Φ) (range eV) := by
    rw [disjoint_left]
    rintro _ hv ⟨w, rfl⟩
    exact (h w).1.2 (hΦ hv)
  let ci : C(↥(manifoldInterior 4 W), ↥(boundary 4 W)ᶜ) := ⟨fun x => ⟨x.1, x.2⟩, by fun_prop⟩
  have hci : IsOpenEmbedding ci := IsOpenEmbedding.of_comp ci hWo.isOpenEmbedding_subtypeVal
    hW.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have hbij₂ := bijective_homologyMap_interior hV (ModuleCat.of ℤ ℤ) 2
  have := hfin 2
  have : Module.Finite ℤ (M₂.obj (TopCat.of (Completion π))) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ hbij₂)
  have hcard' : ∃ s' : Finset (M₂.obj (TopCat.of (Completion π))),
      s'.card ≤ p ^ (Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) *
          Fintype.card (Multiplicative (ZMod (p ^ a)))) ∧
      ∀ x, ∃ y ∈ s', ∃ v, x = y + p • v := by
    refine ⟨s.image (M₂.map (TopCat.ofHom incl)).hom, Finset.card_image_le.trans (hs.trans_eq ?_),
      fun x => ?_⟩
    · rw [Fintype.card_multiplicative, ZMod.card]
    · obtain ⟨x', rfl⟩ := hbij₂.2 x
      obtain ⟨y, hy, v, rfl⟩ := hcov₂ x'
      exact ⟨_, Finset.mem_image_of_mem _ hy, (M₂.map (TopCat.ofHom incl)).hom v,
        by rw [map_add, map_nsmul]⟩
  obtain ⟨κ, hκ, hκ', z, ζ, -, hζ, hζΦ, hdet, hspan⟩ := exists_unimodular_lifts hm hi (j.comp ci)
    (hj.comp hci) hq eV heV Φ hje hcard'
  exact ⟨κ, hκ, hκ', z, ζ, hζ, hζΦ, hdet, hspan⟩

end FarTopology.CG
