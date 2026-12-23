/-
The fundamental group of a surface with boundary and the loops in the boundary.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# Loops of a surface with boundary

The fundamental group of a compact oriented surface with boundary is free, and the boundary
circles, up to their direction, are the words of the punctures in a free basis.  So there are two
loops that do not commute unless the surface is a disc or an annulus, and a boundary circle has
infinite order unless it is a disc.

## Main results

* `StatementNotions.OpenModuli.exists_boundary_circles_basis`: the boundary circles in a basis.
* `StatementNotions.OpenModuli.exists_not_commute`: two loops that do not commute.
* `StatementNotions.OpenModuli.homotopic_refl_of_map`: a loop in the boundary that is
  null-homotopic in the surface is null-homotopic in the boundary.
-/

open Set Function Metric Topology Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The word of a puncture is not trivial unless the surface is a plane. -/
theorem peripheralWord_ne_one {g m : ℕ} (h : g ≠ 0 ∨ m ≠ 0) (k : Fin (m + 1)) :
    peripheralWord g m k ≠ 1 := by
  induction k using Fin.lastCases with
  | cast j => simp
  | last =>
    intro h1
    rw [peripheralWord_last, inv_eq_one] at h1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine surfaceRelator_ne_one (h.resolve_right (by simp)) ?_
      let f : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin 0) →* FreeGroup (Fin g ⊕ Fin g) :=
        FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)
      have hf : f.comp (FreeGroup.map Sum.inl) = MonoidHom.id _ := by ext; simp [f]
      rw [List.ofFn_zero, List.prod_nil, mul_one] at h1
      exact (DFunLike.congr_fun hf _).symm.trans ((congrArg f h1).trans (map_one f))
    · let f : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m) →* Multiplicative ℤ :=
        FreeGroup.lift (Sum.elim (fun _ => 1) fun _ => Multiplicative.ofAdd 1)
      have hf : f.comp (FreeGroup.map Sum.inl) = 1 := by ext; simp [f]
      have h2 := (congrArg f h1).trans (map_one f)
      rw [map_mul, show f (FreeGroup.map Sum.inl _) = 1 from DFunLike.congr_fun hf _, one_mul,
        map_list_prod, List.map_ofFn] at h2
      simp [f, Function.comp_def, List.ofFn_const, ← ofAdd_nsmul, hm.ne'] at h2

/-- **The boundary circles in a free basis.**  A surface of type `(g, m + 1, 0)` has `m + 1`
disjoint boundary circles, and its fundamental group is free with the circles, up to their
direction, as the words of the punctures. -/
theorem exists_boundary_circles_basis {S : Type*} [TopologicalSpace S] {g m : ℕ}
    (hS : IsOfType S g (m + 1) 0) :
    ∃ c : Fin (m + 1) → C(Circle, S), (∀ k, Injective (c k)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (⋃ k, range (c k)) = {x | ¬ IsPlanarAt x} ∧
      ∀ x : S, ∃ ψ : FundamentalGroup S x ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m), ∀ k, ∃ ε : ℤˣ,
        FundamentalGroup.RepresentsLoop (ψ.symm (peripheralWord g m k ^ (ε : ℤ))) (c k) := by
  have hS' := hS
  obtain ⟨D, P, hD, hdisj, hDP, hP, ⟨e⟩⟩ := hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
  have hsph : ∀ z : Circle, circlePlane z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (norm_circlePlane z)
  have hmem : ∀ j z, D j (circlePlane z) ∈
      ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := fun j z =>
    circles_subset_compl_discs D _ (fun j => (hD j).injective) hdisj hDP
      (mem_iUnion.2 ⟨j, circlePlane z, hsph z, rfl⟩)
  have hiff : ∀ x, ¬ IsPlanarAt x ↔ (e x : standard g) ∈ ⋃ j, D j '' sphere 0 1 := fun x => by
    rw [← isPlanarAt_homeomorph_iff e]
    exact not_isPlanarAt_compl_discs_iff (M := ↥(standard g)) D _ hM
      (fun j => (hD j).continuous) (Finset.finite_toSet _) (e x)
  refine ⟨fun j => ⟨fun z => e.symm ⟨D j (circlePlane z), hmem j z⟩,
    e.symm.continuous.comp (((hD j).continuous.comp continuous_circlePlane).subtype_mk _)⟩,
    fun i z w h => ?_, fun i j hij => ?_, ?_, fun x => ?_⟩
  · exact injective_circlePlane ((hD i).injective (congrArg Subtype.val (e.symm.injective h)))
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hdisj hij) ⟨_, sphere_subset_closedBall (hsph z), rfl⟩
      ⟨_, sphere_subset_closedBall (hsph w), congrArg Subtype.val (e.symm.injective hw)⟩
  · ext x
    rw [mem_ofPred_eq, hiff, mem_iUnion, mem_iUnion]
    refine exists_congr fun j => ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, hsph z, by simp⟩
    · rintro ⟨u, hu, hux⟩
      rw [← range_circlePlane] at hu
      obtain ⟨z, rfl⟩ := hu
      exact ⟨z, e.symm_apply_eq.2 (Subtype.ext hux)⟩
  -- the surface without the centres of the discs
  let ι : ↥((range fun k => D k 0)ᶜ : Set (standard g)) → standard g := Subtype.val
  have hκ : ∀ s, (e s : standard g) ∈ ((range fun k => D k 0)ᶜ : Set (standard g)) := by
    rintro s ⟨k, hk⟩
    exact (e s).2 (Or.inl (mem_iUnion.2 ⟨k, 0, by simp, hk⟩))
  let κ : C(S, ↥((range fun k => D k 0)ᶜ : Set (standard g))) :=
    ⟨fun s => ⟨e s, hκ s⟩, (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
  have hT : IsOfType ↥(standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  obtain ⟨he, hhe⟩ := exists_homotopyEquiv_compl_balls (S := ↥((range fun k => D k 0)ᶜ : Set _))
    hD hdisj IsEmbedding.subtypeVal Subtype.range_coe κ
    (show IsEmbedding (Subtype.val ∘ e) from IsEmbedding.subtypeVal.comp e.isEmbedding) (by
      rw [show (fun z => ((κ z : ↥((range fun k => D k 0)ᶜ : Set (standard g))) : standard g)) =
        Subtype.val ∘ e from rfl, range_comp, e.range_coe, image_univ, Subtype.range_coe]
      simp)
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_freeGroup_punctured hT
    (S := ↥((range fun k => D k 0)ᶜ : Set _)) IsEmbedding.subtypeVal hD hdisj Subtype.range_coe
    (he x)
  refine ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv he x).trans ψ, fun k => ?_⟩
  obtain ⟨ε, hε⟩ := hψ k
  have := IsOfType.pathConnectedSpace hS'
  refine ⟨ε, ?_⟩
  set u := peripheralWord g m k ^ (ε : ℤ)
  obtain ⟨β, hβ⟩ := FundamentalGroup.exists_representsLoop x
    (⟨fun z => e.symm ⟨D k (circlePlane z), hmem k z⟩,
      e.symm.continuous.comp (((hD k).continuous.comp continuous_circlePlane).subtype_mk _)⟩ :
      C(Circle, S))
  refine (hβ.iff_isConj).2 ?_
  let E := FundamentalGroup.mulEquivOfHomotopyEquiv he x
  have h1 := E.symm.toMonoidHom.map_isConj
    ((hβ.map he.toFun).isConj (hε _ fun z => by rw [hhe]; simp [κ]))
  exact Eq.subst (motive := fun b => IsConj b _) (E.symm_apply_apply β) h1

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

omit [CompactSpace S] [T2Space S] [ConnectedSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The boundary of the manifold consists of the points that are not planar. -/
theorem boundary_eq : (𝓡∂ 2).boundary S = {x | ¬ IsPlanarAt x} := by
  rw [← ModelWithCorners.compl_interior,
    interior_eq_setOf_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin]
  rfl

/-- The type of a bordered surface, with its number of circles written as a successor. -/
theorem exists_isOfType_succ (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) : ∃ g m, IsOfType S g (m + 1) 0 := by
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  obtain ⟨x, hx⟩ := hb
  rcases h : Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) with - | m
  · rw [h] at hg
    rw [boundary_eq] at hx
    exact absurd (hg.isPlanarAt_of_closed x) hx
  · exact ⟨g, m, h ▸ hg⟩

/-- **Two loops that do not commute** on a compact surface with boundary which is neither a disc
nor an annulus. -/
theorem exists_not_commute (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hann : IsEmpty (S ≃ₜ Circle × I)) (x : S) :
    ∃ a b : FundamentalGroup S x, a * b ≠ b * a := by
  obtain ⟨g, m, hS⟩ := exists_isOfType_succ o hb
  obtain ⟨_, _, _, _, h⟩ := exists_boundary_circles_basis hS
  obtain ⟨ψ, -⟩ := h x
  have hn : Nontrivial ((Fin g ⊕ Fin g) ⊕ Fin m) := by
    rw [← Fintype.one_lt_card_iff_nontrivial]
    simp only [Fintype.card_sum, Fintype.card_fin]
    by_contra hlt
    obtain ⟨rfl, rfl | rfl⟩ : g = 0 ∧ (m = 0 ∨ m = 1) := by omega
    · exact hdisc.false (nonempty_homeomorph_of_isOfType hS isOfType_closedBall_complex).some
    · exact hann.false (nonempty_homeomorph_of_isOfType hS isOfType_cylinder).some
  by_contra! hcomm
  obtain ⟨i, -, -⟩ := id hn
  have hi : FreeGroup.of i ∈ Subgroup.center (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin m)) :=
    Subgroup.mem_center_iff.2 fun w => ψ.symm.injective (by rw [map_mul, map_mul, hcomm])
  rw [FreeGroup.center_eq_bot, Subgroup.mem_bot] at hi
  exact FreeGroup.of_ne_one _ hi

/-- **A loop in the boundary that is null-homotopic in the surface** is null-homotopic in the
boundary, unless the surface is a disc. -/
theorem homotopic_refl_of_map (o : Manifold.Orientation (𝓡∂ 2) S)
    (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1)) {x : (𝓡∂ 2).boundary S} (p : Path x x)
    (hp : (p.map continuous_subtype_val).Homotopic (Path.refl (x : S))) :
    p.Homotopic (Path.refl x) := by
  obtain ⟨g, m, hS⟩ := exists_isOfType_succ o ⟨x, x.2⟩
  obtain ⟨c, hcinj, hcdisj, hcb, hψ⟩ := exists_boundary_circles_basis hS
  rw [← boundary_eq] at hcb
  have hmem : ∀ k z, c k z ∈ (𝓡∂ 2).boundary S := fun k z =>
    hcb ▸ mem_iUnion.2 ⟨k, mem_range_self z⟩
  -- the circle through the base point contains the loop
  obtain ⟨k, z, hz⟩ : ∃ k z, c k z = x := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcb.symm.subset x.2)
    exact ⟨k, hk⟩
  let b : C(Circle, (𝓡∂ 2).boundary S) :=
    ⟨fun z => ⟨c k z, hmem k z⟩, (c k).continuous.subtype_mk _⟩
  obtain rfl : b z = x := Subtype.ext hz
  have hrange : ∀ t, (p t : S) ∈ range (c k) := by
    have hf : Continuous fun t => (p t : S) := continuous_subtype_val.comp p.continuous
    have h1 : IsClosed {t | (p t : S) ∈ range (c k)} :=
      (isCompact_range (c k).continuous).isClosed.preimage hf
    have h2 : IsClosed {t | (p t : S) ∈ ⋃ j ∈ ({k}ᶜ : Set (Fin (m + 1))), range (c j)} :=
      ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (c j).continuous).isClosed).preimage hf
    have h3 : {t | (p t : S) ∈ ⋃ j ∈ ({k}ᶜ : Set (Fin (m + 1))), range (c j)}ᶜ =
        {t | (p t : S) ∈ range (c k)} := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, not_exists]
      constructor
      · intro h
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcb.symm.subset (p t).2)
        by_cases hjk : j = k
        · exact hjk ▸ hj
        · exact absurd hj (h j hjk)
      · exact fun h j hj hj' => disjoint_left.1 (hcdisj (Ne.symm hj)) h hj'
    have h4 : IsClopen {t | (p t : S) ∈ range (c k)} := ⟨h1, h3 ▸ h2.isOpen_compl⟩
    exact fun t => (h4.eq_univ ⟨0, by simp [b]⟩).symm.subset (mem_univ t)
  have hemb := ((c k).continuous.isClosedEmbedding (hcinj k)).isEmbedding
  let w : Path z z :=
    { toFun := fun t => hemb.toHomeomorph.symm ⟨p t, hrange t⟩
      continuous_toFun := hemb.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp p.continuous).subtype_mk _)
      source' := hemb.toHomeomorph.symm_apply_eq.2 (Subtype.ext (by simp [b]))
      target' := hemb.toHomeomorph.symm_apply_eq.2 (Subtype.ext (by simp [b])) }
  have hw : w.map b.continuous = p := by
    ext t
    exact congrArg (Subtype.val : range (c k) → S)
      (hemb.toHomeomorph.apply_symm_apply ⟨(p t : S), hrange t⟩)
  -- the loop is a power of the circle, which has infinite order in the surface
  obtain ⟨ψ, hψ⟩ := hψ (c k z)
  obtain ⟨ε, hε⟩ := hψ k
  let u : FundamentalGroup Circle z := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w)
  let g₀ := (Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd 1)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, g₀ ^ n = u :=
    ⟨(Circle.fundamentalGroupEquiv z u).toAdd, (Circle.fundamentalGroupEquiv z).injective (by
      rw [map_zpow, MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])⟩
  have h1 : FundamentalGroup.map (c k) z u = 1 := by
    rw [← hw] at hp
    exact congrArg FundamentalGroup.fromPath (Quotient.sound hp)
  have h2 : FundamentalGroup.RepresentsLoop (FundamentalGroup.map (c k) z g₀) (c k) := by
    have h := ((Circle.representsLoop_iff (ContinuousMap.id Circle) g₀).2 (by
      rw [MulEquiv.apply_symm_apply, Circle.degree_id])).map (c k)
    simpa using h
  have h3 : n = 0 := by
    rw [← hn, map_zpow] at h1
    obtain ⟨a, ha⟩ := isConj_iff.1 (h2.isConj hε)
    have h4 : ψ.symm (peripheralWord g m k ^ (ε : ℤ)) ^ n = 1 := by
      rw [← ha, conj_zpow, h1, mul_one, mul_inv_cancel]
    rw [← map_zpow, ← zpow_mul, MulEquiv.map_eq_one_iff, IsMulTorsionFree.zpow_eq_one_iff_right
      (peripheralWord_ne_one (by
        by_contra! h
        obtain ⟨rfl, rfl⟩ := h
        exact hdisc.false (nonempty_homeomorph_of_isOfType hS isOfType_closedBall_complex).some)
        k)] at h4
    exact (mul_eq_zero.1 h4).resolve_left ε.ne_zero
  rw [h3, zpow_zero] at hn
  have h6 : w.Homotopic (Path.refl z) := Quotient.exact hn.symm
  rw [← hw]
  exact h6.map b

end StatementNotions.OpenModuli
