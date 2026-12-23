/-
Essential tori of a compact 3-manifold and of its interior.
-/
import Canon.Bridge.Proofs.Manifold3.EssentialTorus
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Links3.Proofs.Manifold3.EssentialAnnulus
import Canon.Lemmas.Manifold3.Proofs.EndTorus.Parallel
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Essential tori of the interior of a compact 3-manifold

For a torus in the interior of a compact orientable 3-manifold, parallel to the boundary means
parallel to an end of the interior.  So it is essential in the manifold exactly when it is essential
in the interior.

## Main results

* `Manifold3.isEssentialTorus_interior_iff`
-/

open Function Set Topology TopManifold
open scoped unitInterval NNReal

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {T : Set ↥(boundary 3 M)ᶜ}

namespace EndTorus

/-- **A torus in the interior is parallel to the boundary exactly when it is parallel to an end of
the interior.** -/
theorem isBoundaryParallel_iff (hM : IsTopologicalManifold 3 M) (o : Orientation 3 M)
    (φ : T ≃ₜ Circle × Circle) :
    IsBoundaryParallel (Subtype.val '' T : Set M) ↔
      ∃ E : (Circle × Circle) × ℝ≥0 → ↥(boundary 3 M)ᶜ, IsClosedEmbedding E ∧
        E '' {p | p.2 = 0} = T := by
  constructor
  · rintro ⟨h, hh, h0, h1, -⟩
    have := hM.t2Space
    let α : Circle × Circle ≃ₜ (Subtype.val '' T : Set M) :=
      φ.symm.trans (IsEmbedding.subtypeVal.homeomorphImage T)
    have hΦ : IsEmbedding fun p : (Circle × Circle) × I => h (α p.1, p.2) :=
      hh.comp (α.isEmbedding.prodMap .id)
    have hα : ∀ q, (α q : M) ∉ boundary 3 M := fun q => by
      obtain ⟨y, -, hy⟩ := (α q).2
      exact hy ▸ y.2
    have hint : ∀ q u, u ≠ 1 → h (α q, u) ∉ boundary 3 M := fun q u hu => by
      by_cases hu0 : u = 0
      · rw [hu0, h0]
        exact hα q
      · have := (NormalSurfaces.TorusFamily.isOpen_product_off_ends hΦ hM.toOther).2
          ⟨(q, u), ⟨hu0, hu⟩, rfl⟩
        rwa [← hM.compl_boundary_eq_other] at this
    let g : ℝ≥0 → I := fun t =>
      ⟨(t : ℝ) / (1 + t), by positivity, (div_le_one (by positivity)).2 (by simp)⟩
    have hg : StrictMono g := fun s t hst => by
      have hst' : (s : ℝ) < t := hst
      show (s : ℝ) / (1 + s) < t / (1 + t)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hgr : range g = Iio 1 := by
      refine Subset.antisymm ?_ fun u hu => ?_
      · rintro _ ⟨t, rfl⟩
        show (t : ℝ) / (1 + t) < 1
        exact (div_lt_one (by positivity)).2 (by simp)
      · have hu' : (u : ℝ) < 1 := hu
        refine ⟨⟨u / (1 - u), div_nonneg u.2.1 (by linarith)⟩, Subtype.ext ?_⟩
        have : (1 : ℝ) - u ≠ 0 := by linarith
        show (u : ℝ) / (1 - u) / (1 + u / (1 - u)) = u
        field_simp
        ring
    have hge := hg.isEmbedding_of_ordConnected (hgr ▸ ordConnected_Iio)
    have hg1 : ∀ t, g t ≠ 1 := fun t => (hgr.subset ⟨t, rfl⟩ : g t < 1).ne
    have hE : IsEmbedding fun p : (Circle × Circle) × ℝ≥0 => h (α p.1, g p.2) :=
      hΦ.comp (IsEmbedding.id.prodMap hge)
    refine ⟨fun p => ⟨h (α p.1, g p.2), hint _ _ (hg1 _)⟩,
      ⟨.of_comp (hE.continuous.subtype_mk _) continuous_subtype_val hE, ?_⟩, ?_⟩
    · convert (isCompact_range hΦ.continuous).isClosed.preimage
        (continuous_subtype_val : Continuous (Subtype.val : ↥(boundary 3 M)ᶜ → M)) using 1
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨p, rfl⟩
        exact ⟨(p.1, g p.2), rfl⟩
      · obtain ⟨p, hp⟩ := hy
        have hp1 : p.2 ≠ 1 := fun hp1 => y.2 <| by
          rw [← hp]
          show h (α p.1, p.2) ∈ _
          rw [hp1]
          exact h1 _
        obtain ⟨t, ht⟩ := hgr.symm.subset (lt_of_le_of_ne p.2.2.2 hp1 : p.2 < 1)
        exact ⟨(p.1, t), Subtype.ext ((congrArg (fun u => h (α p.1, u)) ht).trans hp)⟩
    · have hg0 : g 0 = 0 := Subtype.ext (by simp [g])
      refine Subtype.val_injective.image_injective (Subset.antisymm ?_ fun y hy => ?_)
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        show h (α p.1, g p.2) ∈ _
        rw [show p.2 = 0 from hp, hg0, h0]
        exact (α p.1).2
      · refine ⟨_, ⟨(α.symm ⟨y, hy⟩, 0), rfl, rfl⟩, ?_⟩
        show h (α (α.symm ⟨y, hy⟩), g 0) = y
        rw [hg0, h0, α.apply_symm_apply]
  · rintro ⟨E, hE, rfl⟩
    convert isBoundaryParallel hM o hE
    ext y
    simp

/-- The interior is injective on fundamental groups: a push along a collar is inverse to the
inclusion up to homotopy. -/
theorem injective_map_interior (hM : IsTopologicalManifold 3 M) (x : ↥(boundary 3 M)ᶜ) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 3 M)ᶜ, M)) x) := by
  obtain ⟨G, h0, h1, hG⟩ := exists_push_off_boundary hM
  exact FundamentalGroup.map_injective_of_homotopic_id
    (g := ⟨fun y => ⟨G (y, 1), h1 y⟩, by fun_prop⟩) (ContinuousMap.Homotopic.symm ⟨{
      toFun := fun q => ⟨G (q.2.1, q.1), hG _ q.2.2 q.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun y => Subtype.ext (h0 y.1)
      map_one_left := fun _ => rfl }⟩) x

/-- A subset of the interior is injective on fundamental groups in the interior exactly when it is
in the manifold. -/
theorem isPi1Injective_image_iff (hM : IsTopologicalManifold 3 M) :
    Canon.IsPi1Injective (Subtype.val '' T : Set M) ↔ Canon.IsPi1Injective T := by
  let i : C(↥(boundary 3 M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(T, ↥(boundary 3 M)ᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hr : (Subtype.val '' T : Set M) = range (i.comp j) := by
    rw [ContinuousMap.coe_comp, range_comp]
    exact congrArg _ Subtype.range_coe.symm
  rw [hr, Published3.Links.EssentialAnnulus.isPi1Injective_range_iff
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)]
  refine forall_congr' fun p => ?_
  have hc : ⇑(FundamentalGroup.map (i.comp j) p) =
      FundamentalGroup.map i (j p) ∘ FundamentalGroup.map j p :=
    funext fun g => FundamentalGroup.map_comp_apply i j p g
  rw [hc]
  exact (injective_map_interior hM (j p)).of_comp_iff _

end EndTorus

/-- **The ends of the interior of a compact orientable 3-manifold count as its boundary**: a torus
in the interior is essential there exactly when it is essential in the manifold. -/
theorem isEssentialTorus_interior_iff (hM : IsTopologicalManifold 3 M) (o : Orientation 3 M) :
    IsEssentialTorus T ↔ IsEssentialTorus (Subtype.val '' T : Set M) := by
  have hU : IsOpen (boundary 3 M)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart).isOpen_compl
  have hN : IsTopologicalManifold 3 ↥(boundary 3 M)ᶜ := hM.of_isOpen hU
  have hi := hU.isOpenEmbedding_subtypeVal
  have hNb : boundary 3 ↥(boundary 3 M)ᶜ = ∅ := by
    rw [boundary_subtype_of_isOpen hU]
    exact eq_empty_of_forall_notMem fun x => x.2
  have hcol : (∃ c : (Circle × Circle) × ℝ → ↥(boundary 3 M)ᶜ, IsOpenEmbedding c ∧
      c '' {p | p.2 = 0} = T) ↔ ∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧
        c '' {p | p.2 = 0} = Subtype.val '' T := by
    refine ⟨fun ⟨c, hc, hT⟩ => ⟨_, hi.comp hc, (image_comp _ _ _).trans (congrArg _ hT)⟩,
      fun ⟨c, hc, hT⟩ => ?_⟩
    have hb : ∀ p, c p ∈ (boundary 3 M)ᶜ := fun p hp =>
      disjoint_left.1 (TorusBoundary.disjoint_range_boundary hc) ⟨p, rfl⟩ hp
    exact ⟨fun p => ⟨c p, hb p⟩, .of_comp _ hi hc, Subtype.val_injective.image_injective
      ((image_comp _ _ _).symm.trans hT)⟩
  have key (h : ∃ c : (Circle × Circle) × ℝ → ↥(boundary 3 M)ᶜ, IsOpenEmbedding c ∧
      c '' {p | p.2 = 0} = T) : (IsIncompressible T ↔ IsIncompressible (Subtype.val '' T : Set M)) ∧
        (IsBoundaryParallel (Subtype.val '' T : Set M) ↔
          ∃ E : (Circle × Circle) × ℝ≥0 → ↥(boundary 3 M)ᶜ, IsClosedEmbedding E ∧
            E '' {p | p.2 = 0} = T) := by
    obtain ⟨⟨φ⟩, hts⟩ := exists_torusCollar_iff.1 h
    obtain ⟨⟨φ'⟩, hts'⟩ := exists_torusCollar_iff.1 (hcol.1 h)
    refine ⟨?_, EndTorus.isBoundaryParallel_iff hM o φ⟩
    have hl := isLoopIncompressible_iff_isPi1Injective_of_torus hN φ hts
      (by rw [← hN.compl_boundary_eq_other, hNb]; exact fun x _ => id)
    have hl' := isLoopIncompressible_iff_isPi1Injective_of_torus hM φ' hts'
      (by rw [← hM.compl_boundary_eq_other]; rintro _ ⟨x, -, rfl⟩; exact x.2)
    rw [EndTorus.isPi1Injective_image_iff hM, ← hl] at hl'
    exact ⟨fun h => (hl'.2 h.2.2.2.2.2.2.2.2).isIncompressible_of_torus hM ⟨φ'⟩,
      fun h => (hl'.1 h.2.2.2.2.2.2.2.2).isIncompressible_of_torus hN ⟨φ⟩⟩
  have hne (h : ∃ c : (Circle × Circle) × ℝ → ↥(boundary 3 M)ᶜ, IsOpenEmbedding c ∧
      c '' {p | p.2 = 0} = T) : ¬ IsBoundaryParallel T := by
    obtain ⟨c, -, rfl⟩ := h
    rintro ⟨g, -, -, g1, -⟩
    exact (hNb.subset (g1 ⟨_, ⟨((1, 1), 0), rfl, rfl⟩⟩)).elim
  constructor
  · rintro ⟨hc, -, hinc, -, he⟩
    exact ⟨hcol.1 hc, TorusBoundary.disjoint_boundary_of_collar (hcol.1 hc), (key hc).1.1 hinc,
      fun h => he ((key hc).2.1 h), TorusEnd.not_exists_isClosedEmbedding_of_compactSpace _⟩
  · rintro ⟨hc, -, hinc, hp, -⟩
    have hc' := hcol.2 hc
    exact ⟨hc', TorusBoundary.disjoint_boundary_of_collar hc', (key hc').1.2 hinc, hne hc',
      fun h => hp ((key hc').2.2 h)⟩

end Manifold3
