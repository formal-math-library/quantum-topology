/-
The region beside a torus parallel to a side torus of an essential annulus.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.BorderedPiece
import Canon.Manifold3.TorusDecomposition.Proofs.CompressedTorus
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Manifold3.TorusDecomposition.Proofs.ProductSide
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Manifold3.TorusDecomposition.Proofs.SolidTorusRegion
import Canon.Other.Proofs.Lemmas.Manifold.PushInterior
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Bridge.Proofs.Manifold3.Irreducible

/-!
# The region that a torus bounds away from an essential annulus

In a geometrically atoroidal bordered piece a bicollared torus of the interior which carries a loop
that is not null-homotopic bounds a solid torus, if it is not injective on fundamental groups,
and a product with a boundary component otherwise.  An essential annulus does not lie in either:
the first has no boundary point of the piece, and in the second the spanning arc of the annulus
would be homotopic into the boundary.

## Main results

* `NormalSurfaces.AnnulusCut.not_range_subset_of_isParallelBy`
* `NormalSurfaces.AnnulusCut.exists_region_of_torus`
-/

noncomputable section

open Set Metric Topology Function Manifold3
open NormalSurfaces.TorusUniqueness
open scoped unitInterval

namespace NormalSurfaces.AnnulusCut

variable {X : Type} [TopologicalSpace X]

/-- An essential annulus lies in no product between a torus of the interior and a component of
the boundary. -/
theorem not_range_subset_of_isParallelBy
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X) {a : C(Circle × I, X)}
    (ha : IsEssentialAnnulus a) {F W : Set X} {x : X} (hF : F ⊆ Canon.manifoldInterior 3 X)
    (h : IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) x) W) :
    ¬ range a ⊆ W := by
  obtain ⟨Φ, hΦ, rfl, rfl, hG⟩ := h
  intro hsub
  let A : C(I, range Φ) := ⟨fun t => ⟨a (1, t), hsub (mem_range_self _)⟩,
    (a.continuous.comp (by fun_prop)).subtype_mk _⟩
  let q : C(I, (Circle × Circle) × I) :=
    (hΦ.toHomeomorph.symm : C(range Φ, (Circle × Circle) × I)).comp A
  have hq : ∀ t, Φ (q t) = a (1, t) := fun t =>
    congrArg Subtype.val (hΦ.toHomeomorph.apply_symm_apply (A t))
  have hend : ∀ t : I, t = 0 ∨ t = 1 → (q t).2 = 1 := fun t ht => by
    have hb : a (1, t) ∈ Canon.manifoldBoundary 3 X := (ha.mem_boundary_iff (1, t)).2 ht
    rw [← hq t] at hb
    by_contra h1
    by_cases h0 : (q t).2 = 0
    · exact hb (hF ⟨(q t).1, congrArg Φ (Prod.ext rfl h0.symm)⟩)
    · exact hb ((TorusFamily.isOpen_product_off_ends hΦ hM).2 ⟨q t, ⟨h0, h1⟩, rfl⟩)
  have hfix : ∀ t : I, t = 0 ∨ t = 1 → Φ ((q t).1, 1) = a (1, t) := fun t ht => by
    rw [← hend t ht]
    exact hq t
  let η : Path (a (1, 0)) (a (1, 1)) :=
    { toFun := fun t => Φ ((q t).1, 1)
      continuous_toFun := hΦ.continuous.comp
        ((continuous_fst.comp q.continuous).prodMk continuous_const)
      source' := hfix 0 (.inl rfl)
      target' := hfix 1 (.inr rfl) }
  refine ha.not_homotopic_boundary η
    (fun t => connectedComponentIn_subset _ _ (hG.le ⟨(q t).1, rfl⟩))
    ⟨⟨⟨⟨fun z => Φ ((q z.2).1, projIcc 0 1 zero_le_one
        ((1 - (z.1 : ℝ)) * 1 + (z.1 : ℝ) * ((q z.2).2 : ℝ))), hΦ.continuous.comp
        ((continuous_fst.comp (q.continuous.comp continuous_snd)).prodMk
          (continuous_projIcc.comp (((continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
              ((continuous_subtype_val.comp continuous_fst).mul
                (continuous_subtype_val.comp
                  (continuous_snd.comp (q.continuous.comp continuous_snd)))))))⟩,
      fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · show Φ _ = Φ _
    simp
  · show Φ _ = a (1, t)
    rw [← hq t]
    simp
  · have ht' : t = 0 ∨ t = 1 := by simpa using ht
    show Φ _ = Φ ((q t).1, 1)
    rw [hend t ht']
    simp

/-- The inclusion of the interior of a compact manifold is injective on fundamental groups. -/
theorem injective_map_manifoldInterior [CompactSpace X]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 X) (y : Canon.manifoldInterior 3 X) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldInterior 3 X, X)) y) := by
  obtain ⟨P, hP0, -, hPW, hP1⟩ :=
    hM.exists_push_into_interior isOpen_univ isCompact_univ subset_rfl
  let ψ : C(X, Canon.manifoldInterior 3 X) :=
    ⟨fun z => ⟨P (1, z), hP1 z trivial⟩, (P.continuous.comp (by fun_prop)).subtype_mk _⟩
  let ι : C(Canon.manifoldInterior 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hh : (ContinuousMap.id (Canon.manifoldInterior 3 X)).Homotopic (ψ.comp ι) :=
    ⟨{ toFun := fun z => ⟨P (z.1, z.2.1), hPW z.1 z.2.1 z.2.2⟩
       continuous_toFun := (P.continuous.comp (continuous_fst.prodMk
         (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun z => Subtype.ext (hP0 z.1)
       map_one_left := fun z => rfl }⟩
  exact Canon.fundamentalGroup_map_injective_of_comp (g := ψ)
    (Canon.fundamentalGroup_map_injective_of_homotopic hh
      (Canon.fundamentalGroup_map_id_injective y))

/-- A product between a torus of the interior and a boundary component, less the torus, is open
and connected, and the torus is in its closure. -/
theorem isOpen_product_sdiff (hM : Canon.IsTopologicalManifoldWithBoundary 3 X)
    {Φ : (Circle × Circle) × I → X} (hΦ : IsEmbedding Φ) {x : X}
    (h0 : ∀ k, Φ (k, 0) ∈ Canon.manifoldInterior 3 X)
    (h1 : range (fun k => Φ (k, 1)) = connectedComponentIn (Canon.manifoldBoundary 3 X) x) :
    IsOpen (range Φ \ range fun k => Φ (k, 0)) ∧
      IsPreconnected (range Φ \ range fun k => Φ (k, 0)) ∧
        range (fun k => Φ (k, 0)) ⊆ closure (range Φ \ range fun k => Φ (k, 0)) := by
  have := hM.t2Space
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hdiff : (range Φ \ range fun k => Φ (k, 0)) = Φ '' {p | p.2 ≠ 0} := by
    ext y
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, fun h => hp ⟨p.1, congrArg Φ (Prod.ext rfl h.symm)⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_range_self p, fun ⟨k, hk⟩ => hp (congrArg Prod.snd (hΦ.injective hk)).symm⟩
  refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_, ?_, fun y ⟨k, hk⟩ => ?_⟩
  · obtain ⟨⟨k, t⟩, ht, rfl⟩ := hdiff.le hy
    by_cases h : t = 1
    · subst h
      exact Filter.inter_mem (TorusFamily.range_mem_nhds_boundary_end hΦ hM h0 h1 k)
        ((isCompact_range (hΦ.continuous.comp (by fun_prop))).isClosed.isOpen_compl.mem_nhds hy.2)
    · refine Filter.mem_of_superset ((TorusFamily.isOpen_product_off_ends hΦ hM).1.mem_nhds
        ⟨_, ⟨ht, h⟩, rfl⟩) ?_
      rw [hdiff]
      exact image_mono fun p hp => hp.1
  · rw [hdiff, show {p : (Circle × Circle) × I | p.2 ≠ 0} = univ ×ˢ ({0}ᶜ : Set I) by
      ext; simp]
    refine (isPreconnected_univ.prod ?_).image _ hΦ.continuous.continuousOn
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert isPreconnected_Ioc (a := (0 : ℝ)) (b := 1) using 1
    ext t
    exact ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨u.2.1.lt_of_ne fun e => hu (Subtype.ext e.symm), u.2.2⟩,
      fun ht => ⟨⟨t, ht.1.le, ht.2⟩, fun e => ht.1.ne' (congrArg Subtype.val e), rfl⟩⟩
  · rw [hdiff, ← hk]
    refine (hΦ.continuous.continuousWithinAt (x := (k, 0))
      (s := {p : (Circle × Circle) × I | p.2 ≠ 0})).mem_closure_image ?_
    rw [show {p : (Circle × Circle) × I | p.2 ≠ 0} = univ ×ˢ ({0}ᶜ : Set I) by ext; simp,
      closure_prod_eq]
    refine ⟨subset_closure (mem_univ _), ?_⟩
    exact closure_mono (fun t (ht : (0 : I) < t) => ht.ne')
      ((closure_Ioi' (a := (0 : I)) ⟨1, zero_lt_one (α := I)⟩).ge self_mem_Ici)

/-- **The region beside a torus.**  A bicollared torus of the interior of a geometrically
atoroidal piece carrying an essential loop bounds a solid torus or a product with a boundary
component, and no essential annulus lies in that region. -/
theorem exists_region_of_torus (hX : IsBorderedPiece X) (hg : IsGeomAtoroidal X)
    {a : C(Circle × I, X)} (ha : IsEssentialAnnulus a) {e : (Circle × Circle) × ℝ → X}
    (he : IsOpenEmbedding e) (hint : range e ⊆ Canon.manifoldInterior 3 X)
    (γ : C(Circle, Circle × Circle)) (hγ : ¬ ContinuousMap.Nullhomotopic
      (⟨fun z => e (γ z, 0), he.continuous.comp (by fun_prop)⟩ : C(Circle, X))) :
    ∃ V : Set X, IsCompact V ∧ range (fun p => e (p, 0)) ⊆ V ∧
      IsOpen (V \ range fun p => e (p, 0)) ∧ IsPreconnected (V \ range fun p => e (p, 0)) ∧
      range (fun p => e (p, 0)) ⊆ closure (V \ range fun p => e (p, 0)) ∧ ¬ range a ⊆ V ∧
      ((∃ φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ V,
          ∀ p, (φ p : X) ∈ range (fun q => e (q, 0)) ↔ ‖(p.1 : ℂ)‖ = 1) ∨
        ∃ φ : (Circle × Circle) × I ≃ₜ V,
          ∀ p, (φ p : X) ∈ range (fun q => e (q, 0)) ↔ p.2 = 0) := by
  have hM := hX.isIrreducible.1
  have := hM.t2Space
  have := hM.secondCountable
  have := hX.compactSpace
  set F : Set X := range fun p => e (p, 0)
  have hFint : F ⊆ Canon.manifoldInterior 3 X :=
    range_subset_iff.2 fun p => hint (mem_range_self _)
  obtain ⟨cs⟩ := TorusFamily.nonempty_chartedSpace_manifoldInterior (P := X)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Canon.manifoldInterior 3 X) := cs
  let ι : C(Canon.manifoldInterior 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  let e' : Canon.Torus × ℝ → Canon.manifoldInterior 3 X :=
    fun p => ⟨e p, hint (mem_range_self p)⟩
  have he' : IsOpenEmbedding e' := .of_comp _ hι he
  rcases CompressedTorus.exists_tube_or_nullhomotopic
    hX.isIrreducible.isIrreducible_manifoldInterior.toManifold3 he' with
    hinj | ⟨τ, hτ, hτb⟩ | hnull
  · -- an inner torus
    have hinner : IsInnerTorus F := by
      refine ⟨⟨e, he, hint, rfl⟩, fun x => ?_⟩
      let S : Set (Canon.manifoldInterior 3 X) := range fun p => e' (p, 0)
      let κ : C(F, S) := ⟨fun y => ⟨⟨y, hFint y.2⟩, by
        obtain ⟨p, hp⟩ := y.2
        exact ⟨p, Subtype.ext hp⟩⟩, by fun_prop⟩
      let κ' : C(S, F) := ⟨fun y => ⟨y, by
        obtain ⟨p, hp⟩ := y.2
        exact ⟨p, congrArg Subtype.val hp⟩⟩, by fun_prop⟩
      intro u v huv
      have hκ : Injective (FundamentalGroup.map κ x) :=
        Canon.fundamentalGroup_map_injective_of_comp (g := κ')
          (Canon.fundamentalGroup_map_id_injective x)
      refine hκ (hinj (κ x) (injective_map_manifoldInterior hM _ ?_))
      rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply,
        ← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply]
      exact huv
    obtain ⟨x, hx, W, hW⟩ := hg F hinner
    have hnot := not_range_subset_of_isParallelBy hM ha hFint hW
    obtain ⟨Φ, hΦ, rfl, hΦ0, hΦ1⟩ := hW
    obtain ⟨ho, hp, hcl⟩ := isOpen_product_sdiff hM hΦ (fun k => hFint (hΦ0.le ⟨k, rfl⟩)) hΦ1
    rw [hΦ0] at ho hp hcl
    refine ⟨range Φ, isCompact_range hΦ.continuous, hΦ0 ▸ range_comp_subset_range _ Φ, ho, hp,
      hcl, hnot, .inr ⟨hΦ.toHomeomorph, fun p => ⟨fun h => ?_,
        fun h => hΦ0.le ⟨p.1, congrArg Φ (Prod.ext rfl h.symm)⟩⟩⟩⟩
    obtain ⟨k, hk⟩ := hΦ0.ge h
    exact (congrArg Prod.snd (hΦ.injective hk)).symm
  · -- a solid torus
    obtain ⟨f, hf, hτf⟩ := id hτ
    obtain ⟨hV, ho, hp, hcl, hmodel⟩ := solidTorus_region (hι.comp hf)
    have hF : (ι ∘ f) '' (univ ×ˢ sphere 0 1) = F := by
      rw [show F = ι '' range fun p => e' (p, 0) from range_comp ι fun p => e' (p, 0), ← hτb,
        image_comp]
      refine congrArg (ι '' ·) (Subset.antisymm ?_ ?_)
      · rintro _ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
        exact ⟨(z, ⟨w, sphere_subset_closedBall hw⟩), ⟨(z, ⟨w, hw⟩), rfl⟩, hτf _⟩
      · rintro _ ⟨_, ⟨⟨z, w⟩, rfl⟩, rfl⟩
        exact ⟨(z, w), ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)⟩,
          (hτf (Canon.SolidTorus.boundaryMap (z, w))).symm⟩
    rw [hF] at ho hp hcl hmodel
    refine ⟨_, hV, hF ▸ image_mono (prod_mono_right sphere_subset_closedBall), ho, hp, hcl,
      fun hs => ?_, .inl hmodel⟩
    obtain ⟨p, -, hp⟩ := hs (mem_range_self ((1 : Circle), (0 : I)))
    refine (ha.mem_boundary_iff ((1 : Circle), (0 : I))).2 (.inl rfl) ?_
    rw [← hp]
    exact (f _).2
  · -- all loops null-homotopic
    obtain ⟨y, hy⟩ := hnull ⟨fun z => e' (γ z, 0), he'.continuous.comp (by fun_prop)⟩
      (range_subset_iff.2 fun z => mem_range_self (γ z))
    exact absurd ⟨y.1, (ContinuousMap.Homotopic.refl ι).comp hy⟩ hγ

end NormalSurfaces.AnnulusCut

end
