/-
Involutions of the group of a mirrored space that commute with the whole group of the double.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.FlipCentraliser
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryGroups

/-!
# The centraliser of the group of a double

An involution outside the group of the double that commutes with all of it is a crossing times the
flip, so a seam component carries the group of the space and every crossing is trivial; as an
involution of a tree inverts one edge, the seam is connected.  A connected boundary that is no
sphere does not carry the group of a manifold.  So when the group of the double of a manifold along
its boundary is a lattice, only the identity commutes with it in the group of the mirrored space.

## Main results

* `LowDimensionalTopology.Doubling.joined_of_crossing_eq_one`: the seam of trivial crossings is connected.
* `LowDimensionalTopology.Doubling.eq_one_of_commute_doubleLattice`: the centraliser of a double is trivial.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Set
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace LowDimensionalTopology.Doubling

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}
  {C : Canon.TwoSidedCut M}

/-- The edge of a trivial crossing is kept by the flip. -/
theorem pushPiece_eq_of_crossing_eq_one (hC : D.IsFlipCut a₀ C) {a : D.seam}
    (p : Quotient (D.base a₀) (D.copy false a)) (hp : D.crossing a₀ p = 1)
    (ha : D.copy false a ∈ C.surface) :
    D.pushPiece a₀ hC.mapsTo_surface (Canon.Piece.of ha p) = Canon.Piece.of ha p := by
  have hflip : D.flipTo a₀ p = p := by
    have h : (D.flipTo a₀ p).trans p.symm = Path.Homotopic.Quotient.refl _ :=
      congrArg FundamentalGroup.toPath hp
    have h' := congrArg (fun r => Path.Homotopic.Quotient.trans r p) h
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using h'
  rw [pushPiece_of, show D.flipPath a₀ p = (D.flipTo a₀ p).cast rfl (D.flip_seam a) by
    rw [flipTo, flipPath, Path.Homotopic.Quotient.cast_cast], hflip,
    Canon.Piece.of_cast (D.flip_seam a) _ ha]

/-- **Two seam points with trivial crossings are joined in the seam.** -/
theorem joined_of_crossing_eq_one [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hC : D.IsFlipCut a₀ C) {a b : D.seam} (p : Quotient (D.base a₀) (D.copy false a))
    (q : Quotient (D.base a₀) (D.copy false b)) (hp : D.crossing a₀ p = 1)
    (hq : D.crossing a₀ q = 1) : Joined a b := by
  have hmem : ∀ x : D.seam, D.copy false x ∈ C.surface :=
    fun x => hC.surface_eq ▸ mem_image_of_mem _ x.2
  let e := Canon.Piece.of (hmem a) p
  let f := Canon.Piece.of (hmem b) q
  have hkeep : ∀ e', D.pushPiece a₀ hC.mapsTo_surface e' = e' →
      hC.mirror 1 (C.minus e') = C.plus e' := fun e' h => by
    rw [(hC.mirror_ends 1 e').1, one_smul, h]
  have he := hkeep e (pushPiece_eq_of_crossing_eq_one hC p hp _)
  have hf := hkeep f (pushPiece_eq_of_crossing_eq_one hC q hq _)
  have hadj : ∀ e', hC.mirror 1 (C.minus e') = C.plus e' →
      (C.graph (D.base a₀)).Adj (C.minus e') (hC.mirrorHom 1 (C.minus e')) := fun e' h => by
    show (C.graph (D.base a₀)).Adj _ (hC.mirror 1 _)
    rw [h]
    exact C.adj_ends hC.smallLoops e'
  have h := eq_of_inverted (C.isTree_graph hC.smallLoops) (hC.mirrorHom 1)
    (hC.mirror_mirror (by rw [map_one, mul_one])) (hadj e he) (hadj f hf)
  change s(C.minus f, hC.mirror 1 _) = s(C.minus e, hC.mirror 1 _) at h
  rw [he, hf, Sym2.eq_iff] at h
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := h
  · obtain ⟨η, hη, -⟩ := Canon.Piece.of_eq_of_iff.1 (C.ends_injective hC.smallLoops h1 h2)
    have hη' : ∀ t, D.fold (η t) ∈ D.seam := fun t => by
      obtain ⟨x, hx, he'⟩ : η t ∈ D.copy false '' D.seam := hC.surface_eq ▸ hη t
      rw [← he', D.fold_copy]
      exact hx
    exact Joined.symm ⟨⟨⟨fun t => ⟨D.fold (η t), hη' t⟩, by fun_prop⟩,
      Subtype.ext (by simp [D.fold_copy]), Subtype.ext (by simp [D.fold_copy])⟩⟩
  · exact absurd ⟨h1, h2⟩ (C.minus_ne_plus hC.smallLoops f e)

/-- An element outside the group of the double that commutes with all of it and squares to one:
a seam component carries the group of the space and the seam is connected. -/
theorem carries_of_involution [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hC : D.IsFlipCut a₀ C)
    (hinj : ∀ a : D.seam, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, X)) a)) {g : D.FlipGroup a₀}
    (hg : g ∉ (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range)
    (hg2 : g * g = 1)
    (hcomm : ∀ k, g * SemidirectProduct.inl k = SemidirectProduct.inl k * g) :
    ∃ a : D.seam, (∀ b, Joined a b) ∧ Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, X)) a) := by
  obtain ⟨c, rfl⟩ : ∃ c, g = SemidirectProduct.inl c * D.flipElem a₀ :=
    ⟨_, exists_eq_inl_mul_flipElem g hg⟩
  have hswap : ∀ c k : FundamentalGroup M (D.base a₀),
      SemidirectProduct.inl c * D.flipElem a₀ * SemidirectProduct.inl k =
        SemidirectProduct.inl (c * D.flipHom a₀ k) * D.flipElem a₀ := fun c k => by
    rw [mul_assoc, D.flipElem_mul_inl, ← mul_assoc, ← map_mul]
  have hc : c * D.flipHom a₀ c = 1 := by
    rw [← mul_assoc, hswap, mul_assoc, D.flipElem_mul_self, mul_one] at hg2
    exact SemidirectProduct.inl_injective (hg2.trans (map_one _).symm)
  obtain ⟨a, p, rfl⟩ := hC.exists_eq_crossing hc
  have htop : D.crossingStabiliser a₀ (D.crossing a₀ p) = ⊤ := eq_top_iff.2 fun k _ => by
    have hk := hcomm k
    rw [hswap, ← mul_assoc, ← map_mul] at hk
    exact (SemidirectProduct.inl_injective (mul_right_cancel hk)).symm
  -- the fold is injective, as every element is carried by the seam
  have hfold : Function.Injective (FundamentalGroup.map D.fold (D.base a₀)) := by
    refine (injective_iff_map_eq_one _).2 fun k hk => ?_
    obtain ⟨l, hl, hkl⟩ := (hC.mul_crossing_eq_iff p k).1
      (htop ▸ Subgroup.mem_top k : k ∈ D.crossingStabiliser a₀ (D.crossing a₀ p))
    have hl' : ∀ t, D.fold (l t) ∈ D.seam ∧ D.copy false (D.fold (l t)) = l t := fun t => by
      obtain ⟨x, hx, he⟩ : l t ∈ D.copy false '' D.seam := hC.surface_eq ▸ hl t
      rw [← he, D.fold_copy]
      exact ⟨hx, rfl⟩
    let m : Path a a := ⟨⟨fun t => ⟨D.fold (l t), (hl' t).1⟩, by fun_prop⟩,
      Subtype.ext (by simp [D.fold_copy]), Subtype.ext (by simp [D.fold_copy])⟩
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    have hk' : (qmk p).trans ((qmk l).trans (qmk p).symm) = k.toPath := hkl.symm
    have e : ((qmk p).trans ((qmk l).trans (qmk p).symm)).map D.fold =
        Path.Homotopic.Quotient.refl _ := by
      rw [hk']; exact congrArg FundamentalGroup.toPath hk
    have e' : (qmk l).map D.fold = Path.Homotopic.Quotient.refl _ := by
      rw [map_trans_quotient, map_trans_quotient, map_symm_quotient] at e
      have h' := congrArg (fun r => ((qmk p).map D.fold).symm.trans
        (Path.Homotopic.Quotient.trans r ((qmk p).map D.fold))) e
      simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc ((qmk p).map D.fold).symm ((qmk p).map D.fold)]
        using h'
    have hm : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, X)) a
        (FundamentalGroup.fromPath (qmk m)) = 1 := by
      have e'' := congrArg (fun r => Path.Homotopic.Quotient.cast r (D.fold_copy false a).symm
        (D.fold_copy false a).symm) e'
      simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
        ← Path.Homotopic.Quotient.mk_refl] at e''
      refine Eq.trans ?_ ((congrArg FundamentalGroup.fromPath e'').trans ?_)
      · exact congrArg qmk (Path.ext (funext fun t => rfl))
      · exact congrArg qmk (Path.ext (funext fun t => D.fold_copy false a))
    have hm1 : qmk m = Path.Homotopic.Quotient.refl a :=
      congrArg FundamentalGroup.toPath (hinj a (hm.trans (map_one _).symm))
    have hl1 : qmk l = Path.Homotopic.Quotient.refl _ := by
      have h' := congrArg (fun r => Path.Homotopic.Quotient.map r
        ((D.copy false).comp ⟨Subtype.val, continuous_subtype_val⟩)) hm1
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_map,
        ← Path.Homotopic.Quotient.mk_map] at h'
      rw [← Path.Homotopic.Quotient.mk_refl]
      refine Eq.trans (congrArg qmk (Path.ext (funext fun t => (hl' t).2.symm))) (h'.trans ?_)
      exact congrArg qmk (Path.ext (funext fun t => rfl))
    show FundamentalGroup.fromPath k.toPath = 1
    rw [← hk', hl1, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
    rfl
  have hone : ∀ {b : D.seam} (q : Quotient (D.base a₀) (D.copy false b)), D.crossing a₀ q = 1 :=
    fun q => hfold ((D.map_fold_crossing a₀ q).trans (map_one _).symm)
  refine ⟨a, fun b => ?_, hinj a, fun y => ?_⟩
  · exact joined_of_crossing_eq_one hC p (qmk (PathConnectedSpace.somePath _ _)) (hone _) (hone _)
  obtain ⟨γ, hγ⟩ := exists_folded p
  have himage := map_fold_crossingStabiliser hC p γ hγ
  rw [htop, Subgroup.map_top_of_surjective _ (D.surjective_map_fold a₀)] at himage
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath γ
  obtain ⟨m, hm⟩ := (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop ..).1
    (himage ▸ Subgroup.mem_top (e y))
  refine ⟨FundamentalGroup.fromPath (qmk m), e.injective ?_⟩
  rw [hm]
  rfl

/-- **Only the identity commutes with the lattice of a double**, for a manifold doubled along its
boundary, no component of which is a sphere. -/
theorem eq_one_of_commute_doubleLattice [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] [CompactSpace X] [PathConnectedSpace X]
    (hC : D.IsFlipCut a₀ C) (hX : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (hseam : D.seam = Canon.manifoldBoundary 3 X)
    (hns : PathConnectedSpace D.seam →
      IsEmpty (D.seam ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : ∀ a : D.seam, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, X)) a))
    (r : FundamentalGroup M (D.base a₀) →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
    (hr : Function.Injective r) (hΓ : IsTorsionFreeLattice r.range) {g : D.FlipGroup a₀}
    (hcomm : ∀ k, g * SemidirectProduct.inl k = SemidirectProduct.inl k * g) : g = 1 := by
  refine (eq_one_or_involution_of_commute_lattice ⊤ (r.comp (Subgroup.subtype ⊤))
    (hr.comp Subtype.val_injective) ?_ (G := ⊤) (by simp) (Subgroup.mem_top g)
    fun k _ => hcomm k).resolve_right fun ⟨hgP, hg2⟩ => ?_
  · rwa [MonoidHom.range_comp, Subgroup.range_subtype, ← MonoidHom.range_eq_map]
  obtain ⟨a, hjoined, hbij⟩ := carries_of_involution hC hinj hgP hg2 hcomm
  have : PathConnectedSpace D.seam := ⟨⟨a⟩, fun x y => (hjoined x).symm.trans (hjoined y)⟩
  exact hX.not_bijective_map_of_connected_boundary
    (ι := ⟨Subtype.val, continuous_subtype_val⟩) Topology.IsEmbedding.subtypeVal
    (Subtype.range_coe.trans hseam) (hns ‹_›) a hbij

end LowDimensionalTopology.Doubling
