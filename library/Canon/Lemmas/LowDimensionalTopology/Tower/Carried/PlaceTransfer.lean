/-
Translations of pieces carried into a gluing that holds them.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConvexPieces
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Deck

/-!
# Translations of pieces in a gluing

A map of a union of convex pieces into the space of a gluing may send some pieces onto
tetrahedra.  It carries the translations of these pieces to those of the tetrahedra, up to a
change of place of each tetrahedron.

* `LowDimensionalTopology.Tower.exists_basedClass_map`: classes of images of paths.
* `LowDimensionalTopology.Tower.exists_placeTransfer`: the translations.
-/

open Topology Set TetrahedralGluing
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The image of a path has the image of its class, up to a change at each end. -/
theorem exists_basedClass_map {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] [PathConnectedSpace B] (a₀ : A) (i : C(A, B)) :
    ∃ u : A → FundamentalGroup B (i a₀), ∀ {p q : A} (γ : Path p q),
      basedClass (i a₀) (γ.map i.continuous) =
        u p * FundamentalGroup.map i a₀ (basedClass a₀ γ) * (u q)⁻¹ := by
  let S := PathConnectedSpace.somePath (i a₀) (i a₀)
  let c : FundamentalGroup B (i a₀) := FundamentalGroup.fromPath (qmk S)
  let A' : ∀ p : A, FundamentalGroup B (i a₀) := fun p =>
    basedClass (i a₀) ((PathConnectedSpace.somePath a₀ p).map i.continuous)
  refine ⟨fun p => (A' p)⁻¹ * c⁻¹, fun {p q} γ => ?_⟩
  -- the loop with the image of the class
  let l : Path (i a₀) (i a₀) := (((PathConnectedSpace.somePath a₀ p).map i.continuous).trans
    (γ.map i.continuous)).trans ((PathConnectedSpace.somePath a₀ q).map i.continuous).symm
  have hl : FundamentalGroup.map i a₀ (basedClass a₀ γ) =
      FundamentalGroup.fromPath (qmk l.symm) := by
    show FundamentalGroup.fromPath (qmk (((PathConnectedSpace.somePath a₀ q).trans
      (γ.symm.trans (PathConnectedSpace.somePath a₀ p).symm)).map i.continuous)) = _
    simp only [l, Path.map_trans, Path.trans_symm, Path.symm_symm, Path.map_symm]
  have hloop : basedClass (i a₀) l = c⁻¹ * FundamentalGroup.fromPath (qmk l.symm) * c := by
    simp only [basedClass, c, FundamentalGroup.mul_def, FundamentalGroup.inv_def,
      FundamentalGroup.fromPath, FundamentalGroup.fromArrow, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl
  have hsymm : ∀ {x y : B} (δ : Path x y),
      basedClass (i a₀) δ.symm = (basedClass (i a₀) δ)⁻¹ := fun δ => by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← basedClass_trans, ← basedClass_refl (i a₀) _]
    exact basedClass_homotopic _ ⟨(Path.Homotopy.reflTransSymm δ).symm⟩
  have hA : basedClass (i a₀) l = A' p * basedClass (i a₀) (γ.map i.continuous) * (A' q)⁻¹ := by
    simp only [l, basedClass_trans, hsymm, A']
  rw [hl, mul_inv_rev, inv_inv, inv_inv,
    show (A' p)⁻¹ * c⁻¹ * FundamentalGroup.fromPath (qmk l.symm) * (c * A' q) =
      (A' p)⁻¹ * (c⁻¹ * FundamentalGroup.fromPath (qmk l.symm) * c) * A' q by group,
    ← hloop, hA]
  group

open NormalSurfaces.Haken (place shift pathClass place_mul_pathClass) in
/-- **The translations of pieces sent onto tetrahedra are those of the tetrahedra**, up to a change
of place of each. -/
theorem exists_placeTransfer {V τ σ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} [PathConnectedSpace A] {D : τ → Set V} (hD : IsConvexPieces A D) (a₀ : A)
    {τ₂ : Type} {g : TetrahedralGluing τ₂} [PathConnectedSpace g.space] (i : C(A, g.space))
    (body : σ → τ) (ι : σ → τ₂) (pt : σ → C(stdSimplex ℝ (Fin 4), A))
    (hmem : ∀ s z, (pt s z : V) ∈ D (body s))
    (himg : ∀ s z, i (pt s z) = Quot.mk g.Glued ⟨ι s, z⟩) :
    ∃ U : σ → FundamentalGroup g.space (i a₀), ∀ s s' z z', pt s z = pt s' z' →
      shift (i a₀) ⟨ι s, z⟩ ⟨ι s', z'⟩ =
        U s * FundamentalGroup.map i a₀ (hD.pieceShift a₀ (body s) (body s')) * (U s')⁻¹ := by
  obtain ⟨u, hu⟩ := exists_basedClass_map a₀ i
  set j := FundamentalGroup.map i a₀
  refine ⟨fun s => place (i a₀) ⟨ι s, stdSimplex.barycenter⟩ * u (pt s stdSimplex.barycenter) *
    (j (hD.place a₀ (body s) (pt s stdSimplex.barycenter)))⁻¹, fun s s' z z' h => ?_⟩
  have key : ∀ s z, place (i a₀) ⟨ι s, z⟩ =
      place (i a₀) ⟨ι s, stdSimplex.barycenter⟩ * u (pt s stdSimplex.barycenter) *
        (j (hD.place a₀ (body s) (pt s stdSimplex.barycenter)))⁻¹ *
        j (hD.place a₀ (body s) (pt s z)) * (u (pt s z))⁻¹ := fun s z => by
    have := NormalSurfaces.Haken.contractibleSpace_tetrahedron
    have : ContractibleSpace (D (body s)) :=
      (hD.convex _).contractibleSpace (hD.nonempty _)
    let δ := PathConnectedSpace.somePath (stdSimplex.barycenter (X := Fin 4)) z
    have hseg : basedClass a₀ (δ.map (pt s).continuous) =
        (hD.place a₀ (body s) (pt s stdSimplex.barycenter))⁻¹ *
          hD.place a₀ (body s) (pt s z) := by
      rw [← hD.place_mul_segment a₀ (hmem s stdSimplex.barycenter) (hmem s z),
        inv_mul_cancel_left]
      exact basedClass_homotopic a₀ (IsConvexPieces.homotopic_of_contractible (hD.subset _)
        (fun r => hmem s _) fun r => hD.pieceSegment_mem _ _ (hD.convex _) (hmem s _) (hmem s _) r)
    have hc : Continuous fun w : stdSimplex ℝ (Fin 4) => Quot.mk g.Glued ⟨ι s, w⟩ :=
      continuous_quot_mk.comp continuous_sigmaMk
    have hcl : pathClass (i a₀) (δ.map hc) =
        basedClass (i a₀) ((δ.map (pt s).continuous).map i.continuous) := by
      have e : ∀ {x y x' y' : g.space} (γ : Path x y) (γ' : Path x' y'), (∀ r, γ r = γ' r) →
          basedClass (i a₀) γ = basedClass (i a₀) γ' := by
        intro x y x' y' γ γ' e
        obtain rfl : x = x' := by rw [← γ.source, e, γ'.source]
        obtain rfl : y = y' := by rw [← γ.target, e, γ'.target]
        rw [show γ = γ' from Path.ext (funext e)]
      exact e (δ.map hc) _ fun r => (himg s (δ r)).symm
    rw [← place_mul_pathClass (i a₀) δ, hcl, hu, hseg, map_mul, map_inv]
    simp only [mul_assoc, j]
  rw [shift, key s z, key s' z', h, hD.pieceShift_eq a₀ (p := pt s' z') (h ▸ hmem s z)
    (hmem s' z'), map_mul, map_inv]
  group

end LowDimensionalTopology.Tower
