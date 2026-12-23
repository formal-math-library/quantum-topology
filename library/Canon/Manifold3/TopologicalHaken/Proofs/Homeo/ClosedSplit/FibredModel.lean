/-
The models of the fibred vertices of a closed splitting.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Small
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceTori
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalVertexModel

/-!
# Fibred vertices of a closed splitting

At a vertex of the tree of a torus decomposition that has a fibre and is not small the piece is
Seifert fibred over a large base.  So the stabiliser is a bordered Seifert group, its boundary
subgroups fix the edges, and the vertex has the model of a vertical code without reflections.

## Main results

* `LowDimensionalTopology.ClosedSplit.exists_fibred_model`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open LowDimensionalTopology.Chambers LowDimensionalTopology.Fibred LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter
open LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.ClosedSplit

/-- Without reflections the vertical group is the bordered group. -/
theorem bijective_vIncl {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    {full : Fin n → Bool} : Bijective (vIncl : BorderedGroup ε g n α β →*
      VerticalGroup ε g α β full fun _ => 0) := by
  refine ⟨MirrorGroup.injective_incl _, fun x => ?_⟩
  induction x using MirrorGroup.induction_left with
  | one => exact ⟨1, map_one _⟩
  | incl_mul a y hy =>
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩
  | mirror_mul j => exact j.2.elim0

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}

/-- **A vertex with a fibre that is not small has a vertical model.** -/
theorem exists_fibred_model (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
    {F : FibrationChoice M} {v : Piece x₀ C.surfaceᶜ} {t : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F v t) (hv : v ∉ smallVertices C x₀) :
    ∃ (c : VerticalCode)
      (N : VertexModel (C.graph x₀) (1 : FundamentalGroup M x₀ →* Multiplicative (ZMod 2)) v)
      (ψ : c.Group ≃* listedGroup N.presentation),
      N.presentation = c.presentation ∧ IsVerticalModel c N.vertex ψ ∧
      N.vertex.fibre = ψ (vIncl fibre) ∧ N.vertex.mirrors.Nodup ∧
      (∀ k, k ∈ N.glued ↔ k ∈ c.allEnds ∧ ∀ j, c.full j = true → k ≠ c.endNum j 0) ∧
      (∀ sm : Prop, ¬ sm → IsStandardVertex { N.vertex with ends := N.glued } sm) ∧
      ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ N.fibreVal ^ i = t ^ j := by
  obtain ⟨x, hx, γ, hP, u, rfl, hu, rfl⟩ := ht
  have hX := (piece_facts hM hirr hbdM h hne hC hx).1
  obtain ⟨ε, g, r, n, α, β, φ, e₀, hn, hg, hα, hco, hφ, hdisj, hcov, -, hfib, hper⟩ :=
    exists_borderedGroup hX (F _ hP) (pieceBase hx)
  choose p hp using hper
  rw [TopManifold.boundary_eq_other_of_other hX.isOrientableManifold.1] at hcov
  obtain ⟨w, hw, hwinj, hwcov⟩ := exists_planes_of_tori φ hφ hdisj hcov (1, 1) p
  obtain ⟨f, hfadj, hfinj, hfsurj, hfequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  have hinj := pieceHom_injective hM hirr hbdM h hne hC hx γ
  set v := Piece.of (cutSet_subset_compl C hx) (qmk γ)
  let k : stabilizer (FundamentalGroup M x₀) v ≃* FundamentalGroup ↥(piece C x) (pieceBase hx) :=
    (MulEquiv.subgroupCongr (range_pieceHom hx γ).symm).trans (MonoidHom.ofInjective hinj).symm
  have hk : ∀ a, pieceHom hx γ (k a) = a := fun a =>
    congrArg Subtype.val ((MonoidHom.ofInjective hinj).apply_symm_apply _)
  let e : VerticalGroup ε g α β (fun _ : Fin n => false) (fun _ => 0) ≃*
      stabilizer (FundamentalGroup M x₀) v :=
    (MulEquiv.ofBijective vIncl bijective_vIncl).symm.trans (k.trans e₀).symm
  have he : ∀ b, (e (vIncl b) : FundamentalGroup M x₀) = pieceHom hx γ (e₀.symm b) := fun b => by
    have h1 : e (vIncl b) = (k.trans e₀).symm b :=
      congrArg (k.trans e₀).symm ((MulEquiv.ofBijective vIncl bijective_vIncl).symm_apply_apply b)
    rw [h1, ← hk ((k.trans e₀).symm b)]
    exact congrArg _ (k.apply_symm_apply _)
  have hsq : ¬ ∀ a b : BorderedGroup ε g n α β, Commute (a * a) (b * b) := fun hall => by
    refine hv fun a b ha hb => ?_
    obtain ⟨a', rfl⟩ := exists_pieceHom_eq hx ha
    obtain ⟨b', rfl⟩ := exists_pieceHom_eq hx hb
    have h1 : Commute (a' * a') (b' * b') := by
      have := (hall (e₀ a') (e₀ b')).map e₀.symm.toMonoidHom
      simpa only [map_mul, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using this
    simpa only [map_mul] using h1.map (pieceHom hx γ)
  have hL : IsLarge ε g n α := (isLarge_or_commute_sq hn hα hg).resolve_right hsq
  have hshape : IsVerticalShape ε g α β (fun _ : Fin n => false) fun _ => 0 :=
    { bordered := hn
      two_le := hα
      coprime := hco
      crosscap := fun e => Nat.pos_of_ne_zero (hg e)
      full_len := fun _ e => absurd e Bool.false_ne_true
      large_or_chained := .inl hL
      solid := fun e1 e2 e3 hr => absurd (hL.sphere e1 e2) (by omega) }
  have hpar : ∀ a, (1 : FundamentalGroup M x₀ →* Multiplicative (ZMod 2)) (e a) =
      MirrorGroup.parity _ a := fun a => by
    obtain ⟨b, rfl⟩ := bijective_vIncl.2 a
    exact (MirrorGroup.parity_incl _ b).symm
  have hfix : ∀ j b, (e (vIncl b) : FundamentalGroup M x₀) • f (w j) = f (w j) ↔
      b ∈ peripheralSubgroup j := fun j b => by
    rw [he, ← hfequiv, hfinj.eq_iff, ← mem_stabilizer_iff, hw, ← hp j, ← Subgroup.map_map,
      Subgroup.mem_map_equiv (f := e₀)]
  have htorus : ∀ j, ∃ w' : VerticalGroup ε g α β (fun _ : Fin n => false) (fun _ => 0), ∀ a,
      (e a : FundamentalGroup M x₀) • f (w j) = f (w j) ↔ w'⁻¹ * a * w' ∈
        (verticalTorusEnd j : TorusEnd →*
          VerticalGroup ε g α β (fun _ : Fin n => false) (fun _ => 0)).range := fun j => by
    refine ⟨1, fun a => ?_⟩
    obtain ⟨b, rfl⟩ := bijective_vIncl.2 a
    rw [hfix, inv_one, one_mul, mul_one, verticalTorusEnd, MonoidHom.range_comp,
      Subgroup.mem_map_iff_mem bijective_vIncl.1, mem_peripheralSubgroup]
    refine ⟨fun ⟨p', q, hpq⟩ => ⟨Multiplicative.ofAdd ![p', q], ?_⟩, fun ⟨z, hz⟩ =>
      ⟨_, _, hz⟩⟩
    simpa [periphHom] using hpq
  obtain ⟨c, N, ψ, hpres, hmodel, hfibN, hval, hnd, hglued, hstd⟩ := exists_vertexModel_of_shape
    (χ := 1) hshape e hpar (fun j => f (w j)) (fun p => (Fin.elim0 p.2))
    (fun j _ => ⟨hfadj _, htorus j⟩) (fun p => Fin.elim0 p.2)
    (fun j j' _ _ a ha => hwinj j j' (k (e a)) (hfinj (by rw [hfequiv, hk]; exact ha)))
    (fun p => Fin.elim0 p.2) (fun _ p => Fin.elim0 p.2)
    fun y hy => by
      obtain ⟨z, rfl⟩ := hfsurj y hy
      obtain ⟨j, g', rfl⟩ := hwcov z
      exact .inl ⟨j, rfl, e.symm ⟨pieceHom hx γ g', pieceHom_smul hx γ g'⟩, by
        rw [e.apply_symm_apply, hfequiv]⟩
  refine ⟨c, N, ψ, hpres, hmodel, hfibN, hnd, hglued, hstd, ?_⟩
  rw [hval, he]
  rcases hfib u hu with hu' | hu'
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [← hu', e₀.symm_apply_apply]⟩
  · refine ⟨1, -1, one_ne_zero, by omega, ?_⟩
    rw [zpow_one, zpow_neg_one, ← map_inv, ← e₀.symm_apply_apply u⁻¹, map_inv e₀, hu', inv_inv]

end LowDimensionalTopology.ClosedSplit

end
