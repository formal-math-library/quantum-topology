/-
A two-sided surface that carries a finitely generated kernel.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Fibration.Proofs.TreeAxis
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Union

/-!
# A surface that carries a finitely generated kernel

The action of the fundamental group on the line through an epimorphism to the integers gives a
π₁-injective surface, whose tree has a line fixed by the kernel when that is finitely generated.
A component of the surface under an edge of the line carries the kernel, and every piece of its
complement has the kernel as stabiliser.

## Main results

* `Canon.TwoSidedCut.stabilizer_eq_ker_of_axis`: the pieces off such a component.
* `Manifold3.exists_fibre_surface`: the component.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {x₀ : M}
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (E : TwoSidedCut M)

/-- The collar of a part that is open in a collared set, as a collared set. -/
private abbrev part {C : Set M} (hC : C ⊆ E.surface) (hc : IsClosed C)
    (ho : IsOpen (Subtype.val ⁻¹' C : Set E.surface)) : TwoSidedCut M where
  surface := C
  collar z := E.collar (inclusion hC z.1, z.2)
  isCompact := E.isCompact.of_isClosed_subset hc hC
  isOpenEmbedding := E.isOpenEmbedding.comp
    ((show IsOpenEmbedding (inclusion hC) from ⟨IsEmbedding.inclusion hC, by
      rwa [range_inclusion]⟩).prodMap IsOpenEmbedding.id)
  collar_zero s := E.collar_zero _

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- An edge of the part has the ends that it has in the whole set. -/
private theorem part_side {C : Set M} (hC : C ⊆ E.surface) (hc : IsClosed C)
    (ho : IsOpen (Subtype.val ⁻¹' C : Set E.surface)) {a : ℝ} (ha : a ≠ 0)
    (e : Piece x₀ C) :
    (E.part hC hc ho).side ha e =
      Piece.ofSubset (compl_subset_compl.2 hC) (E.side ha (Piece.ofSubset hC e)) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  rfl

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- Off the part the two ends of an edge are one piece of the complement of the part. -/
private theorem ofSubset_minus_eq_plus {C : Set M} (hC : C ⊆ E.surface) {x : M}
    (hx : x ∈ E.surface) (hxC : x ∉ C) (p : Quotient x₀ x) :
    Piece.ofSubset (compl_subset_compl.2 hC) (E.minus (Piece.of hx p)) =
      Piece.ofSubset (compl_subset_compl.2 hC) (E.plus (Piece.of hx p)) := by
  have hoff : ∀ u, E.fibrePath ⟨x, hx⟩ (-1) 1 u ∈ Cᶜ := fun u hu => by
    rw [fibrePath_apply] at hu
    have h0 := E.collar_mem_surface_iff.1 (hC hu)
    rw [h0, E.collar_zero] at hu
    exact hxC hu
  show Piece.of _ (p.trans (E.out ⟨x, hx⟩ (-1))) = Piece.of _ (p.trans (E.out ⟨x, hx⟩ 1))
  rw [← E.out_trans ⟨x, hx⟩ (-1) 1, ← Path.Homotopic.Quotient.trans_assoc]
  exact (Piece.of_trans _ _ _ _ hoff).symm

include hloc in
/-- **The pieces off a component under a fixed axis.**  A component of a collared set with an edge
on a line translated by an element of value one and fixed by the kernel has a complement all
whose pieces have the kernel as stabiliser and form one orbit. -/
theorem stabilizer_eq_ker_of_axis {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    {t : FundamentalGroup M x₀} (ht : (φ t).toAdd = 1) (h : Piece x₀ E.surfaceᶜ → ℤ)
    (hh : ∀ g v, h (g • v) = (φ g).toAdd + h v) (γ : ℤ → Piece x₀ E.surfaceᶜ) {d : ℕ} (hd : 0 < d)
    (hγi : Injective γ) (hγ : ∀ i, (E.graph x₀).Adj (γ i) (γ (i + 1)))
    (hγt : ∀ i, t • γ i = γ (i + d)) (hγK : ∀ i, ∀ k ∈ φ.ker, k • γ i = γ i)
    {C : Set M} (hCS : C ⊆ E.surface) (hCc : IsClosed C)
    (hCo : IsOpen (Subtype.val ⁻¹' C : Set E.surface)) (hCp : IsPathConnected C) {x : M}
    (hx : x ∈ C) (q : Path x₀ x)
    (hq : s(E.minus (Piece.of (hCS hx) (qmk q)), E.plus (Piece.of (hCS hx) (qmk q))) =
      s(γ 0, γ 1)) :
    (∀ v : Piece x₀ Cᶜ, MulAction.stabilizer (FundamentalGroup M x₀) v = φ.ker) ∧
    (∀ v w : Piece x₀ Cᶜ, ∃ g : FundamentalGroup M x₀, g • v = w) ∧
    CharacterVariety.pi1Image C ⟨x, hx⟩ q = φ.ker := by
  set D := E.part hCS hCc hCo
  have : PathConnectedSpace D.surface := isPathConnected_iff_pathConnectedSpace.1 hCp
  have hT := D.isTree_graph (x₀ := x₀) hloc
  let π : Piece x₀ E.surfaceᶜ → Piece x₀ D.surfaceᶜ := Piece.ofSubset (compl_subset_compl.2 hCS)
  let e₀ : Piece x₀ D.surface := Piece.of hx (qmk q)
  let ē : Piece x₀ E.surface := Piece.of (hCS hx) (qmk q)
  have hπ : ∀ g v, π (g • v) = g • π v := fun g v => Piece.ofSubset_smul _ g v
  -- a piece of the set gives the loops that fix it
  have hker : ∀ g : FundamentalGroup M x₀, g • ē = ē → g ∈ φ.ker := fun g hg => by
    have h1 : h (g • E.minus ē) = h (E.minus ē) := by rw [← E.minus_smul, hg]
    rw [hh] at h1
    exact Multiplicative.toAdd.injective (by simpa using h1)
  have hfixe : ∀ k ∈ φ.ker, k • e₀ = e₀ := fun k hk => by
    have hend : k • E.minus ē = E.minus ē ∧ k • E.plus ē = E.plus ē := by
      rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
        exact ⟨hγK _ k hk, hγK _ k hk⟩
    have hek : k • ē = ē :=
      E.ends_injective hloc (by rw [E.minus_smul, hend.1]) (by rw [E.plus_smul, hend.2])
    exact (Piece.ofSubset_injective (A := C) (B := E.surface \ C) hCc (by
      have hcl : IsClosed (E.surface \ C) := by
        obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hCo
        rw [show E.surface \ C = E.surface ∩ Oᶜ from Set.ext fun z =>
          ⟨fun hz => ⟨hz.1, fun hzO => hz.2 (hOC.le (show (⟨z, hz.1⟩ : E.surface) ∈ _ from hzO))⟩,
            fun hz => ⟨hz.1, fun hzC => hz.2 (hOC.ge (show (⟨z, hz.1⟩ : E.surface) ∈ _ from hzC))⟩⟩]
        exact E.isCompact.isClosed.inter hO.isClosed_compl
      exact hcl) disjoint_sdiff_right hCS (by rw [union_sdiff_cancel hCS]))
      ((Piece.ofSubset_smul hCS k e₀).trans hek)
  -- the image of the line
  have hcase : ∀ i, π (γ i) = π (γ (i + 1)) ∨
      ∃ g : FundamentalGroup M x₀, s(g • γ 0, g • γ 1) = s(γ i, γ (i + 1)) := by
    intro i
    obtain ⟨e, he⟩ : ∃ e, s(E.minus e, E.plus e) = s(γ i, γ (i + 1)) := by
      rcases (E.graph_adj_iff hloc).1 (hγ i) with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · exact ⟨e, by rw [h1, h2]⟩
      · exact ⟨e, by rw [h1, h2, Sym2.eq_swap]⟩
    obtain ⟨y, hy, p, rfl⟩ := e.exists_of
    by_cases hyC : y ∈ C
    · obtain ⟨g, hg⟩ := D.exists_smul_eq_of_connected e₀ (Piece.of hyC p)
      have hg' : g • ē = Piece.of hy p :=
        (Piece.ofSubset_smul hCS g e₀).symm.trans (congrArg (Piece.ofSubset hCS) hg)
      refine .inr ⟨g, ?_⟩
      rw [← hg', E.minus_smul, E.plus_smul] at he
      rw [← he, ← Sym2.map_mk (f := (g • ·)), ← hq, Sym2.map_mk]
    · refine .inl ?_
      have := E.ofSubset_minus_eq_plus hCS hy hyC p
      rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this
      exacts [this, this.symm]
  -- only the translates of the first edge cross
  have horbit : ∀ i : ℤ, 0 < i → i < d → π (γ i) = π (γ (i + 1)) := fun i hi hid => by
    refine (hcase i).resolve_right fun ⟨g, hg⟩ => ?_
    have hk : (t ^ (φ g).toAdd)⁻¹ * g ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
      exact Multiplicative.toAdd.injective (by simp [ht])
    have hpow : ∀ (j i : ℤ), t ^ j • γ i = γ (i + j * d) := by
      intro j
      induction j using Int.induction_on with
      | zero => intro i; rw [zpow_zero, one_smul, zero_mul, add_zero]
      | succ n ih =>
        intro i
        rw [zpow_add, zpow_one, mul_smul, hγt, ih]
        exact congrArg γ (by ring)
      | pred n ih =>
        intro i
        have : t⁻¹ • γ i = γ (i - d) := by rw [inv_smul_eq_iff, hγt, sub_add_cancel]
        rw [zpow_sub, zpow_one, mul_smul, this, ih]
        exact congrArg γ (by ring)
    have hgi : ∀ l : ℤ, g • γ l = γ (l + (φ g).toAdd * d) := fun l => by
      conv_lhs => rw [← mul_inv_cancel_left (t ^ (φ g).toAdd) g, mul_smul, hγK l _ hk]
      exact hpow _ l
    rw [hgi, hgi, Sym2.eq_iff] at hg
    rcases hg with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have := hγi h1
      rcases lt_trichotomy (φ g).toAdd 0 with hj | hj | hj <;> nlinarith
    · have := hγi h1
      have := hγi h2
      omega
  have hline : π (γ 1) = t • π (γ 0) := by
    rw [← hπ, hγt, zero_add]
    have : ∀ n : ℕ, n < d → π (γ 1) = π (γ (n + 1)) := by
      intro n
      induction n with
      | zero => intro; simp
      | succ n ih =>
        intro hn
        rw [ih (by omega)]
        exact_mod_cast horbit (n + 1) (by omega) (by omega)
    have := this (d - 1) (by omega)
    rwa [show ((d - 1 : ℕ) : ℤ) + 1 = d by omega] at this
  -- the first edge in the tree of the component
  have hends : s(D.minus e₀, D.plus e₀) = s(π (γ 0), t • π (γ 0)) := by
    rw [← hline, show D.minus e₀ = π (E.minus ē) from E.part_side hCS hCc hCo _ e₀,
      show D.plus e₀ = π (E.plus ē) from E.part_side hCS hCc hCo _ e₀, ← Sym2.map_mk (f := π), hq,
      Sym2.map_mk]
  set a : Piece x₀ D.surfaceᶜ := π (γ 0)
  have haT : (D.graph x₀).Adj a (t • a) := by
    have := D.adj_ends hloc e₀
    rcases Sym2.eq_iff.1 hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this
    exacts [this, this.symm]
  have hturn : t • t • a ≠ a := fun hc => by
    rcases Sym2.eq_iff.1 hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact D.minus_ne_plus hloc (t • e₀) e₀ ⟨by rw [D.minus_smul, h1, h2],
        by rw [D.plus_smul, h1, h2, hc]⟩
    · exact D.minus_ne_plus hloc (t • e₀) e₀ ⟨by rw [D.minus_smul, h1, h2, hc],
        by rw [D.plus_smul, h1, h2]⟩
  obtain ⟨hall, hstab⟩ := hT.exists_eq_zpow_smul D.preservesAdj ht haT hturn
    (fun k hk => (hπ k _).symm.trans (congrArg π (hγK 0 k hk)))
    (fun u v huv => D.exists_smul_sym2_eq hloc haT huv)
  refine ⟨fun v => Subgroup.ext fun g => ?_, fun v w => ?_, Subgroup.ext fun g => ?_⟩
  · obtain ⟨j, rfl⟩ := hall v
    have key : g • t ^ j • a = t ^ j • a ↔ ((t ^ j)⁻¹ * g * t ^ j) • a = a := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff]
    rw [MulAction.mem_stabilizer_iff, key, ← MulAction.mem_stabilizer_iff, hstab,
      MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_assoc,
      mul_comm (φ g), inv_mul_cancel_left]
  · obtain ⟨i, rfl⟩ := hall v
    obtain ⟨j, rfl⟩ := hall w
    exact ⟨t ^ (j - i), by rw [smul_smul, ← zpow_add, sub_add_cancel]⟩
  · rw [← Piece.smul_mk_eq_iff]
    refine ⟨fun hg => hker g ?_, fun hg => hfixe g hg⟩
    exact (Piece.ofSubset_smul hCS g e₀).symm.trans (congrArg (Piece.ofSubset hCS) hg)

end Canon.TwoSidedCut

namespace Manifold3

open Canon

/-- **The surface of a class with finitely generated kernel.**  In a compact irreducible
3-manifold, orientable or not, an epimorphism to the integers with finitely generated kernel has
a connected two-sided π₁-injective surface, no sphere, with the kernel as its group, off which
every piece has the kernel as stabiliser, all pieces forming one orbit. -/
theorem exists_fibre_surface {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : IsIrreducible M) {x₀ : M} {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (hφ : Surjective φ) (hfg : φ.ker.FG) :
    ∃ (C : Set M) (x : M) (hx : x ∈ C) (q : Path x₀ x),
      IsSmoothTwoSidedSurface C ∧ IsPathConnected C ∧ Canon.IsPi1Injective C ∧
      IsEmpty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (∀ v : Piece x₀ Cᶜ, MulAction.stabilizer (FundamentalGroup M x₀) v = φ.ker) ∧
      (∀ v w : Piece x₀ Cᶜ, ∃ g : FundamentalGroup M x₀, g • v = w) ∧
      CharacterVariety.pi1Image C ⟨x, hx⟩ q = φ.ker := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let act : MulAction (FundamentalGroup M x₀) ℤ := MulAction.compHom ℤ φ
  have hsmul : ∀ (g : FundamentalGroup M x₀) (n : ℤ), g • n = (φ g).toAdd + n := fun _ _ => rfl
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h => by
      rw [intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
  have hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h hab hba => by
      rw [intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  have ht1 : (φ t).toAdd = 1 := by rw [ht]; rfl
  obtain ⟨S, hS, -, -, ⟨-, hinj⟩, hred⟩ := exists_reduced_surface_of_action isTree_intLine
    hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim }
    (Or.inl rfl) fun n => ⟨t, by rw [hsmul, ht1]; omega⟩
  have htwo := hS.smooth.isTwoSided
  obtain ⟨E, rfl⟩ := htwo.exists_twoSidedCut hS.smooth.1.isCompact
  obtain ⟨L⟩ := hS.complement
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  let h : Piece x₀ E.surfaceᶜ → ℤ := Piece.lift L
  have hh : ∀ g v, h (g • v) = (φ g).toAdd + h v := fun g v => Piece.lift_smul L g v
  obtain ⟨γ, d, hd, hγi, hγ, hγt, hγK⟩ := (E.isTree_graph hloc).exists_fixed_axis E.preservesAdj h
    hh ht1 hfg
  obtain ⟨e, he⟩ : ∃ e, s(E.minus e, E.plus e) = s(γ 0, γ 1) := by
    rcases (E.graph_adj_iff hloc).1 (hγ 0) with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact ⟨e, by rw [h1, h2, zero_add]⟩
    · exact ⟨e, by rw [h1, h2, zero_add, Sym2.eq_swap]⟩
  obtain ⟨x, hxS, p, rfl⟩ := e.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  set C := connectedComponentIn E.surface x
  have hC := hS.smooth.component x
  have hxC : x ∈ C := mem_connectedComponentIn hxS
  have : LocallyPathConnectedSpace E.surface := E.locallyPathConnectedSpace_surface
  have hsub : (Subtype.val ⁻¹' C : Set E.surface) = connectedComponent ⟨x, hxS⟩ := by
    show (Subtype.val ⁻¹' connectedComponentIn E.surface x) = _
    rw [connectedComponentIn_eq_image hxS, preimage_image_eq _ Subtype.val_injective]
  have hCo : IsOpen (Subtype.val ⁻¹' C : Set E.surface) := by
    rw [hsub]
    exact isOpen_connectedComponent
  have hCp : IsPathConnected C := by
    show IsPathConnected (connectedComponentIn E.surface x)
    rw [connectedComponentIn_eq_image hxS, ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent.image continuous_subtype_val
  obtain ⟨h1, h2, h3⟩ := E.stabilizer_eq_ker_of_axis hloc ht1 h hh γ hd hγi hγ hγt hγK
    (connectedComponentIn_subset _ x) hC.1 hCo hCp hxC q he
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hirr : Canon.IsIrreducible M :=
    hM.toOther TopManifold.IsTopologicalManifold.of_chartedSpace
  exact ⟨C, x, hxC, q, hC, hCp, hinj.connectedComponentIn x,
    ⟨fun f => (hred x hxS).1 ⟨f⟩ (hirr.2 _ ⟨f⟩ hC.isTwoSided)⟩, h1, h2, h3⟩

end Manifold3
