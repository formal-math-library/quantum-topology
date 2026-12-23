/-
A bordered piece with a Seifert fibred double has a tested code with one vertical vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.Vertical
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Small
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceTori
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SeifertDouble
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedFibred.Codes
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeExists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Cover
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.KindsModelled
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceFlip
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VerticalVertexModel

/-!
# Pieces with Seifert fibred doubles

When the double of a piece with boundary is Seifert fibred and no boundary group has finite
index, the piece is Seifert fibred over a large base and each boundary torus is one mirror.  So
the group of the mirrored piece fixes the vertex of the tree with one vertex, a vertical vertex
with all circles mirrors, and the piece has a code that passes the test of the kinds: the empty
family of tori on the Seifert side.

## Main results

* `LowDimensionalTopology.Refuter.exists_verticalIso_of_tori`: the group of the mirrored piece.
* `LowDimensionalTopology.Refuter.exists_splitCode_of_seifertDouble`: the code.
-/

open Set Function Topology MulAction
open Canon (manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath peripheralSubgroupB)
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred
open LowDimensionalTopology.SeifertBordered

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

section

variable {G R : Type} [Group G] {H : R → Subgroup G} {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ}
  {β : Fin r → ℤ}

/-- **A mirror group over all boundary tori is a vertical group with all circles mirrors.** -/
theorem exists_verticalIso_of_tori (φ : G ≃* BorderedGroup ε g n α β) (σ : Fin n ≃ R)
    (hH : ∀ j z, z ∈ H (σ j) ↔ φ z ∈ peripheralSubgroup j) :
    ∃ Ψ : MirrorGroup H ≃* VerticalGroup ε g α β (fun _ : Fin n => true) (fun _ => 1),
      ∀ x, MirrorGroup.parity _ (Ψ x) = MirrorGroup.parity H x := by
  obtain ⟨Ψ, -, -, hΨ⟩ := Chambers.exists_verticalIso_of_regions (full := fun _ : Fin n => true)
    (len := fun _ => 1) (H := H) φ (fun _ => 1) (fun _ => 1) (fun j => φ.symm (periph j))
    (fun j i => φ.symm (periph j) ^ i) (fun j _ => ⟨0, by simp⟩)
    (fun j i _ => by rw [Nat.cast_one, zpow_add_one, (Commute.zpow_self _ i).eq])
    (fun j _ _ => σ j) (fun j hj j' hj' i i' => by simp)
    (fun x => ⟨σ.symm x, one_pos, 0, σ.apply_symm_apply x⟩) fun j hj i z => by
      simp only [hH, inv_one, one_mul, mul_one, reflectionSubgroup, if_true, map_mul, map_inv,
        map_zpow, MulEquiv.apply_symm_apply]
      have hp : periph j ^ i ∈ (peripheralSubgroup j : Subgroup (BorderedGroup ε g n α β)) :=
        zpow_mem (Subgroup.subset_closure (by simp)) i
      rw [Subgroup.mul_mem_cancel_right _ (inv_mem hp), Subgroup.mul_mem_cancel_left _ hp]
  exact ⟨Ψ, hΨ⟩

end

variable {x : PieceInput} {a : ℕ} {P : List (List ℕ)}

/-- **A piece with a Seifert fibred double has a tested code**, when no boundary group has finite
index. -/
theorem exists_splitCode_of_seifertDouble (hx : IsPiece x) (hP : treeTest x.1 a P = true)
    (hfin : ¬ IBundle.HasFiniteIndexBoundary x.space) {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M)
    (hb : manifoldBoundary 3 M = ∅) {D : Doubling x.space M}
    (hseam : D.seam = manifoldBoundary 3 x.space) {a₀ : D.seam} {C : Canon.TwoSidedCut M}
    (hC : D.IsFlipCut a₀ C) (S : Manifold3.SeifertFibration M) :
    ∃ (a : ℕ) (P : List (List ℕ)) (C : PieceCode)
      (χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (e : pieceGroup x P ≃* listedGroup C.1.toGraphCode.presentation) (κ : List AllCert),
      treeTest x.1 a P = true ∧ C.isStandard = true ∧ IsCodeParity C χ ∧
      IsMirrorParity x P (χ.comp e.toMonoidHom) ∧ allKinds.vertexTest C κ = true := by
  classical
  have := hx.pathConnectedSpace
  have := hx.compactSpace
  have := hx.connectedSpace
  have := hM.t2Space
  -- the piece is Seifert fibred
  obtain ⟨f, hf⟩ := Chambers.exists_freeGroup_double hC hseam hfin
  have hsurj : Surjective (FreeGroup.lift fun c : Bool =>
      Multiplicative.ofAdd (bif c then ((1 : ℤ), (0 : ℤ)) else (0, 1))) := fun z =>
    ⟨FreeGroup.of true ^ z.toAdd.1 * FreeGroup.of false ^ z.toAdd.2,
      Multiplicative.toAdd.injective (by simp [toAdd_zpow])⟩
  obtain ⟨ε₀, g₀, r₀, α₀, β₀, b₀, hadm, ⟨q⟩⟩ := ClosedFibred.exists_admissible_group hM hor hirr
    hb S (D.base a₀) (ClosedFibred.index_zpowers_eq_zero f hf _ hsurj)
  obtain ⟨hX, ⟨SX⟩, -⟩ := Chambers.exists_seifertPiece_of_seifertDouble hx.isOrientableManifold
    hx.isPi1Injective hx.isEmpty_sphere hx.isIrreducible ⟨a₀, hseam ▸ a₀.2⟩ hfin hseam hC hadm
    q.symm
  obtain ⟨ε, g, r, n, α, β, φ, e₀, hn, hg, hα, hco, hφ, hdisj, hcov, -, -, hper⟩ :=
    Chambers.exists_borderedGroup hX SX (a₀ : x.space)
  choose p hp using hper
  rw [TopManifold.boundary_eq_other_of_other hX.isOrientableManifold.1] at hcov
  -- the tori are the components of the seam
  have hsub : ∀ j, range (φ j) ⊆ D.seam := fun j =>
    hseam ▸ hcov ▸ subset_iUnion (fun j => range (φ j)) j
  let pt : Fin n → D.seam := fun j => ⟨φ j (1, 1), hsub j ⟨_, rfl⟩⟩
  have hone : ∀ {i : Fin n} {s : Set x.space}, IsPreconnected s → s ⊆ D.seam →
      ∀ {c}, c ∈ s → c ∈ range (φ i) → s ⊆ range (φ i) := fun hs hle _ hc hci =>
    Chambers.subset_of_isPreconnected (fun k => (hφ k).isClosed_range) hdisj hs
      (hcov.symm ▸ hseam ▸ hle) hc hci
  have hjoin : ∀ s : D.seam, ∃! j, Joined (pt j) s := fun s => by
    obtain ⟨i, c, hc⟩ : ∃ i, (s : x.space) ∈ range (φ i) :=
      mem_iUnion.1 (hcov.symm ▸ hseam ▸ s.2)
    let l : C(Circle × Circle, D.seam) :=
      ⟨fun w => ⟨φ i w, hsub i ⟨w, rfl⟩⟩, (φ i).continuous.subtype_mk _⟩
    refine ⟨i, ⟨((PathConnectedSpace.somePath (1, 1) c).map l.continuous).cast rfl
      (Subtype.ext hc.symm)⟩, fun k ⟨η⟩ => ?_⟩
    by_contra hki
    exact disjoint_left.1 (hdisj hki)
      (hone (isPreconnected_range (η.map continuous_subtype_val).continuous)
        (range_subset_iff.2 fun t => (η t).2) ⟨0, (η.map continuous_subtype_val).source⟩
        ⟨(1, 1), rfl⟩ ⟨1, (η.map continuous_subtype_val).target⟩) ⟨c, hc⟩
  have hH : ∀ j z, z ∈ D.seamGroups pt p j ↔ e₀ z ∈ peripheralSubgroup j := fun j z => by
    have h : D.seamGroups pt p j = ((FundamentalGroup.map (φ j) (1, 1)).range.map
        (fundamentalGroupMulEquivOfPath (p j)).toMonoidHom) :=
      congrArg _ (Chambers.range_map_subVal_eq (φ j) (hφ j).isEmbedding (hsub j) (1, 1)
        fun l hl => hone (isPreconnected_range l.continuous) hl ⟨0, l.source⟩ ⟨(1, 1), rfl⟩)
    rw [h, ← hp j, ← Subgroup.map_map]
    exact (Subgroup.mem_map_iff_mem e₀.injective).symm
  have hL : IsLarge ε g n α := isLarge_of_index_eq_zero (β := β) hn hα hg fun j => by
    rw [← Chambers.index_seamGroups_eq_zero hseam hfin pt p j, ← Subgroup.index_map_equiv _ e₀]
    refine congrArg _ (Subgroup.ext fun z => ?_)
    exact ⟨fun hz => ⟨e₀.symm z, (hH j _).2 (by rwa [e₀.apply_symm_apply]), e₀.apply_symm_apply z⟩,
      fun ⟨w, hw, he⟩ => he ▸ (hH j w).1 hw⟩
  have hshape : IsVerticalShape ε g α β (fun _ : Fin n => true) (fun _ => 1) :=
    { bordered := hn
      two_le := hα
      coprime := hco
      crosscap := fun e => Nat.pos_of_ne_zero (hg e)
      full_len := fun _ _ => rfl
      large_or_chained := .inl hL
      solid := fun e1 e2 e3 hr => absurd (hL.sphere e1 e2) (by omega) }
  obtain ⟨Φ, -, hΦp, -⟩ := Chambers.exists_evenEquiv hC pt p hjoin
  obtain ⟨Θ, hΘ⟩ := exists_verticalIso_of_tori e₀ (Equiv.refl _) hH
  -- one vertical vertex
  let : MulAction (D.FlipGroup a₀) PUnit := { smul := fun _ _ => ⟨⟩, one_smul := fun _ => rfl,
                                              mul_smul := fun _ _ _ => rfl }
  let χ : D.FlipGroup a₀ →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom
  let T : SimpleGraph PUnit := ⊥
  have hmodel : ∀ y : PUnit, ∃ M : VertexModel T χ y, IsVerticalKindModel M ∧
      ∀ small : Prop, ¬ small → IsStandardVertex { M.vertex with ends := M.glued } small :=
    fun y => by
    have htop : stabilizer (D.FlipGroup a₀) y = ⊤ := Subgroup.ext fun g => by simp
    let e : VerticalGroup ε g α β (fun _ : Fin n => true) (fun _ => 1) ≃*
        stabilizer (D.FlipGroup a₀) y :=
      Θ.symm.trans (Φ.trans (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)))
    obtain ⟨c, N, ψ, -, hmodel, hfib, -, hnd, hglued, hstd⟩ := exists_vertexModel_of_shape
      (T := T) (χ := χ) hshape e
      (fun b => (hΦp (Θ.symm b)).trans ((hΘ _).symm.trans (by rw [Θ.apply_symm_apply])))
      (fun _ => y) (fun _ => y) (fun _ h => absurd h one_ne_zero)
      (fun _ h => absurd h (by simp))
      (fun _ _ h => absurd h one_ne_zero) (fun _ _ h => absurd h (by simp))
      (fun _ _ h => absurd h one_ne_zero) fun z hz => absurd hz (by simp [T])
    exact ⟨N, ⟨c, ψ, hmodel, hfib, hnd, hglued⟩, hstd⟩
  choose N hkind hstd using hmodel
  have hN : HasStandardModels N (∅ : Set PUnit) ∅ :=
    { standard := fun y => hstd y _ id
      smul_mem := fun _ _ h => h
      small_end := fun _ h => absurd h id
      klein_conj := fun _ h => absurd h id
      fibre_ne := fun y z g _ _ h => absurd h (by simp [T])
      fibre_ne_small := fun _ _ _ _ h => absurd h id }
  have hT : T.IsTree := ⟨SimpleGraph.Connected.mk (fun y z => Subsingleton.elim y z ▸ .refl _),
    SimpleGraph.isAcyclic_bot⟩
  obtain ⟨c, χc, m, Ψ, pos, hc⟩ := exists_modelledCode hT
    (fun g _ _ h => absurd h (by simp [T])) (fun g _ _ h => absurd h (by simp [T]))
    ⟨∅, fun y z h => absurd h (by simp [T])⟩ hN
  obtain ⟨e, he⟩ := exists_pieceGroup_flipGroup hx hP hseam hC
  exact exists_tested_code allKinds hP e he hc fun v =>
    hc.exists_allKinds (Or.inr ⟨id, Or.inr (Or.inl (hkind _))⟩)

end LowDimensionalTopology.Refuter

end
