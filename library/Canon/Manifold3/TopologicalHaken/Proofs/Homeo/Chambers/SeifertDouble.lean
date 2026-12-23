/-
A manifold with a Seifert double is a Seifert fibred toral piece.
-/
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Lemmas.LowDimensionalTopology.Mirror.NormalFibre
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalSeifert
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedFibred.SurfaceQuotient
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.SeamGroups
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.Structure
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.FlipIso

/-!
# Manifolds with a Seifert double

Let the double of a manifold along its injective boundary have the group of an admissible closed
Seifert code, and no boundary group have finite index.  The fibre is in the group of the manifold
and in every conjugate of every boundary group, so each boundary component is a torus and the
manifold is Seifert fibred: the empty family of tori of a bordered piece gives one vertical
vertex.

## Main results

* `LowDimensionalTopology.Chambers.nonempty_homeomorph_torus_of_normal_mem`: the boundary tori.
* `LowDimensionalTopology.Chambers.exists_evenEquiv`, `LowDimensionalTopology.Chambers.exists_freeGroup_double`.
* `LowDimensionalTopology.Chambers.exists_seifertPiece_of_seifertDouble`: the piece and its fibre.
-/

noncomputable section

open Set Function Topology
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (IsIrreducible IsOrientableManifold IsPi1Injective manifoldBoundary)
open FundamentalGroup (peripheralSubgroupB fundamentalGroupMulEquivOfPath)
open NormalSurfaces.SeifertClass (SeifertGroup)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace LowDimensionalTopology.Chambers

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- A generator of a normal cyclic subgroup in a peripheral subgroup is in those of all paths
from the component. -/
theorem mem_peripheralSubgroup_of_normal {A : Set X} {c : FundamentalGroup X x₀}
    (hn : (Subgroup.zpowers c).Normal) {a : A} {γ : Path (a : X) x₀}
    (hc : c ∈ peripheralSubgroupB A a γ) {z : A} (hz : Joined a z) (γ' : Path (z : X) x₀) :
    c ∈ peripheralSubgroupB A z γ' := by
  obtain ⟨η⟩ := hz
  rw [← FundamentalGroup.peripheralSubgroup_path_in A η γ',
    FundamentalGroup.peripheralSubgroup_eq_map_conj A a γ, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply]
  obtain ⟨k, hk⟩ := hn.conj_mem c (Subgroup.mem_zpowers c) (FundamentalGroup.fromPath
    (qmk (γ.symm.trans ((η.map continuous_subtype_val).trans γ'))))⁻¹
  rw [inv_inv] at hk
  exact hk ▸ zpow_mem hc k

variable [CompactSpace X] (hor : IsOrientableManifold 3 X)
  (hinj : IsPi1Injective (manifoldBoundary 3 X))
  (hns : ∀ a : manifoldBoundary 3 X,
    IsEmpty (connectedComponent a ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
include hor hinj hns

/-- **A boundary component whose group holds a normal cyclic subgroup is a torus.** -/
theorem nonempty_homeomorph_torus_of_normal_mem {c : FundamentalGroup X x₀}
    (hinf : ¬ IsOfFinOrder c) (hn : (Subgroup.zpowers c).Normal) (a : manifoldBoundary 3 X)
    (γ : Path (a : X) x₀) (hc : c ∈ peripheralSubgroupB (manifoldBoundary 3 X) a γ) :
    Nonempty (connectedComponent a ≃ₜ Circle × Circle) := by
  have : ConnectedSpace (connectedComponent a) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have hL := hor.isClosedTopologicalManifold_boundaryComponent a
  have := hL.compactSpace
  have hL₂ := hor.isOrientableManifold_boundaryComponent a
  let z : connectedComponent a := ⟨a, mem_connectedComponent⟩
  let φ : FundamentalGroup (connectedComponent a) z →* FundamentalGroup X x₀ :=
    (fundamentalGroupMulEquivOfPath γ).toMonoidHom.comp
      ((FundamentalGroup.map (IBundle.boundaryIncl X) a).comp
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(connectedComponent a, manifoldBoundary 3 X)) z))
  have hbij := Canon.bijective_map_val_of_connectedComponent_subset (L := connectedComponent a)
    (x := a) mem_connectedComponent subset_rfl
  have hφ : Injective φ :=
    (fundamentalGroupMulEquivOfPath γ).injective.comp ((hinj a).comp hbij.1)
  obtain ⟨u, hu⟩ := FundamentalGroup.mem_peripheralSubgroup_iff.1 hc
  obtain ⟨w, rfl⟩ := hbij.2 u
  have hw : φ w = c := hu
  have hw₀ : ¬ IsOfFinOrder w := fun h => hinf (hw ▸ φ.isOfFinOrder h)
  have : Nontrivial (FundamentalGroup (connectedComponent a) z) :=
    ⟨w, 1, fun h => hw₀ (h ▸ IsOfFinOrder.one)⟩
  rcases commutative_or_dependent_surface hL₂ hL.interior_eq_univ z with hab | hdep
  · exact TorusTheorem.nonempty_homeomorph_torus_of_commute hL₂
      hL.interior_eq_univ hab
  exfalso
  obtain ⟨f, hf⟩ := ClosedFibred.exists_surjective_surface hL₂ hL.interior_eq_univ (hns a) z
  -- every class is proportional to that of the normal element
  have key : ∀ y, ∃ m n : ℤ, m ≠ 0 ∧ m • (f y).toAdd + n • (f w).toAdd = 0 := fun y => by
    obtain ⟨k, hk⟩ := hn.conj_mem c (Subgroup.mem_zpowers c) (φ y)
    obtain ⟨l, hl⟩ := hn.conj_mem c (Subgroup.mem_zpowers c) (φ y)⁻¹
    simp only [inv_inv] at hk hl
    have h1 : c ^ (k * l) = c ^ (1 : ℤ) := by
      rw [zpow_mul, hk, conj_zpow, hl, zpow_one]
      group
    have hcomm : Commute (y * y) w := by
      refine hφ ?_
      simp only [map_mul, hw]
      have h2 : φ y * φ y * c * (φ y * φ y)⁻¹ = c ^ (k * k) := by
        rw [zpow_mul, hk, conj_zpow, hk]
        group
      have h3 : c ^ (k * k) = c := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one
          ((injective_zpow_iff_not_isOfFinOrder.2 hinf) h1) with rfl | rfl <;> simp
      exact mul_inv_eq_iff_eq_mul.1 (h2.trans h3)
    obtain ⟨m, n, hmn, hone⟩ := hdep (y * y) w hcomm
    refine ⟨2 * m, n, mul_ne_zero two_ne_zero fun hm => ?_, ?_⟩
    · subst hm
      rw [zpow_zero, one_mul] at hone
      exact hw₀ (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hmn.resolve_left (not_not.2 rfl), hone⟩)
    · have h4 := congrArg (fun g => (f g).toAdd) hone
      simp only [map_mul, map_zpow, map_one, toAdd_mul, toAdd_zpow, toAdd_one] at h4
      rwa [mul_smul, two_smul, ← smul_add]
  obtain ⟨y₁, h₁⟩ := hf (Multiplicative.ofAdd (1, 0))
  obtain ⟨y₂, h₂⟩ := hf (Multiplicative.ofAdd (0, 1))
  obtain ⟨m, n, hm, e₁⟩ := key y₁
  obtain ⟨m', n', hm', e₂⟩ := key y₂
  rw [h₁, Prod.ext_iff] at e₁
  rw [h₂, Prod.ext_iff] at e₂
  simp only [toAdd_ofAdd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_one, mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at e₁ e₂
  rcases mul_eq_zero.1 e₁.2 with hn0 | hw2
  · exact hm (by simpa [hn0] using e₁.1)
  · exact hm' (by simpa [hw2] using e₂.2)

omit [CompactSpace X] hor hinj hns in
/-- A group element fixing the pieces over all boundary points lies in all boundary groups. -/
theorem smul_piece_eq_of_forall_mem {c : FundamentalGroup X x₀}
    (hc : ∀ (z : manifoldBoundary 3 X) (γ : Path (z : X) x₀),
      c ∈ peripheralSubgroupB (manifoldBoundary 3 X) z γ)
    (w : Canon.Piece x₀ (manifoldBoundary 3 X)) : c • w = w := by
  obtain ⟨z, hz, p, rfl⟩ := w.exists_of
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  refine (Canon.Piece.smul_mk_eq_iff _ hz p).2 ?_
  obtain ⟨u, hu⟩ := FundamentalGroup.mem_peripheralSubgroup_iff.1 (hc ⟨z, hz⟩ p.symm)
  refine ⟨u, ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hu, MulEquiv.symm_apply_eq]
  exact ((FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply p.symm _).symm.trans
    (by rw [Path.symm_symm]))

section

omit [CompactSpace X] hor hinj hns
variable {M : Type} [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}

/-- Without boundary groups of finite index the groups of the seam have infinite index. -/
theorem index_seamGroups_eq_zero (hseam : D.seam = manifoldBoundary 3 X)
    (hfin : ¬ IBundle.HasFiniteIndexBoundary X) {ι : Type} (pt : ι → D.seam)
    (γ : ∀ j, Path (pt j : X) (a₀ : X)) (j : ι) : (D.seamGroups pt γ j).index = 0 := by
  have h : ∀ s : Set X, s = manifoldBoundary 3 X → ∀ (p : s) (δ : Path (p : X) (a₀ : X)),
      (peripheralSubgroupB s p δ).index = 0 := by
    rintro s rfl p δ
    refine (Subgroup.index_map_equiv _ (fundamentalGroupMulEquivOfPath δ)).trans ?_
    by_contra h
    exact hfin ⟨p, ⟨h⟩⟩
  exact h _ hseam (pt j) (γ j)

variable [T2Space M] [PathConnectedSpace X] {C : Canon.TwoSidedCut M} (hC : D.IsFlipCut a₀ C)
include hC

/-- **The even part of the mirror group is the group of the double.** -/
theorem exists_evenEquiv {ι : Type} (pt : ι → D.seam) (γ : ∀ j, Path (pt j : X) (a₀ : X))
    (hjoin : ∀ s : D.seam, ∃! j, Joined (pt j) s) :
    ∃ Φ : MirrorGroup (D.seamGroups pt γ) ≃* D.FlipGroup a₀,
      (∀ g, Φ (MirrorGroup.incl _ g) =
        SemidirectProduct.inl (FundamentalGroup.map (D.copy false) (a₀ : X) g)) ∧
      (∀ x, SemidirectProduct.rightHom (Φ x) = MirrorGroup.parity _ x) ∧
      ∃ E : FundamentalGroup M (D.base a₀) ≃* (MirrorGroup.parity (D.seamGroups pt γ)).ker,
        ∀ m, Φ (E m) = SemidirectProduct.inl m := by
  obtain ⟨Φ, hΦi, -, hΦp⟩ := hC.exists_mulEquiv_flipGroup pt γ hjoin
  let i : FundamentalGroup M (D.base a₀) →* (MirrorGroup.parity (D.seamGroups pt γ)).ker :=
    (Φ.symm.toMonoidHom.comp SemidirectProduct.inl).codRestrict _ fun m => by
      simp [MonoidHom.mem_ker, ← hΦp]
  have hi : Bijective i := by
    refine ⟨fun m n h => SemidirectProduct.inl_injective (Φ.symm.injective
      (congrArg Subtype.val h)), fun y => ⟨(Φ y).left, Subtype.ext ?_⟩⟩
    refine Φ.injective ?_
    change Φ (Φ.symm (SemidirectProduct.inl (Φ y).left)) = Φ y
    rw [Φ.apply_symm_apply]
    ext
    · simp
    · rw [SemidirectProduct.right_inl]
      exact ((hΦp _).trans y.2).symm
  exact ⟨Φ, hΦi, hΦp, MulEquiv.ofBijective i hi, fun m => Φ.apply_symm_apply _⟩

/-- **Without boundary groups of finite index the group of the double has a free pair.** -/
theorem exists_freeGroup_double (hseam : D.seam = manifoldBoundary 3 X)
    (hfin : ¬ IBundle.HasFiniteIndexBoundary X) :
    ∃ f : FreeGroup Bool →* FundamentalGroup M (D.base a₀), Injective f := by
  let pt : ZerothHomotopy D.seam → D.seam := Quotient.out
  let γ : ∀ j, Path (pt j : X) (a₀ : X) := fun _ => PathConnectedSpace.somePath _ _
  obtain ⟨-, -, -, E, -⟩ := exists_evenEquiv hC pt γ fun s =>
    ⟨Quotient.mk'' s, Quotient.mk_out (s := pathSetoid D.seam) s,
      fun j hj => (Quotient.out_eq j).symm.trans (Quotient.sound hj)⟩
  obtain ⟨s, u, v, hsu, hsv, huv⟩ :=
    MirrorGroup.exists_three_letters (index_seamGroups_eq_zero hseam hfin pt γ (Quotient.mk'' a₀))
  obtain ⟨f, hf⟩ := MirrorGroup.exists_injective_freeGroup hsu hsv huv
  exact ⟨E.symm.toMonoidHom.comp f, E.symm.injective.comp hf⟩

end

variable [ConnectedSpace X] (hirr : IsIrreducible X)
  (hne : (manifoldBoundary 3 X).Nonempty) (hfin : ¬ IBundle.HasFiniteIndexBoundary X)
  {M : Type} [TopologicalSpace M] [T2Space M] {D : Doubling X M}
  (hseam : D.seam = manifoldBoundary 3 X) {a₀ : D.seam} {C : Canon.TwoSidedCut M}
  (hC : D.IsFlipCut a₀ C) {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}
  (hadm : ClosedFibred.IsAdmissible ε g α β)
  (q : FundamentalGroup M (D.base a₀) ≃* SeifertGroup ε g α β b)
include hirr hne hfin hseam hC hadm q

/-- **A manifold with a Seifert double is a Seifert fibred toral piece**, the fibre fixing all
planes over the boundary. -/
theorem exists_seifertPiece_of_seifertDouble :
    IsToralPiece X ∧ Nonempty (Manifold3.SeifertFibration X) ∧
      ∃ c : FundamentalGroup X (a₀ : X), ¬ IsOfFinOrder c ∧ (Subgroup.zpowers c).Normal ∧
        (∀ w : Canon.Piece (a₀ : X) (manifoldBoundary 3 X), c • w = w) ∧
        q (FundamentalGroup.map (D.copy false) (a₀ : X) c) = PresentedGroup.of none := by
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let pt : ZerothHomotopy D.seam → D.seam := Quotient.out
  let γ : ∀ j, Path (pt j : X) (a₀ : X) := fun _ => PathConnectedSpace.somePath _ _
  have hjoin : ∀ s : D.seam, ∃! j, Joined (pt j) s := fun s =>
    ⟨Quotient.mk'' s, Quotient.mk_out (s := pathSetoid D.seam) s,
      fun j hj => (Quotient.out_eq j).symm.trans (Quotient.sound hj)⟩
  have : Nonempty (ZerothHomotopy D.seam) := ⟨Quotient.mk'' a₀⟩
  obtain ⟨Φ, hΦi, -, E, hE⟩ := exists_evenEquiv hC pt γ hjoin
  have hG : ∀ x : FundamentalGroup X (a₀ : X), x * x = 1 → x = 1 := fun x hx =>
    MirrorGroup.injective_incl (D.seamGroups pt γ) (Φ.injective (by
      rw [hΦi, map_one, map_one, hC.noInvolution (FundamentalGroup.map (D.copy false) _ x)
        (by rw [← map_mul, hx, map_one]), map_one]))
  obtain ⟨c, hc₀, hcn, hcmem, hcq⟩ :=
    MirrorGroup.exists_fibre_mem_of_seifert hG (index_seamGroups_eq_zero hseam hfin pt γ)
      hadm (E.symm.trans q)
  have hcq' : q (FundamentalGroup.map (D.copy false) (a₀ : X) c) = PresentedGroup.of none := by
    rw [← q.apply_symm_apply (PresentedGroup.of none)]
    refine congrArg q (SemidirectProduct.inl_injective ((hΦi c).symm.trans ?_))
    rw [hcq]
    exact hE _
  have hmem : ∀ (z : manifoldBoundary 3 X) (δ : Path (z : X) (a₀ : X)),
      c ∈ peripheralSubgroupB (manifoldBoundary 3 X) z δ := by
    have h : ∀ s : Set X, s = D.seam → ∀ (z : s) (δ : Path (z : X) (a₀ : X)),
        c ∈ peripheralSubgroupB s z δ := by
      rintro s rfl z δ
      obtain ⟨j, hj, -⟩ := hjoin z
      exact mem_peripheralSubgroup_of_normal hcn (hcmem j) hj δ
    exact h _ hseam.symm
  have htor : ∀ x ∈ manifoldBoundary 3 X,
      Nonempty (connectedComponentIn (manifoldBoundary 3 X) x ≃ₜ Circle × Circle) := fun x hx => by
    obtain ⟨τ⟩ := nonempty_homeomorph_torus_of_normal_mem hor hinj hns hc₀ hcn ⟨x, hx⟩
      (PathConnectedSpace.somePath _ _) (hmem _ _)
    exact ⟨((Homeomorph.setCongr (connectedComponentIn_eq_image hx)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans τ⟩
  have hX : IsToralPiece X := ⟨‹_›, ‹_›, hor, hirr, hne, htor, hinj⟩
  have hW := smul_piece_eq_of_forall_mem hmem
  exact ⟨hX, nonempty_seifertFibration_of_normal hX _ c hc₀ hcn hW, c, hc₀, hcn, hW, hcq'⟩

end LowDimensionalTopology.Chambers

end
