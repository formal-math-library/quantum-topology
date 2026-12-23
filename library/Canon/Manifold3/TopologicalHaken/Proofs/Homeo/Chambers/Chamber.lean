/-
The group of a chamber: the stabiliser of the copy of a piece is a mirror group.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.LetterMap
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberKernel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberPaths
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.EdgeStabiliser
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.FlipIso

/-!
# The group of a chamber

A piece off the band of a cut meets the seam in regions.  The mirror group of these regions in the
group of the piece maps into the group of the double extended by the flip: the piece by its copy,
each mirror to the crossing at its region times the flip.  When the piece and the seam are
injective the map is injective, and its image is what fixes the vertex of the copy of the piece.

## Main definitions

* `LowDimensionalTopology.Chambers.chamberMap`: the homomorphism.

## Main results

* `LowDimensionalTopology.Chambers.exists_chamberHom`: the group of a chamber.
-/

noncomputable section

open Set Function Topology MulAction
open scoped unitInterval
open Canon (Piece TwoSidedCut IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open FundamentalGroup (peripheralSubgroupB)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- A class cancels after its reverse. -/
private theorem symm_trans_cancel {Y : Type*} [TopologicalSpace Y] {u v w : Y}
    (p : Quotient u v) (q : Quotient v w) : p.symm.trans (p.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A class cancels before its reverse. -/
private theorem trans_symm_cancel {Y : Type*} [TopologicalSpace Y] {u v w : Y}
    (p : Quotient u v) (q : Quotient u w) : p.trans (p.symm.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}
  {C : TwoSidedCut X} {x : X} (hx : x ∈ cutSet C.collar) (γ : Path (a₀ : X) x) {ι : Type*}
  (a : ι → (Subtype.val ⁻¹' D.seam : Set ↥(piece C x)))
  (δ : ∀ j, Path (a j : ↥(piece C x)) (pieceBase hx))

/-- A chosen point of a region as a point of the seam. -/
abbrev seamPoint (j : ι) : D.seam :=
  ⟨((a j : ↥(piece C x)) : X), (a j).2⟩

/-- The path from a chosen point through the piece to the base point. -/
def seamPath (j : ι) : Path (seamPoint a j : X) (a₀ : X) :=
  ((δ j).map continuous_subtype_val).trans γ.symm

/-- The reversed path goes out along the path to the piece. -/
theorem qmk_seamPath_symm (j : ι) :
    (qmk (seamPath hx γ a δ j)).symm =
      (qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm := by
  rw [seamPath, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Canon.quotient_trans_symm, Canon.quotient_symm_symm]

/-- The homomorphism of a piece carries the group of a region into that of the seam. -/
theorem pieceHom_mem_seamGroups (j : ι) {g : FundamentalGroup ↥(piece C x) (pieceBase hx)}
    (hg : g ∈ peripheralSubgroupB _ (a j) (δ j)) :
    pieceHom hx γ g ∈ D.seamGroups (seamPoint a) (seamPath hx γ a δ) j := by
  obtain ⟨l, rfl⟩ := (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).1 hg
  refine (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2
    ⟨l.map (f := fun z : (Subtype.val ⁻¹' D.seam : Set ↥(piece C x)) =>
      (⟨((z : ↥(piece C x)) : X), z.2⟩ : D.seam)) (by fun_prop),
      congrArg FundamentalGroup.fromPath ?_⟩
  show (qmk γ).trans ((qmk ((((δ j).symm.trans
    ((l.map continuous_subtype_val).trans (δ j)))).map continuous_subtype_val)).trans
      (qmk γ).symm) = _
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, qmk_seamPath_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [seamPath, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rfl

/-- The homomorphism of the mirror group of the regions of a piece into the extended group. -/
def chamberMap :
    MirrorGroup (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) →*
      D.FlipGroup a₀ :=
  (D.flipMap (seamPoint a) (seamPath hx γ a δ)).comp
    (MirrorGroup.lift ((MirrorGroup.incl _).comp (pieceHom hx γ)) (MirrorGroup.mirror _)
      (MirrorGroup.mirror_mul_self _) fun j _ hg =>
        MirrorGroup.commute_mirror _ (pieceHom_mem_seamGroups hx γ a δ j hg))

/-- It is the copy on the piece. -/
theorem chamberMap_incl (g : FundamentalGroup ↥(piece C x) (pieceBase hx)) :
    chamberMap hx γ a δ (MirrorGroup.incl _ g) = SemidirectProduct.inl
      (FundamentalGroup.map (D.copy false) (a₀ : X) (pieceHom hx γ g)) := by
  rw [chamberMap, MonoidHom.comp_apply, MirrorGroup.lift_incl, MonoidHom.comp_apply,
    Doubling.flipMap_incl]

/-- It sends a mirror to the crossing at its region times the flip. -/
theorem chamberMap_mirror (j : ι) :
    chamberMap hx γ a δ (MirrorGroup.mirror _ j) = SemidirectProduct.inl (D.crossing a₀
      (a := seamPoint a j) (((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm).map
        (D.copy false))) * D.flipElem a₀ := by
  rw [chamberMap, MonoidHom.comp_apply, MirrorGroup.lift_mirror, Doubling.flipMap_mirror,
    Doubling.reflectionElem, qmk_seamPath_symm]

/-- It keeps the parity. -/
theorem rightHom_comp_chamberMap :
    SemidirectProduct.rightHom.comp (chamberMap hx γ a δ) = MirrorGroup.parity _ := by
  refine MirrorGroup.hom_ext (MonoidHom.ext fun g => ?_) fun j => ?_
  · simp [chamberMap, MonoidHom.comp_apply]
  · rw [chamberMap, MonoidHom.comp_apply, MonoidHom.comp_apply, MirrorGroup.lift_mirror,
      D.rightHom_flipMap, MirrorGroup.parity_mirror, MirrorGroup.parity_mirror]

variable [T2Space X] [T2Space M] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace D.seam]
  (hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam)
  {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀)

omit [T2Space X] [T2Space M] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace D.seam] hCs in
include hC₀ in
/-- Small loops of the space doubled are null, as it is a retract of the double. -/
theorem smallLoops_of_isFlipCut (y : X) : ∃ N ∈ 𝓝 y, ∀ (b : X) (l : Path b b), range l ⊆ N →
    l.Homotopic (Path.refl b) := by
  obtain ⟨N, hN, hl⟩ := hC₀.smallLoops (D.copy false y)
  refine ⟨D.copy false ⁻¹' N, (D.copy false).continuous.continuousAt.preimage_mem_nhds hN,
    fun b l hl' => ?_⟩
  have h := (hl _ (l.map (D.copy false).continuous)
    (range_subset_iff.2 fun t => hl' (mem_range_self t))).map D.fold
  have e : ∀ p : Path b b, ((p.map (D.copy false).continuous).map D.fold.continuous).cast
      (D.fold_copy false b).symm (D.fold_copy false b).symm = p := fun p =>
    Path.ext (funext fun t => D.fold_copy false (p t))
  have h' := congrArg
    (fun q => q.cast (D.fold_copy false b).symm (D.fold_copy false b).symm)
    (Path.Homotopic.Quotient.eq.2 h)
  simp only [← Path.Homotopic.Quotient.mk_cast] at h'
  rw [← e l, ← e (Path.refl b)]
  exact Path.Homotopic.Quotient.eq.1 h'

include hCs hC₀

/-- **Injectivity.**  Regions and cosets are kept apart in the group of the whole space, so the
map is injective. -/
theorem injective_chamberMap (hbd : IsPi1Injective D.seam) (hQ : IsPi1Injective (piece C x))
    (hedge : ∀ (u v : D.seam) (d : Path u v) (w : Path (u : X) v), (∀ t, w t ∈ C.surface) →
      (d.map continuous_subtype_val).Homotopic w →
        ∃ r : Path u v, (∀ t, (r t : X) ∈ C.surface) ∧
          (r.map continuous_subtype_val).Homotopic w)
    (ha : ∀ s, ∃! j, Joined (a j) s) : Injective (chamberMap hx γ a δ) := by
  classical
  have hA : IsClosed D.seam := by
    rw [show D.seam = {z | D.copy false z = D.copy true z} from
      Set.ext fun z => (D.copy_eq_iff z).symm]
    exact isClosed_eq (D.copy false).continuous (D.copy true).continuous
  let b : ZerothHomotopy D.seam → D.seam := _root_.Quotient.out
  let η : ∀ i, Path (b i : X) (a₀ : X) := fun i => PathConnectedSpace.somePath _ _
  have hb : ∀ s : D.seam, ∃! i, Joined (b i) s := fun s =>
    ⟨_root_.Quotient.mk _ s, @_root_.Quotient.mk_out _ (pathSetoid D.seam) s, fun i hi =>
      (_root_.Quotient.out_eq i).symm.trans (_root_.Quotient.sound hi)⟩
  obtain ⟨Θ, hΘi, hΘm, -⟩ := hC₀.exists_mulEquiv_flipGroup b η hb
  have hΘ : ∀ y, Θ y = D.flipMap b η y := DFunLike.congr_fun
    (MirrorGroup.hom_ext (f := Θ.toMonoidHom) (g := D.flipMap b η)
      (MonoidHom.ext fun g => (hΘi g).trans (D.flipMap_incl b η g).symm)
      fun j => (hΘm j).trans (D.flipMap_mirror b η j).symm)
  have hφ : Injective (pieceHom hx γ) := fun g g' h =>
    hQ (pieceBase hx) ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective h)
  let K : ∀ (j : ι) (i), Path (b i) (seamPoint a j) → FundamentalGroup X (a₀ : X) := fun j i d =>
    FundamentalGroup.fromPath ((qmk (seamPath hx γ a δ j)).symm.trans
      ((qmk (d.map continuous_subtype_val)).symm.trans (qmk (η i))))
  let idx : ι → ZerothHomotopy D.seam := fun j => (hb (seamPoint a j)).exists.choose
  let d : ∀ j, Path (b (idx j)) (seamPoint a j) := fun j =>
    (hb (seamPoint a j)).exists.choose_spec.somePath
  let t : ι → MirrorGroup.Letter (D.seamGroups b η) := fun j =>
    ⟨idx j, (((K j _ (d j))⁻¹ : FundamentalGroup X (a₀ : X)) : _ ⧸ _)⟩
  have hm : ∀ j, D.flipMap b η (MirrorGroup.reflection _ (t j)) =
      chamberMap hx γ a δ (MirrorGroup.mirror _ j) := fun j => by
    have h := Doubling.inl_crossing_mul_flipElem b η (K j _ (d j)).toPath (idx j) (d j)
    rw [MirrorGroup.reflection_mk, ← map_inv (MirrorGroup.incl _), inv_inv,
      chamberMap_mirror]
    refine h.symm.trans ?_
    rw [← qmk_seamPath_symm hx γ a δ j]
    congr 3
    show (Path.Homotopic.Quotient.trans _ _).map (D.copy false) = _
    congr 1
    simp [K, Path.Homotopic.Quotient.trans_assoc, trans_symm_cancel]
  let Ψ := Θ.symm.toMonoidHom.comp (chamberMap hx γ a δ)
  suffices Injective Ψ from fun u v h => this (congrArg Θ.symm h)
  have hincl : ∀ g, Ψ (MirrorGroup.incl _ g) = MirrorGroup.incl _ (pieceHom hx γ g) := fun g =>
    Θ.symm_apply_eq.2 ((chamberMap_incl hx γ a δ g).trans (hΘi _).symm)
  have hmirror : ∀ j, Ψ (MirrorGroup.mirror _ j) = MirrorGroup.reflection _ (t j) := fun j =>
    Θ.symm_apply_eq.2 ((hm j).symm.trans (hΘ _).symm)
  refine MirrorGroup.injective_of_injective_reflection Ψ _ hφ hincl
    (fun j => ⟨t j, hmirror j⟩) ?_
  have hval : ∀ (j : ι) (g : FundamentalGroup ↥(piece C x) (pieceBase hx)),
      Ψ (MirrorGroup.reflection _ ⟨j, QuotientGroup.mk g⟩) =
      MirrorGroup.reflection _ (MirrorGroup.smulLetter (pieceHom hx γ g) (t j)) := fun j g => by
    rw [MirrorGroup.reflection_mk, map_mul, map_mul, map_inv, hincl, hmirror,
      MirrorGroup.incl_mul_reflection, mul_inv_cancel_right]
  have hrefl : ∀ s s', MirrorGroup.reflection (D.seamGroups b η) s =
      MirrorGroup.reflection _ s' → s = s' := fun s s' h => by
    have h' := congrArg MirrorGroup.word h
    rw [← mul_one (MirrorGroup.reflection _ s), ← mul_one (MirrorGroup.reflection _ s'),
      MirrorGroup.word_reflection_mul, MirrorGroup.word_reflection_mul,
      ← map_one (MirrorGroup.incl _), MirrorGroup.word_incl] at h'
    simpa [MirrorGroup.toggle] using h'
  have key : ∀ (j l : ι) (g g' : FundamentalGroup ↥(piece C x) (pieceBase hx)) (i i')
      (e : Path (b i) (seamPoint a j)) (e' : Path (b i') (seamPoint a l)),
      (⟨i, ((pieceHom hx γ g * (K j i e)⁻¹ : FundamentalGroup X (a₀ : X)) : _ ⧸ _)⟩ :
        MirrorGroup.Letter (D.seamGroups b η)) =
          ⟨i', ((pieceHom hx γ g' * (K l i' e')⁻¹ : FundamentalGroup X (a₀ : X)) : _ ⧸ _)⟩ →
      (⟨j, (g : _ ⧸ _)⟩ : MirrorGroup.Letter
        (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j))) =
        ⟨l, (g' : _ ⧸ _)⟩ := by
    intro j l g g' i i' e e' h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    have hmem := QuotientGroup.eq.1 (eq_of_heq h)
    rw [show (pieceHom hx γ g * (K j i e)⁻¹)⁻¹ * (pieceHom hx γ g' * (K l i e')⁻¹) =
      K j i e * pieceHom hx γ (g⁻¹ * g') * (K l i e')⁻¹ by rw [map_mul, map_inv]; group] at hmem
    obtain ⟨L, hL⟩ := (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).1 hmem
    obtain ⟨c, hc⟩ := Path.Homotopic.Quotient.mk_surjective (g⁻¹ * g').toPath
    have hL' : (qmk ((δ l).map continuous_subtype_val)).trans
        ((qmk (c.map continuous_subtype_val)).trans
          (qmk ((δ j).map continuous_subtype_val)).symm) =
        qmk ((e'.symm.trans (L.trans e)).map continuous_subtype_val) := by
      have h2 : ((qmk (seamPath hx γ a δ l)).symm.trans
            ((qmk (e'.map continuous_subtype_val)).symm.trans (qmk (η i)))).symm.trans
          (((qmk γ).trans ((qmk (c.map continuous_subtype_val)).trans (qmk γ).symm)).trans
            ((qmk (seamPath hx γ a δ j)).symm.trans
              ((qmk (e.map continuous_subtype_val)).symm.trans (qmk (η i))))) =
          qmk ((η i).symm.trans ((L.map continuous_subtype_val).trans (η i))) := by
        rw [← show (pieceHom hx γ (g⁻¹ * g')).toPath =
          (qmk γ).trans ((qmk (c.map continuous_subtype_val)).trans (qmk γ).symm) by
            rw [toPath_pieceHom, ← hc]; rfl]
        exact congrArg FundamentalGroup.toPath hL
      simp only [seamPath, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Canon.quotient_trans_symm, Canon.quotient_symm_symm,
        Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel] at h2
      have h3 := congrArg (fun q => (qmk (e'.map continuous_subtype_val)).symm.trans (q.trans
        ((qmk (η i)).symm.trans (qmk (e.map continuous_subtype_val)))))
        (trans_left_cancel _ h2)
      simp only [Path.Homotopic.Quotient.trans_assoc, trans_symm_cancel, symm_trans_cancel,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl] at h3
      simpa [Path.map_trans, ← Path.map_symm] using h3
    obtain ⟨r, hr, hrh⟩ := exists_region_path C hCs
      (smallLoops_of_isFlipCut hC₀) hA hbd hQ hedge (p := (a l : ↥(piece C x)))
      (q := (a j : ↥(piece C x))) (a l).2 (a j).2 ((δ l).trans (c.trans (δ j).symm))
      (e'.symm.trans (L.trans e)) (Path.Homotopic.Quotient.eq.1 (by
        rw [← hL']
        simp [Path.map_trans, ← Path.map_symm]))
    let r' : Path (a l) (a j) := ⟨⟨fun t => ⟨r t, hr t⟩, by fun_prop⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
    obtain rfl : l = j := (ha (a j)).unique ⟨r'⟩ (Joined.refl _)
    congr 1
    refine QuotientGroup.eq.2
      ((FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2 ⟨r', ?_⟩)
    refine congrArg FundamentalGroup.fromPath (?_ : (g⁻¹ * g').toPath = _)
    rw [show (δ l).symm.trans ((r'.map continuous_subtype_val).trans (δ l)) =
      (δ l).symm.trans (r.trans (δ l)) from rfl, ← hc]
    simp [Path.Homotopic.Quotient.eq.2 hrh, Path.Homotopic.Quotient.trans_assoc,
      symm_trans_cancel]
  rintro ⟨j, q⟩ ⟨l, q'⟩ hs
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction q' using QuotientGroup.induction_on with | H g' => ?_
  have h := hrefl _ _ ((hval j g).symm.trans (hs.trans (hval l g')))
  exact key j l g g' _ _ (d j) (d l) h

variable {W : Type} [MulAction (D.FlipGroup a₀) W]
  {f : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ → W}

omit [PathConnectedSpace X] [LocallyPathConnectedSpace D.seam] in
/-- **The image fixes the copy and contains all that fixes it.** -/
theorem range_chamberMap
    (hfs : ∀ (g : FundamentalGroup M (D.base a₀)) P,
      f (g • P) = (SemidirectProduct.inl g : D.FlipGroup a₀) • f P)
    (hff : ∀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ),
      f (D.flipPiece a₀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) = D.flipElem a₀ • f P)
    (hf : Injective f) (ha : ∀ s, ∃ j, Joined (a j) s) :
    (chamberMap hx γ a δ).range = stabilizer (D.FlipGroup a₀)
      (f (D.copyPiece a₀ (Piece.of (cutSet_subset_compl C hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ))) := by
  set hxS := cutSet_subset_compl C hx
  set P : Piece (a₀ : X) C.surfaceᶜ := Piece.of hxS (qmk γ) with hP
  have hcs : ∀ (k : FundamentalGroup X (a₀ : X)) (R : Piece (a₀ : X) C.surfaceᶜ),
      D.copyPiece a₀ (k • R) =
        FundamentalGroup.map (D.copy false) (a₀ : X) k • D.copyPiece a₀ R := fun k R => by
    obtain ⟨y, hy, p, rfl⟩ := R.exists_of
    rw [Piece.smul_of, D.copyPiece_of, D.copyPiece_of, Piece.smul_of, ← map_inv,
      Canon.quotient_map_trans]
    rfl
  refine le_antisymm ?_ fun s hs => ?_
  · rintro _ ⟨m, rfl⟩
    rw [mem_stabilizer_iff]
    induction m using MirrorGroup.induction_left with
    | one => rw [map_one, one_smul]
    | incl_mul g m ih =>
      rw [map_mul, mul_smul, ih, chamberMap_incl, ← hfs]
      refine congrArg f ((hcs _ _).symm.trans (congrArg _ ?_))
      exact mem_stabilizer_iff.1 ((range_pieceHom hx γ) ▸ ⟨g, rfl⟩)
    | mirror_mul j m ih =>
      rw [map_mul, mul_smul, ih, chamberMap_mirror, mul_smul, ← hff, ← hfs]
      refine congrArg f ?_
      have hj : (seamPoint a j : X) ∈ C.surfaceᶜ :=
        cutSet_subset_compl C (connectedComponentIn_subset _ _ (a j : ↥(piece C x)).2)
      have e : Piece.of hj ((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm) = P := by
        rw [← Path.Homotopic.Quotient.mk_symm]
        exact Piece.of_trans hxS hj _ _ fun t =>
          cutSet_subset_compl C (connectedComponentIn_subset _ _ (δ j (unitInterval.symm t)).2)
      rw [← e]
      exact D.flipPiece_copy_seam a₀ (seamPoint a j) hj _
  set U := connectedComponentIn C.surfaceᶜ x
  have hS : IsOpen C.surfaceᶜ := C.isCompact.isClosed.isOpen_compl
  have hUo : IsOpen U := hS.connectedComponentIn
  have hUc : IsPathConnected U := hUo.isConnected_iff_isPathConnected.1
    (isConnected_connectedComponentIn_iff.2 hxS)
  have hUS : U ⊆ C.surfaceᶜ := connectedComponentIn_subset _ _
  have hxU : x ∈ U := mem_connectedComponentIn hxS
  have hA := stabiliser_copyPiece_le hC₀.smallLoops hUo hUc hxU (qmk γ) (chamberMap hx γ a δ).range
    (fun k hk => by
      have hk' : k • P = P := by
        rw [Piece.smul_of, Piece.of_eq_of_iff] at hk
        obtain ⟨l, hl, he⟩ := hk
        rw [Piece.smul_of, Piece.of_eq_of_iff]
        exact ⟨l, fun t => hUS (hl t), he⟩
      obtain ⟨g, rfl⟩ : k ∈ (pieceHom hx γ).range :=
        (range_pieceHom hx γ).symm ▸ mem_stabilizer_iff.2 hk'
      exact ⟨_, chamberMap_incl hx γ a δ g⟩)
    (fun c p hp => by
      obtain ⟨z, p', e, hp', he, hh⟩ := exists_pushed_end C hCs hx c.2 p fun t => hUS (hp t)
      have hz : z ∈ D.seam := by simpa using he 0
      have hpQ := mem_piece_of_path (mem_connectedComponentIn hx) p' hp'
      let zQ : (Subtype.val ⁻¹' D.seam : Set ↥(piece C x)) :=
        ⟨⟨z, by simpa using hpQ 1⟩, hz⟩
      obtain ⟨j, ⟨d⟩⟩ := ha zQ
      let pQ : Path (pieceBase hx) (zQ : ↥(piece C x)) :=
        ⟨⟨fun t => ⟨p' t, hpQ t⟩, by fun_prop⟩, Subtype.ext p'.source, Subtype.ext p'.target⟩
      let g : FundamentalGroup ↥(piece C x) (pieceBase hx) := FundamentalGroup.fromPath
        (qmk (pQ.trans ((d.map continuous_subtype_val).symm.trans (δ j))))
      let dS : Path (seamPoint a j) ⟨z, hz⟩ := d.map
        (f := fun w : (Subtype.val ⁻¹' D.seam : Set ↥(piece C x)) =>
          (⟨((w : ↥(piece C x)) : X), w.2⟩ : D.seam)) (by fun_prop)
      let eS : Path (⟨z, hz⟩ : D.seam) c :=
        ⟨⟨fun t => ⟨e t, he t⟩, by fun_prop⟩, Subtype.ext e.source, Subtype.ext e.target⟩
      refine ⟨MirrorGroup.incl _ g⁻¹ * MirrorGroup.mirror _ j * MirrorGroup.incl _ g, ?_⟩
      have h := Doubling.inl_crossing_mul_flipElem (seamPoint a) (seamPath hx γ a δ)
        (pieceHom hx γ g).toPath j (e := ⟨z, hz⟩) dS
      simp only [chamberMap, map_mul, map_inv, MonoidHom.comp_apply, MirrorGroup.lift_incl,
        MirrorGroup.lift_mirror] at h ⊢
      refine h.symm.trans ?_
      rw [show qmk p = (qmk p').trans (qmk (eS.map continuous_subtype_val)) by
        rw [← Path.Homotopic.Quotient.mk_trans]
        exact Path.Homotopic.Quotient.eq.2 hh,
        show D.crossing a₀ (a := c) (((qmk γ).trans ((qmk p').trans
            (qmk (eS.map continuous_subtype_val)))).map (D.copy false)) =
          D.crossing a₀ (a := ⟨z, hz⟩) (((qmk γ).trans (qmk p')).map (D.copy false)) by
        rw [← Path.Homotopic.Quotient.trans_assoc]
        exact D.crossing_map_seam _ eS]
      congr 4
      rw [show (pieceHom hx γ g).toPath = (qmk γ).trans ((qmk ((pQ.trans
          ((d.map continuous_subtype_val).symm.trans (δ j))).map continuous_subtype_val)).trans
            (qmk γ).symm) from rfl, qmk_seamPath_symm,
        show dS.map continuous_subtype_val =
          (d.map continuous_subtype_val).map continuous_subtype_val from Path.ext rfl,
        show p' = pQ.map continuous_subtype_val from Path.ext rfl]
      simp [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.trans_assoc,
        trans_symm_cancel, symm_trans_cancel])
  have hlift : ∀ {y y' : M} (hy : y ∈ D.fold ⁻¹' U) (hy' : y' ∈ D.fold ⁻¹' U)
      (p : Quotient (D.base a₀) y) (p' : Quotient (D.base a₀) y'),
      (Piece.of (show y ∈ D.fold ⁻¹' C.surfaceᶜ from hUS hy) p =
          Piece.of (show y' ∈ D.fold ⁻¹' C.surfaceᶜ from hUS hy') p') →
        Piece.of hy p = Piece.of hy' p' := fun {y y'} hy hy' p p' h => by
    obtain ⟨l, hl, he⟩ := Piece.of_eq_of_iff.1 h
    refine Piece.of_eq_of_iff.2 ⟨l, fun t => ?_, he⟩
    show D.fold (l t) ∈ connectedComponentIn C.surfaceᶜ x
    rw [connectedComponentIn_eq (show D.fold y ∈ connectedComponentIn C.surfaceᶜ x from hy)]
    exact (isPreconnected_range (D.fold.continuous.comp l.continuous)
      ).subset_connectedComponentIn ⟨0, congrArg D.fold l.source⟩ (range_subset_iff.2 hl)
        ⟨t, rfl⟩
  rw [mem_stabilizer_iff] at hs
  rcases exists_eq_inl s with ⟨-, g, rfl⟩ | ⟨g, rfl⟩
  · refine (hA g).1 ?_
    rw [← hfs] at hs
    have hs' := hf hs
    rw [hP, D.copyPiece_of, Piece.smul_of] at hs'
    rw [D.copyPiece_of, Piece.smul_of]
    exact hlift _ _ _ _ hs'
  · refine (hA g).2 ?_
    rw [mul_smul, ← hff, ← hfs] at hs
    have hs' := hf hs
    rw [hP, D.copyPiece_of, D.flipPiece_of, Piece.smul_of] at hs'
    rw [D.copyPiece_of, D.flipPiece_of, Piece.smul_of]
    exact hlift _ _ _ _ hs'

/-- **The group of a chamber.**  The mirror group of the regions of a piece, in the group of the
piece, is what fixes the vertex of the copy of the piece in the extended group. -/
theorem exists_chamberHom
    (hfs : ∀ (g : FundamentalGroup M (D.base a₀)) P,
      f (g • P) = (SemidirectProduct.inl g : D.FlipGroup a₀) • f P)
    (hff : ∀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ),
      f (D.flipPiece a₀ P : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) = D.flipElem a₀ • f P)
    (hf : Injective f) (hbd : IsPi1Injective D.seam) (hQ : IsPi1Injective (piece C x))
    (hedge : ∀ (u v : D.seam) (d : Path u v) (w : Path (u : X) v), (∀ t, w t ∈ C.surface) →
      (d.map continuous_subtype_val).Homotopic w →
        ∃ r : Path u v, (∀ t, (r t : X) ∈ C.surface) ∧
          (r.map continuous_subtype_val).Homotopic w)
    (ha : ∀ s, ∃! j, Joined (a j) s) :
    ∃ Φ : MirrorGroup (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) →*
        D.FlipGroup a₀,
      Injective Φ ∧
      Φ.range = stabilizer (D.FlipGroup a₀)
        (f (D.copyPiece a₀ (Piece.of (cutSet_subset_compl C hx) (qmk γ)) :
          Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ))) ∧
      (∀ g, Φ (MirrorGroup.incl _ g) = SemidirectProduct.inl
        (FundamentalGroup.map (D.copy false) (a₀ : X) (pieceHom hx γ g))) ∧
      (∀ j, Φ (MirrorGroup.mirror _ j) = SemidirectProduct.inl (D.crossing a₀
        (a := seamPoint a j) (((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm).map
          (D.copy false))) * D.flipElem a₀) ∧
      SemidirectProduct.rightHom.comp Φ = MirrorGroup.parity _ :=
  ⟨chamberMap hx γ a δ, injective_chamberMap hx γ a δ hCs hC₀ hbd hQ hedge ha,
    range_chamberMap hx γ a δ hCs hC₀ hfs hff hf (fun s => (ha s).exists),
    chamberMap_incl hx γ a δ, chamberMap_mirror hx γ a δ, rightHom_comp_chamberMap hx γ a δ⟩

end LowDimensionalTopology.Chambers

end
