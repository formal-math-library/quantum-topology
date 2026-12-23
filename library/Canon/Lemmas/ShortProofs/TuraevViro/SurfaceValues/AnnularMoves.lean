/-
The moves of cell decompositions away from the discs, forwards and backwards.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnularMap
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CutAnnulus
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.MergedNets
import Canon.Lemmas.StringNet.EdgeErasureLift

/-!
# Moves away from the discs

Natural identifications of fixed coloured graphs go backwards.  So an edge between ordinary
2-cells may be inserted or erased and a vertex of valency two off the first sides of the discs
may be erased, and the first sides of the discs are carried along.  These moves bring the
property that the values are those of two loops joined by an edge from one decomposition to
another.

## Main definitions

* `ShortProofs.TuraevViroExtended.HasTreeSphereNets`: the property.

## Main results

* `ShortProofs.TuraevViroExtended.NaturallyEquivalentNets.symm`: the inverse identification.
* `ShortProofs.TuraevViroExtended.HasTreeSphereNets.of_eraseEdge`, `of_insertEdge`,
  `of_eraseVertex`: the three moves.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'}

/-- For all orientations the fixed coloured graphs are naturally those of two loops joined by an
edge, the loops around the 2-cells `fb` and `fa`. -/
def HasTreeSphereNets (M : CombinatorialMapB D V E F) (base : F → D) (fa fb : F) : Prop :=
  ∀ o : Orientation M, ∃ (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂)
    (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (o₂ : Orientation M₂) (base₂ : F₂ → D₂) (φ : F₂ → F)
    (g : F₂), φ g ≠ fa ∧ φ g ≠ fb ∧
      φ (M₂.face (M₂.flip ((M₂.rot⁻¹ * M₂.flip) (base₂ g)))) = fb ∧
      φ (M₂.face (M₂.flip ((M₂.rot⁻¹ * M₂.flip) (M₂.flip (base₂ g))))) = fa ∧
      (∀ Y : F → Option (Center C), (∀ f, Y f = none ↔ f ≠ fa ∧ f ≠ fb) →
        IsTreeSphere M₂ base₂ (fun f => Y (φ f)) g (.spike (.leaf .nil) (.leaf .nil))) ∧
      NaturallyEquivalentNets k C M o base M₂ o₂ base₂ φ {f | f ≠ fa ∧ f ≠ fb}

variable {k C} {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [IsAlgClosed k] [IsSpherical C] in
/-- The passage along an identity of the 2-cells commutes with morphisms of boundary values. -/
theorem castNets_extendedPrecomp {σ : F → F} (hσ : σ = id) {Y₁ Y₂ : F → Option (Center C)}
    (e₁ : Y₁ = fun f => Y₁ (σ f)) (e₂ : Y₂ = fun f => Y₂ (σ f))
    {g : ∀ f, discSource (Y₂ f) ⟶ discSource (Y₁ f)} (hg : ∀ f, IsDiscHom (Y₂ f) (Y₁ f) (g f))
    (x : fixedNets k M o base Y₁) :
    (castNets e₂ ⟨extendedPrecomp g x.1, extendedPrecomp_mem_fixedNets k hg x.2⟩).1 =
      extendedPrecomp (fun f => g (σ f)) (castNets e₁ x).1 := by
  subst hσ
  rfl

omit [IsAlgClosed k] [IsSpherical C] in
/-- Natural identifications can be inverted along a section of the map of 2-cells. -/
theorem NaturallyEquivalentNets.symm {φ : F' → F} {S : Set F}
    (h : NaturallyEquivalentNets k C M o base M' o' base' φ S) {ψ : F → F'} {S' : Set F'}
    (hS : ψ ⁻¹' S' = S) (hψ : ∀ f', ψ (φ f') = f') :
    NaturallyEquivalentNets k C M' o' base' M o base ψ S' := by
  obtain ⟨T, hT⟩ := h
  have hid : ψ ∘ φ = id := funext hψ
  have hY : ∀ Y : F' → Option (Center C), (∀ f', Y f' = none ↔ f' ∈ S') →
      ∀ f, Y (ψ f) = none ↔ f ∈ S := fun Y hY f => by rw [← hS]; exact hY (ψ f)
  have hc : ∀ Y : F' → Option (Center C), Y = fun f' => Y ((ψ ∘ φ) f') := fun Y =>
    funext fun f' => by rw [Function.comp_apply, hψ]
  refine ⟨fun Y h' => (castNets (hc Y)).trans (T (fun f => Y (ψ f)) (hY Y h')).symm,
    fun Y₁ Y₂ h₁ h₂ g hg hS' x => ?_⟩
  set y := (T (fun f => Y₁ (ψ f)) (hY Y₁ h₁)).symm (castNets (hc Y₁) x) with hy
  let y₂ : fixedNets k M o base fun f => Y₂ (ψ f) :=
    ⟨extendedPrecomp (fun f => g (ψ f)) y.1,
      extendedPrecomp_mem_fixedNets k (fun f => hg (ψ f)) y.2⟩
  have key : T (fun f => Y₂ (ψ f)) (hY Y₂ h₂) y₂ = castNets (hc Y₂)
      ⟨extendedPrecomp g x.1, extendedPrecomp_mem_fixedNets k hg x.2⟩ := by
    refine Subtype.ext ((hT _ _ (hY Y₁ h₁) (hY Y₂ h₂) _ (fun f => hg (ψ f))
      (fun f => hS' (ψ f)) y).trans ?_)
    rw [castNets_extendedPrecomp hid (hc Y₁) (hc Y₂) hg x, hy, LinearEquiv.apply_symm_apply]
    rfl
  show ((T (fun f => Y₂ (ψ f)) (hY Y₂ h₂)).symm (castNets (hc Y₂)
    ⟨extendedPrecomp g x.1, extendedPrecomp_mem_fixedNets k hg x.2⟩)).1 = _
  rw [← key, LinearEquiv.symm_apply_apply]
  rfl

variable {fa fb : F}

omit [IsAlgClosed k] [IsSpherical C] in
/-- The property is carried back along natural identifications. -/
theorem HasTreeSphereNets.of_equiv {ga gb : F'} {ψ : F' → F}
    (hN : ∀ o : Orientation M, ∃ o' : Orientation M',
      NaturallyEquivalentNets k C M o base M' o' base' ψ {f | f ≠ fa ∧ f ≠ fb})
    (ha : ∀ g, ψ g = fa ↔ g = ga) (hb : ∀ g, ψ g = fb ↔ g = gb)
    (h : HasTreeSphereNets k C M' base' ga gb) : HasTreeSphereNets k C M base fa fb := by
  intro o
  obtain ⟨o', hN⟩ := hN o
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, φ, g, hga, hgb, hlb, hla, hT, hN'⟩ := h o'
  have hS : ψ ⁻¹' {f | f ≠ fa ∧ f ≠ fb} = {f' | f' ≠ ga ∧ f' ≠ gb} := by
    ext f'
    simp [ha, hb]
  refine ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, o₂, base₂, ψ ∘ φ, g, fun e => hga ((ha _).1 e),
    fun e => hgb ((hb _).1 e), (hb _).2 hlb, (ha _).2 hla, fun Y hY => ?_, ?_⟩
  · exact hT (fun f' => Y (ψ f')) fun f' => by
      rw [hY]
      simp [ha, hb]
  · exact hN.trans (hS ▸ hN')

omit [IsAlgClosed k] [IsSpherical C] in
/-- The property does not depend on the first sides of the ordinary 2-cells. -/
theorem HasTreeSphereNets.of_rebase {base₁ : F → D} (hbase : ∀ f, M.face (base f) = f)
    (hbase₁ : ∀ f, M.face (base₁ f) = f) (ha : base fa = base₁ fa) (hb : base fb = base₁ fb)
    (h : HasTreeSphereNets k C M base₁ fa fb) : HasTreeSphereNets k C M base fa fb :=
  h.of_equiv (ψ := id) (fun o => ⟨o, naturallyEquivalentNets_rebase _
    (fun f => (hbase f).trans (hbase₁ f).symm) fun f hf => by
      by_cases e : f = fa
      · rw [e, ha]
      · rw [show f = fb from by_contra fun e' => hf ⟨e, e'⟩, hb]⟩)
    (fun _ => Iff.rfl) fun _ => Iff.rfl

variable {ι : D' → D} {d : D}

omit [IsAlgClosed k] [IsSpherical C] in
/-- The identifications for an edge between ordinary 2-cells, with the first sides that match. -/
theorem naturallyEquivalentNets_splitMerged (he : M.IsEdgeErasure M' ι d)
    (hbase' : ∀ f, M'.face (base' f) = f) (o : Orientation M) {S : Set F} (h₁ : M.face d ∈ S)
    (h₂ : M.face (M.flip d) ∈ S) :
    NaturallyEquivalentNets k C M o (splitFirstSide he base') M' (restrictOrientation he o)
      base' (Function.surjInv he.faceMap_surjective) S := by
  set ψ := Function.surjInv he.faceMap_surjective
  have hψ : ∀ f', he.faceMap (ψ f') = f' := Function.surjInv_eq he.faceMap_surjective
  refine (naturallyEquivalentNets_eraseEdge (eraseCompatible_split_merged he hbase' o) h₁ h₂
    hψ).trans (naturallyEquivalentNets_rebase (k := k) (C := C) (base₁ := base') _
      (fun f' => (face_mergedFirstSide he hbase' f').trans (hbase' f').symm) fun f' hf' => ?_)
  rw [mergedFirstSide, if_neg]
  rintro rfl
  rcases (he.faceMap_eq_iff _ _).1 (hψ (he.faceMap (M.face d))) with e | ⟨e | e, -⟩ <;>
    exact hf' (show ψ _ ∈ S by rw [e]; assumption)

/-- A 2-cell off an erased edge is the only one over its image. -/
theorem faceMap_eq_iff_of_ne (he : M.IsEdgeErasure M' ι d) {f : F} (h₁ : f ≠ M.face d)
    (h₂ : f ≠ M.face (M.flip d)) (g : F) : he.faceMap g = he.faceMap f ↔ g = f :=
  ⟨fun e => ((he.faceMap_eq_iff _ _).1 e).resolve_right fun k => k.2.elim h₁ h₂,
    fun e => e ▸ rfl⟩

/-- The first side of a 2-cell off the erased edge is that of its image. -/
theorem splitFirstSide_of_ne (he : M.IsEdgeErasure M' ι d) {f : F} (h₁ : f ≠ M.face d)
    (h₂ : f ≠ M.face (M.flip d)) : splitFirstSide he base' f = ι (base' (he.faceMap f)) := by
  rw [splitFirstSide, if_neg h₁, if_neg h₂]

omit [IsAlgClosed k] [IsSpherical C] in
/-- **An edge between ordinary 2-cells may be erased.** -/
theorem HasTreeSphereNets.of_eraseEdge (he : M.IsEdgeErasure M' ι d)
    (hd : M.face d ≠ fa ∧ M.face d ≠ fb) (hd' : M.face (M.flip d) ≠ fa ∧ M.face (M.flip d) ≠ fb)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)
    (ha : ι (base' (he.faceMap fa)) = base fa) (hb : ι (base' (he.faceMap fb)) = base fb)
    (h : HasTreeSphereNets k C M' base' (he.faceMap fa) (he.faceMap fb)) :
    HasTreeSphereNets k C M base fa fb := by
  refine HasTreeSphereNets.of_rebase hbase (face_splitFirstSide he hbase')
    ((splitFirstSide_of_ne he hd.1.symm hd'.1.symm).trans ha).symm
    ((splitFirstSide_of_ne he hd.2.symm hd'.2.symm).trans hb).symm
    (h.of_equiv (fun o => ⟨_, naturallyEquivalentNets_splitMerged he hbase' o hd hd'⟩)
      (fun g => ?_) fun g => ?_)
  · have hψ := Function.surjInv_eq he.faceMap_surjective g
    exact ⟨fun e => by rw [← hψ, e],
      fun e => (faceMap_eq_iff_of_ne he hd.1.symm hd'.1.symm _).1 (hψ.trans e)⟩
  · have hψ := Function.surjInv_eq he.faceMap_surjective g
    exact ⟨fun e => by rw [← hψ, e],
      fun e => (faceMap_eq_iff_of_ne he hd.2.symm hd'.2.symm _).1 (hψ.trans e)⟩

omit [IsAlgClosed k] [IsSpherical C] in
/-- **An edge may be inserted across an ordinary 2-cell.** -/
theorem HasTreeSphereNets.of_insertEdge {ga gb : F'} (he : M.IsEdgeErasure M' ι d)
    (ha : he.faceMap fa = ga) (hb : he.faceMap fb = gb)
    (hd : he.faceMap (M.face d) ≠ ga ∧ he.faceMap (M.face d) ≠ gb)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)
    (hba : base fa = ι (base' ga)) (hbb : base fb = ι (base' gb))
    (h : HasTreeSphereNets k C M base fa fb) : HasTreeSphereNets k C M' base' ga gb := by
  subst ha hb
  have hd' : he.faceMap (M.face (M.flip d)) = he.faceMap (M.face d) :=
    (he.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
  have n₁ : fa ≠ M.face d := fun e => hd.1 (by rw [e])
  have n₂ : fa ≠ M.face (M.flip d) := fun e => hd.1 (by rw [e, hd'])
  have m₁ : fb ≠ M.face d := fun e => hd.2 (by rw [e])
  have m₂ : fb ≠ M.face (M.flip d) := fun e => hd.2 (by rw [e, hd'])
  have hA := faceMap_eq_iff_of_ne he n₁ n₂
  have hB := faceMap_eq_iff_of_ne he m₁ m₂
  refine ((h.of_rebase (face_splitFirstSide he hbase') hbase
    ((splitFirstSide_of_ne he n₁ n₂).trans hba.symm)
    ((splitFirstSide_of_ne he m₁ m₂).trans hbb.symm)).of_equiv (ψ := he.faceMap)
      (fun o' => ?_) hA hB)
  obtain ⟨o₀⟩ := nonempty_orientation M
  have hS : he.faceMap ⁻¹' {f | f ≠ he.faceMap fa ∧ f ≠ he.faceMap fb} =
      {f | f ≠ fa ∧ f ≠ fb} := by
    ext g
    simp [hA, hB]
  exact ⟨o₀, (naturallyEquivalentNets_reorient (restrictOrientation he o₀)
    {f | f ≠ he.faceMap fa ∧ f ≠ he.faceMap fb}).trans
    (ψ := he.faceMap) ((naturallyEquivalentNets_splitMerged (k := k) (C := C)
      (S := {f | f ≠ fa ∧ f ≠ fb}) he hbase' o₀ ⟨n₁.symm, m₁.symm⟩ ⟨n₂.symm, m₂.symm⟩).symm hS (Function.surjInv_eq he.faceMap_surjective))⟩

/-- **A vertex of valency two may be erased** when the discs keep their first sides. -/
theorem HasTreeSphereNets.of_eraseVertex
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (he : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f)
    (ha : ι (base' (he.faceEquiv.symm fa)) = base fa)
    (hb : ι (base' (he.faceEquiv.symm fb)) = base fb)
    (h : HasTreeSphereNets k C M' base' (he.faceEquiv.symm fa) (he.faceEquiv.symm fb)) :
    HasTreeSphereNets k C M base fa fb := by
  have hφ : ∀ f', M.face (ι (base' f')) = he.faceEquiv f' := fun f' =>
    ((he.faceEquiv_face _).symm.trans (congrArg he.faceEquiv (hbase' f')))
  have hlift : ∀ f, ι (base' (he.faceEquiv.symm f)) = base f → base f = liftBase he hbase' f :=
    fun f e => by
    have hf : M.face (ι (base' (he.faceEquiv.symm f))) = f := by rw [e, hbase]
    rw [← liftBase_face he hbase' (he.faceEquiv.symm f)] at e
    rw [← e, hf]
  refine HasTreeSphereNets.of_rebase hbase (face_liftBase he hbase') (hlift fa ha) (hlift fb hb)
    (h.of_equiv (ψ := fun f' => M.face (ι (base' f'))) (fun o => ?_) (fun g => ?_) fun g => ?_)
  · obtain ⟨o'⟩ := nonempty_orientation M'
    exact ⟨o', (naturallyEquivalentNets_reorient (liftOrientation he o') _).trans
      (naturallyEquivalentNets_eraseVertex hdim he (liftOrientation_apply he o')
        (liftBase_face he hbase') hbase' _)⟩
  all_goals
    show M.face (ι (base' g)) = _ ↔ _
    rw [hφ, Equiv.eq_symm_apply]

end ShortProofs.TuraevViroExtended
