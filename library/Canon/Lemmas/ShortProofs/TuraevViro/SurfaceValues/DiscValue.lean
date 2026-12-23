/-
The values of a triangulated disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.AnnulusValue
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.DiscMap

/-!
# The values of a triangulated disc

In a disc map the edges between ordinary 2-cells, the vertices of valency one and all but one of
the vertices of valency two are removed, and one loop around the disc remains.  So a triangulated
surface which, closed by one disc, is a sphere has as its space the morphisms of the centre from
the unit to the colour of the disc, whatever its vertices.

## Main definitions

* `ShortProofs.TuraevViroExtended.HasLoopNets`: the values are those of one loop.

## Main results

* `ShortProofs.TuraevViroExtended.IsDiscMap.hasLoopNets`: the reduction.
* `ShortProofs.TuraevViroExtended.nonempty_discValue`: the value of a triangulated disc.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'}

/-- For all orientations the fixed coloured graphs are naturally those of one loop around the
2-cell `fd`. -/
def HasLoopNets (M : CombinatorialMapB D V E F) (base : F → D) (fd : F) : Prop :=
  ∀ o : Orientation M, ∃ (D₂ V₂ E₂ F₂ : Type t) (_ : Finite D₂)
    (M₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (o₂ : Orientation M₂) (base₂ : F₂ → D₂) (φ : F₂ → F)
    (g : F₂), φ g ≠ fd ∧ φ (M₂.face (M₂.flip (base₂ g))) = fd ∧
      (∀ Y : F → Option (Center C), (∀ f, Y f = none ↔ f ≠ fd) →
        IsTreeSphere M₂ base₂ (fun f => Y (φ f)) g (.leaf .nil)) ∧
      NaturallyEquivalentNets k C M o base M₂ o₂ base₂ φ {f | f ≠ fd}

variable {k C} {base : F → D} {base' : F' → D'} {fd f₀ : F}

omit [IsAlgClosed k] [IsSpherical C] in
/-- The property is carried back along natural identifications. -/
theorem HasLoopNets.of_equiv {gd : F'} {ψ : F' → F}
    (hN : ∀ o : Orientation M, ∃ o' : Orientation M',
      NaturallyEquivalentNets k C M o base M' o' base' ψ {f | f ≠ fd})
    (hd : ∀ g, ψ g = fd ↔ g = gd) (h : HasLoopNets k C M' base' gd) :
    HasLoopNets k C M base fd := by
  intro o
  obtain ⟨o', hN⟩ := hN o
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, φ, g, hg, hl, hT, hN'⟩ := h o'
  have hS : ψ ⁻¹' {f | f ≠ fd} = {f' | f' ≠ gd} := by
    ext f'
    simp [hd]
  refine ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, o₂, base₂, ψ ∘ φ, g, fun e => hg ((hd _).1 e), (hd _).2 hl,
    fun Y hY => hT (fun f' => Y (ψ f')) fun f' => ?_, hN.trans (hS ▸ hN')⟩
  rw [hY]
  simp [hd]

omit [IsAlgClosed k] [IsSpherical C] in
/-- The property does not depend on the first sides of the ordinary 2-cells. -/
theorem HasLoopNets.of_rebase {base₁ : F → D} (hbase : ∀ f, M.face (base f) = f)
    (hbase₁ : ∀ f, M.face (base₁ f) = f) (hd : base fd = base₁ fd)
    (h : HasLoopNets k C M base₁ fd) : HasLoopNets k C M base fd :=
  h.of_equiv (ψ := id) (fun o => ⟨o, naturallyEquivalentNets_rebase _
    (fun f => (hbase f).trans (hbase₁ f).symm) fun f hf => by
      rw [show f = fd from not_not.1 hf, hd]⟩) fun _ => Iff.rfl

variable {ι : D' → D} {d : D}

omit [IsAlgClosed k] [IsSpherical C] in
/-- An edge between ordinary 2-cells may be erased. -/
theorem HasLoopNets.of_eraseEdge (he : M.IsEdgeErasure M' ι d) (hd : M.face d ≠ fd)
    (hd' : M.face (M.flip d) ≠ fd) (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (ha : ι (base' (he.faceMap fd)) = base fd)
    (h : HasLoopNets k C M' base' (he.faceMap fd)) : HasLoopNets k C M base fd := by
  refine HasLoopNets.of_rebase hbase (face_splitFirstSide he hbase')
    ((splitFirstSide_of_ne he hd.symm hd'.symm).trans ha).symm
    (h.of_equiv (fun o => ⟨_, naturallyEquivalentNets_splitMerged he hbase' o hd hd'⟩)
      fun g => ?_)
  have hψ := Function.surjInv_eq he.faceMap_surjective g
  exact ⟨fun e => by rw [← hψ, e],
    fun e => (faceMap_eq_iff_of_ne he hd.symm hd'.symm _).1 (hψ.trans e)⟩

omit [IsAlgClosed k] [IsSpherical C] in
/-- An edge may be inserted across an ordinary 2-cell. -/
theorem HasLoopNets.of_insertEdge {gd : F'} (he : M.IsEdgeErasure M' ι d)
    (ha : he.faceMap fd = gd) (hd : he.faceMap (M.face d) ≠ gd)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)
    (hb : base fd = ι (base' gd)) (h : HasLoopNets k C M base fd) :
    HasLoopNets k C M' base' gd := by
  subst ha
  have hd' : he.faceMap (M.face (M.flip d)) = he.faceMap (M.face d) :=
    (he.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
  have n₁ : fd ≠ M.face d := fun e => hd (by rw [e])
  have n₂ : fd ≠ M.face (M.flip d) := fun e => hd (by rw [e, hd'])
  have hA := faceMap_eq_iff_of_ne he n₁ n₂
  refine ((h.of_rebase (face_splitFirstSide he hbase') hbase
    ((splitFirstSide_of_ne he n₁ n₂).trans hb.symm)).of_equiv (ψ := he.faceMap)
      (fun o' => ?_) hA)
  obtain ⟨o₀⟩ := nonempty_orientation M
  have hS : he.faceMap ⁻¹' {f | f ≠ he.faceMap fd} = {f | f ≠ fd} := by
    ext g
    simp [hA]
  exact ⟨o₀, (naturallyEquivalentNets_reorient (restrictOrientation he o₀)
    {f | f ≠ he.faceMap fd}).trans
    (ψ := he.faceMap) ((naturallyEquivalentNets_splitMerged (k := k) (C := C)
      (S := {f | f ≠ fd}) he hbase' o₀ n₁.symm n₂.symm).symm hS
        (Function.surjInv_eq he.faceMap_surjective))⟩

/-- A vertex of valency two may be erased when the disc keeps its first side. -/
theorem HasLoopNets.of_eraseVertex
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (he : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (ha : ι (base' (he.faceEquiv.symm fd)) = base fd)
    (h : HasLoopNets k C M' base' (he.faceEquiv.symm fd)) : HasLoopNets k C M base fd := by
  have hφ : ∀ f', M.face (ι (base' f')) = he.faceEquiv f' := fun f' =>
    ((he.faceEquiv_face _).symm.trans (congrArg he.faceEquiv (hbase' f')))
  have hlift : base fd = liftBase he hbase' fd := by
    have hf : M.face (ι (base' (he.faceEquiv.symm fd))) = fd := by rw [ha, hbase]
    have e := ha
    rw [← liftBase_face he hbase' (he.faceEquiv.symm fd)] at e
    rw [← e, hf]
  refine HasLoopNets.of_rebase hbase (face_liftBase he hbase') hlift
    (h.of_equiv (ψ := fun f' => M.face (ι (base' f'))) (fun o => ?_) fun g => ?_)
  · obtain ⟨o'⟩ := nonempty_orientation M'
    exact ⟨o', (naturallyEquivalentNets_reorient (liftOrientation he o') _).trans
      (naturallyEquivalentNets_eraseVertex hdim he (liftOrientation_apply he o')
        (liftBase_face he hbase') hbase' _)⟩
  · show M.face (ι (base' g)) = _ ↔ _
    rw [hφ, Equiv.eq_symm_apply]

namespace IsDiscMap

open Equiv CombinatorialMapB

omit [IsAlgClosed k] [IsSpherical C] in
/-- One loop: two darts with different 2-cells, each of them alone in its 2-cell. -/
theorem hasLoopNets_of_two (hbase : ∀ f, M.face (base f) = f) {a : D}
    (hD : ∀ x, x = a ∨ x = M.flip a) (ha : M.face a = fd) (hne : M.face (M.flip a) ≠ fd)
    (hV : ∀ p q : V, p = q) : HasLoopNets k C M base fd := by
  intro o
  have hfix : ∀ x, (M.rot⁻¹ * M.flip) x = x := fun x => by
    have hf := (IsAnnularMap.face_step M x).1
    rcases hD x with rfl | rfl <;> rcases hD ((M.rot⁻¹ * M.flip) _) with e | e <;>
      first
        | exact e
        | (rw [e, ha] at hf; exact absurd hf.symm hne)
        | (rw [e, ha] at hf; exact absurd hf hne)
  have hF : ∀ f, f = fd ∨ f = M.face (M.flip a) := fun f => by
    obtain ⟨x, rfl⟩ := M.face_surjective f
    exact (hD x).imp (fun e => (congrArg M.face e).trans ha) fun e => congrArg M.face e
  have hb : base (M.face (M.flip a)) = M.flip a :=
    (hD _).resolve_left fun e => hne (by rw [← hbase (M.face (M.flip a)), e, ha])
  have hbd : base fd = a :=
    (hD _).resolve_right fun e => hne (by rw [← e, hbase])
  have hwalk : ∀ x, walk M x = [x] := fun x =>
    congrArg (List.iterate (⇑(M.rot⁻¹ * M.flip)) x)
      (Function.minimalPeriod_eq_one_iff_isFixedPt.2 (hfix x))
  refine ⟨D, V, E, F, ‹_›, M, o, base, id, M.face (M.flip a), hne, ?_, fun Y hY => ?_,
    naturallyEquivalentNets_reorient o _⟩
  · rw [id, hb, M.flip_flip, ha]
  refine ⟨hbase, (hY _).2 hne, ?_, trivial, fun i hi => ?_, fun f hf => ?_, ?_, fun p => ?_⟩
  · rw [hb]
    exact Function.minimalPeriod_eq_one_iff_isFixedPt.2 (hfix _)
  · simp only [TreeShape.leaves, List.mem_singleton, hb] at hi
    subst hi
    rw [M.flip_flip, ha, hbd, hwalk]
  · exact ⟨_, List.mem_singleton_self _, by
      rw [hb, M.flip_flip, ha, (hF f).resolve_right hf]⟩
  · exact List.nodup_nil
  · exact iff_of_false List.not_mem_nil fun e => e (hV _ _)

omit [IsAlgClosed k] [IsSpherical C] in
/-- An edge between two ordinary 2-cells is erased. -/
theorem exists_smaller_of_face_ne (h : IsDiscMap M fd) (hbase : ∀ f, M.face (base f) = f)
    {d : D} (hd : M.face d ≠ fd) (hd' : M.face (M.flip d) ≠ fd)
    (hne : M.face d ≠ M.face (M.flip d)) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (base' : F' → D') (gd : F'), IsDiscMap M' gd ∧ (∀ f, M'.face (base' f) = f) ∧
        Nat.card E' < Nat.card E ∧
        (HasLoopNets k C M' base' gd → HasLoopNets k C M base fd) := by
  classical
  obtain ⟨D', V', E', F', _, M', ι, he⟩ := M.exists_isEdgeErasure (h.vert_flip_ne d) hne
  obtain ⟨x, hx⟩ := he.exists_eq (y := base fd) (fun k => hd (by rw [← k, hbase]))
    fun k => hd' (by rw [← k, hbase])
  have hxf : M'.face x = he.faceMap fd := by rw [← he.faceMap_face, hx, hbase]
  let base' : F' → D' := Function.update (Function.surjInv M'.face_surjective) (he.faceMap fd) x
  have hbase' : ∀ f, M'.face (base' f) = f := fun f => by
    by_cases e : f = he.faceMap fd
    · simp [base', e, hxf]
    · simp [base', e, Function.surjInv_eq M'.face_surjective]
  refine ⟨D', V', E', F', ‹_›, M', base', _, h.eraseEdge he hd hd', hbase', ?_,
    fun H => H.of_eraseEdge he hd hd' hbase hbase' (by simp [base', hx])⟩
  have := he.card_edge
  omega

/-- A vertex of valency one is removed. -/
theorem exists_smaller_of_leaf
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsDiscMap M fd) (hne : f₀ ≠ fd) (hF : ∀ f, f = f₀ ∨ f = fd)
    (hbase : ∀ f, M.face (base f) = f) {d : D} (hd : M.rot d = d) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (base' : F' → D') (gd : F'), IsDiscMap M' gd ∧ (∀ f, M'.face (base' f) = f) ∧
        Nat.card E' < Nat.card E ∧
        (HasLoopNets k C M' base' gd → HasLoopNets k C M base fd) := by
  classical
  have honly : ∀ z, M.vert z = M.vert d → z = d := fun z hz =>
    (((M.vert_eq_iff d z).1 hz.symm).eq_of_left hd).symm
  have hfd : M.face (M.flip d) = M.face d := by
    rw [M.face_flip_eq, show M.rot.symm d = d by rw [Equiv.symm_apply_eq, hd]]
  have hd₀ : M.face d = f₀ := (hF _).resolve_right fun e => h.disc_opposite d e (hfd.trans e)
  -- a corner of the ordinary 2-cell on the disc, away from the edge of `d`
  obtain ⟨y, hyf, hyv, hyd⟩ : ∃ y, M.face y = f₀ ∧ M.vert y ≠ M.vert (M.flip d) ∧
      M.vert y ≠ M.vert d := by
    obtain ⟨hw₁, hw₂⟩ := IsAnnularMap.face_step M (base fd)
    rw [hbase] at hw₁
    have hoff : ∀ w, M.face w = fd → M.vert w ≠ M.vert d := fun w hw e =>
      hne (by rw [← hd₀, ← honly w e, hw])
    by_cases e : M.vert (M.flip (base fd)) = M.vert (M.flip d)
    · refine ⟨M.rot (base fd), (hF _).resolve_right (h.face_rot (hbase fd)), fun k => ?_, ?_⟩
      · exact h.vert_flip_ne (base fd) ((M.vert_rot_eq _).symm.trans (k.trans e.symm))
      · rw [M.vert_rot_eq]
        exact hoff _ (hbase fd)
    · exact ⟨M.flip (base fd), (hF _).resolve_right (h.disc_opposite _ (hbase fd)), e,
        fun k => hoff _ hw₁ (hw₂.trans k)⟩
  obtain ⟨V₂, E₂, F₂, M₂, h2, hflip, hφf, hφt⟩ :=
    M.exists_isEdgeErasure_inl (x := d) (y := y) (hd₀.trans hyf.symm) hyd.symm
  have hm₀ : h2.faceMap (M₂.face (Sum.inr false)) = f₀ := by
    have := (IsAnnularMap.face_step M₂ (Sum.inr false)).1
    rw [hφf] at this
    rw [← this, h2.faceMap_face, hyf]
  have hr1 : M₂.rot (Sum.inl d) = Sum.inr false := by
    rw [← hφt, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, ← hflip,
      M₂.flip_flip]
  have hr2 : M₂.rot (Sum.inr false) = Sum.inl d := by
    rcases hcs : M₂.rot (Sum.inr false) with z | (_ | _)
    · have h1 : M₂.vert (Sum.inl z) = M₂.vert (Sum.inl d) := by
        rw [← hcs, M₂.vert_rot_eq, ← hr1, M₂.vert_rot_eq]
      rw [honly z ((h2.vert_eq_iff z d).2 h1)]
    · exact absurd (M₂.rot.injective (hcs.trans hr1.symm)) Sum.inr_ne_inl
    · refine absurd ?_ h2.vert_ne
      rw [hflip, ← hcs, M₂.vert_rot_eq]
  have hvy : M₂.vert (Sum.inr true) = M₂.vert (Sum.inl y) := by
    have := (IsAnnularMap.face_step M₂ (Sum.inr false)).2
    rwa [hφf, hflip, eq_comm] at this
  set fd₂ := M₂.face (Sum.inl (base fd))
  have ha₂ : h2.faceMap fd₂ = fd := (h2.faceMap_face _).trans (hbase fd)
  have hA₂ := h.insertEdge h2 ha₂ (by rw [hm₀]; exact hne)
  let base₂ : F₂ → D ⊕ Bool :=
    Function.update (Function.surjInv M₂.face_surjective) fd₂ (Sum.inl (base fd))
  have hbase₂ : ∀ f, M₂.face (base₂ f) = f := fun f => by
    by_cases e : f = fd₂
    · subst e; simp [base₂, fd₂]
    · simp [base₂, e, Function.surjInv_eq M₂.face_surjective]
  -- the new vertex of valency two
  have hrr : M₂.rot (M₂.rot (Sum.inl d)) = Sum.inl d := by rw [hr1, hr2]
  have hrne : M₂.rot (Sum.inl d) ≠ Sum.inl d := by rw [hr1]; exact Sum.inr_ne_inl
  have hrnf : M₂.rot (Sum.inl d) ≠ M₂.flip (Sum.inl d) := by
    rw [hr1, ← h2.flip_apply d]; exact Sum.inr_ne_inl
  obtain ⟨D₃, V₃, E₃, F₃, _, M₃, ι₃, h3⟩ := M₂.exists_isVertexErasure hrr hrne hrnf
  have hA₃ := hA₂.eraseVertex h3 (by
    rw [hr1, hflip, hvy, ← h2.flip_apply d]
    exact fun e => hyv ((h2.vert_eq_iff _ _).2 e).symm)
  obtain ⟨xd, hxd⟩ := h3.exists_eq (y := Sum.inl (base fd)) (fun k => by
    obtain rfl := Sum.inl_injective k.symm
    exact hne (hd₀.symm.trans (hbase fd))) fun k => by
    rw [hr1] at k
    exact Sum.inl_ne_inr k
  let base₃ : F₃ → D₃ :=
    Function.update (Function.surjInv M₃.face_surjective) (h3.faceEquiv.symm fd₂) xd
  have hbase₃ : ∀ f, M₃.face (base₃ f) = f := fun f => by
    by_cases e : f = h3.faceEquiv.symm fd₂
    · subst e
      simp only [base₃, Function.update_self]
      rw [Equiv.eq_symm_apply, h3.faceEquiv_face, hxd]
    · simp [base₃, e, Function.surjInv_eq M₃.face_surjective]
  -- the edge left in the place of the two
  obtain ⟨x, hx⟩ := h3.exists_eq_flip
  have hxf : ι₃ (M₃.flip x) = Sum.inr true := by
    rw [h3.flip_apply_flip x hx, hr1, hflip]
  have hxs : M₂.face (ι₃ x) = M₂.face (Sum.inr false) := by
    rw [hx, h3.face_flip_left, hr1]
  have hord : ∀ z, h2.faceMap (M₂.face (ι₃ z)) = f₀ → M₃.face z ≠ h3.faceEquiv.symm fd₂ :=
    fun z e k => by
    rw [Equiv.eq_symm_apply, h3.faceEquiv_face] at k
    exact hne (by rw [← e, k, ha₂])
  have hm₁ : h2.faceMap (M₂.face (Sum.inr true)) = f₀ := by
    rw [← hflip, (h2.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)]
    exact hm₀
  have hxne : M₃.face x ≠ M₃.face (M₃.flip x) := by
    rw [Ne, h3.face_eq_iff, hxf, hxs, ← hflip]
    exact h2.face_ne
  obtain ⟨D', V', E', F', _, M', base', gd, hA', hbase', hlt, himp⟩ :=
    hA₃.exists_smaller_of_face_ne (k := k) (C := C) hbase₃ (hord x (by rw [hxs]; exact hm₀))
      (hord _ (by rw [hxf]; exact hm₁)) hxne
  refine ⟨D', V', E', F', ‹_›, M', base', gd, hA', hbase', ?_, fun H =>
    ((himp H).of_eraseVertex hdim h3 hbase₂ hbase₃ (by simp [base₂, base₃, hxd])).of_insertEdge h2
      ha₂ (by rw [hm₀]; exact hne) hbase₂ hbase (by simp [base₂])⟩
  have := h2.card_edge
  have := h3.card_edge
  omega

/-- **The fixed coloured graphs of a disc map are those of one loop**, naturally in the colour of
the disc. -/
theorem hasLoopNets
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsDiscMap M fd) (hbase : ∀ f, M.face (base f) = f) : HasLoopNets k C M base fd := by
  classical
  induction hn : Nat.card E using Nat.strong_induction_on generalizing D V E F with
  | _ n ih =>
  by_cases hm : ∀ z, M.face z ≠ fd → M.face (M.flip z) ≠ fd → M.face z = M.face (M.flip z)
  swap
  · push Not at hm
    obtain ⟨z, h₁, h₂, hne⟩ := hm
    obtain ⟨D', V', E', F', _, M', base', gd, hA', hb', hlt, himp⟩ :=
      h.exists_smaller_of_face_ne (k := k) (C := C) hbase h₁ h₂ hne
    exact himp (ih _ (hn ▸ hlt) hA' hb' rfl)
  obtain ⟨f₀, hf₀, hF⟩ := h.exists_ordinary_eq hm
  by_cases hleaf : ∀ z, M.rot z ≠ z
  swap
  · push Not at hleaf
    obtain ⟨z, hz⟩ := hleaf
    obtain ⟨D', V', E', F', _, M', base', gd, hA', hb', hlt, himp⟩ :=
      h.exists_smaller_of_leaf (k := k) (C := C) hdim hf₀ hF hbase hz
    exact himp (ih _ (hn ▸ hlt) hA' hb' rfl)
  have htwo := h.rot_rot hf₀ hF hleaf
  -- the vertex after the first side of the disc
  set z := M.flip (base fd) with hz
  have hzb : M.flip z = base fd := M.flip_flip _
  have hvz : M.vert z ≠ M.vert (base fd) := fun e => h.vert_flip_ne (base fd) e.symm
  obtain ⟨D', V', E', F', _, M', ι, he⟩ := M.exists_isVertexErasure (htwo z) (hleaf z) fun e =>
    h.vert_flip_ne z (by rw [← e, M.vert_rot_eq])
  obtain ⟨x, hx⟩ := he.exists_eq (y := base fd) (fun e => hvz (congrArg M.vert e).symm)
    fun e => hvz ((M.vert_rot_eq z).symm.trans (congrArg M.vert e).symm)
  have hxf : M'.face x = he.faceEquiv.symm fd := by
    rw [Equiv.eq_symm_apply, he.faceEquiv_face, hx, hbase]
  let base' : F' → D' :=
    Function.update (Function.surjInv M'.face_surjective) (he.faceEquiv.symm fd) x
  have hbase' : ∀ f, M'.face (base' f) = f := fun f => by
    by_cases e : f = he.faceEquiv.symm fd
    · simp [base', e, hxf]
    · simp [base', e, Function.surjInv_eq M'.face_surjective]
  refine HasLoopNets.of_eraseVertex hdim he hbase hbase' (by simp [base', hx]) ?_
  by_cases hloop : M.vert (M.flip z) = M.vert (M.flip (M.rot z))
  swap
  · refine ih _ ?_ (h.eraseVertex he hloop) hbase' rfl
    have := he.card_edge
    omega
  -- two vertices: one loop remains
  have hp : M.flip (M.rot z) ≠ M.flip z := fun e => hleaf z (M.flip.injective e)
  have hq : M.rot (M.flip z) = M.flip (M.rot z) := by
    rcases mem_of_sameCycle_of_mapsTo (S := ({M.flip z, M.rot (M.flip z)} : Set D)) (π := M.rot)
      (by rintro y (rfl | rfl); exacts [Or.inr rfl, Or.inl (htwo _)])
      (Set.mem_insert _ _) ((M.vert_eq_iff _ _).1 hloop) with e | e
    exacts [absurd e hp, e.symm]
  have hall := h.mem_of_closed (A := ({z, M.rot z, M.flip z, M.flip (M.rot z)} : Set D))
    (by
      rintro y (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (htwo z)
      · exact Or.inr (Or.inr (Or.inr hq))
      · exact Or.inr (Or.inr (Or.inl (by rw [← hq, htwo]))))
    (by
      rintro y (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (M.flip_flip z)
      · exact Or.inr (Or.inl (M.flip_flip _)))
    (Set.mem_insert z _)
  have hfx : ι (M'.flip x) = M.flip (M.rot z) :=
    he.flip_apply_flip x (hx.trans hzb.symm)
  have hcases : ∀ x', x' = x ∨ x' = M'.flip x := fun x' => by
    rcases hall (ι x') with e | e | e | e
    · exact absurd e (he.ne_left x')
    · exact absurd e (he.ne_right x')
    · exact Or.inl (he.injective (e.trans (hzb.trans hx.symm)))
    · exact Or.inr (he.injective (e.trans hfx.symm))
  refine hasLoopNets_of_two hbase' hcases hxf (fun e => ?_) fun p q => ?_
  · rw [Equiv.eq_symm_apply, he.faceEquiv_face] at e
    exact h.disc_opposite _ (hbase fd) (by rw [← hx, ← he.face_flip_apply x, e])
  · obtain ⟨p, rfl⟩ := M'.vert_surjective p
    obtain ⟨q, rfl⟩ := M'.vert_surjective q
    have : ∀ x', M.vert (ι x') = M.vert (M.flip z) := fun x' => by
      rcases hcases x' with rfl | rfl
      · rw [hx, hzb]
      · rw [hfx, ← hq, M.vert_rot_eq]
    exact (he.vert_eq_iff p q).2 ((this p).trans (this q).symm)

end IsDiscMap

/-- **The value of a triangulated disc.**  When the closure of a surface by one disc is a sphere,
its space is that of the morphisms of the centre from the unit to the colour of the disc. -/
theorem nonempty_discValue
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    {n : ℕ} {ι : Type} [Unique ι] {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) (hS : S.toMap.HasGenus 0)
    (Y : ι → DrinfeldCenter C) :
    Nonempty (LinearMap.range (S.projector k (fun j => (Y j : Center C)) r) ≃ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ Y default)) := by
  obtain ⟨T₀, -⟩ := exists_range_equiv_fixedNets k S hdim r
  have hmap : IsDiscMap S.toMap (Sum.inr default) := by
    refine ⟨hS, fun z hz e => ?_, fun z z' hz hz' hv => ?_, fun z => z.2.1⟩
    · obtain ⟨t, ht⟩ := S.disc_opposite z default hz
      exact Sum.inl_ne_inr (ht.symm.trans e)
    · exact S.disc_vertex_inj z z' default default hz hz' hv
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, base₂, φ, g, hg, hl, hT, T₁, -⟩ :=
    hmap.hasLoopNets (C := C) hdim S.base.2 S.orientation
  have hY : ∀ f : K.OrdTriangle ⊕ ι, netColours Y f = none ↔ f ≠ Sum.inr default := fun f => by
    rw [netColours_eq_none_iff]
    rcases f with t | j
    · exact ⟨fun _ => Sum.inl_ne_inr, fun _ => ⟨t, rfl⟩⟩
    · exact ⟨fun ⟨a, e⟩ => absurd e Sum.inr_ne_inl, fun e => absurd (by rw [Unique.eq_default j]) e⟩
  let z : DrinfeldCenter C := leafObject Y (φ (M₂.face (M₂.flip (base₂ g))))
  have e : z ≅ Y default := leafIso Y hl
  exact ⟨((T₀ Y).trans (T₁ (netColours Y) hY)).trans
    ((treeNetEquiv k o₂ (hT (netColours Y) hY) hdim).trans
      (Linear.homCongr k (Iso.refl _) (ρ_ z ≪≫ e)))⟩

end ShortProofs.TuraevViroExtended
