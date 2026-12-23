/-
An annulus of one 2-cell cut open between two polygon discs, reduced to a tree sphere.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.NetEquivalence
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeSphere
import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.MoveExistence

/-!
# Cut annuli

In the decomposition that remains of a triangulated annulus when its triangles are merged, there
is one ordinary 2-cell, the two discs are bounded by polygons and one edge joins them.  Erasing
the vertices of valency two leaves the tree sphere of two loops joined by an edge, and the values
are carried along naturally in the colours of the discs.  So the value of an annulus does not
depend on the numbers of corners of its two boundary circles.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsCutAnnulus`: the decompositions in question.

## Main results

* `ShortProofs.TuraevViroExtended.IsCutAnnulus.eraseVertex`: a vertex of valency two may be erased.
* `ShortProofs.TuraevViroExtended.IsCutAnnulus.isTreeSphere`: with two vertices it is a tree
  sphere.
* `ShortProofs.TuraevViroExtended.IsCutAnnulus.exists_treeSphere`: the reduction.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A sphere with two discs `fa` and `fb` and one ordinary 2-cell `f₀`, whose first side is an
edge from the first corner of `fa` to the first corner of `fb` with `f₀` on both sides: every
other edge separates `f₀` from a disc, and the corners of the two discs are distinct vertices. -/
structure IsCutAnnulus {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (base : F → D) (fa fb f₀ : F) : Prop where
  face_base : ∀ f, M.face (base f) = f
  ne_left : fa ≠ f₀
  ne_right : fb ≠ f₀
  ne_discs : fa ≠ fb
  face_cases : ∀ f, f = f₀ ∨ f = fa ∨ f = fb
  face_flip_cut : M.face (M.flip (base f₀)) = f₀
  vert_left : M.vert (base fa) = M.vert (base f₀)
  vert_right : M.vert (base fb) = M.vert (M.flip (base f₀))
  vert_discs_ne : ∀ z z', M.face z = fa → M.face z' = fb → M.vert z ≠ M.vert z'
  cut_unique : ∀ z, M.face z = f₀ → M.face (M.flip z) = f₀ → z = base f₀ ∨ z = M.flip (base f₀)
  disc_opposite : ∀ z, M.face z ≠ f₀ → M.face (M.flip z) = f₀
  disc_vertex_inj : ∀ z z', M.face z = M.face z' → M.face z ≠ f₀ → M.vert z = M.vert z' → z = z'

/-- The edges of a cell decomposition can be oriented. -/
theorem nonempty_orientation {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) :
    Nonempty (Orientation M) := by
  let e := Finite.equivFin D
  refine ⟨⟨fun x => decide (e x < e (M.flip x)), fun x => ?_⟩⟩
  have hne : e (M.flip x) ≠ e x := e.injective.ne (M.flip_ne x)
  simp only [M.flip_flip]
  rw [← decide_not, decide_eq_decide, not_lt]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne⟩

namespace IsCutAnnulus

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : F → D} {fa fb f₀ : F}

/-- The first side of every 2-cell starts at an end of the cut. -/
theorem vert_base (h : IsCutAnnulus M base fa fb f₀) (f : F) :
    M.vert (base f) = M.vert (base f₀) ∨ M.vert (base f) = M.vert (M.flip (base f₀)) := by
  rcases h.face_cases f with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl h.vert_left
  · exact Or.inr h.vert_right

/-- A vertex off the cut can be erased. -/
theorem rot_ne_and_rot_ne_flip (h : IsCutAnnulus M base fa fb f₀) {z : D}
    (ha : M.vert z ≠ M.vert (base f₀)) (hb : M.vert z ≠ M.vert (M.flip (base f₀))) :
    M.rot z ≠ z ∧ M.rot z ≠ M.flip z := by
  constructor <;> intro he
  · have hf : M.face (M.flip z) = M.face z := by
      refine ((M.face_eq_iff _ _).2 ⟨1, ?_⟩)
      rw [zpow_one, Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_eq, he]
    by_cases hz : M.face z = f₀
    · rcases h.cut_unique z hz (hf.trans hz) with rfl | rfl
      · exact ha rfl
      · exact hb rfl
    · exact hz (hf.symm.trans (h.disc_opposite z hz))
  · have hfix : (M.rot⁻¹ * M.flip) z = z := by
      rw [Equiv.Perm.mul_apply, ← he, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hz : base (M.face z) = z :=
      ((M.face_eq_iff _ _).1 (h.face_base (M.face z))).symm.eq_of_left hfix |>.symm
    rcases h.vert_base (M.face z) with hv | hv <;> rw [hz] at hv
    · exact ha hv
    · exact hb hv

/-- Every vertex off the cut has valency two. -/
theorem valency_two (h : IsCutAnnulus M base fa fb f₀) {z : D}
    (ha : M.vert z ≠ M.vert (base f₀)) (hb : M.vert z ≠ M.vert (M.flip (base f₀))) :
    M.rot (M.rot z) = z := by
  have hstep : ∀ w, M.face (M.flip (M.rot w)) = M.face w := fun w => by
    refine (M.face_eq_iff _ _).2 ⟨1, ?_⟩
    rw [zpow_one, Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hin : ∀ w, M.vert w = M.vert z → M.face w = f₀ → M.face (M.rot w) ≠ f₀ := by
    intro w hv hw e
    rcases h.cut_unique _ e ((hstep w).trans hw) with e' | e' <;>
      rw [← hv, ← M.vert_rot_eq w, e'] at ha hb
    · exact ha rfl
    · exact hb rfl
  have hout : ∀ w, M.face w ≠ f₀ → M.face (M.rot w) = f₀ := fun w hw => by
    have := h.disc_opposite (M.flip (M.rot w)) (by rwa [hstep])
    rwa [M.flip_flip] at this
  have hdisc : ∀ w, M.vert w = M.vert z → M.face w ≠ f₀ → M.rot (M.rot w) = w := by
    intro w hv hw
    have hne := hin (M.rot w) ((M.vert_rot_eq w).trans hv) (hout w hw)
    have hv' : M.vert (M.rot (M.rot w)) = M.vert w := (M.vert_rot_eq _).trans (M.vert_rot_eq w)
    refine h.disc_vertex_inj _ _ ?_ hne hv'
    rcases (h.face_cases _).resolve_left hw with e | e <;>
      rcases (h.face_cases _).resolve_left hne with e' | e'
    · exact e'.trans e.symm
    · exact absurd hv'.symm (h.vert_discs_ne _ _ e e')
    · exact absurd hv' (h.vert_discs_ne _ _ e' e)
    · exact e'.trans e.symm
  by_cases hz : M.face z = f₀
  · exact M.rot.injective (hdisc (M.rot z) (M.vert_rot_eq z) (hin z rfl hz))
  · exact hdisc z rfl hz

variable {ι : D' → D} {d : D}

/-- Erasing a vertex of valency two off the cut leaves a cut annulus. -/
theorem eraseVertex (h : IsCutAnnulus M base fa fb f₀) (he : M.IsVertexErasure M' ι d)
    (ha : M.vert d ≠ M.vert (base f₀)) (hb : M.vert d ≠ M.vert (M.flip (base f₀)))
    {base' : F' → D'} (hbase : ∀ f, base (he.faceEquiv f) = ι (base' f)) :
    IsCutAnnulus M' base' (he.faceEquiv.symm fa) (he.faceEquiv.symm fb)
      (he.faceEquiv.symm f₀) := by
  have hface : ∀ x f, M'.face x = he.faceEquiv.symm f ↔ M.face (ι x) = f := fun x f => by
    rw [Equiv.eq_symm_apply, he.faceEquiv_face]
  have hb' : ∀ f, ι (base' (he.faceEquiv.symm f)) = base f := fun f => by
    rw [← hbase, Equiv.apply_symm_apply]
  have hd : M.vert (M.rot d) = M.vert d := M.vert_rot_eq d
  have hcut : ι (M'.flip (base' (he.faceEquiv.symm f₀))) = M.flip (base f₀) := by
    rw [← hb' f₀]
    refine he.flip_apply _ (fun e => hb ?_) fun e => hb ?_
    · rw [← hb' f₀, e, M.flip_flip]
    · rw [← hb' f₀, e, M.flip_flip, hd]
  have hrot : M.face (M.flip d) = M.face (M.rot d) ∧ M.face (M.flip (M.rot d)) = M.face d := by
    constructor <;> refine ((M.face_eq_iff _ _).2 ⟨1, ?_⟩)
    · rw [zpow_one, Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
        he.rot_rot]
    · rw [zpow_one, Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  refine ⟨fun f => ?_, he.faceEquiv.symm.injective.ne h.ne_left,
    he.faceEquiv.symm.injective.ne h.ne_right, he.faceEquiv.symm.injective.ne h.ne_discs,
    fun f => ?_, ?_, ?_, ?_, fun z z' hz hz' hv => ?_, fun z h₁ h₂ => ?_, fun z hz => ?_,
    fun z z' hzz hz hv => ?_⟩
  · exact he.faceEquiv.injective
      ((he.faceEquiv_face _).trans ((congrArg M.face (hbase f)).symm.trans (h.face_base _)))
  · simp only [Equiv.eq_symm_apply]
    exact h.face_cases _
  · rw [hface, hcut]
    exact h.face_flip_cut
  · rw [he.vert_eq_iff, hb', hb']
    exact h.vert_left
  · rw [he.vert_eq_iff, hb', hcut]
    exact h.vert_right
  · exact h.vert_discs_ne _ _ ((hface _ _).1 hz) ((hface _ _).1 hz') ((he.vert_eq_iff _ _).1 hv)
  · rw [hface] at h₁ h₂
    by_cases h3 : ι z = M.flip d
    · rw [he.flip_apply_flip z h3] at h₂
      rw [h3, hrot.1] at h₁
      rcases h.cut_unique (M.rot d) h₁ h₂ with e | e
      · exact absurd (hd.symm.trans (congrArg M.vert e)) ha
      · exact absurd (hd.symm.trans (congrArg M.vert e)) hb
    by_cases h4 : ι z = M.flip (M.rot d)
    · rw [he.flip_apply_flip_rot z h4] at h₂
      rw [h4, hrot.2] at h₁
      rcases h.cut_unique d h₁ h₂ with rfl | rfl
      · exact absurd rfl ha
      · exact absurd rfl hb
    rw [he.flip_apply z h3 h4] at h₂
    refine (h.cut_unique _ h₁ h₂).imp (fun e => he.injective ?_) fun e => he.injective ?_
    · rw [e, hb']
    · rw [e, hcut]
  · rw [Ne, hface] at hz
    rw [hface]
    by_cases h3 : ι z = M.flip d
    · rw [he.flip_apply_flip z h3]
      exact h.disc_opposite _ (by rwa [← hrot.1, ← h3])
    by_cases h4 : ι z = M.flip (M.rot d)
    · rw [he.flip_apply_flip_rot z h4]
      exact h.disc_opposite _ (by rwa [← hrot.2, ← h4])
    rw [he.flip_apply z h3 h4]
    exact h.disc_opposite _ hz
  · rw [Ne, hface] at hz
    exact he.injective (h.disc_vertex_inj _ _ ((he.face_eq_iff _ _).1 hzz) hz
      ((he.vert_eq_iff _ _).1 hv))

/-- The loop around a disc when the cut has all vertices. -/
theorem disc_fixed (h : IsCutAnnulus M base fa fb f₀)
    (hV : ∀ p, p = M.vert (base f₀) ∨ p = M.vert (M.flip (base f₀))) {f : F} (hf : f ≠ f₀) :
    (M.rot⁻¹ * M.flip) (base f) = base f ∧ M.vert (M.flip (base f)) = M.vert (base f) := by
  have hstep : M.face ((M.rot⁻¹ * M.flip) (base f)) = f := by
    refine ((M.face_eq_iff _ (base f)).2 ⟨-1, ?_⟩).trans (h.face_base f)
    rw [zpow_neg_one, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hv : M.vert ((M.rot⁻¹ * M.flip) (base f)) = M.vert (M.flip (base f)) :=
    (M.vert_rot_eq _).symm.trans (congrArg M.vert (by simp))
  have key : M.vert (M.flip (base f)) = M.vert (base f) := by
    rcases (h.face_cases f).resolve_left hf with rfl | rfl
    · refine ((hV _).resolve_right fun e => ?_).trans h.vert_left.symm
      exact h.vert_discs_ne _ _ hstep (h.face_base fb) (hv.trans (e.trans h.vert_right.symm))
    · refine ((hV _).resolve_left fun e => ?_).trans h.vert_right.symm
      exact h.vert_discs_ne _ _ (h.face_base fa) hstep (h.vert_left.trans (e.symm.trans hv.symm))
  exact ⟨h.disc_vertex_inj _ _ (hstep.trans (h.face_base f).symm) (hstep.trans_ne hf)
    (hv.trans key), key⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A cut annulus with two vertices is a tree sphere**: two loops joined by an edge. -/
theorem isTreeSphere (h : IsCutAnnulus M base fa fb f₀)
    (hV : ∀ p, p = M.vert (base f₀) ∨ p = M.vert (M.flip (base f₀)))
    {Y : F → Option (Center C)} (hY : Y f₀ = none) :
    IsTreeSphere M base Y f₀ (.spike (.leaf .nil) (.leaf .nil)) ∧
      M.face (M.flip ((M.rot⁻¹ * M.flip) (base f₀))) = fb ∧
      M.face (M.flip ((M.rot⁻¹ * M.flip) (M.flip (base f₀)))) = fa := by
  obtain ⟨ka, la⟩ := h.disc_fixed hV h.ne_left
  obtain ⟨kb, lb⟩ := h.disc_fixed hV h.ne_right
  set c := base f₀ with hc
  have hcb : M.vert c ≠ M.vert (M.flip c) := fun e =>
    h.vert_discs_ne _ _ (h.face_base fa) (h.face_base fb) (h.vert_left.trans (e.trans
      h.vert_right.symm))
  -- the darts of the 2-cell at either end of the cut
  have hcases : ∀ z, M.face z = f₀ →
      (M.vert z = M.vert c → z = c ∨ z = M.flip (base fa)) ∧
        (M.vert z = M.vert (M.flip c) → z = M.flip c ∨ z = M.flip (base fb)) := by
    intro z hz
    by_cases hfz : M.face (M.flip z) = f₀
    · rcases h.cut_unique z hz hfz with rfl | rfl
      · exact ⟨fun _ => Or.inl rfl, fun e => absurd e hcb⟩
      · exact ⟨fun e => absurd e.symm hcb, fun _ => Or.inl rfl⟩
    · have key : ∀ f, f ≠ f₀ → M.face (M.flip z) = f → z = M.flip (base f) := fun f hf e => by
        have hm : (M.rot⁻¹ * M.flip).SameCycle (base f) (M.flip z) :=
          (M.face_eq_iff _ _).1 ((h.face_base f).trans e.symm)
        have := hm.eq_of_left (h.disc_fixed hV hf).1
        rw [this, M.flip_flip]
      rcases (h.face_cases (M.face (M.flip z))).resolve_left hfz with e | e
      · obtain rfl := key fa h.ne_left e
        exact ⟨fun _ => Or.inr rfl, fun e' => absurd ((la.trans h.vert_left).symm.trans e') hcb⟩
      · obtain rfl := key fb h.ne_right e
        exact ⟨fun e' => absurd (e'.symm.trans (lb.trans h.vert_right)) hcb, fun _ => Or.inr rfl⟩
  have hs : ∀ z, M.face z = f₀ → M.face ((M.rot⁻¹ * M.flip) z) = f₀ ∧
      M.vert ((M.rot⁻¹ * M.flip) z) = M.vert (M.flip z) := fun z hz =>
    ⟨((M.face_eq_iff _ z).2 ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply]⟩).trans hz,
      (M.vert_rot_eq _).symm.trans (congrArg M.vert (by simp))⟩
  have hla : M.face (M.flip (base fa)) = f₀ :=
    h.disc_opposite _ ((h.face_base fa).trans_ne h.ne_left)
  have hlb : M.face (M.flip (base fb)) = f₀ :=
    h.disc_opposite _ ((h.face_base fb).trans_ne h.ne_right)
  -- no successor stays at its own end
  have hmove : ∀ {f z w}, f ≠ f₀ → M.vert z = M.vert (base f) → z ≠ M.flip (base f) →
      M.face z = f₀ → w = M.flip (base f) → M.rot w ≠ base f ∨ M.rot (base f) ≠ w := by
    intro f z w hf hv hne hz hw
    by_contra! hcon
    obtain ⟨h1, h2⟩ := hcon
    have hmem : ∀ y, M.rot.SameCycle (base f) y → y ∈ ({base f, w} : Set D) := fun y hy => by
      refine CombinatorialMapB.mem_of_sameCycle_of_mapsTo ?_ (Set.mem_insert _ _) hy
      rintro y (rfl | rfl)
      · exact Or.inr h2
      · exact Or.inl h1
    rcases hmem z ((M.vert_eq_iff _ _).1 hv.symm) with e | e
    · exact hf (by rw [← h.face_base f, ← e, hz])
    · exact hne (e.trans hw)
  have hflip : M.flip c ≠ M.flip (base fb) ∧ c ≠ M.flip (base fa) := by
    constructor <;> intro e
    · exact h.ne_right (by rw [← h.face_base fb, ← M.flip.injective e, h.face_base])
    · exact h.ne_left (by rw [← h.face_base fa, ← M.flip_flip (base fa), ← e, h.face_flip_cut])
  have s1 : (M.rot⁻¹ * M.flip) c = M.flip (base fb) := by
    refine ((hcases _ (hs c (h.face_base f₀)).1).2 (hs c (h.face_base f₀)).2).resolve_left ?_
    intro e
    have hfix : M.rot (M.flip c) = M.flip c := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at e
      exact e.symm
    have := ((M.vert_eq_iff _ _).1 h.vert_right.symm).eq_of_left hfix
    exact h.ne_right (by rw [← h.face_base fb, ← this, h.face_flip_cut])
  have s3 : (M.rot⁻¹ * M.flip) (M.flip c) = M.flip (base fa) := by
    have hh := hs (M.flip c) h.face_flip_cut
    refine ((hcases _ hh.1).1 (hh.2.trans (congrArg M.vert (M.flip_flip c)))).resolve_left ?_
    intro e
    have hfix : M.rot c = c := by
      rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at e
      exact e.symm
    have := ((M.vert_eq_iff _ _).1 h.vert_left.symm).eq_of_left hfix
    exact h.ne_left (by rw [← h.face_base fa, ← this, h.face_base])
  have hrot : ∀ f, (M.rot⁻¹ * M.flip) (base f) = base f → M.rot (base f) = M.flip (base f) :=
    fun f e => by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at e
      exact e.symm
  have s2 : (M.rot⁻¹ * M.flip) (M.flip (base fb)) = M.flip c := by
    have hh := hs _ hlb
    rw [M.flip_flip] at hh
    refine ((hcases _ hh.1).2 (hh.2.trans h.vert_right)).resolve_right fun e => ?_
    rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at e
    exact (hmove h.ne_right h.vert_right.symm hflip.1 h.face_flip_cut rfl).elim
      (fun k => k e.symm) fun k => k (hrot fb kb)
  have s4 : (M.rot⁻¹ * M.flip) (M.flip (base fa)) = c := by
    have hh := hs _ hla
    rw [M.flip_flip] at hh
    refine ((hcases _ hh.1).1 (hh.2.trans h.vert_left)).resolve_right fun e => ?_
    rw [Equiv.Perm.mul_apply, M.flip_flip, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at e
    exact (hmove h.ne_left h.vert_left.symm hflip.2 (h.face_base f₀) rfl).elim
      (fun k => k e.symm) fun k => k (hrot fa ka)
  have fb' : M.face (M.flip ((M.rot⁻¹ * M.flip) c)) = fb := by rw [s1, M.flip_flip, h.face_base]
  have fa' : M.face (M.flip ((M.rot⁻¹ * M.flip) (M.flip c))) = fa := by
    rw [s3, M.flip_flip, h.face_base]
  have hlast : (TreeShape.leaf .nil).last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) c) =
      M.flip c := (congrArg (M.rot⁻¹ * M.flip) s1).trans s2
  have hleaves : (TreeShape.spike (.leaf .nil) (.leaf .nil)).leaves (⇑(M.rot⁻¹ * M.flip)) c =
      [M.flip (base fb), M.flip (base fa)] := by
    simp only [TreeShape.leaves, TreeShape.last, List.cons_append, List.nil_append, s1, s2, s3]
  have hspikes : (TreeShape.spike (.leaf .nil) (.leaf .nil)).spikes (⇑(M.rot⁻¹ * M.flip)) c =
      [c] := by simp [TreeShape.spikes]
  have hwalk : ∀ f, f ≠ f₀ → walk M (base f) = [base f] := fun f hf => by
    have : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 (h.disc_fixed hV hf).1
    exact congrArg (List.iterate (⇑(M.rot⁻¹ * M.flip)) (base f)) this
  refine ⟨⟨h.face_base, hY, ?_, ⟨trivial, trivial, hlast⟩, fun i hi => ?_, fun f hf => ?_, ?_,
    fun p => ?_⟩, fb', fa'⟩
  · refine (Function.IsPeriodicPt.minimalPeriod_le (show 0 < 4 by norm_num) ?_).antisymm ?_
    · show (⇑(M.rot⁻¹ * M.flip))^[4] c = c
      simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, s1, s2, s3, s4]
    · by_contra! hlt
      have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
        ((M.rot⁻¹ * M.flip).injective.mem_periodicPts c)
      have hper := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := c)
      have hcfb : c ≠ M.flip (base fb) := fun e => hcb
        ((congrArg M.vert e).trans (lb.trans h.vert_right))
      have hlt' : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) c < 4 := hlt
      interval_cases hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) c <;>
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, s1, s2, s3] at hper
      · exact hcfb hper.symm
      · exact M.flip_ne c hper
      · exact hflip.2 hper.symm
  · rw [hleaves] at hi
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [M.flip_flip, h.face_base, hwalk fb h.ne_right]
    · rw [List.mem_singleton.1 hi, M.flip_flip, h.face_base, hwalk fa h.ne_left]
  · rw [hleaves]
    rcases (h.face_cases f).resolve_left hf with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by
        rw [M.flip_flip, h.face_base]⟩
    · exact ⟨_, List.mem_cons_self, by rw [M.flip_flip, h.face_base]⟩
  · rw [hspikes]
    exact List.nodup_singleton _
  · rw [hspikes, List.map_singleton, List.mem_singleton]
    exact ⟨fun e e' => hcb (e'.symm.trans e), (hV p).resolve_left⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]

/-- **A cut annulus has the values of two loops joined by an edge**, naturally in the colours of
its two discs. -/
theorem exists_treeSphere
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (h : IsCutAnnulus M base fa fb f₀) (o : Orientation M) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (o₁ : Orientation M₁) (base₁ : F₁ → D₁) (φ : F₁ → F) (g : F₁),
      Function.Bijective φ ∧ φ g = f₀ ∧
      φ (M₁.face (M₁.flip ((M₁.rot⁻¹ * M₁.flip) (base₁ g)))) = fb ∧
      φ (M₁.face (M₁.flip ((M₁.rot⁻¹ * M₁.flip) (M₁.flip (base₁ g))))) = fa ∧
      (∀ Y : F → Option (Center C), Y f₀ = none →
        IsTreeSphere M₁ base₁ (fun f => Y (φ f)) g (.spike (.leaf .nil) (.leaf .nil))) ∧
      NaturallyEquivalentNets k C M o base M₁ o₁ base₁ φ {f₀} := by
  have : Finite V := Finite.of_surjective M.vert M.vert_surjective
  induction hn : Nat.card V using Nat.strong_induction_on generalizing D V E F with
  | _ n ih =>
  by_cases hV : ∀ p, p = M.vert (base f₀) ∨ p = M.vert (M.flip (base f₀))
  · refine ⟨D, V, E, F, ‹_›, M, o, base, id, f₀, Function.bijective_id, rfl, ?_⟩
    exact ⟨(h.isTreeSphere (C := C) hV (Y := fun _ => none) rfl).2.1,
      (h.isTreeSphere (C := C) hV (Y := fun _ => none) rfl).2.2,
      fun Y hY => (h.isTreeSphere hV hY).1, naturallyEquivalentNets_reorient o {f₀}⟩
  push Not at hV
  obtain ⟨p, hpa, hpb⟩ := hV
  obtain ⟨d, rfl⟩ := M.vert_surjective p
  obtain ⟨hne, hnf⟩ := h.rot_ne_and_rot_ne_flip hpa hpb
  obtain ⟨D', V', E', F', _, M', ι, he⟩ :=
    M.exists_isVertexErasure (h.valency_two hpa hpb) hne hnf
  have hkeep : ∀ f : F', ∃ x, ι x = base (he.faceEquiv f) := fun f => by
    have hvd : M.vert (base (he.faceEquiv f)) ≠ M.vert d := fun e =>
      (h.vert_base (he.faceEquiv f)).elim (fun e' => hpa (e.symm.trans e'))
        fun e' => hpb (e.symm.trans e')
    exact he.exists_eq (fun e => hvd (congrArg M.vert e))
      fun e => hvd ((congrArg M.vert e).trans (M.vert_rot_eq d))
  choose base' hb' using hkeep
  have h' := h.eraseVertex he hpa hpb fun f => (hb' f).symm
  have hφ : (fun f' => M.face (ι (base' f'))) = he.faceEquiv :=
    funext fun f' => (congrArg M.face (hb' f')).trans (h.face_base _)
  obtain ⟨o'⟩ := nonempty_orientation M'
  have : Finite V' := Finite.of_surjective M'.vert M'.vert_surjective
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, φ, g, hbij, hg, hgb, hga, hT, hN⟩ :=
    ih (Nat.card V') (by have := he.card_vert; omega) h' o' this rfl
  have hbase : ∀ f', base (M.face (ι (base' f'))) = ι (base' f') := fun f' =>
    (congrArg base (congrFun hφ f')).trans (hb' f').symm
  have hstep := (naturallyEquivalentNets_reorient (k := k) (C := C) (M := M) (o := o)
    (base := base) (liftOrientation he o') ({f₀} : Set F)).trans
    (naturallyEquivalentNets_eraseVertex hdim he (liftOrientation_apply he o') hbase
      h'.face_base _)
  have hS : (id ∘ fun f' => M.face (ι (base' f'))) ⁻¹' {f₀} = {he.faceEquiv.symm f₀} := by
    ext f'
    simp [hφ, Equiv.eq_symm_apply]
  refine ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, o₁, base₁, he.faceEquiv ∘ φ, g,
    he.faceEquiv.bijective.comp hbij, ?_, ?_, ?_, fun Y hY => ?_, ?_⟩
  · rw [Function.comp_apply, hg, Equiv.apply_symm_apply]
  · rw [Function.comp_apply, hgb, Equiv.apply_symm_apply]
  · rw [Function.comp_apply, hga, Equiv.apply_symm_apply]
  · exact hT (fun f' => Y (he.faceEquiv f')) (by rwa [Equiv.apply_symm_apply])
  · have := hstep.trans (ψ := φ) (hS ▸ hN)
    simpa only [Function.id_comp, hφ] using this

end IsCutAnnulus

end ShortProofs.TuraevViroExtended
