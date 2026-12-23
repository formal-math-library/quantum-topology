/-
Bands pulled back along an isomorphism of cell decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandRelabelling
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.NetRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineTransport
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeNetMoves

/-!
# Bands pulled back along isomorphisms

An isomorphism of cell decompositions that keeps orientations and first sides pulls a band back to
a band of the same shape, with the same functional on renamed coloured graphs.

## Main results

* `hasSphereValue_of_equiv`: sphere values along isomorphisms.
* `IsBandIn.exists_pullback`: **the band and its functional.**
* `IsBandIn.exists_pullback_tube`: the same under a tube between two discs.
* `IsBandIn.exists_pullback_state`: the same on states, the first sides of the 2-cells without
  colour free.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open TuraevViro.Excision (CellRelabel leftDualColours)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'}

/-- Isomorphic decompositions with an edge that can be erased have sphere values together. -/
theorem hasSphereValue_of_equiv (ε : D' ≃ D) (hrot : ∀ x, ε (M'.rot x) = M.rot (ε x))
    (hflip : ∀ x, ε (M'.flip x) = M.flip (ε x)) {o : Orientation M} {o' : Orientation M'}
    {base : F → D} {base' : F' → D'} (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) {d : D} (hv : M.vert d ≠ M.vert (M.flip d))
    (hf : M.face d ≠ M.face (M.flip d)) (h : HasSphereValue k C M o base) :
    HasSphereValue k C M' o' base' := by
  obtain ⟨D₀, V₀, E₀, F₀, _, M₀, ι, he⟩ := M.exists_isEdgeErasure hv hf
  obtain ⟨⟨o₀⟩, ⟨b₀, hb₀⟩⟩ := nonempty_orientation_and_firstSides M₀
  have he' := he.of_equiv hrot hflip
  have hc := eraseCompatible_split_merged he hb₀ o
  have hc' := eraseCompatible_split_merged he' hb₀ o'
  have h₁ := (hasSphereValue_choices_iff k o
    fun f => (hbase f).trans (face_splitFirstSide he hb₀ f).symm).1 h
  have h₂ := (hasSphereValue_eraseEdge_iff hc).1 h₁
  refine (hasSphereValue_choices_iff k o'
    fun f => (face_splitFirstSide he' hb₀ f).trans (hbase' f).symm).1
    ((hasSphereValue_eraseEdge_iff hc').2 ((hasSphereValue_choices_iff k _ fun f => ?_).1 h₂))
  rw [face_mergedFirstSide he hb₀, face_mergedFirstSide he' hb₀]

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C] (R : CellRelabel M M')
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
/-- **A band pulled back along an isomorphism, with its functional.** -/
theorem IsBandIn.exists_pullback (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hY : ∀ f, Y f = Y' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hb : ∀ f, R.dart (base.1 f) = base'.1 (R.face f)) {Rm : Type t} [Finite Rm] {κ : Type*}
    [Fintype κ] {S : BandShape C Rm κ} {Γ' : Set E'} {j' : Rm → D'} {disc' : κ → F'}
    (h' : IsBandIn S M' o' base' Y' Γ' j' disc') (hs' : h'.cutRim.IsCutSphere k C o' base')
    {b₀ : Rm} (hv : M'.vert (j' b₀) ≠ M'.vert (M'.flip (j' b₀))) :
    ∃ (j : Rm → D) (disc : κ → F) (h : IsBandIn S M o base Y (R.edge ⁻¹' Γ') j disc)
      (hs : h.cutRim.IsCutSphere k C o base),
      (∀ b, R.dart (j b) = j' b) ∧ (∀ i, R.face (disc i) = disc' i) ∧
        ∀ g θ w (x : extendedSpace k C M o base.1 (leftDualColours Y)),
          h'.bandNet hs' g θ r w (relabelNet R (Z := leftDualColours Y) (Z' := leftDualColours Y')
              (fun f => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C)
                from y).map fun Z => (ᘁZ : DrinfeldCenter C)) (hY f)) ho hb k x) =
            h.bandNet hs g θ r w x := by
  have hrot' : ∀ x, R.dart.symm (M'.rot x) = M.rot (R.dart.symm x) := fun x => by
    rw [R.dart.symm_apply_eq, R.map_rot, Equiv.apply_symm_apply]
  have hflip' : ∀ x, R.dart.symm (M'.flip x) = M.flip (R.dart.symm x) := fun x => by
    rw [R.dart.symm_apply_eq, R.map_flip, Equiv.apply_symm_apply]
  have hedge : ∀ x, M.edge (R.dart.symm x) ∈ R.edge ⁻¹' Γ' ↔ M'.edge x ∈ Γ' := fun x => by
    rw [Set.mem_preimage, R.map_edge, Equiv.apply_symm_apply]
  have hface : ∀ x, Y (M.face (R.dart.symm x)) = Y' (M'.face x) := fun x => by
    rw [hY, R.map_face, Equiv.apply_symm_apply]
  have hiter : ∀ (n : ℕ) x, M.rot^[n] (R.dart.symm x) = R.dart.symm (M'.rot^[n] x) := fun n x =>
    ((Function.Semiconj.iterate_right (fun x => hrot' x) n) x).symm
  have hg : IsSpineMap M' {f | Y' f = none} Γ' M {f | Y f = none} (R.edge ⁻¹' Γ') R.dart.symm :=
    { edge_mem := fun d hd => (hedge d).2 hd
      injOn := fun d d' _ _ e => R.dart.symm.injective e
      surj := fun d hd => ⟨R.dart d, by rwa [← R.map_edge], R.dart.symm_apply_apply d⟩
      flip_eq := fun d _ => hflip' d
      face_mem_iff := fun d _ => by simp only [Set.mem_ofPred_eq, hface]
      turn := fun d n _ _ hmin => ⟨n, hiter _ d, fun m hm => by
        rw [hiter, hedge]; exact hmin m hm⟩ }
  have h : IsBandIn S M o base Y (R.edge ⁻¹' Γ') (R.dart.symm ∘ j') (R.face.symm ∘ disc') := by
    refine h'.map_spine hg (fun d hd => ?_) (fun d _ => by rw [ho, Equiv.apply_symm_apply])
      (R.face.symm.injective.comp h'.disc_injective) (fun i => ?_) (fun f hf => ?_) fun i => ?_
    · rw [← R.dart.symm_apply_apply d, hface]
      exact h'.cutRim.face_mem _ fun e => hd (by rwa [← R.dart.symm_apply_apply d, hedge])
    · rw [Function.comp_apply, hY, Equiv.apply_symm_apply, h'.colour_eq]
    · obtain ⟨i, hi⟩ := h'.exists_disc (R.face f) (hY f ▸ hf)
      exact ⟨i, R.face.symm_apply_eq.2 hi⟩
    · rw [Function.comp_apply, eq_comm, R.dart.symm_apply_eq, hb, Equiv.apply_symm_apply]
  have hA : ∀ f, f ∈ {f | Y f = none} ↔ R.face f ∈ {f | Y' f = none} := fun f => by
    simp only [Set.mem_ofPred_eq, hY]
  have hj : ∀ b, R.dart ((R.dart.symm ∘ j') b) = j' b := fun b => R.dart.apply_symm_apply _
  have hΓ : ∀ e, e ∈ R.edge ⁻¹' Γ' ↔ R.edge e ∈ Γ' := fun _ => Iff.rfl
  have hs : h.cutRim.IsCutSphere k C o base := by
    refine hasSphereValue_of_equiv (cutRelabel (Rm := Rm) R hA)
      (h.cutRim.rot_cutRelabel R h'.cutRim hA hΓ hj)
      (h.cutRim.cutFlip_cutRelabel R h'.cutRim hA hΓ hj) (h'.cutRim.cutBase base').2
      (h.cutRim.cutBase base).2 (d := Sum.inl ⟨j' b₀, h'.cutRim.face_rim b₀⟩) (fun e => hv ?_) ?_
      hs'
    · exact (h'.cutRim.vert_cutProj_eq e).trans (congrArg M'.vert (h'.cutRim.cutProj_cutFlip _))
    · show h'.cutRim.cutMap.face _ ≠
        h'.cutRim.cutMap.face (h'.cutRim.cutFlip (.inl ⟨j' b₀, h'.cutRim.face_rim b₀⟩))
      rw [h'.cutRim.cutFlip_inl_rim rfl]
      exact Sum.inl_ne_inr
  refine ⟨_, _, h, hs, hj, fun i => R.face.apply_symm_apply _, fun g θ w x => ?_⟩
  obtain ⟨y, rfl⟩ := (stateNetEquiv k M o base Y r).surjective x
  rw [← stateNetEquiv_state R r hY ho hb hr]
  simp only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (IsBandIn.bandFunctional_state R hΓ hj hY ho hb r hr h h'
    (fun i => R.face.apply_symm_apply _) hs hs' hv g θ w) y

omit [IsSpherical C] in
open Classical in
/-- **A band pulled back on states**: only the first sides of the coloured 2-cells have to agree. -/
theorem IsBandIn.exists_pullback_state (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hY : ∀ f, Y f = Y' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hb : ∀ f, Y f ≠ none → R.dart (base.1 f) = base'.1 (R.face f)) {Rm : Type t} [Finite Rm]
    {κ : Type*} [Fintype κ] {S : BandShape C Rm κ} {Γ' : Set E'} {j' : Rm → D'} {disc' : κ → F'}
    (h' : IsBandIn S M' o' base' Y' Γ' j' disc') (hs' : h'.cutRim.IsCutSphere k C o' base')
    {b₀ : Rm} (hv : M'.vert (j' b₀) ≠ M'.vert (M'.flip (j' b₀))) :
    ∃ (j : Rm → D) (disc : κ → F) (h : IsBandIn S M o base Y (R.edge ⁻¹' Γ') j disc)
      (hs : h.cutRim.IsCutSphere k C o base),
      (∀ b, R.dart (j b) = j' b) ∧ (∀ i, R.face (disc i) = disc' i) ∧
        ∀ g θ w (x : extendedStateSpace k C M o base Y),
          h'.bandFunctional hs' g θ r.1 w (R.state k hY hb r x) =
            h.bandFunctional hs g θ r.1 w x := by
  let b'' : {b : F' → D' // ∀ f, M'.face (b f) = f} :=
    ⟨fun f => R.dart (base.1 (R.face.symm f)), fun f => by
      rw [← R.map_face, base.2, Equiv.apply_symm_apply]⟩
  have hb'' : ∀ f, Y' f ≠ none → base'.1 f = b''.1 f := fun f hf => by
    obtain ⟨f, rfl⟩ := R.face.surjective f
    show base'.1 (R.face f) = R.dart (base.1 (R.face.symm (R.face f)))
    rw [R.face.symm_apply_apply, hb f (by rwa [hY])]
  have h'' := h'.rebase hb''
  have hs'' : h''.cutRim.IsCutSphere k C o' b'' := h'.cutRim.isCutSphere_rebase hs'
  obtain ⟨j, disc, h, hs, hj, hdisc, -⟩ := h''.exists_pullback R r hr hY ho
    (fun f => by
      show R.dart (base.1 f) = R.dart (base.1 (R.face.symm (R.face f)))
      rw [R.face.symm_apply_apply]) hs'' hv
  exact ⟨j, disc, h, hs, hj, hdisc, fun g θ w x => IsBandIn.bandFunctional_relabelling r R hY hb hr
    (fun _ => Iff.rfl) hj (fun d _ => ho d) h h' hdisc hs hs' hv g θ w x⟩

omit [IsSpherical C] in
/-- **A band on a tube pulled back along an isomorphism below the tube.** -/
theorem IsBandIn.exists_pullback_tube (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hY : ∀ a, Y a = Y' (R.face a)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
    (hb : ∀ a, R.dart (base.1 a) = base'.1 (R.face a)) {f g : F} (h : f ≠ g) {f' g' : F'}
    (h' : f' ≠ g') (hbf : R.dart (base.1 f) = base'.1 f') (hbg : R.dart (base.1 g) = base'.1 g')
    {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂) (hf' : Y' f' = some z₁)
    (hg' : Y' g' = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C)) {Rm : Type t} [Finite Rm] {κ : Type*}
    [Fintype κ] {S : BandShape C Rm κ} {Γ' : Set (E' ⊕ PUnit.{t + 1})} {j' : Rm → D' ⊕ Bool}
    {disc' : κ → {a : F' // a ≠ g'}}
    (hh : IsBandIn S (tubeMap M' base' h') (tubeOrientation base' o' h') (tubeBase M' base' h')
      (tubeColours f' g' Y') Γ' j' disc')
    (hs' : hh.cutRim.IsCutSphere k C _ _) {b₀ : Rm}
    (hv : (tubeMap M' base' h').vert (j' b₀) ≠
      (tubeMap M' base' h').vert ((tubeMap M' base' h').flip (j' b₀))) :
    ∃ (Γ₁ : Set (E ⊕ PUnit.{t + 1})) (j : Rm → D ⊕ Bool) (disc : κ → {a : F // a ≠ g})
      (h₁ : IsBandIn S (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y) Γ₁ j disc) (hs : h₁.cutRim.IsCutSphere k C _ _),
      (∀ z, (tubeMap M base h).edge z ∈ Γ₁ ↔
        (tubeMap M' base' h').edge (Sum.map R.dart id z) ∈ Γ') ∧
        (∀ b, Sum.map R.dart id (j b) = j' b) ∧
        ∀ p θ w (x : extendedSpace k C M o base.1 (leftDualColours Y)),
          hh.bandNet hs' p θ r w (tubeNet o' h' Y' k hf' hg' π r
            (relabelNet R (Z := leftDualColours Y) (Z' := leftDualColours Y')
              (fun a => congrArg (fun y : Option (Center C) => (show Option (DrinfeldCenter C)
                from y).map fun Z => (ᘁZ : DrinfeldCenter C)) (hY a)) ho hb k x)) =
            h₁.bandNet hs p θ r w (tubeNet o h Y k hf hg π r x) := by
  have hYt := R.tube_colours (C := C) h h' hbf hbg hY
  have hot : ∀ z, (tubeOrientation base o h).1 z =
      (tubeOrientation base' o' h').1 ((R.tube h h' hbf hbg).dart z) := by
    rintro (z | z)
    exacts [ho z, rfl]
  have hbt : ∀ a, (R.tube h h' hbf hbg).dart ((tubeBase M base h).1 a) =
      (tubeBase M' base' h').1 ((R.tube h h' hbf hbg).face a) := fun a =>
    congrArg Sum.inl (hb a.1)
  obtain ⟨j, disc, h₁, hs, hj, -, hval⟩ :=
    hh.exists_pullback (R.tube h h' hbf hbg) r hr hYt hot hbt hs' hv
  refine ⟨_, j, disc, h₁, hs, fun z => ?_, hj, fun p θ w x => ?_⟩
  · exact Iff.of_eq (congrArg (· ∈ Γ') ((R.tube h h' hbf hbg).map_edge z))
  · rw [← hval p θ w, relabelNet_tubeNet]

end ShortProofs.TuraevViroExtended

end
