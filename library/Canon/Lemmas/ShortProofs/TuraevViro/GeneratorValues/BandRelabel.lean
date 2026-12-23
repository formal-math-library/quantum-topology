/-
The functionals of a band along an isomorphism of cell decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandFunctional
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.IsoValue
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelState

/-!
# The functionals of a band along an isomorphism

An isomorphism of cell decompositions that keeps the orientations and the first sides and carries
one band to another carries the decompositions cut along the spines to each other.  So it carries
the functionals of the one band to those of the other.

## Main results

* `IsCutRim.cutScalar_relabel`: the scalar of the cells inside a spine.
* `state_tprod_of_agree`: the states, when orientations and first sides agree.
* `IsBandIn.bandFunctional_state`: the functionals.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (CellRelabel discHollow eqToHom_congr_family)
open scoped TensorProduct

variable {D V E F D' V' E' F' Rm : Type t} [Finite D] [Finite D'] [Finite Rm]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} (R : CellRelabel M M')
  {A : Set F} {A' : Set F'} {Γ : Set E} {Γ' : Set E'} {j : Rm → D} {j' : Rm → D'}
  {ν : Equiv.Perm Rm} (h : IsCutRim M A Γ j ν) (h' : IsCutRim M' A' Γ' j' ν)
  (hA : ∀ f, f ∈ A ↔ R.face f ∈ A') (hΓ : ∀ e, e ∈ Γ ↔ R.edge e ∈ Γ')
  (hj : ∀ b, R.dart (j b) = j' b)

/-- The darts of the two cut decompositions. -/
def cutRelabel : CutDart M A Rm ≃ CutDart M' A' Rm :=
  Equiv.sumCongr (R.dart.subtypeEquiv fun d => (hA _).trans (by rw [R.map_face])) (Equiv.refl Rm)

include hj in
omit [Finite Rm] in
/-- The darts below correspond. -/
theorem cutProj_cutRelabel (x : CutDart M A Rm) :
    cutProj M' A' j' (cutRelabel R hA x) = R.dart (cutProj M A j x) := by
  rcases x with d | b
  · rfl
  · show M'.flip (j' b) = R.dart (M.flip (j b))
    rw [R.map_flip, hj]

omit [Finite Rm] in
/-- The next sides correspond. -/
theorem cutStep_cutRelabel (x : CutDart M A Rm) :
    cutRelabel R hA (cutStep M A ν x) = cutStep M' A' ν (cutRelabel R hA x) := by
  rcases x with d | b
  · refine congrArg Sum.inl (Subtype.ext ?_)
    show R.dart ((M.rot⁻¹ * M.flip) d.1) = (M'.rot⁻¹ * M'.flip) (R.dart d.1)
    exact equiv_next R.map_rot R.map_flip d.1
  · rfl

namespace IsCutRim

include hΓ hj in
omit [Finite Rm] in
/-- The other ends correspond. -/
theorem cutFlip_cutRelabel (x : CutDart M A Rm) :
    cutRelabel R hA (h.cutFlip x) = h'.cutFlip (cutRelabel R hA x) := by
  rcases x with d | b
  · by_cases e : M.edge d.1 ∈ Γ
    · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨d.2, e⟩
      rw [h.cutFlip_inl_rim hb]
      exact (h'.cutFlip_inl_rim ((hj b).symm.trans (congrArg R.dart hb))).symm
    · rw [h.cutFlip_inl_inner e]
      refine Eq.trans ?_ (h'.cutFlip_inl_inner fun he =>
        e ((hΓ _).2 (by rwa [R.map_edge]))).symm
      exact congrArg Sum.inl (Subtype.ext (R.map_flip d.1))
  · exact congrArg Sum.inl (Subtype.ext (hj b))

include hΓ hj in
/-- The turns correspond. -/
theorem rot_cutRelabel (x : CutDart M A Rm) :
    cutRelabel R hA (h.cutMap.rot x) = h'.cutMap.rot (cutRelabel R hA x) := by
  obtain ⟨y, rfl⟩ := (cutStep M A ν).surjective x
  show cutRelabel R hA (h.cutFlip ((cutStep M A ν)⁻¹ (cutStep M A ν y))) =
    h'.cutFlip ((cutStep M' A' ν)⁻¹ (cutRelabel R hA (cutStep M A ν y)))
  rw [cutStep_cutRelabel, Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, h.cutFlip_cutRelabel R h' hA hΓ hj]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  (ho : ∀ d, o.1 d = o'.1 (R.dart d)) (hb : ∀ f, R.dart (base.1 f) = base'.1 (R.face f))
  {X : E → C} {X' : E' → C} (hX : ∀ e, X e = X' (R.edge e))

include hA hΓ hj ho hb hX in
/-- **The scalar of the cells inside a spine along an isomorphism.** -/
theorem cutScalar_relabel (hs : h.IsCutSphere k C o base) (hs' : h'.IsCutSphere k C o' base')
    {b₀ : Rm} (hv : M'.vert (j' b₀) ≠ M'.vert (M'.flip (j' b₀)))
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f)
    (χ' : ∀ f, 𝟙_ C ⟶ boundaryWord M' o' base'.1 X' f)
    (hχ : ∀ f ∈ A, ∀ e, χ f = χ' (R.face f) ≫ eqToHom e)
    (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) (g' : ∀ q, 𝟙_ C ⟶ h'.rootWord o' base' X' q)
    (hg : ∀ q e, g q = g' q ≫ eqToHom e) :
    h.cutScalar o base hs X χ g = h'.cutScalar o' base' hs' X' χ' g' := by
  let ε := cutRelabel (Rm := Rm) R hA
  have hX' : ∀ x, X (h.cutEdge (h.cutMap.edge x)) = X' (h'.cutEdge (h'.cutMap.edge (ε x))) :=
    fun x => by rw [cutEdge_edge, cutEdge_edge, cutProj_cutRelabel R hA hj, hX, R.map_edge]
  let fm : {f : F // f ∈ A} ⊕ Quotient (Equiv.Perm.SameCycle.setoid ν) →
      {f : F' // f ∈ A'} ⊕ Quotient (Equiv.Perm.SameCycle.setoid ν) :=
    Sum.map (fun f => ⟨R.face f.1, (hA f.1).1 f.2⟩) id
  have hfm : ∀ x, h'.cutMap.face (ε x) = fm (h.cutMap.face x) := by
    rintro (d | b)
    · exact congrArg Sum.inl (Subtype.ext (R.map_face d.1).symm)
    · rfl
  have hbase : ∀ f, ε ((h.cutBase base).1 f) = (h'.cutBase base').1 (fm f) := by
    rintro (f | q)
    · exact congrArg Sum.inl (Subtype.ext (hb f.1))
    · rfl
  refine Eq.trans ?_ (sphereValue_mk_of_equiv (ε := ε) (d := Sum.inl ⟨j' b₀, h'.face_rim b₀⟩)
    (X' := fun e => X (h.cutEdge e)) (fm := fm) (h'.cutBase base').2 (h.cutBase base).2 (h.rot_cutRelabel R h' hA hΓ hj)
    (h.cutFlip_cutRelabel R h' hA hΓ hj)
    (fun x => (ho _).trans (congrArg o'.1 (cutProj_cutRelabel R hA hj x).symm)) hX' hfm hbase
    (fun e => hv ?_) ?_ hs' hs (h'.cutVertices o' base' X' χ' g')).symm
  · refine congrArg (sphereValue hs) (congrArg _ (funext ?_))
    rintro (f | q)
    · simp only [cutVertices, fm, Sum.map_inl]
      rw [hχ f.1 f.2 (listObj_eq_of_map (leg_map (fun d => ho d) fun d => (hX _).trans
        (congrArg X' (R.map_edge d))) ((map_walk_equiv R.map_rot R.map_flip _).trans
          (congrArg (walk M') (hb f.1)))).symm]
      exact (comp_eqToHom_trans _ _ _).trans (comp_eqToHom_trans _ _ _).symm
    · simp only [cutVertices, fm, Sum.map_inr, id_eq]
      exact hg q _
  · exact (h'.vert_cutProj_eq e).trans (congrArg M'.vert (h'.cutProj_cutFlip _))
  · show h'.cutMap.face _ ≠ h'.cutMap.face (h'.cutFlip (.inl ⟨j' b₀, h'.face_rim b₀⟩))
    rw [h'.cutFlip_inl_rim rfl]
    exact Sum.inl_ne_inr

end IsCutRim

section State

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Y' : F' → Option (Center C)}
  (hY : ∀ f, Y f = Y' (R.face f)) (ho : ∀ d, o.1 d = o'.1 (R.dart d))
  (hb : ∀ f, R.dart (base.1 f) = base'.1 (R.face f))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

include ho hb hY in
omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The words of corresponding 2-cells. -/
theorem discWord_relabel (L : E' → SimpleClass C) (f : F) :
    discWord (Y' (R.face f)) (boundaryWord M' o' base'.1 (fun e => (L e).out) (R.face f)) =
      discWord (Y f) (boundaryWord M o base.1 (fun e => (L (R.edge e)).out) f) :=
  congrArg₂ discWord (hY f).symm (listObj_eq_of_map (P' := leg M o fun e => (L (R.edge e)).out)
    (leg_map (fun d => ho d) fun d => congrArg (fun e => (L e).out) (R.map_edge d))
    ((map_walk_equiv R.map_rot R.map_flip _).trans (congrArg (walk M') (hb f)))).symm

include ho in
omit [IsSpherical C] in
/-- **The states along an isomorphism that keeps orientations and first sides.** -/
theorem state_tprod_of_agree (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (L : E' → SimpleClass C)
    (x : ∀ f', 𝟙_ C ⟶ discWord (Y' f') (boundaryWord M' o' base'.1 (fun e => (L e).out) f')) :
    R.state k hY (fun f _ => hb f) r (discLabelIncl k M o base Y (fun e => L (R.edge e))
        (PiTensorProduct.tprod k fun f =>
          x (R.face f) ≫ eqToHom (discWord_relabel R hY ho hb L f))) =
      discLabelIncl k M' o' base' Y' L (PiTensorProduct.tprod k x) := by
  have hA : ∀ e, agree M o (R.pullOrientation o') e = true := fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [← beq_eq_agree]
    exact beq_iff_eq.2 (ho d)
  refine R.state_tprod k hY (fun f _ => hb f) r hr (L := L)
    (fun e => reverseLabel_of_agree k M o _ _ (hA e))
    (TuraevViro.Excision.outIso k o (R.pullOrientation o') fun e => L (R.edge e)) _ x fun f => ?_
  rw [R.vertexImage_of_agree k hY (fun f _ => hb f) _ _ (hb f) (fun d _ => ho d)
    (fun d _ H => TuraevViro.Excision.outIso_of_agree k o _ _ (hA _) H)
    (discWord_relabel R hY ho hb L f).symm]
  simp

variable {ι : Type*} [Fintype ι] {S : BandShape C Rm ι} {disc : ι → F} {disc' : ι → F'}

include ho hj hΓ in
omit [IsSpherical C] in
/-- **The functionals of a band along an isomorphism.** -/
theorem IsBandIn.bandFunctional_state (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (h : IsBandIn S M o base Y Γ j disc) (h' : IsBandIn S M' o' base' Y' Γ' j' disc')
    (hdisc : ∀ i, R.face (disc i) = disc' i)
    (hs : h.cutRim.IsCutSphere k C o base) (hs' : h'.cutRim.IsCutSphere k C o' base')
    {b₀ : Rm} (hv : M'.vert (j' b₀) ≠ M'.vert (M'.flip (j' b₀)))
    (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q)
    (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) (w : k) :
    h'.bandFunctional hs' g θ r.1 w ∘ₗ (R.state k hY (fun f _ => hb f) r).toLinearMap =
      h.bandFunctional hs g θ r.1 w := by
  suffices key : h'.bandFunctional hs' g θ r.1 w =
      h.bandFunctional hs g θ r.1 w ∘ₗ (R.state k hY (fun f _ => hb f) r).symm.toLinearMap from
    LinearMap.ext fun x => by
      rw [key, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine discLabelIncl_hom_ext k M' o' base' Y' fun L y => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    refine congrArg (c • ·) ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← state_tprod_of_agree R hY ho hb r hr L x,
      LinearEquiv.symm_apply_apply, state_tprod_of_agree R hY ho hb r hr L x,
      h'.bandFunctional_tprod, h.bandFunctional_tprod]
    have hlam : (rimColour M j fun e => (L (R.edge e)).out) =
        rimColour M' j' fun e => (L e).out := funext fun b => by
      show (L (R.edge (M.edge (M.flip (j b))))).out = (L (M'.edge (M'.flip (j' b)))).out
      rw [R.map_edge, R.map_flip, hj]
    have hg : ∀ (lam lam' : Rm → C) (hl : lam = lam') (q) {Z Z' : C} (p : _ = Z) (p' : _ = Z')
        (e : Z' = Z), g lam q ≫ eqToHom p = (g lam' q ≫ eqToHom p') ≫ eqToHom e := by
      rintro lam _ rfl q Z Z' p p' e
      simp
    have hθ : ∀ (lam lam' : Rm → C) (hl : lam = lam') (i) (φ : 𝟙_ C ⟶ S.discObj lam i),
        θ lam i φ = θ lam' i (φ ≫ eqToHom (by rw [hl])) := by
      rintro lam _ rfl i φ
      simp
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_))
    · have hedge : ∏ᶠ e ∈ Γᶜ, r.1 (L (R.edge e)) = ∏ᶠ e ∈ Γ'ᶜ, r.1 (L e) :=
        finprod_mem_eq_of_bijOn R.edge ⟨fun e he => fun h => he ((hΓ e).2 h),
          R.edge.injective.injOn, fun e he => ⟨R.edge.symm e,
            fun h => he (by simpa using (hΓ _).1 h), by simp⟩⟩ fun _ _ => rfl
      have hcard : Nat.card {x : V // ∀ b, M.vert (j b) ≠ x} =
          Nat.card {x : V' // ∀ b, M'.vert (j' b) ≠ x} :=
        Nat.card_congr (R.vert.subtypeEquiv fun x => forall_congr' fun b => not_congr (by
          rw [← hj, ← R.map_vert, R.vert.apply_eq_iff_eq]))
      rw [bandWeight, bandWeight, hedge, hcard]
    · refine (IsCutRim.cutScalar_relabel R h.cutRim h'.cutRim
        (fun f => by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hY]) hΓ hj ho hb (fun _ => rfl) hs hs'
        hv _ _ (fun f hf e => ?_) _ _ fun q e => hg _ _ hlam q _ _ e).symm
      have hf' : Y' (R.face f) = none := (hY f).symm.trans hf
      simp only [discHollow, dif_pos (show Y f = none from hf), dif_pos hf', Category.assoc,
        eqToHom_trans]
    · rw [hθ _ _ hlam i]
      refine congrArg (θ _ i) ?_
      rw [← eqToHom_congr_family x (hdisc i) ((congrArg (fun f => discWord (Y' f)
        (boundaryWord M' o' base'.1 (fun e => (L e).out) f)) (hdisc i)).trans (h'.discObj_eq _ i))]
      simp only [Category.assoc, eqToHom_trans]
  | add x y hx hy => simp only [map_add, hx, hy]

end State

end ShortProofs.TuraevViroExtended
