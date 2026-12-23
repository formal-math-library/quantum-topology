/-
The functional of a band does not see an edge inside the band or the first sides of its cells.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandFunctional
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PlanValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingFlip

/-!
# The functional of a band and changes inside the band

The erasure of an edge off the spine between two ordinary 2-cells, and other first sides of the
ordinary 2-cells, leave the band as it is.  The functional of the band passes through both maps
of states, so two decompositions that differ inside the band by such steps read the states alike.

## Main results

* `IsBandIn.exists_erase`, `IsBandIn.of_erase`: the band after and before an erasure.
* `IsBandIn.bandFunctional_eraseEdgeState`, `IsBandIn.bandFunctional_rebaseState`,
  `IsBandIn.bandFunctional_colourCast`: the functional passes through the maps of states.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (discHollow discWord_of_eq_none discEraseVertex eraseEdgeState
  eraseEdgeState_tprod rebaseState rebaseState_tprod discWordTurn discWordTurn_of_eq
  eqToHom_congr_family)
open scoped TensorProduct

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F Rm : Type t} [Finite D] [Finite Rm] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base base' : {b : F → D // ∀ f, M.face (b f) = f}} {A : Set F} {Γ : Set E} {j : Rm → D}
  {ν : Equiv.Perm Rm}

/-- The scalar of the cells inside a spine read from other first sides. -/
theorem IsCutRim.cutScalar_rebase (h : IsCutRim M A Γ j ν) (hs : h.IsCutSphere k C o base)
    (hs' : h.IsCutSphere k C o base') (X : E → C)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) :
    h.cutScalar o base hs X χ g =
      h.cutScalar o base' hs' X
        (fun f => turnWalk M (leg M o X) ((base.2 f).trans (base'.2 f).symm) (χ f))
        (fun q => g q) := by
  refine (sphereValue_mk_rebase
    (fun f => ((h.cutBase base).2 f).trans ((h.cutBase base').2 f).symm) hs hs' _ _).trans
    (congrArg (sphereValue hs') (congrArg _ (funext ?_)))
  rintro (⟨f, hf⟩ | q)
  · have key := turnWalk_map (M' := h.cutMap) (M := M) (ι := cutProj M A j)
      (A := leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e)) (B := leg M o X)
      (fun _ => rfl)
      (a := .inl ⟨base.1 f, (base.2 f).symm ▸ hf⟩) (a' := .inl ⟨base'.1 f, (base'.2 f).symm ▸ hf⟩)
      (congrArg Sum.inl (Subtype.ext ((base.2 f).trans (base'.2 f).symm)))
      ((base.2 f).trans (base'.2 f).symm) (h.map_walk_cutMap _) (h.map_walk_cutMap _)
      (h.cutVertices o base X χ g (.inl ⟨f, hf⟩))
    have hχ : h.cutVertices o base X χ g (.inl ⟨f, hf⟩) ≫
        eqToHom (h.boundaryWord_cutMap o base X ⟨f, hf⟩) = χ f := by
      simp [IsCutRim.cutVertices]
    rw [← cancel_mono (eqToHom (h.boundaryWord_cutMap o base' X ⟨f, hf⟩))]
    refine key.symm.trans ((congrArg _ hχ).trans ?_)
    exact ((comp_eqToHom_trans _ _ _).trans (Category.comp_id _)).symm
  · exact turnWalk_self _ _ _

/-- Having a sphere value does not depend on the first sides. -/
theorem IsCutRim.isCutSphere_rebase (h : IsCutRim M A Γ j ν) (hs : h.IsCutSphere k C o base) :
    h.IsCutSphere k C o base' :=
  (hasSphereValue_choices_iff k _
    fun f => ((h.cutBase base).2 f).trans ((h.cutBase base').2 f).symm).1 hs

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D}
  {d : D} {A' : Set F'} {Γ' : Set E'} {j' : Rm → D'} {o' : Orientation M'}
  {base₀ : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- Having a sphere value passes through the erasure of an edge off the spine. -/
theorem IsCutRim.isCutSphere_erase_iff (h : IsCutRim M A Γ j ν) (h' : IsCutRim M' A' Γ' j' ν)
    (hc : EraseCompatible M M' ι d o o' base.1 base₀.1) (hk : KeepsSpine hc.1 A Γ A' Γ')
    (hj : ∀ b, ι (j' b) = j b) :
    h.IsCutSphere k C o base ↔ h'.IsCutSphere k C o' base₀ :=
  hasSphereValue_eraseEdge_iff (h.eraseCompatible_cutMap h' hk hj hc)

end Scalar

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type t} [Finite Rm] {ι : Type*} {S : BandShape C Rm ι}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {emb : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Γ : Set E} {Γ' : Set E'} {j : Rm → D} {j' : Rm → D'} {disc : ι → F}
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}

namespace IsBandIn

section Erase

variable (hc : EraseCompatible M M' emb d o o' base.1 base'.1) {Y : F' → Option (Center C)}
  (hY : Y (hc.1.faceMap (M.face d)) = none)
  (h : IsBandIn S M o base (fun f => Y (hc.1.faceMap f)) Γ j disc)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
include hY in
/-- A disc is not the new 2-cell, and is the 2-cell under the first side of the one it becomes. -/
theorem face_emb_base {f : F} (hf : Y (hc.1.faceMap f) ≠ none) :
    emb (base'.1 (hc.1.faceMap f)) ≠ (M.rot⁻¹ * M.flip) d ∧
      M.face (emb (base'.1 (hc.1.faceMap f))) = f := by
  have hnew : emb (base'.1 (hc.1.faceMap f)) ≠ (M.rot⁻¹ * M.flip) d := fun hx =>
    hf (by rw [hc.eq_faceMap_of_new _ hx, hY])
  refine ⟨hnew, ?_⟩
  obtain ⟨x, rfl⟩ := M.face_surjective f
  have hd : x ≠ d := fun e => hf (by rw [e, hY])
  have hfd : x ≠ M.flip d := fun e => hf (by rw [e, hc.faceMap_face_flip, hY])
  obtain ⟨y, rfl⟩ := hc.1.exists_eq hd hfd
  refine ((hc.1.face_eq_iff _ _).1 (?_ :
    M'.face (base'.1 (hc.1.faceMap (M.face (emb y)))) = M'.face y)).resolve_right fun h2 => ?_
  · rw [base'.2, hc.1.faceMap_face]
  · rcases h2.2 with e | e
    · exact hf (by rw [← e, hY])
    · exact hf (by rw [← e, hc.faceMap_face_flip, hY])

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
include hY h in
theorem disc_not_new (i : ι) :
    emb (base'.1 (hc.1.faceMap (disc i))) ≠ (M.rot⁻¹ * M.flip) d ∧
      M.face (emb (base'.1 (hc.1.faceMap (disc i)))) = disc i :=
  face_emb_base hc hY (by rw [h.colour_eq i]; exact Option.some_ne_none _)

variable (hΓ : M.edge d ∉ Γ) (hΓ' : ∀ e, e ∈ Γ' ↔ hc.1.edgeMap e ∈ Γ)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
include hY hΓ hΓ' in
/-- An erasure between two ordinary 2-cells off the spine keeps the spine. -/
theorem keepsSpine : KeepsSpine hc.1 {f | Y (hc.1.faceMap f) = none} Γ {f | Y f = none} Γ' :=
  ⟨hΓ, hY, fun _ => Iff.rfl, hΓ'⟩

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
include hY h hΓ hΓ' in
/-- **The band after the erasure of an edge off the spine.** -/
theorem exists_erase :
    ∃ j' : Rm → D', (∀ b, emb (j' b) = j b) ∧
      IsBandIn S M' o' base' Y Γ' j' fun i => hc.1.faceMap (disc i) := by
  obtain ⟨j', hj, hr⟩ := h.cutRim.exists_erase (keepsSpine hc hY hΓ hΓ')
  refine ⟨j', hj, hr, fun b => ?_, fun i i' e => ?_, fun i => h.colour_eq i, fun f hf => ?_,
    fun i => ?_⟩
  · rw [hc.2.1, hc.1.flip_apply, hj, h.sign_eq]
  · apply h.disc_injective
    rw [← (disc_not_new hc hY h i).2, ← (disc_not_new hc hY h i').2]
    exact congrArg (fun f => M.face (emb (base'.1 f))) e
  · rw [← hc.faceMap_face_base' f] at hf ⊢
    obtain ⟨i, hi⟩ := h.exists_disc _ hf
    exact ⟨i, by rw [hi]⟩
  · refine List.map_injective_iff.2 hc.1.injective ?_
    rw [hc.map_walk_old _ (disc_not_new hc hY h i).1, (disc_not_new hc hY h i).2, List.map_map,
      ← h.side_eq i]
    exact List.map_congr_left fun b _ => by
      simp only [Function.comp_apply, hc.1.flip_apply, hj]

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
include hY hΓ hΓ' in
/-- **The band before the erasure of an edge off the spine.** -/
theorem of_erase (h' : IsBandIn S M' o' base' Y Γ' j' fun i => hc.1.faceMap (disc i)) :
    IsBandIn S M o base (fun f => Y (hc.1.faceMap f)) Γ (fun b => emb (j' b)) disc := by
  refine ⟨h'.cutRim.of_erase (keepsSpine hc hY hΓ hΓ'), fun b => ?_,
    fun i i' e => h'.disc_injective (congrArg hc.1.faceMap e), fun i => h'.colour_eq i,
    fun f hf => ?_, fun i => ?_⟩
  · rw [← hc.1.flip_apply, ← hc.2.1]
    exact h'.sign_eq b
  · obtain ⟨i, hi⟩ := h'.exists_disc _ hf
    refine ⟨i, ?_⟩
    rw [← (face_emb_base hc hY hf).2, ← hi]
    exact (face_emb_base hc hY (by rw [h'.colour_eq i]; exact Option.some_ne_none _)).2.symm
  · obtain ⟨hx, hi⟩ :=
      face_emb_base hc hY (f := disc i) (by rw [h'.colour_eq i]; exact Option.some_ne_none _)
    show _ = walk M (base.1 (disc i))
    rw [← hi, ← hc.map_walk_old _ hx, ← h'.side_eq i, List.map_map]
    exact List.map_congr_left fun b _ => (hc.1.flip_apply _).symm

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] in
include hΓ hΓ' in
/-- The weight before the erasure is the weight of the edge times the weight after it. -/
theorem bandWeight_erase (hj : ∀ b, emb (j' b) = j b) (r : SimpleClass C → k) (w : k)
    (l : E → SimpleClass C) :
    bandWeight Γ j M r w l =
      r (l (M.edge d)) * bandWeight Γ' j' M' r w fun e => l (hc.1.edgeMap e) := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have hset : Γᶜ = insert (M.edge d) (hc.1.edgeMap '' Γ'ᶜ) := by
    ext e
    refine ⟨fun he => ?_, ?_⟩
    · by_cases hed : e = M.edge d
      · exact Or.inl hed
      · obtain ⟨e', rfl⟩ : e ∈ Set.range hc.1.edgeMap := by
          rw [hc.1.range_edgeMap]
          exact hed
        exact Or.inr ⟨e', fun h' => he ((hΓ' e').1 h'), rfl⟩
    · rintro (rfl | ⟨e', he', rfl⟩)
      · exact hΓ
      · exact fun h' => he' ((hΓ' e').2 h')
  have hnot : M.edge d ∉ hc.1.edgeMap '' Γ'ᶜ := fun ⟨e', _, he'⟩ => by
    have : hc.1.edgeMap e' ∈ ({M.edge d} : Set E)ᶜ := by
      rw [← hc.1.range_edgeMap]
      exact ⟨e', rfl⟩
    exact this he'
  have hcard : Nat.card {x : V // ∀ b, M.vert (j b) ≠ x} =
      Nat.card {x : V' // ∀ b, M'.vert (j' b) ≠ x} :=
    (Nat.card_congr (hc.1.vertEquiv.subtypeEquiv fun x => forall_congr' fun b => by
      rw [← hj, ← hc.1.vertEquiv_vert]
      exact hc.1.vertEquiv.injective.ne_iff.symm)).symm
  simp only [bandWeight, hcard]
  rw [hset, finprod_mem_insert _ hnot (Set.toFinite _),
    finprod_mem_image hc.1.edgeMap_injective.injOn, mul_assoc]

variable (h' : IsBandIn S M' o' base' Y Γ' j' fun i => hc.1.faceMap (disc i))
  (hj : ∀ b, emb (j' b) = j b) [Fintype ι]
  (hs : h.cutRim.IsCutSphere k C o base) (hs' : h'.cutRim.IsCutSphere k C o' base')
  (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)

omit [IsSpherical C] in
include hY hΓ hΓ' hj in
/-- **The functional of a band passes through the erasure of an edge inside it.** -/
theorem bandFunctional_eraseEdgeState :
    (h'.bandFunctional hs' g θ r.1 w).comp
        (eraseEdgeState k hc Y hY r).toLinearMap =
      h.bandFunctional hs g θ r.1 w := by
  refine discLabelIncl_hom_ext k M o base _ fun l y => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine congrArg (c • ·) ?_
    rw [h.bandFunctional_tprod, eraseEdgeState_tprod, map_smul, h'.bandFunctional_tprod,
      bandWeight_erase hc hΓ hΓ' hj, smul_eq_mul, mul_assoc]
    have hlam : rimColour M' j' (fun e => (l (hc.1.edgeMap e)).out) =
        rimColour M j fun e => (l e).out := funext fun b => by
      rw [rimColour, rimColour, hc.1.edgeMap_edge, hc.1.flip_apply, hj]
    refine congrArg (fun x => r.1 (l (M.edge d)) * (_ * x)) (congrArg₂ (· * ·) ?_ ?_)
    · refine Eq.symm ((h.cutRim.cutScalar_eraseVertex h'.cutRim hc (keepsSpine hc hY hΓ hΓ') hj hs
        hs' _ _ _).trans ?_)
      have hg : (fun q => (g (rimColour M j fun e => (l e).out) q ≫
            eqToHom (h.rootObj_eq _ q)) ≫ eqToHom (h.cutRim.rootWord_eq h'.cutRim hc
              (keepsSpine hc hY hΓ hΓ') hj _ q)) =
          fun q => g (rimColour M' j' fun e => (l (hc.1.edgeMap e)).out) q ≫
            eqToHom (h'.rootObj_eq _ q) := funext fun q => by
        rw [comp_eqToHom_trans]
        exact eqToHom_congr_family (fun lam => g lam q) hlam.symm _ _
      rw [hg]
      refine h'.cutRim.cutScalar_congr hs' _ _ fun f (hf : Y f = none) => ?_
      simp only [discHollow, dif_pos hf, discEraseVertex]
      by_cases hx : emb (base'.1 f) = (M.rot⁻¹ * M.flip) d
      · rw [dif_pos hx, comp_eqToHom_trans, eqToHom_refl, Category.comp_id]
      · have hf' : Y (hc.1.faceMap (M.face (emb (base'.1 f)))) = none := by
          rwa [hc.faceMap_face_base']
        simp only [dif_neg hx, eraseVertex, discHollow]
        simp only [dif_pos hf', comp_eqToHom_trans]
    · refine Finset.prod_congr rfl fun i _ => ?_
      obtain ⟨hx, hi⟩ := disc_not_new hc hY h i
      simp only [discEraseVertex, dif_neg hx, comp_eqToHom_trans]
      have key : ∀ {lam lam' : Rm → C} (e : lam' = lam) {f : F} (hf : f = disc i) {W W' : C}
          (p : discWord (Y (hc.1.faceMap f)) (boundaryWord M o base.1 (fun e => (l e).out) f) =
            S.discObj lam' i)
          (p' : discWord (Y (hc.1.faceMap (disc i)))
            (boundaryWord M o base.1 (fun e => (l e).out) (disc i)) = S.discObj lam i),
          θ lam' i (ψ f ≫ eqToHom p) = θ lam i (ψ (disc i) ≫ eqToHom p') := by
        intro lam lam' e f hf W W' p p'
        subst e hf
        rfl
      exact key (W := 𝟙_ C) (W' := 𝟙_ C) hlam hi _ _
  | add x y hx hy => simp only [map_add, hx, hy]

end Erase

variable {Y : F → Option (Center C)} {base₂ : {b : F → D // ∀ f, M.face (b f) = f}}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Finite Rm] [Preadditive C]
  [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- The band read from other first sides of the ordinary 2-cells. -/
theorem rebase (h : IsBandIn S M o base Y Γ j disc)
    (hb : ∀ f, Y f ≠ none → base.1 f = base₂.1 f) : IsBandIn S M o base₂ Y Γ j disc :=
  { h with
    side_eq := fun i => by
      rw [← hb _ (by rw [h.colour_eq i]; exact Option.some_ne_none _)]
      exact h.side_eq i }

variable (h : IsBandIn S M o base Y Γ j disc) (h₂ : IsBandIn S M o base₂ Y Γ j disc) [Fintype ι]
  (hs : h.cutRim.IsCutSphere k C o base) (hs₂ : h₂.cutRim.IsCutSphere k C o base₂)
  (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)

omit [IsSpherical C] in
/-- **The functional of a band does not see the first sides of its cells.** -/
theorem bandFunctional_rebaseState (hb : ∀ f, Y f ≠ none → base.1 f = base₂.1 f) :
    (h₂.bandFunctional hs₂ g θ r.1 w).comp
        (rebaseState k o Y hb r).toLinearMap =
      h.bandFunctional hs g θ r.1 w := by
  refine discLabelIncl_hom_ext k M o base _ fun l y => ?_
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine congrArg (c • ·) ?_
    rw [h.bandFunctional_tprod, rebaseState_tprod, h₂.bandFunctional_tprod]
    refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ ?_)
    · refine Eq.symm ((h.cutRim.cutScalar_rebase hs hs₂ _ _ _).trans ?_)
      refine h₂.cutRim.cutScalar_congr hs₂ _ _ fun f (hf : Y f = none) => ?_
      have key : ∀ {y : Option (Center C)} (hy : y = none) (hy' : y ≠ none → base.1 f = base₂.1 f)
          (χ : 𝟙_ C ⟶ discWord y (boundaryWord M o base.1 (fun e => (l e).out) f)),
          turnWalk M (leg M o fun e => (l e).out) ((base.2 f).trans (base₂.2 f).symm)
              (χ ≫ eqToHom (discWord_of_eq_none hy _)) =
            discWordTurn (leg M o fun e => (l e).out) ((base.2 f).trans (base₂.2 f).symm) y hy' χ ≫
              eqToHom (discWord_of_eq_none hy _) := by
        intro y hy hy' χ
        subst hy
        simp only [discWordTurn]
        exact (congrArg _ (Category.comp_id χ)).trans (Category.comp_id _).symm
      simp only [discHollow, dif_pos hf]
      exact key hf _ _
    · refine Finset.prod_congr rfl fun i _ => ?_
      have key : ∀ {d' : D} (hd : base.1 (disc i) = d') (hf : M.face (base.1 (disc i)) = M.face d')
          (hy : Y (disc i) ≠ none → base.1 (disc i) = d')
          (p : discWord (Y (disc i)) (listObj (leg M o fun e => (l e).out) (walk M d')) =
            S.discObj (rimColour M j fun e => (l e).out) i)
          (p' : discWord (Y (disc i))
              (listObj (leg M o fun e => (l e).out) (walk M (base.1 (disc i)))) =
            S.discObj (rimColour M j fun e => (l e).out) i),
          θ (rimColour M j fun e => (l e).out) i
              (discWordTurn (leg M o fun e => (l e).out) hf (Y (disc i)) hy (ψ (disc i)) ≫
                eqToHom p) =
            θ (rimColour M j fun e => (l e).out) i (ψ (disc i) ≫ eqToHom p') := by
        intro d' hd hf hy p p'
        subst hd
        rw [discWordTurn_of_eq]
      exact key (hb _ (by rw [h.colour_eq i]; exact Option.some_ne_none _)) _ _ _ _
  | add x y hx hy => simp only [map_add, hx, hy]

omit [IsSpherical C] [IsAlgClosed k] [IsFusion k C] in
/-- **The functional of a band and equal colours.** -/
theorem bandFunctional_colourCast {Y₂ : F → Option (Center C)} (hY : ∀ f, Y f = Y₂ f)
    (h₃ : IsBandIn S M o base Y₂ Γ j disc) (hs₃ : h₃.cutRim.IsCutSphere k C o base) :
    (h₃.bandFunctional hs₃ g θ r.1 w).comp (colourCast k M o base hY).toLinearMap =
      h.bandFunctional hs g θ r.1 w := by
  obtain rfl : Y = Y₂ := funext hY
  refine LinearMap.ext fun x => ?_
  simp [colourCast]

end IsBandIn

end ShortProofs.TuraevViroExtended
