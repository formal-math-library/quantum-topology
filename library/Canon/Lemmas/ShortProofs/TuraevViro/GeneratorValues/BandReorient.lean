/-
The functional of a band does not see the orientations of the edges off its spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereChoices

/-!
# The functional of a band and the orientations inside it

Reading a coloured graph for orientations that differ only off the spine keeps the value of the
sphere inside the spine, so it keeps the functional of the band.

## Main results

* `netHom_ext_out`: functionals on coloured graphs are given by graphs of simple colours.
* `IsCutRim.cutScalar_reorient`: the scalar of the cells.
* `IsBandIn.reorient`, `IsBandIn.bandNet_reorient`: the band and its functional.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision
open scoped TensorProduct

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F Rm : Type t} [Finite D] [Finite Rm] {M : CombinatorialMapB D V E F}
  {o o' : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}} {A : Set F} {Γ : Set E}
  {j : Rm → D} {ν : Equiv.Perm Rm}

/-- The two cut orientations agree on an edge when the orientations agree below. -/
theorem IsCutRim.agree_cutEdge (h : IsCutRim M A Γ j ν) (e) :
    agree h.cutMap (h.cutOrientation o) (h.cutOrientation o') e =
      agree M o o' (h.cutEdge e) := by
  obtain ⟨x, rfl⟩ := h.cutMap.edge_surjective e
  rw [← beq_eq_agree, h.cutEdge_edge, ← beq_eq_agree]
  rfl

/-- Having a sphere value does not depend on the orientation. -/
theorem IsCutRim.isCutSphere_reorient (h : IsCutRim M A Γ j ν)
    (hs : h.IsCutSphere k C o base) : h.IsCutSphere k C o' base :=
  (hasSphereValue_choices_iff k (h.cutOrientation o') fun _ => rfl).1 hs

omit [MonoidalPreadditive C] [Preadditive C] in
/-- Reversed legs with equal signs are equal. -/
theorem reverseLeg_heq (b b' : Bool) {t t' : Bool} (h : (b == b') = t) (h' : (b == b') = t')
    (Z : C) : HEq (reverseLeg b b' t h Z).hom (reverseLeg b b' t' h' Z).hom := by
  obtain rfl : t = t' := h.symm.trans h'
  rfl

omit [MonoidalPreadditive C] [Preadditive C] in
/-- A leg read for the same sign. -/
theorem exists_reverseLeg_eq_eqToHom : ∀ (b b' t : Bool) (h : (b == b') = t) (Z : C), b = b' →
    ∃ e : signed b Z = signed b' (cond t Z (Zᘁ : C)), (reverseLeg b b' t h Z).hom = eqToHom e
  | true, true, true, _, _, _ => ⟨rfl, rfl⟩
  | false, false, true, _, _, _ => ⟨rfl, rfl⟩
  | true, false, false, _, _, e => absurd e (by decide)
  | false, true, false, _, _, e => absurd e (by decide)
  | true, true, false, h, _, _ => absurd h (by decide)
  | false, false, false, h, _, _ => absurd h (by decide)
  | true, false, true, h, _, _ => absurd h (by decide)
  | false, true, true, h, _, _ => absurd h (by decide)

variable (h : IsCutRim M A Γ j ν) (hΓ : ∀ d, M.edge d ∈ Γ → o.1 d = o'.1 d)

omit [MonoidalPreadditive C] [Preadditive C] in
include hΓ in
/-- On the spine the legs are read alike. -/
theorem exists_reverseLegIso_eq_eqToHom (X : E → C) {d : D} (hd : M.edge d ∈ Γ) :
    ∃ e : leg M o X d = leg M o' (reverseColour M o o' X) d,
      (reverseLegIso M o o' X d).hom = eqToHom e :=
  exists_reverseLeg_eq_eqToHom _ _ _ _ _ (hΓ d hd)

omit [MonoidalPreadditive C] [Preadditive C] in
include hΓ in
/-- The word of a root cell for another orientation off the spine. -/
theorem IsCutRim.rootWord_reorient (X : E → C) (q : Quotient (Equiv.Perm.SameCycle.setoid ν)) :
    h.rootWord o base X q = h.rootWord o' base (reverseColour M o o' X) q := by
  refine listObj_congr fun x hx => ?_
  have hx' : x ∈ walk h.cutMap (.inr q.out) := hx
  rw [h.map_walk_root, List.mem_map] at hx'
  obtain ⟨b, -, rfl⟩ := hx'
  obtain ⟨e, -⟩ := exists_reverseLegIso_eq_eqToHom hΓ X
    (show M.edge (M.flip (j b)) ∈ Γ by rw [M.edge_flip_eq]; exact h.edge_rim b)
  simp only [leg, h.cutEdge_edge] at e ⊢
  exact e

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- Products of equal morphisms are equal. -/
theorem listMap_heq {L : Type*} {P P' Q Q' : L → C} {u : ∀ x, P x ⟶ Q x} {u' : ∀ x, P' x ⟶ Q' x}
    (hP : ∀ x, P x = P' x) (hQ : ∀ x, Q x = Q' x) (hu : ∀ x, HEq (u x) (u' x)) (l : List L) :
    HEq (listMap u l) (listMap u' l) := by
  obtain rfl : P = P' := funext hP
  obtain rfl : Q = Q' := funext hQ
  obtain rfl : u = u' := funext fun x => eq_of_heq (hu x)
  rfl

include hΓ in
/-- **The scalar of the cells read for another orientation.** -/
theorem IsCutRim.cutScalar_reorient (hs : h.IsCutSphere k C o base)
    (hs' : h.IsCutSphere k C o' base) (X : E → C) (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f)
    (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) :
    h.cutScalar o base hs X χ g =
      h.cutScalar o' base hs' (reverseColour M o o' X)
        (fun f => χ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base.1 f)))
        (fun q => g q ≫ eqToHom (h.rootWord_reorient hΓ X q)) := by
  have hX : reverseColour h.cutMap (h.cutOrientation o) (h.cutOrientation o')
      (fun e => X (h.cutEdge e)) = fun e => reverseColour M o o' X (h.cutEdge e) :=
    funext fun e => by rw [reverseColour, reverseColour, h.agree_cutEdge]
  have hτ := sphereValue_comp_of_transfer
    (τ := (extendedReorient k h.cutMap (h.cutOrientation o) (h.cutOrientation o')
      (h.cutBase base).1 fun _ => none).toLinearMap) hs hs'
    (extendedReorient_plainNet k _ _ _) fun ψ' hψ' p Z => by
      rw [LinearMap.comp_assoc, extendedReorient_comp_extendedLoops, ← LinearMap.comp_assoc,
        hψ' p Z, LinearMap.smul_comp]
  refine (LinearMap.congr_fun hτ _).symm.trans
    ((congrArg (sphereValue hs') (extendedReorient_mk k _ _ _ _ _ _ _)).trans
      (congrArg (sphereValue hs') ?_))
  refine extendedMk_eq_extendedMk_of_eqToHom k (fun _ => none) hX _ _ fun f e => ?_
  rcases f with f | q
  · simp only [IsCutRim.cutVertices]
    let P := cutProj M A j
    let d₀ : CutDart M A Rm := .inl ⟨base.1 f.1, (base.2 f.1).symm ▸ f.2⟩
    have hw : (walk h.cutMap d₀).map P = walk M (base.1 f.1) := h.map_walk_cutMap _
    have hl : HEq (listMap (fun x => (reverseLegIso h.cutMap (h.cutOrientation o)
          (h.cutOrientation o') (fun e => X (h.cutEdge e)) x).hom) (walk h.cutMap d₀))
        (listMap (fun x => (reverseLegIso M o o' X (P x)).hom) (walk h.cutMap d₀)) :=
      listMap_heq (fun x => rfl)
        (fun x => congrArg (signed _) (congrFun hX (h.cutMap.edge x)))
        (fun x => reverseLeg_heq _ _ _ _ _) _
    have hm := listMap_comp_eqToHom_map P (fun d => (reverseLegIso M o o' X d).hom) _ _ hw
      (h.boundaryWord_cutMap o base X f)
      (h.boundaryWord_cutMap o' base (reverseColour M o o' X) f).symm
    have fin : ∀ {W₀ W W' Z Z' : C} (a : W₀ = W) (m : W ⟶ W') (b : W' = Z) (n : W₀ ⟶ Z'),
        HEq n (eqToHom a ≫ m ≫ eqToHom b) → ∀ (v : 𝟙_ C ⟶ W) (e : Z' = Z),
        ((v ≫ eqToHom a.symm) ≫ n) ≫ eqToHom e = (v ≫ m) ≫ eqToHom b := by
      intro W₀ W W' Z Z' a m b n hn v e
      subst a b e
      obtain rfl : n = m := by simpa using eq_of_heq hn
      simp
    exact fin _ _ _ _ (hl.trans (heq_of_eq hm.symm)) _ e
  · simp only [IsCutRim.cutVertices]
    obtain ⟨e', he⟩ := exists_listMap_eq_eqToHom
      (fun x => (reverseLegIso h.cutMap (h.cutOrientation o) (h.cutOrientation o')
        (fun e => X (h.cutEdge e)) x).hom)
      (walk h.cutMap ((h.cutBase base).1 (.inr q))) fun x hx => by
        have hx' : x ∈ walk h.cutMap (.inr q.out) := hx
        rw [h.map_walk_root, List.mem_map] at hx'
        obtain ⟨b, -, rfl⟩ := hx'
        exact exists_reverseLeg_eq_eqToHom _ _ _ _ _
          (hΓ _ (show M.edge (M.flip (j b)) ∈ Γ by rw [M.edge_flip_eq]; exact h.edge_rim b))
    rw [he]
    exact (Category.assoc _ _ _).trans (congrArg (g q ≫ ·) (eqToHom_trans _ _))

end Scalar

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o o' : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsSpherical C] in
include r in
/-- Linear maps on coloured graphs are determined by the graphs of simple colours. -/
theorem netHom_ext_out {P : Type*} [AddCommGroup P] [Module k P]
    {a b : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k] P}
    (H : ∀ (l : E → SimpleClass C)
      (φ : ∀ f, discSource (leftDualColours Y f) ⟶
        boundaryWord M o base.1 (fun e => (l e).out) f),
      a (extendedMk k M o base.1 (leftDualColours Y) (fun e => (l e).out) φ) =
        b (extendedMk k M o base.1 (leftDualColours Y) (fun e => (l e).out) φ)) : a = b := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (stateNetEquiv k M o base Y r).surjective x
  suffices a.comp (stateNetEquiv k M o base Y r).toLinearMap =
      b.comp (stateNetEquiv k M o base Y r).toLinearMap from LinearMap.congr_fun this y
  refine discLabelIncl_hom_ext k M o base Y fun l z => ?_
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c ψ =>
    simp only [map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine congrArg (c • ·) ?_
    simp only [stateNetEquiv, LinearEquiv.trans_apply, graphMapEquiv_apply]
    rw [dualColourEquiv_tprod, extendedWeightedDualGraphMap_discLabelIncl, discGraphClass_tprod,
      map_smul, map_smul]
    exact congrArg (_ • ·) (H l _)
  | add x y hx hy => simp only [map_add, hx, hy]

namespace IsBandIn

variable {Rm : Type t} [Finite Rm] {ι : Type*} {S : BandShape C Rm ι} {Γ : Set E} {j : Rm → D}
  {disc : ι → F}

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] [Preadditive C] [MonoidalPreadditive C]
  [RigidCategory C] [PivotalCategoryB C] [Finite Rm] in
/-- The band for orientations that agree on the spine. -/
theorem reorient (h : IsBandIn S M o base Y Γ j disc)
    (hΓ : ∀ d, M.edge d ∈ Γ → o.1 d = o'.1 d) : IsBandIn S M o' base Y Γ j disc :=
  { h with
    sign_eq := fun b => (hΓ _ (by rw [M.edge_flip_eq]; exact h.cutRim.edge_rim b)).symm.trans
      (h.sign_eq b) }

variable [Fintype ι] (h : IsBandIn S M o base Y Γ j disc) (h' : IsBandIn S M o' base Y Γ j disc)
  (hΓ : ∀ d, M.edge d ∈ Γ → o.1 d = o'.1 d)
  (hs : h.cutRim.IsCutSphere k C o base) (hs' : h'.cutRim.IsCutSphere k C o' base)
  (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
  {w : k}

omit [IsSpherical C] in
include hΓ in
/-- **The functional of a band read for another orientation off its spine.** -/
theorem bandNet_reorient (x : extendedSpace k C M o base.1 (leftDualColours Y)) :
    h'.bandNet hs' g θ r w (extendedReorient k M o o' base.1 (leftDualColours Y) x) =
      h.bandNet hs g θ r w x := by
  suffices (h'.bandNet hs' g θ r w).comp
      (extendedReorient k M o o' base.1 (leftDualColours Y)).toLinearMap =
      h.bandNet hs g θ r w from LinearMap.congr_fun this x
  refine netHom_ext_out r fun l φ => ?_
  refine (congrArg (h'.bandNet hs' g θ r w)
    (extendedReorient_mk k M o o' base.1 (leftDualColours Y) _ φ)).trans ?_
  have hagree : ∀ d, M.edge d ∈ Γ → agree M o o' (M.edge d) = true := fun d hd => by
    rw [← beq_eq_agree, hΓ d hd, beq_self_eq_true]
  have hX : ∀ e ∈ Γ, reverseColour M o o' (fun e => (l e).out) e = (l e).out := fun e he => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [reverseColour, hagree d he]
    rfl
  have hne : ∏ᶠ e ∈ Γ, r.1 (l e) ≠ 0 := by
    have : Finite E := Finite.of_surjective _ M.edge_surjective
    classical
    rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _)]
    exact Finset.prod_ne_zero_iff.2 fun e _ => ne_zero_of_sq_smul_id_eq_dim k (r.2 (l e))
  refine mul_left_cancel₀ hne ?_
  rw [h'.bandNet_mk hs' g θ r w _ l hX, h.bandNet_mk hs g θ r w _ l fun _ _ => rfl]
  refine congrArg (_ * ·) ?_
  have hlam : rimColour M j (reverseColour M o o' fun e => (l e).out) =
      rimColour M j fun e => (l e).out := funext fun b =>
    hX _ (by rw [M.edge_flip_eq]; exact h.cutRim.edge_rim b)
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [h.cutRim.cutScalar_reorient hΓ hs hs']
    have hg : (fun q => (g (rimColour M j fun e => (l e).out) q ≫
          eqToHom (h.rootObj_eq _ q)) ≫
            eqToHom (h.cutRim.rootWord_reorient hΓ _ q)) =
        fun q => g (rimColour M j (reverseColour M o o' fun e => (l e).out)) q ≫
          eqToHom (h'.rootObj_eq _ q) := funext fun q =>
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
        (eqToHom_congr_family (fun lam => g lam q) hlam.symm _ _))
    rw [hg]
    refine h'.cutRim.cutScalar_congr hs' _ _ fun f (hf : Y f = none) => ?_
    simp only [discHollow, dif_pos hf, Category.assoc]
    have aux : ∀ {y : Option (Center C)} (hy : y = none) {W W' : C} (v : 𝟙_ C ⟶ discWord y W)
        (m : W ⟶ W') (p : discWord y W = W) (q : discWord y W' = W'),
        (v ≫ discMap y m) ≫ eqToHom q = v ≫ eqToHom p ≫ m := by
      intro y hy W W' v m p q
      subst hy
      simp only [discMap]
      exact (Category.comp_id _).trans (congrArg (v ≫ ·) (Category.id_comp m).symm)
    refine Eq.trans ?_ (aux hf _ _ _ (discWord_of_eq_none hf _))
    refine congrArg (· ≫ _) ?_
    exact (stateVertex_comp_discMap k (Y f) (φ f) _).symm
  · refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨e, he⟩ := exists_listMap_eq_eqToHom
      (fun d => (reverseLegIso M o o' (fun e => (l e).out) d).hom) (walk M (base.1 (disc i)))
      fun d hd => exists_reverseLegIso_eq_eqToHom hΓ _ (h.edge_mem_of_ne_none
        (by rw [(mem_walk_iff M _ _).1 hd, base.2, h.colour_eq i]
            exact Option.some_ne_none _))
    have key : ∀ {lam lam' : Rm → C} (e : lam' = lam) {W W' : C} (φ : 𝟙_ C ⟶ W) (q : W = W')
        (p : W = S.discObj lam i) (p' : W' = S.discObj lam' i),
        θ lam' i ((φ ≫ eqToHom q) ≫ eqToHom p') = θ lam i (φ ≫ eqToHom p) := by
      intro lam lam' e W W' φ q p p'
      subst e q
      simp
    rw [← key hlam (stateVertices (k := k) (fun e => (l e).out) φ (disc i))
      (congrArg (discWord _) e) (h.discObj_eq _ i) (h'.discObj_eq _ i)]
    refine congrArg (θ _ i) (congrArg (· ≫ _) ?_)
    rw [← discMap_eqToHom (Y (disc i)) e, ← he]
    exact (stateVertex_comp_discMap k (Y (disc i)) (φ (disc i)) _).symm

end IsBandIn

end ShortProofs.TuraevViroExtended
