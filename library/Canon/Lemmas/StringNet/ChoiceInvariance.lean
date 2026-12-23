import Canon.Lemmas.StringNet.FaceConfig
import Canon.Lemmas.StringNet.Multilinear
import Canon.Lemmas.StringNet.ReorientUnitary
import Canon.Lemmas.StringNet.SplitEdgeHermitian
import Canon.Lemmas.StringNet.StateTransport

/-!
# The spectrum across a cut does not depend on orientations and first sides

For another orientation of the edges and other first sides of the faces the basis vectors of the
state space are changed face by face by unitaries, once the representatives of dual classes are
identified by unitaries. So the normalised Schmidt spectrum of the amplitudes of a functional of
string nets across a cut is the same.

## Main definitions

* `StringNet.dartTurn`: the change of the colour of one face.

## Main results

* `StringNet.schmidtSum_sideAmplitude_reorientRebase`: the spectrum is the same.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexConjugate Matrix

namespace StringNet

section Local

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsSpherical C] in
variable (C) in
/-- The dual of a chosen simple object is unitarily isomorphic to the chosen object of the dual
class. -/
theorem exists_unitary_dual_out (a : SimpleClass C) :
    ∃ u : ((a.out)ᘁ : C) ≅ (SimpleClass.dual ℂ a).out, dagger u.hom = u.inv := by
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ a
  let v : ((a.out)ᘁ : C) ≅ (SimpleClass.dual ℂ a).out := rightDualIso inferInstance p
  have : Simple ((a.out)ᘁ : C) := Simple.of_iso v
  have hv : v.hom ≠ 0 := fun h =>
    id_nonzero ((a.out)ᘁ : C) (by rw [← v.hom_inv_id, h, Limits.zero_comp])
  obtain ⟨c, hc, hiso⟩ := exists_smul_isometry_of_ne_zero hv
  let u : ((a.out)ᘁ : C) ≅ (SimpleClass.dual ℂ a).out :=
    { hom := c • v.hom
      inv := c⁻¹ • v.inv
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, v.hom_inv_id, mul_inv_cancel₀ hc,
          one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, v.inv_hom_id, inv_mul_cancel₀ hc,
          one_smul] }
  refine ⟨u, ?_⟩
  rw [← Category.id_comp (dagger u.hom), ← u.inv_hom_id, Category.assoc]
  exact (congrArg (u.inv ≫ ·) hiso).trans (Category.comp_id _)

/-- The class of a strand after its edge is reversed (`t = false`) or kept. -/
noncomputable def midLabel (t : Bool) (a : SimpleClass C) : SimpleClass C :=
  cond t a (SimpleClass.dual ℂ a)

/-- The identification of a kept or dualised representative with the representative of its
class. -/
noncomputable def midIso : ∀ (t : Bool) (a : SimpleClass C),
    cond t a.out (a.outᘁ : C) ≅ (midLabel t a).out
  | true, a => Iso.refl a.out
  | false, a => (exists_unitary_dual_out C a).choose

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsCStarFusion C] in
/-- Reversing twice gives the class back. -/
theorem midLabel_midLabel (t : Bool) (a : SimpleClass C) : midLabel t (midLabel t a) = a := by
  cases t
  · exact SimpleClass.dual_dual ℂ a
  · rfl

/-- A signed strand with a class, read for another sign. -/
noncomputable def dartIso (b b' t : Bool) (h : (b == b') = t) (a : SimpleClass C) :
    signed b a.out ≅ signed b' (midLabel t a).out :=
  reverseLeg b b' t h a.out ≪≫ signedIso b' (midIso t a)

variable (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)

omit [IsSpherical C] in
include hU in
/-- Reading a strand for another sign is unitary. -/
theorem dagger_dartIso_hom (b b' t : Bool) (h : (b == b') = t) (a : SimpleClass C) :
    dagger (dartIso b b' t h a).hom = (dartIso b b' t h a).inv := by
  refine dagger_trans_hom (dagger_reverseLeg_hom hU b b' t h a.out) ?_
  have hmid : dagger (midIso t a).hom = (midIso t a).inv := by
    cases t
    · exact (exists_unitary_dual_out C a).choose_spec
    · exact dagger_id _
  have hs := signedIso_hom_comp_dagger hU b' (midIso t a) one_ne_zero (map_one _)
    (by rw [hmid, Iso.hom_inv_id, one_smul])
  rw [← cancel_epi (signedIso b' (midIso t a)).hom, Iso.hom_inv_id, hs]
  cases b' <;> simp

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)

/-- The classes on the darts after the change of orientation. -/
noncomputable abbrev turnLabel (L : D → SimpleClass C) (d : D) : SimpleClass C :=
  midLabel (agree M o o' (M.edge d)) (L d)

/-- The strand of a dart for classes given on the darts. -/
noncomputable abbrev dartWord (L : D → SimpleClass C) (d : D) : C :=
  signed (o.1 d) (L d).out

variable {base base' : F → D} (hb : ∀ f, M.face (base f) = M.face (base' f))

/-- The change of the colour of one face to another orientation and first side, for classes
given on the darts. -/
noncomputable def dartTurn (L : D → SimpleClass C) (f : F)
    (ψ : 𝟙_ C ⟶ listObj (dartWord M o L) (walk M (base f))) :
    𝟙_ C ⟶ listObj (dartWord M o' (turnLabel M o o' L)) (walk M (base' f)) :=
  turnWalk M (dartWord M o' (turnLabel M o o' L)) (hb f) (ψ ≫ listMap (fun d =>
    (dartIso (o.1 d) (o'.1 d) (agree M o o' (M.edge d)) (beq_eq_agree M o o' d) (L d)).hom)
      (walk M (base f)))

open Classical in
/-- The identification of the strands of two choices of classes where they agree. -/
noncomputable def dartCast (L L' : D → SimpleClass C) (d : D) :
    dartWord M o L d ⟶ dartWord M o L' d :=
  if h : L d = L' d then eqToHom (congrArg (fun a : SimpleClass C => signed (o.1 d) a.out) h) else 0

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] [IsFusion ℂ C]
  [IsCStarFusion C] [DaggerCategory C] [PivotalCategoryB C] [Linear ℂ C] in
/-- Identifications of strands make the identification of products. -/
theorem listMap_dartCast (L L' : D → SimpleClass C) :
    ∀ (l : List D) (_ : ∀ d ∈ l, L d = L' d)
      (e : listObj (dartWord M o L) l = listObj (dartWord M o L') l),
      listMap (dartCast M o L L') l = eqToHom e
  | [], _, _ => rfl
  | x :: l, hl, e => by
    have hx : L x = L' x := hl x List.mem_cons_self
    have e' : listObj (dartWord M o L) l = listObj (dartWord M o L') l :=
      listObj_congr fun d hd => congrArg (fun a : SimpleClass C => signed (o.1 d) a.out)
        (hl d (List.mem_cons_of_mem x hd))
    rw [listMap_cons, listMap_dartCast L L' l (fun d hd => hl d (List.mem_cons_of_mem x hd)) e',
      dartCast, dif_pos hx, eqToHom_tensorHom_eqToHom]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] in
/-- The change of the colour depends only on the classes at the face. -/
theorem dartTurn_congr (L L' : D → SimpleClass C) (f : F)
    (h : ∀ d, M.face d = M.face (base f) → L d = L' d)
    (e : listObj (dartWord M o L) (walk M (base f)) =
      listObj (dartWord M o L') (walk M (base f)))
    (e' : listObj (dartWord M o' (turnLabel M o o' L)) (walk M (base' f)) =
      listObj (dartWord M o' (turnLabel M o o' L')) (walk M (base' f)))
    (ψ : 𝟙_ C ⟶ listObj (dartWord M o L) (walk M (base f))) :
    dartTurn M o o' hb L' f (ψ ≫ eqToHom e) = dartTurn M o o' hb L f ψ ≫ eqToHom e' := by
  have h' : ∀ d, M.face d = M.face (base' f) →
      turnLabel M o o' L d = turnLabel M o o' L' d := fun d hd =>
    congrArg (midLabel _) (h d (hd.trans (hb f).symm))
  rw [dartTurn, dartTurn, ← listMap_dartCast M o L L' _ (fun d hd => h d ((mem_walk_iff M _ d).1 hd)),
    ← listMap_dartCast M o' _ _ _ (fun d hd => h' d ((mem_walk_iff M _ d).1 hd))]
  rw [turnWalk, turnWalk, ← turnList_comp_listMap]
  congr 1
  rw [Category.assoc, Category.assoc, ← listMap_comp, ← listMap_comp]
  refine congrArg (ψ ≫ ·) (listMap_congr fun d hd => ?_)
  have hL : L d = L' d := h d ((mem_walk_iff M _ d).1 hd)
  have key : ∀ (a b : SimpleClass C) (e₁ : signed (o.1 d) a.out = signed (o.1 d) b.out)
      (e₂ : signed (o'.1 d) (midLabel (agree M o o' (M.edge d)) a).out =
        signed (o'.1 d) (midLabel (agree M o o' (M.edge d)) b).out), a = b →
      eqToHom e₁ ≫ (dartIso (o.1 d) (o'.1 d) _ (beq_eq_agree M o o' d) b).hom =
        (dartIso (o.1 d) (o'.1 d) _ (beq_eq_agree M o o' d) a).hom ≫ eqToHom e₂ := by
    intro a b e₁ e₂ hab
    subst hab
    simp
  rw [dartCast, dartCast, dif_pos hL,
    dif_pos (congrArg (midLabel (agree M o o' (M.edge d))) hL :
      turnLabel M o o' L d = turnLabel M o o' L' d)]
  exact key _ _ _ _ hL

include hU in
/-- The change of the colour keeps the inner product. -/
theorem daggerInner_dartTurn (L : D → SimpleClass C) (f : F)
    (ψ χ : 𝟙_ C ⟶ listObj (dartWord M o L) (walk M (base f))) :
    daggerInner (dartTurn M o o' hb L f ψ) (dartTurn M o o' hb L f χ) = daggerInner ψ χ := by
  rw [dartTurn, dartTurn, turnWalk, daggerInner_turnList hU, daggerInner_comp_left,
    Category.assoc, dagger_listMap, ← listMap_comp]
  simp only [dagger_dartIso_hom hU, Iso.hom_inv_id]
  exact congrArg (daggerInner ψ) ((congrArg (χ ≫ ·) (listMap_id _)).trans (Category.comp_id χ))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsSpherical C] in
/-- Every colour for the new choices is the change of a colour. -/
theorem exists_dartTurn_eq (L : D → SimpleClass C) (f : F)
    (χ : 𝟙_ C ⟶ listObj (dartWord M o' (turnLabel M o o' L)) (walk M (base' f))) :
    ∃ ψ, dartTurn M o o' hb L f ψ = χ := by
  refine ⟨(turnWalk M (dartWord M o' (turnLabel M o o' L)) (hb f)).symm χ ≫ listMap (fun d =>
    (dartIso (o.1 d) (o'.1 d) (agree M o o' (M.edge d)) (beq_eq_agree M o o' d) (L d)).inv)
      (walk M (base f)), ?_⟩
  rw [dartTurn, Category.assoc, ← listMap_comp]
  simp only [Iso.inv_hom_id]
  exact (congrArg _ ((congrArg (_ ≫ ·) (listMap_id _)).trans (Category.comp_id _))).trans
    (Equiv.apply_symm_apply _ χ)

end Local

section Cut

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)
  (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W))
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o o' : Orientation M}
  {base base' : F → D} (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M.face (base' f) = f)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsCStarFusion C] in
include hB in
/-- The inner product of two morphisms through the coefficients in a moved frame. -/
theorem sum_daggerInner_frame_mul {W W' : C} (e : W = W') (y z : 𝟙_ C ⟶ W') :
    ∑ i, daggerInner (B W i ≫ eqToHom e) y * daggerInner z (B W i ≫ eqToHom e) =
      daggerInner z y := by
  subst e
  have := IsFusion.simple_unit ℂ C
  simp only [eqToHom_refl, Category.comp_id]
  conv_rhs => rw [← sum_daggerInner_smul_frame B hB z, daggerInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => by rw [daggerInner_smul_left, mul_comm]

open Classical in
/-- Classes on all darts from classes on the sides of a face. -/
noncomputable def fillLabel (f : F) (x : {d // M.face d = f} → SimpleClass C) (d : D) :
    SimpleClass C :=
  if h : M.face d = f then x ⟨d, h⟩ else SimpleClass.unit ℂ C

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsSpherical C]
  [DaggerCategory C] [IsCStarFusion C] in
include hbase in
/-- The word of a face in terms of classes on all darts. -/
theorem faceWord_eq_fillLabel (f : F) (x : {d // M.face d = f} → SimpleClass C) :
    faceWord M o base f x = listObj (dartWord M o (fillLabel f x)) (walk M (base f)) := by
  refine listObj_congr fun d hd => ?_
  have h : M.face d = f := (mem_walk_base_iff M hbase f d).1 hd
  simp only [fillLabel, dartWord, dif_pos h]

variable (o o') in
/-- The labels of the sides of a face after the change of orientation. -/
noncomputable def turnData (f : F) (x : {d // M.face d = f} → SimpleClass C)
    (d : {d // M.face d = f}) : SimpleClass C :=
  midLabel (agree M o o' (M.edge d.1)) (x d)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [IsSpherical C]
  [DaggerCategory C] [IsCStarFusion C] in
include hbase' in
/-- The word of a face for the new choices in terms of the old classes. -/
theorem faceWord_turn_eq (f : F) (x x' : {d // M.face d = f} → SimpleClass C)
    (h : turnData o o' f x = x') :
    faceWord M o' base' f x' =
      listObj (dartWord M o' (turnLabel M o o' (fillLabel f x))) (walk M (base' f)) := by
  subst h
  refine (faceWord_eq_fillLabel hbase' f _).trans (listObj_congr fun d hd => ?_)
  have h : M.face d = f := (mem_walk_base_iff M hbase' f d).1 hd
  simp only [fillLabel, dartWord, turnLabel, turnData, dif_pos h]

open Classical in
/-- The matrix of the change of choices at one face. -/
noncomputable def turnMatrix (f : F) :
    Matrix (FaceData C M o base f) (FaceData C M o' base' f) ℂ :=
  Matrix.of fun c c' => if h : turnData o o' f c.1 = c'.1 then
    daggerInner (B _ c'.2 ≫ eqToHom (faceWord_turn_eq hbase' f c.1 c'.1 h))
      (dartTurn M o o' (fun g => (hbase g).trans (hbase' g).symm) (fillLabel f c.1) f
        (B _ c.2 ≫ eqToHom (faceWord_eq_fillLabel hbase f c.1)))
  else 0

include hU hB in
/-- The matrix of one face has orthonormal columns. -/
theorem sum_conj_turnMatrix_mul (f : F) (a b : FaceData C M o' base' f) :
    ∑ c : FaceData C M o base f, conj (turnMatrix B hbase hbase' f c a) *
        turnMatrix B hbase hbase' f c b =
      if a = b then 1 else 0 := by
  classical
  have := IsFusion.simple_unit ℂ C
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have hinj : Function.Injective (turnData (C := C) o o' f) := fun x y h => funext fun d => by
    have hd := congrArg (midLabel (agree M o o' (M.edge d.1))) (congrFun h d)
    simpa only [turnData, midLabel_midLabel] using hd
  obtain ⟨x', i⟩ := a
  obtain ⟨y', j⟩ := b
  by_cases hxy : x' = y'
  swap
  · rw [if_neg fun h => hxy (congrArg Sigma.fst h)]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : turnData o o' f c.1 = x'
    · rw [show turnMatrix B hbase hbase' f c ⟨y', j⟩ = 0 from
        dif_neg fun h' => hxy (h.symm.trans h'), mul_zero]
    · rw [show turnMatrix B hbase hbase' f c ⟨x', i⟩ = 0 from dif_neg h, map_zero, zero_mul]
  subst hxy
  let _ := Fintype.ofFinite ({d // M.face d = f} → SimpleClass C)
  let x : {d // M.face d = f} → SimpleClass C := fun d =>
    midLabel (agree M o o' (M.edge d.1)) (x' d)
  have hx : turnData o o' f x = x' := funext fun d => midLabel_midLabel _ _
  have hsum : ∀ u : FaceData C M o base f → ℂ, (∀ c, c.1 ≠ x → u c = 0) →
      ∑ c, u c = ∑ k, u ⟨x, k⟩ := fun u hu => by
    have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
    refine (Fintype.sum_sigma u).trans (Finset.sum_eq_single x (fun y _ hy => ?_)
      fun h => absurd (Finset.mem_univ x) h)
    exact Finset.sum_eq_zero fun k _ => hu ⟨y, k⟩ hy
  rw [hsum _ fun c hc => by
    rw [show turnMatrix B hbase hbase' f c ⟨x', j⟩ = 0 from
      dif_neg fun h => hc (hinj (h.trans hx.symm)), mul_zero]]
  simp only [turnMatrix, Matrix.of_apply, dif_pos hx, conj_daggerInner]
  have e' : listObj (dartWord M o' (turnLabel M o o' (fillLabel f x))) (walk M (base' f)) =
      faceWord M o' base' f x' := (faceWord_turn_eq hbase' f x x' hx).symm
  obtain ⟨y, hy⟩ := exists_dartTurn_eq M o o' (fun g => (hbase g).trans (hbase' g).symm)
    (fillLabel f x) f (B _ i ≫ eqToHom e'.symm)
  obtain ⟨z, hz⟩ := exists_dartTurn_eq M o o' (fun g => (hbase g).trans (hbase' g).symm)
    (fillLabel f x) f (B _ j ≫ eqToHom e'.symm)
  have hy' : dartTurn M o o' _ (fillLabel f x) f y =
      B _ i ≫ eqToHom (faceWord_turn_eq hbase' f x x' hx) := hy
  have hz' : dartTurn M o o' _ (fillLabel f x) f z =
      B _ j ≫ eqToHom (faceWord_turn_eq hbase' f x x' hx) := hz
  simp only [← hy', ← hz']
  simp only [daggerInner_dartTurn hU]
  refine (sum_daggerInner_frame_mul B hB (faceWord_eq_fillLabel hbase f x) y z).trans ?_
  rw [← daggerInner_dartTurn hU M o o'
    (fun g => (hbase g).trans (hbase' g).symm), hy', hz', daggerInner_comp_eqToHom,
    daggerInner_frame B hB]
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, eq_comm]

variable [Fintype F] [DecidableEq F]

/-- The matrix of the change of choices on a set of faces. -/
noncomputable def sideTurn (R : Set F) [Fintype R] :
    Matrix (SideData C M o base R) (SideData C M o' base' R) ℂ :=
  Matrix.of fun a a' => ∏ f : R, turnMatrix B hbase hbase' f.1 (a f) (a' f)

omit [Fintype F] in
include hU hB in
/-- The matrix of a set of faces has orthonormal columns. -/
theorem sideTurn_conjTranspose_mul_self (R : Set F) [Fintype R] :
    (sideTurn (o := o) (o' := o') B hbase hbase' R)ᴴ * sideTurn (o := o) (o' := o') B hbase hbase' R = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sideTurn, Matrix.of_apply,
    RCLike.star_def, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (f : R) (c : FaceData C M o base f.1) =>
    conj (turnMatrix B hbase hbase' f.1 c (a f)) * turnMatrix B hbase hbase' f.1 c (b f)]
  simp only [sum_conj_turnMatrix_mul hU B hB hbase hbase', Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · obtain ⟨f, hf⟩ := Function.ne_iff.1 hab
    rw [if_neg hab, Finset.prod_eq_zero (Finset.mem_univ f) (if_neg hf)]

variable (r : SimpleClass C → ℂ) (hdual : ∀ a, r (SimpleClass.dual ℂ a) = r a)
  (φ : space ℂ C M o' base' →ₗ[ℂ] ℂ)

omit [IsSpherical C] in
include hB hdual in
/-- The amplitude of data for the old choices is a combination of those for the new ones. -/
theorem dataAmplitude_eq_sum_turnMatrix (c : ∀ f, FaceData C M o base f) :
    dataAmplitude B hbase (φ ∘ₗ (reorientRebase ℂ o o'
        fun g => (hbase g).trans (hbase' g).symm).toLinearMap ∘ₗ
        weightedDualGraphMap ℂ M o base r) c =
      ∑ c' : ∀ f, FaceData C M o' base' f, (∏ f, turnMatrix B hbase hbase' f (c f) (c' f)) *
        dataAmplitude B hbase' (φ ∘ₗ weightedDualGraphMap ℂ M o' base' r) c' := by
  have := IsFusion.simple_unit ℂ C
  have hlab : ∀ c', ∏ f, turnMatrix B hbase hbase' f (c f) (c' f) ≠ 0 →
      ∀ d, dartLabel c' d = midLabel (agree M o o' (M.edge d)) (dartLabel c d) := fun c' h d => by
    have hd := Finset.prod_ne_zero_iff.1 h (M.face d) (Finset.mem_univ _)
    have hx : turnData o o' (M.face d) (c (M.face d)).1 = (c' (M.face d)).1 := by
      by_contra hne
      exact hd (dif_neg hne)
    exact (congrFun hx ⟨d, rfl⟩).symm
  by_cases hc : ∃ p, faceDataOf hbase p = c
  swap
  · rw [dataAmplitude_of_not_exists B hbase _ hc]
    refine (Finset.sum_eq_zero fun c' _ => ?_).symm
    by_cases h : ∏ f, turnMatrix B hbase hbase' f (c f) (c' f) = 0
    · rw [h, zero_mul]
    refine mul_eq_zero_of_right _ (dataAmplitude_of_not_exists B hbase' _ fun hc' => hc ?_)
    rw [exists_faceDataOf_eq_iff] at hc' ⊢
    intro d
    have hd := hc' d
    rw [hlab c' h, hlab c' h, M.edge_flip_eq] at hd
    simpa only [midLabel_midLabel] using congrArg (midLabel (agree M o o' (M.edge d))) hd
  obtain ⟨⟨l, i⟩, rfl⟩ := hc
  have hb : ∀ g, M.face (base g) = M.face (base' g) := fun g => (hbase g).trans (hbase' g).symm
  let l' : E → SimpleClass C := fun e => midLabel (agree M o o' e) (l e)
  let χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o' base' (fun e => (l' e).out) f := fun f =>
    dartTurn M o o' hb (fun d => l (M.edge d)) f (B _ (i f))
  have himage : reorientRebase ℂ o o' hb
      (weightedDualGraphMap ℂ M o base r (stateVec B ⟨l, i⟩)) =
      (∏ᶠ e, r (l' e)) • mk ℂ M o' base' (fun e => (l' e).out) χ := by
    have hr : ∏ᶠ e, r (l' e) = ∏ᶠ e, r (l e) := finprod_congr fun e => by
      change r (midLabel _ (l e)) = _
      cases agree M o o' e
      · exact hdual _
      · rfl
    rw [stateVec, weightedDualGraphMap_labelIncl_labelTprod, map_smul, hr]
    refine congrArg (_ • ·) ?_
    refine (congrArg (rebase ℂ o' hb) ((reorient_mk ℂ M o o' base _ _).trans
      (mk_comp_signedHom (k := ℂ) o' base (X := reverseColour M o o' fun e => (l e).out)
        (Y := fun e => (l' e).out) (fun e => midIso (agree M o o' e) (l e)) _))).trans ?_
    rw [rebase_mk]
    refine congrArg (mk ℂ M o' base' _) (funext fun f => ?_)
    simp only [χ, dartTurn, Category.assoc, ← listMap_comp]
    rfl
  have hexp : (∏ᶠ e, r (l' e)) • mk ℂ M o' base' (fun e => (l' e).out) χ =
      ∑ j : ∀ f, Fin (Module.finrank ℂ (𝟙_ C ⟶
          boundaryWord M o' base' (fun e => (l' e).out) f)),
        (∏ f, daggerInner (χ f) (B _ (j f))) •
          weightedDualGraphMap ℂ M o' base' r (stateVec B ⟨l', j⟩) := by
    simp only [stateVec, weightedDualGraphMap_labelIncl_labelTprod, smul_comm _ (∏ᶠ e, r (l' e)),
      ← Finset.smul_sum]
    refine congrArg (_ • ·) ?_
    conv_lhs => rw [← mkMultilinear_apply, show χ = fun f =>
      ∑ a, daggerInner (χ f) (B _ a) • B _ a from
        funext fun f => (sum_daggerInner_smul_frame B hB (χ f)).symm, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MultilinearMap.map_smul_univ, mkMultilinear_apply]
  rw [dataAmplitude_faceDataOf]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [himage, hexp, map_sum, map_sum]
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let inc : (∀ f, Fin (Module.finrank ℂ (𝟙_ C ⟶
      boundaryWord M o' base' (fun e => (l' e).out) f))) → ∀ f, FaceData C M o' base' f :=
    fun j => faceDataOf hbase' ⟨l', j⟩
  refine Fintype.sum_of_injective inc
    (fun j k h => eq_of_heq (Sigma.mk.inj_iff.1 (faceDataOf_injective hbase' h)).2) _ _
    (fun c' hc' => ?_) fun j => ?_
  · by_cases h : ∏ f, turnMatrix B hbase hbase' f (faceDataOf hbase ⟨l, i⟩ f) (c' f) = 0
    · rw [h, zero_mul]
    refine mul_eq_zero_of_right _ (dataAmplitude_of_not_exists B hbase' _ ?_)
    rintro ⟨⟨k, j⟩, rfl⟩
    obtain rfl : k = l' := funext fun e => by
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      exact hlab _ h d
    exact hc' ⟨j, rfl⟩
  · rw [map_smul, smul_eq_mul, map_mul, dataAmplitude_faceDataOf, map_prod]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun f _ => ?_) rfl
    have hx : turnData o o' f (faceDataOf hbase ⟨l, i⟩ f).1 = (inc j f).1 := rfl
    rw [conj_daggerInner]
    refine Eq.trans ?_ (dif_pos hx).symm
    have hL : ∀ d : D, M.face d = M.face (base f) →
        l (M.edge d) = fillLabel (M := M) f (fun d => l (M.edge d.1)) d := fun d hd => by
      simp only [fillLabel, dif_pos (hd.trans (hbase f))]
    have e₀ : listObj (dartWord M o fun d => l (M.edge d)) (walk M (base f)) =
        listObj (dartWord M o (fillLabel f fun d => l (M.edge d.1))) (walk M (base f)) :=
      listObj_congr fun d hd => congrArg (fun a : SimpleClass C => signed (o.1 d) a.out)
        (hL d ((mem_walk_iff M _ d).1 hd))
    have e₁ : listObj (dartWord M o' (turnLabel M o o' fun d => l (M.edge d))) (walk M (base' f)) =
        listObj (dartWord M o' (turnLabel M o o' (fillLabel f fun d => l (M.edge d.1))))
          (walk M (base' f)) :=
      listObj_congr fun d hd => congrArg
        (fun a : SimpleClass C => signed (o'.1 d) (midLabel (agree M o o' (M.edge d)) a).out)
        (hL d (((mem_walk_iff M _ d).1 hd).trans (hb f).symm))
    refine Eq.trans ?_ (congrArg₂ daggerInner
      ((frame_comp_eqToHom B (faceWord_turn_eq hbase' f (faceDataOf hbase ⟨l, i⟩ f).1 _ hx)
        (inc j f).2).trans (frame_comp_eqToHom B e₁ (j f)).symm)
      (congrArg (dartTurn M o o' hb (fillLabel f fun d => l (M.edge d.1)) f)
        ((frame_comp_eqToHom B (faceWord_eq_fillLabel hbase f (faceDataOf hbase ⟨l, i⟩ f).1)
          (faceDataOf hbase ⟨l, i⟩ f).2).trans (frame_comp_eqToHom B e₀ (i f)).symm))).symm
    exact ((congrArg (daggerInner _) (dartTurn_congr M o o' hb _ _ f hL e₀ e₁ _)).trans
      (daggerInner_comp_eqToHom e₁ _ _)).symm

include hU hB hdual in
/-- **The spectrum across a cut does not depend on the orientation and the first sides.** -/
theorem schmidtSum_sideAmplitude_reorientRebase (R : Set F) [Fintype R] [Fintype ↥Rᶜ]
    {f : ℝ → ℝ} (hf : f 0 = 0) :
    Quantum.schmidtSum f (sideAmplitude B hbase (φ ∘ₗ (reorientRebase ℂ o o'
        fun g => (hbase g).trans (hbase' g).symm).toLinearMap ∘ₗ
        weightedDualGraphMap ℂ M o base r) R) =
      Quantum.schmidtSum f
        (sideAmplitude B hbase' (φ ∘ₗ weightedDualGraphMap ℂ M o' base' r) R) := by
  classical
  set K' := sideAmplitude B hbase' (φ ∘ₗ weightedDualGraphMap ℂ M o' base' r) R
  let UR := sideTurn (o := o) (o' := o') B hbase hbase' R
  let US := sideTurn (o := o) (o' := o') B hbase hbase' Rᶜ
  have hK : sideAmplitude B hbase (φ ∘ₗ (reorientRebase ℂ o o'
      fun g => (hbase g).trans (hbase' g).symm).toLinearMap ∘ₗ
      weightedDualGraphMap ℂ M o base r) R = UR * (K' * USᵀ) := by
    ext a z
    simp only [sideAmplitude, Matrix.of_apply]
    rw [dataAmplitude_eq_sum_turnMatrix B hB hbase hbase' r hdual φ,
      ← (Equiv.piEquivPiSubtypeProd (· ∈ R) (FaceData C M o' base')).symm.sum_comp,
      Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, UR, US, sideTurn, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp) fun a' _ => Finset.sum_congr (by ext; simp) fun z' _ => ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun g => g ∈ R)]
    have h1 : ∀ g : R, turnMatrix B hbase hbase' g.1
        ((Equiv.piEquivPiSubtypeProd (· ∈ R) _).symm (a, z) g.1)
        ((Equiv.piEquivPiSubtypeProd (· ∈ R) _).symm (a', z') g.1) =
        turnMatrix B hbase hbase' g.1 (a g) (a' g) := fun g => by
      simp [Equiv.piEquivPiSubtypeProd, g.2]
    have h2 : ∀ g : {g // g ∉ R}, turnMatrix B hbase hbase' g.1
        ((Equiv.piEquivPiSubtypeProd (· ∈ R) _).symm (a, z) g.1)
        ((Equiv.piEquivPiSubtypeProd (· ∈ R) _).symm (a', z') g.1) =
        turnMatrix B hbase hbase' g.1 (z g) (z' g) := fun g => by
      simp [Equiv.piEquivPiSubtypeProd, g.2]
    simp only [h1, h2]
    change _ * K' a' z' = _
    rw [mul_right_comm, mul_assoc]
    congr!
  have hR : ∀ (T : Set F) [Fintype T] {b : Type _} [Fintype b] [DecidableEq b]
      (K : Matrix (SideData C M o' base' T) b ℂ), (sideTurn (o := o) (o' := o') B hbase hbase' T)ᴴ *
        (sideTurn (o := o) (o' := o') B hbase hbase' T * K) = K := fun T _ _ _ _ K => by
    classical
    rw [← Matrix.mul_assoc, sideTurn_conjTranspose_mul_self hU B hB, Matrix.one_mul]
  rw [hK, Quantum.schmidtSum_mul_of_fixed UR _ (hR R _) hf, ← Quantum.schmidtSum_transpose _ hf,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    Quantum.schmidtSum_mul_of_fixed US _ (hR Rᶜ _) hf, Quantum.schmidtSum_transpose _ hf]

end Cut

end StringNet
