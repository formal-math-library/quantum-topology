/-
The augmentation of the total chains of a capping system to the chains of the base group.
-/
import Canon.Lemmas.StableMappingClass.Closing.Shift

/-!
# The augmentation of a capping system

A complex with an action of `Q` gives a constant system, whose total chains map to the chains of
`Q` by `augment`.  For the induced chains of `G 0` over `Q` this map is a quasi-isomorphism once
excision holds (`augment_closedFibre_qis`): collapsing turns the total chains in the fibres into
those of `G (p + 1)`, which doubling the last hole contracts onto the chains of `G 0`.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

/-- A map with a section and a homotopy to it is a quasi-isomorphism. -/
theorem Cx.Qis.of_homotopy {A B : Cx} {f : Cx.Hom A B} (s : Cx.Hom B A) (h : A →+ A)
    (hs : ∀ b, f.f (s.f b) = b) (hh : ∀ a, A.d (h a) + h (A.d a) + s.f (f.f a) = a) :
    Cx.Qis f := by
  refine Cx.Qis.mk (fun a ha b hb => ⟨h a + s.f b, ?_⟩) fun b hb => ⟨s.f b, ?_, 0, ?_⟩
  · have h1 := hh a
    rw [ha, map_zero, add_zero, ← hb, s.comm] at h1
    rw [map_add, h1]
  · rw [← s.comm, hb, map_zero]
  · rw [map_zero, add_zero, hs]

/-- The augmentation is its map on the component of level zero. -/
theorem Ladder.aug_apply (L : Ladder) {B : Cx} (e : Cx.Hom (L.V 0) B)
    (he : ∀ x, e.f ((L.φ 0).f x) = 0) (x : L.tot) : (L.aug e he).f x = e.f (x 0) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb]
  | of p v =>
    rcases p with _ | p
    · refine (L.aug_inc_zero e he v).trans (congrArg e.f ?_)
      exact (DirectSum.of_eq_same (β := fun q => (L.V q : Type)) 0 v).symm
    · refine (L.aug_inc_succ e he p v).trans ?_
      rw [DirectSum.of_eq_of_ne _ _ _ p.succ_ne_zero.symm, map_zero]

namespace CappingSystem

variable {Q : Type} [Group Q] (S : CappingSystem Q)

/-- The coefficients of `Q` seen from `G p`. -/
@[reducible]
def constHom (B : GCx Q) (p : ℕ) : GHom (S.π p) ((S.const B).K p) B where
  hom := Cx.Hom.id B.X
  equivariant _ _ := rfl

/-- **The augmentation** of the total chains in a constant system to the chains of `Q`. -/
def augment (B : GCx Q) : Cx.Hom (S.const B).TotChains (Chains B) :=
  (S.const B).ladder.aug (S.constHom B 0).chains fun x => by
    change (S.constHom B 0).chains.f (((S.const B).bdryFaces 0).f x) = 0
    have h : ∀ i, (S.constHom B 0).chains.f (((S.const B).map 0 i).chains.f x) =
        (S.constHom B 1).chains.f x := fun i => by
      rw [← chains_comp]
      exact chains_congr (S.π_face 0 i) _ _ (fun _ => rfl) x
    rw [CoeffSys.bdryFaces_apply, map_sum, Fin.sum_univ_two]
    simp [h]

/-- The augmentation on level zero. -/
theorem augment_inc_zero (B : GCx Q) (v : Chains ((S.const B).K 0)) :
    (S.augment B).f ((S.const B).ladder.inc 0 v) = (S.constHom B 0).chains.f v := by
  rw [augment, Ladder.aug_inc_zero]

/-- The augmentation on positive levels. -/
theorem augment_inc_succ (B : GCx Q) (p : ℕ) (v : Chains ((S.const B).K (p + 1))) :
    (S.augment B).f ((S.const B).ladder.inc (p + 1) v) = 0 := by
  rw [augment, Ladder.aug_inc_succ]

variable {M : Type} [AddCommGroup M] (μ : Q →* AddMonoid.End M)

/-- A module seen from `G (p + 1)`, over the groups with the last hole never filled. -/
@[reducible]
def shiftConst : CoeffSys S.shift where
  K p := modCx ((μ.comp (S.π p)).comp (S.face p (Fin.last (p + 1))))
  map p i := modHom _ _ (AddMonoidHom.id M) fun g m => by
    change μ (S.π (p + 1) (S.face (p + 1) (Fin.last (p + 2)) g)) m =
      μ (S.π p (S.face p (Fin.last (p + 1)) (S.face (p + 1) i.castSucc g))) m
    rw [← MonoidHom.comp_apply (S.π (p + 1)), ← MonoidHom.comp_apply (S.π p), S.π_face, S.π_face,
      ← MonoidHom.comp_apply (S.π (p + 1)), S.π_face]
  map_map _ _ _ _ _ := rfl

/-- Collapsing level by level. -/
@[reducible]
def collapseLevels : Ladder.Hom (S.fibre μ).ladder (S.shiftConst μ).ladder where
  f p := collapse (S.face p (Fin.last (p + 1))) (μ.comp (S.π p))
  comm p x := by
    change (collapse _ _).f (((S.fibre μ).bdryFaces p).f x) =
      ((S.shiftConst μ).bdryFaces p).f ((collapse _ _).f x)
    rw [CoeffSys.bdryFaces_apply, CoeffSys.bdryFaces_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    refine congrArg _ ?_
    exact collapse_natural (S.face (p + 1) (Fin.last (p + 2))) (S.face p (Fin.last (p + 1)))
      (S.face (p + 1) i.castSucc) (S.face p i) (fun e => by
        have h := S.face_face p i (Fin.last (p + 1)) (Fin.le_last i)
        rw [Fin.succ_last] at h
        exact (DFunLike.congr_fun h e).symm)
      (μ.comp (S.π (p + 1))) (μ.comp (S.π p)) (AddMonoidHom.id M)
      (fun g m => by
        change μ (S.π (p + 1) g) m = μ (S.π p (S.face p i g)) m
        rw [← S.π_face p i]; rfl) ((S.shiftConst μ).map p i) (fun _ => rfl) x

/-- Filling all but the last hole. -/
@[reducible]
def lastHoleHom :
    GHom (S.face 0 0) ((S.shiftConst μ).K 0) (modCx (μ.comp (S.π 0))) :=
  modHom _ _ (AddMonoidHom.id M) fun g m => by
    change μ (S.π 0 (S.face 0 (Fin.last 1) g)) m = μ (S.π 0 (S.face 0 0 g)) m
    rw [← MonoidHom.comp_apply (S.π 0), ← MonoidHom.comp_apply (S.π 0), S.π_face, S.π_face]

/-- The total chains of the shifted system map to the chains of `G 0`. -/
def lastHole : Cx.Hom (S.shiftConst μ).TotChains (Chains (modCx (μ.comp (S.π 0)))) :=
  (S.shiftConst μ).ladder.aug (S.lastHoleHom μ).chains fun x => by
    change (S.lastHoleHom μ).chains.f (((S.shiftConst μ).bdryFaces 0).f x) = 0
    rw [CoeffSys.bdryFaces_apply, map_sum, Fin.sum_univ_two, map_zsmul, map_zsmul, ← chains_comp,
      ← chains_comp, chains_congr (S.face_face 0 0 0 le_rfl)
        ((S.lastHoleHom μ).comp ((S.shiftConst μ).map 0 1))
        ((S.lastHoleHom μ).comp ((S.shiftConst μ).map 0 0)) (fun _ => rfl) x]
    simp

/-- The last hole doubled, as a map of coefficients. -/
@[reducible]
def doubleLast (p : ℕ) : GHom (S.deg (p + 1) (Fin.last (p + 1)))
    ((S.shiftConst μ).K p) ((S.shiftConst μ).K (p + 1)) :=
  modHom _ _ (AddMonoidHom.id M) fun g m => by
    change μ (S.π p (S.face p (Fin.last (p + 1)) g)) m =
      μ (S.π (p + 1) (S.face (p + 1) (Fin.last (p + 2)) (S.deg (p + 1) (Fin.last (p + 1)) g))) m
    rw [← MonoidHom.comp_apply (S.π p), ← MonoidHom.comp_apply (S.π (p + 1)), S.π_face, S.π_face,
      ← MonoidHom.comp_apply (S.π (p + 2)), S.π_deg]

/-- The only hole doubled, as a map of coefficients. -/
@[reducible]
def doubleOnly : GHom (S.deg 0 0) (modCx (μ.comp (S.π 0))) ((S.shiftConst μ).K 0) :=
  modHom _ _ (AddMonoidHom.id M) fun g m => by
    change μ (S.π 0 g) m = μ (S.π 0 (S.face 0 (Fin.last 1) (S.deg 0 0 g))) m
    rw [← MonoidHom.comp_apply (S.π 0) (S.face 0 (Fin.last 1)), S.π_face,
      ← MonoidHom.comp_apply (S.π (0 + 1)), S.π_deg]

/-- The contraction by doubling the last hole. -/
def lastDoubling : (S.shiftConst μ).TotChains.carrier →+ (S.shiftConst μ).TotChains.carrier :=
  DirectSum.toAddMonoid fun p =>
    ((S.shiftConst μ).ladder.inc (p + 1)).comp (((-1 : ℤ) ^ (p + 1)) • (S.doubleLast μ p).chains.f)

/-- The contraction on one level. -/
theorem lastDoubling_inc (p : ℕ) (v : Chains ((S.shiftConst μ).K p)) :
    S.lastDoubling μ ((S.shiftConst μ).ladder.inc p v) =
      (S.shiftConst μ).ladder.inc (p + 1) (((-1 : ℤ) ^ (p + 1)) • (S.doubleLast μ p).chains.f v) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The faces after doubling the last hole. -/
theorem bdryFaces_doubleLast (p : ℕ) (v : Chains ((S.shiftConst μ).K (p + 1))) :
    ((S.shiftConst μ).bdryFaces (p + 1)).f ((S.doubleLast μ (p + 1)).chains.f v) =
      (S.doubleLast μ p).chains.f (((S.shiftConst μ).bdryFaces p).f v) +
        ((-1 : ℤ) ^ (p + 2)) • v := by
  rw [CoeffSys.bdryFaces_apply, CoeffSys.bdryFaces_apply, map_sum, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← chains_comp, ← chains_comp, Fin.val_castSucc]
    refine congrArg _ (chains_congr ?_
      (((S.shiftConst μ).map (p + 1) i.castSucc).comp (S.doubleLast μ (p + 1)))
      ((S.doubleLast μ p).comp ((S.shiftConst μ).map p i)) (fun _ => rfl) v)
    have h := S.face_deg_lt (p + 1) i.castSucc (Fin.last (p + 1)) (by
      simp [Fin.le_def]; omega)
    rwa [Fin.succ_last] at h
  · rw [Fin.val_last, ← chains_comp]
    exact congrArg _ ((chains_congr (S.face_deg_self (p + 2) (Fin.last (p + 2))) _
      (GHom.id _) (fun _ => rfl) v).trans (chains_id _ v))

/-- **Doubling the last hole contracts the shifted system onto the chains of `G 0`.** -/
theorem lastHole_qis : Cx.Qis (S.lastHole μ) := by
  let L := (S.shiftConst μ).ladder
  refine Cx.Qis.of_homotopy
    { f := (L.inc 0).comp (S.doubleOnly μ).chains.f
      comm := fun b => by
        change L.inc 0 _ = L.tot.d (L.inc 0 _)
        rw [L.tot_d_inc_zero, (S.doubleOnly μ).chains.comm] }
    (S.lastDoubling μ) (fun b => ?_) fun a => ?_
  · change (S.lastHole μ).f (L.inc 0 ((S.doubleOnly μ).chains.f b)) = b
    rw [lastHole, Ladder.aug_inc_zero, ← chains_comp]
    exact (chains_congr (S.face_deg_self 0 0) _ (GHom.id _) (fun _ => rfl) b).trans (chains_id _ b)
  · induction a using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add] at ha hb ⊢
      refine Eq.trans ?_ (congrArg₂ (· + ·) ha hb)
      abel
    | of p v =>
      change L.tot.d (S.lastDoubling μ (L.inc p v)) + S.lastDoubling μ (L.tot.d (L.inc p v)) +
        L.inc 0 ((S.doubleOnly μ).chains.f ((S.lastHole μ).f (L.inc p v))) = L.inc p v
      rw [lastDoubling_inc, L.tot_d_inc_succ, map_zsmul (L.V (p + 1)).d, smul_smul, ← mul_pow,
        map_zsmul (L.φ p).f, ← (S.doubleLast μ p).chains.comm v]
      rcases p with _ | p
      · rw [L.tot_d_inc_zero, lastDoubling_inc, lastHole, Ladder.aug_inc_zero]
        change _ + L.inc 0 ((-1 : ℤ) ^ (0 + 1) •
          ((S.shiftConst μ).bdryFaces 0).f ((S.doubleLast μ 0).chains.f v)) + _ + _ = _
        have h : ((S.shiftConst μ).bdryFaces 0).f ((S.doubleLast μ 0).chains.f v) =
            (S.doubleOnly μ).chains.f ((S.lastHoleHom μ).chains.f v) - v := by
          rw [CoeffSys.bdryFaces_apply, Fin.sum_univ_two, ← chains_comp, ← chains_comp,
            ← chains_comp,
            chains_congr (S.face_deg_lt 0 0 0 le_rfl)
              (((S.shiftConst μ).map 0 0).comp (S.doubleLast μ 0))
              ((S.doubleOnly μ).comp (S.lastHoleHom μ)) (fun _ => rfl) v,
            (chains_congr (S.face_deg_self 1 1) (((S.shiftConst μ).map 0 1).comp (S.doubleLast μ 0))
              (GHom.id _) (fun _ => rfl) v).trans (chains_id _ v)]
          simp [sub_eq_add_neg]
        rw [h]
        simp only [zero_add, mul_neg, mul_one, neg_neg, pow_one, one_smul, neg_smul, neg_sub,
          map_sub, map_neg, Fin.reduceLast, Nat.reduceAdd]
        change L.inc 1 ((S.doubleLast μ 0).chains.f ((L.V 0).d v)) + _ +
          -(L.inc 1 ((S.doubleLast μ 0).chains.f ((L.V 0).d v))) + _ = _
        abel
      · rw [L.tot_d_inc_succ, map_add, lastDoubling_inc, lastDoubling_inc, lastHole,
          Ladder.aug_inc_succ, map_zero, map_zero, add_zero, bdryFaces_doubleLast, map_zsmul]
        change _ + _ + (L.inc (p + 2) ((-1 : ℤ) ^ (p + 2) • (S.doubleLast μ (p + 1)).chains.f
            ((-1 : ℤ) ^ (p + 1) • (L.V (p + 1)).d v)) +
          L.inc (p + 1) ((-1 : ℤ) ^ (p + 1) • (S.doubleLast μ p).chains.f
            (((S.shiftConst μ).bdryFaces p).f v))) = _
        generalize ((S.doubleLast μ p).chains.f (((S.shiftConst μ).bdryFaces p).f v)) = A
        rw [map_zsmul (S.doubleLast μ (p + 1)).chains.f]
        change ((-1 : ℤ) * -1) ^ (p + 2) •
            L.inc (p + 2) ((S.doubleLast μ (p + 1)).chains.f ((L.V (p + 1)).d v)) +
          L.inc (p + 1) ((-1 : ℤ) ^ (p + 2) • (A + (-1 : ℤ) ^ (p + 2) • v)) + _ = _
        generalize ((S.doubleLast μ (p + 1)).chains.f ((L.V (p + 1)).d v)) = D
        rw [smul_smul, smul_add, smul_smul, ← mul_pow, ← map_zsmul (L.inc (p + 2)),
          pow_succ (-1 : ℤ) (p + 1)]
        simp only [mul_neg, mul_one, neg_mul, ← mul_pow, neg_smul, map_add, map_neg]
        simp
        abel

/-- **With excision, the augmentation in the induced chains over `Q` is a quasi-isomorphism.** -/
theorem augment_closedFibre_qis (hS : S.Excision) :
    Cx.Qis (S.augment (S.closedFibre μ)) := by
  refine Cx.Qis.of_comp_right (S.fibreToClosed_qis hS μ)
    (Cx.Qis.of_comp_left (collapse_qis (S.π 0) μ) ?_)
  have h : (collapse (S.π 0) μ).comp ((S.augment (S.closedFibre μ)).comp
      (S.fibreToClosed μ).totChains) = (S.lastHole μ).comp (S.collapseLevels μ).tot := by
    refine Cx.Hom.ext (AddMonoidHom.ext fun x => ?_)
    simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of p v =>
      change (collapse (S.π 0) μ).f ((S.augment _).f ((S.fibreToClosed μ).ladder.tot.f
          ((S.fibre μ).ladder.inc p v))) =
        (S.lastHole μ).f ((S.collapseLevels μ).tot.f ((S.fibre μ).ladder.inc p v))
      rw [Ladder.Hom.tot_inc, Ladder.Hom.tot_inc, lastHole]
      rcases p with _ | p
      · rw [augment_inc_zero, Ladder.aug_inc_zero]
        change (collapse (S.π 0) μ).f ((S.constHom _ 0).chains.f
          (((S.fibreToClosed μ).app 0).chains.f v)) = _
        rw [← chains_comp]
        let base : GHom (S.keep 1 (Fin.last 1)) ((S.shiftConst μ).K 0)
            (modCx (μ.comp (S.π 0))) :=
          modHom _ _ (AddMonoidHom.id M) fun g m => by
            change μ (S.π 0 (S.face 0 (Fin.last 1) g)) m = μ (S.π 0 (S.keep 1 (Fin.last 1) g)) m
            rw [← MonoidHom.comp_apply (S.π 0), ← MonoidHom.comp_apply (S.π 0), S.π_face,
              S.π_keep]
        refine (congrArg (collapse (S.π 0) μ).f
          (chains_congr (MonoidHom.comp_id _) _ (inducedMap _ _ (S.keep 1 (Fin.last 1)) (S.π 0)
            (fun e => ?_) _ _ (AddMonoidHom.id M) fun _ _ => rfl) (fun _ => rfl) v)).trans
          ((collapse_natural _ _ _ _ _ _ _ _ _ base (fun _ => rfl) v).trans
            (chains_congr ?_ base (S.lastHoleHom μ) (fun _ => rfl) _))
        · change S.π 0 (S.keep 1 (Fin.last 1) e) = S.π 0 (S.face 0 (Fin.last 1) e)
          rw [← MonoidHom.comp_apply, S.π_keep, ← S.π_face 0 (Fin.last 1)]
          rfl
        · have h := S.keep_face 0 0 0
          rw [S.keep_zero, MonoidHom.id_comp] at h
          exact h.symm
      · rw [augment_inc_succ, Ladder.aug_inc_succ, map_zero]
  rw [h]
  exact (S.lastHole_qis μ).comp ((S.collapseLevels μ).tot_qis fun p => collapse_qis _ _)

end CappingSystem

end StableMappingClass.Closing
