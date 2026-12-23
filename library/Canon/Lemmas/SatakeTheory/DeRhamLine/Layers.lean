import Canon.Lemmas.SatakeTheory.DeRhamLine.OddSlot
import Canon.Lemmas.SatakeTheory.DeRhamLine.ConeConnection

/-!
# Multilinear maps between cones

The elements of the cone of an endomorphism `φ` of a dg module `P` are pairs of elements of `P`.
A multilinear map of modules that commutes with the endomorphisms of one input and of the target
gives a multilinear map with this input and the target replaced by the cones.

## Main definitions and results

* `SatakeTheory.Layers P Q`: a dg module `Q` that is the cone of an endomorphism of `P`, or `P`
  itself, with `Layers.refl` and `Layers.cone`;
* `SatakeTheory.Layers.exists_multilinearMap`: the map between the cones.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A dg module `Q` whose elements are the sums of an element of `P` and a shifted one, with the
differential of the cone of an endomorphism of `P`.  There may be no shifted elements. -/
structure Layers (P Q : DGModule R.obj) where
  /-- The part in `P`. -/
  fst : Q.carrier →+ P.carrier
  /-- The shifted part. -/
  snd : Q.carrier →+ P.carrier
  /-- An element of `P`, in `Q`. -/
  inl : P.carrier →+ Q.carrier
  /-- A shifted element, in `Q`. -/
  inr : P.carrier →+ Q.carrier
  /-- The endomorphism. -/
  map : P ⟶ P
  fst_mem : ∀ {n : ℤ} {u : Q.carrier}, u ∈ Q.deg n → fst u ∈ P.deg n
  snd_mem : ∀ {n : ℤ} {u : Q.carrier}, u ∈ Q.deg n → snd u ∈ P.deg (n - 1)
  inl_mem : ∀ {n : ℤ} {u : P.carrier}, u ∈ P.deg n → inl u ∈ Q.deg n
  inr_mem : ∀ {n : ℤ} {u : P.carrier}, u ∈ P.deg n → inr u ∈ Q.deg (n + 1)
  fst_smul : ∀ (r : R.obj.carrier) (u : Q.carrier), fst (r • u) = r • fst u
  snd_smul : ∀ {e : ℤ} (r : R.obj.carrier) (_ : r ∈ R.obj.deg e) (u : Q.carrier),
    snd (r • u) = (e.negOnePow : ℤ) • (r • snd u)
  inl_smul : ∀ (r : R.obj.carrier) (u : P.carrier), inl (r • u) = r • inl u
  inr_smul : ∀ {e : ℤ} (r : R.obj.carrier) (_ : r ∈ R.obj.deg e) (u : P.carrier),
    inr (r • u) = (e.negOnePow : ℤ) • (r • inr u)
  fst_d : ∀ u, fst (Q.d u) = P.d (fst u) + map.toLinearMap (snd u)
  snd_d : ∀ u, snd (Q.d u) = -P.d (snd u)
  inl_d : ∀ u, Q.d (inl u) = inl (P.d u)
  inr_d : ∀ u, Q.d (inr u) = inl (map.toLinearMap u) - inr (P.d u)
  inl_add_inr : ∀ u, inl (fst u) + inr (snd u) = u
  fst_inl : ∀ u, fst (inl u) = u
  fst_inr : ∀ u, fst (inr u) = 0
  snd_inl : ∀ u, snd (inl u) = 0

namespace Layers

/-- A dg module without shifted elements. -/
def refl (P : DGModule R.obj) : Layers P P where
  fst := AddMonoidHom.id _
  snd := 0
  inl := AddMonoidHom.id _
  inr := 0
  map := 0
  fst_mem h := h
  snd_mem _ := zero_mem _
  inl_mem h := h
  inr_mem _ := zero_mem _
  fst_smul _ _ := rfl
  snd_smul _ _ _ := by simp
  inl_smul _ _ := rfl
  inr_smul _ _ _ := by simp
  fst_d _ := by simp
  snd_d _ := by simp
  inl_d _ := rfl
  inr_d _ := by simp
  inl_add_inr _ := by simp
  fst_inl _ := rfl
  fst_inr _ := rfl
  snd_inl _ := rfl

section Cone

variable {M : SemifreeModule R.obj} (φ : M.toDGModule ⟶ M.toDGModule)

/-- The element of the cone with given parts. -/
def conePart (y x : M.toDGModule.carrier) : (SemifreeModule.cone φ).toDGModule.carrier :=
  SemifreeModule.conePair (N := M) (M := M) y x

theorem conePart_add (y y' x x' : M.toDGModule.carrier) :
    conePart φ (y + y') (x + x') = conePart φ y x + conePart φ y' x' :=
  SemifreeModule.conePair_add _ _ _ _

theorem d_conePart (y x : M.toDGModule.carrier) :
    (SemifreeModule.cone φ).toDGModule.d (conePart φ y x) =
      conePart φ (M.toDGModule.d y + φ.toLinearMap x) (-M.toDGModule.d x) :=
  SemifreeModule.extendD_conePair φ y x

theorem smul_conePart {e : ℤ} {r : R.obj.carrier} (hr : r ∈ R.obj.deg e)
    (y x : M.toDGModule.carrier) :
    r • conePart φ y x = conePart φ (r • y) ((e.negOnePow : ℤ) • (r • x)) :=
  (SemifreeModule.smul_conePair r _ _).trans (congrArg (conePart φ (r • y))
    ((congrArg (fun s : R.obj.carrier => s • x) (Twist.twist_apply hr)).trans (smul_assoc _ r x)))

theorem smul_conePart_zero (r : R.obj.carrier) (y : M.toDGModule.carrier) :
    r • conePart φ y 0 = conePart φ (r • y) 0 :=
  (SemifreeModule.smul_conePair r _ _).trans (congrArg (conePart φ (r • y))
    (smul_zero (A := M.toDGModule.carrier) (Twist.twist R.obj r)))

/-- The first elements of the cone. -/
def coneInl : M.toDGModule.carrier →+ (SemifreeModule.cone φ).toDGModule.carrier :=
  AddMonoidHom.mk' (fun u => conePart φ u 0) fun u v => by rw [← conePart_add, add_zero]

/-- The shifted elements of the cone. -/
def coneInr : M.toDGModule.carrier →+ (SemifreeModule.cone φ).toDGModule.carrier :=
  AddMonoidHom.mk' (fun u => conePart φ 0 u) fun u v => by rw [← conePart_add, add_zero]

theorem coneInl_add_coneInr (y x : M.toDGModule.carrier) :
    coneInl φ y + coneInr φ x = conePart φ y x := by
  change conePart φ y 0 + conePart φ 0 x = _
  rw [← conePart_add, add_zero, zero_add]

/-- The first part of an element of the cone. -/
def coneFst : (SemifreeModule.cone φ).toDGModule.carrier →+ M.toDGModule.carrier :=
  SemifreeModule.coneTargetPart (N := M) (M := M)

/-- The second part of an element of the cone. -/
def coneSnd : (SemifreeModule.cone φ).toDGModule.carrier →+ M.toDGModule.carrier :=
  SemifreeModule.coneSourcePart (N := M) (M := M)

theorem conePart_parts (u : (SemifreeModule.cone φ).toDGModule.carrier) :
    conePart φ (coneFst φ u) (coneSnd φ u) = u :=
  SemifreeModule.conePair_coneTargetPart_coneSourcePart u

theorem coneFst_conePart (y x : M.toDGModule.carrier) : coneFst φ (conePart φ y x) = y :=
  SemifreeModule.coneTargetPart_conePair _ _

theorem coneSnd_conePart (y x : M.toDGModule.carrier) : coneSnd φ (conePart φ y x) = x :=
  SemifreeModule.coneSourcePart_conePair _ _

/-- The cone of an endomorphism of a semifree module. -/
def cone : Layers M.toDGModule (SemifreeModule.cone φ).toDGModule where
  fst := coneFst φ
  snd := coneSnd φ
  inl := coneInl φ
  inr := coneInr φ
  map := φ
  fst_mem h := SemifreeModule.coneTargetPart_mem φ h
  snd_mem h := SemifreeModule.coneSourcePart_mem φ h
  inl_mem h := SemifreeModule.conePair_mem φ h (zero_mem _)
  inr_mem {n u} h := SemifreeModule.conePair_mem φ (zero_mem _) (by rwa [add_sub_cancel_right])
  fst_smul r u := SemifreeModule.coneTargetPart_smul r u
  snd_smul {e} r hr u := by
    obtain ⟨y, x, rfl⟩ : ∃ y x, conePart φ y x = u := ⟨_, _, conePart_parts φ u⟩
    rw [smul_conePart φ hr, coneSnd_conePart, coneSnd_conePart]
  inl_smul r u := (smul_conePart_zero φ r u).symm
  inr_smul {e} r hr u := by
    have h : r • coneInr φ u = coneInr φ ((e.negOnePow : ℤ) • (r • u)) :=
      (smul_conePart φ hr 0 u).trans (congrArg (conePart φ · _) (smul_zero r))
    rw [h, map_zsmul, sign_smul_smul, negOnePow_congr_of_eq (n := 0) e (by ring),
      Int.negOnePow_zero, Units.val_one, one_smul]
  fst_d u := by
    obtain ⟨y, x, rfl⟩ : ∃ y x, conePart φ y x = u := ⟨_, _, conePart_parts φ u⟩
    rw [d_conePart, coneFst_conePart, coneFst_conePart, coneSnd_conePart]
  snd_d u := by
    obtain ⟨y, x, rfl⟩ : ∃ y x, conePart φ y x = u := ⟨_, _, conePart_parts φ u⟩
    rw [d_conePart, coneSnd_conePart, coneSnd_conePart]
  inl_d u := by
    change (SemifreeModule.cone φ).toDGModule.d (conePart φ u 0) = conePart φ (M.toDGModule.d u) 0
    rw [d_conePart, map_zero, map_zero, add_zero, neg_zero]
  inr_d u := by
    refine (d_conePart φ 0 u).trans ?_
    rw [map_zero, zero_add, ← coneInl_add_coneInr, map_neg, sub_eq_add_neg]
  inl_add_inr u := by
    rw [coneInl_add_coneInr, conePart_parts]
  fst_inl u := coneFst_conePart φ u 0
  fst_inr u := coneFst_conePart φ 0 u
  snd_inl u := coneSnd_conePart φ u 0

end Cone

section Multilinear

variable {p : ℕ} {P Q : Fin p → DGModule R.obj} {S : Finset (Fin p)} {Y T : DGModule R.obj}
  (L : ∀ a, Layers (P a) (Q a))

/-- The first parts of the members of a tuple. -/
def fstTuple (x : ∀ a, (Q a).Homog) : ∀ a, (P a).Homog :=
  mapTuple (fun a => (L a).fst) (fun a _ _ h => (L a).fst_mem h) x

/-- The second part of the member at `a` with the first parts of the others. -/
def sndTuple (x : ∀ a, (Q a).Homog) (a : Fin p) : ∀ a, (P a).Homog :=
  oddTuple (fun a => (L a).fst) (fun a _ _ h => (L a).fst_mem h) (fun a => (L a).snd)
    (fun a _ _ h => (L a).snd_mem h) x a

/-- The sum over the inputs of the values at the second part of one of them and the first parts of
the others, with the Koszul signs. -/
def sndSum (S : Finset (Fin p)) (g : (∀ a, (P a).Homog) → Y.carrier) (x : ∀ a, (Q a).Homog) :
    Y.carrier :=
  ∑ a ∈ S, ((before S a fun b => (x b).degree).negOnePow : ℤ) • g (sndTuple L x a)

variable (g : MultilinearMap (𝟙 R.obj) P S Y) (ψ : Y ⟶ Y)

/-- The map vanishes where an input does. -/
theorem slot_zero {b : Fin p} (hb : b ∈ S)
    (y : ∀ a, (P a).Homog) {n : ℤ} {u : (P b).carrier} (hu : u ∈ (P b).deg n) (h : u = 0) :
    g.toFun (DGModule.slot y b ⟨n, u, hu⟩) = 0 := by
  subst h
  exact (g.inSlot hb y n).map_zero

variable {g ψ}

/-- The differential of one member and the first parts. -/
theorem fst_boundary_mem (x : ∀ a, (Q a).Homog) (b : Fin p) :
    (L b).map.toLinearMap ((L b).snd (x b).val) ∈ (P b).deg ((x b).degree - 1) :=
  (L b).map.map_mem ((L b).snd_mem (x b).mem)

/-- A value with the first part of a differential at one input, another part being given. -/
theorem toFun_slot_fst_boundary {b : Fin p} (hb : b ∈ S) (x : ∀ a, (Q a).Homog)
    (y : ∀ a, (P a).Homog) :
    g.toFun (DGModule.slot y b ⟨(x b).boundary.degree, (L b).fst (x b).boundary.val,
        (L b).fst_mem (x b).boundary.mem⟩) =
      g.toFun (DGModule.slot y b (fstTuple L x b).boundary) +
        g.toFun (DGModule.slot y b ⟨(x b).degree - 1, _, fst_boundary_mem L x b⟩) := by
  refine Eq.trans ?_ (g.map_add' hb y _ _ (fstTuple L x b).boundary.mem (fst_boundary_mem L x b))
  exact congrArg g.toFun (congrArg (DGModule.slot y b)
    (DGModule.Homog.ext rfl ((L b).fst_d (x b).val)))

/-- The first parts with the differential in one input. -/
theorem sum_fstTuple_boundary
    (hψ : ∀ b ∈ S, (L b).snd = 0 ∨ ∀ y : ∀ a, (P a).Homog,
      g.toFun (DGModule.slot y b ⟨(y b).degree, (L b).map.toLinearMap (y b).val,
        (L b).map.map_mem (y b).mem⟩) = ψ.toLinearMap (g.toFun y))
    (x : ∀ a, (Q a).Homog) :
    ∑ b ∈ S, ((before S b fun c => (x c).degree).negOnePow : ℤ) •
        g.toFun (fstTuple L (DGModule.slot x b (x b).boundary)) =
      Y.d (g.toFun (fstTuple L x)) + ψ.toLinearMap (sndSum L S g.toFun x) := by
  rw [g.d_apply', sndSum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_zsmul, fstTuple, mapTuple_slot]
  refine (congrArg _ (toFun_slot_fst_boundary L hb x (fstTuple L x))).trans ((smul_add _ _ _).trans
    (congrArg₂ (· + ·) rfl (congrArg (((before S b fun c => (x c).degree).negOnePow : ℤ) • ·) ?_)))
  rcases hψ b hb with h | h
  · have h0 : (L b).snd (x b).val = 0 := by rw [h]; rfl
    rw [slot_zero g hb _ _ (by rw [h0, map_zero]), sndTuple, oddTuple, slot_zero g hb _ _ h0,
      map_zero]
  · refine Eq.trans (congrArg g.toFun ?_) (h (sndTuple L x b))
    simp only [sndTuple, oddTuple, DGModule.slot, Function.update_self, Function.update_idem]
    rfl

/-- The sum over the second parts with the differential in one input. -/
theorem sum_sndSum_boundary
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (L a).snd = 0 ∨ (L b).snd = 0) (x : ∀ a, (Q a).Homog) :
    ∑ b ∈ S, ((before S b fun c => (x c).degree).negOnePow : ℤ) •
        sndSum L S g.toFun (DGModule.slot x b (x b).boundary) =
      -Y.d (sndSum L S g.toFun x) := by
  have hsnd : ∀ a, (fun c => (sndTuple L x a c).degree) =
      Function.update (fun c => (x c).degree) a ((x a).degree - 1) := fun a =>
    degree_oddTuple _ _ _ _ x a
  simp only [sndSum, Finset.smul_sum]
  rw [Finset.sum_comm, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_zsmul, g.d_apply', Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [DGModule.degree_slot, before_update a _ hb, DGModule.Homog.boundary_degree, hsnd a,
    before_update b _ ha, sign_smul_smul, sign_smul_smul]
  rcases eq_or_ne b a with rfl | hba
  · rw [← smul_neg]
    congr 1
    have hz : sndTuple L (DGModule.slot x b (x b).boundary) b =
        DGModule.slot (sndTuple L x b) b ⟨(x b).degree - 1 - 1, -(P b).d ((L b).snd (x b).val),
          neg_mem ((P b).d_mem ((L b).snd_mem (x b).mem))⟩ := by
      rw [sndTuple, oddTuple_slot_self]
      simp only [sndTuple, oddTuple, DGModule.slot, Function.update_idem]
      exact congrArg (Function.update _ b) (DGModule.Homog.ext rfl ((L b).snd_d (x b).val))
    rw [hz]
    refine ((g.inSlot hb (sndTuple L x b) ((x b).degree - 1 - 1)).map_neg
      ⟨_, (P b).d_mem ((L b).snd_mem (x b).mem)⟩).trans (congrArg (- g.toFun ·) ?_)
    simp only [sndTuple, oddTuple, DGModule.slot, Function.update_self]
    rfl
  · have hz : sndTuple L (DGModule.slot x b (x b).boundary) a =
        DGModule.slot (sndTuple L x a) b ⟨(x b).boundary.degree, (L b).fst (x b).boundary.val,
          (L b).fst_mem (x b).boundary.mem⟩ := oddTuple_slot_of_ne _ _ _ _ x hba _
    have h0 : g.toFun (DGModule.slot (sndTuple L x a) b
        ⟨(x b).degree - 1, _, fst_boundary_mem L x b⟩) = 0 := by
      rcases hS a ha b hb hba.symm with h | h
      · have h' : (L a).snd (x a).val = 0 := by rw [h]; rfl
        rw [sndTuple, oddTuple, DGModule.slot, DGModule.slot, Function.update_comm hba.symm]
        exact slot_zero g ha _ _ h'
      · exact slot_zero g hb _ _ (by rw [h]; exact map_zero _)
    have hb' : sndTuple L x a b = fstTuple L x b := Function.update_of_ne hba _ _
    have hneg : ∀ (n : ℤ) (v : Y.carrier), -((n.negOnePow : ℤ) • v) =
        ((n + 1).negOnePow : ℤ) • v := fun n v => by
      rw [Int.negOnePow_succ, Units.val_neg, neg_smul]
    rw [hz, toFun_slot_fst_boundary L hb x (sndTuple L x a), h0, add_zero, hb', hneg]
    refine congrArg (· • _) ?_
    rcases lt_or_gt_of_ne hba with h | h
    · rw [if_pos h, if_neg h.asymm]
      exact negOnePow_congr_of_eq (-1) (by ring)
    · rw [if_neg h.asymm, if_pos h]
      exact negOnePow_congr_of_eq 0 (by ring)

variable (L' : Layers Y T)

/-- The value of the map between the cones on a tuple. -/
def coneValue (S : Finset (Fin p)) (g : (∀ a, (P a).Homog) → Y.carrier) (x : ∀ a, (Q a).Homog) :
    T.carrier :=
  L'.inl (g (fstTuple L x)) + L'.inr (sndSum L S g x)

/-- The value between the cones is graded multilinear. -/
theorem isGradedMultilinear_coneValue
    {g : (∀ a, (P a).Homog) → Y.carrier} (hg : IsGradedMultilinear (𝟙 R.obj) P S Y 0 0 g) :
    IsGradedMultilinear (𝟙 R.obj) Q S T 0 0 (coneValue L L' S g) := by
  have hs : IsGradedMultilinear (𝟙 R.obj) Q S Y (-1) 1 (sndSum L S g) :=
    IsGradedMultilinear.finsetSum S fun a ha => IsGradedMultilinear.oddTerm
      (fun b r u => (L b).fst_smul r u) (fun b _ r hr u => (L b).snd_smul r hr u) hg ha
  refine IsGradedMultilinear.add ?_
    (IsGradedMultilinear.postcompOdd hs L'.inr L'.inr_mem L'.inr_smul)
  have h := (hg.precomp (χ := 𝟙 R.obj) (M' := Q) (fun a => (L a).fst)
    (fun a _ _ h => (L a).fst_mem h) fun a r u => (L a).fst_smul r u).postcomp (χ := 𝟙 R.obj)
      L'.inl L'.inl_mem L'.inl_smul
  rwa [Category.comp_id, Category.comp_id] at h

/-- A multilinear map that commutes with the endomorphisms of at most one input and of the target
gives a multilinear map between the cones. -/
theorem exists_multilinearMap (g : MultilinearMap (𝟙 R.obj) P S Y)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (L a).snd = 0 ∨ (L b).snd = 0)
    (hψ : ∀ b ∈ S, (L b).snd = 0 ∨ ∀ y : ∀ a, (P a).Homog,
      g.toFun (DGModule.slot y b ⟨(y b).degree, (L b).map.toLinearMap (y b).val,
        (L b).map.map_mem (y b).mem⟩) = L'.map.toLinearMap (g.toFun y)) :
    ∃ h : MultilinearMap (𝟙 R.obj) Q S T, ∀ x, h.toFun x = coneValue L L' S g.toFun x := by
  refine ⟨(isGradedMultilinear_coneValue L L' g.isGradedMultilinear).toMultilinearMap fun x => ?_,
    fun _ => rfl⟩
  simp only [coneValue, smul_add, Finset.sum_add_distrib]
  simp only [← map_zsmul, ← map_sum]
  rw [sum_fstTuple_boundary L hψ, sum_sndSum_boundary L hS, map_add, map_add, L'.inl_d, L'.inr_d,
    map_neg]
  abel

end Multilinear

end Layers

end SatakeTheory
