import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorLift
import Canon.Lemmas.SatakeTheory.DeRhamLine.Layers
import Canon.Lemmas.SatakeTheory.DeRhamLine.OperatorConnection

/-!
# Tensor products of cones

Let a multilinear map of semifree modules be universal, that is, let its target be the tensor
product.  Then the map it gives after replacing one input and the target by cones is universal.

## Main results

* `SatakeTheory.Layers.bijective_of_inl`, `SatakeTheory.Layers.bijective_of_inr`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory.Layers

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {p : ℕ}

section Values

variable {P Q : Fin p → DGModule R.obj} {S : Finset (Fin p)} {Y T : DGModule R.obj}
  (L : ∀ a, Layers (P a) (Q a)) (L' : Layers Y T) (g : MultilinearMap (𝟙 R.obj) P S Y)
  (x : ∀ a, (P a).Homog)

/-- A homogeneous element of the first part. -/
def inlHomog (x : Y.Homog) : T.Homog :=
  ⟨x.degree, L'.inl x.val, L'.inl_mem x.mem⟩

/-- A homogeneous shifted element. -/
def inrHomog (x : Y.Homog) : T.Homog :=
  ⟨x.degree + 1, L'.inr x.val, L'.inr_mem x.mem⟩

/-- A tuple of elements of the first parts. -/
def inlTuple : ∀ a, (Q a).Homog := fun a => (L a).inlHomog (x a)

/-- A tuple of elements of the first parts and one shifted element. -/
def inrTuple (a : Fin p) : ∀ b, (Q b).Homog :=
  DGModule.slot (inlTuple L x) a ((L a).inrHomog (x a))

/-- The value between cones on elements of the first parts. -/
theorem coneValue_inlTuple :
    coneValue L L' S g.toFun (inlTuple L x) = L'.inl (g.toFun x) := by
  have h₁ : fstTuple L (inlTuple L x) = x :=
    funext fun a => DGModule.Homog.ext rfl ((L a).fst_inl _)
  have h₂ : sndSum L S g.toFun (inlTuple L x) = 0 := Finset.sum_eq_zero fun a ha =>
    (congrArg _ (slot_zero g ha _ _ ((L a).snd_inl _))).trans (smul_zero _)
  rw [coneValue, h₁, h₂, map_zero, add_zero]

variable {L} in
/-- The value between cones with a shifted element in one input. -/
theorem coneValue_inrTuple {a : Fin p} (ha : a ∈ S) (hL : ∀ u, (L a).snd ((L a).inr u) = u) :
    coneValue L L' S g.toFun (inrTuple L x a) =
      ((before S a fun b => (x b).degree).negOnePow : ℤ) • L'.inr (g.toFun x) := by
  let z := inrTuple L x a
  have hz : z a = (L a).inrHomog (x a) := Function.update_self _ _ _
  have h₁ : g.toFun (fstTuple L z) = 0 := by
    refine (congrArg g.toFun (Function.update_eq_self a (fstTuple L z)).symm).trans
      (slot_zero g ha _ _ ?_)
    exact (congrArg (fun w : (Q a).Homog => (L a).fst w.val) hz).trans ((L a).fst_inr _)
  have h₂ : sndSum L S g.toFun z =
      ((before S a fun b => (x b).degree).negOnePow : ℤ) • g.toFun x := by
    refine (Finset.sum_eq_single a (fun b hb hba => ?_) fun h => absurd ha h).trans ?_
    · have hzb : z b = inlTuple L x b := Function.update_of_ne hba _ _
      refine (congrArg _ (slot_zero g hb _ _ ?_)).trans (smul_zero _)
      exact (congrArg (fun w : (Q b).Homog => (L b).snd w.val) hzb).trans ((L b).snd_inl _)
    · refine congrArg₂ (fun (s : ℤ) w => s • w) ?_ (congrArg g.toFun (funext fun b => ?_))
      · refine congrArg (fun n : ℤ => (n.negOnePow : ℤ)) ?_
        rw [show (fun b => (z b).degree) = Function.update (fun b => (x b).degree) a _ from
          DGModule.degree_slot _ _ _, before_update a _ ha, if_neg (lt_irrefl a), add_zero]
      · rcases eq_or_ne b a with rfl | hba
        · refine (Function.update_self _ _ _).trans (DGModule.Homog.ext ?_ ?_)
          · exact (congrArg (fun w : (Q b).Homog => w.degree - 1) hz).trans
              (add_sub_cancel_right _ _)
          · exact (congrArg (fun w : (Q b).Homog => (L b).snd w.val) hz).trans (hL _)
        · refine (Function.update_of_ne hba _ _).trans ?_
          have hzb : z b = inlTuple L x b := Function.update_of_ne hba _ _
          exact DGModule.Homog.ext (congrArg (fun w : (Q b).Homog => w.degree) hzb)
            ((congrArg (fun w : (Q b).Homog => (L b).fst w.val) hzb).trans ((L b).fst_inl _))
  rw [coneValue, h₁, h₂, map_zero, zero_add, map_zsmul]

end Values

section Bijective

variable {Y T : DGModule R.obj} (L : Layers Y T)

/-- The shifted part is linear up to the signs of the scalars. -/
theorem twist_smul_inr (r : R.obj.carrier) (u : Y.carrier) :
    Twist.twist R.obj r • L.inr u = L.inr (r • u) := by
  induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => rw [map_zero, zero_smul, zero_smul, map_zero]
  | add a b ha hb => rw [map_add, add_smul, add_smul, map_add, ha, hb]
  | @homogeneous m a =>
    rw [Twist.twist_apply a.2, L.inr_smul a.1 a.2 u]
    exact smul_assoc _ _ _

/-- A map to a cone is bijective if it is on both parts. -/
theorem bijective_of_parts {U W : Type*} [AddCommGroup U] [AddCommGroup W] {c : W →+ T.carrier}
    {c₀ : U →+ Y.carrier} (hc₀ : Function.Bijective c₀) {I J : U →+ W}
    (hI : ∀ u, c (I u) = L.inl (c₀ u)) (hJ : ∀ u, c (J u) = L.inr (c₀ u))
    (hJ₀ : ∀ u, L.inr (c₀ u) = 0 → J u = 0) (h : ∀ w, ∃ u v, w = I u + J v) :
    Function.Bijective c := by
  refine ⟨(injective_iff_map_eq_zero c).2 fun w hw => ?_, fun t => ?_⟩
  · obtain ⟨u, v, rfl⟩ := h w
    rw [map_add, hI, hJ] at hw
    have h₁ : c₀ u = 0 := by
      have := congrArg L.fst hw
      rwa [map_add, L.fst_inl, L.fst_inr, add_zero, map_zero] at this
    rw [h₁, map_zero, zero_add] at hw
    rw [hJ₀ v hw, (injective_iff_map_eq_zero c₀).1 hc₀.1 u h₁, map_zero, zero_add]
  · obtain ⟨u, hu⟩ := hc₀.2 (L.fst t)
    obtain ⟨v, hv⟩ := hc₀.2 (L.snd t)
    exact ⟨I u + J v, by rw [map_add, hI, hJ, hu, hv, L.inl_add_inr]⟩

end Bijective

section Tensor

variable {M N : Fin p → SemifreeModule R.obj}
  (L : ∀ a, Layers (M a).toDGModule (N a).toDGModule) (S : Finset (Fin p))

/-- The tensor product of the first parts, in the tensor product. -/
def tensorInl : (semifreeTensor (𝟙 R.obj) M S).toDGModule.carrier →+
    (semifreeTensor (𝟙 R.obj) N S).toDGModule.carrier :=
  ((semifreeTensor (𝟙 R.obj) M S).extend (semifreeTensor (𝟙 R.obj) N S).toDGModule fun i =>
    (semifreeTensorMap (𝟙 R.obj) N S).toFun (inlTuple L (genTuple i))).toAddMonoidHom

/-- The tensor product of the first parts and the shifted part of one module, in the tensor
product. -/
def tensorInr (a : Fin p) : (semifreeTensor (𝟙 R.obj) M S).toDGModule.carrier →+
    (semifreeTensor (𝟙 R.obj) N S).toDGModule.carrier :=
  show (Gens M S →₀ R.obj.carrier) →+ _ from Finsupp.liftAddHom fun i =>
    AddMonoidHom.mk' (fun r => Twist.twist R.obj r •
      ((before S a fun b => (genTuple i b).degree).negOnePow : ℤ) •
        (semifreeTensorMap (𝟙 R.obj) N S).toFun (inrTuple L (genTuple i) a))
      fun r s => by rw [map_add, add_smul]

theorem tensorInl_smul_gen (i : Gens M S) (r : R.obj.carrier) :
    tensorInl L S (r • ((semifreeTensor (𝟙 R.obj) M S).gen i).val) =
      r • (semifreeTensorMap (𝟙 R.obj) N S).toFun (inlTuple L (genTuple i)) :=
  (map_smul ((semifreeTensor (𝟙 R.obj) M S).extend (semifreeTensor (𝟙 R.obj) N S).toDGModule _)
    r _).trans (congrArg (r • ·) ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)))

theorem tensorInr_smul_gen (a : Fin p) (i : Gens M S) (r : R.obj.carrier) :
    tensorInr L S a (r • ((semifreeTensor (𝟙 R.obj) M S).gen i).val) =
      Twist.twist R.obj r • ((before S a fun b => (genTuple i b).degree).negOnePow : ℤ) •
        (semifreeTensorMap (𝟙 R.obj) N S).toFun (inrTuple L (genTuple i) a) := by
  have h : r • ((semifreeTensor (𝟙 R.obj) M S).gen i).val = (Finsupp.single i r :
      Gens M S →₀ R.obj.carrier) := by
    refine (Finsupp.smul_single r i (1 : R.obj.carrier)).trans ?_
    rw [smul_eq_mul, mul_one]
  exact (congrArg (tensorInr L S a) h).trans (Finsupp.liftAddHom_apply_single _ _ _)

variable {S} {Y T : DGModule R.obj} (L' : Layers Y T)
  {g : MultilinearMap (𝟙 R.obj) (fun a => (M a).toDGModule) S Y}
  {c₀ : (semifreeTensor (𝟙 R.obj) M S).toDGModule ⟶ Y}
  (hc₀ : ∀ x, c₀.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M S).toFun x) = g.toFun x)
  {c : (semifreeTensor (𝟙 R.obj) N S).toDGModule ⟶ T}
  (hc : ∀ z, c.toLinearMap ((semifreeTensorMap (𝟙 R.obj) N S).toFun z) =
    coneValue L L' S g.toFun z)

include hc₀ hc

theorem apply_tensorInl (u : (semifreeTensor (𝟙 R.obj) M S).toDGModule.carrier) :
    c.toLinearMap (tensorInl L S u) = L'.inl (c₀.toLinearMap u) := by
  refine DFunLike.congr_fun (SemifreeModule.addHom_ext_gen
    (f := c.toLinearMap.toAddMonoidHom.comp (tensorInl L S))
    (g := L'.inl.comp c₀.toLinearMap.toAddMonoidHom) fun i r => ?_) u
  have h₀ : c₀.toLinearMap ((semifreeTensor (𝟙 R.obj) M S).gen i).val = g.toFun (genTuple i) :=
    (congrArg c₀.toLinearMap (semifreeTensorMap_genTuple (𝟙 R.obj) M S i)).symm.trans (hc₀ _)
  refine (congrArg c.toLinearMap (tensorInl_smul_gen L S i r)).trans ?_
  rw [map_smul, hc, coneValue_inlTuple, ← L'.inl_smul, ← h₀, ← map_smul]
  rfl

theorem apply_tensorInr {a : Fin p} (ha : a ∈ S) (hL : ∀ u, (L a).snd ((L a).inr u) = u)
    (u : (semifreeTensor (𝟙 R.obj) M S).toDGModule.carrier) :
    c.toLinearMap (tensorInr L S a u) = L'.inr (c₀.toLinearMap u) := by
  refine DFunLike.congr_fun (SemifreeModule.addHom_ext_gen
    (f := c.toLinearMap.toAddMonoidHom.comp (tensorInr L S a))
    (g := L'.inr.comp c₀.toLinearMap.toAddMonoidHom) fun i r => ?_) u
  have h₀ : c₀.toLinearMap ((semifreeTensor (𝟙 R.obj) M S).gen i).val = g.toFun (genTuple i) :=
    (congrArg c₀.toLinearMap (semifreeTensorMap_genTuple (𝟙 R.obj) M S i)).symm.trans (hc₀ _)
  refine (congrArg c.toLinearMap (tensorInr_smul_gen L S a i r)).trans ?_
  rw [map_smul, map_zsmul, hc, coneValue_inrTuple L' g _ ha hL, sign_smul_smul, ← two_mul,
    Int.negOnePow_two_mul, Units.val_one, one_smul, twist_smul_inr, ← h₀, ← map_smul]
  rfl

omit hc₀ hc

theorem exists_tensorInl_add
    {J : (semifreeTensor (𝟙 R.obj) M S).toDGModule.carrier →+
      (semifreeTensor (𝟙 R.obj) N S).toDGModule.carrier}
    (h : ∀ (b : Gens N S) (r : R.obj.carrier),
      ∃ u v, r • ((semifreeTensor (𝟙 R.obj) N S).gen b).val = tensorInl L S u + J v)
    (w : (semifreeTensor (𝟙 R.obj) N S).toDGModule.carrier) :
    ∃ u v, w = tensorInl L S u + J v := by
  let w' : Gens N S →₀ R.obj.carrier := w
  change ∃ u v, w' = tensorInl L S u + J v
  induction w' using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by rw [map_zero, map_zero]; exact (add_zero _).symm⟩
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨u₁, v₁, e₁⟩ := h₁
    obtain ⟨u₂, v₂, e₂⟩ := h₂
    refine ⟨u₁ + u₂, v₁ + v₂, (congrArg₂ (· + ·) e₁ e₂).trans ?_⟩
    rw [map_add, map_add]
    exact add_add_add_comm _ _ _ _
  | single b r =>
    obtain ⟨u, v, e⟩ := h b r
    refine ⟨u, v, Eq.trans ?_ e⟩
    refine Eq.trans ?_ (Finsupp.smul_single r b (1 : R.obj.carrier)).symm
    rw [smul_eq_mul, mul_one]

/-- A tuple of generators of the first parts. -/
theorem genTuple_eq_inlTuple {b : Gens N S} {i : Gens M S}
    (h : ∀ a : S, (N a.1).gen (b a) = (L a.1).inlHomog ((M a.1).gen (i a))) {a : Fin p}
    (ha : a ∈ S) : genTuple b a = inlTuple L (genTuple i) a :=
  (genTuple_of_mem b ha).trans ((h ⟨a, ha⟩).trans
    (congrArg (L a).inlHomog (genTuple_of_mem i ha)).symm)

/-- A combination of a tuple of generators of the first parts. -/
theorem smul_gen_eq_tensorInl {b : Gens N S} {i : Gens M S}
    (h : ∀ a : S, (N a.1).gen (b a) = (L a.1).inlHomog ((M a.1).gen (i a)))
    (r : R.obj.carrier) : r • ((semifreeTensor (𝟙 R.obj) N S).gen b).val =
      tensorInl L S (r • ((semifreeTensor (𝟙 R.obj) M S).gen i).val) := by
  rw [tensorInl_smul_gen, ← semifreeTensorMap_genTuple]
  exact congrArg (r • ·) ((semifreeTensorMap (𝟙 R.obj) N S).congr' fun a ha =>
    genTuple_eq_inlTuple L h ha)

/-- A combination of a tuple of generators with one shifted member. -/
theorem smul_gen_eq_tensorInr {a₀ : Fin p} (ha₀ : a₀ ∈ S) {b : Gens N S} {i : Gens M S}
    (h : ∀ a : S, (a.1 = a₀ ∧ (N a.1).gen (b a) = (L a.1).inrHomog ((M a.1).gen (i a))) ∨
      (a.1 ≠ a₀ ∧ (N a.1).gen (b a) = (L a.1).inlHomog ((M a.1).gen (i a))))
    (r : R.obj.carrier) : r • ((semifreeTensor (𝟙 R.obj) N S).gen b).val =
      tensorInr L S a₀ ((((before S a₀ fun b => (genTuple i b).degree).negOnePow : ℤ) •
        Twist.twist R.obj r) • ((semifreeTensor (𝟙 R.obj) M S).gen i).val) := by
  rw [tensorInr_smul_gen, map_zsmul, SemifreeModule.twist_twist, smul_assoc, smul_comm r,
    sign_smul_smul, ← two_mul, Int.negOnePow_two_mul, Units.val_one, one_smul,
    ← semifreeTensorMap_genTuple]
  refine congrArg (r • ·) ((semifreeTensorMap (𝟙 R.obj) N S).congr' fun a ha => ?_)
  refine (genTuple_of_mem b ha).trans ?_
  rcases h ⟨a, ha⟩ with ⟨rfl, h'⟩ | ⟨hne, h'⟩
  · exact h'.trans ((congrArg (L a).inrHomog (genTuple_of_mem i ha)).symm.trans
      (Function.update_self (β := fun a => ((N a).toDGModule).Homog) a _ _).symm)
  · have hz : inrTuple L (genTuple i) a₀ a = inlTuple L (genTuple i) a :=
      Function.update_of_ne hne _ _
    exact h'.trans ((congrArg (L a).inlHomog (genTuple_of_mem i ha)).symm.trans hz.symm)

include hc₀ hc in
/-- Tensor products of modules without shifted elements. -/
theorem bijective_of_inl
    (hN : ∀ a ∈ S, ∀ i : (N a).basis, ∃ i', (N a).gen i = (L a).inlHomog ((M a).gen i'))
    (hL' : L'.inr = 0) (hb : Function.Bijective c₀.toLinearMap) :
    Function.Bijective c.toLinearMap := by
  refine bijective_of_parts L' (c := c.toLinearMap.toAddMonoidHom)
    (c₀ := c₀.toLinearMap.toAddMonoidHom) hb (I := tensorInl L S) (J := 0)
    (apply_tensorInl L L' hc₀ hc) (fun u => by rw [hL']; exact map_zero c.toLinearMap)
    (fun _ _ => rfl) (exists_tensorInl_add L fun b r => ?_)
  choose i hi using fun a : S => hN a.1 a.2 (b a)
  exact ⟨_, 0, (smul_gen_eq_tensorInl L hi r).trans (add_zero _).symm⟩

include hc₀ hc in
/-- **Tensor products with one cone.** -/
theorem bijective_of_inr {a₀ : Fin p} (ha₀ : a₀ ∈ S)
    (hN : ∀ a ∈ S, a ≠ a₀ → ∀ i : (N a).basis,
      ∃ i', (N a).gen i = (L a).inlHomog ((M a).gen i'))
    (hN₀ : ∀ i : (N a₀).basis, (∃ i', (N a₀).gen i = (L a₀).inlHomog ((M a₀).gen i')) ∨
      ∃ i', (N a₀).gen i = (L a₀).inrHomog ((M a₀).gen i'))
    (hL : ∀ u, (L a₀).snd ((L a₀).inr u) = u) (hL' : ∀ u, L'.snd (L'.inr u) = u)
    (hb : Function.Bijective c₀.toLinearMap) : Function.Bijective c.toLinearMap := by
  classical
  refine bijective_of_parts L' (c := c.toLinearMap.toAddMonoidHom)
    (c₀ := c₀.toLinearMap.toAddMonoidHom) hb (I := tensorInl L S) (J := tensorInr L S a₀)
    (apply_tensorInl L L' hc₀ hc) (apply_tensorInr L L' hc₀ hc ha₀ hL) (fun u hu => ?_)
    (exists_tensorInl_add L fun b r => ?_)
  · have h := (hL' (c₀.toLinearMap u)).symm.trans ((congrArg L'.snd hu).trans (map_zero L'.snd))
    rw [(injective_iff_map_eq_zero c₀.toLinearMap).1 hb.1 u h, map_zero]
  rcases hN₀ (b ⟨a₀, ha₀⟩) with ⟨i₀, h₀⟩ | ⟨i₀, h₀⟩
  · have h : ∀ a : S, ∃ i', (N a.1).gen (b a) = (L a.1).inlHomog ((M a.1).gen i') := fun a => by
      obtain ⟨a, ha⟩ := a
      rcases eq_or_ne a a₀ with rfl | hne
      · exact ⟨i₀, h₀⟩
      · exact hN a ha hne _
    choose i hi using h
    exact ⟨_, 0, (smul_gen_eq_tensorInl L hi r).trans ((add_zero _).symm.trans
      (congrArg (_ + ·) (map_zero (tensorInr L S a₀)).symm))⟩
  · have h : ∀ a : S, ∃ i',
        (a.1 = a₀ ∧ (N a.1).gen (b a) = (L a.1).inrHomog ((M a.1).gen i')) ∨
          (a.1 ≠ a₀ ∧ (N a.1).gen (b a) = (L a.1).inlHomog ((M a.1).gen i')) := fun a => by
      obtain ⟨a, ha⟩ := a
      rcases eq_or_ne a a₀ with rfl | hne
      · exact ⟨i₀, Or.inl ⟨rfl, h₀⟩⟩
      · obtain ⟨i', hi'⟩ := hN a ha hne (b ⟨a, ha⟩)
        exact ⟨i', Or.inr ⟨hne, hi'⟩⟩
    choose i hi using h
    exact ⟨0, _, (smul_gen_eq_tensorInr L ha₀ hi r).trans ((zero_add _).symm.trans
      (congrArg (· + _) (map_zero (tensorInl L S)).symm))⟩

end Tensor

end SatakeTheory.Layers
