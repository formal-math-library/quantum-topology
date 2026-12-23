import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearRegroup
import Canon.Lemmas.SatakeTheory.DeRhamLine.Layers

/-!
# Composing multilinear maps between cones

The maps between cones given by multilinear maps of modules are compatible with composition, with
identities and with operators of degree zero.

## Main results

* `SatakeTheory.Layers.regroupValue_coneValue`: composition;
* `SatakeTheory.Layers.coneValue_derive`: operators that obey the Leibniz rule.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory.Layers

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {p q : ℕ}

section Comp

variable {P Q : Fin p → DGModule R.obj} {P' Q' : Fin q → DGModule R.obj} {Y T : DGModule R.obj}
  (L : ∀ a, Layers (P a) (Q a)) (L' : ∀ j, Layers (P' j) (Q' j)) (L'' : Layers Y T)
  {α : Fin p → Option (Fin q)} {U : Finset (Fin q)} {S : Finset (Fin p)}
  (f : ∀ j, MultilinearMap (𝟙 R.obj) P (fibre α j) (P' j))
  (F : ∀ j, MultilinearMap (𝟙 R.obj) Q (fibre α j) (Q' j))
  {g : (∀ j, (P' j).Homog) → Y.carrier}

/-- The first parts of the values between the cones. -/
theorem fstTuple_values
    (hF : ∀ j x, (F j).toFun x = coneValue L (L' j) (fibre α j) (f j).toFun x)
    (x : ∀ a, (Q a).Homog) :
    fstTuple L' (MultilinearMap.values F x) = MultilinearMap.values f (fstTuple L x) := by
  funext j
  refine DGModule.Homog.ext rfl ?_
  change (L' j).fst ((F j).toFun x) = (f j).toFun (fstTuple L x)
  rw [hF, coneValue, map_add, (L' j).fst_inl, (L' j).fst_inr, add_zero]

/-- The second parts of the values between the cones. -/
theorem snd_values
    (hF : ∀ j x, (F j).toFun x = coneValue L (L' j) (fibre α j) (f j).toFun x)
    {j : Fin q} (x : ∀ a, (Q a).Homog)
    (hsnd : (L' j).snd ((L' j).inr (sndSum L (fibre α j) (f j).toFun x)) =
      sndSum L (fibre α j) (f j).toFun x) :
    (L' j).snd ((F j).toFun x) = sndSum L (fibre α j) (f j).toFun x := by
  rw [hF, coneValue, map_add, (L' j).snd_inl, zero_add, hsnd]

/-- **Maps between cones compose.** -/
theorem regroupValue_coneValue (hS : IsPreimage α U S)
    (hg : IsGradedMultilinear (𝟙 R.obj) P' U Y 0 0 g)
    (hF : ∀ j x, (F j).toFun x = coneValue L (L' j) (fibre α j) (f j).toFun x)
    (hsnd : ∀ j ∈ U, ∀ x, (L' j).snd ((L' j).inr (sndSum L (fibre α j) (f j).toFun x)) =
      sndSum L (fibre α j) (f j).toFun x) (x : ∀ a, (Q a).Homog) :
    regroupValue F (coneValue L' L'' U g) S x = coneValue L L'' S (regroupValue f g S) x := by
  have hfst := fstTuple_values L L' f F hF x
  rw [regroupValue, coneValue, coneValue, smul_add, ← map_zsmul, ← map_zsmul, hfst]
  refine congrArg₂ (· + ·) rfl (congrArg L''.inr ?_)
  rw [sndSum, sndSum, Finset.smul_sum, ← hS.sum (G := Y.carrier)]
  refine Finset.sum_congr rfl fun j hj => ?_
  classical
  let d : Fin p → ℤ := fun b => (x b).degree
  let n : ℤ := (∑ b ∈ fibre α j, d b) - 1
  have hdeg : ∀ a, (fun b => (sndTuple L x a b).degree) = Function.update d a (-1 + d a) :=
    fun a => (degree_oddTuple _ _ _ _ x a).trans (congrArg (Function.update d a) (by ring))
  have hfm : ∀ a ∈ fibre α j, (f j).toFun (sndTuple L x a) ∈ (P' j).deg n := fun a ha => by
    have h := (f j).mem' (sndTuple L x a)
    rw [hdeg a, Koszul.sum_update _ ha] at h
    convert h using 2
    ring
  let u : Fin p → (P' j).carrier := fun a => if a ∈ fibre α j then
    ((before (fibre α j) a d).negOnePow : ℤ) • (f j).toFun (sndTuple L x a) else 0
  have hu : ∀ a, u a ∈ (P' j).deg n := fun a => by
    by_cases ha : a ∈ fibre α j
    · simp only [u, if_pos ha]
      exact zsmul_mem (hfm a ha) _
    · simp only [u, if_neg ha]
      exact zero_mem _
  let G : (P' j).deg n →+ Y.carrier :=
    AddMonoidHom.mk' (fun w => g (DGModule.slot (MultilinearMap.values f (fstTuple L x)) j
      ⟨n, w.1, w.2⟩)) fun w w' => hg.map_add hj _ w.1 w'.1 w.2 w'.2
  have hb : g (sndTuple L' (MultilinearMap.values F x) j) = G (∑ a ∈ fibre α j, ⟨u a, hu a⟩) := by
    refine congrArg g ?_
    change DGModule.slot (fstTuple L' (MultilinearMap.values F x)) j _ = _
    rw [hfst]
    refine congrArg (DGModule.slot _ j) (DGModule.Homog.ext rfl ?_)
    refine (snd_values L L' f F hF x (hsnd j hj x)).trans (Eq.trans ?_
      (AddSubgroup.val_finsetSum _ _ _).symm)
    exact Finset.sum_congr rfl fun a ha => (if_pos ha).symm
  rw [hb, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := mem_fibre.1 ha
  have hG : G ⟨u a, hu a⟩ = ((before (fibre α j) a d).negOnePow : ℤ) •
      g (MultilinearMap.values f (sndTuple L x a)) := by
    rw [show (⟨u a, hu a⟩ : (P' j).deg n) =
      ((before (fibre α j) a d).negOnePow : ℤ) • ⟨_, hfm a ha⟩ from
        Subtype.ext (by simp only [u, if_pos ha]; rfl), map_zsmul]
    refine congrArg (_ • g ·) ?_
    refine Eq.trans ?_ (MultilinearMap.values_slot f ha' (fstTuple L x) _).symm
    refine congrArg (DGModule.slot _ j) (DGModule.Homog.ext ?_ rfl)
    change n = ∑ b ∈ fibre α j, (sndTuple L x a b).degree
    rw [hdeg a, Koszul.sum_update _ ha]
    ring
  rw [hG, regroupValue, hdeg a, sign_smul_smul, sign_smul_smul, sign_smul_smul]
  refine congrArg₂ (fun (s : ℤ) (w : Y.carrier) => s • w) (sign_congr ?_) rfl
  have h := crossing_add_before hS hj ha' d (-1)
  change ((crossing α S d + before U j (fun i => ∑ b ∈ fibre α i, d b) +
    before (fibre α j) a d : ℤ) : ZMod 2) =
      ((before S a d + crossing α S (Function.update d a (-1 + d a)) : ℤ) : ZMod 2)
  push_cast at h ⊢
  linear_combination -h

end Comp

section Derive

variable {P Q : Fin p → DGModule R.obj} {Y T : DGModule R.obj} (L : ∀ a, Layers (P a) (Q a))
  (L' : Layers Y T) {S : Finset (Fin p)} {g : (∀ a, (P a).Homog) → Y.carrier}
  {DP : ∀ a, (P a).carrier →+ (P a).carrier} {DQ : ∀ a, (Q a).carrier →+ (Q a).carrier}
  {DY : Y.carrier →+ Y.carrier} {DT : T.carrier →+ T.carrier}

/-- **Maps between cones commute with operators** of degree zero that act on both parts, by the
Leibniz rule. -/
theorem coneValue_derive
    (hP : ∀ (a : Fin p) {n : ℤ} {u : (P a).carrier}, u ∈ (P a).deg n → DP a u ∈ (P a).deg n)
    (hQ : ∀ (a : Fin p) {n : ℤ} {u : (Q a).carrier}, u ∈ (Q a).deg n → DQ a u ∈ (Q a).deg n)
    (hfst : ∀ a u, (L a).fst (DQ a u) = DP a ((L a).fst u))
    (hsnd : ∀ a u, (L a).snd (DQ a u) = DP a ((L a).snd u))
    (hinl : ∀ v, DT (L'.inl v) = L'.inl (DY v)) (hinr : ∀ v, DT (L'.inr v) = L'.inr (DY v))
    (hg : ∀ y, DY (g y) = ∑ b ∈ S,
      g (DGModule.slot y b ⟨(y b).degree, DP b (y b).val, hP b (y b).mem⟩))
    (x : ∀ a, (Q a).Homog) :
    DT (coneValue L L' S g x) = ∑ b ∈ S, coneValue L L' S g
      (DGModule.slot x b ⟨(x b).degree, DQ b (x b).val, hQ b (x b).mem⟩) := by
  have hdeg : ∀ b, (fun c => (DGModule.slot x b
      (⟨(x b).degree, DQ b (x b).val, hQ b (x b).mem⟩ : (Q b).Homog) c).degree) =
        fun c => (x c).degree := fun b => by
    rw [DGModule.degree_slot]
    exact Function.update_eq_self b _
  have h1 : ∀ b, fstTuple L (DGModule.slot x b ⟨(x b).degree, DQ b (x b).val, hQ b (x b).mem⟩) =
      DGModule.slot (fstTuple L x) b ⟨(fstTuple L x b).degree, DP b (fstTuple L x b).val,
        hP b (fstTuple L x b).mem⟩ := fun b => by
    rw [fstTuple, mapTuple_slot]
    exact congrArg (DGModule.slot _ b) (DGModule.Homog.ext rfl (hfst b _))
  have h2 : ∀ a b, sndTuple L (DGModule.slot x b ⟨(x b).degree, DQ b (x b).val,
      hQ b (x b).mem⟩) a = DGModule.slot (sndTuple L x a) b ⟨(sndTuple L x a b).degree,
        DP b (sndTuple L x a b).val, hP b (sndTuple L x a b).mem⟩ := fun a b => by
    rcases eq_or_ne b a with rfl | h
    · rw [sndTuple, oddTuple_slot_self]
      simp only [sndTuple, oddTuple, DGModule.slot, Function.update_self, Function.update_idem]
      exact congrArg (Function.update _ b) (DGModule.Homog.ext rfl (hsnd b _))
    · rw [sndTuple, oddTuple_slot_of_ne _ _ _ _ _ h]
      simp only [sndTuple, oddTuple, DGModule.slot, Function.update_of_ne h]
      exact congrArg (Function.update _ b) (DGModule.Homog.ext rfl (hfst b _))
  simp only [coneValue, sndSum, Finset.sum_add_distrib, hdeg, h1, h2]
  rw [map_add, hinl, hinr, hg, map_sum]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← map_sum, Finset.sum_comm, map_sum DY]
  refine congrArg L'.inr (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_zsmul, hg, Finset.smul_sum]

end Derive

end SatakeTheory.Layers
