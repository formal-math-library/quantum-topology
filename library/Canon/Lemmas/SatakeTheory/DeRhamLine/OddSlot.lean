import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearComp

/-!
# An odd map in one input of a multilinear map

Let `θ` be maps of degree `-1` and `π` maps of degree zero out of the inputs of a multilinear map.
The map with `θ` in one input and `π` in the others, with the Koszul sign of `θ` passing the inputs
before it, is graded multilinear of degree `-1`.

## Main definitions and results

* `SatakeTheory.oddTuple`: the tuple with `θ` at one position and `π` at the others;
* `SatakeTheory.IsGradedMultilinear.oddTerm`.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} {p : ℕ} {Q P : Fin p → DGModule R.obj}
  {S : Finset (Fin p)} {Y : DGModule R.obj}
  (π : ∀ a, (Q a).carrier →+ (P a).carrier)
  (hπ : ∀ (a : Fin p) {n : ℤ} {u : (Q a).carrier}, u ∈ (Q a).deg n → π a u ∈ (P a).deg n)
  (θ : ∀ a, (Q a).carrier →+ (P a).carrier)
  (hθ : ∀ (a : Fin p) {n : ℤ} {u : (Q a).carrier}, u ∈ (Q a).deg n → θ a u ∈ (P a).deg (n - 1))

/-- The tuple with `θ` applied to the member at `a` and `π` to the others. -/
def oddTuple (x : ∀ b, (Q b).Homog) (a : Fin p) : ∀ b, (P b).Homog :=
  DGModule.slot (mapTuple π hπ x) a ⟨(x a).degree - 1, θ a (x a).val, hθ a (x a).mem⟩

theorem degree_oddTuple (x : ∀ b, (Q b).Homog) (a : Fin p) :
    (fun b => (oddTuple π hπ θ hθ x a b).degree) =
      Function.update (fun b => (x b).degree) a ((x a).degree - 1) :=
  DGModule.degree_slot _ _ _

/-- Replacing the member at `a`. -/
theorem oddTuple_slot_self (x : ∀ b, (Q b).Homog) (a : Fin p) (z : (Q a).Homog) :
    oddTuple π hπ θ hθ (DGModule.slot x a z) a =
      DGModule.slot (mapTuple π hπ x) a ⟨z.degree - 1, θ a z.val, hθ a z.mem⟩ := by
  rw [oddTuple, mapTuple_slot, DGModule.slot, DGModule.slot, Function.update_idem]
  simp only [DGModule.slot, Function.update_self]

/-- Replacing another member. -/
theorem oddTuple_slot_of_ne (x : ∀ b, (Q b).Homog) {a b : Fin p} (h : b ≠ a) (z : (Q b).Homog) :
    oddTuple π hπ θ hθ (DGModule.slot x b z) a =
      DGModule.slot (oddTuple π hπ θ hθ x a) b ⟨z.degree, π b z.val, hπ b z.mem⟩ := by
  rw [oddTuple, mapTuple_slot, DGModule.slot, DGModule.slot, Function.update_comm h]
  simp only [DGModule.slot, Function.update_of_ne h.symm]
  rfl

variable {π hπ θ hθ}
  (hπs : ∀ (a : Fin p) (r : R.obj.carrier) (u : (Q a).carrier), π a (r • u) = r • π a u)
  (hθs : ∀ (a : Fin p) {e : ℤ} (r : R.obj.carrier) (_ : r ∈ R.obj.deg e) (u : (Q a).carrier),
    θ a (r • u) = (e.negOnePow : ℤ) • (r • θ a u))

include hπs hθs in
/-- A multilinear map with an odd map in one input, with its Koszul sign. -/
theorem IsGradedMultilinear.oddTerm {g : (∀ a, (P a).Homog) → Y.carrier}
    (hg : IsGradedMultilinear (𝟙 R.obj) P S Y 0 0 g) {a : Fin p} (ha : a ∈ S) :
    IsGradedMultilinear (𝟙 R.obj) Q S Y (-1) 1 fun x =>
      ((before S a fun b => (x b).degree).negOnePow : ℤ) • g (oddTuple π hπ θ hθ x a) where
  mem x := by
    have h := hg.mem (oddTuple π hπ θ hθ x a)
    rw [degree_oddTuple, Koszul.sum_update _ ha] at h
    refine zsmul_mem ?_ _
    convert h using 2
    ring
  congr {x y} h := by
    refine congrArg₂ (fun (s : ℤ) (w : Y.carrier) => s • w) ?_ (hg.congr fun b hb => ?_)
    · exact congrArg Units.val (congrArg Int.negOnePow (Finset.sum_congr rfl fun b hb => by
        simp only [h b hb]))
    · rcases eq_or_ne b a with rfl | hba
      · simp [oddTuple, h b hb]
      · simp [oddTuple, hba, mapTuple, h b hb]
  map_add {b} hb x n u v hu hv := by
    simp only [DGModule.degree_slot]
    rw [← smul_add]
    congr 1
    rcases eq_or_ne b a with rfl | hba
    · simp only [oddTuple_slot_self]
      refine Eq.trans ?_ (hg.map_add hb (mapTuple π hπ x) _ _ (hθ b hu) (hθ b hv))
      exact congrArg g (congrArg (DGModule.slot _ b)
        (DGModule.Homog.ext rfl (_root_.map_add (θ b) u v)))
    · simp only [oddTuple_slot_of_ne _ _ _ _ _ hba]
      refine Eq.trans ?_ (hg.map_add hb (oddTuple π hπ θ hθ x a) _ _ (hπ b hu) (hπ b hv))
      exact congrArg g (congrArg (DGModule.slot _ b)
        (DGModule.Homog.ext rfl (_root_.map_add (π b) u v)))
  map_smul {b} hb x e r hr := by
    rw [DGModule.degree_slot, before_update a _ hb, DGModule.Homog.smul_degree,
      add_sub_cancel_right]
    let y := oddTuple π hπ θ hθ x a
    have hy : before S b (fun c => (y c).degree) =
        before S b (fun c => (x c).degree) - if a < b then 1 else 0 := by
      rw [degree_oddTuple, before_update b _ ha]
      split_ifs <;> ring
    have hid : ∀ s : R.obj.carrier, (𝟙 R.obj : R.obj ⟶ R.obj).toAlgHom s = s := fun _ => rfl
    rcases eq_or_ne b a with rfl | hba
    · have hr' : (e.negOnePow : ℤ) • r ∈ R.obj.deg e := zsmul_mem hr _
      have hz : oddTuple π hπ θ hθ (DGModule.slot x b ((x b).smul r hr)) b =
          DGModule.slot y b ((y b).smul ((e.negOnePow : ℤ) • r) hr') := by
        rw [oddTuple_slot_self]
        simp only [y, oddTuple, DGModule.slot, Function.update_self, Function.update_idem]
        refine congrArg (Function.update _ b) (DGModule.Homog.ext ?_ ?_)
        · simp only [DGModule.Homog.smul_degree]
          ring
        · exact (hθs b r hr (x b).val).trans (smul_assoc _ r _).symm
      rw [hz, hg.map_smul hb, hid, hy, if_neg (lt_irrefl b), if_neg (lt_irrefl b), hid,
        smul_comm r, sign_smul_smul, sign_smul_smul, smul_assoc, sign_smul_smul]
      refine congrArg₂ (fun (s : ℤ) (w : Y.carrier) => s • w) (negOnePow_congr_of_eq 0 ?_) rfl
      ring
    · have hz : oddTuple π hπ θ hθ (DGModule.slot x b ((x b).smul r hr)) a =
          DGModule.slot y b ((y b).smul r hr) := by
        rw [oddTuple_slot_of_ne _ _ _ _ _ hba]
        refine congrArg (DGModule.slot y b) (DGModule.Homog.ext ?_ ?_)
        · simp only [DGModule.Homog.smul_degree, y, oddTuple, DGModule.slot,
            Function.update_of_ne hba]
          rfl
        · simp only [DGModule.Homog.smul_val, y, oddTuple, DGModule.slot,
            Function.update_of_ne hba]
          exact hπs b r (x b).val
      rw [hz, hg.map_smul hb, hid, hy, smul_comm r, sign_smul_smul, sign_smul_smul]
      refine congrArg₂ (fun (s : ℤ) (w : Y.carrier) => s • w) ?_ rfl
      rcases lt_or_gt_of_ne hba with h | h
      · rw [if_pos h, if_neg h.asymm]
        exact negOnePow_congr_of_eq 0 (by ring)
      · rw [if_neg h.asymm, if_pos h]
        exact negOnePow_congr_of_eq (-e) (by ring)

section Combine

variable {c s : ℤ}

/-- A finite sum of graded multilinear maps is one. -/
theorem IsGradedMultilinear.finsetSum {ι : Type*} (t : Finset ι)
    {f : ι → (∀ a, (Q a).Homog) → Y.carrier}
    (hf : ∀ i ∈ t, IsGradedMultilinear (𝟙 R.obj) Q S Y c s (f i)) :
    IsGradedMultilinear (𝟙 R.obj) Q S Y c s fun x => ∑ i ∈ t, f i x where
  mem x := sum_mem fun i hi => (hf i hi).mem x
  congr h := Finset.sum_congr rfl fun i hi => (hf i hi).congr h
  map_add ha x _ u v hu hv := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).map_add ha x u v hu hv
  map_smul ha x _ r hr := by
    rw [Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).map_smul ha x r hr

/-- The sum of two graded multilinear maps is one. -/
theorem IsGradedMultilinear.add {f g : (∀ a, (Q a).Homog) → Y.carrier}
    (hf : IsGradedMultilinear (𝟙 R.obj) Q S Y c s f)
    (hg : IsGradedMultilinear (𝟙 R.obj) Q S Y c s g) :
    IsGradedMultilinear (𝟙 R.obj) Q S Y c s fun x => f x + g x where
  mem x := add_mem (hf.mem x) (hg.mem x)
  congr h := congrArg₂ (· + ·) (hf.congr h) (hg.congr h)
  map_add ha x _ u v hu hv := by
    rw [hf.map_add ha x u v hu hv, hg.map_add ha x u v hu hv]
    abel
  map_smul ha x _ r hr := by
    rw [hf.map_smul ha x r hr, hg.map_smul ha x r hr, smul_add, smul_add]

/-- A graded multilinear map of degree `-1` followed by an odd map of degree one. -/
theorem IsGradedMultilinear.postcompOdd {T : DGModule R.obj}
    {f : (∀ a, (Q a).Homog) → Y.carrier}
    (hf : IsGradedMultilinear (𝟙 R.obj) Q S Y (-1) 1 f) (L : Y.carrier →+ T.carrier)
    (hmem : ∀ {n : ℤ} {u : Y.carrier}, u ∈ Y.deg n → L u ∈ T.deg (n + 1))
    (hsmul : ∀ {e : ℤ} (r : R.obj.carrier) (_ : r ∈ R.obj.deg e) (u : Y.carrier),
      L (r • u) = (e.negOnePow : ℤ) • (r • L u)) :
    IsGradedMultilinear (𝟙 R.obj) Q S T 0 0 fun x => L (f x) where
  mem x := by
    have h := hmem (hf.mem x)
    convert h using 2
    ring
  congr h := congrArg L (hf.congr h)
  map_add ha x _ u v hu hv := by rw [hf.map_add ha x u v hu hv, _root_.map_add]
  map_smul {a} ha x e r hr := by
    rw [hf.map_smul ha x r hr, map_zsmul]
    refine (congrArg _ (hsmul r hr (f x))).trans ((sign_smul_smul _ _ _).trans ?_)
    exact congrArg (· • (r • L (f x))) (negOnePow_congr_of_eq e (by ring))

end Combine

end SatakeTheory
