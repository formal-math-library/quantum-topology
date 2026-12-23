/-
Doubling the hole `0` is adding a protected handle in front.
-/
import Canon.Lemmas.StableMappingClass.Boundaries.Comparison
import Canon.Lemmas.StableMappingClass.Closing.DiscSystem
import Canon.Lemmas.StableMappingClass.Closing.Protected.Holed

/-!
# Doubling a hole and adding a protected handle

Under the isomorphisms of the disc groups with the protected stabilisers the hole `0` is the one
that is not glued.  Doubling it and gluing a one-holed torus on the new hole puts a protected
handle in front: it is the extension of automorphisms along the shift of the handles.

## Main results

* `StableMappingClass.Closing.gluedHom_framedMap_double`: on framed automorphisms.
* `StableMappingClass.Closing.protectedEquiv_double`: on the groups.
-/

open Surface Surface.Johnson
open StableMappingClass.Boundaries

noncomputable section

namespace StableMappingClass.Closing

variable {h k : ℕ}

variable (h k) in
/-- The choice of all handles but the first one. -/
def frontShift : Fin (k + h) ↪o Fin (k + 1 + h) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i + 1, by omega⟩) fun a b hab => by
    have := Fin.lt_def.1 hab
    exact Fin.lt_def.2 (Nat.add_lt_add_right this 1)

/-- The values of the shift. -/
@[simp]
theorem frontShift_val (i : Fin (k + h)) : (frontShift h k i : ℕ) = i + 1 := rfl

/-- What a shift of all handles by one passes over. -/
theorem skip_of_val_succ {m n : ℕ} (hn : n = m + 1) (T : Fin m ↪o Fin n)
    (hT : ∀ i, (T i : ℕ) = i + 1) (i : Fin m) :
    Handles.skip T (T i) = Handles.comm ⟨0, by omega⟩ := by
  subst hn
  obtain rfl : T = frontEmb m := RelEmbedding.ext fun j => Fin.ext (by simp [hT])
  rw [hT]
  exact skip_frontEmb _ i.isLt.le

/-- Extending along such a shift agrees on homology with adding a handle at the back. -/
theorem trivialMap_stabExt_of_val {m n : ℕ} (hn : n = m + 1) (T : Fin m ↪o Fin n)
    (hT : ∀ i, (T i : ℕ) = i + 1) {q : ℕ}
    (hback : Function.Bijective (GroupStability.trivialMap (Handles.stabExt (backEmb m)) q)) :
    Function.Bijective (GroupStability.trivialMap (Handles.stabExt T) q) := by
  subst hn
  obtain rfl : T = frontEmb m := RelEmbedding.ext fun j => Fin.ext (by simp [hT])
  rw [trivialMap_stabExt_front]
  exact hback

variable (h k) in
/-- The shift of the handles by one, on the free groups. -/
def shiftHom : WholeGroup h k →* WholeGroup h (k + 1) :=
  FreeGroup.map (Sum.map (frontShift h k) (frontShift h k))

/-- The shift of a protected `a`. -/
theorem shiftHom_genA_castAdd (j : Fin k) :
    shiftHom h k (genA (Fin.castAdd h j)) = genA (Fin.castAdd h j.succ) := by
  simp only [shiftHom, genA, FreeGroup.map.of, Sum.map_inl]
  exact congrArg FreeGroup.of (congrArg Sum.inl (Fin.ext (by simp)))

/-- The shift of a protected `b`. -/
theorem shiftHom_genB_castAdd (j : Fin k) :
    shiftHom h k (genB (Fin.castAdd h j)) = genB (Fin.castAdd h j.succ) := by
  simp only [shiftHom, genB, FreeGroup.map.of, Sum.map_inr]
  exact congrArg FreeGroup.of (congrArg Sum.inr (Fin.ext (by simp)))

/-- The shift of a product of protected `a j`. -/
theorem shiftHom_sufA (m : ℕ) : shiftHom h k (sufA h m) = sufA h (m + 1) := by
  rw [sufA, sufA, map_list_prod, List.map_drop, List.map_ofFn, List.ofFn_succ,
    List.drop_succ_cons]
  simp only [Function.comp_def, shiftHom_genA_castAdd]

/-- The shift of a loop round a hole. -/
theorem shiftHom_holeLoop (j : Fin k) : shiftHom h k (holeLoop h j) = holeLoop h j.succ := by
  simp [holeLoop, shiftHom_sufA, shiftHom_genA_castAdd, shiftHom_genB_castAdd]

/-- The shift of a crossing loop. -/
theorem shiftHom_crossLoop (j : Fin k) : shiftHom h k (crossLoop h j) = crossLoop h j.succ := by
  simp [crossLoop, shiftHom_sufA, shiftHom_genB_castAdd]

/-- The inclusion along the shift is the shift, conjugated by the first commutator. -/
theorem incl_frontShift (x : WholeGroup h k) :
    Handles.incl (frontShift h k) x =
      Handles.comm ⟨0, by omega⟩ * shiftHom h k x * (Handles.comm ⟨0, by omega⟩)⁻¹ := by
  rw [← MulAut.conj_apply]
  refine DFunLike.congr_fun (f := Handles.incl (frontShift h k))
    (g := (MulAut.conj (Handles.comm ⟨0, by omega⟩)).toMonoidHom.comp (shiftHom h k)) ?_ x
  refine FreeGroup.ext_hom _ _ fun y => ?_
  rw [Handles.incl_of, Handles.inclGen, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, shiftHom, FreeGroup.map.of,
    skip_of_val_succ (by omega) (frontShift h k) frontShift_val]

/-- The extension along the shift commutes with it. -/
theorem ext_frontShift_shiftHom (α : MulAut (WholeGroup h k)) (x : WholeGroup h k) :
    Handles.ext (frontShift h k) α (shiftHom h k x) = shiftHom h k (α x) := by
  refine DFunLike.congr_fun
    (f := (Handles.ext (frontShift h k) α).toMonoidHom.comp (shiftHom h k))
    (g := (shiftHom h k).comp α.toMonoidHom) ?_ x
  refine FreeGroup.ext_hom _ _ fun y => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [show shiftHom h k (FreeGroup.of y) =
    FreeGroup.of (Sum.map (frontShift h k) (frontShift h k) y) by simp [shiftHom],
    Handles.ext_apply, Handles.extHom_of_map, incl_frontShift,
    skip_of_val_succ (by omega) (frontShift h k) frontShift_val]
  generalize Handles.comm (⟨0, _⟩ : Fin (k + 1 + h)) = D
  simp [mul_assoc]

/-- Doubling the hole `0` moves the loop of another hole along. -/
theorem holedMap_double_circle_succ (j : Fin k) :
    holedMap h (doubleMap k 0) (circle h k j.succ) = circle h (k + 1) j.succ.succ := by
  have hf : fibre (doubleMap k 0) j.succ = [j.succ.succ] :=
    (pairwise_fibre _ _).eq_of_mem_iff (List.pairwise_singleton _ _) fun x => by
      have := x.isLt
      simp only [mem_fibre, List.mem_singleton, Fin.ext_iff, doubleMap_val, Fin.val_succ,
        Fin.val_zero]
      by_cases h0 : 0 < (x : ℕ) <;> simp [h0]
      omega
  simp [holedMap_circle, fibreProd, hf]

/-- Gluing after doubling the hole `0` is the shift of gluing. -/
theorem holedToWhole_double (y : holedGroup h k) :
    holedToWhole h (k + 1) (holedMap h (doubleMap k 0) y) = shiftHom h k (holedToWhole h k y) := by
  rw [← cutToHoled_holedToCut y]
  generalize holedToCut h k y = x
  refine DFunLike.congr_fun
    (f := ((holedToWhole h (k + 1)).comp (holedMap h (doubleMap k 0))).comp (cutToHoled h k))
    (g := ((shiftHom h k).comp (holedToWhole h k)).comp (cutToHoled h k))
    (FreeGroup.ext_hom _ _ ?_) x
  rintro (s | j)
  · rcases s with i | i <;>
      · simp only [
            MonoidHom.comp_apply, cutToHoled, holedToWhole, holedToCut, FreeGroup.lift_apply_of,
          Sum.elim_inl, Sum.elim_inr, holedMap_handle, liftHom_handle, cutHom_of, cutGen, shiftHom,
          genA, genB, FreeGroup.map.of, Sum.map_inl, Sum.map_inr]
        congr 2
        exact Fin.ext (by simp; omega)
  · simp [cutToHoled, holedMap_double_circle_succ, holedToWhole_circle_succ, shiftHom_holeLoop]

/-- The first handle is not in the range of the shift. -/
theorem castAdd_zero_notMem_range :
    Fin.castAdd h (0 : Fin (k + 1)) ∉ Set.range (frontShift h k) := by
  rintro ⟨i, hi⟩
  exact absurd (congrArg Fin.val hi) (by simp)

/-- **Doubling the hole `0` glues to the extension along the shift.** -/
theorem gluedHom_framedMap_double {s : framedAut h k} (hs : s ∈ normalisedAut h k 0) :
    gluedHom h (k + 1) (framedMap h (doubleMap k 0) s) =
      Handles.ext (frontShift h k) (gluedHom h k s) := by
  have hd0 : doubleMap k 0 0 = 0 := Fin.ext (by simp [doubleMap_val])
  have hd1 : doubleMap k 0 1 = 0 := Fin.ext (by simp [doubleMap_val])
  set T := frontShift h k
  set α := gluedHom h k s
  have hfix : ∀ x, α x = gluedEnd s x := fun x => rfl
  have hQ : Handles.ext T α (sufA h (1 : ℕ)) = sufA h (1 : ℕ) := by
    rw [← shiftHom_sufA 0, ext_frontShift_shiftHom, hfix, gluedEnd_sufA]
  have ha : Handles.ext T α (genA (Fin.castAdd h (0 : Fin (k + 1)))) =
      genA (Fin.castAdd h (0 : Fin (k + 1))) :=
    Handles.ext_of_notMem T α (x := Sum.inl _) castAdd_zero_notMem_range
  have hb : Handles.ext T α (genB (Fin.castAdd h (0 : Fin (k + 1)))) =
      genB (Fin.castAdd h (0 : Fin (k + 1))) :=
    Handles.ext_of_notMem T α (x := Sum.inr _) castAdd_zero_notMem_range
  refine MulEquiv.toMonoidHom_injective (whole_hom_ext (fun y => ?_) fun j => ?_)
  · simp only [MulEquiv.coe_toMonoidHom, gluedHom_apply, gluedEnd_holedToWhole]
    rw [← cutToHoled_holedToCut y]
    generalize holedToCut h (k + 1) y = x
    refine DFunLike.congr_fun
      (f := (holedToWhole h (k + 1)).comp
        ((framedMap h (doubleMap k 0) s).1.right.toMonoidHom.comp (cutToHoled h (k + 1))))
      (g := (Handles.ext T α).toMonoidHom.comp
        ((holedToWhole h (k + 1)).comp (cutToHoled h (k + 1))))
      (FreeGroup.ext_hom _ _ ?_) x
    have himg : ∀ y', holedToWhole h (k + 1) (transportEnd (doubleMap k 0) s
        (holedMap h (doubleMap k 0) y')) =
          Handles.ext T α (holedToWhole h (k + 1) (holedMap h (doubleMap k 0) y')) := fun y' => by
      rw [transportEnd_holedMap, holedToWhole_double, holedToWhole_double,
        ext_frontShift_shiftHom, hfix, gluedEnd_holedToWhole]
    rintro (s' | j)
    · have e : cutToHoled h (k + 1) (FreeGroup.of (Sum.inl s')) =
          holedMap h (doubleMap k 0) (FreeGroup.of (Sum.inl s')) := by simp [cutToHoled]
      simpa [e] using himg (FreeGroup.of (Sum.inl s'))
    · induction j using Fin.cases with
      | zero =>
        have e : Handles.ext T α (holeLoop h (0 : Fin (k + 1))) = holeLoop h (0 : Fin (k + 1)) := by
          simp [holeLoop, hQ, ha, hb]
        simp only [cutToHoled, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
          Function.comp_apply, FreeGroup.lift_apply_of, Sum.elim_inr, Fin.succ_zero_eq_one,
          framedMap_right, transportEnd_circle, hd1, mem_normalisedAut.1 hs, map_one, inv_one,
          one_mul, mul_one]
        rw [show (1 : Fin (k + 1 + 1)) = (0 : Fin (k + 1)).succ from rfl,
          holedToWhole_circle_succ, e]
      | succ j =>
        have e : cutToHoled h (k + 1) (FreeGroup.of (Sum.inr j.succ)) =
            holedMap h (doubleMap k 0) (circle h k j.succ) := by
          simp [cutToHoled, holedMap_double_circle_succ]
        simpa [e] using himg (circle h k j.succ)
  · simp only [MulEquiv.coe_toMonoidHom, gluedHom_apply, gluedEnd_crossLoop, framedMap_left]
    induction j using Fin.cases with
    | zero =>
      rw [show (0 : Fin (k + 1)).succ = 1 from rfl, hd1, mem_normalisedAut.1 hs]
      simp [crossLoop, hQ, hb]
    | succ j =>
      have hd : doubleMap k 0 j.succ.succ = j.succ := Fin.ext (by simp [doubleMap_val])
      rw [hd, holedToWhole_double, ← shiftHom_crossLoop, ext_frontShift_shiftHom, hfix,
        gluedEnd_crossLoop, map_mul, map_inv]

/-- A protected handle of the target comes from a protected handle or is the new one. -/
theorem protected_frontShift (j : Fin (k + h)) (hj : (frontShift h k j : ℕ) < k + 1) :
    (j : ℕ) < k := by
  rw [frontShift_val] at hj
  omega

/-- **Doubling the hole `0` is adding a protected handle in front.** -/
theorem protectedEquiv_double :
    (protectedEquiv h (k + 1)).toMonoidHom.comp (discMap h (doubleMap k 0)) =
      (protectedExt (frontShift h k) protected_frontShift).comp
        (protectedEquiv h k).toMonoidHom := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨⟨s, hs⟩, rfl⟩ := (normalisedEquiv h k 0).surjective x
  have hd : discMap h (doubleMap k 0) (normalisedEquiv h k 0 ⟨s, hs⟩) =
      normalisedEquiv h (k + 1) 0 ⟨framedMap h (doubleMap k 0) s,
        framedMap_mem_normalisedAut _ (Fin.ext (by simp [doubleMap_val])) hs⟩ := rfl
  refine Subtype.ext ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hd, protectedEquiv_normalised]
  rw [gluedHom_framedMap_double hs, ← protectedEquiv_normalised ⟨s, hs⟩]
  rfl

end StableMappingClass.Closing
