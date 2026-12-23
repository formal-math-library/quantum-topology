import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Links3.Proofs.StableMappingClass.AbelianisedTorelli
import Canon.Lemmas.StableMappingClass.Kernel.WindowTau
import Canon.Published3.Surface.TorelliStabilisation

/-!
# The extension of mapping classes from a subsurface

A choice of `k` of the `g` handles of a surface with one boundary circle gives a subsurface of genus
`k`, once the arcs from the handles to the base point are chosen. Where the chosen handles are not
consecutive, the proofs lead these arcs past the other handles on one side and the official version
on the other side. The two extensions of mapping classes from the subsurface are conjugate by a
diffeomorphism of the surface that carries the one subsurface to the other and acts trivially on the
homology. The generators `a i`, `b i` of the proofs are the official generators `(i, 0)`, `(i, 1)`.

## Main results

* `exists_conj_ext`: the two extensions are conjugate, by an element of the Torelli group.
* `exists_conj_torelliExt`: the same for the stabilisation maps of the Torelli groups.
-/

open StableMappingClass StableMappingClass.Handles
open Surface (surfaceRelator)
open Surface.Johnson (expo genA genB wordStabilizer)
open StableMappingClass.Johnson (wordTorelli mem_wordTorelli_iff)
open Published3.Links.AbelianisedTorelli
open scoped commutatorElement

noncomputable section

namespace Published3.Links.SubsurfaceExtension

variable {k g : ℕ} (T : Fin k ↪o Fin g)

theorem countBelow_mono {m n : ℕ} (h : m ≤ n) : countBelow T m ≤ countBelow T n :=
  Finset.card_le_card fun _ hi => by simp_all; omega

theorem rename_prefixWord_eq {m : ℕ} (hm : m ≤ g) : rename g (prefixWord g m) =
    Fin.partialProd (fun j : Fin g =>
      ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆)
        ⟨m, Nat.lt_succ_of_le hm⟩ := by
  induction m with
  | zero => exact (map_one _).trans (Fin.partialProd_zero _).symm
  | succ m ih =>
    have h := Fin.partialProd_succ (fun j : Fin g =>
      ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) ⟨m, hm⟩
    rw [prefixWord, dif_pos (show m < g from hm), map_mul, ih (Nat.le_of_succ_le hm)]
    exact h.symm

/-- The product of the commutators of the chosen handles below a handle. -/
theorem rename_prefixWord (j : Fin g) : rename k (prefixWord k (countBelow T j)) =
    Fin.partialProd (Function.extend T (fun j =>
      ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) 1) j.castSucc := by
  have hk : countBelow T j ≤ k := (countBelow_mono T j.2.le).trans (countBelow_self T).le
  rw [rename_prefixWord_eq hk]
  refine (partialProd_extend T _ _ _ fun l => ⟨fun h => ?_, fun h => ?_⟩).symm
  · exact (countBelow_succ_apply T l).ge.trans (countBelow_mono T h)
  · by_contra hl
    have h1 := countBelow_mono T (not_lt.1 hl)
    rw [countBelow_apply] at h1
    exact absurd h (not_lt.2 h1)

theorem rename_map (w : FreeGroup (Fin k ⊕ Fin k)) :
    rename g (FreeGroup.map (Sum.map T T) w) = FreeGroup.map (Prod.map T id) (rename k w) := by
  suffices (rename g).toMonoidHom.comp (FreeGroup.map (Sum.map T T)) =
    (FreeGroup.map (Prod.map T id)).comp (rename k).toMonoidHom from DFunLike.congr_fun this w
  refine FreeGroup.ext_hom _ _ fun y => ?_
  rcases y with i | i <;> rfl

theorem stabilise_rename_map (α : MulAut (FreeGroup (Fin k ⊕ Fin k))) (y : Fin k ⊕ Fin k) :
    BoundaryAut.stabilise T (MulAut.congr (rename k) α) (rename g (FreeGroup.of (Sum.map T T y))) =
      rename g (FreeGroup.map (Sum.map T T) (α (FreeGroup.of y))) := by
  rw [← FreeGroup.map.of, rename_map, BoundaryAut.stabilise_map, rename_map]
  simp

theorem stabilise_rename_of_notMem (α : MulAut (FreeGroup (Fin k ⊕ Fin k))) {x : Fin g ⊕ Fin g}
    (hx : Sum.elim id id x ∉ Set.range T) {p : FreeGroup (Fin k ⊕ Fin k)}
    (hp : p = prefixWord k (countBelow T (Sum.elim id id x : Fin g))) :
    BoundaryAut.stabilise T (MulAut.congr (rename k) α) (rename g (FreeGroup.of x)) =
      rename g (FreeGroup.map (Sum.map T T) ((α p)⁻¹ * p) * FreeGroup.of x *
        (FreeGroup.map (Sum.map T T) ((α p)⁻¹ * p))⁻¹) := by
  have h := fun t => BoundaryAut.stabilise_of_notMem T (MulAut.congr (rename k) α) hx t
    (rename_prefixWord T _)
  rw [← hp] at h
  have hφ : MulAut.congr (rename k) α (rename k p) = rename k (α p) := by simp
  rw [map_mul, map_mul, map_inv, rename_map, map_mul, map_inv, ← hφ]
  rcases x with i | i
  · exact h 0
  · exact h 1

/-- The element by which the generators of a handle that is not chosen are conjugated. -/
def shift (x : Fin g ⊕ Fin g) : FreeGroup (Fin g ⊕ Fin g) :=
  incl T ((prefixWord k (countBelow T (Sum.elim id id x : Fin g)))⁻¹ * surfaceRelator k)

/-- The change of subsurface, as an endomorphism of the fundamental group. -/
def change : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
  FreeGroup.lift (Function.extend (Sum.map T T) (inclGen T) fun x =>
    shift T x * FreeGroup.of x * (shift T x)⁻¹)

theorem change_map (w : FreeGroup (Fin k ⊕ Fin k)) :
    change T (FreeGroup.map (Sum.map T T) w) = incl T w := by
  suffices (change T).comp (FreeGroup.map (Sum.map T T)) = incl T from DFunLike.congr_fun this w
  refine FreeGroup.ext_hom _ _ fun y => ?_
  rw [MonoidHom.comp_apply, FreeGroup.map.of, change, FreeGroup.lift_apply_of,
    (sumMap_injective T).extend_apply, incl_of]

theorem change_of_notMem {x : Fin g ⊕ Fin g} (hx : Sum.elim id id x ∉ Set.range T) :
    change T (FreeGroup.of x) = shift T x * FreeGroup.of x * (shift T x)⁻¹ := by
  rw [change, FreeGroup.lift_apply_of, Function.extend_apply']
  rintro ⟨y, rfl⟩
  exact hx ⟨Sum.elim id id y, by rcases y with i | i <;> rfl⟩

/-- The change of subsurface carries the official extension to that of the proofs. -/
theorem change_stabilise {α : MulAut (FreeGroup (Fin k ⊕ Fin k))} (hα : α ∈ wordStabilizer k)
    (w : FreeGroup (Fin g ⊕ Fin g)) :
    change T ((rename g).symm (BoundaryAut.stabilise T (MulAut.congr (rename k) α) (rename g w))) =
      ext T α (change T w) := by
  suffices (change T).comp ((rename g).symm.toMonoidHom.comp ((BoundaryAut.stabilise T
      (MulAut.congr (rename k) α)).toMonoidHom.comp (rename g).toMonoidHom)) =
    (ext T α).toMonoidHom.comp (change T) from DFunLike.congr_fun this w
  refine FreeGroup.ext_hom _ _ (forall_gen T (fun y => ?_) fun x hx => ?_)
  · change change T ((rename g).symm (BoundaryAut.stabilise T (MulAut.congr (rename k) α)
      (rename g (FreeGroup.of (Sum.map T T y))))) =
        ext T α (change T (FreeGroup.of (Sum.map T T y)))
    rw [stabilise_rename_map, MulEquiv.symm_apply_apply, change_map, ← FreeGroup.map.of, change_map,
      ext_incl]
  · change change T ((rename g).symm (BoundaryAut.stabilise T (MulAut.congr (rename k) α)
      (rename g (FreeGroup.of x)))) = ext T α (change T (FreeGroup.of x))
    have hα' : α (surfaceRelator k) = surfaceRelator k := MulAction.mem_stabilizer_iff.1 hα
    rw [stabilise_rename_of_notMem T α hx rfl, MulEquiv.symm_apply_apply, change_of_notMem T hx]
    simp only [map_mul, map_inv, change_map, change_of_notMem T hx, shift, ext_incl, hα',
      ext_of_notMem T α hx]
    group

theorem change_surjective : Function.Surjective (change T) := by
  have h1 : ∀ w, incl T w ∈ (change T).range := fun w => ⟨_, change_map T w⟩
  have h2 : ∀ x, Sum.elim id id x ∉ Set.range T → FreeGroup.of x ∈ (change T).range := by
    intro x hx
    have hs : shift T x ∈ (change T).range := h1 _
    have h : shift T x * FreeGroup.of x * (shift T x)⁻¹ ∈ (change T).range :=
      ⟨_, change_of_notMem T hx⟩
    rwa [Subgroup.mul_mem_cancel_right _ (inv_mem hs), Subgroup.mul_mem_cancel_left _ hs] at h
  have h3 : ∀ m, skip T m ∈ (change T).range := fun m => by
    induction m with
    | zero => exact one_mem _
    | succ m ih =>
      rw [skip]
      refine mul_mem ih ?_
      split_ifs with h h'
      · exact one_mem _
      · have ha := h2 (.inl ⟨m, h⟩) h'
        have hb := h2 (.inr ⟨m, h⟩) h'
        exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
      · exact one_mem _
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x, rfl⟩
  refine forall_gen T (p := fun x => FreeGroup.of x ∈ (change T).range) (fun y => ?_) h2 x
  have h := h1 (FreeGroup.of y)
  rwa [incl_of, inclGen, Subgroup.mul_mem_cancel_right _ (inv_mem (h3 _)),
    Subgroup.mul_mem_cancel_left _ (h3 _)] at h

theorem change_prefixWord {m : ℕ} (hm : m ≤ g) : change T (prefixWord g m) =
    incl T (surfaceRelator k) * skip T m * (incl T (surfaceRelator k))⁻¹ *
      incl T (prefixWord k (countBelow T m)) := by
  induction m with
  | zero => simp [prefixWord, countBelow]
  | succ m ih =>
    have hm' : m < g := hm
    rw [prefixWord, dif_pos hm', map_mul, ih hm'.le]
    by_cases h : (⟨m, hm'⟩ : Fin g) ∈ Set.range T
    · obtain ⟨i, hi⟩ := h
      obtain rfl : (T i : ℕ) = m := congrArg Fin.val hi
      have h1 : Handles.comm (T i) = FreeGroup.map (Sum.map T T) (Handles.comm i) :=
        (map_commutatorElement (FreeGroup.map (Sum.map T T)) (genA i) (genB i)).symm
      rw [skip_succ_of_mem T ⟨i, rfl⟩, countBelow_succ_apply, prefixWord, dif_pos i.isLt, map_mul,
        countBelow_apply, h1, change_map, mul_assoc]
    · rw [countBelow_succ_of_notMem T (m := ⟨m, hm'⟩) h, skip_succ_of_notMem T (m := ⟨m, hm'⟩) h,
        map_commutatorElement, change_of_notMem T (x := .inl ⟨m, hm'⟩) h,
        change_of_notMem T (x := .inr ⟨m, hm'⟩) h]
      simp only [shift, map_mul, map_inv, Sum.elim_inl, Sum.elim_inr, id, commutatorElement_def]
      group

theorem change_surfaceRelator : change T (surfaceRelator g) = surfaceRelator g := by
  rw [← prefixWord_self, change_prefixWord T le_rfl, countBelow_self, prefixWord_self,
    inv_mul_cancel_right, prefixWord_eq T g le_rfl, countBelow_self, prefixWord_self]

theorem expo_change (w : FreeGroup (Fin g ⊕ Fin g)) : expo (change T w) = expo w := by
  suffices (FreeGroup.exponentVector _).comp (change T) = FreeGroup.exponentVector _ from
    congrArg Multiplicative.toAdd (DFunLike.congr_fun this w)
  refine FreeGroup.ext_hom _ _ (forall_gen T (fun y => ?_) fun x hx => ?_)
  · rw [MonoidHom.comp_apply, ← FreeGroup.map.of, change_map, incl_of, inclGen, FreeGroup.map.of,
      map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  · rw [MonoidHom.comp_apply, change_of_notMem T hx, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- **The two extensions from a subsurface** are conjugate by an element of the Torelli group of the
surface, which does not depend on the mapping class of the subsurface. -/
theorem exists_conj_ext : ∃ ψ ∈ BoundaryAut.torelli g, ∀ α ∈ wordStabilizer k,
    MulAut.congr (rename g) (ext T α) =
      ψ * BoundaryAut.stabilise T (MulAut.congr (rename k) α) * ψ⁻¹ := by
  let ρ : MulAut (FreeGroup (Fin g ⊕ Fin g)) := MulEquiv.ofBijective (change T)
    ⟨FreeGroup.injective_of_surjective_endomorphism (change_surjective T), change_surjective T⟩
  refine ⟨MulAut.congr (rename g) ρ, (congr_mem_torelli_iff ρ).2
    (mem_wordTorelli_iff.2 ⟨change_surfaceRelator T, expo_change T⟩), fun α hα => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  refine MulEquiv.ext fun w => ?_
  obtain ⟨w, rfl⟩ := (rename g).surjective w
  refine Eq.trans ?_ (congrArg (rename g) (change_stabilise T hα w)).symm
  simp only [MulAut.mul_apply, MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

/-- **The stabilisation maps of the Torelli groups** are conjugate. -/
theorem exists_conj_torelliExt : ∃ ψ : BoundaryAut.torelli g, ∀ α : wordTorelli k,
    MulAut.congr (rename g) (Kernel.torelliExt T α).1 =
      (ψ * BoundaryAut.torelliStabilise T ⟨MulAut.congr (rename k) α.1,
        (congr_mem_torelli_iff _).2 α.2⟩ * ψ⁻¹).1 := by
  obtain ⟨ψ, hψ, h⟩ := exists_conj_ext T
  exact ⟨⟨ψ, hψ⟩, fun α => h α.1 α.2.1⟩

end Published3.Links.SubsurfaceExtension
