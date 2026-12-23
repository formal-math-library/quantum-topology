/-
The two extensions of mapping classes from chosen handles.
-/
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Links3.Proofs.StableMappingClass.AbelianisedTorelli
import Canon.Published3.Surface.TorelliStabilisation

/-!
# The two extensions of mapping classes from chosen handles

A choice `e` of `k` of the `g` handles of a surface with one boundary circle does not yet give a
subsurface of genus `k`, as its boundary can pass the other handles on either side.  In the official
extension `Published3.BoundaryAut.stabilise` the generators of the chosen handles stay as they are
and those of the others are conjugated; in the extension `StableMappingClass.Handles.ext` of the
proofs it is the other way round.  A mapping class of the surface takes one subsurface to the other,
so the two extensions, their restrictions to the Torelli groups and the twists about the boundaries
of the subsurfaces are conjugate.

## Main results

* `Published3.Links.HandleExtension.exists_stabilise_eq`: for the extensions of automorphisms.
* `Published3.Links.HandleExtension.exists_torelliStabilise_eq`: for those of the Torelli groups.
* `Published3.Links.HandleExtension.exists_subsurfaceTwist_eq`: for the twists.
-/

open StableMappingClass StableMappingClass.Handles
open Surface (surfaceRelator)
open Published3.Links.AbelianisedTorelli
open scoped commutatorElement

noncomputable section

namespace Published3.Links.HandleExtension

variable {k g : ℕ} (e : Fin k ↪o Fin g)

/-- The product of the commutators of the chosen handles among the first `i`. -/
private def chosen (i : Fin (g + 1)) : FreeGroup (Fin k × Fin 2) :=
  Fin.partialProd (Function.extend e
    (fun j => ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) 1) i

/-- The same product in the surface. -/
private def prod (i : Fin (g + 1)) : FreeGroup (Fin g × Fin 2) :=
  FreeGroup.map (Prod.map e id) (chosen e i)

/-- The product of the conjugated commutators of the other handles among the first `i`. -/
private def passed (i : Fin (g + 1)) : FreeGroup (Fin g × Fin 2) :=
  Fin.partialProd (fun j : Fin g =>
    ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) i * (prod e i)⁻¹

private theorem passed_zero : passed e 0 = 1 := by
  simp [passed, prod, chosen]

private theorem passed_succ_of_mem {i : Fin g} (hi : i ∈ Set.range e) :
    passed e i.succ = passed e i.castSucc := by
  obtain ⟨l, rfl⟩ := hi
  rw [passed, passed, prod, prod, chosen, chosen, Fin.partialProd_succ, Fin.partialProd_succ,
    e.injective.extend_apply, map_mul, map_commutatorElement, FreeGroup.map.of, FreeGroup.map.of]
  simp only [Prod.map_apply, id]
  group

private theorem passed_succ_of_notMem {i : Fin g} (hi : i ∉ Set.range e) :
    passed e i.succ = passed e i.castSucc *
      (prod e i.castSucc * ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆ *
        (prod e i.castSucc)⁻¹) := by
  rw [passed, passed, prod, prod, chosen, chosen, Fin.partialProd_succ, Fin.partialProd_succ,
    Function.extend_apply' _ _ _ hi, Pi.one_apply, mul_one]
  group

/-- The images of the generators under the change of the subsurface. -/
private def image (x : Fin g ⊕ Fin g) : FreeGroup (Fin g × Fin 2) :=
  open Classical in
  MulAut.conj (if Sum.elim id id x ∈ Set.range e then
    (passed e (Sum.elim id id x).castSucc)⁻¹ * passed e (Fin.last g)
    else prod e (Sum.elim id id x).castSucc) (FreeGroup.of (generators g x))

private theorem lift_image_skip (i : Fin (g + 1)) :
    FreeGroup.lift (image e) (skip e i) = passed e i := by
  induction i using Fin.induction with
  | zero => rw [passed_zero]; exact map_one _
  | succ i ih =>
    by_cases hi : i ∈ Set.range e
    · rw [passed_succ_of_mem e hi, ← ih]
      exact congrArg _ (skip_succ_of_mem e hi)
    · rw [passed_succ_of_notMem e hi, ← ih]
      refine (congrArg _ (skip_succ_of_notMem e hi)).trans ?_
      rw [map_mul, map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, image,
        image, Sum.elim_inl, Sum.elim_inr, id, if_neg hi, ← map_commutatorElement,
        MulAut.conj_apply]
      rfl

private theorem lift_image_incl (a : FreeGroup (Fin k ⊕ Fin k)) :
    FreeGroup.lift (image e) (incl e a) = MulAut.conj (passed e (Fin.last g))
      (FreeGroup.map (Prod.map e id) (rename k a)) := by
  have h : (FreeGroup.lift (image e)).comp (incl e) =
      ((MulAut.conj (passed e (Fin.last g))).toMonoidHom.comp
        (FreeGroup.map (Prod.map e id))).comp (rename k).toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun y => ?_
    have h1 : FreeGroup.lift (image e) (skip e (e (Sum.elim id id y))) =
      passed e (e (Sum.elim id id y)).castSucc := lift_image_skip e (e (Sum.elim id id y)).castSucc
    have h2 : Sum.elim id id (Sum.map e e y) = e (Sum.elim id id y) := by cases y <;> rfl
    have h3 : FreeGroup.map (Prod.map e id) (rename k (FreeGroup.of y)) =
      FreeGroup.of (generators g (Sum.map e e y)) := by cases y <;> rfl
    rw [MonoidHom.comp_apply, incl_of, inclGen, map_mul, map_mul, map_inv, h1,
      FreeGroup.lift_apply_of, image, h2, if_pos ⟨_, rfl⟩]
    refine Eq.trans ?_ (congrArg (MulAut.conj (passed e (Fin.last g))) h3.symm)
    simp only [MulAut.conj_apply]
    group
  exact DFunLike.congr_fun h a

private theorem surjective_lift_image : Function.Surjective (FreeGroup.lift (image e)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  have h1 : passed e (Fin.last g) ∈ (FreeGroup.lift (image e)).range :=
    ⟨_, lift_image_skip e (Fin.last g)⟩
  have h2 (a : FreeGroup (Fin k × Fin 2)) :
      FreeGroup.map (Prod.map e id) a ∈ (FreeGroup.lift (image e)).range := by
    obtain ⟨b, rfl⟩ := (rename k).surjective a
    have h := mul_mem (mul_mem (inv_mem h1) ⟨incl e b, lift_image_incl e b⟩) h1
    rw [MulAut.conj_apply] at h
    convert h using 1
    group
  rintro _ ⟨⟨i, t⟩, rfl⟩
  rw [SetLike.mem_coe]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    exact h2 (FreeGroup.of (j, t))
  · obtain ⟨x, hx⟩ := (generators g).surjective (i, t)
    have h3 : Sum.elim id id x = i := by
      cases x <;> exact congrArg Prod.fst hx
    have h4 := h2 (chosen e i.castSucc)
    have h := mul_mem (mul_mem (inv_mem h4) ⟨FreeGroup.of x, FreeGroup.lift_apply_of⟩) h4
    rw [image, h3, if_neg hi, MulAut.conj_apply, hx, prod] at h
    convert h using 1
    group

private theorem passed_last_mul :
    passed e (Fin.last g) *
        FreeGroup.map (Prod.map e id) (FreeGroup.mk (FlatConnection.surfaceWord k)) =
      FreeGroup.mk (FlatConnection.surfaceWord g) := by
  have hlast (n : ℕ) : FreeGroup.mk (FlatConnection.surfaceWord n) =
      Fin.partialProd (fun j : Fin n =>
        ⁅FreeGroup.of (j, (0 : Fin 2)), FreeGroup.of (j, (1 : Fin 2))⁆) (Fin.last n) := by
    rw [mk_surfaceWord, Fin.partialProd, List.take_of_length_le (by simp)]
  rw [passed, prod, chosen, partialProd_extend e _ (Fin.last g) (Fin.last k) fun l =>
    iff_of_true (e l).2 l.2, ← hlast, ← hlast, inv_mul_cancel_right]

private theorem stabilise_passed (φ : MulAut (FreeGroup (Fin k × Fin 2))) (i : Fin (g + 1)) :
    BoundaryAut.stabilise e φ (passed e i) = passed e i := by
  obtain ⟨q, hq, h⟩ := BoundaryAut.exists_partialProd_eq e i
  have h1 : passed e i = q := mul_inv_eq_of_eq_mul h
  rw [h1, hq]

private theorem stabilise_conj (φ : MulAut (FreeGroup (Fin k × Fin 2))) {i : Fin g}
    (hi : i ∉ Set.range e) (t : Fin 2) :
    BoundaryAut.stabilise e φ (prod e i.castSucc * FreeGroup.of (i, t) * (prod e i.castSucc)⁻¹) =
      prod e i.castSucc * FreeGroup.of (i, t) * (prod e i.castSucc)⁻¹ :=
  extendFreeAut_conj _ _ φ fun ⟨x, hx⟩ => hi ⟨x.1, congrArg Prod.fst hx⟩

/-- **The two extensions agree up to a mapping class of the surface**, which does not depend on the
mapping class that is extended. -/
theorem exists_stabilise_eq : ∃ θ ∈ BoundaryAut g, ∀ φ : MulAut (FreeGroup (Fin k ⊕ Fin k)),
    BoundaryAut.stabilise e (MulAut.congr (rename k) φ) =
      θ * MulAut.congr (rename g) (Handles.ext e φ) * θ⁻¹ := by
  let f : FreeGroup (Fin g × Fin 2) →* FreeGroup (Fin g × Fin 2) :=
    (FreeGroup.lift (image e)).comp (rename g).symm.toMonoidHom
  have hf : Function.Surjective f := (surjective_lift_image e).comp (rename g).symm.surjective
  let θ : MulAut (FreeGroup (Fin g × Fin 2)) :=
    MulEquiv.ofBijective f ⟨FreeGroup.injective_of_surjective_endomorphism hf, hf⟩
  have hθ (a : FreeGroup (Fin g ⊕ Fin g)) : θ (rename g a) = FreeGroup.lift (image e) a :=
    congrArg (FreeGroup.lift (image e)) ((rename g).symm_apply_apply a)
  refine ⟨θ, ?_, fun φ => ?_⟩
  · have h : surfaceRelator g = incl e (surfaceRelator k) * skip e (Fin.last g) := by
      rw [incl_surfaceRelator, Fin.val_last, inv_mul_cancel_right]
    have h1 : θ (rename g (surfaceRelator g)) = rename g (surfaceRelator g) := by
      rw [hθ]
      conv_lhs => rw [h, map_mul, lift_image_incl, lift_image_skip, MulAut.conj_apply,
        inv_mul_cancel_right, rename_surfaceRelator, passed_last_mul]
      exact (rename_surfaceRelator g).symm
    rwa [rename_surfaceRelator] at h1
  · rw [eq_mul_inv_iff_mul_eq, ← inv_mul_eq_iff_eq_mul, ← MulEquiv.symm_apply_eq]
    have key {a b : FreeGroup (Fin g ⊕ Fin g)} (h : BoundaryAut.stabilise e
        (MulAut.congr (rename k) φ) (FreeGroup.lift (image e) a) = FreeGroup.lift (image e) b) :
        (MulAut.congr (rename g)).symm
          (θ⁻¹ * (BoundaryAut.stabilise e (MulAut.congr (rename k) φ) * θ)) a = b := by
      refine (MulEquiv.symm_apply_eq (rename g)).2 ((MulEquiv.symm_apply_eq θ).2 ?_)
      rw [hθ, ← h, ← hθ]
      rfl
    refine eq_ext e (fun y => key ?_) fun x hx => key ?_
    · rw [← incl_of, lift_image_incl, lift_image_incl, MulAut.conj_apply, MulAut.conj_apply,
        map_mul, map_mul, map_inv, stabilise_passed, BoundaryAut.stabilise_map]
      have h : MulAut.congr (rename k) φ (rename k (FreeGroup.of y)) =
        rename k (φ (FreeGroup.of y)) :=
          congrArg (fun a => rename k (φ a)) ((rename k).symm_apply_apply _)
      rw [h]
    · rw [FreeGroup.lift_apply_of, image, if_neg hx, MulAut.conj_apply]
      rcases x with i | i
      · exact stabilise_conj e _ hx 0
      · exact stabilise_conj e _ hx 1

/-- **The stabilisation maps of the Torelli groups agree up to a mapping class of the surface.** -/
theorem exists_torelliStabilise_eq : ∃ θ ∈ BoundaryAut g, ∀ φ : Torelli.kernel k,
    (BoundaryAut.torelliStabilise e (kernelEquiv k φ)).1 =
      θ * (kernelEquiv g (Torelli.kernelExt e φ)).1 * θ⁻¹ := by
  obtain ⟨θ, hθ, h⟩ := exists_stabilise_eq e
  exact ⟨θ, hθ, fun φ => h φ.1.1⟩

/-- **The twists about the boundaries of the subsurfaces agree up to a mapping class.** -/
theorem exists_subsurfaceTwist_eq : ∃ θ ∈ BoundaryAut g,
    BoundaryAut.subsurfaceTwist e = θ * MulAut.congr (rename g) (Handles.twist e) * θ⁻¹ := by
  obtain ⟨θ, hθ, h⟩ := exists_stabilise_eq e
  refine ⟨θ, hθ, (congrArg _ (MulEquiv.ext fun a => ?_)).trans (h _)⟩
  have h1 : MulAut.congr (rename k) (MulAut.conj (surfaceRelator k)) a =
      rename k (surfaceRelator k * (rename k).symm a * (surfaceRelator k)⁻¹) := rfl
  rw [h1, map_mul, map_mul, map_inv, rename_surfaceRelator, MulEquiv.apply_symm_apply,
    MulAut.conj_apply]

end Published3.Links.HandleExtension

end
