/-
Excision of a capping system in terms of the kernels of filling.
-/
import Canon.Lemmas.StableMappingClass.Closing.Excision.Transfer

/-!
# Excision in terms of kernels

The induced chains over `G p` and over `Q` compute the integral chains of the kernels of filling
the last hole and of the projection of `G 0`.  So excision with integral coefficients is the
statement about these kernels and the maps keeping holes between them
(`CappingSystem.keepHoles_qis_of_kernels`).
-/

noncomputable section

namespace StableMappingClass.Closing.CappingSystem

variable {Q : Type} [Group Q] (S : CappingSystem Q)

/-- The kernel of filling the last hole. -/
abbrev fillKer (p : ℕ) : Subgroup (S.G (p + 1)) := (S.face p (Fin.last (p + 1))).ker

/-- Keeping the last hole kills the image in the base. -/
theorem π_keep_last (p : ℕ) (e : S.G (p + 1)) :
    S.π 0 (S.keep (p + 1) (Fin.last (p + 1)) e) = S.π p (S.face p (Fin.last (p + 1)) e) := by
  rw [← MonoidHom.comp_apply, S.π_keep, ← S.π_face p (Fin.last (p + 1))]
  rfl

/-- Keeping the last hole, on the kernel of filling it. -/
def keepKer (p : ℕ) : S.fillKer p →* (S.π 0).ker :=
  ((S.keep (p + 1) (Fin.last (p + 1))).comp (S.fillKer p).subtype).codRestrict _ fun e => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, π_keep_last]
    exact (congrArg (S.π p) (MonoidHom.mem_ker.1 e.2)).trans (map_one _)

/-- Keeping one hole and the last, on the kernel of filling the last. -/
def keepLastKer (p : ℕ) (k : Fin (p + 1)) : S.fillKer p →* S.fillKer 0 :=
  ((S.keepLast p k).comp (S.fillKer p).subtype).codRestrict _ fun e => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    refine (DFunLike.congr_fun (S.face_one_keepLast p k) e.1).trans ?_
    exact (congrArg (S.keep p k) (MonoidHom.mem_ker.1 e.2)).trans (map_one _)

/-- Keeping one hole and the last, then the last, is keeping the last. -/
theorem keepKer_comp_keepLastKer (p : ℕ) (k : Fin (p + 1)) :
    (S.keepKer 0).comp (S.keepLastKer p k) = S.keepKer p :=
  MonoidHom.ext fun e => Subtype.ext (by
    change S.keep (0 + 1) (Fin.last (0 + 1)) (S.keepLast p k e.1) = _
    have h1 : S.keep 1 (Fin.last 1) = S.face 0 0 := by
      have h := S.keep_face 0 0 0
      rw [S.keep_zero, MonoidHom.id_comp] at h
      exact h.symm
    refine (DFunLike.congr_fun h1 _).trans ?_
    exact DFunLike.congr_fun (S.face_zero_keepLast p k) e.1)

/-- Filling the last hole is onto. -/
theorem face_last_surjective (p : ℕ) : Function.Surjective (S.face p (Fin.last (p + 1))) :=
  fun y => ⟨S.deg p (Fin.last p) y, by
    rw [← Fin.succ_last]
    exact DFunLike.congr_fun (S.face_deg_succ p (Fin.last p)) y⟩

/-- The induced chains of the fibre receive the chains of the kernel. -/
abbrev fibreKernelChains (p : ℕ) :
    Cx.Hom (Chains (trivCx (S.fillKer p)))
      ((S.fibre (1 : Q →* AddMonoid.End ℤ)).K p).X :=
  kernelChains (S.face p (Fin.last (p + 1))) ℤ

/-- Keeping the last hole on induced chains and on chains of kernels. -/
theorem fibreToClosed_kernelChains (p : ℕ) (x : Chains (trivCx (S.fillKer p))) :
    ((S.fibreToClosed (1 : Q →* AddMonoid.End ℤ)).app p).hom.f ((S.fibreKernelChains p).f x) =
      (kernelChains (S.π 0) ℤ).f ((trivMap (S.keepKer p)).chains.f x) :=
  kernelChains_natural _ _ _ _ (S.π_keep_last p) (AddMonoidHom.id ℤ)
    ((1 : Q →* AddMonoid.End ℤ).comp (S.π p)) (1 : Q →* AddMonoid.End ℤ) (fun _ _ => rfl)
    (S.keepKer p) (fun _ => rfl) (trivMap (S.keepKer p)) (fun _ => rfl) x

/-- **Excision with integral coefficients from the kernels.** -/
theorem keepHoles_qis_of_kernels (hπ : Function.Surjective (S.π 0)) (p : ℕ)
    (h : Cx.Qis (Cx.holesMap (trivMap (S.keepKer p)).chains (trivMap (S.keepKer 0)).chains
      (fun k => (trivMap (S.keepLastKer p k)).chains)
      fun k x => chains_triangle _ _ _ (S.keepKer_comp_keepLastKer p k) (fun _ => rfl) x)) :
    Cx.Qis ((S.keepHoles (1 : Q →* AddMonoid.End ℤ)).app p).hom := by
  have hcomm : ∀ k x, ((S.fibreToClosed (1 : Q →* AddMonoid.End ℤ)).app 0).hom.f
      ((inducedMap _ _ (S.keepLast p k) (S.keep p k)
        (fun e => DFunLike.congr_fun (S.face_one_keepLast p k) e)
        ((1 : Q →* AddMonoid.End ℤ).comp (S.π p)) ((1 : Q →* AddMonoid.End ℤ).comp (S.π 0))
        (AddMonoidHom.id ℤ) fun _ _ => rfl).hom.f x) =
      ((S.fibreToClosed (1 : Q →* AddMonoid.End ℤ)).app p).hom.f x := fun k x => by
    refine (chains_comp _ _ x).symm.trans (chains_congr ?_ _ _ (fun v => ?_) x)
    · have h1 : S.keep 1 (Fin.last 1) = S.face 0 0 := by
        have h := S.keep_face 0 0 0
        rw [S.keep_zero, MonoidHom.id_comp] at h
        exact h.symm
      rw [h1]
      exact S.face_zero_keepLast p k
    · change indMap (S.π 0) (AddMonoidHom.id ℤ) (indMap (S.keep p k) _ v) = _
      rw [indMap_indMap, ← MonoidHom.coe_comp, S.π_keep p k]
      rfl
  change Cx.Qis (Cx.holesMap ((S.fibreToClosed (1 : Q →* AddMonoid.End ℤ)).app p).hom
    ((S.fibreToClosed (1 : Q →* AddMonoid.End ℤ)).app 0).hom _ hcomm)
  refine (Cx.holesMap_qis_iff (x := S.fibreKernelChains p) (y := S.fibreKernelChains 0)
    (z := kernelChains (S.π 0) ℤ) (S.fibreToClosed_kernelChains p)
    (S.fibreToClosed_kernelChains 0) (fun k x => ?_) (kernelChains_qis _ (S.face_last_surjective p))
    (kernelChains_qis _ (S.face_last_surjective 0)) (kernelChains_qis _ hπ)).1 h
  exact kernelChains_natural _ _ (S.keepLast p k) (S.keep p k)
    (fun e => DFunLike.congr_fun (S.face_one_keepLast p k) e) (AddMonoidHom.id ℤ)
    ((1 : Q →* AddMonoid.End ℤ).comp (S.π p)) ((1 : Q →* AddMonoid.End ℤ).comp (S.π 0))
    (fun _ _ => rfl) (S.keepLastKer p k) (fun _ => rfl) (trivMap (S.keepLastKer p k))
    (fun _ => rfl) x

end StableMappingClass.Closing.CappingSystem
