/-
Excision of the capping system of the disc groups.
-/
import Canon.Lemmas.StableMappingClass.Closing.Excision.Fundamental
import Canon.Lemmas.StableMappingClass.Closing.Excision.Kernels
import Canon.Lemmas.StableMappingClass.Closing.Excision.Bottom
import Canon.Lemmas.StableMappingClass.Closing.Universal

/-!
# Excision of the disc groups

The kernels of filling are cyclic central extensions of the free groups of the holed surfaces by
the loops of pushes, the twist generating, and the kernel over the base is one of the closed
surface group.  Keeping holes is a map of extensions, so excision of the surface groups gives
that of the disc groups (`discSystem_excision`).
-/

noncomputable section

namespace StableMappingClass.Closing

variable {g p : ℕ}

/-- Keeping one hole and the last keeps the last one apart. -/
theorem keepLastMap_eq_addLastMap (k : Fin (p + 1)) :
    keepLastMap p k = addLastMap (keepMap p k) :=
  OrderHom.ext _ _ (funext fun x => by
    induction x using Fin.lastCases with
    | last => rw [addLastMap_last]; rfl
    | cast i => rw [addLastMap_castSucc, Fin.fin_one_eq_zero i]; rfl)

/-- The twist about the last hole, in the kernel of filling it. -/
def fillTwist (g p : ℕ) : (discSystem g).fillKer p :=
  ⟨discTwist g (p + 1) (Fin.last (p + 1)), discTwist_last_mem⟩

variable (g) in
/-- The kernel of filling the last hole over the loops of pushes. -/
def fillExt (hg : 0 < g) (p : ℕ)
    (hker : ∀ c : discFillKernel g p, discPushLoop g p c = 1 →
      ∃ n : ℤ, c.1 = discTwist g (p + 1) (Fin.last (p + 1)) ^ n) : CyclicExt where
  E := (discSystem g).fillKer p
  F := holedGroup g p
  proj := discPushLoop g p
  t := fillTwist g p
  surjective := discPushLoop_surjective hg
  proj_t := discPushLoop_twist
  central e := Subtype.ext (commute_discTwist (Fin.last (p + 1)) e.1)
  zpow_t n h := (discTwist_zpow_eq_one_iff n).1 ((SubgroupClass.coe_zpow _ _).symm.trans
    (congrArg Subtype.val h))
  exists_zpow e he := by
    obtain ⟨n, hn⟩ := hker e he
    exact ⟨n, Subtype.ext (hn.trans (SubgroupClass.coe_zpow (fillTwist g p) n).symm)⟩

/-- The loop of keeping one hole and the last. -/
theorem discPushLoop_keepLastKer (k : Fin (p + 1)) (c : (discSystem g).fillKer p) :
    discPushLoop g 0 ((discSystem g).keepLastKer p k c) =
      holedMap g (keepMap p k) (discPushLoop g p c) := by
  refine Eq.trans (congrArg (discPushLoop g 0) (Subtype.ext ?_))
    (discPushLoop_addLast (keepMap p k) c)
  change discMap g (keepLastMap p k) c.1 = discMap g (addLastMap (keepMap p k)) c.1
  rw [keepLastMap_eq_addLastMap]

/-- The kernel over the base, over the loops of the closed surface. -/
def closedExt (g : ℕ) (hg : 2 ≤ g) (hT : TwistKernel g) : CyclicExt where
  E := closedKernel g
  F := Surface.surfaceGroup g
  proj := closedPushLoop g hg
  t := ⟨discTwist g 0 0, closedTwist_mem⟩
  surjective := closedPushLoop_surjective hg
  proj_t := closedPushLoop_twist hg
  central e := Subtype.ext (commute_discTwist 0 e.1)
  zpow_t n h := (closedTwist_zpow_eq_one_iff hg n).1
    ((SubgroupClass.coe_zpow _ _).symm.trans (congrArg Subtype.val h))
  exists_zpow e he := by
    obtain ⟨n, hn⟩ := exists_eq_closedTwist_zpow hg hT he
    exact ⟨n, Subtype.ext (hn.trans (SubgroupClass.coe_zpow
      (⟨discTwist g 0 0, closedTwist_mem⟩ : closedKernel g) n).symm)⟩

/-- **Excision of the disc groups**, given the kernels of capping for all larger genera. -/
theorem discSystem_excision {g : ℕ} (hg : 2 ≤ g) (hT : ∀ h, g ≤ h → TwistKernel h) :
    (discSystem g).Excision := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hπ : Function.Surjective ((discSystem (g + 1)).π 0) := by
    rintro ⟨x, y, rfl⟩
    exact ⟨y, rfl⟩
  refine CappingSystem.excision_of_int _ fun p =>
    CappingSystem.keepHoles_qis_of_kernels _ hπ p ?_
  let X := fun p => fillExt (g + 1) (by omega) p fun _ hc =>
    exists_eq_discTwist_zpow (hT _ (by omega)) hc
  let Z := closedExt (g + 1) hg (hT _ le_rfl)
  let keep : ∀ p, (X p).Hom Z := fun p =>
    ⟨(discSystem (g + 1)).keepKer p, closeHom (g + 1) p, closedPushLoop_keep hg,
      Subtype.ext discMap_keep_discTwist⟩
  let keepLast : ∀ k, (X p).Hom (X 0) := fun k =>
    ⟨(discSystem (g + 1)).keepLastKer p k, holedMap (g + 1) (keepMap p k),
      discPushLoop_keepLastKer k, Subtype.ext (discMap_keepLast_discTwist k)⟩
  exact CyclicExt.holesMap_qis (keep p) (keep 0) keepLast
    ((discSystem (g + 1)).keepKer_comp_keepLastKer p)
    (fun k => MonoidHom.ext (closeHom_holedMap (keepMap p k))) (holesMap_closeHom_qis g p)

end StableMappingClass.Closing
