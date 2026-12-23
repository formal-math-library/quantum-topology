import Canon.Other.Proofs.Lemmas.LinkHomology.MoveMaps.Homotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.TriangleContraction
import Canon.Other.Proofs.LinkHomology.Khovanov.MoveMaps

/-!
# The chain maps of a third move in the first configuration

The retraction onto the essential summand followed by `ρ₃`, and its homotopy inverse, extend the
correspondence of `ρ₃`.
-/

namespace Canon.LinkHomology.ReidemeisterThreeData

open LinearMap

variable {R : Type*} [CommRing R] {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

theorem exists_extensionPair (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    ∃ f g, IsExtensionPair (M.Corresponds R) f g := by
  set T := M.blocks R hD
  set T' := M.slidBlocks R hD'
  set F := M.triangleTransfer R hD hD' with hF
  obtain ⟨π, π', g, h, h', ⟨hπ, hker⟩, ⟨hπ', hker'⟩, hge, hf, hg, hfd, hgd, hgf, hfg⟩ :=
    M.exists_homotopyInverse (R := R) hD hD'
  obtain ⟨hpos, hneg⟩ := M.numSigns_eq
  have e1 := (M.summands_eq (R := R) hD hD').1
  have e1' := (M.summands'_eq (R := R) hD hD').1
  have hid : ∀ v ∈ T.essential, π v = v := fun v hv => (sub_eq_zero.1
    (Submodule.disjoint_def.1 T.disjoint_essential _ (T.essential.sub_mem hv (hπ v)) (hker v))).symm
  have hid' : ∀ v ∈ T'.essential, π' v = v := fun v hv => (sub_eq_zero.1
    (Submodule.disjoint_def.1 T'.disjoint_essential _ (T'.essential.sub_mem hv (hπ' v))
      (hker' v))).symm
  -- the correspondence is the graph of `F.map` on the essential summand
  have hC : ∀ v w, M.Corresponds R v w ↔ v ∈ T.essential ∧ w = F.map v := by
    intro v w
    constructor
    · rintro ⟨x, hx, y, hy, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [e1]
        exact Submodule.add_mem_sup ⟨x, hx, by simp⟩ hy
      · rw [hF, M.transfer_map_eq hD hD', M.transferMap_apply hD hD' hx hy]
    · rintro ⟨hv, rfl⟩
      rw [e1] at hv
      obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
      exact ⟨x, hx, y, hy, by simp, by
        rw [hF, M.transfer_map_eq hD hD']
        exact M.transferMap_apply hD hD' hx hy⟩
  refine ⟨F.map ∘ₗ π, g,
    { isChainMap := isKhovanovChainMap_of_raisesBidegree hf (by simp [hneg]) (by simp [hpos, hneg])
        fun v => (LinearMap.congr_fun hfd v).symm
      isChainMap_inv := isKhovanovChainMap_of_raisesBidegree hg (by simp [hneg])
        (by simp [hpos, hneg]) fun v => (LinearMap.congr_fun hgd v).symm
      homotopic_left := ⟨h, hgf⟩
      homotopic_right := ⟨h', hfg⟩
      map_eq := fun v w hvw => ?_
      inv_eq := fun v w hvw => ?_
      exists_left := fun y => ⟨_, (hC _ _).2 ⟨(hge y).1, rfl⟩⟩
      exists_right := fun v => ⟨π v, (hC _ _).2 ⟨hπ v, rfl⟩⟩ }⟩
  · obtain ⟨hv, rfl⟩ := (hC v w).1 hvw
    rw [LinearMap.comp_apply, hid v hv]
  · obtain ⟨hv, rfl⟩ := (hC v w).1 hvw
    exact F.injOn (hge _).1 hv ((hge _).2.trans (hid' _ (F.map_mem v)))

end Canon.LinkHomology.ReidemeisterThreeData
