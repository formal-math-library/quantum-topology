import Canon.Lemmas.PDG.Derived.Shift
import Canon.Lemmas.PDG.Morita.MapsFunctor
import Canon.Algebra.PDG.Cone

/-!
# Equivariant maps into a cone

The equivariant maps from a matrix frame into the cone of a morphism are, componentwise, the cone
of the induced morphism of equivariant maps (`PDG.MatrixFrame.nonempty_mapsConeIso`).
-/

noncomputable section

open CategoryTheory Module

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (D : MatrixFrame A) (hB : Function.Bijective (algebraMap k B.carrier)) {M N : Mod A}
  (u : M ⟶ N)

namespace MatrixFrame

/-- The components of an equivariant map into a cone. -/
def mapsConeOut :
    D.maps (Mod.cone u) →ₗ[k] D.maps N × (Fin (p - 1) → D.maps M) where
  toFun f :=
    (⟨(LinearMap.fst k N.carrier (Fin (p - 1) → M.carrier)).comp f.1,
        fun e w => congrArg Prod.fst (f.2 e w)⟩,
      fun i => ⟨((LinearMap.proj i).comp
          (LinearMap.snd k N.carrier (Fin (p - 1) → M.carrier))).comp f.1,
        fun e w => congrFun (congrArg Prod.snd (f.2 e w)) i⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The equivariant map into a cone with given components. -/
def mapsConeIn :
    D.maps N × (Fin (p - 1) → D.maps M) →ₗ[k] D.maps (Mod.cone u) where
  toFun s := ⟨(s.1.1.prod (LinearMap.pi fun i => (s.2 i).1) :
      D.U →ₗ[k] N.carrier × (Fin (p - 1) → M.carrier)),
    fun e w => Prod.ext (s.1.2 e w) (funext fun i => (s.2 i).2 e w)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Taking components commutes with the differentials. -/
theorem mapsConeOut_d (f : D.maps (Mod.cone u)) :
    D.mapsConeOut u (D.mapsD (Mod.cone u) f) =
      (Mod.cone ((D.mapsFunctor hB).map u)).d (D.mapsConeOut u f) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change (D.mapsConeOut u (D.mapsD (Mod.cone u) f)).1 =
      D.mapsD N (D.mapsConeOut u f).1 + ∑ i : Fin (p - 1),
        if i.val + 1 = p - 1 then D.mapsComp u ((D.mapsConeOut u f).2 i) else 0
    refine Subtype.ext (LinearMap.ext fun w => ?_)
    rw [Submodule.coe_add, LinearMap.add_apply, Submodule.coe_sum, LinearMap.sum_apply,
      coe_mapsD, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change (N.d (f.1 w).1 + ∑ i : Fin (p - 1),
        if i.val + 1 = p - 1 then u.toLinearMap ((f.1 w).2 i) else 0) - (f.1 (D.dU w)).1 =
      N.d (f.1 w).1 - (f.1 (D.dU w)).1 + _
    rw [add_sub_right_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> rfl
  · change (D.mapsConeOut u (D.mapsD (Mod.cone u) f)).2 i =
      D.mapsD M ((D.mapsConeOut u f).2 i) +
        if _ : (i : ℕ) = 0 then 0 else (D.mapsConeOut u f).2 ⟨i - 1, by omega⟩
    refine Subtype.ext (LinearMap.ext fun w => ?_)
    rw [Submodule.coe_add, LinearMap.add_apply, coe_mapsD, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.comp_apply]
    change (M.d ((f.1 w).2 i) + if _ : (i : ℕ) = 0 then 0 else (f.1 w).2 ⟨i - 1, by omega⟩) -
        (f.1 (D.dU w)).2 i = M.d ((f.1 w).2 i) - (f.1 (D.dU w)).2 i + _
    rw [add_sub_right_comm]
    refine congrArg _ ?_
    split_ifs <;> rfl

/-- Taking components keeps the degree. -/
theorem mapsConeOut_mem {n : ℤ} {f : D.maps (Mod.cone u)}
    (hf : f ∈ D.mapsGrading (Mod.cone u) n) :
    D.mapsConeOut u f ∈ (Mod.cone ((D.mapsFunctor hB).map u)).grading n := by
  refine Submodule.mem_prod.2 ⟨(D.mem_mapsGrading N).2 fun l =>
    (Submodule.mem_prod.1 ((D.mem_mapsGrading _).1 hf l)).1,
    Submodule.mem_pi.2 fun i _ => (D.mem_mapsGrading M).2 fun l => ?_⟩
  have := Submodule.mem_pi.1 (Submodule.mem_prod.1 ((D.mem_mapsGrading _).1 hf l)).2 i
    (Set.mem_univ i)
  rwa [add_assoc] at this

/-- Assembling components keeps the degree. -/
theorem mapsConeIn_mem {n : ℤ} {s : D.maps N × (Fin (p - 1) → D.maps M)}
    (hs : s ∈ (Mod.cone ((D.mapsFunctor hB).map u)).grading n) :
    D.mapsConeIn u s ∈ D.mapsGrading (Mod.cone u) n := by
  refine (D.mem_mapsGrading _).2 fun l => Submodule.mem_prod.2
    ⟨(D.mem_mapsGrading N).1 (Submodule.mem_prod.1 hs).1 l, Submodule.mem_pi.2 fun i _ => ?_⟩
  have := (D.mem_mapsGrading M).1
    (Submodule.mem_pi.1 (Submodule.mem_prod.1 hs).2 i (Set.mem_univ i)) l
  rwa [← add_assoc] at this

/-- Equivariant maps commute with cones. -/
theorem nonempty_mapsConeIso :
    Nonempty ((D.mapsFunctor hB).obj (Mod.cone u) ≅ Mod.cone ((D.mapsFunctor hB).map u)) := by
  let X := (D.mapsFunctor hB).obj (Mod.cone u)
  let Y := Mod.cone ((D.mapsFunctor hB).map u)
  have hBlin : ∀ {P Q : Mod B} (g : P.carrier →ₗ[k] Q.carrier) (b : B.carrier) (x : P.carrier),
      g (b • x) = b • g x := fun g b x => by
    obtain ⟨c, rfl⟩ := hB.2 b
    rw [algebraMap_smul, algebraMap_smul, map_smul]
  have hin : ∀ s, D.mapsConeOut u (D.mapsConeIn u s) = s := fun _ => rfl
  have hout : ∀ f, D.mapsConeIn u (D.mapsConeOut u f) = f := fun _ => rfl
  refine ⟨
    { hom := ⟨⟨(D.mapsConeOut u).toAddHom, hBlin (P := X) (Q := Y) (D.mapsConeOut u)⟩,
        fun n f hf => D.mapsConeOut_mem hB u hf, D.mapsConeOut_d hB u⟩
      inv := ⟨⟨(D.mapsConeIn u).toAddHom, hBlin (P := Y) (Q := X) (D.mapsConeIn u)⟩,
        fun n s hs => D.mapsConeIn_mem hB u hs, fun s => ?_⟩
      hom_inv_id := Mod.Hom.ext (LinearMap.ext hout)
      inv_hom_id := Mod.Hom.ext (LinearMap.ext hin) }⟩
  have h := (D.mapsConeOut_d hB u (D.mapsConeIn u s)).trans
    (congrArg (Mod.cone ((D.mapsFunctor hB).map u)).d (hin s))
  exact (congrArg (D.mapsConeIn u) h).symm.trans (hout _)

end MatrixFrame

end PDG
