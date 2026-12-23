import Canon.Lemmas.WFoam.Symbol.GradedOperations

/-!
# The auxiliary operations on arrow diagrams come from the foams

Bar-Natan and Dancso define the orientation switch, the unzips, the deletion of a long strand and
wenjugation of arrow diagrams as the maps that the operations on foams induce on the associated
graded structure. This file shows that the operations `WFoamB.ArrowOp.aux` are these maps.

## Main results

* `WFoamB.exists_equiv_aux_eq_gradMk`: the operations on arrow diagrams with wens.
* `WFoamB.exists_equiv_auxO_eq_gradMk`: the operations on arrow diagrams without wens, and
  wenjugation.
-/

/-- Let `Z` be an expansion with values in `A`, through isomorphisms `e` from `A` onto the
associated graded structure, that turns the map `φ` of objects into the linear map `L`. Then `L` is
the map that `φ` induces on the associated graded structure. -/
theorem AlgStructure.IsExpansion.apply_eq_gradMk {S : AlgSignature} {O : AlgStructure S}
    {k : Type*} [CommRing k] {A : ℕ → S.Kind → Type*} [∀ m α, AddCommGroup (A m α)]
    [∀ m α, Module k (A m α)] {e : ∀ m α, A m α ≃ₗ[k] O.GradPiece k m α}
    {Z : ∀ α, O.Obj α → ∀ m, A m α} (hZ : O.IsExpansion k fun α a m => e m α (Z α a m))
    {α β : S.Kind} {φ : O.Obj α → O.Obj β} {m : ℕ} {L : A m α →ₗ[k] A m β}
    (hL : ∀ x, Z β (φ x) m = L (Z α x m)) {y : A m α} {f : O.augSubmodule k m α}
    (hy : e m α y = O.gradMk k m α f) (h : f.1.mapDomain φ ∈ O.augSubmodule k m β) :
    e m β (L y) = O.gradMk k m β ⟨_, h⟩ := by
  have hext : ∀ α f, O.extend k (fun α a m => e m α (Z α a m)) α f m = e m α (O.extend k Z α f m) :=
    fun α f => extend_map (fun m α => (e m α).toLinearMap) α f m
  have hf : O.extend k Z α f m = y := (e m α).injective (by rw [hy, ← (hZ m α f).2, hext])
  rw [← (hZ m β ⟨_, h⟩).2, hext, ← hf]
  simp only [extend, map_finsuppSum, map_smul, ← hL]
  exact (Finsupp.sum_mapDomain_index (h := fun x c => c • e m β (Z β x m))
    (fun _ => zero_smul k _) fun _ _ _ => add_smul _ _ _).symm

namespace WFoamB

open IsHomomorphicExpansion

/-- An auxiliary operation, applied to all objects of a combination, preserves the powers of the
augmentation ideal. -/
theorem mapDomain_op_mem_augSubmodule {K : Type*} [Field K] {κ γ : Type}
    {M : Diagram Bool → Diagram Bool → Prop} {u : κ → Diagram Bool → Diagram Bool}
    {G : γ → Diagram Bool} (i : κ) {m : ℕ} {α : GenSkeleton M u G}
    {f : (presented M u G).Obj α →₀ K} (hf : f ∈ (presented M u G).augSubmodule K m α) :
    (f.mapDomain fun x => (presented M u G).op (Sum.inr (i, α)) fun | ⟨0, _⟩ => x) ∈
      (presented M u G).augSubmodule K m _ := by
  have h := AlgStructure.AugPow.op (O := presented M u G) (k := K) (Sum.inr (i, α))
    (fun _ => m) (fun | ⟨0, _⟩ => f) fun | ⟨0, _⟩ => hf
  have hm : ∑ _ : Fin ((presentedSig M u G).dom (Sum.inr (i, α))).length, m = m :=
    Fin.sum_univ_one fun _ => m
  have ho : (presented M u G).opLin K (Sum.inr (i, α)) (fun | ⟨0, _⟩ => f) =
      f.mapDomain fun x => (presented M u G).op (Sum.inr (i, α)) fun | ⟨0, _⟩ => x := by
    refine Finsupp.mapDomain_injective Subtype.val_injective
      ((mapDomain_opLin_aux i α fun | ⟨0, _⟩ => f).trans ?_)
    exact Finsupp.mapDomain_comp.symm.trans (Finsupp.mapDomain_comp (v := f) (g := Subtype.val)
      (f := fun x => (presented M u G).op (Sum.inr (i, α)) fun | ⟨0, _⟩ => x))
  rwa [hm, ho] at h

variable (K : Type*) [Field K] [CharZero K]

/-- **The auxiliary operations on arrow diagrams are induced by those of the foams.** Let `e` be the
isomorphism from the arrow diagrams onto the associated graded structure of the w-tangled foams that
takes an arrow diagram to the class of its combination of foams, in which each arrow is a positive
crossing minus no crossing. The signed sum that the orientation switch, the unzip or the deletion
`i` gives on an arrow diagram goes to the class of the same combination with the operation `i`
applied to every foam. -/
theorem exists_equiv_aux_eq_gradMk :
    ∃ e : ∀ m α, ArrowSpace K false α m ≃ₗ[K] wTF.GradPiece K m α,
      ∀ m α (g : ArrowGen WRel foamAux foamGen m α.1)
        (hg : ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m),
        (∃ h, e m α ⟨ArrowSpace.of K false g.1, hg⟩ =
          wTF.gradMk K m α ⟨resolution WRel foamAux foamGen K m α.1 g, h⟩) ∧
        ∀ i, ∃ h h', e m (skeletonSig.cod (Sum.inr (i, α))) ⟨((ArrowOp.aux (Sum.inl i) g.1).map
            fun t => (t.1 : K) • ArrowSpace.of K false t.2).sum, h⟩ =
          wTF.gradMk K m _ ⟨(resolution WRel foamAux foamGen K m α.1 g).mapDomain
            fun x => wTF.op (Sum.inr (i, α)) fun | ⟨0, _⟩ => x, h'⟩ := by
  obtain ⟨e, he, Z, hZ, hE⟩ := exists_asw_equiv_gradPiece K
  refine ⟨e, fun m α g hg => ⟨he m α g hg, fun i => ?_⟩⟩
  obtain ⟨h, h1⟩ := he m α g hg
  have hL := ArrowSpace.aux_mem_part_false K (i, α) (m := m)
  rw [← ArrowSpace.aux_of K false (Sum.inl i) g.2.1]
  exact ⟨hL ⟨_, hg⟩, mapDomain_op_mem_augSubmodule i h, hE.apply_eq_gradMk
    (φ := fun x => wTF.op (Sum.inr (i, α)) fun | ⟨0, _⟩ => x)
    (L := (ArrowSpace.aux K false (Sum.inl i)).restrict fun x hx => hL ⟨x, hx⟩)
    (fun x => congrFun (hZ (Sum.inr (i, α)) _) m) h1 _⟩

/-- **The auxiliary operations on arrow diagrams without wens are induced by those of the orientable
foams**, wenjugation among them: the isomorphism `e` onto the associated graded structure takes the
signed sum that the operation `i` gives on an arrow diagram to the class of the combination of foams
of the diagram with the operation `i` applied to every foam. -/
theorem exists_equiv_auxO_eq_gradMk :
    ∃ e : ∀ m α, ArrowSpace K true α m ≃ₗ[K] wTFo.GradPiece K m α,
      ∀ m α (g : ArrowGen ORel ofoamAux (fun g => foamGen (Sum.inl g)) m α.1)
        (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
        (∃ h, e m α ⟨ArrowSpace.of K true g.1, hg⟩ = wTFo.gradMk K m α
          ⟨resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K m α.1 g, h⟩) ∧
        ∀ i, ∃ h h', e m (oSkeletonSig.cod (Sum.inr (i, α)))
            ⟨((ArrowOp.aux i g.1).map fun t => (t.1 : K) • ArrowSpace.of K true t.2).sum, h⟩ =
          wTFo.gradMk K m _ ⟨(resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K m α.1
            g).mapDomain fun x => wTFo.op (Sum.inr (i, α)) fun | ⟨0, _⟩ => x, h'⟩ := by
  obtain ⟨e, he, Z, hZ, hE⟩ := exists_aswo_equiv_gradPiece K
  refine ⟨e, fun m α g hg => ⟨he m α g hg, fun i => ?_⟩⟩
  obtain ⟨h, h1⟩ := he m α g hg
  have hL := ArrowSpace.aux_mem_part_true K (i, α) (m := m)
  rw [← ArrowSpace.aux_of K true i g.2.1]
  exact ⟨hL ⟨_, hg⟩, mapDomain_op_mem_augSubmodule i h, hE.apply_eq_gradMk
    (φ := fun x => wTFo.op (Sum.inr (i, α)) fun | ⟨0, _⟩ => x)
    (L := (ArrowSpace.aux K true i).restrict fun x hx => hL ⟨x, hx⟩)
    (fun x => congrFun (hZ (Sum.inr (i, α)) _) m) h1 _⟩

end WFoamB
