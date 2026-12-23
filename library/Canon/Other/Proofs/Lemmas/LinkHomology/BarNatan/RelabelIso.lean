import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel
import Canon.Other.Proofs.LinkHomology.BarNatan.Undotted

/-!
# Renaming circles is an isomorphism

The product cobordisms that rename circles have no dots and are isomorphisms in `Cob³/l`.
-/

namespace Canon.BarNatan.UndottedCob

open CategoryTheory

variable {k : Type*} [CommRing k] {n : ℕ} {S T : Smoothing n}

theorem isUndotted_relabel (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) :
    (Cobordism.relabel ε hm).IsUndotted := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  exact Cobordism.isUndotted_id _ q hq

/-- Smoothings with the same arcs whose circles correspond are isomorphic. -/
@[simps]
noncomputable def relabelIso (ε : S.Circle ≃ T.Circle) (hm : T.matching = S.matching) :
    (⟨S⟩ : UndottedCob k n) ≅ ⟨T⟩ where
  hom := ofCobordism (Cobordism.relabel ε hm) (isUndotted_relabel ε hm)
  inv := ofCobordism (Cobordism.relabel ε.symm hm.symm) (isUndotted_relabel ε.symm hm.symm)
  hom_inv_id := (ofCobordism_comp _ _ _ _).trans
    (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_symm ε hm)))
  inv_hom_id := (ofCobordism_comp _ _ _ _).trans
    (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_symm ε.symm hm.symm)))

end Canon.BarNatan.UndottedCob
