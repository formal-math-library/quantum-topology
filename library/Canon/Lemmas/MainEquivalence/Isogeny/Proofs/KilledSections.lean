import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect

/-!
# Killed sections

Let `e` be a functor on the sheaves on a perfect stack `M`, with a right adjoint `c` such that
`c (e W) = W ⊗ a`.  Let `p : M ⟶ Y` be a map of perfect stacks such that the two inverse images of
`a` to `M ×_Y M` are isomorphic.  If there are no maps from `e 𝒪` to the values of `e` at direct
images from a point of `M`, there are none to its values at the inverse images of the direct images
of those to `Y`.

## Main results

* `SatakeTheory.MainEquivalence.pointImages_tensorClass`: tensor products of direct images.
* `SatakeTheory.MainEquivalence.subsingleton_hom_of_pullbackClass`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {M Y Z : Prestack k}

/-- The direct image of an inverse image is a tensor product. -/
theorem exists_nonempty_tensorClass_iso (hM : IsPerfectArtinStack M) (hZ : IsPerfectArtinStack Z)
    {q : Z ⟶ M} {q₁} (hq : hoPull q ⊣ q₁) (W : StableHomotopy (isStableCategory_qcoh M)) :
    ∃ c, Nonempty (q₁.obj ((hoPull q).obj W) ≅ (Tori.tensorClass c).obj W) := by
  obtain ⟨i⟩ := nonempty_comp_tensorClass_iso hZ hM hq (sheafClass W.as.as)
  obtain ⟨j⟩ := Tori.nonempty_tensorClass_obj_iso (a := structureSheaf Z)
    (x := ((hoPull q).obj W).as.as) (by rw [sheafClass_structureSheaf, one_mul])
  obtain ⟨t⟩ := nonempty_tensorClass_comm (q₁.obj (unitObject Z)).as.as W.as.as
  rw [show sheafClass ((hoPull q).obj W).as.as = pullbackClass q (sheafClass W.as.as) from
    (pullbackClass_sheafClass q _).symm] at j
  exact ⟨_, ⟨q₁.mapIso j.symm ≪≫ (i.app (unitObject Z)).symm ≪≫ t.symm⟩⟩

variable (hM : IsPerfectArtinStack M) {z : M.points _⦋0⦌}
  {W : StableHomotopy (isStableCategory_qcoh M)} (hW : pointImages M z W)

include hM hW

/-- Tensor products of direct images from a point are direct images from the point. -/
theorem pointImages_tensorClass (c : SheafClasses M) :
    pointImages M z ((Tori.tensorClass c).obj W) := by
  obtain ⟨G, adj, V, ⟨i⟩⟩ := hW
  obtain ⟨j⟩ := nonempty_comp_tensorClass_iso (isPerfectArtinStack_pointSlice M z) hM adj c
  exact ⟨G, adj, _, ⟨(Tori.tensorClass c).mapIso i ≪≫ j.app V⟩⟩

/-- **There are no maps from `e 𝒪` to the values of `e` at inverse images of direct images** from a
point, if there are none to the values at direct images from the point. -/
theorem subsingleton_hom_of_pullbackClass {C : Type*} [Category.{u + 1} C]
    {e : StableHomotopy (isStableCategory_qcoh M) ⥤ C}
    {c : C ⥤ StableHomotopy (isStableCategory_qcoh M)} (adj : e ⊣ c) {a : SheafClasses M}
    (t : e ⋙ c ≅ Tori.tensorClass a) (hY : IsPerfectArtinStack Y) {p : M ⟶ Y}
    (ha : pullbackClass (fibreProduct.fst p p) a = pullbackClass (fibreProduct.snd p p) a)
    (h : ∀ V, pointImages M z V → Subsingleton (e.obj (unitObject M) ⟶ e.obj V)) {p₁}
    (hp : hoPull p ⊣ p₁) :
    Subsingleton (e.obj (unitObject M) ⟶ e.obj ((hoPull p).obj (p₁.obj W))) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hZ : IsPerfectArtinStack (fibreProduct p p) :=
    fibreProduct.isPerfectArtinStack hm p p hM hM hY
  obtain ⟨x₁, ⟨hx⟩⟩ := exists_hoPull_adjunction hM hZ (fibreProduct.snd p p)
  obtain ⟨y₁, ⟨hy⟩⟩ := exists_hoPull_adjunction hM hZ (fibreProduct.fst p p)
  obtain ⟨θ, hθ⟩ := exists_keepsCounits_fibreProduct p p hM hY
  let x := hoPull (fibreProduct.snd p p)
  obtain ⟨n, _⟩ : ∃ n : (hoPull p).obj (p₁.obj W) ⟶ y₁.obj (x.obj W), IsIso n :=
    ⟨_, isIso_homEquiv_of_couniversal hy
      (hθ W (hp.counit.app W) fun N => (hp.homEquiv N W).symm.bijective)⟩
  obtain ⟨α⟩ := nonempty_comp_coyoneda_iso hM adj t hZ ha.symm hx hy
  obtain ⟨b, ⟨i⟩⟩ := exists_nonempty_tensorClass_iso hM hZ hx W
  have := h _ (pointImages_tensorClass hM hW b)
  have : Subsingleton (e.obj (unitObject M) ⟶ e.obj (x₁.obj (x.obj W))) :=
    (e.mapIso i).homToEquiv.subsingleton
  have : Subsingleton (e.obj (unitObject M) ⟶ e.obj (y₁.obj (x.obj W))) :=
    @Equiv.subsingleton _ _ (α.app _).toEquiv this
  exact (e.mapIso (asIso n)).homToEquiv.subsingleton

end SatakeTheory.MainEquivalence
