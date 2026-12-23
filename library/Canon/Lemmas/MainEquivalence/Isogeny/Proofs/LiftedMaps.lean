import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedCharacters
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PerfectBaseChange
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TensoredImages
import Canon.Lemmas.MainEquivalence.Isogeny.SectionValues

/-!
# Lifting maps from the unit

Let `e` be a functor on the sheaves on a perfect stack `M`, with a right adjoint `c` such that
`c (e W) = W ⊗ a`.  Let `p : M ⟶ Y` be a map of perfect stacks such that the two inverse images of
`a` to `M ×_Y M` are isomorphic.  If the maps from `e 𝒪` to the values of `e` at inverse images from
`Y` come from maps of sheaves, then so do those to all values of `e`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_comp_coyoneda_iso`: the maps from `e 𝒪` to values at direct
  images.
* `SatakeTheory.MainEquivalence.surjective_map_of_pullbackClass`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section General

variable {L Z C : Type*} [Category* L] [Category* Z] [Category* C] {x y : L ⥤ Z} {s : Z ⥤ L}
  {x₁ y₁ : Z ⥤ L} {s₁ : L ⥤ Z} {e : L ⥤ C} {V : C}

/-- If `V` has the same maps to the values at direct images along `x` and along `y`, then those to
the value at `y₁ (x W)` map onto those to the value at `W`. -/
theorem exists_surjective_comp_map (hx : x ⊣ x₁) (hy : y ⊣ y₁) (hs : s ⊣ s₁) (i : x ⋙ s ≅ 𝟭 L)
    (j : y ⋙ s ≅ 𝟭 L) (α : y₁ ⋙ e ⋙ coyoneda.obj (op V) ≅ x₁ ⋙ e ⋙ coyoneda.obj (op V)) (W : L) :
    ∃ g : y₁.obj (x.obj W) ⟶ W, Function.Surjective fun v : V ⟶ e.obj _ => v ≫ e.map g := by
  let κ : s₁ ⋙ y₁ ≅ 𝟭 L := ((hy.comp hs).ofNatIsoLeft j).rightAdjointUniq .id
  let u : x.obj W ⟶ s₁.obj W := hs.homEquiv _ _ (i.hom.app W)
  let z : x₁.obj (s₁.obj W) ⟶ W :=
    i.inv.app _ ≫ s.map (hx.counit.app (s₁.obj W)) ≫ hs.counit.app W
  have hz : x.map z ≫ u = hx.counit.app (s₁.obj W) := by
    have h := i.hom.naturality z
    simp only [Functor.comp_map, Functor.id_map] at h
    rw [← hs.homEquiv_naturality_left, h]
    simp [z, hs.homEquiv_unit]
  refine ⟨y₁.map u ≫ κ.hom.app W, fun v => ?_⟩
  obtain ⟨v', hv'⟩ := surjective_comp_map_of_sections hx α hz (v ≫ e.map (κ.inv.app W))
  exact ⟨v', by simp [reassoc_of% hv']⟩

end General

variable {k : Type u} [Field k] [CharZero k] {M Y Z : Prestack k} (hM : IsPerfectArtinStack M)
  {C : Type*} [Category.{u + 1} C] {e : StableHomotopy (isStableCategory_qcoh M) ⥤ C}
  {c : C ⥤ StableHomotopy (isStableCategory_qcoh M)} (adj : e ⊣ c) {a : SheafClasses M}
  (t : e ⋙ c ≅ Tori.tensorClass a)

include hM adj t

/-- The maps to the values at direct images depend on the inverse image of `a` alone. -/
theorem nonempty_comp_coyoneda_iso (hZ : IsPerfectArtinStack Z) {x y : Z ⟶ M}
    (h : pullbackClass x a = pullbackClass y a) {x₁ y₁} (hx : hoPull x ⊣ x₁) (hy : hoPull y ⊣ y₁) :
    Nonempty (y₁ ⋙ e ⋙ coyoneda.obj (op (e.obj (unitObject M))) ≅
      x₁ ⋙ e ⋙ coyoneda.obj (op (e.obj (unitObject M)))) := by
  obtain ⟨i⟩ := nonempty_comp_tensorClass_comp_coyoneda_iso hZ hM hx a
    (eqToIso (hoPull_obj_unitObject x))
  obtain ⟨j⟩ := nonempty_comp_tensorClass_comp_coyoneda_iso hZ hM hy a
    (eqToIso (hoPull_obj_unitObject y))
  rw [h] at i
  let l : e ⋙ coyoneda.obj (op (e.obj (unitObject M))) ≅
      Tori.tensorClass a ⋙ coyoneda.obj (op (unitObject M)) :=
    Functor.isoWhiskerLeft e (adj.compCoyonedaIso.app (op (unitObject M))) ≪≫
      Functor.isoWhiskerRight t (coyoneda.obj (op (unitObject M)))
  exact ⟨Functor.isoWhiskerLeft y₁ l ≪≫ j ≪≫ i.symm ≪≫ Functor.isoWhiskerLeft x₁ l.symm⟩

/-- **Maps from `e 𝒪` come from maps of sheaves** if those to the values at inverse images from `Y`
do so. -/
theorem surjective_map_of_pullbackClass (hY : IsPerfectArtinStack Y) {p : M ⟶ Y}
    (ha : pullbackClass (fibreProduct.fst p p) a = pullbackClass (fibreProduct.snd p p) a)
    (h : ∀ N, Function.Surjective fun f : unitObject M ⟶ (hoPull p).obj N => e.map f)
    (W : StableHomotopy (isStableCategory_qcoh M)) :
    Function.Surjective fun f : unitObject M ⟶ W => e.map f := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hZ : IsPerfectArtinStack (fibreProduct p p) :=
    fibreProduct.isPerfectArtinStack hm p p hM hM hY
  let s : M ⟶ fibreProduct p p := fibreProduct.lift (𝟙 M) (𝟙 M) rfl
  obtain ⟨p₁, ⟨hp⟩⟩ := exists_hoPull_adjunction hY hM p
  obtain ⟨x₁, ⟨hx⟩⟩ := exists_hoPull_adjunction hM hZ (fibreProduct.snd p p)
  obtain ⟨y₁, ⟨hy⟩⟩ := exists_hoPull_adjunction hM hZ (fibreProduct.fst p p)
  obtain ⟨s₁, ⟨hs⟩⟩ := exists_hoPull_adjunction hZ hM s
  obtain ⟨θ, hθ⟩ := exists_keepsCounits_fibreProduct p p hM hY
  obtain ⟨n, _⟩ : ∃ n : (hoPull p).obj (p₁.obj W) ⟶ y₁.obj ((hoPull _).obj W), IsIso n :=
    ⟨_, isIso_homEquiv_of_couniversal hy
      (hθ W (hp.counit.app W) fun N => (hp.homEquiv N W).symm.bijective)⟩
  obtain ⟨α⟩ := nonempty_comp_coyoneda_iso hM adj t hZ ha.symm hx hy
  have hs' {q : fibreProduct p p ⟶ M} (hq : s ≫ q = 𝟙 M) : hoPull q ⋙ hoPull s = 𝟭 _ :=
    (sheafPullback_comp s q).symm.trans ((congrArg sheafPullback hq).trans (sheafPullback_id M))
  obtain ⟨g, hg⟩ := exists_surjective_comp_map hx hy hs
    (eqToIso (hs' (fibreProduct.lift_snd _ _ rfl))) (eqToIso (hs' (fibreProduct.lift_fst _ _ rfl)))
    α W
  intro v
  obtain ⟨v, rfl⟩ := hg v
  obtain ⟨f, hf⟩ := h _ (v ≫ e.map (inv n))
  exact ⟨f ≫ n ≫ g, by simp [hf]⟩

end SatakeTheory.MainEquivalence
