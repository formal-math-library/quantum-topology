import Canon.Lemmas.MainEquivalence.Kernels.LargestParts

/-!
# Largest parts given on restrictions

Let `K` and `K'` be functors on monoidal categories `C` and `𝒱` to one category `D`, and let the
objects of `𝒱` have degrees.  Let `D` have restrictions, one for each degree, such that maps to and
from certain values of `K` are maps of their restrictions.  Then natural isomorphisms of the
restrictions of values of `K` and of `K'` give the values of `K'` largest parts.

## Main results

* `CategoryTheory.ValueTensor.CrossTensor.exists_largestParts`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ValueTensor.CrossTensor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  {𝒱 : Type u₃} [Category.{v₃} 𝒱] [MonoidalCategory 𝒱] {K : C ⥤ D} {m : ValueTensor K}
  {K' : 𝒱 ⥤ D} (p : m.CrossTensor K') {N : 𝒱 ⥤ C} {I : Type*} {E : I → Type*}
  [∀ i, Category* (E i)] (r : ∀ i, D ⥤ E i) {d : 𝒱 → I}

/-- **Largest parts given on restrictions.** -/
theorem exists_largestParts (hd : ∀ {V W : 𝒱} (_ : V ⟶ W), d V = d W)
    (hN : ∀ V Z, Function.Bijective ((r (d V)).map : (K.obj (N.obj V) ⟶ Z) → _))
    (hN' : ∀ V Z, Function.Injective ((r (d V)).map : (Z ⟶ K.obj (N.obj V)) → _))
    (hT : ∀ V W Z, Function.Bijective
      ((r (d (V ⊗ W))).map : (K.obj (N.obj V ⊗ N.obj W) ⟶ Z) → _))
    (hP : ∀ {V W} {f : K.obj (N.obj V) ⟶ K'.obj V} {g : K.obj (N.obj W) ⟶ K'.obj W},
      IsIso ((r (d V)).map f) → IsIso ((r (d W)).map g) →
        IsIso ((r (d (V ⊗ W))).map (p.tensor f g)))
    (j : ∀ {i : I} {V : 𝒱} (_ : d V = i), (r i).obj (K.obj (N.obj V)) ≅ (r i).obj (K'.obj V))
    (hj : ∀ {i : I} {V W : 𝒱} (hV : d V = i) (hW : d W = i) (v : V ⟶ W),
      (r i).map (K.map (N.map v)) ≫ (j hW).hom = (j hV).hom ≫ (r i).map (K'.map v)) :
    ∃ (t : LargestParts p) (a : N ⋙ K ≅ t.functor),
      ∀ V, (r (d V)).map (a.hom.app V ≫ t.incl V) = (j rfl).hom := by
  choose t ht using fun V => (hN V (K'.obj V)).2 (j rfl).hom
  have hm (V : 𝒱) : Mono (t V) := ⟨fun f g e => hN' V _ (by
    have e' := congrArg (r (d V)).map e
    rwa [Functor.map_comp, Functor.map_comp, ht, cancel_mono] at e')⟩
  have hn {V W : 𝒱} (v : V ⟶ W) : K.map (N.map v) ≫ t W = t V ≫ K'.map v := by
    refine (hN V _).1 ?_
    have key : ∀ {i : I} (hi : d W = i), (r i).map (t W) = (j hi).hom := by
      rintro _ rfl
      exact ht W
    rw [Functor.map_comp, Functor.map_comp, ht, key (hd v).symm, hj]
  have hx (V W : 𝒱) : ∃ x : K.obj (N.obj V ⊗ N.obj W) ≅ K.obj (N.obj (V ⊗ W)),
      x.hom ≫ t (V ⊗ W) = p.tensor (t V) (t W) := by
    have h (U : 𝒱) : IsIso ((r (d U)).map (t U)) := ht U ▸ inferInstance
    have := hP (h V) (h W)
    let y := asIso ((r (d (V ⊗ W))).map (p.tensor (t V) (t W))) ≪≫ (j rfl).symm
    obtain ⟨x, hx⟩ := (hT V W _).2 y.hom
    obtain ⟨x', hx'⟩ := (hN (V ⊗ W) _).2 y.inv
    refine ⟨⟨x, x', (hT V W _).1 ?_, (hN (V ⊗ W) _).1 ?_⟩, (hT V W _).1 ?_⟩
    · rw [Functor.map_comp, hx, hx', Functor.map_id, Iso.hom_inv_id]
    · rw [Functor.map_comp, hx, hx', Functor.map_id, Iso.inv_hom_id]
    · rw [Functor.map_comp, hx, ht]
      simp [y]
  let T : LargestParts p := ⟨N.obj, t, hm, fun v => ⟨_, hn v⟩, hx⟩
  refine ⟨T, NatIso.ofComponents (fun V => Iso.refl (K.obj (N.obj V))) fun {V W} v => ?_,
    fun V => ?_⟩
  · refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (cancel_mono (t W)).1 ((hn v).trans (T.exists_map v).choose_spec.symm)
  · exact (congrArg (r (d V)).map (Category.id_comp (t V))).trans (ht V)

end CategoryTheory.ValueTensor.CrossTensor
