import Canon.Lemmas.MainEquivalence.Reducible.OppositeWeights

/-!
# Generators with heads after an affine map

Sheaves `p E` on a space, induced from sheaves `E` on a subspace, may have no maps to those of
smaller weight, and be determined by their restriction `s` to the subspace as far as maps between
equal weights go.  Then the same holds after pullback `r` along an affine map to which the
inclusion of the subspace lifts, if the functions of the affine map differ from the constants by
smaller weights.

## Main results

* `SatakeTheory.MainEquivalence.weightsLE_of_affine`: the weights of the `r p E i`.
* `SatakeTheory.MainEquivalence.isHead_of_affine`: restriction to the subspace gives their heads.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated

namespace SatakeTheory.MainEquivalence

variable {P F : Type*} [Category* P] [Category* F] [Preadditive P] [HasShift P ℤ] [HasZeroObject P]
  [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P] [HasShift F ℤ] {r : P ⥤ F}
  [r.CommShift ℤ] {r' : F ⥤ P} (adj : r ⊣ r') {ι : Type w} {d : ι → ℤ}

section Weights

variable {G : ι → P} (hr : ∀ i, (weightsLE G d (d i - 1)).trW (adj.unit.app (G i)))

include hr

/-- Maps to an object whose cone of the unit has small weights come from the base. -/
theorem exists_map_eq_of_affine {i j : ι} (hj : d i ≤ d j) {n : ℤ}
    (a : (r.obj (G j))⟦n⟧ ⟶ r.obj (G i)) :
    ∃ f : (G j)⟦n⟧ ⟶ G i, r.map f = (r.commShiftIso n).hom.app (G j) ≫ a := by
  obtain ⟨N, g, δ, hT, hN⟩ := hr i
  obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ _ hT
    (adj.homEquiv _ _ ((r.commShiftIso n).hom.app (G j) ≫ a))
    ((weightsLE_iff _ _ _ _).1 hN j (by omega) n _)
  exact ⟨f, (adj.homEquiv _ _).injective ((adj.homEquiv_unit _ _ _).trans
    ((adj.unit.naturality f).symm.trans hf.symm))⟩

variable [Preadditive F] [HasZeroObject F] [∀ n : ℤ, (shiftFunctor F n).Additive]
  [Pretriangulated F] [r.Additive]

/-- **Weights after an affine map.** -/
theorem weightsLE_of_affine (h₁ : ∀ i, weightsLE G d (d i) (G i)) (i : ι) :
    weightsLE (fun j => r.obj (G j)) d (d i) (r.obj (G i)) := by
  refine (weightsLE_iff _ _ _ _).2 fun j hj n a => ?_
  obtain ⟨f, hf⟩ := exists_map_eq_of_affine adj hr hj.le a
  rw [← cancel_epi ((r.commShiftIso n).hom.app (G j)), ← hf,
    (weightsLE_iff _ _ _ _).1 (h₁ i) j hj n f, r.map_zero, comp_zero]

end Weights

variable {M : Type*} [Category* M] [HasShift M ℤ] [Preadditive M] [Preadditive F] {p : M ⥤ P}
  [p.CommShift ℤ] {s : P ⥤ M} [r.Additive] {t : F ⥤ M} [t.Additive] {t' : M ⥤ F} {E : ι → M}

/-- **Heads after an affine map.** Here `s p = 1`, the pullbacks `r` and `t` have the right adjoints
`r'` and `t'`, and `t r = s`. -/
theorem isHead_of_affine (e : p ⋙ s ≅ 𝟭 M) (c : r ⋙ t ≅ s) (adj' : t ⊣ t')
    (h₁ : ∀ i, weightsLE (fun j => p.obj (E j)) d (d i) (p.obj (E i)))
    (h₂ : ∀ i j, d i = d j → ∀ (n : ℤ) (f : (p.obj (E j))⟦n⟧ ⟶ p.obj (E i)), s.map f = 0 → f = 0)
    (hr : ∀ i, (weightsLE (fun j => p.obj (E j)) d (d i - 1)).trW
      (adj.unit.app (p.obj (E i)))) (i : ι) :
    IsHead (fun j => r.obj (p.obj (E j))) d (d i) (adj'.unit.app (r.obj (p.obj (E i)))) := by
  intro j hj n
  let κ : r.obj ((p.obj (E j))⟦n⟧) ≅ (r.obj (p.obj (E j)))⟦n⟧ := (r.commShiftIso n).app _
  suffices H : Function.Bijective fun a : (r.obj (p.obj (E j)))⟦n⟧ ⟶ r.obj (p.obj (E i)) =>
      t.map a ≫ c.hom.app (p.obj (E i)) ≫ e.hom.app (E i) by
    convert! (adj'.homEquiv _ _).bijective.comp ((Function.Bijective.of_comp_iff'
      (c.app (p.obj (E i)) ≪≫ e.app (E i)).homToEquiv.bijective _).1 H) using 2 with a
    simp [Adjunction.homEquiv_unit]
  refine ⟨fun a b hab => sub_eq_zero.1 ?_, fun b => ?_⟩
  · obtain ⟨f, hf⟩ := exists_map_eq_of_affine adj hr hj (a - b)
    have hab : t.map (a - b) = 0 := by
      rw [t.map_sub, (cancel_mono (c.hom.app (p.obj (E i)) ≫ e.hom.app (E i))).1 hab, sub_self]
    have : f = 0 := hj.lt_or_eq.elim (fun hj => (weightsLE_iff _ _ _ _).1 (h₁ i) j hj n f)
      fun hj => h₂ i j hj n f (by
        rw [← cancel_epi (c.hom.app _), ← c.hom.naturality, Functor.comp_map, hf, t.map_comp, hab,
          comp_zero, zero_comp, comp_zero])
    rw [← cancel_epi κ.hom, comp_zero]
    exact hf.symm.trans (this ▸ r.map_zero _ _)
  · let κ' : p.obj ((E j)⟦n⟧) ≅ (p.obj (E j))⟦n⟧ := (p.commShiftIso n).app (E j)
    let b' := s.map κ'.hom ≫ c.inv.app _ ≫ t.map κ.hom ≫ b
    refine ⟨κ.inv ≫ r.map (κ'.inv ≫ p.map (e.inv.app _ ≫ b')), ?_⟩
    have h' : s.map (p.map (e.inv.app ((E j)⟦n⟧) ≫ b')) ≫ e.hom.app (E i) = b' :=
      (e.hom.naturality _).trans (by simp)
    have h'' := c.hom.naturality_assoc (κ'.inv ≫ p.map (e.inv.app _ ≫ b')) (e.hom.app (E i))
    rw [s.map_comp, Category.assoc, h', ← s.map_comp_assoc, κ'.inv_hom_id, s.map_id,
      Category.id_comp, c.hom_inv_id_app_assoc] at h''
    refine (congrArg (· ≫ _) (t.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h'').trans ?_))
    rw [← t.map_comp_assoc, Iso.inv_hom_id, t.map_id, Category.id_comp]

end SatakeTheory.MainEquivalence
