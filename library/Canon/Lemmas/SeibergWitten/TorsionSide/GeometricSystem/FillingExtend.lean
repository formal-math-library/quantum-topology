/-
Extending homomorphisms over a filling.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Filling
import Canon.Lemmas.SingularHomology.Augmentation
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# Homomorphisms over a filling

The exterior and the solid torus of a filling meet in a thickened torus, which is connected.  So
the homology of the filled piece is the pushout: a homomorphism out of that of the exterior to a
group without torsion extends exactly when, on the filled torus, it kills what dies in the solid
torus.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.exists_hom_comp_inclH`: the extension.
* `SeibergWitten.TorsionSide.TorusFilling.hom_ext`: a homomorphism is given by its composite with
  the inclusion.
-/

open scoped Manifold ContDiff
open Set SingularHomology CategoryTheory AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusFilling

variable {E M : TorusManifold} (f : TorusFilling E M)

/-- The filled end, in the solid torus. -/
private theorem exists_endLift :
    ∃ ρ : C(Torus × ℝ, Circle × ℂ), f.solidTorus.comp ρ = f.incl.comp (E.torusEnd f.slot) ∧
      Function.Surjective (integralH1.map ρ) ∧
      IsMayerVietorisSquare (TopCat.ofHom (E.torusEnd f.slot)) (TopCat.ofHom ρ)
        (TopCat.ofHom f.incl) (TopCat.ofHom f.solidTorus) := by
  have hs := f.isOpenEmbedding_solidTorus.isEmbedding
  have h : ∀ p, f.incl (E.torusEnd f.slot p) ∈ range f.solidTorus := fun p =>
    (f.range_inter.ge ⟨_, mem_range_self p, rfl⟩).2
  let ρ : C(Torus × ℝ, Circle × ℂ) :=
    ⟨fun p => hs.toHomeomorph.symm ⟨_, h p⟩, hs.toHomeomorph.symm.continuous.comp
      ((f.incl.comp (E.torusEnd f.slot)).continuous.subtype_mk h)⟩
  have hρ : f.solidTorus.comp ρ = f.incl.comp (E.torusEnd f.slot) := ContinuousMap.ext fun p =>
    congrArg Subtype.val (hs.toHomeomorph.apply_symm_apply ⟨_, h p⟩)
  let push : C(Circle, Circle × ℂ) := ⟨fun s => (s, 1), by fun_prop⟩
  have hpush : ∀ s, f.solidTorus (push s) ∈ range (f.incl.comp (E.torusEnd f.slot)) := fun s => by
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
      f.range_inter.le (f.image_compl_core.le ⟨push s, one_ne_zero, rfl⟩)
    exact ⟨p, hp⟩
  have hi := f.isOpenEmbedding_incl.comp (E.isOpenEmbedding_torusEnd f.slot)
  let σ : C(Circle, Torus × ℝ) :=
    ⟨fun s => hi.isEmbedding.toHomeomorph.symm ⟨_, hpush s⟩,
      hi.isEmbedding.toHomeomorph.symm.continuous.comp
        ((f.solidTorus.comp push).continuous.subtype_mk hpush)⟩
  have hρσ : ρ.comp σ = push := ContinuousMap.ext fun s => hs.injective <| by
    show (f.solidTorus.comp ρ) (σ s) = f.solidTorus (push s)
    rw [hρ]
    exact congrArg Subtype.val (hi.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hpush s⟩)
  refine ⟨ρ, hρ, ?_,
    { w := congrArg TopCat.ofHom hρ.symm
      isEmbedding_fst := (E.isOpenEmbedding_torusEnd f.slot).isEmbedding
      isEmbedding_left := f.isOpenEmbedding_incl.isEmbedding
      isEmbedding_right := hs
      exists_of_eq := fun x y hxy => ?_
      cover := ?_ }⟩
  · refine integralH1.surjective_map_of_comp_homotopic_id (g := σ.comp ContinuousMap.fst) ?_
    rw [← ContinuousMap.comp_assoc, hρσ]
    exact (homotopic_zeroSection (push.comp ContinuousMap.fst)).trans
      (homotopic_zeroSection (ContinuousMap.id _)).symm
  · change f.incl x = f.solidTorus y at hxy
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := f.range_inter.le ⟨mem_range_self x, y, hxy.symm⟩
    refine ⟨p, f.isOpenEmbedding_incl.injective hp, hs.injective ?_⟩
    exact (congrArg (fun g : C(Torus × ℝ, M.carrier) => g p) hρ).trans (hp.trans hxy)
  · change interior (range f.incl) ∪ interior (range f.solidTorus) = univ
    rw [f.isOpenEmbedding_incl.isOpen_range.interior_eq,
      f.isOpenEmbedding_solidTorus.isOpen_range.interior_eq, f.range_union]

/-- The homology of the filled piece comes from the exterior and the solid torus. -/
private theorem exists_map_add_map_eq (x : integralH1 M.carrier) :
    ∃ u v, integralH1.map f.incl u + integralH1.map f.solidTorus v = x := by
  obtain ⟨ρ, -, -, h⟩ := f.exists_endLift
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have h0 : (h.δ R 0).hom x = 0 := by
    have : PathConnectedSpace ↥(TopCat.of (Torus × ℝ)) :=
      inferInstanceAs (PathConnectedSpace (Torus × ℝ))
    have : PathConnectedSpace ↥(TopCat.of PUnit.{1}) :=
      inferInstanceAs (PathConnectedSpace PUnit.{1})
    let c : TopCat.of E.carrier ⟶ TopCat.of PUnit.{1} :=
      TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    have hiso : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).map
        (TopCat.ofHom (E.torusEnd f.slot) ≫ c)) :=
      isIso_singularHomologyFunctor_zero_map _ _
    refine (ModuleCat.mono_iff_injective _).1
      (IsIso.mono_of_iso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).map
        (TopCat.ofHom (E.torusEnd f.slot) ≫ c))) ?_
    rw [map_zero, Functor.map_comp, ConcreteCategory.comp_apply, h.map_fst_δ,
      map_zero]
  obtain ⟨u, v, huv⟩ := (h.δ_apply_eq_zero_iff R 0 x).1 h0
  exact ⟨u, -v, by rw [map_neg, ← sub_eq_add_neg]; exact huv⟩

/-- **A homomorphism out of the filled piece is given on the exterior.** -/
theorem hom_ext {G : Type} [AddCommGroup G] {p q : M.H →+ G}
    (h : p.comp f.inclH = q.comp f.inclH) : p = q := by
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := M.surjective_classMap y
  obtain ⟨u, v, rfl⟩ := f.exists_map_add_map_eq x
  obtain ⟨ρ, hρ, hsurj, -⟩ := f.exists_endLift
  obtain ⟨z, rfl⟩ := hsurj v
  rw [← integralH1.map_comp_apply, hρ, integralH1.map_comp_apply, ← map_add]
  exact DFunLike.congr_fun h (E.classMap _)

/-- **Extension over a filling.**  A homomorphism to a group without torsion which, on the filled
torus, kills the classes that die in the solid torus comes from the filled piece. -/
theorem exists_hom_comp_inclH {G : Type} [AddCommGroup G] [IsAddTorsionFree G] (p : E.H →+ G)
    (g : C(Torus, Circle × ℂ)) (hg : f.solidTorus.comp g = f.incl.comp (E.torus f.slot))
    (h : ∀ c : integralH1 Torus, integralH1.map (ContinuousMap.fst.comp g) c = 0 →
      p (E.classMap (integralH1.map (E.torus f.slot) c)) = 0) :
    ∃ p' : M.H →+ G, p'.comp f.inclH = p := by
  obtain ⟨ρ, hρ, hsurj, hMV⟩ := f.exists_endLift
  have hρg : ρ.comp (zeroSection Torus ℝ) = g := ContinuousMap.ext fun q =>
    f.isOpenEmbedding_solidTorus.injective <| by
      show (f.solidTorus.comp ρ) (zeroSection Torus ℝ q) = (f.solidTorus.comp g) q
      rw [hρ, hg]
      rfl
  let p₀ : integralH1 E.carrier →+ G := p.comp E.classMap
  let r : integralH1 (Torus × ℝ) →+ integralH1 (Circle × ℂ) :=
    (integralH1.map ρ).toAddMonoidHom
  have hker : r.ker ≤ (p₀.comp (integralH1.map (E.torusEnd f.slot)).toAddMonoidHom).ker :=
    fun z hz => by
      obtain ⟨c, rfl⟩ := integralH1.surjective_map_of_comp_homotopic_id
        (f := zeroSection Torus ℝ) (g := ContinuousMap.fst)
        (homotopic_zeroSection (ContinuousMap.id _)).symm z
      change integralH1.map ρ (integralH1.map (zeroSection Torus ℝ) c) = 0 at hz
      show p (E.classMap (integralH1.map (E.torusEnd f.slot)
        (integralH1.map (zeroSection Torus ℝ) c))) = 0
      rw [← integralH1.map_comp_apply, hρg] at hz
      rw [← integralH1.map_comp_apply]
      exact h c (by rw [integralH1.map_comp_apply, hz, map_zero])
  let φ : integralH1 (Circle × ℂ) →+ G := r.liftOfSurjective hsurj ⟨_, hker⟩
  have hφ : ∀ z, φ (integralH1.map ρ z) = p₀ (integralH1.map (E.torusEnd f.slot) z) :=
    AddMonoidHom.liftOfRightInverse_comp_apply r _ _ ⟨_, hker⟩
  let Φ : integralH1 E.carrier × integralH1 (Circle × ℂ) →+ integralH1 M.carrier :=
    (integralH1.map f.incl).toAddMonoidHom.coprod (integralH1.map f.solidTorus).toAddMonoidHom
  have hΦ : Function.Surjective Φ := fun x => by
    obtain ⟨u, v, huv⟩ := f.exists_map_add_map_eq x
    exact ⟨(u, v), huv⟩
  have hkerΦ : Φ.ker ≤ (p₀.coprod φ).ker := by
    rintro ⟨u, v⟩ huv
    change integralH1.map f.incl u + integralH1.map f.solidTorus v = 0 at huv
    obtain ⟨z, hzu, hzv⟩ := (hMV.map_eq_map_iff (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 u (-v)).1 (by
      show integralH1.map f.incl u = integralH1.map f.solidTorus (-v)
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left huv)
    change integralH1.map (E.torusEnd f.slot) z = u at hzu
    change integralH1.map ρ z = -v at hzv
    show p₀ u + φ v = 0
    rw [← hzu, ← hφ, hzv, map_neg, neg_add_cancel]
  let p₁ : integralH1 M.carrier →+ G := Φ.liftOfSurjective hΦ ⟨_, hkerΦ⟩
  let p' : M.H →+ G := QuotientAddGroup.lift _ p₁ fun x hx =>
    (isOfFinAddOrder_iff_eq_zero _).1 (p₁.isOfFinAddOrder hx)
  refine ⟨p', AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨u, rfl⟩ := E.surjective_classMap x
  show p₁ (integralH1.map f.incl u) = p₀ u
  have h1 : p₁ (Φ (u, 0)) = (p₀.coprod φ) (u, 0) :=
    AddMonoidHom.liftOfRightInverse_comp_apply Φ _ _ ⟨_, hkerΦ⟩ (u, 0)
  simpa [Φ] using h1

end SeibergWitten.TorsionSide.TorusFilling

end
