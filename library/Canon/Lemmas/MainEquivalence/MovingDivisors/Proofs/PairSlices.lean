import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MapsOfPairs

/-!
# Slices of 2-fibre products

Let `Y` and `V` be prestacks over `B`. A pair of a point of `Y` and a point of `V` under `v` whose
images agree is a point of `Y` with an arrow from the image of `v` to its image.

## Main definition

* `MainEquivalence.sliceArrow`: the arrow of a point of the slice.

## Main results

* `MainEquivalence.existsUnique_sliceHom`: the maps of the slice.
* `MainEquivalence.exists_sliceArrow_eq`: each arrow is that of a point.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack

namespace MainEquivalence

variable {k : Type u} [CommRing k] {Y V B : ClassicalPrestack k}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {b : V.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {v : V.obj}

/-- Maps under the image of a point come from maps under the point. -/
theorem existsUnique_map_eq {x y : V.obj} (n : v ⟶ x) (n' : v ⟶ y) {χ : b.obj x ⟶ b.obj y}
    (h : b.map n ≫ χ = b.map n') : ∃! ψ, n ≫ ψ = n' ∧ b.map ψ = χ := by
  have hb {x y : V.obj} (m : x ⟶ y) : B.p.map (b.map m) =
      eqToHom (b.w_obj x) ≫ V.p.map m ≫ eqToHom (b.w_obj y).symm := Functor.congr_hom b.w m
  let w : V.p.obj x ⟶ V.p.obj y :=
    eqToHom (b.w_obj x).symm ≫ B.p.map χ ≫ eqToHom (b.w_obj y)
  have hw : V.p.map n ≫ w = V.p.map n' := by
    have h' := congrArg B.p.map h
    rw [Functor.map_comp, hb, hb] at h'
    have h'' := congrArg (fun z => eqToHom (b.w_obj v).symm ≫ z ≫ eqToHom (b.w_obj y)) h'
    simpa [w] using h''
  obtain ⟨ψ, ⟨hψ, hn⟩, hu⟩ := existsUnique_factor V n n' w hw
  refine ⟨ψ, ⟨hn, ?_⟩, fun ψ' ⟨h₁, h₂⟩ => hu ψ' ⟨?_, h₁⟩⟩
  · refine (existsUnique_factor B (b.map n) (b.map n') (B.p.map χ) ?_).unique ⟨?_, ?_⟩ ⟨rfl, h⟩
    · rw [← Functor.map_comp, h]
    · rw [hb, hψ]
      simp [w]
    · rw [← Functor.map_comp, hn]
  · have h₃ := (hb ψ').symm.trans (congrArg B.p.map h₂)
    simp [w, ← h₃]

/-- The arrow of a point of a slice of a 2-fibre product. -/
def sliceArrow (y : (sliceTotal (fiberProductSnd τ b) v).obj) : b.obj v ⟶ τ.obj y.1.fst :=
  b.map y.2 ≫ y.1.iso.inv

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The map of algebras of the arrow of a point. -/
theorem map_sliceArrow (y : (sliceTotal (fiberProductSnd τ b) v).obj) :
    B.p.map (sliceArrow y) = eqToHom (b.w_obj v) ≫
      valueAt ((sliceMap (fiberProductSnd τ b) v).comp (sliceToPoints v)) y ≫
        eqToHom (τ.w_obj y.1.fst).symm := by
  have := y.1.isHomLift
  have := IsHomLift.lift_id_inv B.p (Y.p.obj y.1.fst) y.1.iso
  have h₁ : B.p.map (b.map y.2) = eqToHom (b.w_obj v) ≫ V.p.map y.2 ≫ eqToHom _ :=
    Functor.congr_hom b.w y.2
  have h₂ := IsHomLift.fac' B.p (𝟙 (Y.p.obj y.1.fst)) y.1.iso.inv
  have h₃ : valueAt ((sliceMap (fiberProductSnd τ b) v).comp (sliceToPoints v)) y =
      V.p.map y.2 ≫ eqToHom y.1.base_eq := by
    refine (valueAt_comp _ _ y).trans ?_
    exact congrArg _ (valueAt_sliceToPoints (V := V) v _)
  rw [h₃]
  refine (B.p.map_comp _ _).trans ((congrArg₂ (· ≫ ·) h₁ h₂).trans ?_)
  simp

variable {y y' : (sliceTotal (fiberProductSnd τ b) v).obj}

/-- Maps of the slice respect the arrows. -/
theorem sliceArrow_comp (n : y ⟶ y') : sliceArrow y ≫ τ.map n.1.fst = sliceArrow y' :=
  comp_inv_comp n.1.w ((b.map_comp _ _).symm.trans (congrArg b.map n.2))

/-- **Maps of the slice** are the maps of the first points that respect the arrows. -/
theorem existsUnique_sliceHom (m : y.1.fst ⟶ y'.1.fst)
    (h : sliceArrow y ≫ τ.map m = sliceArrow y') : ∃! n : y ⟶ y', n.1.fst = m := by
  obtain ⟨ψ, ⟨h₁, h₂⟩, hu⟩ := existsUnique_map_eq y.2 y'.2 (comp_conjugate h)
  refine ⟨⟨⟨m, ψ, ((congrArg (y.1.iso.hom ≫ ·) h₂).trans (Iso.hom_inv_id_assoc _ _)).symm⟩, h₁⟩,
    rfl, fun n hn => CategoryOfElements.ext _ _ _
      (FiberProductPoint.Hom.ext hn (hu _ ⟨n.2, ?_⟩))⟩
  exact (Iso.eq_inv_comp y.1.iso).2
    (n.1.w.symm.trans (congrArg (fun m => τ.map m ≫ y'.1.iso.hom) hn))

variable (τ b) in
/-- **Each arrow** is that of a point of the slice. -/
theorem exists_sliceArrow_eq {z : Y.obj} (α : b.obj v ⟶ τ.obj z) :
    ∃ (x : V.obj) (i : τ.obj z ≅ b.obj x) (hi : B.p.IsHomLift (𝟙 (Y.p.obj z)) i.hom) (n : v ⟶ x),
      sliceArrow (τ := τ) (b := b) ⟨⟨z, x, i, hi⟩, n⟩ = α := by
  let f : V.p.obj v ⟶ Y.p.obj z :=
    eqToHom (b.w_obj v).symm ≫ B.p.map α ≫ eqToHom (τ.w_obj z)
  obtain ⟨x, n, hn⟩ := V.exists_lift v f
  have hx : V.p.obj x = Y.p.obj z := IsHomLift.codomain_eq V.p f n
  have hn' : V.p.map n = f ≫ eqToHom hx.symm := by simpa using IsHomLift.fac' V.p f n
  have hb : B.p.map (b.map n) =
      eqToHom (b.w_obj v) ≫ V.p.map n ≫ eqToHom (b.w_obj x).symm := Functor.congr_hom b.w n
  have e : B.p.obj (τ.obj z) = B.p.obj (b.obj x) :=
    (τ.w_obj z).trans (hx.symm.trans (b.w_obj x).symm)
  obtain ⟨θ, ⟨hθ, hα⟩, -⟩ := existsUnique_factor B α (b.map n) (eqToHom e) (by
    rw [hb, hn']
    simp [f])
  have hθ' : B.p.IsHomLift (𝟙 (Y.p.obj z)) θ :=
    isHomLift_id_of_map_eq θ (τ.w_obj z) ((b.w_obj x).trans hx) hθ
  have := isIso_of_isHomLift_id hθ'
  exact ⟨x, asIso θ, hθ', n, (IsIso.comp_inv_eq θ).2 hα.symm⟩

end MainEquivalence

end
