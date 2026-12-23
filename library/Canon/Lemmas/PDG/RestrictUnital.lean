import Canon.Algebra.PDG.Restrict

/-!
# Restriction along a unital morphism

Along a morphism `φ` with `φ 1 = 1` the restriction `M ↦ φ 1 • M` is the twisted restriction with
twist zero (`PDG.restrictHomotopyIso`).
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (φ : AlgHom B A) [h1 : Fact (φ.toNonUnitalAlgHom 1 = 1)]

/-- Along a unital morphism `φ 1 • M` is `M` with the differential untwisted. -/
def Mod.restrictUnitalIso (M : Mod A) :
    M.restrict φ ≅ M.twistedRestrict φ 0 (IsTwist.zero φ) where
  hom :=
    { toLinearMap :=
        { toFun := fun m => m.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_mem := fun _ _ hm => hm
      map_d := fun m => (LinearMap.congr_fun (Mod.twistD_zero M) m.1).symm }
  inv :=
    { toLinearMap :=
        { toFun := fun (m : M.carrier) => ⟨m, by rw [Mod.mem_cut, h1.out, one_smul]⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_mem := fun _ _ hm => hm
      map_d := fun (m : M.carrier) => Subtype.ext (LinearMap.congr_fun (Mod.twistD_zero M) m) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Along a unital morphism the restriction of homotopy categories is the twisted restriction with
twist zero. -/
def restrictHomotopyIso : restrictHomotopy φ ≅ twistedBimoduleTensorHomotopy φ (IsTwist.zero φ) :=
  let i : restrictMod φ ≅ twistedBimoduleTensor φ (IsTwist.zero φ) :=
    NatIso.ofComponents (fun M => M.restrictUnitalIso φ) fun _ => rfl
  CategoryTheory.Quotient.natIsoLift _
    (Functor.isoWhiskerRight i (Quotient.functor (homotopic B)))

end PDG

end
