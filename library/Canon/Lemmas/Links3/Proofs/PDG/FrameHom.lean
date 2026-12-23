import Canon.Algebra.PDG.Restrict
import Canon.Lemmas.PDG.Box.Cone
import Canon.Lemmas.Links3.Proofs.PDG.MatrixFrame
import Canon.Published3.PDG.BimoduleHom
import Canon.Published3.PDG.Regular

/-!
# The functor of equivariant maps as a hom functor

A matrix frame in a p-DG algebra `A` is a finite p-complex `U` whose endomorphisms map to `A`.  For
an algebra `B` that is equal to the ground field, the proofs make the equivariant maps from `U` to a
p-DG module over `A` into a module over `B`.  This is the official functor of maps out of the
bimodule `U` over the endomorphisms and `B`, after the restriction of the modules over `A` to the
endomorphisms.

## Main definitions

* `Published3.Links.MatrixFrame.mapsModIso`
* `Published3.Links.MatrixFrame.mapsFunctorIso`
-/

noncomputable section

open CategoryTheory MulOpposite
open _root_.PDG.Ground (inverse inverse_algebraMap eq_zero_of_mem d_eq_zero)

namespace Published3.Links.MatrixFrame

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A B : _root_.PDG.Alg k p δ} (D : _root_.PDG.MatrixFrame A)
  (hB : Function.Bijective (algebraMap k B.carrier))

/-- The map of the endomorphisms of a frame into the algebra, as a morphism of p-DG algebras. -/
def frameHom : _root_.PDG.AlgHom (endAlg D) A where
  toNonUnitalAlgHom := (D.j : Module.End k D.U →ₙₐ[k] A.carrier)
  map_mem i e he := by
    have h : D.j e * 1 ∈ A.grading (i + 0) :=
      (restrictMod D (PDG.regular A)).smul_mem he A.isPDGAlgebra.graded.one_mem
    rwa [mul_one, add_zero] at h
  map_d e := (D.j_d e).symm

/-- The p-complex of a frame as a bimodule over its endomorphisms and an algebra `B` that is equal
to the ground field. -/
def frameBimodule : PDG.Bimodule (endAlg D) B :=
  letI : Module B.carrierᵐᵒᵖ (frameMod D).carrier := Module.compHom (frameMod D).carrier
    ((inverse hB).toRingHom.fromOpposite fun _ _ => Commute.all _ _)
  haveI : IsScalarTower k B.carrierᵐᵒᵖ (frameMod D).carrier := ⟨fun c b u => by
    change inverse hB (c • b.unop) • u = c • inverse hB b.unop • u
    rw [Algebra.smul_def, map_mul, inverse_algebraMap, mul_smul]⟩
  haveI : SMulCommClass (endAlg D).carrier B.carrierᵐᵒᵖ (frameMod D).carrier :=
    ⟨fun e b u => (e : Module.End k D.U).map_smul _ u⟩
  { toMod := frameMod D
    op_smul_mem := fun i j u b hu hb => by
      change inverse hB b • u ∈ (frameMod D).grading (i + j)
      rcases eq_or_ne j 0 with rfl | hj
      · rw [add_zero]
        exact Submodule.smul_mem _ _ hu
      · rw [eq_zero_of_mem hB hj hb, map_zero, zero_smul]
        exact zero_mem _
    leibniz_op := fun u b => by
      change (frameMod D).d (inverse hB b • u) =
        inverse hB b • (frameMod D).d u + inverse hB (B.d b) • u
      rw [map_smul, d_eq_zero hB, map_zero, zero_smul, add_zero] }

variable {M : _root_.PDG.Mod A}

/-- An equivariant map from a frame as a map of modules over its endomorphisms. -/
def toRestrict (f : D.maps M) :
    (frameMod D).carrier →ₗ[(endAlg D).carrier] (M.restrict (frameHom D)).carrier where
  toFun u := ⟨f.1 u, (f.2 1 u).symm⟩
  map_add' u v := Subtype.ext (f.1.map_add u v)
  map_smul' e u := Subtype.ext (f.2 e u)

/-- An equivariant map of degree `n` raises degrees by `n`. -/
theorem toRestrict_mem {n : ℤ} {f : D.maps M} (hf : f ∈ D.mapsGrading M n) :
    toRestrict D f ∈ PDG.mapsOfDegree (frameMod D) (M.restrict (frameHom D)) n := fun i u hu => by
  have h : piece D.basis D.deg i ≤ (M.grading (i + n)).comap f.1 := Submodule.span_le.2 (by
    rintro _ ⟨l, rfl, rfl⟩
    exact (D.mem_mapsGrading M).1 hf l)
  exact h hu

/-- An equivariant map is a sum of homogeneous maps. -/
theorem toRestrict_mem_gradedHom (f : D.maps M) :
    toRestrict D f ∈ PDG.gradedHom (frameMod D) (M.restrict (frameHom D)) := by
  have h := (D.isInternal_mapsGrading M).submodule_iSup_eq_top
  refine Submodule.iSup_induction _ (motive := fun f => toRestrict D f ∈ PDG.gradedHom _ _)
    (h ▸ Submodule.mem_top : f ∈ ⨆ n, D.mapsGrading M n)
    (fun n f hf => Submodule.mem_iSup_of_mem n (toRestrict_mem D hf)) (zero_mem _)
    fun f g hf hg => add_mem hf hg

variable (M) in
/-- The equivariant maps from a frame to a module, as maps out of a bimodule. -/
def mapsHom : D.mapsMod hB M ⟶ (frameBimodule D hB).hom (M.restrict (frameHom D)) where
  toLinearMap :=
    { toFun := fun f => ⟨toRestrict D f, toRestrict_mem_gradedHom D f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun b f => Subtype.ext <| LinearMap.ext fun u => Subtype.ext
        (f.1.map_smul (inverse hB b) u).symm }
  map_mem _ _ hf := toRestrict_mem D hf
  map_d _ := rfl

/-- The equivariant maps are all maps of modules over the endomorphisms. -/
theorem bijective_mapsHom : Function.Bijective (mapsHom D hB M).toLinearMap := by
  refine ⟨fun f g h => Subtype.ext (LinearMap.ext fun u => ?_), fun g => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun (congrArg Subtype.val h) u)
  · exact (M.cut (frameHom D)).subtype.comp (g.1.restrictScalars k)
  · exact fun e u => congrArg Subtype.val (g.1.map_smul (e : Module.End k D.U) u)
  · rfl

variable (M) in
/-- **The module of equivariant maps** is the official module of maps out of the bimodule of the
frame. -/
def mapsModIso : D.mapsMod hB M ≅ (frameBimodule D hB).hom (M.restrict (frameHom D)) :=
  haveI := _root_.PDG.Mod.isIso_of_bijective (mapsHom D hB M) (bijective_mapsHom D hB)
  asIso (mapsHom D hB M)

/-- **The functor of equivariant maps** is the restriction to the endomorphisms of the frame,
followed by the official hom functor of its bimodule. -/
def mapsFunctorIso : D.mapsFunctor hB ≅
    _root_.PDG.restrictMod (frameHom D) ⋙ (frameBimodule D hB).homFunctor :=
  NatIso.ofComponents (mapsModIso D hB) fun _ => rfl

end Published3.Links.MatrixFrame
