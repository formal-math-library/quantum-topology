import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique

/-!
# Maps of torsors from points

Two torsors on an affine scheme have an algebra of isomorphisms. Two points of the torsors over one
point of the base give a point of this algebra. If the base embeds in a ring and the values of this
point lie in the base, there is a map of the torsors that carries one of the given points to the
other.

## Main results

* `HopfAlgebra.AffineTorsor.exists_hom_of_forall_mem_range`: **maps of torsors from points.**
* `HopfAlgebra.AffineTorsor.Hom.eq_of_comp_eq`: they are unique.
-/

noncomputable section

universe u

open TensorProduct RightComodule

namespace HopfAlgebra.AffineTorsor

variable {k H S S' B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing S] [Algebra k S]
  [CommRing S'] [Algebra k S'] [CommRing B] [Algebra k B] {P Q : AffineTorsor k H S}

/-- **Maps of torsors from points**: two points over the fractions of the base give a map of torsors
if the functions on isomorphisms have their values in the base. -/
theorem exists_hom_of_forall_mem_range {χ : S →ₐ[k] B} (hχ : Function.Injective χ)
    {x : P →ₐ[k] B} {y : Q →ₐ[k] B} (hx : ∀ b, x (algebraMap S P b) = χ b)
    (hy : ∀ b, y (algebraMap S Q b) = χ b)
    (h : ∀ b : isom P Q, pairing x y (fun b => (hx b).trans (hy b).symm) b ∈ Set.range χ) :
    ∃ f : Hom (AlgHom.id k S) Q P, x.comp f.toAlgHom = y := by
  have hxy (b : S) : x (algebraMap S P b) = y (algebraMap S Q b) := (hx b).trans (hy b).symm
  let μ : isom P Q →ₐ[k] B := (pairing x y hxy).comp ((isom P Q).val.restrictScalars k)
  let φ : isom P Q →ₐ[k] S :=
    (AlgEquiv.ofInjective χ hχ).symm.toAlgHom.comp (μ.codRestrict χ.range h)
  have hφ (b) : χ (φ b) = μ b :=
    congrArg Subtype.val ((AlgEquiv.ofInjective χ hχ).apply_symm_apply _)
  obtain ⟨f, hf⟩ := exists_hom_of_point (Hom.id P) φ fun b => hχ <| by
    rw [hφ]
    change pairing x y hxy (algebraMap S (P.A ⊗[S] Q.A) b) = _
    rw [Algebra.TensorProduct.algebraMap_apply, pairing_tmul, map_one, mul_one, hx]
    rfl
  refine ⟨f, eq_of_pairing_eq (p := x) (h := fun b => ?_) (h' := hxy) fun b => ?_⟩
  · rw [AlgHom.comp_apply, f.map_algebraMap]
    rfl
  · refine Eq.trans ?_ ((congrArg x (hf b)).symm.trans ((hx _).trans (hφ b)))
    exact (DFunLike.congr_fun (comp_pairing x ((Hom.id P).algebraMap_eq f) _) _).symm

/-- A map of torsors is determined by its composite with a point over an injective map. -/
theorem Hom.eq_of_comp_eq {ψ : S' →ₐ[k] S} {χ : S →ₐ[k] B} (hχ : Function.Injective χ)
    {T : AffineTorsor k H S'} {x : P →ₐ[k] B} (hx : ∀ b, x (algebraMap S P b) = χ b)
    {f f' : Hom ψ T P} (h : x.comp f.toAlgHom = x.comp f'.toAlgHom) : f = f' := by
  let V := P.baseChange χ
  let i := P.baseChangeHom χ
  let z : P →ₐ[k] V := (IsScalarTower.toAlgHom k B V).comp x
  obtain ⟨g, hg, -⟩ := P.existsUnique_act_eq z i.toAlgHom fun b =>
    (congrArg (algebraMap B V) (hx b)).trans (i.map_algebraMap b).symm
  have key (f : Hom ψ T P) : i.toAlgHom.comp f.toAlgHom = T.act (z.comp f.toAlgHom) g := by
    rw [← hg]
    exact T.isAlgebraCoaction.act_comp_of_isEquivariant P.isAlgebraCoaction f.isEquivariant z _
  refine Hom.ext (AlgHom.ext fun a => i.injective hχ ?_)
  refine DFunLike.congr_fun ((key f).trans (Eq.trans ?_ (key f').symm)) a
  rw [AlgHom.comp_assoc, AlgHom.comp_assoc, h]

end HopfAlgebra.AffineTorsor

end
