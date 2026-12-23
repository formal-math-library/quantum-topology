import Canon.Lemmas.TwistedAlexander.CoveringShapiro
import Canon.Published3.TwistedHomology.Shapiro
import Canon.Published3.TwistedHomology.TrivialCoefficients

/-!
# Chains with twisted coefficients

The chains with twisted coefficients of `Canon.Lemmas.TwistedAlexander.TrivialGroup`, their maps and
their isomorphisms are those of `Canon.Published3.TwistedHomology`.

## Main results

* `twistedChains_eq`, `twistedChainsMap_eq`: the complexes and their maps.
* `chainComplexIsoTwistedChains_eq`: the case of the trivial group.
* `twistedChainsIndIso_eq`: Shapiro's lemma.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Published3.Links.TwistedChains

open TwistedHomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

/-- **The twisted chain complexes agree.** -/
theorem twistedChains_eq (A : Rep.{u} k G) (L : SimplicialObject (Action (Type u) G)) :
    Rep.twistedChains A L = twistedChains A L :=
  rfl

/-- **The maps of twisted chains agree.** -/
theorem twistedChainsMap_eq {A : Rep.{u} k G} {B : Rep.{u} k H}
    {L : SimplicialObject (Action (Type u) G)} {M : SimplicialObject (Action (Type u) H)}
    (e : G →* H) (θ : L ⟶ M ⋙ Action.res (Type u) e) (φ : A ⟶ Rep.res e B) :
    Rep.twistedChainsMap e φ θ = twistedChainsMap e θ φ := by
  refine HomologicalComplex.hom_ext _ _ fun n => twistedChains_hom_ext fun x a => ?_
  refine Eq.trans ?_ (twistedChainsMap_f_twistedChain e θ φ n x a).symm
  exact Rep.coinvariantsTensorLinearizationMap_mk e φ.hom.toLinearMap (Rep.hom_res_apply e φ)
    (Rep.appRes e θ (op ⦋n⦌)) (Rep.appRes_smul e θ (op ⦋n⦌)) a x 1

/-- Every representation of the trivial group is trivial. -/
local instance [Subsingleton G] (A : Rep.{u} k G) : A.ρ.IsTrivial :=
  ⟨fun g => by rw [Subsingleton.elim g 1, map_one]; rfl⟩

/-- **Twisted chains for the trivial group** are the ordinary chains, by the same isomorphism. -/
theorem chainComplexIsoTwistedChains_eq [Subsingleton G] (A : Rep.{u} k G)
    (L : SimplicialObject (Action (Type u) G)) :
    Rep.chainComplexIsoTwistedChains A L =
      (trivialTwistedChainsIso A (𝟙 (L ⋙ Action.forget (Type u) G))
        (fun _ => Function.surjective_id) fun n x y => by
          refine ⟨fun h => ⟨1, ?_⟩, ?_⟩
          · rw [map_one]; exact h
          · rintro ⟨g, rfl⟩
            rw [Subsingleton.elim g 1, map_one]; rfl).symm := by
  refine Iso.ext ((Iso.comp_hom_eq_id _).1 (HomologicalComplex.hom_ext _ _ fun n =>
    SSet.chainComplex_hom_ext fun x => ?_))
  refine (Rep.ι_chainsToTwistedChainsF_assoc A L n x _).trans ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  exact trivialTwistedChainsHom_f_twistedChain A (p := 𝟙 (L ⋙ Action.forget (Type u) G))
    (fun n g x => by rw [Subsingleton.elim g 1, map_one]; rfl) n x a

/-- The components of an isomorphism of complexes followed by an equality of complexes. -/
theorem hom_f_of_eq_trans {K L L' : ChainComplex (ModuleCat.{u} k) ℕ} {j : K ≅ L'} {i : K ≅ L}
    {h : L = L'} (hj : j = i ≪≫ eqToIso h) (n : ℕ) (hX : L.X n = L'.X n) :
    j.hom.f n = i.hom.f n ≫ eqToHom hX := by
  subst h hj
  simp

/-- **Shapiro's lemma** for twisted chains gives the same isomorphism. -/
theorem twistedChainsIndIso_eq (e : G →* H) (A : Rep.{u} k G)
    (M : SimplicialObject (Action (Type u) H)) :
    Rep.twistedChainsIndIso e A M = (twistedChainsIndIso e A M).symm := by
  refine Iso.ext ((Iso.hom_comp_eq_id _).1 (HomologicalComplex.hom_ext _ _ fun n => ?_))
  have h : (twistedChainsIndIso e A M).hom.f n =
      (Rep.coinvariantsTensorIndIso e A ((M ⋙ Rep.linearization k H).obj (op ⦋n⦌))).inv := by
    refine twistedChains_hom_ext fun x a => ?_
    refine (twistedChainsMap_f_twistedChain e _ _ n x a).trans ?_
    refine Eq.trans ?_ (Rep.coinvariantsTensorIndInv_mk_tmul_indMk e a _).symm
    rfl
  have h' : (Rep.twistedChainsIndIso e A M).hom.f n =
      (Rep.coinvariantsTensorIndIso e A ((M ⋙ Rep.linearization k H).obj (op ⦋n⦌))).hom :=
    have h₁ := hom_f_of_eq_trans (Rep.twistedChainsIndIso.eq_1 e A M) n rfl
    h₁.trans (Category.comp_id _)
  refine (HomologicalComplex.comp_f _ _ n).trans ?_
  exact (congrArg₂ (· ≫ ·) h h').trans (Iso.inv_hom_id _)

end Published3.Links.TwistedChains
