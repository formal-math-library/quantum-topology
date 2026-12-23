/-
Interpretations of the G2 spider over C(q) that agree with the state model on single webs.
-/
import Canon.Lemmas.Skein.Spider.G2.Contravariant
import Canon.Lemmas.Skein.Spider.G2.Equivalence

/-!
# Interpretations that agree on webs

A morphism from the empty word is determined by its composites with the webs to the empty word,
since over `ℂ(q)` invariants are detected by functionals and functionals are values of webs.  The
composites are scalars, so an interpretation agrees with the state model on every morphism from
the empty word once it does on single webs, although it is only assumed to respect scalars.

* `Skein.G2.exists_eq_smul_id`: a closed web is a scalar.
* `Skein.G2.map_eq_of_agree`: agreement on webs gives agreement on morphisms from the empty word.
* `Skein.G2.bijective_map_of_agree`: such an interpretation is bijective and additive on them.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.G2

open PlanarWebSignature

noncomputable section

/-- When the interpretation is faithful, an endomorphism of the empty word is a scalar. -/
theorem exists_eq_smul_id {K : Type} [Field K] (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]
    [(interpretationFunctor q).Faithful] (g : (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) :
    ∃ r : K, g = r • 𝟙 _ := by
  let G := interpretationFunctor q
  let e : K := (G.map g).1 (1 : K)
  refine ⟨e, G.map_injective ?_⟩
  rw [G.map_smul, G.map_id]
  refine Hopf.FDRep.hom_ext (LinearMap.ext_ring ?_)
  change (G.map g).1 (1 : K) = e • (1 : K)
  exact (mul_one e).symm

/-- An interpretation over `ℂ(q)` that agrees with the state model on single webs agrees with it
on the morphisms from the empty word. -/
theorem map_eq_of_agree (Φ : SpiderFunctor (genericParameter ℂ) singleSignature)
    (γ : ∀ X, Φ.functor.obj X ≅ (interpretationFunctor (genericParameter ℂ)).obj X)
    (hγ : ∀ (X Y : Spider (genericParameter ℂ)) (c : singleSignature.WebClass X.word Y.word),
      Φ.functor.map (PlanarWebCategory.ofWebClass c) ≫ (γ Y).hom =
        (γ X).hom ≫ (interpretationFunctor (genericParameter ℂ)).map
          (PlanarWebCategory.ofWebClass c))
    [(interpretationFunctor (genericParameter ℂ)).Full]
    [(interpretationFunctor (genericParameter ℂ)).Faithful] {k : ℕ}
    (f : (⟨[]⟩ : Spider (genericParameter ℂ)) ⟶ ⟨strands k⟩) :
    Φ.functor.map f ≫ (γ ⟨strands k⟩).hom =
      (γ ⟨[]⟩).hom ≫ (interpretationFunctor (genericParameter ℂ)).map f := by
  let G := interpretationFunctor (genericParameter ℂ)
  have : G.Additive := StrandRealization.functor_additive _ _
  suffices hd : (γ ⟨[]⟩).inv ≫ Φ.functor.map f ≫ (γ ⟨strands k⟩).hom - G.map f = 0 from
    (Iso.inv_comp_eq _).1 (sub_eq_zero.1 hd)
  refine eq_zero_of_forall_comp_eq_zero _ fun ψ => ?_
  obtain ⟨h, hh⟩ := (G.map_surjective : Function.Surjective
    (G.map : ((⟨strands k⟩ : Spider (genericParameter ℂ)) ⟶ ⟨[]⟩) → _)) ψ
  suffices H : ((γ ⟨[]⟩).inv ≫ Φ.functor.map f ≫ (γ ⟨strands k⟩).hom - G.map f) ≫ G.map h = 0 from
    (congrArg _ hh.symm).trans H
  clear hh
  have hmem : h ∈ (⊤ : Submodule (RatFunc ℂ) _) := trivial
  rw [← span_nonElliptic_eq_top (genericParameter ℂ) (strands k) []] at hmem
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨r, hr⟩ := exists_eq_smul_id _ (f ≫ PlanarWebCategory.ofWebClass c.1)
    simp only [Preadditive.sub_comp, Category.assoc, G, ← hγ ⟨strands k⟩ ⟨[]⟩ c.1,
      ← Functor.map_comp]
    rw [← Functor.map_comp_assoc, hr]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [G.map_add, Preadditive.comp_add, hx, hy, add_zero]
  | smul r x _ hx => rw [G.map_smul, Linear.comp_smul, hx, smul_zero]

/-- An interpretation over `ℂ(q)` that agrees with the state model on single webs is bijective
and additive on the morphisms from the empty word when the state model is bijective. -/
theorem bijective_map_of_agree (Φ : SpiderFunctor (genericParameter ℂ) singleSignature)
    (γ : ∀ X, Φ.functor.obj X ≅ (interpretationFunctor (genericParameter ℂ)).obj X)
    (hγ : ∀ (X Y : Spider (genericParameter ℂ)) (c : singleSignature.WebClass X.word Y.word),
      Φ.functor.map (PlanarWebCategory.ofWebClass c) ≫ (γ Y).hom =
        (γ X).hom ≫ (interpretationFunctor (genericParameter ℂ)).map
          (PlanarWebCategory.ofWebClass c))
    (hG : ∀ k : ℕ, Function.Bijective ((interpretationFunctor (genericParameter ℂ)).map :
        ((⟨[]⟩ : Spider (genericParameter ℂ)) ⟶ ⟨strands k⟩) → _)) (k : ℕ) :
    Function.Bijective
        (Φ.functor.map : ((⟨[]⟩ : Spider (genericParameter ℂ)) ⟶ ⟨strands k⟩) → _) ∧
      ∀ f g : (⟨[]⟩ : Spider (genericParameter ℂ)) ⟶ ⟨strands k⟩,
        Φ.functor.map (f + g) = Φ.functor.map f + Φ.functor.map g := by
  obtain ⟨hfull, hfaith, -⟩ :=
    full_faithful_essImage_of_bijective (interpretation (genericParameter ℂ)) hG
  have : (interpretationFunctor (genericParameter ℂ)).Full := hfull
  have : (interpretationFunctor (genericParameter ℂ)).Faithful := hfaith
  let e := (γ (⟨[]⟩ : Spider (genericParameter ℂ))).homCongr (γ ⟨strands k⟩)
  have key : (Φ.functor.map : ((⟨[]⟩ : Spider (genericParameter ℂ)) ⟶ ⟨strands k⟩) → _) =
      e.symm ∘ (interpretationFunctor (genericParameter ℂ)).map := funext fun f => by
    rw [Function.comp_apply, Equiv.eq_symm_apply, Iso.homCongr_apply,
      map_eq_of_agree Φ γ hγ f, Iso.inv_hom_id_assoc]
  refine ⟨key ▸ e.symm.bijective.comp (hG k), fun f g => ?_⟩
  have : (interpretationFunctor (genericParameter ℂ)).Additive :=
    StrandRealization.functor_additive _ _
  simp [key, e, Functor.map_add, Iso.homCongr]

end

end Skein.G2
