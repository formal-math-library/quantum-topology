/-
Interpretations of the G2 spider that are bijective on the webs from the empty word.
-/
import Canon.Lemmas.Skein.Spider.G2.Fullness
import Canon.Lemmas.Skein.Spider.G2.Spanning
import Canon.Lemmas.WebCategory.FullFaithful

/-!
# Interpretations bijective on the webs from the empty word

An interpretation that is bijective on the webs from the empty word is an equivalence with the
tensor powers of the seven-dimensional module.  If it is also additive there, it takes the
non-elliptic webs to a basis of the invariants as soon as these are independent in the spider.
For the state model both conditions follow from one count: no more non-elliptic classes than
weight paths to zero.

* `Skein.G2.full_faithful_essImage_of_bijective`: the equivalence.
* `Skein.G2.basis_invariant_of_bijective`: the basis of invariants.
* `Skein.G2.bijective_and_linearIndependent_of_card_le`: the conditions, from the count.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.G2

open PlanarWebSignature

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The non-elliptic webs with given ends as morphisms of the spider. -/
abbrev nonEllipticWeb (k : ℕ)
    (c : {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c}) :
    (⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩ :=
  PlanarWebCategory.ofWebClass c.1

variable {q}

/-- An interpretation that is bijective on the webs from the empty word is an equivalence with
the tensor powers of the module. -/
theorem full_faithful_essImage_of_bijective (Φ : SpiderFunctor q singleSignature)
    (h : ∀ k : ℕ, Function.Bijective
      (Φ.functor.map : ((⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩) → _)) :
    Φ.functor.Full ∧ Φ.functor.Faithful ∧
      Φ.functor.essImage = isTensorWord (fun _ : singleSignature.Colour => G2Fundamental.V q) := by
  obtain ⟨hf, hf'⟩ := PlanarWebCategory.full_and_faithful_of_bijective_map Φ.functor fun t => by
    rw [show t = strands t.length from List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩]
    exact h _
  exact ⟨hf, hf', PlanarWebCategory.essImage_eq_isTensorWord _ Φ.strandIso⟩

/-- An interpretation that is additive and bijective on the webs from the empty word takes
independent non-elliptic webs to a basis of the invariants. -/
theorem basis_invariant_of_bijective (Φ : SpiderFunctor q singleSignature) {k : ℕ}
    (h : Function.Bijective (Φ.functor.map : ((⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩) → _))
    (hadd : ∀ f g : (⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩,
      Φ.functor.map (f + g) = Φ.functor.map f + Φ.functor.map g)
    (hli : LinearIndependent K (nonEllipticWeb q k)) :
    LinearIndependent K
        (fun c : {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =>
          Φ.invariant c.1) ∧
      Submodule.span K
          (Set.range fun c : {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =>
            Φ.invariant c.1) = ⊤ := by
  let m : ((⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩) →ₗ[K] _ :=
    { toFun := Φ.functor.map, map_add' := hadd, map_smul' := fun r f => Φ.functor.map_smul r f }
  let L := LinearEquiv.ofBijective m h
  let E := L.trans (Linear.homCongr K (Functor.Monoidal.εIso Φ.functor).symm
    (PlanarWebCategory.wordIso Φ.functor Φ.strandIso (strands k)))
  have e : (fun c : {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} =>
      Φ.invariant c.1) = E ∘ nonEllipticWeb q k :=
    funext fun c => (Category.assoc _ _ _).symm
  rw [e]
  refine ⟨hli.map' E.toLinearMap E.ker, ?_⟩
  rw [Set.range_comp E, ← LinearEquiv.coe_coe, Submodule.span_image,
    span_nonElliptic_eq_top q [] (strands k), Submodule.map_top]
  exact LinearMap.range_eq_top.2 E.surjective

variable (q)

/-- When there are no more non-elliptic classes than paths, the interpretation of the state
model is bijective on the webs from the empty word and the non-elliptic webs are independent. -/
theorem bijective_and_linearIndependent_of_card_le (k : ℕ)
    [Finite {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c}]
    (hcard : Nat.card {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c} ≤
      Nat.card {π : List Label // IsReturn k π}) :
    Function.Bijective ((interpretationFunctor q).map :
        ((⟨[]⟩ : Spider q) ⟶ ⟨strands k⟩) → _) ∧
      LinearIndependent K (nonEllipticWeb q k) := by
  cases nonempty_fintype {c : singleSignature.WebClass [] (strands k) // IsNonElliptic c}
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨hb, hli, -⟩ := bijective_mapLin_of_span q k (nonEllipticWeb q k)
    (span_nonElliptic_eq_top q [] (strands k)) hcard
  exact ⟨hb, LinearIndependent.of_comp (mapLin q k) hli⟩

end

end Skein.G2
