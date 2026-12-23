/-
The action of additive maps of the coefficients on singular cohomology.
-/
import Canon.Lemmas.ComplementaryLemmas.PeriodicCohomology.Periodic
import Canon.Lemmas.ComplementaryLemmas.PeriodicCohomology.RingWeights
import Canon.Models.FurtherNotions.SingularWithCup

/-!
# Additive maps of the coefficients

An additive map `f : R → R` acts on singular cochains with values in `R`, and so on singular
cohomology of pairs of spaces.  The action commutes with induced maps and with connecting
homomorphisms.  A splitting of `R` by weights therefore splits singular cohomology by weights.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.coefficientMap`: the action.
* `ComplementaryLemmas.PeriodicCohomology.map_coefficientMap`,
  `ComplementaryLemmas.PeriodicCohomology.δ_coefficientMap`,
  `ComplementaryLemmas.PeriodicCohomology.coefficientMap_mul`: its compatibility with induced maps, with
  connecting homomorphisms and with products.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.toWeights`: the splitting of singular cohomology.
-/

universe u

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularCohomology SingularCup

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

variable {R : Type u} [CommRing R] (f : R →+ R)

/-- The coboundary commutes with an additive map of the values. -/
theorem coboundary_comp (X : TopCat.{u}) (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    singularCochainCoboundary R R X n (fun σ => f (c σ)) =
      fun σ => f (singularCochainCoboundary R R X n c σ) := by
  funext σ
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, map_zsmul, map_sum]

/-- An additive map of the values respects relative cochains. -/
theorem comp_mem_cochains {X : TopCat.{u}} {𝒜 : Set (Set X)} {n : ℕ}
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (hc : c ∈ relativeSingularCochains R R X 𝒜 n) :
    (fun σ => f (c σ)) ∈ relativeSingularCochains R R X 𝒜 n := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply] at hc ⊢
  exact fun σ hσ => (congrArg f (hc σ hσ)).trans (map_zero f)

/-- The action on relative cocycles. -/
def cocycleMap (X : TopCat.{u}) (𝒜 : Set (Set X)) (n : ℕ) :
    relativeSingularCocycles R R X 𝒜 n →+ relativeSingularCocycles R R X 𝒜 n where
  toFun z := ⟨fun σ => f (z.1 σ), comp_mem_cochains f z.2.1, LinearMap.mem_ker.2 (by
    rw [coboundary_comp, LinearMap.mem_ker.1 z.2.2]
    exact funext fun _ => map_zero f)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero f)
  map_add' z w := Subtype.ext (funext fun σ => map_add f (z.1 σ) (w.1 σ))

/-- An additive map of the values respects relative coboundaries. -/
theorem comp_mem_coboundaries {X : TopCat.{u}} {𝒜 : Set (Set X)} {n : ℕ}
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → R} (hc : c ∈ relativeSingularCoboundaries R R X 𝒜 n) :
    (fun σ => f (c σ)) ∈ relativeSingularCoboundaries R R X 𝒜 n := by
  match n with
  | 0 =>
    have h : c = 0 := (Submodule.mem_bot R).1 hc
    exact (Submodule.mem_bot R).2 (funext fun σ => (congrArg f (congrFun h σ)).trans (map_zero f))
  | n + 1 =>
    obtain ⟨b, hb, rfl⟩ := hc
    exact ⟨_, comp_mem_cochains f hb, coboundary_comp f X n b⟩

/-- The action on the cohomology of relative cochains. -/
def relMap (X : TopCat.{u}) (𝒜 : Set (Set X)) (n : ℕ) :
    relativeSingularCohomology R R X 𝒜 n →+ relativeSingularCohomology R R X 𝒜 n :=
  QuotientAddGroup.map _ _ (cocycleMap f X 𝒜 n) fun _ h => comp_mem_coboundaries f h

/-- The action on the class of a cocycle. -/
theorem relMap_mk (X : TopCat.{u}) (𝒜 : Set (Set X)) (n : ℕ)
    (z : relativeSingularCocycles R R X 𝒜 n) :
    relMap f X 𝒜 n (Submodule.Quotient.mk z) = Submodule.Quotient.mk (cocycleMap f X 𝒜 n z) :=
  rfl

/-- The action on the singular cohomology of a pair. -/
def coefficientMap (n : ℕ) (P : TopPair.{u}) :
    (cohomology R (ModuleCat.of R R) n).obj (op P) →+
      (cohomology R (ModuleCat.of R R) n).obj (op P) :=
  (pairEquiv R P n).symm.toAddMonoidHom.comp
    ((relMap f P.fst {Set.range P.map} n).comp (pairEquiv R P n).toAddMonoidHom)

/-- The action in terms of relative cochains. -/
theorem pairEquiv_coefficientMap (n : ℕ) (P : TopPair.{u})
    (x : (cohomology R (ModuleCat.of R R) n).obj (op P)) :
    pairEquiv R P n (coefficientMap f n P x) =
      relMap f P.fst {Set.range P.map} n (pairEquiv R P n x) :=
  (pairEquiv R P n).apply_symm_apply _

/-- An idempotent map acts by an idempotent map. -/
theorem coefficientMap_coefficientMap (hf : ∀ r, f (f r) = f r) (n : ℕ) (P : TopPair.{u})
    (x : (cohomology R (ModuleCat.of R R) n).obj (op P)) :
    coefficientMap f n P (coefficientMap f n P x) = coefficientMap f n P x := by
  apply (pairEquiv R P n).injective
  rw [pairEquiv_coefficientMap, pairEquiv_coefficientMap]
  generalize pairEquiv R P n x = y
  induction y using Submodule.Quotient.induction_on with | _ z => ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => hf (z.1 σ)))

/-- The action commutes with induced maps. -/
theorem map_coefficientMap (n : ℕ) {P Q : TopPair.{u}} (g : P ⟶ Q)
    (x : (cohomology R (ModuleCat.of R R) n).obj (op Q)) :
    ((cohomology R (ModuleCat.of R R) n).map g.op).hom (coefficientMap f n Q x) =
      coefficientMap f n P (((cohomology R (ModuleCat.of R R) n).map g.op).hom x) := by
  apply (pairEquiv R P n).injective
  refine (pairEquiv_natural R P Q g n _).trans ?_
  rw [pairEquiv_coefficientMap, pairEquiv_coefficientMap]
  refine Eq.trans ?_ (congrArg _ (pairEquiv_natural R P Q g n x)).symm
  generalize pairEquiv R Q n x = y
  induction y using Submodule.Quotient.induction_on with | _ z => ?_
  rfl

open Connecting in
/-- The action commutes with connecting homomorphisms. -/
theorem δ_coefficientMap (n : ℕ) (P : TopPair.{u})
    (x : (cohomology R (ModuleCat.of R R) n).obj (op (incl.obj P.snd))) :
    ((δ R (ModuleCat.of R R) n).app (op P)).hom (coefficientMap f n (incl.obj P.snd) x) =
      coefficientMap f (n + 1) P (((δ R (ModuleCat.of R R) n).app (op P)).hom x) := by
  have hπ : Function.Surjective ((K R (incl.obj P.snd)).homologyπ n).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨z, rfl⟩ := hπ x
  have hS := pairCoseq_shortExact R (ModuleCat.of R R) P
  have := hS.epi_g
  have hgs : Function.Surjective ((pairCoseq R (ModuleCat.of R R) P).g.f n).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨w, hw⟩ := hgs (((K R (incl.obj P.snd)).iCycles n).hom z)
  have hC : evP R (incl.obj P.snd) n (((K R (incl.obj P.snd)).iCycles n).hom z) =
      LinearMap.funLeft R R ((TopCat.toSSet.map P.map).app (op ⦋n⦌))
        (evP R (incl.obj P.fst) n w) :=
    (congrArg (evP R (incl.obj P.snd) n) hw).symm.trans (evP_g R P n w)
  obtain ⟨w', hw'⟩ := exists_evP_incl R P.fst n fun σ => f (evP R (incl.obj P.fst) n w σ)
  have hres : evP R (incl.obj P.snd) n (((pairCoseq R (ModuleCat.of R R) P).g.f n).hom w') =
      fun σ => f (evP R (incl.obj P.snd) n (((K R (incl.obj P.snd)).iCycles n).hom z) σ) := by
    rw [evP_g, hw', hC]
    rfl
  have hd : ((K R (incl.obj P.snd)).d n (n + 1)).hom
      (((pairCoseq R (ModuleCat.of R R) P).g.f n).hom w') = 0 := by
    refine (d_eq_zero_iff R (incl.obj P.snd) n _).2 ?_
    rw [hres]
    refine (coboundary_comp f P.snd n _).trans (funext fun σ => ?_)
    exact (congrArg f (congrFun (coboundary_evP_iCycles R (incl.obj P.snd) n z) σ)).trans
      (map_zero f)
  let z' := (K R (incl.obj P.snd)).cyclesMk
    (((pairCoseq R (ModuleCat.of R R) P).g.f n).hom w') (n + 1)
    ((ComplexShape.down ℕ).symm.next_eq' rfl) hd
  have hz' : ((K R (incl.obj P.snd)).iCycles n).hom z' =
      ((pairCoseq R (ModuleCat.of R R) P).g.f n).hom w' :=
    HomologicalComplex.i_cyclesMk (K := K R (incl.obj P.snd)) _ _ _ _
  obtain ⟨v, hv, hδ⟩ := pairEquiv_δ R P n z w hw.symm
  obtain ⟨v', hv', hδ'⟩ := pairEquiv_δ R P n z' w' hz'
  have hx : coefficientMap f n (incl.obj P.snd) (((K R (incl.obj P.snd)).homologyπ n).hom z) =
      (show (cohomology R (ModuleCat.of R R) n).obj (op (incl.obj P.snd)) from
        ((K R (incl.obj P.snd)).homologyπ n).hom z') := by
    apply (pairEquiv R (incl.obj P.snd) n).injective
    refine (pairEquiv_coefficientMap f n _ _).trans ?_
    erw [pairEquiv_π R (incl.obj P.snd) n z ⟨_, evP_iCycles_mem R _ n z⟩ rfl,
      pairEquiv_π R (incl.obj P.snd) n z' ⟨_, evP_iCycles_mem R _ n z'⟩ rfl]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact (hres.symm.trans (congrArg (evP R (incl.obj P.snd) n) hz').symm)
  rw [hx]
  apply (pairEquiv R P (n + 1)).injective
  refine hδ'.trans (Eq.trans ?_ (pairEquiv_coefficientMap f (n + 1) P _).symm)
  refine Eq.trans ?_ (congrArg (relMap f P.fst {Set.range P.map} (n + 1)) hδ).symm
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  rw [hv', hw']
  refine (congrArg (fun c => (-1 : ℤ) ^ n • c) (coboundary_comp f P.fst n _)).trans ?_
  funext σ
  refine Eq.trans ?_ (congrArg f (congrFun hv σ)).symm
  exact (map_zsmul f _ _).symm

/-- If `h` fixes the products of values of `f` and `g`, it fixes the products of classes in the
images of `f` and `g`. -/
theorem coefficientMap_mul (f g h : R →+ R) (H : ∀ r s, h (f r * g s) = f r * g s) {a b c : ℕ}
    (e : (a : ℤ) + b = c) (X : TopCat.{u})
    (x : (cohomology R (ModuleCat.of R R) a).obj (op (incl.obj X)))
    (y : (cohomology R (ModuleCat.of R R) b).obj (op (incl.obj X))) :
    coefficientMap h c (incl.obj X)
        (mulZ R X e (coefficientMap f a (incl.obj X) x) (coefficientMap g b (incl.obj X) y)) =
      mulZ R X e (coefficientMap f a (incl.obj X) x) (coefficientMap g b (incl.obj X) y) := by
  obtain rfl : c = a + b := by exact_mod_cast e.symm
  apply (pairEquiv R (incl.obj X) (a + b)).injective
  refine (pairEquiv_coefficientMap h (a + b) _ _).trans ?_
  have key := pairEquiv_relCupZ R (incl.obj X) a b e (coefficientMap f a (incl.obj X) x)
    (coefficientMap g b (incl.obj X) y)
  refine (congrArg (relMap h _ _ (a + b)) key).trans (Eq.trans ?_ key.symm)
  change relMap h _ _ (a + b) (cupRel R _ _ _ a b (pairEquiv R (incl.obj X) a _)
    (pairEquiv R (incl.obj X) b _)) = cupRel R _ _ _ a b (pairEquiv R (incl.obj X) a _)
    (pairEquiv R (incl.obj X) b _)
  rw [pairEquiv_coefficientMap, pairEquiv_coefficientMap]
  generalize pairEquiv R (incl.obj X) a x = x'
  generalize pairEquiv R (incl.obj X) b y = y'
  induction x' using Submodule.Quotient.induction_on with | _ z => ?_
  induction y' using Submodule.Quotient.induction_on with | _ w => ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => H _ _))

/-- A map that fixes `1` fixes the unit. -/
theorem coefficientMap_one (hf : f 1 = 1) (X : TopCat.{u}) :
    coefficientMap f 0 (incl.obj X) (oneZ R X) = oneZ R X := by
  apply (pairEquiv R (incl.obj X) 0).injective
  refine (pairEquiv_coefficientMap f 0 _ _).trans ?_
  refine (congrArg (relMap f _ _ 0) (absEquiv_oneZ R X)).trans
    (Eq.trans ?_ (absEquiv_oneZ R X).symm)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => hf))

/-- A splitting of the ring of coefficients by weights splits singular cohomology by weights. -/
def RingWeights.toWeights (p : RingWeights R) :
    Weights (ordinaryWithCup R).toMultiplicativeCohomologyTheory where
  part j a P := coefficientMap (p.part j) a P
  part_part j a P x := coefficientMap_coefficientMap (p.part j) (p.part_part j) a P x
  map_part j a _ _ g x := map_coefficientMap (p.part j) a g x
  δ_part j a P x := δ_coefficientMap (p.part j) a P x
  part_mul i j _ _ _ h S x y :=
    coefficientMap_mul (p.part i) (p.part j) (p.part (i + j))
      (fun r s => by rw [p.part_mul, p.part_part]) h S x y
  part_one S := coefficientMap_one (p.part 0) p.part_one S

end ComplementaryLemmas.PeriodicCohomology
