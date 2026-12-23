import Canon.Lemmas.LanglandsTheory.Tori.PositionUnique
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterTorsor
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterValue
import Canon.Lemmas.SatakeTheory.Tori.Modification.DiscEquation
import Canon.Lemmas.SatakeTheory.Tori.Modification.TorsorOrder

/-!
# The order of a modification of bundles along a character

Two bundles on a curve with one restriction off a rational point have sections on the disc around
the point, which off the point differ by a point of the group.  The value of a character there is a
unit on the disc times a power of a coordinate, and the exponent is the difference of the degrees of
the lines along the character.

## Main results

* `SatakeTheory.Tori.degree_eq_add_of_disc`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open AlgebraicGeometry.Scheme.Modules (idealFun)
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- Powers of two generators of an ideal that differ by a unit on the disc have one exponent. -/
theorem eq_add_of_mul_pow_eq {R S K : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    [CommRing K] [Algebra R S] [Algebra S K] (π : S →ₐ[R] R) {ϖ ϖ' : S}
    (hπ : π ϖ = 0) (hreg : IsRightRegular ϖ) (hinj : Function.Injective (algebraMap S K))
    (hspan : Ideal.span {ϖ} = Ideal.span {ϖ'}) {v : Kˣ} (hv : v.val = algebraMap S K ϖ')
    (hu : IsUnit (algebraMap S K ϖ)) {a c : ℕ} {n : ℤ} (α β w : Sˣ)
    (h : algebraMap S K (ϖ ^ a * α) = algebraMap S K (ϖ ^ c * β) *
      (algebraMap S K w * (v ^ n : Kˣ))) : (a : ℤ) = c + n := by
  obtain ⟨v₁, hv₁⟩ := hu
  let f := Units.map (algebraMap S K : S →* K)
  have key : v₁ ^ a * f α = v₁ ^ c * f β * (f w * v ^ n) := Units.ext (by
    simpa [f, hv₁] using h)
  have key' : f (β * w) * v ^ n = f α * v₁ ^ ((a : ℤ) - c) := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← div_eq_mul_inv, ← mul_div_assoc,
      eq_div_iff_mul_eq'', mul_comm (f α), key, map_mul]
    simp only [mul_assoc]
  have h1 := eq_of_factorisations π hπ hreg hinj hspan hv₁ hv
    (l := AddMonoidHom.mulLeft ((a : ℤ) - c)) (l' := AddMonoidHom.mulLeft n)
    (zpowersHom Sˣ α) (zpowersHom Sˣ (β * w)) 1 fun m => by
      have := congrArg (· ^ m) key'
      simpa [mul_zpow, zpow_mul, f] using this
  have := DFunLike.congr_fun h1 1
  rw [AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulLeft, mul_one, mul_one] at this
  omega

section Character

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (χ : AddMonoidAlgebra k ℤ →ₐc[k] H)

/-- The map of a torsor to that along a character. -/
abbrev toCharacterTorsor {Y : Over (Spec (CommRingCat.of k))} (P : SchemeTorsor (hopfGroup k H) Y) :
    P.tot ⟶ (characterTorsor χ P).tot :=
  haveI : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  haveI := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec χ
  toInducedAlong (algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) P

/-- A translated point goes to one translated by the value of the character. -/
theorem lift_act_toCharacterTorsor {Y Z : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor (hopfGroup k H) Y) (p : Z ⟶ P.tot) (g : Z ⟶ hopfGroup k H) :
    lift (p ≫ toCharacterTorsor χ P)
        (g ≫ algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) ≫ (characterTorsor χ P).act =
      (lift p g ≫ P.act) ≫ toCharacterTorsor χ P := by
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec χ
  rw [Category.assoc, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

end Character

section Disc

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) {R : CommAlgCat.{u} k} [IsReduced (testScheme R).left]
  [Subsingleton (testScheme R).left] {D : PuncturedDiscData X} [Nontrivial D.algebra]
  (hD : D.punctured = ∅) {i : D ⟶ punctureAll D} (hi : i.map = 𝟙 _) {φ : R ⟶ D.algebra}
  {z : testScheme R ⟶ X} (hz : D.points = {testHom φ ≫ z})
  {U : Over (Spec (CommRingCat.of k))} {j : U ⟶ X ⊗ testScheme R} [IsOpenImmersion j.left]
  (hj : Set.range j.left.base = (Set.range (lift z (𝟙 (testScheme R))).left.base)ᶜ)
  {P Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)} {N : SchemeTorsor (hopfGroup k H) U}
  (m : MapOver j N P) (m' : MapOver j N Q) {d d' : ℤ}
  (dP : HasFibreDegree (characterTorsor χ P).characterLine d)
  (dQ : HasFibreDegree (characterTorsor χ Q).characterLine d')
  {f : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme R} (hf : IsDiscToCurve D φ f)
  {p : testScheme (functionsFunctor.obj D) ⟶ P.tot} (hp : p ≫ P.proj = f)
  {q : testScheme (functionsFunctor.obj D) ⟶ Q.tot} (hq : q ≫ Q.proj = f)
  {n : testScheme (functionsFunctor.obj (punctureAll D)) ⟶ N.tot}
  (hn : n ≫ m.hom = testHom (functionsFunctor.map i) ≫ p)
  {g : testScheme (functionsFunctor.obj (punctureAll D)) ⟶ hopfGroup k H}
  (hg : (lift n g ≫ N.act) ≫ m'.hom = testHom (functionsFunctor.map i) ≫ q)
  {ϖ : (functionsFunctor.obj D : Type u)} (hϖ : graphsFunctionsIdeal D = Ideal.span {ϖ})
  {v : (functionsFunctor.obj (punctureAll D) : Type u)ˣ}
  (hv : v.val = (functionsFunctor.map i).hom ϖ) (w : (functionsFunctor.obj D : Type u)ˣ) {l : ℤ}
  (hl : characterAt χ g =
    (functionsFunctor.map i).hom w * (v ^ l : (functionsFunctor.obj (punctureAll D) : Type u)ˣ))

include hD hi hz hj m m' dP dQ hf hp hq hn hg hϖ hv hl

/-- **The order of a modification along a character is the difference of the degrees.** -/
theorem degree_eq_add_of_disc : d = d' + l := by
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec χ
  let π := algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)
  have : Nontrivial R := φ.hom.toRingHom.domain_nontrivial
  obtain ⟨t⟩ : Nonempty (testScheme R).left := inferInstanceAs (Nonempty (PrimeSpectrum R))
  obtain ⟨V, hV, r, α, β, a, c, hr, hα, hβ, hd, h⟩ := exists_coordinate_eq_pow z hj
    (inducedMapOver π m) (inducedMapOver π m') dP dQ (p := p ≫ toCharacterTorsor χ P)
    (q := q ≫ toCharacterTorsor χ Q) (f := f)
    (by rw [Category.assoc, toInducedAlong_proj, hp])
    (by rw [Category.assoc, toInducedAlong_proj, hq]) (testHom (functionsFunctor.map i))
    (n := n ≫ toCharacterTorsor χ N) (g := g ≫ π)
    (by rw [Category.assoc, toInducedAlong_inducedMapOver, ← Category.assoc, hn, Category.assoc])
    (by rw [lift_act_toCharacterTorsor, Category.assoc, toInducedAlong_inducedMapOver,
      ← Category.assoc, hg, Category.assoc])
    t fun V hV => top_le_preimage_disc hz hf fun t' => Subsingleton.elim t t' ▸ hV
  obtain ⟨x, hx⟩ := (testFunctions (functionsFunctor.obj D)).surjective
    (f.left.appLE V.1 ⊤ hV (idealFun _ r))
  obtain ⟨α, rfl⟩ := (testFunctions (functionsFunctor.obj D)).surjective α
  obtain ⟨β, rfl⟩ := (testFunctions (functionsFunctor.obj D)).surjective β
  rw [← hx, ← map_pow, ← map_mul, ← map_pow, ← map_mul, testFunctions_map, testFunctions_map,
    coordinate_comp_character, hl, ← map_mul] at h
  have hI : graphsFunctionsIdeal D = Ideal.span {x} := by
    have hb : Function.Bijective (DiscSections.globalHom D) := (testFunctions _).bijective
    have h := (map_graphsFunctionsIdeal_eq_span hz hf hV hr).trans
      (congrArg (fun y => Ideal.span {y}) hx.symm)
    replace h := congrArg (Ideal.comap (DiscSections.globalHom D))
      (h.trans ((Ideal.map_span (DiscSections.globalHom D) {x}).trans
        (congrArg Ideal.span Set.image_singleton)).symm)
    rwa [Ideal.comap_map_of_bijective _ hb, Ideal.comap_map_of_bijective _ hb] at h
  have hone : D.points.card = 1 := by rw [hz, Finset.card_singleton]
  obtain ⟨ρ, hρ, -⟩ := exists_retraction_disc hD hone
  obtain ⟨hreg, hinj, hu, -⟩ := coordinate_properties (f := i) hD hi hI
  let := (functionsFunctor.map i).hom.toRingHom.toAlgebra
  have key := eq_add_of_mul_pow_eq ρ ((hρ _).2 (hI ▸ Ideal.mem_span_singleton_self _)) hreg hinj
    (hI.symm.trans hϖ) hv hu (a := a) (c := c) (n := l) (isUnit_map_iff _ _ |>.1 hα).unit
    (isUnit_map_iff _ _ |>.1 hβ).unit w ((testFunctions _).injective h)
  omega

end Disc

end SatakeTheory.Tori

end
