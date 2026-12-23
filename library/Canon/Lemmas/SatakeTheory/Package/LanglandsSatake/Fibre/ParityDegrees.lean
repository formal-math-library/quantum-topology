import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ParityWeights
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Weight.ClauseHolonomic

/-!
# The degrees of the cohomology of an object of one parity

The cohomology of a Satake module in degree `i` is the sum of its weights `l` with `⟨2ρ, l⟩ = i`,
so a module on the Schubert varieties of one parity has cohomology in degrees of that parity, and
every object of the Satake category is the sum of two such objects.

## Main results

* `LanglandsSatake.subsingleton_pointPushforward_of_isParityModule`: at a level.
* `LanglandsSatake.exists_sum_even_degrees`: the splitting by the parity of the degree.
-/

universe u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement

open scoped DirectSum

namespace SatakePackage.LanglandsSatake

section Germs

open StableSystemCat

variable {R : Type*} [CommRing R] {C : ℕ → Type*} [∀ n, Category (C n)] [∀ n, Preadditive (C n)]
  [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type*} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat k} {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)}
  {D : Type*} [Category D] {ι : Type*}

/-- A degree in which the members vanish from a level on has no germs. -/
private theorem part_eq_bot_of_levels {G : D ⥤ StableSystemCat R F} {Φ : D ⥤ ModuleCat k}
    {K : Φ.Grading ι} {L : (descend (R := R) H τ).Grading ι}
    (hΦ : Φ = G ⋙ descend (R := R) H τ) (hK : HEq K (L.precomp G)) {g : ∀ n, (H n).Grading ι}
    (hL : ∀ A i, L.part A i = germsIn H τ A fun n => (g n).part (A.obj n) i) {B : D} {i : ι}
    (h : ∃ m, ∀ n, m ≤ n → (g n).part ((G.obj B).obj n) i = ⊥) : K.part B i = ⊥ := by
  subst hΦ
  cases hK
  refine (hL (G.obj B) i).trans ((Submodule.eq_bot_iff _).2 fun z hz => ?_)
  obtain ⟨m, h⟩ := h
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨l, hl⟩ := mk_mem_germsIn_iff.1 hz
  exact germ_eq_zero_iff.2 ⟨max m l, fun n hn =>
    (Submodule.mem_bot k).1 (h n ((le_max_left _ _).trans hn) ▸ hl n ((le_max_right _ _).trans hn))⟩

/-- A part of a sum of functors vanishes with the functor. -/
private theorem integerSumGrading_part_eq_bot {F : ℤ → D ⥤ ModuleCat k} {A : D} {i : ℤ}
    (h : Subsingleton ((F i).obj A)) : (Functor.integerSumGrading F).part A i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := hx
  exact (congrArg _ (h.elim y 0)).trans (map_zero _)

end Germs

section Splitting

variable {R : Type*} [CommRing R] {D : Type*} [Category D] {X : Type*} [AddCommGroup X] {x : X}
  {H : ℤ → D ⥤ ModuleCat R} {W V : (X →+ ℤ) → D ⥤ ModuleCat R} {A : D}

/-- A sum of spaces that vanish vanishes. -/
private theorem subsingleton_of_splitting {p q : Prop} {T : ∀ l, W l ⟶ V l}
    {r : ∀ l : X →+ ℤ, H (l x) ⟶ V l}
    (h : p ∧ q ∧ ∃ f : ∀ e : ℤ, (H e).obj A ≃ₗ[R] ⨁ l : {l : X →+ ℤ // l x = e}, (W l.1).obj A,
      ∀ (l : X →+ ℤ) (a : (H (l x)).obj A),
        ((T l).app A).hom (f (l x) a ⟨l, rfl⟩) = ((r l).app A).hom a) {i : ℤ}
    (hW : ∀ l : X →+ ℤ, l x = i → Subsingleton ((W l).obj A)) : Subsingleton ((H i).obj A) := by
  obtain ⟨-, -, f, -⟩ := h
  have : ∀ l : {l : X →+ ℤ // l x = i}, Subsingleton ((W l.1).obj A) := fun l => hW l.1 l.2
  exact (f i).injective.subsingleton

end Splitting

open MatrixRealisation

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- A Satake module on the Schubert varieties of one parity has no cohomology in degrees of the
other. -/
theorem subsingleton_pointPushforward_of_isParityModule {N : ℕ} {e : ZMod 2}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule P N M) (he : IsParityModule P ρ N e M) {i : ℤ}
    (hi : (i : ZMod 2) ≠ e) :
    Subsingleton ((pointPushforward (ρ.latticeAmbient N k) i).obj M) :=
  subsingleton_of_splitting (weightClauses hG ρ P N hM) fun l hl =>
    subsingleton_weightFunctor_of_isParityModule hG P ρ he (by rwa [hl])

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The members of an object of one parity have cohomology in degrees of that parity. -/
private theorem exists_forall_part_eq_bot {e : ZMod 2} {A : ρ.SatakeCategory P}
    (hA : IsParitySystem P ρ e A) {i : ℤ} (hi : (i : ZMod 2) ≠ e) :
    ∃ m, ∀ n, m ≤ n → (totalPointPushforwardGrading (ρ.latticeAmbient n k)).part
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) i = ⊥ := by
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨b, hb⟩ := hA
  exact ⟨a + b, fun n hn => integerSumGrading_part_eq_bot
    (subsingleton_pointPushforward_of_isParityModule hG P ρ (ha n (by omega))
      (hb n (by omega)) hi)⟩

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- The degrees of the cohomology of an object of one parity have that parity. -/
theorem cohomologyGrading_eq_bot_of_isParitySystem {e : ZMod 2} {A : ρ.SatakeCategory P}
    (hA : IsParitySystem P ρ e A) {i : ℤ} (hi : (i : ZMod 2) ≠ e) :
    (ρ.cohomologyGrading P γ).part A i = ⊥ :=
  part_eq_bot_of_levels (L := ρ.systemGrading γ) (G := (ρ.IsSatakeSystem P).ι) (by exact rfl)
    (by exact HEq.rfl) (fun _ _ => rfl)
    (exists_forall_part_eq_bot hG P ρ hA hi)

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- **Every object is the sum of objects with degrees of one parity each.** -/
theorem exists_sum_even_degrees (A : ρ.SatakeCategory P) :
    ∃ (n : ℕ) (A' : Fin n → ρ.SatakeCategory P) (r : Fin n → ℤ) (ι : ∀ p, A' p ⟶ A)
      (π : ∀ p, A ⟶ A' p), ∑ p, π p ≫ ι p = 𝟙 A ∧
        ∀ p i, (ρ.cohomologyGrading P γ).part (A' p) i ≠ ⊥ → Even (i - r p) := by
  obtain ⟨Y, i, r, -, hsum, hY⟩ := exists_parity_splitting P ρ hG A
  refine ⟨2, Y, fun e => ((ZMod.val (n := 2) e : ℕ) : ℤ), i, r, hsum, fun e j hj => ?_⟩
  by_contra hodd
  refine hj (cohomologyGrading_eq_bot_of_isParitySystem hG P ρ γ (hY e) fun h => hodd ?_)
  refine even_iff_two_dvd.2 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ j 2).1 ?_)
  rw [Int.cast_natCast, h]
  exact ZMod.natCast_zmod_val (n := 2) e

end SatakePackage.LanglandsSatake

end
