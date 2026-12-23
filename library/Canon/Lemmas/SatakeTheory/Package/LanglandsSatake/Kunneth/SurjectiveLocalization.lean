import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamSheaf
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveKernels

/-!
# Divisibility passes to opens cut out by functions commuting with the operators

Let `S` be a sheaf of rings, `M` an `S`-module and let sections `a` of `S` over an open `D` be such
that each is surjective on the common kernel of those before it in the sections of `M` over `D`. Let
`W ≤ D` be covered by opens over which the sections of `M` are those over `D` and over `W` with an
element commuting with the `a` inverted, where the elements come from a commutative ring acting over
`W` in which they generate the unit ideal. Then the same holds over `W`. For a D-module localising
on an affine open functions are such elements.

## Main results

* `LanglandsSatake.IsInvertedOn`
* `LanglandsSatake.surjectiveBelow_of_isInvertedOn`
* `LanglandsSatake.isInvertedOn_functionRingHom`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.SheafRightQuotient

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section

variable {X : TopCat.{u}} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The sections over `V ≤ U` extend to `U` up to powers of `c`, uniquely up to such powers. -/
structure IsInvertedOn (M : SheafOfModules.{u} S) {U V : Opens X} (h : V ≤ U)
    (c : S.obj.obj (op U)) : Prop where
  exists_lift : ∀ s : M.val.obj (op V), ∃ (n : ℕ) (t : M.val.obj (op U)),
    resHom M h t = resRing S h c ^ n • s
  exists_torsion : ∀ t : M.val.obj (op U), resHom M h t = 0 → ∃ n : ℕ, c ^ n • t = 0

variable {M : SheafOfModules.{u} S} {D W : Opens X} (hW : W ≤ D) {d : ℕ}
  {a : Fin d → S.obj.obj (op D)}

/-- **Divisibility over an open covered by localisations.** -/
theorem surjectiveBelow_of_isInvertedOn {B C F : Type*} [CommRing B] [CommRing C] [FunLike F B C]
    [RingHomClass F B C] (φ : C →+* S.obj.obj (op W)) (ψ : F)
    (hφ : ∀ (b : B) (l : Fin d), Commute (φ (ψ b)) (resElts S a hW l)) {ι : Type*}
    (c : ι → S.obj.obj (op D)) (β : ι → B) (hc : ∀ j, resRing S hW (c j) = φ (ψ (β j)))
    {G : ι → Opens X} (hG : ∀ j, G j ≤ W) (hD : ∀ j, IsInvertedOn M ((hG j).trans hW) (c j))
    (hM : ∀ j, IsInvertedOn M (hG j) (φ (ψ (β j)))) (hca : ∀ j l, Commute (c j) (a l))
    (hspan : Ideal.span (Set.range β) = ⊤) (h : SurjectiveBelow a (M.val.obj (op D))) :
    SurjectiveBelow (resElts S a hW) (M.val.obj (op W)) := by
  intro i x hx
  let aW := resElts S a hW
  let I : Ideal B :=
    { carrier := {b | ∃ y : M.val.obj (op W), aW i • y = φ (ψ b) • x ∧ KilledBelow aW i y}
      add_mem' := fun {b b'} ⟨y, hy, hk⟩ ⟨y', hy', hk'⟩ =>
        ⟨y + y', by rw [smul_add, hy, hy', ← add_smul, map_add, map_add], fun l hl => by
          rw [smul_add, hk l hl, hk' l hl, add_zero]⟩
      zero_mem' := ⟨0, by rw [smul_zero, map_zero, map_zero, zero_smul], fun l _ => smul_zero _⟩
      smul_mem' := fun c b ⟨y, hy, hk⟩ => ⟨φ (ψ c) • y, by
          rw [smul_smul, ← (hφ c i).eq, mul_smul, hy, smul_smul, ← map_mul, ← map_mul, smul_eq_mul],
          fun l hl => by rw [smul_smul, ← (hφ c l).eq, mul_smul, hk l hl, smul_zero]⟩ }
  suffices hpow : ∀ j, ∃ N : ℕ, β j ^ N ∈ I by
    have hI : I = ⊤ := by
      rw [← Ideal.radical_eq_top, eq_top_iff, ← hspan, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hpow j
    obtain ⟨y, hy, hk⟩ := (Ideal.eq_top_iff_one I).1 hI
    exact ⟨y, by rw [hy, map_one, map_one, one_smul], hk⟩
  intro j
  have hr : resRing S (hG j) (φ (ψ (β j))) = resRing S ((hG j).trans hW) (c j) := by
    rw [← hc, resRing_resRing]
  -- extend `x` from the small open to `D`, up to a power of the element
  obtain ⟨n, t, ht⟩ := (hD j).exists_lift (resHom M (hG j) x)
  have htor : ∀ l : Fin d, (l : ℕ) < i → ∃ m : ℕ, c j ^ m • a l • t = 0 := fun l hl => by
    refine (hD j).exists_torsion (a l • t) ?_
    refine (resHom_smul M ((hG j).trans hW) (a l) t).trans ?_
    rw [ht, smul_smul, (((hca j l).map (resRing S ((hG j).trans hW))).pow_left n).symm.eq,
      mul_smul]
    refine (congrArg (_ ^ n • ·) ?_).trans (smul_zero _)
    refine (congrArg (· • resHom M (hG j) x) (resRing_resRing S hW (hG j) (a l)).symm).trans ?_
    exact ((resHom_smul M (hG j) (aW l) x).symm.trans (congrArg _ (hx l hl))).trans (map_zero _)
  choose m hm using htor
  let N := ∑ l : {l : Fin d // (l : ℕ) < i}, m l.1 l.2
  obtain ⟨y, hy, hky⟩ := h i (c j ^ N • t) fun l hl => by
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show m l hl ≤ N from
      Finset.single_le_sum (f := fun l : {l : Fin d // (l : ℕ) < i} => m l.1 l.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨l, hl⟩))
    rw [smul_smul, ← ((hca j l).pow_left N).eq, mul_smul, hp, add_comm, pow_add, mul_smul, hm l hl,
      smul_zero]
  -- compare on `W`
  obtain ⟨p, hp⟩ := (hM j).exists_torsion (aW i • resHom M hW y - φ (ψ (β j)) ^ (N + n) • x) (by
    rw [map_sub, sub_eq_zero]
    refine ((congrArg _ (resHom_smul M hW (a i) y).symm).trans (resHom_resHom M _ hW _)).trans ?_
    rw [hy]
    refine (resHom_smul M _ _ t).trans ?_
    rw [ht, smul_smul]
    refine Eq.trans ?_ (resHom_smul M (hG j) _ x).symm
    refine congrArg (· • resHom M (hG j) x) ?_
    refine (congrArg (· * _ ^ n) (map_pow (resRing S _) (c j) N)).trans
      ((pow_add _ N n).symm.trans ?_)
    exact ((map_pow (resRing S (hG j)) (φ (ψ (β j))) _).trans (congrArg (· ^ (N + n)) hr)).symm)
  rw [smul_sub, sub_eq_zero] at hp
  refine ⟨p + (N + n), φ (ψ (β j)) ^ p • resHom M hW y, ?_, fun l hl => ?_⟩
  · rw [smul_smul, ← ((hφ (β j) i).pow_left p).eq, mul_smul, hp, smul_smul, ← pow_add, map_pow,
      map_pow]
  · rw [smul_smul, ← ((hφ (β j) l).pow_left p).eq, mul_smul]
    refine (congrArg (φ (ψ (β j)) ^ p • ·) ?_).trans (smul_zero _)
    exact ((resHom_smul M hW (a l) y).symm.trans (congrArg _ (hky l hl))).trans (map_zero _)

end

/-- The ring homomorphism on sections of a map out of a presheaf of commutative rings. -/
def sectionsRingHom {X : TopCat.{u}} {O : (Opens X)ᵒᵖ ⥤ CommRingCat.{u}}
    {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} (α : O ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⟶ S)
    (U : Opens X) :
    O.obj (op U) →+* S.obj (op U) :=
  (α.app (op U)).hom

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- Functions on an open as sections of the sheaf of differential operators. -/
def functionRingHom (U : X.left.Opens) :=
  sectionsRingHom (O := X.left.presheaf) (structureToDifferentialOperatorSheaf X).hom U

variable {X}

/-- Restriction carries a function to its restriction. -/
theorem resRing_functionRingHom {U V : X.left.Opens} (h : V ≤ U) (f : Γ(X.left, U)) :
    resRing (differentialOperatorSheaf X) h (functionRingHom X U f) =
      functionRingHom X V (restrictSections X h f) :=
  restrictOperators_mulOn h f

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : X.left.Opens}

/-- Functions act on the sections of a D-module as operators. -/
theorem smul_eq_functionRingHom_smul (f : Γ(X.left, U)) (s : M.val.obj (op U)) :
    f • (show Γ((forgetAction X).obj M, U) from s) = functionRingHom X U f • s :=
  rfl

/-- The sections of a module localising on `U` over a basic open are those over `U` with the
function inverted. -/
theorem isInvertedOn_functionRingHom (hM : ((forgetAction X).obj M).IsLocalizingOn U)
    {f : Γ(X.left, U)} {V : X.left.Opens} (h : V = X.left.basicOpen f) (hV : V ≤ U) :
    IsInvertedOn M hV (functionRingHom X U f) := by
  subst h
  refine ⟨fun s => ?_, fun t ht => ?_⟩
  · obtain ⟨n, t, ht⟩ := hM.exists_lift f s
    refine ⟨n, t, ht.trans ((smul_eq_functionRingHom_smul _ s).trans (congrArg (· • s) ?_))⟩
    exact (map_pow _ _ _).trans (congrArg (· ^ n) (resRing_functionRingHom _ f).symm)
  · obtain ⟨n, hn⟩ := hM.exists_torsion f t ht
    exact ⟨n, (congrArg (· • t) (map_pow _ f n).symm).trans hn⟩

end SatakePackage.LanglandsSatake

end
