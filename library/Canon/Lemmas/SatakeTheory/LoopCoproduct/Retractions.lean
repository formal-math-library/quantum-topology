/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SelfRetraction
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseComposition

/-!
# Cup products on a closed subvariety

Let `i : B ⟶ W` be a closed immersion. Inverse images of one class along two smooth maps out of `W`
that agree on `B` have the same cup products with the classes of a direct image along `i`, when the
maps lift to two smooth retractions of a lift of `i`.

## Main definitions

* `SatakeTheory.pulledFamily`: the inverse image of a family of classes, followed by a class.

## Main results

* `SatakeTheory.IsFamilyCup.of_retractions`: inverse images along two retractions.
* `SatakeTheory.IsFamilyCup.of_lift`: cup products are detected by a lift.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

namespace IsFamilyCup

universe w t v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {O M M' : C} {K : DerivedCategory C} {t : (singleFunctor C 0).obj O ⟶ K} {a : ℕ}
  {y : ShiftedHom ((singleFunctor C 0).obj O) K (a : ℤ)} {z z' : ∀ n, Ext.{w} O M n}

/-- Cup products are natural in the module. -/
theorem post (H : IsFamilyCup t y z z') (g : M ⟶ M') :
    IsFamilyCup t y (gradedPost z g) (gradedPost z' g) := by
  refine ⟨fun n => ?_, fun n hn => by rw [gradedPost, H.2 n hn, Ext.zero_comp]⟩
  have h := (H.1 n).comp (Ext.mk₀ g).hom (l := n) (n := (n + a : ℕ)) (by simp) (by simp)
  rw [gradedPost, gradedPost, Ext.comp_hom, Ext.comp_hom]
  exact h

/-- Cup products commute with the values of a natural endomorphism of the identity. -/
theorem pre_app [EnoughInjectives C] (H : IsFamilyCup t y z z') (θ : 𝟭 C ⟶ 𝟭 C) :
    IsFamilyCup t y (gradedPre (θ.app O) z) (gradedPre (θ.app O) z') := by
  have h : ∀ x : ∀ n, Ext.{w} O M n, gradedPre (θ.app O) x = gradedPost x (θ.app M) :=
    fun x => by simpa only [gradedMap_id] using (gradedMap_naturality θ x).symm
  rw [h, h]
  exact H.post _

end IsFamilyCup

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

section Constant

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {Z : Closeds X.left} {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K} (ht : IsConstantComplex Z t)
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hN : IsHolonomicDModule N)
  (hZ : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn N V)

include ht hN hZ

/-- Extensions from the constant sheaf on a closed subset to a holonomic module on it are determined
by those from the functions. -/
theorem IsConstantComplex.injective_comp (n : ℕ) :
    Function.Injective fun g : ShiftedHom K ((singleFunctor _ 0).obj N) (n : ℤ) => t ≫ g :=
  fun _ _ h => (ht.2 _ (holonomicOn_single hN hZ n) _).unique h rfl

/-- Every family of classes of a holonomic module on a closed subset has a cup product with a class
of the subset. -/
theorem exists_isFamilyCup {a : ℕ}
    (y : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K (a : ℤ))
    (z : ∀ n, Ext (structureModule X) N n) : ∃ z', IsFamilyCup t y z z' := by
  have h : ∀ m, ∃ x : Ext (structureModule X) N m, (m < a → x = 0) ∧ ∀ n (h : n + a = m),
      IsClassCup t y (z n).hom x.hom (by exact_mod_cast h) := fun m => by
    by_cases hm : m < a
    · exact ⟨0, fun _ => rfl, fun n h => by omega⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hm)
      obtain ⟨g, hg, -⟩ := ht.2 _ (holonomicOn_single hN hZ n) (z n).hom
      refine ⟨Ext.homEquiv.symm (y.comp g (Nat.cast_add n a).symm), fun h => (hm h).elim,
        fun n' h' => ?_⟩
      obtain rfl : n' = n := by omega
      exact ⟨g, hg, (Ext.homEquiv.apply_symm_apply _).symm⟩
  choose z' hz' hz using h
  exact ⟨z', fun n => hz _ n rfl, fun n hn => hz' n hn⟩

end Constant

section Pulled

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (f : Y ⟶ X) [Smooth f.left]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} {d : ℕ}
  (ψ : Ext ((modulePullback f).obj M) N d)

/-- The inverse image of a family of classes, followed by a class `ψ`. -/
def pulledFamily (z : ∀ n, Ext (structureModule X) M n) : ∀ n, Ext (structureModule Y) N n :=
  gradedPre (transferPullbackEvalIso f).inv (gradedComp (gradedMap (modulePullback f) z)
    (gradedSingle ψ))

omit [Smooth Y.hom] in
/-- The value in degree `m + d`, where `d` is the degree of `ψ`. -/
theorem pulledFamily_add (z : ∀ n, Ext (structureModule X) M n) (m : ℕ) :
    pulledFamily f ψ z (m + d) = (Ext.mk₀ (transferPullbackEvalIso f).inv).comp
      (((z m).mapExactFunctor (modulePullback f)).comp ψ rfl) (zero_add _) := by
  rw [pulledFamily, gradedPre, gradedComp_gradedSingle]
  rfl

omit [Smooth Y.hom] in
/-- It vanishes below the degree of `ψ`. -/
theorem pulledFamily_of_lt (z : ∀ n, Ext (structureModule X) M n) {n : ℕ} (hn : n < d) :
    pulledFamily f ψ z n = 0 := by
  rw [pulledFamily, gradedPre, gradedComp_gradedSingle_eq_zero _ _ hn, Ext.comp_zero]

variable {f ψ}

omit [Smooth Y.hom] in
/-- It determines the family where this holds in each degree. -/
theorem injective_pulledFamily (h : ∀ m l (hl : m + d = l), Function.Injective
    fun x : Ext (structureModule X) M m => (x.mapExactFunctor (modulePullback f)).comp ψ hl) :
    Function.Injective (pulledFamily f ψ) := fun z z' hz => funext fun m => h m _ rfl (by
  have hm := congrFun hz (m + d)
  rw [pulledFamily_add, pulledFamily_add] at hm
  simpa using congrArg (fun x => (Ext.mk₀ (transferPullbackEvalIso f).hom).comp x (zero_add _)) hm)

omit [Smooth Y.hom] in
/-- All families that vanish below the degree of `ψ` are of this form where this holds in each
degree. -/
theorem exists_pulledFamily_eq (h : ∀ m l (hl : m + d = l), Function.Surjective
    fun x : Ext (structureModule X) M m => (x.mapExactFunctor (modulePullback f)).comp ψ hl)
    {z : ∀ n, Ext (structureModule Y) N n} (hz : ∀ n, n < d → z n = 0) :
    ∃ x, pulledFamily f ψ x = z := by
  choose x hx using fun m => h m (m + d) rfl
    ((Ext.mk₀ (transferPullbackEvalIso f).hom).comp (z (m + d)) (zero_add _))
  refine ⟨x, funext fun n => ?_⟩
  by_cases hn : n < d
  · rw [pulledFamily_of_lt _ _ _ hn, hz n hn]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
    rw [pulledFamily_add]
    exact (congrArg (fun x => (Ext.mk₀ _).comp x _) (hx m)).trans (by simp)

/-- The inverse image of a cup product, followed by `ψ`, is one with the inverse image of the
class. -/
theorem IsPullbackClass.isFamilyCup_pulledFamily [IsAlgClosed k] {a : ℕ} {W : Closeds Y.left}
    {Z : Closeds X.left} {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    {t : (singleFunctor _ 0).obj (structureModule Y) ⟶ K}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K (a : ℤ)}
    {K₁ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {t₁ : (singleFunctor _ 0).obj (structureModule X) ⟶ K₁}
    {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K₁ (a : ℤ)}
    (hy : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t₁ y₁ t y)
    (ht₁ : IsConstantComplex Z t₁) (ht : IsConstantComplex W t) (hY : smoothSeparated k Y)
    (hX : smoothSeparated k X) (hWZ : W ≤ Z.preimage f.left.continuous)
    {z z' : ∀ n, Ext (structureModule X) M n} (hz : IsFamilyCup t₁ y₁ z z')
    (hN : IsHolonomicDModule N)
    (hW : ∀ V : Y.left.Opens, Disjoint (V : Set Y.left) W → IsZeroOn N V)
    (ψ : Ext ((modulePullback f).obj M) N d) :
    IsFamilyCup t y (pulledFamily f ψ z) (pulledFamily f ψ z') :=
  hy.isFamilyCup ht₁ ht hY hX hWZ hz hN hW (gradedSingle ψ)

end Pulled

section Retraction

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {B V : Over (Spec (CommRingCat.of k))} [Smooth B.hom] [Smooth V.hom]
  (s : B ⟶ V) [IsClosedImmersion s.left] (r : V ⟶ B) [Smooth r.left]
  [PreservesFiniteLimits (pushforwardDModule s)] [PreservesFiniteColimits (pushforwardDModule s)]
  {c : ℕ} (hc : ∀ n, dimensionLocus B n ≤ s.left ⁻¹ᵁ dimensionLocus V (n + c))

variable [QuasiCompact B.hom] [QuasiCompact V.hom] (r' : V ⟶ B) [Smooth r'.left]

include hc in
/-- **Two smooth retractions** of one closed immersion move classes into a direct image alike, up to
an endomorphism of the functions, and all such classes come from either. -/
theorem exists_pulledFamily_retractions (h : s ≫ r = 𝟙 B) (h' : s ≫ r' = 𝟙 B) :
    ∃ (σ : ∀ M, Ext ((modulePullback r).obj M) ((pushforwardDModule s).obj M) c)
      (σ' : ∀ M, Ext ((modulePullback r').obj M) ((pushforwardDModule s).obj M) c)
      (a : structureModule B ⟶ structureModule B), ∀ M,
        (∀ x : ∀ n, Ext (structureModule B) M n,
          pulledFamily r (σ M) x = pulledFamily r' (σ' M) (gradedPre a x)) ∧
        Function.Surjective (pulledFamily r (σ M)) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf B)
  obtain ⟨σ, hσ, hσs, hσb⟩ := exists_retractionClass_self s r hc h
  obtain ⟨σ', hσ', hσs', hσb'⟩ := exists_retractionClass_self s r' hc h'
  obtain ⟨a, ha⟩ := exists_endomorphism_comp_eq (modulePullback r) (pushforwardDModule s)
    (modulePullback r') (transferPullbackEvalIso r).inv (transferPullbackEvalIso r').symm σ hσ hσs
    σ' hσ' hσs' (hσb' _ 0 c (zero_add c)).2
  refine ⟨σ, σ', a, fun M => ⟨fun x => funext fun n => ?_, fun z =>
    exists_pulledFamily_eq (fun m l hl => (hσb M m l hl).2)
      fun n hn => ext_pushforward_eq_zero s hc hn (z n)⟩⟩
  by_cases hn : n < c
  · rw [pulledFamily_of_lt _ _ _ hn, pulledFamily_of_lt _ _ _ hn]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
    rw [pulledFamily_add, pulledFamily_add]
    exact ha M m _ rfl (x m)

end Retraction

section Square

variable {k : Type u} [Field k] [CharZero k] {B V W X : Over (Spec (CommRingCat.of k))}
  [Smooth B.hom] [Smooth W.hom] [Smooth X.hom] {π : V ⟶ W} {f : W ⟶ X} {r : V ⟶ B} {w : B ⟶ X}
  [Smooth π.left] [Smooth f.left] [Smooth r.left] [Smooth w.left] {a : ℤ}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf W))}
  {K'' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf V))}
  {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) K a}
  {t' : (singleFunctor _ 0).obj (structureModule W) ⟶ K'}
  {y' : ShiftedHom ((singleFunctor _ 0).obj (structureModule W)) K' a}
  {t'' : (singleFunctor _ 0).obj (structureModule V) ⟶ K''}
  {y'' : ShiftedHom ((singleFunctor _ 0).obj (structureModule V)) K'' a}

omit [CharZero k] [Smooth W.hom] [Smooth X.hom] [Smooth π.left] [Smooth f.left] in
/-- The preimage along a composite. -/
theorem preimage_comp_eq {p : V ⟶ X} (h : π ≫ f = p) (Z : Set X.left) :
    π.left ⁻¹' (f.left ⁻¹' Z) = p.left ⁻¹' Z := by
  subst h
  rfl

omit [CharZero k] [Smooth B.hom] [Smooth W.hom] [Smooth X.hom] [Smooth π.left] [Smooth f.left]
  [Smooth r.left] [Smooth w.left] in
/-- Preimages of closed subsets along the sides of a square. -/
theorem preimage_le_of_square (h : π ≫ f = r ≫ w) {T : Closeds W.left} {Z : Closeds X.left}
    (hT : T ≤ Z.preimage f.left.continuous) : T.preimage π.left.continuous ≤
      (Z.preimage w.left.continuous).preimage r.left.continuous :=
  (Set.preimage_mono (f := π.left) hT).trans_eq (preimage_comp_eq h Z)

/-- Inverse images of classes along the sides of a square of smooth maps. -/
theorem IsPullbackClass.of_square (h : π ≫ f = r ≫ w)
    (hf : IsPullbackClass (modulePullback f) (transferPullbackEvalIso f).inv t y t' y')
    (hπ : IsPullbackClass (modulePullback π) (transferPullbackEvalIso π).inv t' y' t'' y'') :
    IsPullbackClass (modulePullback r) (transferPullbackEvalIso r).inv
      (pullbackClass (modulePullback w) (transferPullbackEvalIso w).inv t)
      (pullbackClass (modulePullback w) (transferPullbackEvalIso w).inv y ≫
        ((modulePullback w).mapDerivedCategory.commShiftIso a).hom.app K) t'' y'' := by
  have hs : Smooth (π ≫ f).left := inferInstanceAs (Smooth (π.left ≫ f.left))
  have hs' : Smooth (r ≫ w).left := inferInstanceAs (Smooth (r.left ≫ w.left))
  have key : ∀ {g : V ⟶ X} (_ : g = r ≫ w) (hg : Smooth g.left),
      IsPullbackClass (modulePullback g) (transferPullbackEvalIso g).inv t y t'' y'' →
        IsPullbackClass (modulePullback (r ≫ w)) (transferPullbackEvalIso (r ≫ w)).inv t y t''
          y'' :=
    fun h _ hc => by subst h; exact hc
  exact (key h hs (hf.comp_modulePullback hπ)).of_modulePullback

end Square

section Closed

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {B V : Over (Spec (CommRingCat.of k))}
  [Smooth B.hom] [Smooth V.hom] (hB : smoothSeparated k B) (hV : smoothSeparated k V)
  {a : ℕ}

include hB hV in
/-- The direct image of a holonomic module along a closed immersion is holonomic. -/
theorem isHolonomicDModule_pushforwardDModule (s : B ⟶ V) [IsClosedImmersion s.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf B)} (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((pushforwardDModule s).obj M) := by
  let g : (⟨B, hB⟩ : SmoothVariety k) ⟶ ⟨V, hV⟩ := ObjectProperty.homMk s
  have : IsClosedImmersion (toSchemeHom g) := ‹IsClosedImmersion s.left›
  exact isHolonomicDModule_pushforward g hM

variable {s : B ⟶ V} [IsClosedImmersion s.left] [PreservesFiniteLimits (pushforwardDModule s)]
  [PreservesFiniteColimits (pushforwardDModule s)] {Z : Closeds B.left} {T : Closeds V.left}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf B))}
  {t : (singleFunctor _ 0).obj (structureModule B) ⟶ K}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule B)) K (a : ℤ)}
  {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf V))}
  {u : (singleFunctor _ 0).obj (structureModule V) ⟶ L}
  {x x' : ShiftedHom ((singleFunctor _ 0).obj (structureModule V)) L (a : ℤ)}
  {M : SheafOfModules.{u} (differentialOperatorSheaf B)}

include hB hV in
/-- **Inverse images along two smooth retractions** of a closed immersion `s` have the same cup
products with the classes of a direct image along `s`. -/
theorem IsFamilyCup.of_retractions {r r' : V ⟶ B} [Smooth r.left] [Smooth r'.left]
    (hr : s ≫ r = 𝟙 B) (hr' : s ≫ r' = 𝟙 B) {c : ℕ}
    (hc : ∀ n, dimensionLocus B n ≤ s.left ⁻¹ᵁ dimensionLocus V (n + c))
    (ht : IsConstantComplex Z t) (hu : IsConstantComplex T u)
    (hx : IsPullbackClass (modulePullback r) (transferPullbackEvalIso r).inv t y u x)
    (hx' : IsPullbackClass (modulePullback r') (transferPullbackEvalIso r').inv t y u x')
    (hT : T ≤ Z.preimage r.left.continuous) (hT' : T ≤ Z.preimage r'.left.continuous)
    (hM : IsHolonomicDModule M)
    (hMT : ∀ U : B.left.Opens, Disjoint (U : Set B.left) (s.left ⁻¹' T) → IsZeroOn M U)
    {z z' : ∀ n, Ext (structureModule V) ((pushforwardDModule s).obj M) n}
    (hz : IsFamilyCup u x z z') : IsFamilyCup u x' z z' := by
  have := hB.2.2
  have := hV.2.2
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf B)
  obtain ⟨σ, σ', a, hσ⟩ := exists_pulledFamily_retractions s r hc r' hr hr'
  obtain ⟨θ, rfl⟩ := exists_natTrans_app_structureModule a
  have hN := isHolonomicDModule_pushforwardDModule hB hV s hM
  have hNT : ∀ U : V.left.Opens, Disjoint (U : Set V.left) T →
      IsZeroOn ((pushforwardDModule s).obj M) U := fun U hU =>
    (isZeroOn_pushforwardDModule_iff s M).2 (hMT _ (hU.preimage s.left))
  have hMZ : ∀ U : B.left.Opens, Disjoint (U : Set B.left) Z → IsZeroOn M U := fun U hU =>
    hMT U (hU.mono_right fun b hb => by
      have h : r.left (s.left b) = b := congrArg (fun g : B ⟶ B => g.left b) hr
      exact h ▸ (show r.left (s.left b) ∈ Z from hT hb))
  obtain ⟨b, rfl⟩ := (hσ M).2 z
  obtain ⟨b', hb⟩ := exists_isFamilyCup ht hM hMZ y b
  have h := hx'.isFamilyCup_pulledFamily ht hu hV hB hT' (hb.pre_app θ) hN hNT (σ' M)
  rw [← (hσ M).1, ← (hσ M).1] at h
  rwa [hz.eq (hx.isFamilyCup_pulledFamily ht hu hV hB hT hb hN hNT (σ M))
    (hu.injective_comp hN hNT)]

variable {W : Over (Spec (CommRingCat.of k))} [Smooth W.hom] (hW : smoothSeparated k W) {i : B ⟶ W}
  [IsClosedImmersion i.left] [PreservesFiniteLimits (pushforwardDModule i)]
  [PreservesFiniteColimits (pushforwardDModule i)] {T' : Closeds W.left}
  {L' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf W))}
  {v : (singleFunctor _ 0).obj (structureModule W) ⟶ L'}
  {p p' : ShiftedHom ((singleFunctor _ 0).obj (structureModule W)) L' (a : ℤ)}

include hB hV hW in
/-- **Cup products with the classes of a direct image are detected by a lift**: let `i` lift to `s`
along a smooth `π`. If the inverse images of two classes along `π` have the same cup products with
the classes of a direct image along `s`, the classes have the same with those of one along `i`. -/
theorem IsFamilyCup.of_lift {π : V ⟶ W} [Smooth π.left] (hs : s ≫ π = i) {d : ℕ}
    (hd : Set.range s.left ⊆ relativeDimensionPart π (d : ℤ)) (hv : IsConstantComplex T' v)
    (hu : IsConstantComplex T u)
    (hx : IsPullbackClass (modulePullback π) (transferPullbackEvalIso π).inv v p u x)
    (hx' : IsPullbackClass (modulePullback π) (transferPullbackEvalIso π).inv v p' u x')
    (hT : T = T'.preimage π.left.continuous) (hM : IsHolonomicDModule M)
    (hMT : ∀ U : B.left.Opens, Disjoint (U : Set B.left) (i.left ⁻¹' T') → IsZeroOn M U)
    (h : ∀ z z' : ∀ n, Ext (structureModule V) ((pushforwardDModule s).obj M) n,
      IsFamilyCup u x z z' → IsFamilyCup u x' z z')
    {z z' : ∀ n, Ext (structureModule W) ((pushforwardDModule i).obj M) n}
    (hz : IsFamilyCup v p z z') : IsFamilyCup v p' z z' := by
  subst hT hs
  obtain ⟨τ, -, -, hτ⟩ := exists_retractionClass_of_part s π (s ≫ π) d rfl
    (isClosed_relativeDimensionPart π d) hd (smoothOfRelativeDimension_relativeDimensionPart π d)
  have hN := isHolonomicDModule_pushforwardDModule hB hW (s ≫ π) hM
  have hNT : ∀ U : W.left.Opens, Disjoint (U : Set W.left) T' →
      IsZeroOn ((pushforwardDModule (s ≫ π)).obj M) U := fun U hU =>
    (isZeroOn_pushforwardDModule_iff (s ≫ π) M).2 (hMT _ (hU.preimage (s ≫ π).left))
  have hN' := isHolonomicDModule_pushforwardDModule hB hV s hM
  have hNT' : ∀ U : V.left.Opens, Disjoint (U : Set V.left) (T'.preimage π.left.continuous) →
      IsZeroOn ((pushforwardDModule s).obj M) U := fun U hU =>
    (isZeroOn_pushforwardDModule_iff s M).2 (hMT _ (hU.preimage s.left))
  obtain ⟨z'', hz''⟩ := exists_isFamilyCup hv hN hNT p' z
  have h₁ := h _ _ (hx.isFamilyCup_pulledFamily hv hu hV hW le_rfl hz hN' hNT' (τ M))
  have h₂ := hx'.isFamilyCup_pulledFamily hv hu hV hW le_rfl hz'' hN' hNT' (τ M)
  rwa [injective_pulledFamily (fun m l hl => (hτ _ M m l hl).1)
    (h₁.eq h₂ (hu.injective_comp hN' hNT'))]

end Closed

end SatakeTheory

end
