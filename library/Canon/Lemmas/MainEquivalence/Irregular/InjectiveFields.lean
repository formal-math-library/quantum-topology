/-
Modules on a space with an action on which all lowering fields are injective.
-/
import Canon.Lemmas.MainEquivalence.Irregular.ActionPullback
import Canon.Lemmas.MainEquivalence.Irregular.BorelAction
import Canon.Lemmas.MainEquivalence.Irregular.CovectorFields
import Canon.Lemmas.MainEquivalence.Irregular.CyclicTranslation
import Canon.Lemmas.MainEquivalence.Irregular.ProductOperators

/-!
# Lowering fields that are not injective

A reductive group acts on a smooth affine variety. Let a module over the differential operators be
integrable and irregular, and not zero. Then the field of some lowering vector is not injective.

Indeed a weight vector generates a module of translations in the inverse image along the action.

## Main results

* `RightComodule.IsAlgebraCoaction.eq_zero_of_toOperator_smul_eq_zero`: injective fields.
* `HopfAlgebra.TriangularFrame.subsingleton_of_injective`: the statement.
-/

noncomputable section

universe u

open scoped TensorProduct
open CategoryTheory RootPairing DerivedGeometry DerivedGeometry.SmoothCrystals
open HopfAlgebra HopfAlgebra.PointDerivation

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

/-- A field that extends one of the source acts as a derivation on an inverse image. -/
theorem toOperator_smul_tmul {k R S : Type u} [Field k] [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]
    (L : ModuleCat.{u} (differentialOperators k R)) {v : Derivation k S S} {w : Derivation k R R}
    (h : ∀ r, v (algebraMap R S r) = algebraMap R S (w r)) (s : S) (x : L) :
    toTensor L (v.toOperator • (show (inverseImage k R S).obj L from s ⊗ₜ[R] x)) =
      v s ⊗ₜ x + s ⊗ₜ (w.toOperator • x) := by
  have h1 (s : S) (x : L) : (mulOperator s : differentialOperators k S) • inverseImageUnit S L x =
      (show (inverseImage k R S).obj L from s ⊗ₜ[R] x) := by
    refine (inducedAction_mulOperator L (mulOperator_smul L) s ((1 : S) ⊗ₜ[R] x)).trans ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h2 : v.toOperator * mulOperator s = mulOperator (v s) + mulOperator s * v.toOperator := by
    refine Subtype.ext (LinearMap.ext fun t => ?_)
    change v (s * t) = v s * t + s * v t
    rw [v.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm t]
  rw [← h1, smul_smul, h2, add_smul, mul_smul, smul_inverseImageUnit L (P := v.toOperator)
    (Q := w.toOperator) h, h1, h1]
  rfl

end DerivedGeometry.SmoothCrystals

/-- Combinations of fields as operators. -/
theorem DerivedGeometry.sum_mulOperator_toOperator_apply {k B I : Type*} [CommRing k] [CommRing B]
    [Algebra k B] (s : Finset I) (a : I → B) (v : I → Derivation k B B) (b : B) :
    ((∑ j ∈ s, mulOperator (a j) * (v j).toOperator : differentialOperators k B) :
      Module.End k B) b = ∑ j ∈ s, a j * v j b := by
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  rfl

namespace RightComodule.IsAlgebraCoaction

attribute [local instance] functionsModule

variable {k H R B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {P : RightComodule k H R} (hP : P.IsAlgebraCoaction) [CommRing B] [Algebra k B] [Algebra R B]
  [IsScalarTower k R B] [Algebra.Smooth k R] {L : ModuleCat.{u} (differentialOperators k R)}

/-- **Fields of the action that are injective** on a module: right translations on the inverse image
along the action. -/
theorem eq_zero_of_toOperator_smul_eq_zero (g : R) [IsLocalization.Away g B]
    [Algebra R (H ⊗[k] B)] [IsScalarTower k R (H ⊗[k] B)]
    (hB : ∀ r, algebraMap R (H ⊗[k] B) r = hP.chartPull B r) {ξ : PointDerivation k H}
    (hξ : ∀ h, ∃ n, (leftInvariant ξ)^[n] h = 0)
    (hf : ∀ x : L, (hP.field ξ).toOperator • x = 0 → x = 0)
    {y : (inverseImage k R (H ⊗[k] B)).obj L}
    (hy : ((leftInvariant ξ).onFirstFactor (B := B)).toOperator • y = 0) : y = 0 := by
  let _ : Algebra R (H ⊗[k] R) := hP.pull.toRingHom.toAlgebra
  have : IsScalarTower k R (H ⊗[k] R) := .of_algebraMap_eq fun c => (hP.pull.commutes c).symm
  let _ : Module k L := Module.compHom L (algebraMap k R)
  have : IsScalarTower k R L := ⟨fun c r x => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let D : L →ₗ[k] L :=
    { DistribSMul.toAddMonoidHom L (hP.field ξ).toOperator with
      map_smul' := fun c x => by
        change (hP.field ξ).toOperator • (mulOperator (algebraMap k R c) :
          differentialOperators k R) • x = (mulOperator (algebraMap k R c) :
            differentialOperators k R) • (hP.field ξ).toOperator • x
        rw [(mulOperator (k := k) (A := R)).commutes, smul_smul, ← Algebra.commutes, mul_smul] }
  obtain ⟨e, he⟩ := hP.exists_equiv
  let f : (H ⊗[k] R) ⊗[R] L →+ (H ⊗[k] R) ⊗[R] L :=
    (toTensor L).comp (DistribSMul.toAddMonoidHom ((inverseImage k R (H ⊗[k] R)).obj L)
      ((leftInvariant ξ).onFirstFactor (B := R)).toOperator)
  let f' : (H ⊗[k] B) ⊗[R] L →+ (H ⊗[k] B) ⊗[R] L :=
    (toTensor L).comp (DistribSMul.toAddMonoidHom ((inverseImage k R (H ⊗[k] B)).obj L)
      ((leftInvariant ξ).onFirstFactor (B := B)).toOperator)
  have h1 := ActionPullback.injective_of_map_tmul_away (e := e) he
    (N := (leftInvariant ξ).toLinearMap) hξ (D := D) ((injective_iff_map_eq_zero D).2 hf) (f := f)
    (fun q l => toOperator_smul_tmul L (v := (leftInvariant ξ).onFirstFactor (B := R))
      (fun r => (hP.pull_field ξ r).symm) q l) g hB (f' := f')
    (fun q l => toOperator_smul_tmul L (v := (leftInvariant ξ).onFirstFactor (B := B))
      (fun r => by rw [hB, hB, hP.onFirstFactor_chartPull]) q l)
  exact h1 (hy.trans (map_zero f').symm)

end RightComodule.IsAlgebraCoaction

namespace HopfAlgebra.TriangularFrame

attribute [local instance] functionsModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : D.Base} (F : TriangularFrame φ b)
  [CharZero k] [Module.Free ℤ X]

/-- The simple root vectors of the opposite Borel subgroup act locally nilpotently on functions. -/
theorem exists_iterate_leftInvariant_f_eq_zero (i : b.support) (a : H) :
    ∃ n, (leftInvariant (F.f i))^[n] a = 0 := by
  obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) a
  obtain ⟨n, hn⟩ := (F.weightRep M).opposite.exists_forall_prod_e_eq_zero
  have key (η : M →ₗ[k] k) (v : M) (n : ℕ) : (leftInvariant (F.f i))^[n]
      (FDComod.coeffMap M η v) = FDComod.coeffMap M η (((F.weightRep M).f i ^ n) v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]
      exact leftInvariant_coeffMap M η (F.f i) _
  have h : FDComod.coeffSpan M ≤ LinearMap.ker ((leftInvariant (F.f i)).toLinearMap ^ n) :=
    iSup_le fun η ↦ by
      rintro _ ⟨v, rfl⟩
      have h1 := hn (.replicate n i) (List.length_replicate).ge
      rw [List.map_replicate, List.prod_replicate] at h1
      rw [LinearMap.mem_ker, Module.End.pow_apply]
      exact (key η v n).trans ((congrArg _ (LinearMap.congr_fun h1 v)).trans (map_zero _))
  exact ⟨n, (Module.End.pow_apply _ n a).symm.trans (h hM)⟩

variable {R : Type u} [CommRing R] [Algebra k R] {P : RightComodule k H R}
  (hP : P.IsAlgebraCoaction) {A : Type u} [CommRing A] [Algebra k A] [IsAlgClosed k]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Fintype ι] [D.IsReduced]
  [Algebra.Smooth k R] [IsNoetherianRing A]

section Lifts

variable {L : ModuleCat.{u} (differentialOperators k R)} {β : A →ₐ[k] End L}
  {E C M : Type*} [CommRing C] [Algebra k C] [IsNoetherianRing C] [Ring E] [Algebra k E] {n : ℕ}
  (Φ : DifferentialFrame C E n) (hΦ : ∀ a, Φ.coeff (algebraMap k C a) = algebraMap k E a)
  [AddCommGroup M] [Module k M] [Module (H ⊗[k] E) M] [IsScalarTower k (H ⊗[k] E) M]

include Φ hΦ

/-- **A weight vector vanishes** in a module over operators on a product with the group to which the
fields lift, if the fields of the `F.f i` are injective there. -/
theorem eq_zero_of_lifts (hβ : F.IsIrregular hP β) {t : PointDerivation k H →ₗ[k] Module.End k M}
    (hbr : ∀ ξ ζ m, t ⁅ξ, ζ⁆ m = t ξ (t ζ m) - t ζ (t ξ m))
    (hsmul : ∀ ξ (h : H) (d : E) m, t ξ ((h ⊗ₜ[k] d) • m) =
      (leftInvariant ξ h ⊗ₜ[k] d) • m + (h ⊗ₜ[k] d) • t ξ m)
    (hf : ∀ i, Function.Injective (t (F.f i))) {u : L →+ M}
    (ht : ∀ ξ y, t ξ (u y) = u ((hP.field ξ).toOperator • y))
    (hu : ∀ (c : k) y, c • u y = u (algebraMap k (differentialOperators k R) c • y))
    {j : R →+* H ⊗[k] C} (hj : ∀ r y, (Φ.withCoefficients hΦ H).coeff (j r) • u y = u (r • y))
    (hA : ∀ a, ∃ f, ∀ y, (Φ.withCoefficients hΦ H).coeff f • u y = u ((β a).hom y))
    (hlift : ∀ D : Derivation k R R, ∃ p : MvPolynomial (Fin n) (H ⊗[k] C), p.IsHomogeneous 1 ∧
      ∀ y, (Φ.withCoefficients hΦ H).nf p • u y = u (D.toOperator • y))
    {x : L} {χ : X} (hχ : ∀ l : X →+ k, (hP.field (torusLie φ l)).toOperator • x =
      algebraMap k (differentialOperators k R) (l χ) • x)
    (hn : ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length →
      (w.map fun i => (hP.field (F.e i)).toOperator).prod • x = 0) : u x = 0 := by
  choose σ hσ hs using hlift
  have : IsNoetherianRing (H ⊗[k] C) := Algebra.FiniteType.isNoetherianRing_tensorProduct k H _
  refine F.eq_zero_of_relations Φ hΦ t hbr hsmul hf (χ := χ)
    (fun ξ => ⟨_, (ht ξ x).trans (hs (hP.field ξ) x).symm⟩)
    (fun l => (ht _ x).trans ((congrArg u (hχ l)).trans (hu _ x).symm)) ?_
    (s := fun i => σ (hP.field (F.f i))) (fun i => hσ _)
    (fun i => (ht _ x).trans (hs (hP.field (F.f i)) x).symm) fun θ hθ => ?_
  · obtain ⟨N, hN⟩ := hn
    refine ⟨N, fun w hw => Eq.trans ?_ ((congrArg u (hN w hw)).trans (map_zero u))⟩
    clear hw
    induction w with
    | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil, one_smul]; rfl
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, ih,
        ht, mul_smul]
  · have h1 := prod_mem_of_mem_characteristicPrimes β hj hA
      (fun D => ⟨_, (Φ.withCoefficients hΦ H).nf_mem_orderLT
        (DifferentialFrame.isHomogeneous_mem_polyLT (hσ D)), hs D⟩)
      (σ := fun i => σ (hP.field (F.f i))) (fun i => hσ _) (fun i => hs _) Finset.univ.toList
      (fun g B _ _ _ _ _ n c v K _ q η hv hq => by
        rw [Finset.prod_map_toList]
        exact hβ g B n c _ v K q η (fun a => rfl) hv hq) hθ
    rwa [Finset.prod_map_toList] at h1

end Lifts

section Chart

variable {L : ModuleCat.{u} (differentialOperators k R)} {β : A →ₐ[k] End L} {B C E : Type u}
  [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B] {n : ℕ}
  {c : CoordinateSystem k B (Fin n)} [CommRing C] [Algebra k C] [IsNoetherianRing C] [Ring E]
  [Algebra k E] {Φ : DifferentialFrame C E n} {f : E →ₐ[k] A ⊗[k] differentialOperators k B}
  {i : B →ₐ[k] C} [Algebra R (H ⊗[k] B)] [IsScalarTower k R (H ⊗[k] B)]

/-- **A weight vector vanishes** in the inverse image along the action on an open set, if the fields
of the `F.f i` are injective. -/
theorem inverseImageUnit_eq_zero (g : R) [IsLocalization.Away g B]
    (hΦ : ∀ a, Φ.coeff (algebraMap k C a) = algebraMap k E a)
    (hi : ∀ b, f (Φ.coeff (i b)) = 1 ⊗ₜ mulOperator b)
    (hc : ∀ j, f (Φ.op j) = 1 ⊗ₜ (c.deriv j).toOperator) (hA : ∀ a, ∃ z, f (Φ.coeff z) = a ⊗ₜ 1)
    (hB : ∀ r, algebraMap R (H ⊗[k] B) r = hP.chartPull B r) (hβ : F.IsIrregular hP β)
    (hf : ∀ i, ∀ x : L, (hP.field (F.f i)).toOperator • x = 0 → x = 0) {x : L} {χ : X}
    (hχ : ∀ l : X →+ k, (hP.field (torusLie φ l)).toOperator • x =
      algebraMap k (differentialOperators k R) (l χ) • x)
    (hn : ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length →
      (w.map fun i => (hP.field (F.e i)).toOperator).prod • x = 0) :
    inverseImageUnit (H ⊗[k] B) L x = 0 := by
  let M := (inverseImage k R (H ⊗[k] B)).obj L
  let u : L →+ M := inverseImageUnit (H ⊗[k] B) L
  let β' : A →ₐ[k] End M := ((inverseImage k R (H ⊗[k] B)).mapEndAlgHom L).comp β
  let _ : Module (H ⊗[k] E) M := productModule f β'
  let _ : Module k M := Module.compHom M (algebraMap k (differentialOperators k (H ⊗[k] B)))
  have : IsScalarTower k (H ⊗[k] E) M := ⟨fun a y m =>
    (congrArg (· • m) (Algebra.smul_def a y)).trans ((mul_smul _ y m).trans
      (smul_productModule (((productOperator H f).commutes a).trans
        (Algebra.TensorProduct.algebraMap_apply' a)) _))⟩
  have : IsScalarTower k (differentialOperators k (H ⊗[k] B)) M := ⟨fun a y m =>
    (congrArg (· • m) (Algebra.smul_def a y)).trans (mul_smul _ y m)⟩
  have : SMulCommClass (differentialOperators k (H ⊗[k] B)) k M := IsScalarTower.to_smulCommClass'
  let t : PointDerivation k H →ₗ[k] Module.End k M :=
    (Algebra.lsmul k k M).toLinearMap ∘ₗ translationOperator B
  have hbr (ξ ζ : PointDerivation k H) (m : M) : t ⁅ξ, ζ⁆ m = t ξ (t ζ m) - t ζ (t ξ m) := by
    have h := sub_smul (translationOperator B ξ * translationOperator B ζ)
      (translationOperator B ζ * translationOperator B ξ) m
    exact (congrArg (· • m) (translationOperator_lie B ξ ζ)).trans (h.trans
      (congrArg₂ (· - ·) (mul_smul _ _ m) (mul_smul _ _ m)))
  refine F.eq_zero_of_lifts hP Φ hΦ hβ (t := t) hbr
    (fun ξ => toOperator_smul_productModule (leftInvariant ξ))
    (fun i => (injective_iff_map_eq_zero _).2 fun m hm =>
      hP.eq_zero_of_toOperator_smul_eq_zero g hB (F.exists_iterate_leftInvariant_f_eq_zero i) (hf i)
        hm) (u := u)
    (fun ξ y => smul_inverseImageUnit L (P := translationOperator B ξ)
      (Q := (hP.field ξ).toOperator) (fun r => by
        rw [hB, hB]
        exact hP.onFirstFactor_chartPull B ξ r) y)
    (fun a y => smul_inverseImageUnit L (P := algebraMap k (differentialOperators k (H ⊗[k] B)) a)
      (Q := algebraMap k (differentialOperators k R) a)
      (fun r => (map_smul (IsScalarTower.toAlgHom k R (H ⊗[k] B)) a r).symm) y)
    (j := (Algebra.TensorProduct.map (AlgHom.id k H) i).toRingHom.comp (algebraMap R (H ⊗[k] B)))
    (fun r y => (smul_productModule (productOperator_coeff H hΦ hi (algebraMap R _ r)) (u y)).trans
      (smul_inverseImageUnit L (Q := mulOperator r)
        (fun r' => (map_mul (algebraMap R (H ⊗[k] B)) r r').symm) y))
    (fun a => ?_) (fun D => ?_) hχ hn
  · obtain ⟨z, hz⟩ := hA a
    refine ⟨1 ⊗ₜ z, fun y => tmul_smul_productModule (a := a) (P := 1) ?_ (u y) |>.trans ?_⟩
    · refine (productOperator_tmul hz 1).trans (congrArg (a ⊗ₜ[k] ·) ?_)
      exact map_one (firstLinearOperator k H B)
    · rw [one_smul]
      rfl
  · obtain ⟨s, hs⟩ := hP.exists_sum_chartPull g c D
    obtain ⟨p, hp, h⟩ := exists_productOperator_nf_eq H hΦ hi hc s
    exact ⟨p, hp, fun y => (smul_productModule h (u y)).trans (smul_inverseImageUnit L
      (Q := D.toOperator) (fun r => by
        rw [hB, hB]
        exact (sum_mulOperator_toOperator_apply _ s _ _).trans (hs r)) y)⟩

end Chart

/-- **A weight vector vanishes** on an open set with coordinates, if the fields of the `F.f i` are
injective. -/
theorem exists_pow_smul_eq_zero {L : ModuleCat.{u} (differentialOperators k R)}
    {β : A →ₐ[k] End L} (hβ : F.IsIrregular hP β)
    (hf : ∀ i, ∀ x : L, (hP.field (F.f i)).toOperator • x = 0 → x = 0) {x : L} {χ : X}
    (hχ : ∀ l : X →+ k, (hP.field (torusLie φ l)).toOperator • x =
      algebraMap k (differentialOperators k R) (l χ) • x)
    (hn : ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length →
      (w.map fun i => (hP.field (F.e i)).toOperator).prod • x = 0)
    (g : R) {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [IsLocalization.Away g B] {n : ℕ} (c : CoordinateSystem k B (Fin n)) :
    ∃ e : ℕ, (g ^ e) • x = 0 := by
  let _ : Algebra R (H ⊗[k] B) := (hP.chartPull B).toRingHom.toAlgebra
  have : IsScalarTower k R (H ⊗[k] B) :=
    .of_algebraMap_eq fun a => ((hP.chartPull B).commutes a).symm
  have : Algebra.FiniteType R B := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) _
  have : Algebra.FiniteType k B := .trans (S := R) inferInstance inferInstance
  have : IsNoetherianRing (A ⊗[k] B) := Algebra.FiniteType.isNoetherianRing A _
  have h0 := F.inverseImageUnit_eq_zero hP g (c := c)
    (Φ := c.differentialFrame.withCoefficients (mulOperator (k := k)).commutes A)
    (f := AlgHom.id k _) (i := Algebra.TensorProduct.includeRight)
    (fun _ => congrArg (_ ⊗ₜ ·) (map_one mulOperator)) (fun b => rfl) (fun j => rfl)
    (fun a => ⟨a ⊗ₜ 1, congrArg (a ⊗ₜ[k] ·) (map_one mulOperator)⟩) (fun r => rfl) hβ hf hχ hn
  let ε : H ⊗[k] B →ₗ[R] B :=
    { ((Algebra.TensorProduct.lid k B).toAlgHom.comp (Algebra.TensorProduct.map
        (Bialgebra.counitAlgHom k H) (AlgHom.id k B))).toLinearMap with
      map_smul' := fun r z => by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact (map_mul ((Algebra.TensorProduct.lid k B).toAlgHom.comp (Algebra.TensorProduct.map
          (Bialgebra.counitAlgHom k H) (AlgHom.id k B))) _ _).trans
            (congrArg (· * _) (hP.counit_chartPull B r)) }
  have h1 : TensorProduct.mk R B L 1 x = 0 := by
    refine Eq.trans ?_ ((congrArg (ε.rTensor L) h0).trans (map_zero _))
    exact congrArg (· ⊗ₜ[R] x) (map_one ((Algebra.TensorProduct.lid k B).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k B)))).symm
  obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
    (TensorProduct.mk R B L 1)).1 h1
  exact ⟨e, he⟩

include F in
/-- **A module that is not zero has an `F.f i` that is not injective**, if the Borel subgroup of the
`F.e i` acts on it and the product of the fields of the `F.f i` vanishes on its covectors. -/
theorem subsingleton_of_injective {L : ModuleCat.{u} (differentialOperators k R)}
    {β : A →ₐ[k] End L} (hL : F.IsIntegrable hP L) (hβ : F.IsIrregular hP β)
    (hf : ∀ i, ∀ x : L, (hP.field (F.f i)).toOperator • x = 0 → x = 0) : Subsingleton L := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction hL.weight x using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨χ, hχ⟩ := hx
    by_contra hx
    obtain ⟨q, hq, hI⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R L x)
      fun h => hx ((Ideal.torsionOf_eq_top_iff R x).1 h)
    obtain ⟨g, hg, hc⟩ := exists_coordinateSystem_away (k := k) q
    obtain ⟨n, ⟨c⟩⟩ := hc (Localization.Away g)
    obtain ⟨e, he⟩ := F.exists_pow_smul_eq_zero hP hβ hf hχ (hL.nilpotent x) g c
    exact hg (hq.isPrime.mem_of_pow_mem e (hI he))
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | neg x _ hx => rw [hx, neg_zero]

end HopfAlgebra.TriangularFrame
