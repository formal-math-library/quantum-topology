/-
Closed subschemes affine over the second factor.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CechSubfamily
import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-!
# Closed subschemes affine over the second factor

Over an open `V` of `Y` let functions `g` on `V` cut out of a closed subscheme of `X × V` its parts
over the charts of `X`, and let them generate the unit ideal with functions on `V` that vanish on
the subscheme.  Then the subscheme is affine over `V`, and the Čech complex in the charts of a
coherent sheaf on it has cohomology in degree zero alone.

## Main results

* `KernelCalculus.IsLocalizedModule.of_smul_eq`: elements dividing powers of each other on a module
  invert alike.
* `GradedRingDiagram.isLocalizedModule_cechTrans`: the restrictions to one more chart.
* `GradedRingDiagram.isZero_homology_cech_of_affine`: the vanishing.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace KernelCalculus

/-- If, on a module, each of two elements divides a power of the other, a map inverting one inverts
the other. -/
theorem IsLocalizedModule.of_smul_eq {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] {a b : R} (f : M →ₗ[R] N)
    [IsLocalizedModule (Submonoid.powers a) f] {p q : R} {m k : ℕ}
    (ha : ∀ x : M, (a * p) • x = b ^ m • x) (hb : ∀ x : M, (b * q) • x = a ^ k • x) :
    IsLocalizedModule (Submonoid.powers b) f := by
  have hN : ∀ c c' : R, (∀ x : M, c • x = c' • x) → ∀ y : N, c • y = c' • y := by
    intro c c' h y
    obtain ⟨⟨x, _, r, rfl⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers a) f y
    refine sub_eq_zero.1 (IsLocalizedModule.eq_zero_of_smul_eq_zero (𝒮 := Submonoid.powers a) f
      (show a ^ r ∈ Submonoid.powers a from ⟨r, rfl⟩) ?_)
    rw [smul_sub, smul_comm (a ^ r) c, smul_comm (a ^ r) c', show a ^ r • y = f x from hx,
      ← map_smul, ← map_smul, h, sub_self]
  have hpow (r : ℕ) (x : M) : (a ^ r * p ^ r) • x = b ^ (m * r) • x := by
    induction r generalizing x with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ, Nat.mul_succ, pow_add,
        show a ^ r * a * (p ^ r * p) = (a ^ r * p ^ r) * (a * p) by ring, mul_smul, ha, ih,
        ← mul_smul]
  refine ⟨?_, fun y => ?_, fun {x x'} h => ?_⟩
  · rintro ⟨_, r, rfl⟩
    rw [map_pow]
    refine IsUnit.pow r ?_
    have hu : IsUnit (algebraMap R (Module.End R N) (a ^ k)) :=
      IsLocalizedModule.map_units f (⟨a ^ k, k, rfl⟩ : Submonoid.powers a)
    rw [show algebraMap R (Module.End R N) (a ^ k) = algebraMap R (Module.End R N) (b * q) from
      LinearMap.ext fun y => (hN _ _ hb y).symm, map_mul] at hu
    exact ((Commute.all b q).map (algebraMap R (Module.End R N))).isUnit_mul_iff.1 hu |>.1
  · obtain ⟨⟨x, _, r, rfl⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers a) f y
    refine ⟨⟨p ^ r • x, b ^ (m * r), m * r, rfl⟩, ?_⟩
    rw [map_smul, ← show a ^ r • y = f x from hx, ← mul_smul, mul_comm (p ^ r)]
    exact (hN _ _ (hpow r) y).symm
  · obtain ⟨⟨_, r, rfl⟩, hr⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) (f := f) h
    refine ⟨⟨b ^ (m * r), m * r, rfl⟩, ?_⟩
    show b ^ (m * r) • x = b ^ (m * r) • x'
    rw [← hpow, ← hpow, mul_comm, mul_smul, mul_smul]
    exact congrArg (p ^ r • ·) hr

end KernelCalculus

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- `g` cuts the parts over the chart `k` out of the subscheme of `J` over the intersections
of charts. -/
def CutsChart (J : ∀ U, Ideal ((X.prod Y).ring U)) (V : Q) (g : Y.ring V) (k : ι) : Prop :=
  ∀ (S : Finset ι) (hS : S.Nonempty), ∃ r : X.ring (chartPos S),
    (letI := (X.res (chartPos_mono hS (Finset.subset_insert k S))).toRingHom.toAlgebra;
      IsLocalization.Away r (X.ring (chartPos (insert k S)))) ∧
    (∃ (p : (X.prod Y).ring (chartPos S, V)) (m : ℕ),
      fstRing X Y V (chartPos S) r * p - sndRing X Y V (chartPos S) g ^ m ∈
        J (chartPos S, V)) ∧
    ∃ (q : (X.prod Y).ring (chartPos S, V)) (m : ℕ),
      sndRing X Y V (chartPos S) g * q - fstRing X Y V (chartPos S) r ^ m ∈ J (chartPos S, V)

variable {J : ∀ U, Ideal ((X.prod Y).ring U)} {V : Q}

/-- **Restriction to one more chart inverts the function cutting it out.** -/
theorem isLocalizedModule_cechTrans {g : Y.ring V} {k : ι} (hg : CutsChart J V g k)
    {M : (X.prod Y).Modules} (hM : IsCoherent M)
    (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot M U, b • x = 0) {S : Finset ι} (hS : S.Nonempty) :
    IsLocalizedModule (Submonoid.powers g)
      (cechTrans (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V M
        (Finset.subset_insert k S)).hom := by
  obtain ⟨r, hr, ⟨p, m, hp⟩, ⟨q, m', hq⟩⟩ := hg S hS
  let hle := pair_le chartPos (fun hS h => chartPos_mono hS h) V hS
    (Finset.subset_insert k S)
  have := hM.isLocalizedModule_totRes hle _ (isLocalization_away_fstRing hle r hr)
  have h := IsLocalizedModule.of_smul_eq (b := sndRing X Y V (chartPos S) g)
    (p := p) (m := m) (q := q) (k := m') (totResHom M hle).hom
    (fun x => sub_eq_zero.1 ((sub_smul _ _ _).symm.trans (hkill _ _ hp x)))
    (fun x => sub_eq_zero.1 ((sub_smul _ _ _).symm.trans (hkill _ _ hq x)))
  have hT : (insert k S).Nonempty := Finset.insert_nonempty _ _
  have hres : ∀ (e : ℕ), (X.prod Y).res hle (sndRing X Y V (chartPos S) g ^ e) =
      sndRing X Y V (chartPos (insert k S)) (g ^ e) := fun e => by
    rw [← map_pow (sndRing X Y V (chartPos S))]
    exact res_sndRing_fst V hle _
  refine ⟨?_, fun y => ?_, fun {x x'} hx => ?_⟩
  · rintro ⟨_, e, rfl⟩
    have hu := (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (totResHom M hle).hom
      (⟨_, e, rfl⟩ : Submonoid.powers (sndRing X Y V (chartPos S) g)))
    refine (Module.End.isUnit_iff _).2 ⟨fun a b hab => valueAt_ext fun h' => hu.1 ?_, fun b => ?_⟩
    · show (X.prod Y).res hle (sndRing X Y V (chartPos S) g ^ e) • valueAt a h' =
        (X.prod Y).res hle (sndRing X Y V (chartPos S) g ^ e) • valueAt b h'
      rw [hres]
      exact congrArg (fun z => valueAt z h') hab
    · obtain ⟨a, ha⟩ := hu.2 (valueAt b hT)
      refine ⟨fun _ => a, valueAt_ext fun h' => ?_⟩
      show sndRing X Y V (chartPos (insert k S)) (g ^ e) • (show Tot M (chartPos (insert k S), V)
        from a) = valueAt b h'
      rw [← hres]
      exact ha
  · obtain ⟨⟨z, _, e, rfl⟩, hz⟩ := IsLocalizedModule.surj
      (Submonoid.powers (sndRing X Y V (chartPos S) g)) (totResHom M hle).hom (valueAt y hT)
    refine ⟨⟨fun _ => z, g ^ e, e, rfl⟩, valueAt_ext fun h' => ?_⟩
    refine Eq.trans ?_ (cechTrans_apply chartPos _ V M _ hS h' _).symm
    show sndRing X Y V (chartPos (insert k S)) (g ^ e) • valueAt y h' = _
    rw [← hres]
    exact hz
  · have hx' : (totResHom M hle).hom (valueAt x hS) = (totResHom M hle).hom (valueAt x' hS) :=
      ((cechTrans_apply chartPos _ V M _ hS hT x).symm.trans
        (congrArg (fun z => valueAt z hT) hx)).trans (cechTrans_apply chartPos _ V M _ hS hT x')
    obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (sndRing X Y V (chartPos S) g)) (f := (totResHom M hle).hom) hx'
    refine ⟨⟨g ^ e, e, rfl⟩, valueAt_ext fun h' => ?_⟩
    show sndRing X Y V (chartPos S) (g ^ e) • valueAt x h' =
      sndRing X Y V (chartPos S) (g ^ e) • valueAt x' h'
    rw [map_pow]
    exact he

/-- **A coherent sheaf on a subscheme affine over `V` has Čech cohomology in degree zero alone.** -/
theorem isZero_homology_cech_of_affine (g : ι → Y.ring V) (hg : ∀ k, CutsChart J V (g k) k)
    (I : Ideal (Y.ring V)) (hspan : Ideal.span (Set.range g) ⊔ I = ⊤)
    (hI : ∀ S : Finset ι, S.Nonempty → ∀ b ∈ I,
      sndRing X Y V (chartPos S) b ∈ J (chartPos S, V))
    {M : (X.prod Y).Modules} (hM : IsCoherent M)
    (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot M U, b • x = 0) {n : ℤ} (hn : n ≠ 0) :
    IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology n) := by
  let K := (HomologicalComplex.single (X.prod Y).Modules (ComplexShape.up ℤ) 0).obj M
  let Φ := cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V
  let G := (AlternatingCech.system Φ).obj K
  have hK (p : ℤ) : IsCoherent (K.X p) ∧
      ∀ U, ∀ b ∈ J U, ∀ x : Tot (K.X p) U, b • x = 0 := by
    rcases eq_or_ne p 0 with rfl | hp
    · refine ⟨hM.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm,
        fun U b hb x => ?_⟩
      let e := (totFunctor (X := X.prod Y) U).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M)
      exact e.toLinearEquiv.injective (((e.toLinearEquiv.map_smul b x).trans
        (hkill U b hb _)).trans (map_zero e.toLinearEquiv).symm)
    · have hz : IsZero (K.X p) := HomologicalComplex.isZero_single_obj_X _ _ _ _ hp
      refine ⟨IsCoherent.of_isZero hz, fun U b _ x => ?_⟩
      have : Subsingleton (Tot (K.X p) U) :=
        ModuleCat.subsingleton_of_isZero ((totFunctor (X := X.prod Y) U).map_isZero hz)
      exact Subsingleton.elim (b • x) 0
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun y y' => sub_eq_zero.1 ?_⟩
  refine (Submodule.mem_bot (Y.ring V)).1 (Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥
    (Set.range g ∪ (I : Set (Y.ring V)))
    (by rw [Ideal.span_union, Ideal.span_eq, hspan]) _ fun ⟨c, hc⟩ => ?_)
  rcases hc with ⟨k, rfl⟩ | hc
  · let α := AlternatingCech.toInsertIndex G k
    have hα : ∀ s ∈ AlternatingCech.nonemptyFamily ι, ∀ p,
        IsLocalizedModule (Submonoid.powers (g k)) ((α.app s).f p).hom := fun s hs p =>
      isLocalizedModule_cechTrans (hg k) (hK p).1 (hK p).2 (AlternatingCech.mem_nonemptyFamily.1 hs)
    have hloc := AlternatingCech.isLocalizedModule_homologyMap (Submonoid.powers (g k))
      (AlternatingCech.isUpperFamily_nonemptyFamily ι) α hα n
    have hiso (s : Finset ι) : IsIso (FinsetComplex.trans (AlternatingCech.insertIndex G k)
        (Finset.subset_insert k s)) := by
      have : IsIso ((Monotone.functor (f := fun s : Finset ι ↦ insert k s)
          (fun _ _ h ↦ Finset.insert_subset_insert k h)).map
            (homOfLE (Finset.subset_insert k s) : s ⟶ insert k s)) :=
        ⟨homOfLE (show insert k (insert k s) ⊆ insert k s by simp), rfl, rfl⟩
      exact Functor.map_isIso G _
    have : QuasiIso (AlternatingCech.augmentation (AlternatingCech.insertIndex G k)) :=
      AlternatingCech.quasiIso_augmentation _ k fun s _ ↦ by have := hiso s; infer_instance
    have hz : IsZero (((AlternatingCech.cech ι _).obj
        (AlternatingCech.insertIndex G k)).homology n) := by
      refine IsZero.of_iso ?_
        (isoOfQuasiIsoAt (AlternatingCech.augmentation (AlternatingCech.insertIndex G k)) n).symm
      rw [← HomologicalComplex.exactAt_iff_isZero_homology]
      exact HomologicalComplex.ExactAt.of_isZero
        ((Φ ⋙ (evaluation _ _).obj (insert k ∅)).map_isZero
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn))
    have := ModuleCat.subsingleton_of_isZero hz
    let a := HomologicalComplex.homologyMap ((AlternatingCech.cech ι _).map α) n
    obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers (g k)) (f := a.hom) (Subsingleton.elim (a (y - y')) (a 0))
    exact ⟨e, by simpa [Submonoid.smul_def] using he⟩
  · refine ⟨1, (Submodule.mem_bot _).2 ?_⟩
    rw [pow_one]
    refine ShortComplex.smul_homology_eq_zero _ c
      (fun x => Concrete.limit_ext _ _ _ fun ⟨s⟩ => ?_) _
    refine (map_smul _ c x).trans ((valueAt_ext fun hS => ?_).trans (map_zero _).symm)
    exact (hK _).2 _ _ (hI _ hS c hc) _

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
