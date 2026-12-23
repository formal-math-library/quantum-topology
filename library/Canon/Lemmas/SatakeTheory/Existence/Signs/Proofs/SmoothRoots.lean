import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.SatakeTheory.Existence.Signs.RootMaps
import Canon.Lemmas.SatakeTheory.Existence.Spinor.Proofs.SpinorChartsLocally

/-!
# Maps of roots exist smooth locally

Over a map of chains of modifications with one run the generators of two square roots have squares
that differ by a unit.  After an étale extension this unit is a square, and then there is a map of
the roots over the map of chains.

## Main results

* `SatakeTheory.exists_unit_smul_square`: squares of generators.
* `SatakeTheory.exists_hom_of_isSquare`: maps of roots where the unit is a square.
* `SatakeTheory.exists_idempotent_of_point`: automorphisms of roots.
* `SatakeTheory.exists_smooth_rootMap`: maps of roots smooth locally.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open LanglandsTheory (exists_runPushMap exists_isHomLift_of_leftFibrations leftFibrations_chains)
open SatakeTheory.OneLabel (exists_smooth_map)
open scoped TensorProduct

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Chains that are isomorphic to one with one run have one run. -/
theorem subsingleton_rootSet_of_iso {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (i : A ≅ B)
    [Subsingleton (RootSet B.operation)] : Subsingleton (RootSet A.operation) := by
  have h (D : RootSet A.operation) : D = RootSet.comap (ChainPoint.Hom.operation i.hom)
      (RootSet.comap (ChainPoint.Hom.operation i.inv) D) := by
    have h₁ := (RootSet.isComap_comap (ChainPoint.Hom.operation i.hom)
      (RootSet.comap (ChainPoint.Hom.operation i.inv) D)).comp (RootSet.isComap_comap _ D)
    rw [show ChainPoint.Hom.operation i.hom ≫ ChainPoint.Hom.operation i.inv = 𝟙 _ from
      congrArg ChainPoint.Hom.operation i.hom_inv_id] at h₁
    exact (RootSet.isComap_id_iff.1 h₁).symm
  exact ⟨fun D D' => (h D).trans ((congrArg _ (Subsingleton.elim _ _)).trans (h D').symm)⟩

variable [Algebra.FiniteType k H]

/-- Images of generators of roots are generators. -/
theorem span_root_eq_top {A B : RootedChainPoint.{u, u + 1} k H X} (f : A ⟶ B)
    {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain f).operation D E) {m : A.root D}
    (hm : Submodule.span A.chain.algebra {m} = ⊤) :
    Submodule.span B.chain.algebra {f.root h m} = ⊤ := by
  refine top_unique ((f.span_root h).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hm ▸ Submodule.mem_top (x := x))
  rw [map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- **The change of sign is not the identity.** -/
theorem ne_id_of_isNegation [CharZero k] {A : RootedChainPoint.{u, u + 1} k H X}
    (hA : Nontrivial A.chain.algebra) {ν : A ⟶ A} (hν : RootedChainPoint.IsNegation ν) :
    ν ≠ 𝟙 A := fun h => by
  obtain ⟨⟨D⟩, _, hc, hr⟩ := hν
  have hD : RootSet.IsComap (RootedChainPoint.Hom.chain ν).operation D D := by
    rw [hc]
    exact RootSet.isComap_id_iff.2 rfl
  have hneg (x : A.root D) : x = -x := by
    have h₁ := hr hD rfl x
    rwa [LanglandsSpectral.rootedHom_root_congr h hD (RootSet.isComap_id_iff.2 rfl)] at h₁
  have := A.invertible D
  have h2 : (2 : A.chain.algebra) ≠ 0 := by
    rw [← map_ofNat (algebraMap k A.chain.algebra) 2]
    exact (map_ne_zero_iff _ (algebraMap k A.chain.algebra).injective).2 two_ne_zero
  refine h2 (eq_of_smul_eq_smul (α := A.root D) fun x => ?_)
  rw [zero_smul, two_smul]
  exact add_eq_zero_iff_eq_neg.2 (hneg x)

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH in
/-- The squares of generators of two roots over an isomorphism of chains differ by a unit. -/
theorem exists_unit_smul_square {A B : RootedChainPoint.{u, u + 1} k H X} (f : A.chain ⟶ B.chain)
    {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.operation f) D E) {m : A.root D} {n : B.root E}
    (hm : Submodule.span A.chain.algebra {m} = ⊤) (hn : Submodule.span B.chain.algebra {n} = ⊤) :
    ∃ v : B.chain.algebra, IsUnit v ∧
      ChainPoint.IsRunPushed f h (A.square D (m ⊗ₜ m)) (v • B.square E (n ⊗ₜ n)) := by
  obtain ⟨p, hspan, hp⟩ := exists_runPushMap hH f h
  have := LanglandsSpectral.invertible_runDet_chainPoint hH B.chain E
  have key {C : RootedChainPoint.{u, u + 1} k H X} {D : RootSet C.chain.operation} {m : C.root D}
      (hm : Submodule.span C.chain.algebra {m} = ⊤) (w : C.chain.RunDet D) :
      ∃ a : C.chain.algebra, a • C.square D (m ⊗ₜ m) = w := by
    obtain ⟨t, rfl⟩ := (C.square_bijective D).2 w
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [zero_smul, map_zero]⟩
    | add s t hs ht =>
      obtain ⟨a, ha⟩ := hs
      obtain ⟨b, hb⟩ := ht
      exact ⟨a + b, by rw [add_smul, ha, hb, map_add]⟩
    | tmul x y =>
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hm ▸ Submodule.mem_top (x := x))
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hm ▸ Submodule.mem_top (x := y))
      exact ⟨a * b, by rw [TensorProduct.smul_tmul_smul, map_smul]⟩
  have hB : Submodule.span B.chain.algebra {B.square E (n ⊗ₜ n)} = ⊤ :=
    top_unique fun w _ => Submodule.mem_span_singleton.2 (key hn w)
  obtain ⟨v, hv⟩ := key hn (p (A.square D (m ⊗ₜ m)))
  obtain ⟨u, hu⟩ : ∃ u : B.chain.algebra,
      u • p (A.square D (m ⊗ₜ m)) = B.square E (n ⊗ₜ n) := by
    refine Submodule.mem_span_singleton.1 (?_ : _ ∈ Submodule.span _ _)
    refine (hspan.ge.trans (Submodule.span_le.2 ?_)) (Submodule.mem_top (x := _))
    rintro _ ⟨w, rfl⟩
    obtain ⟨a, rfl⟩ := key hm w
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact ⟨v, IsUnit.of_mul_eq_one u (smul_left_injective_of_span_eq_top hB (by
    rw [mul_comm, mul_smul, hv, hu, one_smul])), (hp _ _).2 hv⟩

include hH in
/-- **A map of roots exists where the unit is a square.** -/
theorem exists_hom_of_isSquare {A B A' B' : RootedChainPoint.{u, u + 1} k H X}
    [Subsingleton (RootSet A'.chain.operation)] [Subsingleton (RootSet B'.chain.operation)]
    (f : A.chain ⟶ B.chain) (f' : A'.chain ⟶ B'.chain) (μ : A ⟶ A') (ν : B ⟶ B')
    (hf : (RootedChainPoint.toChain k H X).map μ ≫ f' =
      f ≫ (RootedChainPoint.toChain k H X).map ν)
    (E' : RootSet B'.chain.operation) {D : RootSet A.chain.operation}
    {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.operation f) D E)
    (hE : RootSet.IsComap (RootedChainPoint.Hom.chain ν).operation E E') {m : A.root D}
    {n : B.root E} (hm : Submodule.span A.chain.algebra {m} = ⊤)
    (hn : Submodule.span B.chain.algebra {n} = ⊤) {v : B.chain.algebra} (hv : IsUnit v)
    (hmn : ChainPoint.IsRunPushed f h (A.square D (m ⊗ₜ m)) (v • B.square E (n ⊗ₜ n)))
    {t : B'.chain.algebra} (ht : t * t = (RootedChainPoint.Hom.chain ν).map.hom v) :
    ∃ l : A' ⟶ B', (RootedChainPoint.toChain k H X).map l = f' := by
  let D' := RootSet.comap (ChainPoint.Hom.operation f') E'
  have h' : RootSet.IsComap (ChainPoint.Hom.operation f') D' E' := RootSet.isComap_comap _ _
  have hcomp := h.comp hE
  have hD : RootSet.IsComap (RootedChainPoint.Hom.chain μ).operation D D' := by
    have h₁ := (RootSet.isComap_comap (RootedChainPoint.Hom.chain μ).operation D').comp h'
    have e : (RootedChainPoint.Hom.chain μ).operation ≫ ChainPoint.Hom.operation f' =
        ChainPoint.Hom.operation f ≫ (RootedChainPoint.Hom.chain ν).operation :=
      congrArg ChainPoint.Hom.operation hf
    rw [e] at h₁
    rw [hcomp.eq_comap, ← h₁.eq_comap]
    exact RootSet.isComap_comap _ _
  have htu : IsUnit t := isUnit_of_mul_isUnit_left (ht ▸ hv.map _)
  refine exists_hom_of_generators hH f' h' (span_root_eq_top μ hD hm)
    (n := t • ν.root hE n) ?_ ?_
  · refine top_unique ((span_root_eq_top ν hE hn).ge.trans (Submodule.span_le.2 ?_))
    rintro _ rfl
    refine Submodule.mem_span_singleton.2
      ⟨((htu.unit⁻¹ : B'.chain.algebraˣ) : B'.chain.algebra), ?_⟩
    rw [smul_smul, htu.val_inv_mul, one_smul]
  · obtain ⟨p, -, hp⟩ := exists_runPushMap hH f' h'
    obtain ⟨q, -, hq⟩ := exists_runPushMap hH
      (ChainPoint.Hom.comp (RootedChainPoint.Hom.chain μ) f') (hD.comp h')
    obtain ⟨r, -, hr⟩ := exists_runPushMap hH (RootedChainPoint.Hom.chain ν) hE
    have h₁ := (hq _ _).1 (LanglandsSpectral.isRunPushed_comp (RootedChainPoint.Hom.chain μ) f' hD
      h' (hD.comp h') (μ.root_square hD m m) ((hp _ _).2 rfl))
    have h₂ := LanglandsSpectral.isRunPushed_comp f (RootedChainPoint.Hom.chain ν) h hE hcomp hmn
      ((hr _ _).2 rfl)
    have key : ∀ {g : ChainPoint.Hom A.chain B'.chain}
        (_ : ChainPoint.Hom.comp (RootedChainPoint.Hom.chain μ) f' = g)
        (hg : RootSet.IsComap g.operation D E') {w : B'.chain.RunDet E'},
        ChainPoint.IsRunPushed g hg (A.square D (m ⊗ₜ m)) w → w = q (A.square D (m ⊗ₜ m)) := by
      rintro _ rfl _ w hw
      exact (hq _ _).1 hw
    refine (hp _ _).2 (Eq.trans ?_ ((key hf hcomp h₂).trans h₁.symm))
    rw [TensorProduct.smul_tmul_smul, map_smul, map_smulₛₗ,
      ← (hr _ _).1 (ν.root_square hE n n), ht]
    rfl

include hH in
/-- A chain with roots moves along the map of algebras of a map of chains. -/
theorem exists_baseChange {A : RootedChainPoint.{u, u + 1} k H X}
    {B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : A.chain ⟶ B) :
    ∃ (A' : RootedChainPoint.{u, u + 1} k H X) (μ : A ⟶ A') (f' : A'.chain ⟶ B),
      A'.chain.operation = A.chain.operation ∧ IsIso (ChainPoint.Hom.map f') ∧
        (RootedChainPoint.toChain k H X).map μ ≫ f' = f := by
  let φ : (RootedChainPoint.toBase k H X).obj A ⟶ (A.chain.operation, B.algebra) :=
    Prod.mkHom (𝟙 A.chain.operation) (ChainPoint.Hom.map f)
  let ψ : (A.chain.operation, B.algebra) ⟶ (B.operation, B.algebra) :=
    Prod.mkHom (ChainPoint.Hom.operation f) (𝟙 B.algebra)
  obtain ⟨A', μ, hμ⟩ := exists_isHomLift_of_leftFibrations (leftFibrations_chains (X := X) hH).1 A φ
  have h := IsHomLift.codomain_eq (RootedChainPoint.toBase k H X) φ μ
  have h' : (RootedChainPoint.toBase k H X).map μ ≫ eqToHom h ≫ ψ = φ ≫ ψ := by
    rw [IsHomLift.fac' (RootedChainPoint.toBase k H X) φ μ]
    simp
  obtain ⟨f', ⟨-, hm, hf⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
    (RootedChainPoint.Hom.chain μ) f (eqToHom h ≫ ψ).1 (eqToHom h ≫ ψ).2
    ((congrArg Prod.fst h').trans (Category.id_comp _))
    ((congrArg Prod.snd h').trans (Category.comp_id _))
  refine ⟨A', μ, f', congrArg Prod.fst h, ?_, hf⟩
  have : IsIso (eqToHom h).2 :=
    inferInstanceAs (IsIso ((CategoryTheory.Prod.snd _ _).map (eqToHom h)))
  rw [hm]
  exact inferInstanceAs (IsIso ((eqToHom h).2 ≫ 𝟙 B.algebra))

section Cover

variable {Q : ClassicalPrestack k} (T : Q.obj ⥤ RootedChainPoint.{u, u + 1} k H X)
  (ε : Q.p ≅ T ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toAlgebra)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The algebras of the points and of their chains. -/
theorem map_algebra_eq {y z : Q.obj} (φ : y ⟶ z) (e : (T.obj y).chain.algebra) :
    (ε.hom.app z).hom ((Q.p.map φ).hom ((ε.inv.app y).hom e)) =
      (RootedChainPoint.Hom.chain (T.map φ)).map.hom e := by
  have h : ε.inv.app y ≫ Q.p.map φ ≫ ε.hom.app z =
      (RootedChainPoint.Hom.chain (T.map φ)).map := by
    rw [ε.hom.naturality, Iso.inv_hom_id_app_assoc]
    rfl
  rw [← h]
  rfl

include hH ε in
/-- The automorphisms of a root over the identity of the chain of a point are signs on clopen
parts. -/
theorem exists_idempotent_of_point {z : Q.obj} (hz : Nonempty (RootSet (T.obj z).chain.operation))
    [Subsingleton (RootSet (T.obj z).chain.operation)] {α : T.obj z ⟶ T.obj z}
    (hα : (RootedChainPoint.toChain k H X).map α = 𝟙 _) :
    ∃ e : Q.p.obj z, IsIdempotentElem e ∧ ∀ {z' : Q.obj} (ψ : z ⟶ z'),
      ((Q.p.map ψ).hom e = 1 → α ≫ T.map ψ = T.map ψ) ∧
        ((Q.p.map ψ).hom e = 0 → ∀ ν : T.obj z' ⟶ T.obj z', RootedChainPoint.IsNegation ν →
          α ≫ T.map ψ = T.map ψ ≫ ν) := by
  obtain ⟨D⟩ := hz
  obtain ⟨e, he, h⟩ := exists_idempotent_of_map_eq_id hH D hα
  refine ⟨(ε.inv.app z).hom e, he.map _, fun {z'} ψ => ?_⟩
  have hε := map_algebra_eq T ε ψ e
  exact ⟨fun h₁ => (h (T.map ψ)).1 (hε.symm.trans ((congrArg _ h₁).trans (map_one _))),
    fun h₀ => (h (T.map ψ)).2 (hε.symm.trans ((congrArg _ h₀).trans (map_zero _)))⟩

include hH ε in
/-- **Maps of roots exist smooth locally** over maps of chains with one run. -/
theorem exists_smooth_rootMap (hT : ∀ z, Nonempty (RootSet (T.obj z).chain.operation))
    (hT' : ∀ z, Subsingleton (RootSet (T.obj z).chain.operation)) (y : Q.obj)
    (p : PrimeSpectrum (Q.p.obj y)) {A : RootedChainPoint.{u, u + 1} k H X}
    [hA : Subsingleton (RootSet A.chain.operation)] (f : A.chain ⟶ (T.obj y).chain) :
    ∃ (z : Q.obj) (m : y ⟶ z) (l : A ⟶ T.obj z), (RootedChainPoint.toChain k H X).map l =
      f ≫ (RootedChainPoint.toChain k H X).map (T.map m) ∧ (Q.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Q.p.map m).hom.toRingHom) := by
  have hco {A B : RootedChainPoint.{u, u + 1} k H X} [Subsingleton (RootSet A.chain.operation)]
      (g : A ⟶ B) (D : RootSet A.chain.operation) (E : RootSet B.chain.operation) :
      RootSet.IsComap (RootedChainPoint.Hom.chain g).operation D E := by
    rw [Subsingleton.elim D (RootSet.comap _ E)]
    exact RootSet.isComap_comap _ _
  obtain ⟨E⟩ := hT y
  let D := RootSet.comap (ChainPoint.Hom.operation f) E
  have := (T.obj y).invertible E
  have := A.invertible D
  let q : PrimeSpectrum (T.obj y).chain.algebra :=
    PrimeSpectrum.comap (ε.inv.app y).hom.toRingHom p
  obtain ⟨n, ψ, hn⟩ := exists_dual_apply_notMem (M := (T.obj y).root E) q
  obtain ⟨m, φ, hm⟩ := exists_dual_apply_notMem (M := A.root D)
    (PrimeSpectrum.comap (ChainPoint.Hom.map f).hom.toRingHom q)
  obtain ⟨y₁, m₁, hu, hm₁, p₁, rfl⟩ := exists_map_isUnit y p
    (g := (ε.inv.app y).hom ((ChainPoint.Hom.map f).hom (φ m) * ψ n)) fun h =>
      (p.isPrime.mem_or_mem (map_mul (ε.inv.app y).hom _ _ ▸ h)).elim hm hn
  obtain ⟨A₁, μ₁, f₁, hA₁, hf₁, hμ₁⟩ := exists_baseChange hH
    (f ≫ (RootedChainPoint.toChain k H X).map (T.map m₁))
  have : Subsingleton (RootSet A₁.chain.operation) := hA₁ ▸ hA
  have := hT' y
  have := hT' y₁
  obtain ⟨E₁⟩ := hT y₁
  let D₁ := RootSet.comap (ChainPoint.Hom.operation f₁) E₁
  have h₁ : RootSet.IsComap (ChainPoint.Hom.operation f₁) D₁ E₁ := RootSet.isComap_comap _ _
  have hu' := hu.map (ε.hom.app y₁).hom
  rw [map_algebra_eq T ε, map_mul] at hu'
  obtain ⟨hu₁, hu₂⟩ := IsUnit.mul_iff.1 hu'
  have hu₃ : IsUnit ((RootedChainPoint.Hom.chain μ₁).map.hom (φ m)) := by
    refine (MulEquiv.isUnit_map (CommAlgCat.algEquivOfIso (asIso (ChainPoint.Hom.map f₁)))).1 ?_
    exact (congrArg (fun c => (ChainPoint.Hom.map c).hom (φ m)) hμ₁) ▸ hu₁
  have hn₁ := span_singleton_eq_top ((T.map m₁).root (hco (T.map m₁) E E₁)).toAddMonoidHom
    (map_smulₛₗ ((T.map m₁).root _)) ((T.map m₁).span_root _) n ψ hu₂
  have hm₁' := span_singleton_eq_top (μ₁.root (hco μ₁ D D₁)).toAddMonoidHom
    (map_smulₛₗ (μ₁.root _)) (μ₁.span_root _) m φ hu₃
  obtain ⟨v, hv, hmn⟩ := exists_unit_smul_square hH f₁ h₁ hm₁' hn₁
  obtain ⟨S, ι, hι, hsurj, t, ht⟩ := exists_etale_sqrt
    (isUnit_iff_ne_zero.2 (two_ne_zero (α := k))) (Q.p.obj y₁) (hv.map (ε.inv.app y₁).hom)
  obtain ⟨r, rfl⟩ := hsurj p₁
  obtain ⟨z, m₂, e, he, hm₂, s, hs⟩ := exists_smooth_map y₁ ι
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hι).2 r
  obtain ⟨A₂, μ₂, f₂, hA₂, -, hμ₂⟩ := exists_baseChange hH
    (f₁ ≫ (RootedChainPoint.toChain k H X).map (T.map m₂))
  have : Subsingleton (RootSet A₂.chain.operation) := hA₂ ▸ inferInstance
  have := hT' z
  obtain ⟨E₂⟩ := hT z
  obtain ⟨l, hl⟩ := exists_hom_of_isSquare hH f₁ f₂ μ₂ (T.map m₂) hμ₂ E₂ h₁ (hco _ E₁ E₂) hm₁' hn₁
    hv hmn (t := (ε.hom.app z).hom ((eqToHom e).hom t)) (by
      have h : (ε.hom.app z).hom ((eqToHom e).hom (t * t)) =
          (RootedChainPoint.Hom.chain (T.map m₂)).map.hom v := by
        rw [ht, ← map_algebra_eq T ε, he]
        rfl
      rwa [map_mul, map_mul] at h)
  refine ⟨z, m₁ ≫ m₂, μ₁ ≫ μ₂ ≫ l, ?_, ?_, s, ?_⟩
  · rw [T.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hl, hμ₂]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hμ₁).trans (Category.assoc _ _ _))
  · rw [Q.p.map_comp]
    exact hm₁.comp hm₂
  · rw [Q.p.map_comp, ← hs]
    rfl

end Cover

end SatakeTheory

end
