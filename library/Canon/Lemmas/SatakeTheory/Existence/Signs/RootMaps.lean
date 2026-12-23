import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RootedPointFactor
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.SatakeTheory.Existence.Signs.LiftMaps

/-!
# Maps of one square root over a map of chains

Chains of modifications with square roots of the relative determinants factor as the chains do.  If
a chain has one run, generators of two roots with related squares give a map of the roots over a map
of chains, and the automorphisms of a root over the identity are signs on clopen parts of the
spectrum.

## Main results

* `SatakeTheory.factorsUniquely_toChain`
* `SatakeTheory.exists_hom_of_generators`
* `SatakeTheory.exists_idempotent_of_map_eq_id`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory (exists_runPushMap)
open scoped TensorProduct

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH in
/-- **Maps of chains with roots factor uniquely** when those of the chains do. -/
theorem factorsUniquely_toChain : FactorsUniquely (RootedChainPoint.toChain.{u, w} k H X) :=
  fun _ _ _ m l g h => by
    obtain ⟨χ, ⟨h₁, h₂, h₃⟩, hχ⟩ := LanglandsSpectral.rootedChainPoint_existsUnique_factor
      (fun {_ _} f {_ _} h => exists_runPushMap hH f h) m l (ChainPoint.Hom.operation g)
      (ChainPoint.Hom.map g) (congrArg ChainPoint.Hom.operation h) (congrArg ChainPoint.Hom.map h)
    obtain ⟨g', -, hg'⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
      (RootedChainPoint.Hom.chain m) (RootedChainPoint.Hom.chain l) (ChainPoint.Hom.operation g)
      (ChainPoint.Hom.map g) (congrArg ChainPoint.Hom.operation h) (congrArg ChainPoint.Hom.map h)
    refine ⟨χ, ⟨?_, h₃⟩, fun χ' h' => hχ χ' ⟨?_, ?_, h'.2⟩⟩
    · exact (hg' _ ⟨h₁, h₂, congrArg RootedChainPoint.Hom.chain h₃⟩).trans
        (hg' g ⟨rfl, rfl, h⟩).symm
    · exact congrArg ChainPoint.Hom.operation h'.1
    · exact congrArg ChainPoint.Hom.map h'.1

/-- A single run does not split. -/
theorem not_isSplit_of_subsingleton {ρ : FactorisationOperation.{w}} [Subsingleton (RootSet ρ)]
    {D₁ D₂ D₃ : RootSet ρ} : ¬ RootSet.IsSplit D₁ D₂ D₃ := fun h => by
  obtain ⟨a, ha⟩ := D₁.nonempty
  exact Set.disjoint_left.1 h.disjoint ha (Subsingleton.elim D₁ D₂ ▸ ha)

variable {A B : RootedChainPoint.{u, w} k H X}

include hH in
/-- **A map of roots from generators** with related squares. -/
theorem exists_hom_of_generators [Subsingleton (RootSet A.chain.operation)]
    [Subsingleton (RootSet B.chain.operation)] (f : A.chain ⟶ B.chain)
    {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.operation f) D E) {m : A.root D} {n : B.root E}
    (hm : Submodule.span A.chain.algebra {m} = ⊤) (hn : Submodule.span B.chain.algebra {n} = ⊤)
    (hmn : ChainPoint.IsRunPushed f h (A.square D (m ⊗ₜ m)) (B.square E (n ⊗ₜ n))) :
    ∃ l : A ⟶ B, (RootedChainPoint.toChain k H X).map l = f := by
  have := A.invertible D
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH f h
  let g := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A.chain.algebra (A.root D) m)
    (Module.Invertible.bijective_of_surjective fun x =>
      Submodule.mem_span_singleton.1 (hm ▸ Submodule.mem_top (x := x)))
  let σ : A.chain.algebra →+* B.chain.algebra := (ChainPoint.Hom.map f).hom.toRingHom
  let r : A.root D →ₛₗ[σ] B.root E :=
    (LinearMap.toSpanSingleton _ _ n).comp (σ.toSemilinearMap.comp g.symm.toLinearMap)
  have hr (a : A.chain.algebra) : r (a • m) = σ a • n :=
    congrArg (σ · • n) (g.symm_apply_apply a)
  have hx (x : A.root D) : ∃ a : A.chain.algebra, a • m = x :=
    Submodule.mem_span_singleton.1 (hm ▸ Submodule.mem_top (x := x))
  have hspan : Submodule.span B.chain.algebra (Set.range r) = ⊤ :=
    top_unique (hn ▸ Submodule.span_mono (Set.singleton_subset_iff.2
      ⟨m, by simpa using hr 1⟩))
  have hsq (x y : A.root D) : ChainPoint.IsRunPushed f h (A.square D (x ⊗ₜ y))
      (B.square E (r x ⊗ₜ r y)) := by
    obtain ⟨a, rfl⟩ := hx x
    obtain ⟨b, rfl⟩ := hx y
    rw [hp, hr, hr, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, map_smul, map_smul,
      map_smulₛₗ, ← (hp _ _).1 hmn, ← map_mul]
  have key {D' : RootSet A.chain.operation} {E' : RootSet B.chain.operation}
      (h' : RootSet.IsComap (ChainPoint.Hom.operation f) D' E') :
      ∃ r' : A.root D' →ₛₗ[σ] B.root E',
        Submodule.span B.chain.algebra (Set.range r') = ⊤ ∧
          ChainPoint.IsRootSquare f h' (A.isRoot D') (B.isRoot E') r' := by
    obtain rfl := Subsingleton.elim D' D
    obtain rfl := Subsingleton.elim E' E
    exact ⟨r, hspan, hsq⟩
  choose r' h₁ h₂ using @key
  exact ⟨{ chain := f
           root := fun h => r' h
           span_root := fun h => h₁ h
           root_square := fun h => h₂ h
           root_mul := fun _ _ _ h => absurd h not_isSplit_of_subsingleton }, rfl⟩

section Signs

variable {A : RootedChainPoint.{u, u + 1} k H X} (D : RootSet A.chain.operation) {a : A ⟶ A}
  (ha : (RootedChainPoint.toChain k H X).map a = 𝟙 A.chain)

include hH ha

/-- An automorphism of a root over the identity multiplies it by a root of one. -/
theorem exists_root_eq_smul : ∃ c : A.chain.algebra, c * c = 1 ∧
    ∀ (h : RootSet.IsComap (RootedChainPoint.Hom.chain a).operation D D) (x : A.root D),
      a.root h x = c • x := by
  have := A.invertible D
  obtain ⟨f, r, hspan, hsq, hmul⟩ := a
  obtain rfl : f = ChainPoint.Hom.id A.chain := ha
  have h : RootSet.IsComap (ChainPoint.Hom.id A.chain).operation D D := RootSet.isComap_id_iff.2 rfl
  let r₀ : A.root D →ₗ[A.chain.algebra] A.root D := r h
  obtain ⟨c, hc⟩ := (Module.Invertible.toModuleEnd_bijective A.chain.algebra (A.root D)).2 r₀
  have hr (x : A.root D) : r h x = c • x := (LinearMap.congr_fun hc x).symm
  refine ⟨c, ?_, fun _ => hr⟩
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH (ChainPoint.Hom.id A.chain) h
  have hid (w : A.chain.RunDet D) : p w = w :=
    ((hp _ _).1 (ChainPoint.isRunPushed_self h w)).symm
  refine eq_of_smul_eq_smul (α := A.root D ⊗[A.chain.algebra] A.root D) fun t => ?_
  rw [one_smul]
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero]
  | add s t hs ht => rw [smul_add, hs, ht]
  | tmul x y =>
    refine (A.square_bijective D).1 ?_
    rw [← TensorProduct.smul_tmul_smul, ← hr, ← hr]
    exact ((hp _ _).1 (hsq h x y)).trans (hid _)

include D in
/-- **The automorphisms of a root over the identity are signs** on clopen parts. -/
theorem exists_idempotent_of_map_eq_id [Subsingleton (RootSet A.chain.operation)] :
    ∃ e : A.chain.algebra, IsIdempotentElem e ∧
    ∀ {B : RootedChainPoint.{u, u + 1} k H X} (φ : A ⟶ B),
      ((RootedChainPoint.Hom.chain φ).map.hom e = 1 → a ≫ φ = φ) ∧
        ((RootedChainPoint.Hom.chain φ).map.hom e = 0 → ∀ ν : B ⟶ B,
          RootedChainPoint.IsNegation ν → a ≫ φ = φ ≫ ν) := by
  obtain ⟨c, hc, hac⟩ := exists_root_eq_smul hH D ha
  let i : A.chain.algebra := algebraMap k _ 2⁻¹
  have hi : i * 2 = 1 := by
    rw [show (2 : A.chain.algebra) = algebraMap k _ 2 from (map_ofNat _ 2).symm, ← map_mul,
      inv_mul_cancel₀ two_ne_zero, map_one]
  refine ⟨i * (1 + c), ?_, fun {B} φ => ?_⟩
  · change i * (1 + c) * (i * (1 + c)) = i * (1 + c)
    linear_combination i * i * hc + i * (1 + c) * hi
  let f := (RootedChainPoint.Hom.chain φ).map.hom
  have hfi : f i * 2 = 1 := by rw [← map_ofNat f 2, ← map_mul, hi, map_one]
  have hchain : RootedChainPoint.Hom.chain (a ≫ φ) = RootedChainPoint.Hom.chain φ :=
    (congrArg (ChainPoint.Hom.comp · (RootedChainPoint.Hom.chain φ)) ha).trans
      (ChainPoint.Hom.id_comp _)
  have hroot {D₁ : RootSet A.chain.operation} {E : RootSet B.chain.operation}
      (h : RootSet.IsComap (RootedChainPoint.Hom.chain (a ≫ φ)).operation D₁ E)
      (h' : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D₁ E) (x : A.root D₁) :
      (a ≫ φ).root h x = f c • φ.root h' x := by
    obtain rfl := Subsingleton.elim D₁ D
    have h₁ : RootSet.IsComap (RootedChainPoint.Hom.chain a).operation D₁ D₁ := by
      rw [show RootedChainPoint.Hom.chain a = ChainPoint.Hom.id _ from ha]
      exact RootSet.isComap_id_iff.2 rfl
    rw [← map_smulₛₗ, ← hac h₁]
    exact RootedChainPoint.Hom.comp_root a φ h h₁ h' x
  refine ⟨fun he => RootedChainPoint.Hom.ext' hchain fun h h' x => (hroot h h' x).trans ?_,
    fun he ν hν => RootedChainPoint.Hom.ext' (hchain.trans ?_) fun {D₁ E} h h' x => ?_⟩
  · rw [map_mul, map_add, map_one] at he
    rw [show f c = 1 by linear_combination 2 * he - (1 + f c) * hfi, one_smul]
  · exact (ChainPoint.Hom.comp_id _).symm.trans
      (congrArg (ChainPoint.Hom.comp (RootedChainPoint.Hom.chain φ)) hν.2.2.1.symm)
  · have h₁ : RootSet.IsComap (RootedChainPoint.Hom.chain φ).operation D₁ E := hchain ▸ h
    have h₂ : RootSet.IsComap (RootedChainPoint.Hom.chain ν).operation E E := by
      rw [hν.2.2.1]
      exact RootSet.isComap_id_iff.2 rfl
    rw [map_mul, map_add, map_one] at he
    refine (hroot h h₁ x).trans (Eq.trans ?_
      ((RootedChainPoint.Hom.comp_root φ ν h' h₁ h₂ x).trans (hν.2.2.2 h₂ rfl _)).symm)
    rw [show f c = -1 by linear_combination 2 * he - (1 + f c) * hfi, neg_one_smul]
    rfl

end Signs

end SatakeTheory
