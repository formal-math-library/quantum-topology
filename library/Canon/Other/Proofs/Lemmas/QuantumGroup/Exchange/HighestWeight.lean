import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Action
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.LowDegree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Simple weight representations of a dominant weight

Over a field, in finite type and for a parameter that is not a root of unity, every dominant weight
has a weight representation with a highest weight vector which has the universal property of a
highest weight vector, whose functional of the highest weight pairs without kernel with the
monomials in the `E i`, and without kernel in the degrees below the weight.

## Main definitions

* `Canon.WeightRepresentation.raise`, `lower`: the actions of the half by the `E i` and `F i`.
* `Canon.WeightRepresentation.IsHighest`: the properties of such a representation.
-/

noncomputable section

open Finsupp CategoryTheory

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup RootDatum.TriangularModel

variable (V : WeightRepresentation D.weightLattice q)

/-- The action of the half through the `E i`. -/
def raise : Pos D q →ₐ[k] Module.End k V.space := Pos.lift V.E fun i j h => V.serre_E i j h

/-- The action of the half through the `F i`. -/
def lower : Pos D q →ₐ[k] Module.End k V.space := Pos.lift V.F fun i j h => V.serre_F i j h

/-- A generator of the half raises by `E i`. -/
theorem raise_theta (i : I) : V.raise (theta D q i) = V.E i := Pos.lift_theta _ _ i

/-- A generator of the half lowers by `F i`. -/
theorem lower_theta (i : I) : V.lower (theta D q i) = V.F i := Pos.lift_theta _ _ i

/-- An element of degree `η` raises weights by `η`. -/
theorem raise_mem {η : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q η) {μ : I → ℤ}
    {v : V.space} (hv : v ∈ V.weightSpace μ) :
    V.raise y v ∈ V.weightSpace (μ + D.weightLattice.rootHom η) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simpa using hv
    | cons i w ih =>
      simpa [raise_theta, add_comm, add_left_comm] using V.E_mem i _ _ ih
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha

/-- A morphism commutes with the action of the half through the `F i`. -/
theorem map_lower {W : WeightRepresentation D.weightLattice q} (f : V ⟶ W) (y : Pos D q) :
    f.toLinearMap ∘ₗ V.lower y = W.lower y ∘ₗ f.toLinearMap := by
  induction y using Pos.induction with
  | algebraMap r => ext v; simp [Module.algebraMap_end_apply]
  | theta i => ext v; simp [lower_theta, f.comm_F]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ha, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc]
  | add a b ha hb => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- `v` is the highest weight vector of the simple representation `L` of highest weight `l`, with
`φ` the coefficient of `v`. -/
structure IsHighest (L : WeightRepresentation D.weightLattice q) (l : I → ℤ) (v : L.space)
    (φ : L.space →ₗ[k] k) : Prop where
  mem : v ∈ L.weightSpace l
  E_eq_zero : ∀ i, L.E i v = 0
  apply_self : φ v = 1
  apply_of_ne : ∀ μ, μ ≠ l → ∀ x ∈ L.weightSpace μ, φ x = 0
  separating : ∀ x, (∀ y, φ (L.raise y x) = 0) → x = 0
  nondegenerate : ∀ η, ∀ y ∈ Pos.degreePart D q η, (∀ i, η i ≤ l i) →
    (∀ x, φ (L.raise y x) = 0) → y = 0
  desc : ∀ (W : WeightRepresentation D.weightLattice q) (x : W.space), x ∈ W.weightSpace l →
    (∀ i, W.E i x = 0) → ∃ f : L ⟶ W, f.toLinearMap v = x
  generated : ∀ x, ∃ y : Pos D q, L.lower y v = x

/-- A morphism out of a simple representation is determined by the highest weight vector. -/
theorem IsHighest.hom_ext {L : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space}
    {φ : L.space →ₗ[k] k} (h : IsHighest L l v φ) (W : WeightRepresentation D.weightLattice q)
    (f g : L ⟶ W) (hfg : f.toLinearMap v = g.toLinearMap v) : f = g := by
  refine WeightRepresentation.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨y, rfl⟩ := h.generated z
  exact (LinearMap.congr_fun (L.map_lower f y) v).trans
    ((congrArg (W.lower y) hfg).trans (LinearMap.congr_fun (L.map_lower g y) v).symm)

/-- A functional of the weight `l` that separates `V` through the half of the `E i` pairs without
kernel with every degree in which the half of the `F i` maps bijectively to the weight space below
`l`. -/
theorem eq_zero_of_apply_raise (hD : D.IsFiniteType) {l : I → ℤ} {v : V.space}
    {φ : V.space →ₗ[k] k}
    (hφ : ∀ μ, μ ≠ l → ∀ x ∈ V.weightSpace μ, φ x = 0)
    (hsep : ∀ x, (∀ y, φ (V.raise y x) = 0) → x = 0) {η : I →₀ ℤ}
    (hinj : ∀ y ∈ Pos.degreePart D q η, V.lower y v = 0 → y = 0)
    (hsurj : ∀ z ∈ V.weightSpace (l - D.weightLattice.rootHom η),
      ∃ y ∈ Pos.degreePart D q η, V.lower y v = z)
    (hmem : ∀ y ∈ Pos.degreePart D q η, V.lower y v ∈
      V.weightSpace (l - D.weightLattice.rootHom η))
    {y : Pos D q} (hy : y ∈ Pos.degreePart D q η) (hx : ∀ x, φ (V.raise y x) = 0) : y = 0 := by
  have := hD.1
  let ψ : Pos.degreePart D q η →ₗ[k] V.weightSpace (l - D.weightLattice.rootHom η) :=
    LinearMap.codRestrict _ (LinearMap.applyₗ v ∘ₗ V.lower.toLinearMap ∘ₗ
      (Pos.degreePart D q η).subtype) fun z => hmem z z.2
  have hψ : Function.Bijective ψ :=
    ⟨LinearMap.ker_eq_bot.1 <| eq_bot_iff.2 fun z hz => (Submodule.mem_bot k).2
        (Subtype.ext (hinj z z.2 (congrArg Subtype.val (LinearMap.mem_ker.1 hz)))),
      fun z => by
        obtain ⟨y', hy', e⟩ := hsurj z z.2
        exact ⟨⟨y', hy'⟩, Subtype.ext e⟩⟩
  let e := LinearEquiv.ofBijective ψ hψ
  have := e.symm.finiteDimensional
  let χ : V.weightSpace (l - D.weightLattice.rootHom η) →ₗ[k]
      Module.Dual k (Pos.degreePart D q η) :=
    LinearMap.mk₂ k (fun z y' => φ (V.raise (y' : Pos D q) z))
      (fun a b c => by simp) (fun r a c => by simp) (fun a b c => by simp)
      (fun r a c => by simp)
  have hχinj : Function.Injective χ := LinearMap.ker_eq_bot.1 <| eq_bot_iff.2 fun z hz => by
    refine (Submodule.mem_bot k).2 (Subtype.ext (hsep _ fun y' => ?_))
    obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y'
    rw [← hT, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun η' _ => ?_
    have hy' := Pos.degreeProj_mem η' y'
    rcases eq_or_ne η' η with rfl | hne
    · exact LinearMap.congr_fun (LinearMap.mem_ker.1 hz) ⟨_, hy'⟩
    · exact hφ _ (fun e => hne 
        (hD.rootHom_injective (sub_right_injective (eq_sub_of_add_eq e))).symm)
        _ (V.raise_mem hy' z.2)
  have hχsurj : Function.Surjective χ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, e.finrank_eq])).1 hχinj
  refine congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff k
    (⟨y, hy⟩ : Pos.degreePart D q η)).1 fun ξ => ?_)
  obtain ⟨z, rfl⟩ := hχsurj ξ
  exact hx _

variable {V} (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hD hq

/-- In finite type, for `q` not a root of unity, a dominant weight has its simple representation. -/
theorem exists_isHighest {l : I → ℤ} (hl : D.weightLattice.IsDominant l) :
    ∃ (L : WeightRepresentation D.weightLattice q) (v : L.space) (φ : L.space →ₗ[k] k),
      IsHighest L l v φ := by
  classical
  have := hD.1
  cases nonempty_fintype I
  obtain ⟨hv, hE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  set v := (singularSubmodule D q l).mkQ (Verma.mk D q l 1)
  have h0 : v ≠ 0 := generator_ne_zero hl hq
  have := finiteDimensional_dominantModule hl hq hD
  have hT : IsTypeOne D q (DominantModule D q l) := isTypeOne_of_generated hv hE hgen
  have hsimple : IsSimpleModule (QuantumGroup D.rootLattice q) (DominantModule D q l) :=
    isSimpleModule_dominantModule hl hq hD
  let L := ofTypeOne (DominantModule D q l) hq hT
  have hlower : ∀ (y : Pos D q) (x : DominantModule D q l), L.lower y x = negHom D q y • x := by
    intro y
    induction y using Pos.induction with
    | algebraMap r => intro x; simp [algebraMap_smul]
    | theta i => intro x; rw [lower_theta, negHom_theta]; rfl
    | mul a b ha hb =>
      intro x; rw [map_mul, map_mul, Module.End.mul_apply, hb, ha, mul_smul]
    | add a b ha hb => intro x; simp [add_smul, ha, hb]
  have hspan : ∀ x ∈ L.weightSpace l, ∃ c : k, x = c • v := fun x hx => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (mem_span_of_mem_weightSpace hv hE hgen hD hq hx)
    exact ⟨c, hc.symm⟩
  obtain ⟨φ', hφ'⟩ := Module.Projective.exists_dual_ne_zero k h0
  let φ : L.space →ₗ[k] k := (φ' v)⁻¹ • (φ' ∘ₗ L.weightProj l)
  have hφv : φ v = 1 := by simp [φ, L.weightProj_self hv, hφ']
  have hφne : ∀ μ, μ ≠ l → ∀ x ∈ L.weightSpace μ, φ x = 0 := fun μ hμ x hx => by
    simp [φ, L.weightProj_ne hμ hx]
  have hφdeg : ∀ η (y : Pos D q), y ∈ Pos.degreePart D q η → ∀ μ,
      μ ≠ l - D.weightLattice.rootHom η → ∀ x ∈ L.weightSpace μ, φ (L.raise y x) = 0 :=
    fun η y hy μ hμ x hx => hφne _ (fun e => hμ (eq_sub_of_add_eq e)) _ (L.raise_mem hy hx)
  let N : Submodule k L.space := ⨅ y, LinearMap.ker (φ ∘ₗ L.raise y)
  have memN : ∀ x, x ∈ N ↔ ∀ y, φ (L.raise y x) = 0 := fun x => by simp [N]
  have hNproj : ∀ μ, ∀ x ∈ N, L.weightProj μ x ∈ N := fun μ x hx => by
    rw [memN] at hx ⊢
    intro y
    obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y
    rw [← hT, map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun η _ => ?_
    have hy := Pos.degreeProj_mem η y
    rcases eq_or_ne μ (l - D.weightLattice.rootHom η) with rfl | hμ
    · refine Eq.trans (LinearMap.congr_fun (L.ext_weight
        (f := (φ ∘ₗ L.raise (Pos.degreeProj D q η y)) ∘ₗ L.weightProj _)
        (g := φ ∘ₗ L.raise (Pos.degreeProj D q η y)) fun ν z hz => ?_) x) (hx _)
      rcases eq_or_ne ν (l - D.weightLattice.rootHom η) with rfl | hν
      · simp [L.weightProj_self hz]
      · simp [L.weightProj_ne hν hz, hφdeg η _ hy ν hν z hz]
    · exact hφdeg η _ hy μ hμ _ (L.weightProj_mem μ x)
  have hNE : ∀ i, ∀ x ∈ N, L.E i x ∈ N := fun i x hx => by
    rw [memN] at hx ⊢
    intro y
    simpa [raise_theta] using hx (y * theta D q i)
  have hsep : ∀ x, (∀ y, φ (L.raise y x) = 0) → x = 0 := by
    intro x hx
    by_contra hx0
    have hxN : x ∈ N := (memN x).2 hx
    obtain ⟨s, hs⟩ := L.exists_weights
    obtain ⟨μ, hμ⟩ : ∃ μ, L.weightProj μ x ≠ 0 := by
      by_contra! h
      have e := LinearMap.congr_fun (L.sum_weightProj hs) x
      simp [h] at e
      exact hx0 e.symm
    have hbelow := hasWeightsBelow_of_generated hv hE hgen hq (D := D)
    let P : Set (I →₀ ℤ) := {η | 0 ≤ η ∧ ∃ z ∈ N, z ≠ 0 ∧
      z ∈ L.weightSpace (l - D.weightLattice.rootHom η)}
    have hfin : P.Finite := by
      refine ((finite_weights (V := DominantModule D q l) (D := D) hq).preimage
        (f := fun η => l - D.weightLattice.rootHom η)
        (((sub_right_injective).comp hD.rootHom_injective).injOn)).subset ?_
      rintro η ⟨-, z, -, hz0, hz⟩
      exact (Submodule.ne_bot_iff _).2 ⟨z, hz, hz0⟩
    obtain ⟨η₀, hη₀, e₀⟩ := hbelow μ
      ((Submodule.ne_bot_iff _).2 ⟨_, L.weightProj_mem μ x, hμ⟩)
    obtain ⟨η, ⟨hη, z, hzN, hz0, hz⟩, hmin⟩ := Set.Finite.exists_minimalFor
      (fun η : I →₀ ℤ => ∑ i, η i) P hfin
      ⟨η₀, hη₀, _, hNproj μ x hxN, hμ, e₀ ▸ L.weightProj_mem μ x⟩
    have hEz : ∀ i, L.E i z = 0 := fun i => by
      by_contra hne
      have hmem := L.E_mem i _ z hz
      obtain ⟨η', hη', e'⟩ := hbelow _ ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hne⟩)
      have : η' + single i 1 = η := hD.rootHom_injective (by
        rw [map_add, RootDatum.rootHom_single, one_smul]
        linear_combination (norm := module) e')
      have hle := hmin (j := η') ⟨hη', _, hNE i z hzN, hne, e' ▸ hmem⟩ (by
        simp [← this, Finset.sum_add_distrib, Finsupp.single_apply])
      simp [← this, Finset.sum_add_distrib, Finsupp.single_apply] at hle
    have hhw : IsHighestWeightVector D q (DominantModule D q l) _ z := ⟨hz0, hz, hEz⟩
    have e := eq_of_generated hq hD ⟨h0, hv, hE⟩ hgen hhw
      (IsSimpleModule.span_singleton_eq_top _ hz0)
    rw [← e] at hz
    obtain ⟨c, rfl⟩ := hspan z hz
    have := (memN _).1 hzN 1
    simp [hφv] at this
    exact hz0 (by simp [this])
  refine ⟨L, v, φ, ⟨hv, hE, hφv, hφne, hsep, fun η y hy hle hx => ?_, fun W x hx hEx => ?_,
    fun z => ?_⟩⟩
  · refine eq_zero_of_apply_raise L hD hφne hsep (fun z hz e => ?_) (fun z hz => ?_)
      (fun z hz => by rw [hlower]; exact negHom_smul_mem_weightSpace hv hz) hy hx
    · rw [hlower] at e
      have := degreeProj_eq_zero_of_negHom_smul_eq_zero hq hD
        (⟨h0, hv, hE⟩ : IsHighestWeightVector D q (DominantModule D q l) l v) e hle
      rwa [Pos.degreeProj_of_mem hz] at this
    · obtain ⟨y', hy', e⟩ := exists_negHom_smul hv hE hgen hD hq hz
      exact ⟨y', hy', (hlower _ _).trans e⟩
  · let := W.toModule hq
    have := W.isScalarTower hq
    have hx' := W.le_weightSpace hq l hx
    have hEx' : ∀ i, (QuantumGroup.E i : QuantumGroup D.rootLattice q) • x = 0 := fun i => by
      change W.actionHom hq _ x = 0
      rw [actionHom_E, hEx]
    have hker : singularSubmodule D q l ≤ LinearMap.ker (Verma.desc hx' hEx') := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      by_contra hne
      have hu : IsHighestWeightVector D q W.space _
          (Verma.desc hx' hEx' (singularVector D q l i)) :=
        ⟨hne, smul_mem_weightSpace_map _ (singularVector_spec hl hq i).1, fun j => by
          rw [← map_smul, (singularVector_spec hl hq i).2 j, map_zero]⟩
      have h := isDominant_of_singular hq hu i
      have := hl i
      simp [CartanDatum.weightLattice, D.a_self] at h this
      omega
    let f := (singularSubmodule D q l).liftQ _ hker
    refine ⟨⟨f.restrictScalars k, fun μ z hz => ?_, fun i z => ?_, fun i z => ?_⟩, ?_⟩
    · rw [W.weightSpace_eq hq]; exact smul_mem_weightSpace_map f hz
    · exact (map_smul f _ z).trans (LinearMap.congr_fun (W.actionHom_E hq i) _)
    · exact (map_smul f _ z).trans (LinearMap.congr_fun (W.actionHom_F hq i) _)
    · change f v = x
      simp [f, v, Verma.desc_mk]
  · obtain ⟨z', rfl⟩ := (singularSubmodule D q l).mkQ_surjective z
    obtain ⟨y, rfl⟩ := (Verma.mk D q l).surjective z'
    exact ⟨y, by rw [hlower, ← map_smul, Verma.negHom_smul, mul_one]⟩

end WeightRepresentation

end Canon
