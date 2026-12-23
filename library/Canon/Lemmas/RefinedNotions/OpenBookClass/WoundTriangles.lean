/-
The triangles from the wound family to the cores.
-/
import Canon.Lemmas.FloerAnalysis.HS.Triangular
import Canon.Lemmas.RefinedNotions.OpenBookClass.WoundStepped
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FarData
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelGenerators
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Order
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.TriangleLevels

/-!
# The triangles of the wound family

Let coefficients from the generators of the wound family to those of the cores count triangles by
the distinguished point that do not meet the point before the last turn.  They vanish on the
returning longitude, and from the falling one they lead to generators with as many turns at least.
If there is one triangle from each generator of the falling longitude to the one beneath it, they
are bijective on the chains of these.

## Main definitions

* `RefinedNotions.IsTriangleCount`: such coefficients.

## Main results

* `RefinedNotions.IsTriangleCount.eq_zero_of_returnTuple`: the returning longitude.
* `RefinedNotions.IsTriangleCount.eq_of_zero`: the first generator.
* `RefinedNotions.IsTriangleCount.exists_multiplicity`: the turns of the returning longitude.
* `RefinedNotions.IsTriangleCount.bijective`: the chains of the falling longitude.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

/-- A map with units on the diagonal and no cycle off it is bijective. -/
theorem bijective_of_acyclic_of_isUnit {R G G' : Type*} [CommRing R] [Finite G] (e : G ≃ G')
    (Φ : (G →₀ R) →ₗ[R] (G' →₀ R)) (diagonal : ∀ x, IsUnit (Φ (Finsupp.single x 1) (e x)))
    (acyclic : ∀ x, ¬Relation.TransGen
      (fun x y => x ≠ y ∧ Φ (Finsupp.single x 1) (e y) ≠ 0) x x) : Bijective Φ := by
  let b := (Finsupp.basisSingleOne (R := R) (ι := G)).unitsSMul fun x => (diagonal x).unit⁻¹
  let E := (Finsupp.basisSingleOne (R := R) (ι := G)).equiv b (Equiv.refl G)
  have hE : ∀ x, E (Finsupp.single x 1) = ((diagonal x).unit⁻¹ : Rˣ) • Finsupp.single x 1 :=
    fun x => by
      have := (Finsupp.basisSingleOne (R := R) (ι := G)).equiv_apply x b (Equiv.refl G)
      rwa [Equiv.refl_apply, Module.Basis.unitsSMul_apply, Finsupp.coe_basisSingleOne] at this
  have hΦ : ∀ x y, (Φ ∘ₗ E.toLinearMap) (Finsupp.single x 1) y =
      ((diagonal x).unit⁻¹ : Rˣ) • Φ (Finsupp.single x 1) y := fun x y => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hE, Units.smul_def, map_smul,
      Finsupp.smul_apply, Units.smul_def]
  have h := HS.bijective_of_acyclic e (Φ ∘ₗ E.toLinearMap)
    (fun x => by rw [hΦ, Units.smul_def, smul_eq_mul, IsUnit.val_inv_mul]) fun x hx =>
      acyclic x (hx.lift id fun y z ⟨h1, h2⟩ =>
        ⟨h1, fun h0 => h2 (by rw [hΦ, show Φ (Finsupp.single y 1) (e z) = 0 from h0, smul_zero])⟩)
  rw [LinearMap.coe_comp, LinearEquiv.coe_coe] at h
  exact (Bijective.of_comp_iff _ E.bijective).1 h

variable {R : Type*} [CommRing R] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {d : ℕ} {F : WindingFrame S d} {n : ℕ}

/-- The coefficients `φ` count triangles by the distinguished point, of index zero, without negative
multiplicities and without multiplicity before the last turn, and from each generator of the falling
longitude there is one such triangle to the generator of the cores beneath. -/
structure IsTriangleCount (F : WindingFrame S d) (n : ℕ)
    (φ : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower F.core → R) : Prop where
  /-- The triangles. -/
  exists_class : ∀ x v, φ x v ≠ 0 → ∃ (ψ : TriangleClass (torus (range ∘ F.lower))
    (torus (range ∘ F.wound (bumpShift n))) (torus (range ∘ F.core)) x.1
      (F.woundTheta (bumpShift n)) v.1) (g : S → ℤ),
    IsTriangleIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) (range ∘ F.core) ψ 0 ∧
    HS.IsTriangleDomain F.lower (F.wound (bumpShift n)) F.core x.1 (F.woundTheta (bumpShift n))
      v.1 g ∧
    HS.IsTriangleMultiplicities F.lower (F.wound (bumpShift n)) F.core ψ g ∧
    (∀ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core, 0 ≤ g p) ∧
    g (F.bumpPoint n 1) = 0
  /-- The one triangle. -/
  isUnit : ∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ → ∀ k, k + 1 < n → ∀ x v,
    x.1 = (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j)) →
      v.1 = (SymmetricProductSpace.mk fun j => F.core j (σ j)) → IsUnit (φ x v)

namespace IsTriangleCount

variable {φ : Gen F.lower (F.wound (bumpShift n)) → Gen F.lower F.core → R}
  {σ : Fin d → Circle} {k : ℕ} {x : Gen F.lower (F.wound (bumpShift n))} {v : Gen F.lower F.core}

/-- **The returning longitude.** -/
theorem eq_zero_of_returnTuple (h : IsTriangleCount F n φ) (hn : 3 ≤ n)
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k + 1 < n)
    (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j)) :
    φ x v = 0 := by
  by_contra h0
  obtain ⟨-, g, -, hg, -, hpos, h1⟩ := h.exists_class x v h0
  have hE : F.IsEdgeDomain n (F.returnTuple n σ k) (fun j => Circle.exp (F.thetaAngle j)) g :=
    isEdgeDomain_of_isTriangleDomain hx rfl hg hpos
  exact (hE.bumpPoint_ne_zero hn hσ hk (r' := 0) fun ε hε => by
    rw [thetaAngle, if_pos rfl, Circle.exp_zero]
    exact isPassed_one hε.1 n).2 h1

/-- **The first generator** leads to the one beneath it alone. -/
theorem eq_of_zero (h : IsTriangleCount F n φ) (hn : 3 ≤ n) {i₀ : Fin d} {A : C(S, Circle)}
    {c : Fin d → Circle} (hA : IsFrameAngle F i₀ A) (hc : IsLeastTuple F A c)
    (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n c 0 j))
    (h0 : φ x v ≠ 0) : v.1 = SymmetricProductSpace.mk fun j => F.core j (c j) := by
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨L, hL⟩ := exists_bandLifts hW
  obtain ⟨ψ, g, -, hg, hψ, hpos, h1⟩ := h.exists_class x v h0
  have h2 : -baseTurns F.s₀ F.μ Hb c ≤ -baseTurns F.s₀ F.μ Hb (torusParam F.core v.1) :=
    neg_baseTurns_le_coreGrading hn (by omega) hW hc.isCrossingTuple hx v.2 hg hψ hpos h1
  have h3 := mk_torusParam v.2.2
  have h4 : torusParam F.core v.1 = c := (hA.levelTurns_eq_zero_iff hL hc
    (mk_mem_torus_iff.1 (h3.symm ▸ v.2.1))).1 (Int.toNat_eq_zero.2 (by linarith))
  rw [← h3, h4]

/-- The triangles from the falling longitude have the same multiplicity on both sides of the first
turn of the returning one. -/
theorem exists_multiplicity (h : IsTriangleCount F n φ) (hn : 3 ≤ n)
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
    (h0 : φ x v ≠ 0) : ∃ (ψ : TriangleClass (torus (range ∘ F.lower))
      (torus (range ∘ F.wound (bumpShift n))) (torus (range ∘ F.core)) x.1
        (F.woundTheta (bumpShift n)) v.1) (m : ℤ),
      IsTriangleIndex (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) (range ∘ F.core) ψ 0 ∧
      IsTriangleMultiplicity (F.bumpPoint n 1) ψ 0 ∧
      IsTriangleMultiplicity (F.bumpPoint n (n - 2)) ψ m ∧
      IsTriangleMultiplicity (F.bumpPoint n (n - 1)) ψ m := by
  obtain ⟨ψ, g, hψ, hg, hψg, hpos, h1⟩ := h.exists_class x v h0
  have hE : F.IsEdgeDomain n (F.fallTuple n σ k) (fun j => Circle.exp (F.thetaAngle j)) g :=
    isEdgeDomain_of_isTriangleDomain hx rfl hg hpos
  have hm : ∀ {j}, j < n → IsTriangleMultiplicity (F.bumpPoint n j) ψ (g (F.bumpPoint n j)) :=
    fun hj => hψg _ (fun i hi => F.bumpPoint_notMem hj (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩))))
      (fun i hi => F.bumpPoint_notMem hj (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hi⟩))))
      fun i hi => F.bumpPoint_notMem hj (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ht, -⟩ := returnHeight_spec (n := m + 3) (v := (m + 1 : ℕ) + 1)
    ⟨by positivity, by push_cast; linarith⟩
  have h2 := F.sub_eq_of_bumpPoint (n := m + 3) (k := m + 1) (by omega) hE.continuousOn
    (hE.hasJump_zero hn hk hσ h1 ⟨ht.1.le, by linarith [ht.2, Real.pi_gt_three]⟩
      (F.wound_returnHeight_notMem (by omega)))
  refine ⟨ψ, g (F.bumpPoint (m + 3) (m + 1)), hψ, h1 ▸ hm (by omega), hm (by omega), ?_⟩
  rw [sub_eq_zero.1 h2]
  exact hm (by omega)

/-- **The chains of the falling longitude** are mapped bijectively. -/
theorem bijective (h : IsTriangleCount F n φ) (hn : 3 ≤ n) (hfar : F.HasFarData)
    (hadm : IsAdmissibleDiagram univ F.lower F.core {F.bumpPoint n 1}) {Y : Type*} [Finite Y]
    {ρ : Y → Gen F.lower F.core} (hρ : Injective ρ) {f : Y → Gen F.lower (F.wound (bumpShift n))}
    (hf : ∀ y, ∃ σ, IsCrossingTuple (range ∘ F.lower) F.core σ ∧ ∃ k, k + 1 < n ∧
      (f y).1 = (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j)) ∧
      (ρ y).1 = SymmetricProductSpace.mk fun j => F.core j (σ j))
    {Ψ : (Y →₀ R) →ₗ[R] (Y →₀ R)} (hΨ : ∀ y y', Ψ (Finsupp.single y 1) y' = φ (f y) (ρ y')) :
    Bijective Ψ := by
  choose σ hσ k hk hfσ hρσ using hf
  obtain ⟨Q, K, circ, lo, hi, ch, q, hfar, hQ, hK⟩ := hfar
  have hHK : Disjoint F.halfBands K := disjoint_left.2 fun x hx hxK => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hK j p (abs_le.2 hp.2) hxK
  refine bijective_of_acyclic_of_isUnit (Equiv.refl _) Ψ (fun y => ?_) fun y =>
    not_transGen_self_of_fall hfar hHK hQ hn hadm (e := σ) (fun y y' e => hρ (Subtype.ext ?_)) hσ
      (fun x z hx => ⟨hx.1, ?_⟩) y
  · rw [hΨ]
    exact h.isUnit (σ y) (hσ y) (k y) (hk y) _ _ (hfσ y) (hρσ y)
  · rw [hρσ, hρσ, e]
  · obtain ⟨-, g, -, hg, -, hpos, h1⟩ := h.exists_class (f x) (ρ z) (hΨ x z ▸ hx.2)
    rw [hfσ, hρσ] at hg
    exact ⟨k x, g, hk x, hg, hpos, h1⟩

end IsTriangleCount

end RefinedNotions

end
