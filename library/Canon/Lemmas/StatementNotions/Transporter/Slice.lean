/-
Every slice of the regular coadjoint orbits is parametrised by a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Descent
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.Semisimple
import Canon.Lemmas.StatementNotions.RegularSlice.Kostant
import Canon.Lemmas.StatementNotions.Transporter.Value

/-!
# Slices of the regular orbits and the Kostant slice

A slice of the regular coadjoint orbits maps to a Kostant slice by the values of the invariant
functions.  This map is onto, as both meet all regular orbits, and it is injective over the generic
orbits, which are determined by the values of the invariants.  So it has a polynomial inverse.

## Main results

* `StatementNotions.exists_leftInverse`: a polynomial map that is onto and generically injective has a
  polynomial inverse.
* `StatementNotions.exists_eq_range_killingForm`: the points of a slice as a polynomial family of
  conjugates of the points of a Kostant slice.
-/

noncomputable section

open FurtherTheory FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection HopfAlgebra
  LieAlgebra Module WithConv

namespace StatementNotions

section Inverse

variable {k V W : Type*} [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

omit [CharZero k] in
private theorem finiteType_functionRing : Algebra.FiniteType k (FunctionRing k V) :=
  .equiv inferInstance (FunctionRing.coordEquiv (finBasis k V))

/-- A polynomial map between vector spaces that is onto and injective outside the zeros of a
function has a polynomial inverse. -/
theorem exists_leftInverse {π : W → V} (hπ : IsPolynomialMap k π) (hs : Function.Surjective π)
    {δ : V → k} (hδ : δ ∈ polynomialFunctions k V) (hδ0 : δ ≠ 0)
    (hinj : ∀ w w', π w = π w' → δ (π w) ≠ 0 → w = w') :
    ∃ σ : V → W, IsPolynomialMap k σ ∧ Function.LeftInverse σ π := by
  have := finiteType_functionRing (k := k) (V := V)
  have := finiteType_functionRing (k := k) (V := W)
  let φ : FunctionRing k V →ₐ[k] FunctionRing k W :=
    { toFun := fun p ↦ ⟨fun w ↦ p (π w), hπ.comp_mem p.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hpt (x : FunctionRing k W →ₐ[k] k) : ∃ w, x = evalAt w :=
    ((finBasis k W).exists_eq_eval_polynomialFunctions x).imp fun _ h ↦ AlgHom.ext h
  have hpt' (x : FunctionRing k V →ₐ[k] k) : ∃ w, x = (evalAt w).comp φ := by
    obtain ⟨v, hv⟩ := (finBasis k V).exists_eq_eval_polynomialFunctions x
    obtain ⟨w, rfl⟩ := hs v
    exact ⟨w, AlgHom.ext hv⟩
  have key (l : Dual k W) : FunctionRing.linear k W l ∈ φ.range := by
    refine mem_range_of_forall_eq (δ := ⟨δ, hδ⟩) (fun p q h ↦ FunctionRing.ext fun v ↦ ?_)
      (fun h ↦ hδ0 (congrArg Subtype.val h)) (fun y _ ↦ ?_) (fun a ha y hy ↦ ?_)
      fun x x' hx h0 ↦ ?_
    · obtain ⟨w, rfl⟩ := hs v
      exact congrFun (congrArg Subtype.val h) w
    · obtain ⟨w, rfl⟩ := hpt' y
      exact ⟨_, rfl⟩
    · obtain ⟨w, rfl⟩ := hpt' y
      exact ha (evalAt w) hy
    · obtain ⟨w, rfl⟩ := hpt x
      obtain ⟨w', rfl⟩ := hpt x'
      rw [hinj w w' (sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff k _).1 fun l ↦ by
        rw [map_sub, sub_eq_zero]
        exact AlgHom.congr_fun hx (FunctionRing.linear k V l))) h0]
  refine ⟨Function.surjInv hs, fun l ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨p, hp⟩ := key l
    convert p.2 using 1
    exact funext fun v ↦ (congrFun (congrArg Subtype.val hp.symm) _).trans
      (congrArg p (Function.surjInv_eq hs v))
  · refine sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff k _).1 fun l ↦ ?_)
    obtain ⟨p, hp⟩ := key l
    have h (w) : l w = p (π w) := congrFun (congrArg Subtype.val hp.symm) w
    rw [map_sub, h, h, Function.surjInv_eq hs, sub_self]

end Inverse

variable {G : ComplexAlgebraicGroup} [ConnectedSpace (PrimeSpectrum G.functions)]
  [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}

omit [ConnectedSpace (PrimeSpectrum G.functions)] in
/-- The points of a Kostant slice represent regular forms. -/
theorem isRegularForm_killingForm_add (t : IsSl2Triple h e f)
    (he : finrank ℂ (LinearMap.ker (ad ℂ G.LieAlg e)) = rank ℂ G.LieAlg) {v : G.LieAlg}
    (hv : ⁅f, v⁆ = 0) : IsRegularForm (killingVector.symm (e + v)) := fun ν ↦ by
  have h1 := finrank_orbitTangent_add ν
  have h2 := finrank_orbitTangent_add (killingVector.symm (e + v))
  have h3 := rank_le_finrank_ker_ad ℂ (killingVector ν)
  have h4 := (ad ℂ G.LieAlg (e + v) : Module.End ℂ G.LieAlg).finrank_range_add_finrank_ker
  have h5 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.ker (ad ℂ G.LieAlg f))
    (LinearMap.range (ad ℂ G.LieAlg (e + v)))
  have h6 : LinearMap.ker (ad ℂ G.LieAlg f) ⊔ LinearMap.range (ad ℂ G.LieAlg (e + v)) = ⊤ :=
    (Submodule.codisjoint_iff_exists_add_eq.2 fun y ↦ by
      obtain ⟨a, x, ha, rfl⟩ := exists_add_lie_lie ℂ t hv y
      exact ⟨a, _, ha, ⟨⁅f, x⁆, rfl⟩, rfl⟩).eq_top
  rw [h6, finrank_top, finrank_ker_ad_eq (K := ℂ) t, he] at h5
  rw [LinearEquiv.apply_symm_apply] at h2
  omega

/-- **The points of a slice of the regular orbits** are a polynomial family, parametrised by a
Kostant slice, of conjugates of the points of the latter. -/
theorem exists_eq_range_killingForm {S : AffineSubspace ℂ (Dual ℂ G.LieAlg)} (hS : IsRegularSlice S)
    (t : IsSl2Triple h e f)
    (he : finrank ℂ (LinearMap.ker (ad ℂ G.LieAlg e)) = rank ℂ G.LieAlg) :
    ∃ κ : LinearMap.ker (ad ℂ G.LieAlg f) → G.LieAlg, IsPolynomialMap ℂ κ ∧
      (∀ v : LinearMap.ker (ad ℂ G.LieAlg f),
        ∃ g, lieAdjointRepresentation ℂ G.functions g (e + v) = κ v) ∧
          (S : Set (Dual ℂ G.LieAlg)) = Set.range fun v ↦ killingForm ℂ G.LieAlg (κ v) := by
  -- every point of the Kostant slice is conjugate to exactly one point of the slice
  have hmeet (v : G.LieAlg) (hv : ⁅f, v⁆ = 0) : ∃! σ, σ ∈ S ∧
      ∃ g, lieAdjointRepresentation ℂ G.functions g (e + v) = killingVector σ := by
    obtain ⟨σ, hσ, -⟩ := hS _ (isRegularForm_killingForm_add t he hv)
    have h (σ') : (∃ g, lieAdjointRepresentation ℂ G.functions g (e + v) = killingVector σ') ↔
        σ' ∈ coadjointOrbit (killingVector.symm (e + v)) := by
      constructor
      · rintro ⟨g, hg⟩
        refine ⟨(g⁻¹).ofConv, killingVector.injective ?_⟩
        rw [killingVector_comp_adjoint, toConv_ofConv, inv_inv, LinearEquiv.apply_symm_apply, hg]
      · rintro ⟨g, rfl⟩
        exact ⟨(toConv g)⁻¹, by rw [killingVector_comp_adjoint, LinearEquiv.apply_symm_apply]⟩
    exact ⟨σ, (hσ.ge rfl).imp id (h σ).2, fun σ' h' ↦ hσ.le ⟨h'.1, (h σ').1 h'.2⟩⟩
  choose! σ hσ hσu using hmeet
  -- the values of the invariants, as a map to the Kostant slice
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∈ S := ⟨_, (hσ 0 (lie_zero f)).1⟩
  let N := LinearMap.ker (ad ℂ G.LieAlg f)
  choose π hπ using fun w : S.direction ↦ (existsUnique_slice t he (killingVector (w + x₀))).exists
  let π' (w : S.direction) : N := ⟨π w, (hπ w).1⟩
  have hpoly : IsPolynomialMap ℂ π' := fun l ↦ by
    obtain ⟨l', hl'⟩ := l.exists_extend
    obtain ⟨P, ⟨hP, hPl⟩, -⟩ :=
      existsUnique_invariant t he (q := l') (Algebra.subset_adjoin ⟨l', rfl⟩)
    have h1 := ((isPolynomialMap_linear killingVector.toLinearMap).comp
      ((isPolynomialMap_linear S.direction.subtype).add (isPolynomialMap_const x₀))).comp_mem hP.1
    convert h1 using 1
    ext w
    exact (LinearMap.congr_fun hl' (π' w)).symm.trans ((hPl _ (hπ w).1).symm.trans ((hπ w).2 P hP))
  let τ (v : N) : S.direction := ⟨σ v - x₀, S.vsub_mem_direction (hσ v v.2).1 hx₀⟩
  have hτ (v : N) : (τ v : Dual ℂ G.LieAlg) + x₀ = σ v := sub_add_cancel _ _
  have hπτ (v : N) : π' (τ v) = v := by
    obtain ⟨g, hg⟩ := (hσ v v.2).2
    refine Subtype.ext ((existsUnique_slice t he (killingVector (τ v + x₀))).unique (hπ _)
      ⟨v.2, fun P hP ↦ ?_⟩)
    rw [hτ, ← hg, hP.2]
  obtain ⟨δ, hδ, hδ0, hgen⟩ := exists_invariant_generic_of_isSemisimple ℂ G.functions
  have hτπ (w) (hw : δ (e + π' w) ≠ 0) : τ (π' w) = w := by
    refine Subtype.ext (sub_eq_iff_eq_add.2 (hσu _ (hπ w).1 _ ⟨?_, ?_⟩).symm)
    · exact S.vadd_mem_of_mem_direction w.2 hx₀
    · exact (hgen _ hw).1 _ fun P hP ↦ (hπ w).2 P hP
  obtain ⟨τ', hτ', h'⟩ := exists_leftInverse hpoly (fun v ↦ ⟨_, hπτ v⟩)
    (δ := fun v : N ↦ δ (e + v))
    (((isPolynomialMap_const e).add (isPolynomialMap_linear N.subtype)).comp_mem hδ.1) (fun h0 ↦ by
      refine hδ0 (funext fun x ↦ ?_)
      obtain ⟨s, ⟨hs, h1⟩, -⟩ := existsUnique_slice t he x
      exact (h1 δ hδ).symm.trans (congrFun h0 ⟨s, hs⟩))
    fun w w' hww' h0 ↦ by rw [← hτπ w h0, hww', hτπ w' (hww' ▸ h0)]
  refine ⟨fun v ↦ killingVector (τ' v + x₀), ?_, fun v ↦ ?_, ?_⟩
  · exact (isPolynomialMap_linear killingVector.toLinearMap).comp
      (((isPolynomialMap_linear S.direction.subtype).comp hτ').add (isPolynomialMap_const x₀))
  · obtain ⟨g, hg⟩ := (hσ v v.2).2
    exact ⟨g, by rw [hg, ← hτ, ← h' (τ v), hπτ]⟩
  · have hν (ν : Dual ℂ G.LieAlg) : killingForm ℂ G.LieAlg (killingVector ν) = ν :=
      LinearMap.ext (killingForm_killingVector ν)
    ext ν
    simp only [hν, Set.mem_range, SetLike.mem_coe]
    refine ⟨fun hν ↦ ⟨π' ⟨ν - x₀, S.vsub_mem_direction hν hx₀⟩, ?_⟩, ?_⟩
    · rw [h', sub_add_cancel]
    · rintro ⟨v, rfl⟩
      exact S.vadd_mem_of_mem_direction (τ' v).2 hx₀

end StatementNotions
