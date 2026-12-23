import Canon.Lemmas.MainEquivalence.Covectors.FrameForms
import Canon.Lemmas.MainEquivalence.Nilpotency.Power
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.MainEquivalence.Reduced.Evaluation

/-!
# Regular frames of a torsor on a curve

Two points of a torsor over the field of functions that are regular at a place differ by a point of
the group over the ring of the place. In a regular frame the lattice of an associated bundle is the
one of the vectors without poles. So a tangent vector of the group over the field of functions that
is integral in a regular frame at each place is a section of the adjoint bundle.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.IsRegularAt.inv_mul_mem`: regular frames
  differ by integral points.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.IsRegularAt.mem_lattice_iff`: lattices of
  associated bundles in regular frames.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_vertical`: sections of the adjoint
  bundle from tangent vectors.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

/-- Homomorphisms to a field with values in the ring of a place. -/
theorem AlgebraicSet.Place.exists_comp_eq {k F A : Type*} [Field k] [Field F] [Algebra k F]
    [CommRing A] [Algebra k A] {x : Place k F} {p : A →ₐ[k] F} (hp : ∀ a, p a ∈ x.ring) :
    ∃ q : A →ₐ[k] x.ring, (IsScalarTower.toAlgHom k x.ring F).comp q = p :=
  ⟨{ toFun := fun a ↦ ⟨p a, hp a⟩
     map_one' := Subtype.ext (map_one p)
     map_mul' := fun a b ↦ Subtype.ext (map_mul p a b)
     map_zero' := Subtype.ext (map_zero p)
     map_add' := fun a b ↦ Subtype.ext (map_add p a b)
     commutes' := fun c ↦ Subtype.ext (p.commutes c) }, rfl⟩

namespace HopfAlgebra.AffineTorsor

variable {k H F B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  [CommRing B] [Algebra k B] {P : AffineTorsor k H B} {x : Place k F}

/-- Points of a torsor without poles differ by a point of the group over the ring of the place. -/
theorem exists_act_eq_of_mem_ring {p q : P.A →ₐ[k] F} (hp : ∀ a, p a ∈ x.ring)
    (hq : ∀ a, q a ∈ x.ring) (hpq : ∀ b, p (algebraMap B P.A b) = q (algebraMap B P.A b)) :
    ∃ g ∈ integralPoints k H x, P.act p g = q := by
  obtain ⟨p, rfl⟩ := Place.exists_comp_eq hp
  obtain ⟨q, rfl⟩ := Place.exists_comp_eq hq
  obtain ⟨g, hg, -⟩ := P.existsUnique_act_eq p q fun b ↦ Subtype.ext (hpq b)
  exact ⟨_, ⟨g, rfl⟩, by rw [← P.comp_act, hg]⟩

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} {T : TwoChartTorsor H C k} {x : Place k F}
  {s : T.RationalPoint ψ} {g g' : Points k H F}

/-- **Regular points** differ by a point of the group over the ring of the place. -/
theorem IsRegularAt.inv_mul_mem (h : (s.act g).IsRegularAt x) (h' : (s.act g').IsRegularAt x) :
    g⁻¹ * g' ∈ integralPoints k H x := by
  have key {B : Type u} [CommRing B] [Algebra k B] {χ : B →ₐ[k] k ⊗[k] C.A} {Q : AffineTorsor k H B}
      (i : AffineTorsor.Hom χ Q T.P) (hi : ∀ a, (s.act g).eval (i.toAlgHom a) ∈ x.ring)
      (hi' : ∀ a, (s.act g').eval (i.toAlgHom a) ∈ x.ring) : g⁻¹ * g' ∈ integralPoints k H x := by
    obtain ⟨κ, hκ, he⟩ := AffineTorsor.exists_act_eq_of_mem_ring
      (p := (s.act g).eval.comp i.toAlgHom) (q := (s.act g').eval.comp i.toAlgHom) hi hi' fun b ↦ by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, i.map_algebraMap, eval_algebraMap,
          eval_algebraMap]
    have h1 : T.P.act s.eval (g * κ) = T.P.act s.eval g' := i.algHom_ext (fun a ↦ by
      rw [T.P.act_mul]
      refine Eq.trans ?_ (DFunLike.congr_fun he a)
      rw [← i.act_comp]
      rfl) fun b ↦ by rw [T.P.act_algebraMap, T.P.act_algebraMap]
    have h2 := (T.P.existsUnique_act_eq s.eval (T.P.act s.eval g') fun b ↦
      (T.P.act_algebraMap s.eval g' b).symm).unique h1 rfl
    rwa [← h2, inv_mul_cancel_left]
  rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
  · exact key T.ι₀ (h.1 hx) (h'.1 hx)
  · exact key T.ι₁ (h.2 hx) (h'.2 hx)

/-- A rational point as a frame of the torsor over the field of functions. -/
theorem exists_frame (s : T.RationalPoint ψ) : ∃ p : T.generic ψ →ₐ[k] F,
    p.comp (T.genericHom ψ).toAlgHom = s.eval ∧ ∀ r, p (algebraMap F (T.generic ψ) r) = r := by
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := (T.genericHom ψ).existsUnique_algHom s.eval (AlgHom.id k F)
    s.eval_algebraMap
  exact ⟨p, hp, DFunLike.congr_fun hp'⟩

variable [IsAlgClosed k] [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]
  (hψ : TwoChartCurve.IsFunctionField ψ)

include hψ

/-- **Lattices in regular frames**: the vectors without poles. -/
theorem IsRegularAt.mem_lattice_iff {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) (hs : s.IsRegularAt x) {p : T.generic ψ →ₐ[k] F}
    (hp : p.comp (T.genericHom ψ).toAlgHom = s.eval)
    (hp' : ∀ r, p (algebraMap F (T.generic ψ) r) = r) {v : T.Fibre ψ c} :
    v ∈ T.lattice ψ c x ↔ ∀ j, p ((v : (T.generic ψ).rows c).1 j) ∈ x.ring := by
  obtain ⟨e, he⟩ : ∃ e : T.Fibre ψ c ≃ₗ[F] Fin n → F,
      ∀ r : (T.generic ψ).rows c, e r = p ∘ (r : Fin n → T.generic ψ) :=
    AffineTorsor.exists_rows_equiv hp' hc
  have key {B : Type u} [CommRing B] [Algebra k B] {Q : AffineTorsor k H B}
      {w : Q.rows c → T.Fibre ψ c} (y : Q.A →ₐ[k] F)
      (hw : ∀ r, e (w r) = y ∘ (r : Fin n → Q.A)) (hy : ∀ a, y a ∈ x.ring) :
      v ∈ generatedLattice w x ↔ ∀ j, p ((v : (T.generic ψ).rows c).1 j) ∈ x.ring := by
    refine (Q.mem_generatedLattice_iff (g := 1) hc hw (by rwa [Q.act_one]) v).trans ?_
    rw [CellDatum.pointMatrix_one hc, Matrix.vecMul_one, he v]
    rfl
  have h (a) : p ((T.genericHom ψ).toAlgHom a) = s.eval a := DFunLike.congr_fun hp a
  rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
  · exact T.lattice_eq₀ hx ▸ key (p.comp (T.genericHom₀ ψ).toAlgHom) (fun r ↦ he _)
      fun a ↦ (h (T.ι₀.toAlgHom a)).symm ▸ hs.1 hx a
  · exact T.lattice_eq₁ hψ hc hx ▸ key (p.comp (T.genericHom₁ ψ).toAlgHom) (fun r ↦ he _)
      fun a ↦ (h (T.ι₁.toAlgHom a)).symm ▸ hs.2 hx a

variable [Algebra.FiniteType k H]

open HopfAlgebra.AffineTorsor in
/-- Tangent vectors integral in a regular frame are in the lattice of the adjoint bundle. -/
theorem IsRegularAt.mem_adjointLattice (hg : (s.act g).IsRegularAt x) {d : ℕ}
    {e : Module.Basis (Fin d) k (adjointComodule k H)} {p : T.generic ψ →ₐ[k] F}
    (hp : p.comp (T.genericHom ψ).toAlgHom = s.eval)
    (hp' : ∀ r, p (algebraMap F (T.generic ψ) r) = r) {v : (T.generic ψ).rows (adjointCoeff e)}
    {w : tangentSpace k H x.ring} (hw : adjointValue e p v =
      tangentAdjoint g (tangentBaseChange (IsScalarTower.toAlgHom k x.ring F) w)) :
    v ∈ T.lattice ψ (adjointCoeff e) x := by
  let φ : x.ring →ₐ[k] F := IsScalarTower.toAlgHom k x.ring F
  have h₁ : adjointValue e ((T.generic ψ).act p g) v = tangentBaseChange φ w := by
    rw [← tangentAdjoint_inv_tangentAdjoint g (adjointValue e ((T.generic ψ).act p g) v),
      ← tangentAdjoint_inv_tangentAdjoint g (tangentBaseChange φ w), ← hw]
    exact congrArg _ (adjointValue_act e p g v)
  refine (hg.mem_lattice_iff hψ (FDComod.isComatrix_coeff _ e).transpose_antipode
    (p := (T.generic ψ).act p g) ?_ fun r ↦ ?_).2 fun j ↦ ?_
  · rw [(T.genericHom ψ).act_comp, hp]
    rfl
  · exact ((T.generic ψ).act_algebraMap p g r).trans (hp' r)
  · obtain ⟨z, hz, -⟩ := exists_formOfRow_eq e (δ := w.1) fun a b ↦ by
      rw [w.2, Algebra.smul_def, Algebra.smul_def, mul_comm (w.1 a)]
    have h₂ : (φ ∘ z) = fun j ↦ (T.generic ψ).act p g ((v : (T.generic ψ).rows _).1 j) := by
      refine formOfRow_injective e ((comp_formOfRow e φ z).symm.trans ?_)
      exact (congrArg (φ.toLinearMap ∘ₗ ·) hz).trans
        ((congrArg Subtype.val h₁).symm.trans (comp_formOfRow e _ _))
    rw [← congrFun h₂ j]
    exact (z j).2

open HopfAlgebra.AffineTorsor in
/-- **Sections of the adjoint bundle in regular frames**: a tangent vector that is integral in a
regular frame at each place is the value of a vertical derivation that extends to both charts. -/
theorem exists_vertical (s : T.RationalPoint ψ) {u : tangentSpace k H F}
    (hu : ∀ x : Place k F, ∃ g, (s.act g).IsRegularAt x ∧ ∃ v : tangentSpace k H x.ring,
      tangentAdjoint g (tangentBaseChange (IsScalarTower.toAlgHom k x.ring F) v) = u) :
    ∃ κ : T.P.vertical, verticalValue s.eval κ = u ∧
      (∃ κ₀ : T.P₀.vertical, ∀ a, κ.1 (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (κ₀.1 a)) ∧
        ∃ κ₁ : T.P₁.vertical, ∀ a, κ.1 (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (κ₁.1 a) := by
  let e := Module.finBasis k (adjointComodule k H)
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨p, hp, hp'⟩ := s.exists_frame
  obtain ⟨v, rfl⟩ := (bijective_adjointValue e hp').2 u
  have hv (x : Place k F) : v ∈ T.lattice ψ (adjointCoeff e) x := by
    obtain ⟨g, hg, w, hw⟩ := hu x
    exact hg.mem_adjointLattice hψ hp hp' hw.symm
  obtain ⟨v₀, hv₀⟩ := (T.mem_range_toFibre₀_iff hψ hc v).2 fun x _ ↦ hv x
  obtain ⟨v₁, hv₁⟩ := (T.mem_range_toFibre₁_iff hψ hc v).2 fun x _ ↦ hv x
  have h₁ : T.ι₁.mapRows v₁ = T.ι₀.mapRows v₀ := T.toFibre_injective hψ hc (hv₁.trans hv₀.symm)
  refine ⟨rowsEquivVertical e T.P (T.ι₀.mapRows v₀), ?_,
    ⟨rowsEquivVertical e _ v₀, T.ι₀.rowsEquivVertical_mapRows e v₀⟩,
    ⟨rowsEquivVertical e _ v₁, fun a ↦ ?_⟩⟩
  · have h₂ : (T.genericHom ψ).mapRows (T.ι₀.mapRows v₀) = v := hv₀
    rw [← h₂, adjointValue_mapRows, hp]
    exact congrArg (adjointValue e s.eval) ((rowsEquivVertical e T.P).symm_apply_apply _)
  · rw [← h₁]
    exact T.ι₁.rowsEquivVertical_mapRows e v₁ a

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

end
