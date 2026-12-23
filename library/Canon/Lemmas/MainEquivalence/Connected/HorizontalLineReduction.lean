import Canon.Lemmas.ClassicalLanglands.BunG.Assembly
import Canon.Lemmas.MainEquivalence.Borel.ParabolicRow
import Canon.Lemmas.MainEquivalence.Connected.HorizontalRow
import Canon.Lemmas.MainEquivalence.Separated.CosetReduction

/-!
# Reductions from horizontal lines

Let a bundle with connection on a curve over a field have, on a chart, a horizontal line with values
in the closed orbit of a line of a representation.  The points of the torsor where the line is the
given one are then a coset of the subgroup that keeps it, and their equations are stable under the
connection.  So the bundle has a horizontal reduction to this subgroup.

## Main results

* `MainEquivalence.derivation_mem_lineIdeal`: the equations are stable.
* `MainEquivalence.exists_reduction_of_isHorizontalLine`: the reduction.
-/

noncomputable section

universe u

open HopfAlgebra MvPolynomial TensorProduct WithConv RightComodule.IsAlgebraCoaction

namespace MainEquivalence

section Saturation

variable {k X σ : Type*} [CommRing k] [CommRing X] [Algebra k X]

/-- The functions that vanish where the row `u` is a non-zero multiple of the vector `o`. -/
def lineIdeal (u : σ → X) (o : σ) : Ideal X where
  carrier := {a | ∃ N : ℕ, u o ^ N * a ∈ Ideal.span (u '' {o}ᶜ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨N, ha⟩ ⟨M, hb⟩
    refine ⟨N + M, ?_⟩
    rw [show u o ^ (N + M) * (a + b) = u o ^ M * (u o ^ N * a) + u o ^ N * (u o ^ M * b) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)
  smul_mem' := by
    rintro r a ⟨N, ha⟩
    refine ⟨N, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ ha

/-- The functions that vanish where a horizontal line is a given one are stable. -/
theorem derivation_mem_lineIdeal {δ : Derivation k X X} {u : σ → X}
    (h : ∀ i j, u i * δ (u j) = u j * δ (u i)) {o : σ} {a : X} (ha : a ∈ lineIdeal u o) :
    δ a ∈ lineIdeal u o := by
  obtain ⟨N, ha⟩ := ha
  have key (b : X) (hb : b ∈ Ideal.span (u '' {o}ᶜ)) : u o * δ b ∈ Ideal.span (u '' {o}ᶜ) := by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      rw [h]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | smul r x hx h =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show u o * (r * δ x + x * δ r) = r * (u o * δ x) + u o * δ r * x by ring]
      exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ hx)
  refine ⟨N + 1, ?_⟩
  have h1 : (N : X) * u o ^ N = u o * (N * u o ^ (N - 1)) := by
    cases N with
    | zero => simp
    | succ N => rw [Nat.add_sub_cancel]; ring
  have h2 := sub_mem (key _ ha) (Ideal.mul_mem_left _ (N * δ (u o)) ha)
  rw [Derivation.leibniz, Derivation.leibniz_pow] at h2
  convert h2 using 1
  simp only [smul_eq_mul, nsmul_eq_mul]
  linear_combination a * δ (u o) * h1

end Saturation

section Torsor

variable {k H S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing S] [Algebra k S]
  {T : AffineTorsor k H S} {n : ℕ} {c : Fin n → Fin n → H}

/-- A row that is not zero has a value that is not zero at each point over the generic one. -/
theorem exists_apply_ne_zero (hc : FDComod.IsComatrix (k := k) c) {Ω : Type u} [Field Ω]
    [Algebra k Ω] {x : T.A →ₐ[k] Ω}
    (hx : Function.Injective fun s ↦ x (algebraMap S T.A s)) {u : Fin n → T.A} (hu : u ∈ T.rows c)
    (hu0 : u ≠ 0) : ∃ j, x (u j) ≠ 0 := by
  by_contra! h
  have := T.isTorsor.faithfullyFlat
  let _ : Algebra S Ω := (x.toRingHom.comp (algebraMap S T.A)).toAlgebra
  have : IsScalarTower k S Ω := .of_algebraMap_eq fun a ↦ by
    show _ = x (algebraMap S T.A (algebraMap k S a))
    rw [← IsScalarTower.algebraMap_apply, x.commutes]
  refine hu0 (funext fun j ↦ Algebra.TensorProduct.includeRight_injective (R := S) (A := Ω)
    (B := T.A) hx ?_)
  obtain ⟨z, hz⟩ := exists_apply_eq_mul (T := T)
    (x := ((Algebra.TensorProduct.includeLeft (S := S) (B := T.A)).restrictScalars k).comp x)
    (y := (Algebra.TensorProduct.includeRight (R := S) (A := Ω)).restrictScalars k)
    (fun s ↦ (AlgHom.commutes (Algebra.TensorProduct.includeLeft (R := S) (S := S) (A := Ω)
      (B := T.A)) s).trans (Algebra.TensorProduct.includeRight.commutes s).symm) j
    (Bialgebra.counitAlgHom k H) hc
  refine (hz u hu 0 (fun i ↦ ?_) j).trans ?_
  · simp [h]
  · simp

/-- A row at a translate of a point. -/
theorem act_apply_of_mem_rows {Ω : Type u} [CommRing Ω] [Algebra k Ω] (x : T.A →ₐ[k] Ω)
    (g : WithConv (H →ₐ[k] Ω)) {u : Fin n → T.A} (hu : u ∈ T.rows c) (j : Fin n) :
    T.isAlgebraCoaction.act x g (u j) = ∑ i, x (u i) * g.ofConv (c i j) := by
  rw [act_apply, (mem_equivariantRows _ _).1 hu j, map_sum]
  simp

end Torsor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands
open LanglandsSpectral (TorsorMapAlong)
open LanglandsStatement.ProjectiveLine (baseDerivation)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  (hA : IsField A.toBunPoint.algebra) {A₀ : Type u} [CommRing A₀] [Algebra k A₀]
  [IsDomain (A.toBunPoint.algebra ⊗[k] A₀)]
  {ι : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion ι.left]
  {r : AffineRestriction A.toBunPoint.torsor (prodChart ι A.toBunPoint.algebra)}
  {D : Derivation k A₀ A₀} (hD : D ≠ 0) {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
  (hd : A.connection.HasDerivation r δ) {n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c) {o : Fin n}

include hA hD hδ hd hc in
/-- **A horizontal line with values in a closed orbit gives a horizontal reduction** to the
subgroup that keeps a line of the orbit. -/
theorem exists_reduction_of_isHorizontalLine
    (ho : ∀ u : Fin n → k, u ≠ 0 → IsConeSpecialization k (c o) u →
      ∃ (t : k) (g : H →ₐ[k] k), u = fun j ↦ t * g (c o j))
    {u : Fin n → r.torsor.A} (hu : u ∈ r.torsor.rows c) (hu0 : u ≠ 0)
    (h : IsHorizontalLine k (c o) δ u) {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
    (hker : RingHom.ker (π : H →ₐ[k] H') = rowIdeal c o) :
    ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)))
      (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q A.toBunPoint.torsor),
      w.IsCompatible c' A.connection := by
  let S := A.toBunPoint.algebra ⊗[k] A₀
  let Ω := AlgebraicClosure (FractionRing S)
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := r.torsor.isTorsor.finitePresentation
  have := r.torsor.isTorsor.faithfullyFlat
  obtain ⟨y⟩ := Algebra.nonempty_algHom_of_finiteType Ω (Ω ⊗[S] r.torsor.A)
  let x₀ : r.torsor.A →ₐ[k] Ω :=
    (y.restrictScalars k).comp (Algebra.TensorProduct.includeRight.restrictScalars k)
  have hx₀ (s : S) : x₀ (algebraMap S r.torsor.A s) = algebraMap S Ω s :=
    (congrArg y (Algebra.TensorProduct.includeRight.commutes s)).trans
      ((y.restrictScalars S).commutes s)
  have hS : Function.Injective (algebraMap S Ω) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) Ω]
    exact (algebraMap (FractionRing S) Ω).injective.comp (IsFractionRing.injective S _)
  have hinj (x : r.torsor.A →ₐ[k] Ω) (hx : ∀ s, x (algebraMap S r.torsor.A s) = algebraMap S Ω s) :
      ∃ j, x (u j) ≠ 0 :=
    exists_apply_ne_zero hc (fun a b hab ↦ hS ((hx a).symm.trans (hab.trans (hx b)))) hu hu0
  obtain ⟨t, g, hg⟩ := exists_eq_mul_of_isConeSpecialization (Bialgebra.counitAlgHom k H) ho
    (h.1.trans (isConeSpecialization_comp _ x₀))
  have hg := congrFun hg
  have ht : t ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hinj x₀ hx₀
    exact hj (by rw [hg, zero_mul])
  let x := r.torsor.isAlgebraCoaction.act x₀ (toConv (g.comp (antipodeAlgHom k H)))
  have hxS (s : S) : x (algebraMap S r.torsor.A s) = algebraMap S Ω s :=
    (act_algebraMap _ r.torsor.isTorsor.isInvariantOver _ _ s).trans (hx₀ s)
  have hxu (i) : x (u i) = if o = i then t else 0 := by
    rw [act_apply_of_mem_rows _ _ hu]
    simp only [hg, mul_assoc, ← Finset.mul_sum]
    rw [← mul_boole, ← map_one g, ← map_zero g, ← apply_ite g, ← hc.sum_mul_antipode, map_sum]
    simp
  have hx (g' : WithConv (H →ₐ[k] Ω)) (j) :
      r.torsor.isAlgebraCoaction.act x g' (u j) = t * g'.ofConv (c o j) := by
    rw [act_apply_of_mem_rows _ _ hu]
    simp [hxu]
  refine exists_reduction_of_coset hA hD hδ hd hπ (I := lineIdeal u o)
    (fun a ↦ derivation_mem_lineIdeal h.2) (x := x)
    (fun a b hab ↦ hS ((hxS a).symm.trans (hab.trans (hxS b)))) fun g' ↦ ⟨fun hg' ↦ ?_, ?_⟩
  · have hk : ∀ a ∈ RingHom.ker (π : H →ₐ[k] H'), g'.ofConv a = 0 := by
      rw [hker]
      suffices rowIdeal c o ≤ RingHom.ker g'.ofConv from this
      refine Ideal.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      refine (mul_eq_zero_iff_left ht).1 ((hx g' j).symm.trans (hg' _ ⟨0, ?_⟩))
      rw [pow_zero, one_mul]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
    refine ⟨(Ideal.Quotient.liftₐ _ g'.ofConv hk).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom, ?_⟩
    refine congrArg toConv (AlgHom.ext fun a ↦ Eq.symm ?_)
    exact congrArg (Ideal.Quotient.liftₐ _ g'.ofConv hk)
      ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm_apply_apply (Ideal.Quotient.mk _ a))
  · rintro ⟨v, rfl⟩ a ⟨N, ha⟩
    set x' := r.torsor.isAlgebraCoaction.act x (toConv (v.comp (π : H →ₐ[k] H')))
    have h0 (j) (hj : j ≠ o) : x' (u j) = 0 := by
      have : (π : H →ₐ[k] H') (c o j) = 0 := hker.ge (mem_rowIdeal hj)
      rw [hx, WithConv.ofConv_toConv, AlgHom.comp_apply, this, map_zero, mul_zero]
    have h1 : Ideal.span (u '' {o}ᶜ) ≤ RingHom.ker x' := Ideal.span_le.2 <| by
      rintro _ ⟨j, hj, rfl⟩
      exact h0 j hj
    have h2 : x' (u o) ≠ 0 := by
      obtain ⟨j, hj⟩ := hinj x' fun s ↦
        (act_algebraMap _ r.torsor.isTorsor.isInvariantOver _ _ s).trans (hxS s)
      by_cases hjo : j = o
      · exact hjo ▸ hj
      · exact absurd (h0 j hjo) hj
    have h3 : x' (u o ^ N * a) = 0 := h1 ha
    rw [map_mul, map_pow] at h3
    exact (mul_eq_zero_iff_left (pow_ne_zero N h2)).1 h3

end MainEquivalence
