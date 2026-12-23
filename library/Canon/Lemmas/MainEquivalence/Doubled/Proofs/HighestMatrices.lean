import Canon.Lemmas.MainEquivalence.Doubled.BlockLevi
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.ExteriorParts

/-!
# Matrices as a highest part

Let `M` be a Levi subgroup of a connected reductive group `G`. An irreducible representation of `M`
is the highest part of a representation of `G` if its highest weight is dominant for `G`. So the
matrices are such a part: they are a representation of a Levi subgroup with two equal blocks in a
group of type `A`, and their highest weight is the sum of all simple roots.

## Main results

* `MainEquivalence.IsTypeA.isDominantWeight_sum`: the sum of the simple roots is dominant.
* `MainEquivalence.HighestPart.exists_functor_obj_iso_of_isHighestWeight`: irreducible
  representations with dominant highest weights.
* `MainEquivalence.DoubledGroup.IsBlockLevi.exists_functor_obj_iso`: the matrices.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod SatakeTheory.Parabolic

namespace MainEquivalence

/-- The sums of the columns of the Cartan matrix of type `A` are not negative. -/
private theorem sum_cartanMatrix_nonneg {n : ℕ} (j : Fin n) : 0 ≤ ∑ i, CartanMatrix.A n i j := by
  have h (i : Fin n) : (if i = j then 2 else 0) - (if (i : ℕ) + 1 = j then 1 else 0) -
      (if (j : ℕ) + 1 = i then 1 else 0) ≤ CartanMatrix.A n i j := by
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => h i)
  have h₁ : (Finset.univ.filter fun i : Fin n => (i : ℕ) + 1 = j).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by simp at ha hb; omega
  have h₂ : (Finset.univ.filter fun i : Fin n => (j : ℕ) + 1 = i).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by simp at ha hb; omega
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_boole]
  omega

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

section Parts

variable {H X : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X} {l m : X →+ ℤ}

/-- A one-parameter group is trivial on the roots of a Levi subgroup that centralises it. -/
theorem apply_eq_zero_of_fixedIdeal_le
    (h : fixedIdeal (innerAction T.torus) m ≤ fixedIdeal (innerAction T.torus) l) {α : X}
    (hα : α ∈ T.positiveRoots) (hl : l α = 0) : m α = 0 := by
  by_contra hm
  obtain ⟨ξ, ⟨h₁, -⟩, h₀⟩ := (Submodule.ne_bot_iff _).1 hα.2
  have hξ := T.mem_weightSpace_iff_forall_lie.1 h₁
  have h₂ := (mem_idealLie_fixedIdeal (innerAction T.torus) l).2 fun x hx a ha =>
    toForm_eq_zero_of_weight hξ (by rintro rfl; exact hx hl) ha
  refine h₀ (PointDerivation.ext fun a => LinearMap.congr_fun
    (linearMap_ext_grading (innerAction T.torus) (f := PointDerivation.toForm k H ξ) (g := 0)
      fun x a ha => ?_) a)
  rcases eq_or_ne x α with rfl | hx
  · exact (mem_idealLie_fixedIdeal (innerAction T.torus) m).1 (fun a ha => h₂ a (h ha)) x hm a ha
  · exact toForm_eq_zero_of_weight hξ hx ha

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **The sum of the simple roots** of a group of type `A` is dominant. -/
theorem IsTypeA.isDominantWeight_sum {P : Pinning k H X} {n : ℕ} {α : Fin n → X}
    (hA : IsTypeA P α) : P.IsDominantWeight (∑ i, α i) := by
  obtain ⟨κ, _, R, -, _, ⟨G⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, -, hb, hR, -⟩ := G.exists_triangularFrame_borelLie
  refine (BorelTorus.isDominantWeight_iff hb hR).2 fun i hi => ?_
  obtain ⟨j, hj⟩ : R.root i ∈ Set.range α := by
    rw [hA.range_eq, ← hb.image_support]
    exact ⟨i, hi, rfl⟩
  have hc := hb.isCoroot i
  rw [← hj] at hc
  have h : R.coroot' i (∑ l, α l) = ∑ l, CartanMatrix.A n l j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => hA.coroot_apply l j _ hc
  exact h ▸ sum_cartanMatrix_nonneg j

/-- **Irreducible representations of a Levi subgroup are highest parts** if their highest weights
are dominant for the group. -/
theorem HighestPart.exists_functor_obj_iso_of_isHighestWeight {A L : Type u} [CommRing A]
    [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L] {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
    {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hl : T.IsDominant l)
    (hD : IsLeviDatum T.torus l π ι ρ ζ)
    (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
    {T' : BorelTorus k L X} (hT : T'.torus.comp (ι.comp π) = T.torus)
    (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) {μ : X}
    (hμ : T.IsDominantWeight μ) {J : FDComod.{u, u} k L} [Simple J]
    (hJ : T'.IsHighestWeight J μ) : ∃ W, Nonempty (D.functor.obj W ≅ J) := by
  obtain ⟨κ, _, R, -, _, ⟨G⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus
      hH hξ
  obtain ⟨V, _, hV⟩ := BorelTorus.exists_simple_isHighestWeight G hμ
  obtain ⟨_, h⟩ := (D.isHighestWeight_functor_obj hH hl hD hT hpos hV
    (levelRepresentations_of_isHighestWeight hH hl hV)).2.1 rfl
  have hL := hD.isReductive hH
  have := hD.connectedSpace
  have := hD.finiteType
  obtain ⟨κ', _, R', -, _, ⟨G'⟩⟩ := hL.exists_rootDecomposition T'.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T'.torus_surjective T'.isMaximalTorus
      hL hξ
  exact ⟨_, (BorelTorus.nonempty_iso_iff G' h hJ).2 rfl⟩

end Parts

variable {H Hd H' Hd₂ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing Hd] [HopfAlgebra k Hd]
  [CommRing H'] [HopfAlgebra k H'] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ Λ₂ Z : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] [AddCommGroup Z]
  [Module.Free ℤ Z] [Module.Finite ℤ Z] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {P' : Pinning k H' Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {m : Module.Dual ℤ Λ₂ →+ ℤ}

/-- **The matrices are the highest part** of a representation of the group with the two blocks. -/
theorem DoubledGroup.IsBlockLevi.exists_functor_obj_iso {hGd₂ : IsReductive k Hd₂}
    {hm : Pd₂.IsDominant m} {M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm)} {n : ℕ}
    {β : Fin n → Module.Dual ℤ Λ} {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂}
    (hM : M.IsBlockLevi Pd₂ m β β') {l : Module.Dual ℤ Λ₂ →+ ℤ} (hl : Pd₂.IsDominant l)
    {A : Type u} [CommRing A] [HopfAlgebra k A] {π : Hd₂ →ₐc[k] A}
    {ι : A →ₐc[k] Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m}
    {ρ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] A}
    {ζ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD : IsLeviDatum Pd₂.torus l π ι ρ ζ)
    (hι : ι.comp π = Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd₂.torus) m))
    (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd₂.torus) (ι.comp π))
    {J : FDComod.{u, u} k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m)} [Simple J]
    (hJ : (leviPinning hGd₂ Pd₂ hm).toBorelTorus.IsHighestWeight J (∑ i, β' i)) :
    ∃ W, Nonempty (D.functor.obj W ≅ J) := by
  have h : fixedIdeal (innerAction Pd₂.torus) l = fixedIdeal (innerAction Pd₂.torus) m := by
    rw [← hD.ker_comp_eq, hι]
    exact Ideal.mk_ker
  refine D.exists_functor_obj_iso_of_isHighestWeight hGd₂ hl hD
    (T' := (leviPinning hGd₂ Pd₂ hm).toBorelTorus) (by rw [hι]; rfl) ?_
    (hM.isTypeA'.isDominantWeight_sum hGd₂) hJ
  exact (positiveRoots_leviBorelTorus hGd₂ Pd₂.toBorelTorus m).trans (Set.ext fun α =>
    and_congr_right fun hα => ⟨apply_eq_zero_of_fixedIdeal_le h.le hα,
      apply_eq_zero_of_fixedIdeal_le h.ge hα⟩)

end MainEquivalence

end
