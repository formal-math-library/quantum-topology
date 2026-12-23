import Canon.Comodule.Forgetful
import Canon.Lemmas.MainEquivalence.Kernels.MovedPoints
import Canon.Lemmas.SatakeTheory.Unique.CentralCharacters

/-!
# The characters of the centre permute the points

Let the maps between values of a monoidal functor on the representations of a connected reductive
group be families of maps over a set of points.  Simple representations permute the points, and the
permutation depends only on the character by which the centre of the group acts.

## Main results

* `CategoryTheory.PointValues.moves.eq_of_hom`: objects with a nonzero map permute points alike.
* `MainEquivalence.exists_pointDegrees`: the characters of the centre permute the points.
-/

noncomputable section

universe u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory

namespace CategoryTheory.PointValues

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] {𝒜 : Type u₂}
  [Category.{v₂} 𝒜] [MonoidalCategory 𝒜] [Preadditive 𝒜] [MonoidalPreadditive C] {G : C ⥤ 𝒜}
  [G.Monoidal] {B : Type*} {v : PointValues G B} {γ γ' : Equiv.Perm B}

/-- Objects with a nonzero map permute the points in the same way. -/
theorem moves.eq_of_hom {X X' : C} (h : v.moves γ X) (h' : v.moves γ' X') {f : X ⟶ X'}
    (hf : f ≠ 0) : γ = γ' := by
  classical
  refine Equiv.ext fun b => by_contra fun hn => hf ?_
  have h₁ := v.productValues_naturality b f (Pi.single (γ' b) (𝟙 (𝟙_ C)))
  rw [h.productValues, h'.productValues, Pi.single_eq_same, Pi.single_eq_of_ne hn] at h₁
  rw [← cancel_epi (ρ_ X).hom, ← rightUnitor_naturality]
  simpa using (h₁ =≫ (ρ_ X').hom).symm

/-- Sums of objects that permute the points in the same way. -/
theorem moves_of_sum {X : C} {n : ℕ} {S : Fin n → C} (i : ∀ l, S l ⟶ X) (p : ∀ l, X ⟶ S l)
    (hip : ∑ l, p l ≫ i l = 𝟙 X) (h : ∀ l, i l ≠ 0 → v.moves γ (S l)) : v.moves γ X :=
  fun {Y Z} f b => by
    have h₁ (g : B → (Y ⟶ Z)) : v.productValues X g b = X ◁ g (γ b) := by
      rw [← Category.id_comp (v.productValues X g b), ← Category.id_comp (X ◁ g (γ b)),
        ← id_whiskerRight, ← hip, sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [comp_whiskerRight, Category.assoc, Category.assoc, ← productValues_naturality,
        ← whisker_exchange]
      by_cases hl : i l = 0
      · simp [hl]
      · rw [moves.productValues (h l hl)]
    have h₂ := h₁ (v.values Y Z f)
    rwa [productValues, AddEquiv.symm_apply_apply] at h₂

end CategoryTheory.PointValues

namespace MainEquivalence

variable {k L : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing L] [HopfAlgebra k L]
  [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)] (hL : IsReductive k L)
  {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Preadditive 𝒜] [MonoidalCategory 𝒜] [MonoidalPreadditive 𝒜]
  {G : FDComod k L ⥤ 𝒜} [G.Monoidal] {B : Type*} (v : PointValues G B)

include hL in
/-- **The characters of the centre permute the points.** -/
theorem exists_pointDegrees : ∃ (Γ : Type) (_ : AddCommGroup Γ) (ψ : L →ₐc[k] AddMonoidAlgebra k Γ)
    (φ : Γ → Equiv.Perm B), LanglandsStatement.IsCentreInclusion ψ ∧
      (∀ γ γ', φ (γ + γ') = φ γ * φ γ') ∧
        ∀ γ V, FDComod.weightSpace ψ V γ = ⊤ → v.moves (φ γ) V := by
  have := hL.isSemisimple_comod
  obtain ⟨Γ, _, ψ, hψ⟩ : ∃ (Γ : Type) (_ : AddCommGroup Γ) (ψ : L →ₐc[k] AddMonoidAlgebra k Γ),
      LanglandsStatement.IsCentreInclusion ψ := by
    obtain ⟨I, hI, hc⟩ := exists_isCenterPair_center k L
    have := hI
    have h : RingHom.ker ((Bialgebra.Quotient.mkBialgHom I : L →ₐc[k] L ⧸ I) : L →ₐ[k] L ⧸ I) = I :=
      Ideal.mk_ker
    obtain ⟨ι, _, _, n, e, -⟩ := exists_centralCharacters hL (i := Bialgebra.Quotient.mkBialgHom I)
      ⟨Ideal.Quotient.mk_surjective, h.symm ▸ ⟨hI, hc⟩⟩
    let ψ : L →ₐc[k] AddMonoidAlgebra k (∀ j, ZMod (n j)) :=
      (e.symm : L ⧸ I →ₐc[k] _).comp (Bialgebra.Quotient.mkBialgHom I)
    have h' : RingHom.ker (ψ : L →ₐ[k] AddMonoidAlgebra k (∀ j, ZMod (n j))) = I :=
      (Ideal.ext fun a => e.symm.map_eq_zero_iff).trans h
    exact ⟨∀ j, ZMod (n j), inferInstance, ψ, e.symm.surjective.comp Ideal.Quotient.mk_surjective,
      h'.symm ▸ ⟨hI, hc⟩⟩
  have : TensorCat.IsLocallyFinite k (FDComod k L) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have hC (V : FDComod k L) : ∃ V', Nonempty (ExactPairing V V') := by
    let _ := (FDComod.nonempty_hasRightDual V).some
    exact ⟨Vᘁ, ⟨HasRightDual.exact⟩⟩
  have : IsMulCommutative v.degrees := Subgroup.isMulCommutative_closure
    fun γ ⟨V, _, hV⟩ γ' ⟨W, _, hW⟩ => v.mul_comm_of_moves k hC hV hW
  let _ : CommGroup v.degrees := { mul_comm := mul_comm' }
  have hp (V : FDComod k L) (_ : Simple V) : ∃ γ : v.degrees, v.moves γ.1 V := by
    obtain ⟨γ, hγ⟩ := v.exists_moves k hC V
    exact ⟨⟨γ, Subgroup.subset_closure ⟨V, ‹_›, hγ⟩⟩, hγ⟩
  choose! p hp using hp
  have hmul (U V W : FDComod k L) (hU : Simple U) (hV : Simple V) (hW : Simple W) (f : U ⟶ V ⊗ W)
      (hf : f ≠ 0) : p U = p V * p W := by
    have h : v.moves (p W * p V) (V ⊗ W) := PointValues.moves.tensor (hp V hV) (hp W hW)
    rw [mul_comm]
    exact Subtype.ext (PointValues.moves.eq_of_hom (hp U hU) h hf)
  obtain ⟨m, hm⟩ := exists_hom_of_multiplicative (fun V _ => Group.isUnit (p V)) hmul hψ
  let g (γ : Γ) : GroupLike k (AddMonoidAlgebra k Γ) :=
    ⟨.single γ 1, AddMonoidAlgebra.isGroupLikeElem_single_one γ⟩
  refine ⟨Γ, inferInstance, ψ, fun γ => m (g γ), hψ, fun γ γ' => ?_, fun γ V hV => ?_⟩
  · have h : g (γ + γ') = g γ * g γ' := GroupLike.val_injective (by
      simp [g, AddMonoidAlgebra.single_mul_single])
    exact congrArg Subtype.val ((congrArg m h).trans (map_mul m _ _))
  · obtain ⟨n, S, i, q, hS, hiq⟩ := exists_simple_sum V
    refine PointValues.moves_of_sum i q hiq fun l hl => ?_
    have := hS l
    obtain ⟨x, hx⟩ := exists_actsByCharacter hψ (S l)
    have hV' : ActsByCharacter ψ V (g γ).val := fun w =>
      FDComod.mem_weightSpace.1 (hV ▸ Submodule.mem_top : w ∈ FDComod.weightSpace ψ V γ)
    obtain rfl := hx.eq_of_hom hV' hl
    have h : v.moves (p (S l)) (S l) := hp (S l) (hS l)
    rwa [← hm (S l) (hS l) (g γ) hx] at h

end MainEquivalence
