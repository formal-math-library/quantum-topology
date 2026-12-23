import Canon.Lemmas.MainEquivalence.Doubled.BlockCentre
import Canon.Lemmas.MainEquivalence.Doubled.BlockConjugation
import Canon.Lemmas.MainEquivalence.Doubled.RetractionMaps

/-!
# The two maps from the dual of a doubled group

The dual group of a doubled group maps to that of `SL_n` in two ways.  If it is a Levi subgroup with
two equal blocks, then a representation gives two representations of the blocks that agree on the
diagonal, and both map to one representation, times polynomials in matrices.

## Main results

* `MainEquivalence.DoubledGroup.IsBlockLevi.exists_retractionMaps`: the two maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory FDComod HopfAlgebra SatakeTheory.DerivedFoundations
  SatakeTheory.Parabolic SatakeTheory.MainEquivalence BraidRep
open scoped TensorProduct

namespace MainEquivalence

/-- The restriction of a representation to a subgroup is the restriction of its product with a
character that is trivial on the subgroup. -/
theorem exists_tensor_characterObj_iso {k H P : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing P] [HopfAlgebra k P] {π : H →ₐc[k] P} {q : P →ₐc[k] H}
    (hq : π.comp q = BialgHom.id k P) {x : H} (hx : IsGroupLikeElem k x) (hπ : π x = 1)
    (V : FDComod.{u, u} k P) : ∃ y : (corestrict π.toCoalgHom).obj
      (corestrictObj q.toCoalgHom V ⊗ characterObj x hx) ≅ V,
        ∀ (u : V) (a : k), Hom.toLinearMap y.hom (u ⊗ₜ[k] a) = a • u := by
  obtain ⟨τ, hτ⟩ := exists_characterObj_hom hx hπ
  let i : (corestrict π.toCoalgHom).obj (corestrictObj q.toCoalgHom V) ⟶ V :=
    (corestrictObjComp (h := (BialgHom.id k P).toCoalgHom) (DFunLike.congr_fun hq) V).hom ≫
      ofHom (M := corestrictObj (BialgHom.id k P).toCoalgHom V) (LinearMap.id : V →ₗ[k] V)
        (LinearMap.ext fun u => by
          have h := LinearMap.congr_fun (LinearMap.lTensor_id (R := k) V P) (V.coact u)
          have h' := LinearMap.congr_fun (LinearMap.rTensor_id (R := k) P V)
            ((corestrictObj (BialgHom.id k P).toCoalgHom V).coact u)
          exact (h'.trans h).symm)
  let y := Functor.OplaxMonoidal.δ (corestrict π.toCoalgHom) _ _ ≫ (i ⊗ₘ τ) ≫ (ρ_ _).hom
  have hy (u : V) (a : k) : Hom.toLinearMap y (u ⊗ₜ[k] a) = a • u :=
    congrArg (· • u) (hτ a)
  have : IsIso y := by
    refine (isIso_iff_bijective_toLinearMap y).2 ?_
    have h : Hom.toLinearMap y = (TensorProduct.rid k V).toLinearMap := TensorProduct.ext' hy
    rw [h]
    exact (TensorProduct.rid k V).bijective
  exact ⟨asIso y, hy⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {P' : Pinning k H' Λ'} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ')} {m : Module.Dual ℤ Λ' →+ ℤ}
  {hGd₂ : IsReductive k Hd₂} {hm : Pd₂.IsDominant m}
  {M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm)} {n : ℕ} {β : Fin n → Module.Dual ℤ Λ}
  {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ'} (hM : M.IsBlockLevi Pd₂ m β β')

include hM

/-- **The two maps from the dual of a doubled group** differ by polynomials in matrices: the two
inverse images of a representation `V` map to one representation `K` times linear functions, and on
the diagonal both maps are isomorphisms with `V`. -/
theorem DoubledGroup.IsBlockLevi.exists_retractionMaps
    (hH : ∀ N : FDComod.{u, u} k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m), IsActSemisimple N)
    {I : Type} [Fintype I] {c : AffineCoaction k _ (MvPolynomial I k)}
    {v : MvPolynomial I k →ₐ[k] k} {r : MvPolynomial I k}
    (hv : IsOpenOrbit c v M.diagonal (Ideal.span {r}))
    {χ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m} (hχ : IsGroupLikeElem k χ)
    (hr : c.coact r = χ ⊗ₜ r)
    {J : FDComod.{u, u} k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m)} [Simple J]
    (hJ : (leviPinning hGd₂ Pd₂ hm).toBorelTorus.IsHighestWeight J (∑ i, β' i))
    {b : Module.Basis I k J} {w : I → I → _} (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
    (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
    {j : (corestrict M.diagonal.toCoalgHom).obj J ⟶ 𝟙_ _}
    (hj : ∀ p, Hom.toLinearMap j (b p) = v (.X p)) (V : FDComod.{u, u} k Hd) :
    ∃ (K : FDComod.{u, u} k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m))
      (y : (corestrict M.diagonal.toCoalgHom).obj K ≅ V),
      ∀ q ∈ ({M.fst, M.snd} : Set (Hd →ₐc[k] _)),
        ∃ (s : ℕ) (f : corestrictObj q.toCoalgHom V ⟶ K ⊗ tensorPow J s),
          IsIso ((corestrict M.diagonal.toCoalgHom).map f ≫
            vectorMul _ y.hom (functionPower _ j s)) := by
  obtain ⟨t, ht, hJt⟩ := hM.exists_weightSpace_eq_top hJ
  obtain ⟨h₁, h₂⟩ := hM.weightSpace_eq_top V
  have hx : IsGroupLikeElem k (antipode k χ) := hχ.antipode
  have hr' : c.coact r = antipode k (antipode k χ) ⊗ₜ r := by rw [hr, hχ.antipode_antipode]
  obtain ⟨n₁, H₁⟩ := hv.exists_retractionMap hH hx hr' hb hc hj ht hJt M.diagonal_comp_fst
    M.diagonal_comp_fst h₁ h₁
  obtain ⟨n₂, H₂⟩ := hv.exists_retractionMap hH hx hr' hb hc hj ht hJt M.diagonal_comp_snd
    M.diagonal_comp_fst h₂ h₁
  have hπ : M.diagonal χ = 1 := by
    have h := congrArg M.diagonal hχ.antipode_mul_cancel
    rwa [map_mul, hv.map_eq_one hx hr', one_mul, map_one] at h
  let n := max n₁ n₂
  have key (y : k) :
      (𝟙_ (FDComod.{u, u} k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m))).coact y =
        y ⊗ₜ (antipode k χ ^ n * χ ^ n) := by
    rw [← mul_pow, hχ.antipode_mul_cancel, one_pow]
    rfl
  let κ : (corestrict M.diagonal.toCoalgHom).obj
      (𝟙_ (FDComod.{u, u} k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m))) ⟶
        (corestrict M.diagonal.toCoalgHom).obj (characterObj (χ ^ n) hχ.pow) :=
    ofHom (LinearMap.id (M := k)) (LinearMap.ext_ring <| by
      change (1 : k) ⊗ₜ[k] M.diagonal (χ ^ n) = (1 : k) ⊗ₜ[k] M.diagonal 1
      rw [map_pow, hπ, one_pow, map_one])
  obtain ⟨y, hy⟩ := exists_tensor_characterObj_iso M.diagonal_comp_fst (hχ.pow (n := n))
    (by rw [map_pow, hπ, one_pow]) V
  refine ⟨_, y, fun q hq => ?_⟩
  obtain ⟨s, f, hf⟩ : ∃ (s : ℕ) (f : (corestrictObj q.toCoalgHom V ⊗ 𝟙_ _ : FDComod k _) ⟶
      (corestrictObj M.fst.toCoalgHom V ⊗ characterObj (χ ^ n) hχ.pow : FDComod k _) ⊗
        tensorPow J s), ∀ (u : V) (l : k), Hom.toLinearMap
          ((corestrict M.diagonal.toCoalgHom).map f ≫ vectorMul _ (𝟙 _) (functionPower _ j s))
            (u ⊗ₜ[k] l) = u ⊗ₜ[k] l := by
    obtain rfl | rfl := hq
    · exact H₁ n (le_max_left _ _) (K := 𝟙_ _) key (fun _ => rfl) κ
    · exact H₂ n (le_max_right _ _) (K := 𝟙_ _) key (fun _ => rfl) κ
  refine ⟨s, (ρ_ _).inv ≫ f, (isIso_iff_bijective_toLinearMap _).2 ?_⟩
  have h : (corestrict M.diagonal.toCoalgHom).map ((ρ_ _).inv ≫ f) ≫
      vectorMul _ y.hom (functionPower _ j s) = (corestrict M.diagonal.toCoalgHom).map (ρ_ _).inv ≫
        ((corestrict M.diagonal.toCoalgHom).map f ≫ vectorMul _ (𝟙 _) (functionPower _ j s)) ≫
          y.hom := by
    rw [Category.assoc, vectorMul_comp, Category.id_comp, Functor.map_comp, Category.assoc]
  have h' : ⇑(Hom.toLinearMap ((corestrict M.diagonal.toCoalgHom).map (ρ_ _).inv ≫
      ((corestrict M.diagonal.toCoalgHom).map f ≫ vectorMul _ (𝟙 _) (functionPower _ j s)) ≫
        y.hom)) = (id : V → V) := funext fun u =>
    (congrArg (Hom.toLinearMap y.hom) (hf u 1)).trans ((hy u 1).trans (one_smul k u))
  rw [h, h']
  exact Function.bijective_id

end MainEquivalence

end
