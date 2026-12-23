import Canon.Lemmas.MainEquivalence.Doubled.OrbitRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.FixedSimples

/-!
# Maps between the representations of two retractions

Let a reductive group `G` act linearly on an affine space with an open orbit, and let `P` be the
stabiliser of a point of it.  A map of representations of `P` between two representations of `G`,
times a linear map between characters of `G`, is a polynomial in linear functions, if the characters
differ by a large power of that of the equation of the complement.  In particular this holds for the
identity of a representation of `P`, seen as one of `G` in two ways.

## Main results

* `MainEquivalence.IsOpenOrbit.map_eq_one`: the character of the equation of the complement is
  trivial on the stabiliser.
* `MainEquivalence.IsOpenOrbit.exists_map_comp_vectorMul_characters`: maps of representations of the
  stabiliser, with characters.
* `MainEquivalence.IsOpenOrbit.exists_retractionMap`: the representations of two retractions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory.DerivedFoundations BraidRep FDComod
open Functor.OplaxMonoidal Functor.LaxMonoidal
open scoped TensorProduct

namespace MainEquivalence

variable {k H P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing P] [HopfAlgebra k P]
  {π : H →ₐc[k] P}

/-- **The character of the equation of the complement** of an open orbit is trivial on the
stabiliser. -/
theorem IsOpenOrbit.map_eq_one {R : Type u} [CommRing R] [Algebra k R] {c : AffineCoaction k H R}
    {v : R →ₐ[k] k} {r : R} (hv : IsOpenOrbit c v π (Ideal.span {r})) {x : H}
    (hx : IsGroupLikeElem k x) (hr : c.coact r = antipode k x ⊗ₜ r) : π x = 1 := by
  have h₁ : π (orbitMap c v r) = v r • (1 : P) :=
    (DFunLike.congr_fun hv.comp_orbitMap r).trans (Algebra.algebraMap_eq_smul_one (v r))
  rw [orbitMap_eq_smul hr, map_smul] at h₁
  have h₂ := congrArg π hx.mul_antipode_cancel
  rwa [map_mul, smul_right_injective P hv.apply_ne_zero h₁, mul_one, map_one] at h₂

/-- A character is trivial on a subgroup where it is `1`. -/
theorem exists_characterObj_hom {y : H} (hy : IsGroupLikeElem k y) (h : π y = 1) :
    ∃ τ : (corestrict π.toCoalgHom).obj (characterObj y hy) ⟶ 𝟙_ _,
      ∀ a : k, Hom.toLinearMap τ a = a :=
  ⟨ofHom (M := (corestrict π.toCoalgHom).obj (characterObj y hy)) (N := 𝟙_ _)
    (LinearMap.id : k →ₗ[k] k) (LinearMap.ext fun a : k =>
      (unitObj_coact_apply a).trans (congrArg (a ⊗ₜ[k] ·) h.symm)), fun _ => rfl⟩

/-- Linear maps between representations with one character each, as maps of representations. -/
theorem exists_characterObj_tensor {y χ : H} (hy : IsGroupLikeElem k y) {K K' : FDComod.{u, u} k H}
    (hK : ∀ l : K, K.coact l = l ⊗ₜ (y * χ)) (hK' : ∀ l : K', K'.coact l = l ⊗ₜ χ)
    (κ : K →ₗ[k] K') : ∃ ι : K ⟶ characterObj y hy ⊗ K',
      ∀ l : K, Hom.toLinearMap ι l = (1 : k) ⊗ₜ[k] κ l :=
  ⟨ofHom (M := K) (N := characterObj y hy ⊗ K') (TensorProduct.mk k k K' 1 ∘ₗ κ)
    (LinearMap.ext fun l => (congrArg (fun z => mulTensor k k K' H (((1 : k) ⊗ₜ[k] y) ⊗ₜ[k] z))
      (hK' (κ l))).trans ((mulTensor_tmul _ _ _ _ _ _ _ _).trans
        (congrArg (LinearMap.rTensor H (TensorProduct.mk k k K' 1 ∘ₗ κ)) (hK l)).symm)),
    fun _ => rfl⟩

/-- Products of vectors and functions do not see a further factor. -/
theorem map_exchange_comp_vectorMul {V K T : FDComod.{u, u} k H}
    (φ : (corestrict π.toCoalgHom).obj T ⟶ 𝟙_ _) :
    (corestrict π.toCoalgHom).map ((α_ V T K).hom ≫ V ◁ (β_ T K).hom ≫ (α_ V K T).inv) ≫
      vectorMul _ (𝟙 _) φ = δ (corestrict π.toCoalgHom) (V ⊗ T) K ≫
        vectorMul _ (𝟙 _) φ ▷ (corestrict π.toCoalgHom).obj K ≫ μ _ V K :=
  hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)

variable (hH : ∀ M : FDComod.{u, u} k H, IsActSemisimple M) {I : Type} [Fintype I]
  {c : AffineCoaction k H (MvPolynomial I k)} {v : MvPolynomial I k →ₐ[k] k} {r : MvPolynomial I k}
  (hv : IsOpenOrbit c v π (Ideal.span {r})) {x : H} (hx : IsGroupLikeElem k x)
  (hr : c.coact r = antipode k x ⊗ₜ r) {J : FDComod.{u, u} k H} {b : Module.Basis I k J}
  {w : I → I → H} (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
  (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
  {j : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _} (hj : ∀ p, Hom.toLinearMap j (b p) = v (.X p))
  {ζ : H →ₐc[k] AddMonoidAlgebra k ℤ} {t : ℤ} (ht : t ≠ 0) (hJ : weightSpace ζ J t = ⊤)

include hH hv hx hr hb hc hj ht hJ

/-- **Maps of representations of the stabiliser**, times linear maps between characters, are
polynomials in linear functions. -/
theorem IsOpenOrbit.exists_map_comp_vectorMul_characters {V V' : FDComod.{u, u} k H} {a a' : ℤ}
    (hV : weightSpace ζ V a = ⊤) (hV' : weightSpace ζ V' a' = ⊤)
    (f : (corestrict π.toCoalgHom).obj V ⟶ (corestrict π.toCoalgHom).obj V') :
    ∃ n₀, ∀ n ≥ n₀, ∀ {K K' : FDComod.{u, u} k H} {χ : H}
      (_ : ∀ y : K, K.coact y = y ⊗ₜ (x ^ n * χ)) (_ : ∀ y : K', K'.coact y = y ⊗ₜ χ)
      (κ : (corestrict π.toCoalgHom).obj K ⟶ (corestrict π.toCoalgHom).obj K'), ∃ (s : ℕ)
        (g : (V ⊗ K : FDComod k H) ⟶ (V' ⊗ K' : FDComod k H) ⊗ tensorPow J s),
        (corestrict π.toCoalgHom).map g ≫ vectorMul _ (𝟙 _) (functionPower _ j s) =
          δ (corestrict π.toCoalgHom) V K ≫ (f ⊗ₘ κ) ≫ μ (corestrict π.toCoalgHom) V' K' := by
  obtain ⟨n₀, h⟩ := hv.exists_map_comp_vectorMul hb hc hj ht hJ hH hx hr hV hV' f
  refine ⟨n₀, fun n hn {K K' χ} hK hK' κ => ?_⟩
  let L := characterObj (x ^ n) hx.pow
  obtain ⟨τ, hτ⟩ := exists_characterObj_hom (π := π) (hx.pow (n := n))
    (by rw [map_pow, hv.map_eq_one hx hr, one_pow])
  let κ₀ : K →ₗ[k] K' := Hom.toLinearMap (M := (corestrict π.toCoalgHom).obj K)
    (N := (corestrict π.toCoalgHom).obj K') κ
  obtain ⟨ι, hι⟩ := exists_characterObj_tensor (hx.pow (n := n)) hK hK' κ₀
  obtain ⟨s, g, hg⟩ := h n hn (L := L) (fun _ => rfl) τ
  have h₁ : (corestrict π.toCoalgHom).map (V ◁ ι ≫ (α_ V L K').inv) ≫
      δ (corestrict π.toCoalgHom) (V ⊗ L) K' ≫
        vectorMul _ f τ ▷ (corestrict π.toCoalgHom).obj K' ≫ μ _ V' K' =
      δ (corestrict π.toCoalgHom) V K ≫ (f ⊗ₘ κ) ≫ μ (corestrict π.toCoalgHom) V' K' :=
    hom_ext (TensorProduct.ext' fun y l => by
      have h₂ : Hom.toLinearMap (V ◁ ι ≫ (α_ V L K').inv) (y ⊗ₜ[k] l) =
          (y ⊗ₜ[k] (1 : k)) ⊗ₜ[k] κ₀ l :=
        congrArg (fun z => Hom.toLinearMap (α_ V L K').inv (y ⊗ₜ[k] z)) (hι l)
      have h₃ : Hom.toLinearMap (vectorMul _ f τ) (y ⊗ₜ[k] (1 : k)) = Hom.toLinearMap f y :=
        (congrArg (· • Hom.toLinearMap f y) (hτ 1)).trans (one_smul k _)
      exact (congrArg (Hom.toLinearMap (δ (corestrict π.toCoalgHom) (V ⊗ L) K' ≫
        vectorMul _ f τ ▷ (corestrict π.toCoalgHom).obj K' ≫ μ _ V' K')) h₂).trans
          (congrArg (· ⊗ₜ[k] κ₀ l) h₃))
  refine ⟨s, (V ◁ ι ≫ (α_ V L K').inv) ≫ g ▷ K' ≫ (α_ V' (tensorPow J s) K').hom ≫
    V' ◁ (β_ (tensorPow J s) K').hom ≫ (α_ V' K' (tensorPow J s)).inv, ?_⟩
  rw [← h₁, ← hg]
  generalize V ◁ ι ≫ (α_ V L K').inv = p
  rw [Functor.map_comp, Category.assoc, Functor.map_comp, Category.assoc,
    map_exchange_comp_vectorMul, comp_whiskerRight, Category.assoc, δ_natural_left_assoc]

/-- **Maps between the representations of two retractions** of a group to the stabiliser. -/
theorem IsOpenOrbit.exists_retractionMap {q q' : P →ₐc[k] H} (hq : π.comp q = BialgHom.id k P)
    (hq' : π.comp q' = BialgHom.id k P) {V : FDComod.{u, u} k P} {a a' : ℤ}
    (hV : weightSpace ζ (corestrictObj q.toCoalgHom V) a = ⊤)
    (hV' : weightSpace ζ (corestrictObj q'.toCoalgHom V) a' = ⊤) :
    ∃ n₀, ∀ n ≥ n₀, ∀ {K K' : FDComod.{u, u} k H} {χ : H}
      (_ : ∀ y : K, K.coact y = y ⊗ₜ (x ^ n * χ)) (_ : ∀ y : K', K'.coact y = y ⊗ₜ χ)
      (κ : (corestrict π.toCoalgHom).obj K ⟶ (corestrict π.toCoalgHom).obj K'), ∃ (s : ℕ)
        (f : (corestrictObj q.toCoalgHom V ⊗ K : FDComod k H) ⟶
          (corestrictObj q'.toCoalgHom V ⊗ K' : FDComod k H) ⊗ tensorPow J s),
        ∀ (u : V) (l : K), Hom.toLinearMap ((corestrict π.toCoalgHom).map f ≫ vectorMul _ (𝟙 _)
          (functionPower _ j s)) (u ⊗ₜ[k] l) = u ⊗ₜ[k] Hom.toLinearMap κ l := by
  let i : (corestrict π.toCoalgHom).obj (corestrictObj q.toCoalgHom V) ⟶
      (corestrict π.toCoalgHom).obj (corestrictObj q'.toCoalgHom V) :=
    (corestrictObjComp (h := (BialgHom.id k P).toCoalgHom) (DFunLike.congr_fun hq) V).hom ≫
      (corestrictObjComp (DFunLike.congr_fun hq') V).inv
  obtain ⟨n₀, h⟩ := hv.exists_map_comp_vectorMul_characters hH hx hr hb hc hj ht hJ hV hV' i
  refine ⟨n₀, fun n hn {K K' χ} hK hK' κ => ?_⟩
  obtain ⟨s, f, hf⟩ := h n hn hK hK' κ
  exact ⟨s, f, fun u l => LinearMap.congr_fun (congrArg Hom.toLinearMap hf) (u ⊗ₜ[k] l)⟩

end MainEquivalence

end
