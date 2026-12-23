import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.RatioProducts
import Canon.Lemmas.MainEquivalence.Kernels.ConstantRoots
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.Lemmas.SatakeTheory.HeckeKernel.FirstRoots

/-!
# Square roots of lines along affine spaces

Two square roots of a line over `S[σ]` that are isomorphic at zero are isomorphic: the maps between
them form an invertible module of order two.

## Main result

* `SatakeTheory.MainEquivalence.exists_hom_of_constantCoeff`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsSpectral
open LanglandsTheory (exists_squareProduct)

namespace SatakeTheory.MainEquivalence

/-- A map of square roots of a line over a polynomial ring that respects the squares at zero gives
one that respects them. -/
theorem exists_map_square {S σ R M M' N : Type u} [CommRing S] [IsReduced S] [Algebra ℚ S]
    [Finite σ] [CommRing R] (e : R ≃+* MvPolynomial σ S) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] [AddCommGroup M'] [Module R M'] [Module.Invertible R M']
    [AddCommGroup N] [Module R N] [Module.Invertible R N] {s : M →ₗ[R] M →ₗ[R] N}
    (hs : Function.Surjective (TensorProduct.lift s)) {t : M' →ₗ[R] M' →ₗ[R] N}
    (ht : Function.Surjective (TensorProduct.lift t)) {n : M →ₗ[R] M'}
    (hn : ∀ r : R, (∀ x y, t (n x) (n y) = r • s x y) → MvPolynomial.constantCoeff (e r) = 1) :
    ∃ m : M →ₗ[R] M', ∀ x y, t (m x) (m y) = s x y := by
  have := invertible_linearMap (R := R) (M := M) (M' := M')
  obtain ⟨P, hP, hst⟩ := exists_squareProduct
    ⟨(Module.Invertible.bijective_of_surjective hs).1, hs⟩ ht
  let θ : R ≃ₗ[R] N →ₗ[R] N := LinearEquiv.ofBijective (LinearMap.lsmul R N)
    (Module.Invertible.toModuleEnd_bijective R N)
  have hθ (a : R) (z : N) : θ a z = a • z := rfl
  let Q := θ.symm.toLinearMap ∘ₗ P
  have hQ : TensorProduct.lift (TensorProduct.curry Q) = Q := TensorProduct.ext' fun _ _ => rfl
  have key (m x y) : t (m x) (m y) = Q (m ⊗ₜ m) • s x y := by
    rw [← hst, ← hθ]
    exact congrArg (fun u : N →ₗ[R] N => u (s x y)) (θ.apply_symm_apply _).symm
  obtain ⟨m, hm⟩ := exists_square_eq_one e (q := TensorProduct.curry Q)
    (by rw [hQ]; exact θ.symm.surjective.comp hP) (n := n) (hn _ (key n))
  exact ⟨m, fun x y => by rw [key, ← TensorProduct.curry_apply, hm, one_smul]⟩

/-- A map of square roots of a line over a polynomial ring exists if their images at zero are the
same square root of the image of the line. -/
theorem exists_map_square_of_image {S σ R R₀ M M' M₀ N N₀ : Type u} [CommRing S] [IsReduced S]
    [Algebra ℚ S] [Finite σ] [CommRing R] [CommRing R₀] (e : R ≃+* MvPolynomial σ S) {ν : R →+* R₀}
    (hν : Function.Surjective ν) (he : ∀ r, ν r = 1 → MvPolynomial.constantCoeff (e r) = 1)
    [AddCommGroup M] [Module R M] [Module.Invertible R M] [AddCommGroup M'] [Module R M']
    [Module.Invertible R M'] [AddCommGroup M₀] [Module R₀ M₀] [Module.Invertible R₀ M₀]
    [AddCommGroup N] [Module R N] [Module.Invertible R N] [AddCommGroup N₀] [Module R₀ N₀]
    [FaithfulSMul R₀ N₀] {s : M →ₗ[R] M →ₗ[R] N} (hs : Function.Surjective (TensorProduct.lift s))
    {t : M' →ₗ[R] M' →ₗ[R] N} (ht : Function.Surjective (TensorProduct.lift t)) {φ : M →ₛₗ[ν] M₀}
    (hφ : Submodule.span R₀ (Set.range φ) = ⊤) {φ' : M' →ₛₗ[ν] M₀}
    (hφ' : Submodule.span R₀ (Set.range φ') = ⊤) {q : N →ₛₗ[ν] N₀}
    (hq : Submodule.span R₀ (Set.range q) = ⊤) {u : M₀ → M₀ → N₀}
    (h : ∀ x y, q (s x y) = u (φ x) (φ y)) (h' : ∀ x y, q (t x y) = u (φ' x) (φ' y)) :
    ∃ m : M →ₗ[R] M', ∀ x y, t (m x) (m y) = s x y := by
  have key : ∀ v ∈ Submodule.span R₀ (Set.range (transfer hφ φ')), ∃ n, transfer hφ φ' n = v :=
    fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv => exact hv
    | zero => exact ⟨0, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨a, rfl⟩, b, rfl⟩ := ha, hb
      exact ⟨a + b, map_add _ a b⟩
    | smul c a _ ha =>
      obtain ⟨⟨a, rfl⟩, c, rfl⟩ := ha, hν c
      exact ⟨c • a, map_smulₛₗ _ c a⟩
  obtain ⟨n, hn⟩ := key LinearMap.id (span_range_transfer hφ hφ' ▸ Submodule.mem_top)
  have hn' (x) : φ' (n x) = φ x :=
    (transfer_apply hφ φ' n x).symm.trans (congrArg (fun v => v (φ x)) hn)
  refine exists_map_square e hs ht (n := n) fun r hr => he r <|
    eq_of_smul_eq_smul (α := N₀) fun z => ?_
  rw [one_smul]
  have hz : z ∈ Submodule.span R₀ (Set.range q) := hq ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add, ha, hb]
  | smul c a _ ha => rw [smul_comm, ha]
  | mem z hz =>
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := hs y
    rw [← map_smulₛₗ]
    induction y with
    | zero => simp
    | add a b ha hb => rw [map_add, smul_add, map_add, map_add, ha, hb]
    | tmul a b => rw [TensorProduct.lift.tmul, ← hr, h', hn', hn', h]

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k} {L : StackLine Z}

/-- Square roots at one point with an isomorphism at zero. -/
theorem exists_hom_of_point_eq {S σ : Type u} [CommRing S] [IsReduced S] [Algebra ℚ S] [Finite σ]
    {P Q R : SquareRootPoint L} (i : P.point ⟶ Q.point) [IsIso i] (m : P ⟶ R) (n : Q ⟶ R)
    (h : i ≫ n.point = m.point) (e : Z.p.obj Q.point ≃+* MvPolynomial σ S)
    (hn : Function.Surjective (Z.p.map n.point).hom) (he : ∀ r, (Z.p.map n.point).hom r = 1 →
      MvPolynomial.constantCoeff (e r) = 1) : ∃ f : P ⟶ Q, f.point = i := by
  obtain ⟨N, hN, s, hs, p, rfl⟩ := exists_squareRootPoint_push P i
  have : IsIso p := HeckeKernel.isIso_of_isIso_point p
  let w := inv p ≫ m
  have hw : w.point = n.point := (cancel_epi p.point).1 (by
    rw [← SquareRootPoint.comp_point, IsIso.hom_inv_id_assoc, h])
  let ν := (Z.p.map n.point).hom.toRingHom
  let φ : N →ₛₗ[ν] R.root :=
    { toFun := w.root, map_add' := w.root.map_add, map_smul' r x :=
      (w.root_smul r x).trans (by rw [hw]; rfl) }
  let φ' : Q.root →ₛₗ[ν] R.root :=
    { toFun := n.root, map_add' := n.root.map_add, map_smul' := n.root_smul }
  have := L.invertible R.point
  obtain ⟨f, hf⟩ := exists_map_square_of_image e hn he hs Q.square_surjective (φ := φ) (φ' := φ')
    w.span_range_root n.span_range_root
    (q := { L.map n.point with map_smul' := L.map_smul n.point }) (L.span_range_map n.point)
    (u := fun x y => R.square x y)
    (fun x y => (congrArg (fun p => L.map p (s x y)) hw).symm.trans (w.map_square x y)) n.map_square
  obtain ⟨f', hf', -⟩ := exists_squareRootPoint_hom (P := ⟨_, N, hN, s, hs⟩) (Q := Q) (𝟙 _)
    f.toAddMonoidHom (by simp) fun x y => by rw [L.map_id]; exact (hf x y).symm
  exact ⟨p ≫ f', by rw [SquareRootPoint.comp_point, hf', Category.comp_id]⟩

variable {k : Type u} [Field k] [CharZero k] {Z : ClassicalPrestack k} {L : StackLine Z}
  {S σ : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [Finite σ]

/-- `exists_hom_of_constantCoeff`, for square roots. -/
theorem exists_hom_of_aeval_zero {P Q P₀ Q₀ : SquareRootPoint L}
    (e : CommAlgCat.of k (MvPolynomial σ S) ≅ Z.p.obj P.point)
    (e₀ : CommAlgCat.of k S ≅ Z.p.obj P₀.point) (m : P ⟶ P₀) (n : Q ⟶ Q₀)
    (hm : e.hom ≫ Z.p.map m.point ≫ e₀.inv =
      CommAlgCat.ofHom ((MvPolynomial.aeval (R := S) (0 : σ → S)).restrictScalars k))
    (i : P.point ⟶ Q.point) (_ : IsIso i) (j : P₀ ⟶ Q₀) (_ : IsIso j.point)
    (h : i ≫ n.point = m.point ≫ j.point) : ∃ f : P ⟶ Q, f.point = i := by
  have := isReduced_of_smooth k S
  let := Algebra.compHom S (algebraMap ℚ k)
  let a := CommAlgCat.algEquivOfIso (e ≪≫ asIso (Z.p.map i))
  let b := CommAlgCat.algEquivOfIso (e₀ ≪≫ asIso (Z.p.map j.point))
  have key (r : MvPolynomial σ S) :
      (Z.p.map n.point).hom (a r) = b (MvPolynomial.constantCoeff r) := by
    have := congrArg (fun f => f.hom r) (show (e.hom ≫ Z.p.map i) ≫ Z.p.map n.point =
      CommAlgCat.ofHom ((MvPolynomial.aeval (R := S) (0 : σ → S)).restrictScalars k) ≫
        e₀.hom ≫ Z.p.map j.point by simp [← hm, ← Functor.map_comp, h])
    refine this.trans (congrArg b ?_)
    exact MvPolynomial.aeval_zero r
  refine exists_hom_of_point_eq i (m ≫ j) n h a.symm.toRingEquiv (fun r => ?_) fun r hr => ?_
  · exact ⟨a (MvPolynomial.C (b.symm r)), by simp [key]⟩
  · refine b.injective ((key _).symm.trans ?_)
    rw [map_one]
    exact (congrArg _ (a.apply_symm_apply r)).trans hr

/-- **Square roots of lines are constant along affine spaces.** -/
theorem exists_hom_of_constantCoeff {P Q P₀ Q₀ : (squareRootGerbe L).obj}
    (e : CommAlgCat.of k (MvPolynomial σ S) ≅ (squareRootGerbe L).p.obj P)
    (e₀ : CommAlgCat.of k S ≅ (squareRootGerbe L).p.obj P₀) (m : P ⟶ P₀) (n : Q ⟶ Q₀)
    (hm : e.hom ≫ (squareRootGerbe L).p.map m ≫ e₀.inv =
      CommAlgCat.ofHom ((MvPolynomial.aeval (R := S) (0 : σ → S)).restrictScalars k))
    (i : (squareRootGerbeProj L).obj P ⟶ (squareRootGerbeProj L).obj Q) [hi : IsIso i]
    (j : P₀ ⟶ Q₀) [IsIso j] (h : i ≫ (squareRootGerbeProj L).map n =
      (squareRootGerbeProj L).map m ≫ (squareRootGerbeProj L).map j) :
    ∃ f : P ⟶ Q, (squareRootGerbeProj L).map f = i :=
  have hj : IsIso ((squareRootGerbeProj L).map j) := inferInstance
  exists_hom_of_aeval_zero (P := P) (Q := Q) (P₀ := P₀) (Q₀ := Q₀) e e₀ m n hm i hi j hj h

end SatakeTheory.MainEquivalence

end
