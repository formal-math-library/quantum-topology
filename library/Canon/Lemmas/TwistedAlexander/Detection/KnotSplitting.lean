/-
The splitting of a knot group along a least genus Seifert surface.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Knot.Tube
import Canon.Lemmas.Alexander.GroupPolynomial
import Canon.Lemmas.Alexander.Homology
import Canon.Lemmas.Alexander.SeifertInjective
import Canon.Lemmas.Knot.CrowellMurasugi.DegreeBound
import Canon.Lemmas.Knot.KnotCarrier
import Canon.Lemmas.Knot.KnotGroupPresentation
import Canon.Lemmas.Knot.SeifertAlexanderModule
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SeifertSurfaceGroup
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.TwistedAlexander.Detection.KnotCondition
import Canon.Lemmas.TwistedAlexander.Detection.PGroupHoms
import Canon.Lemmas.TwistedAlexander.RegularKernel
import Canon.TwistedAlexander.Basic
import Canon.TwistedAlexander.Divisibility

/-!
# The splitting of a knot group along a least genus Seifert surface

Cut the complement of a knot along a Seifert surface of least genus `g`.  The group becomes the
base `B`, the group of the cut complement, with a stable letter, the crossing loop, that conjugates
one push-off of the free group of the surface to the other.  When the untwisted polynomial is
monic of breadth `2 g` the Seifert matrix is unimodular, so both push-offs are isomorphisms on
abelianisations; as knot groups have deficiency one, the push-offs are then injective and the base
is a finitely generated subgroup.

## Main results

* `Knot.exists_isSplitting_of_surface`: the cut.
* `TwistedAlexanderB.exists_isSplitting_of_isMonic`: the splitting under the degree condition.
-/

open Set Metric Topology LaurentPolynomial
open scoped Manifold ContDiff LaurentPolynomial TensorProduct
open TwistedAlexanderB.Detection

/-- A homomorphism bijective on abelianisations is bijective on the homomorphisms to each abelian
group. -/
theorem MonoidHom.bijective_comp_of_bijective_abelianizationMap {A B : Type*} [Group A] [Group B]
    {p : A →* B} (hp : Function.Bijective (Abelianization.map p)) (C : Type*) [CommGroup C] :
    Function.Bijective fun β : B →* C => β.comp p := by
  constructor
  · intro β β' h
    ext b
    obtain ⟨y, hy⟩ := hp.2 (Abelianization.of b)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    have hy' : Abelianization.of (p a) = Abelianization.of b := hy
    rw [← Abelianization.lift_apply_of β b, ← Abelianization.lift_apply_of β' b, ← hy',
      Abelianization.lift_apply_of, Abelianization.lift_apply_of]
    exact DFunLike.congr_fun h a
  · intro α
    let e := MulEquiv.ofBijective _ hp
    refine ⟨((Abelianization.lift α).comp e.symm.toMonoidHom).comp Abelianization.of,
      MonoidHom.ext fun a => ?_⟩
    show Abelianization.lift α (e.symm (Abelianization.of (p a))) = α a
    rw [show Abelianization.of (p a) = e (Abelianization.of a) from rfl, e.symm_apply_apply,
      Abelianization.lift_apply_of]

namespace Knot

/-- A homomorphism whose matrix against a bijective coordinate map has unit determinant is
bijective. -/
theorem bijective_of_isUnit_det {H HF : Type*} [AddCommGroup H] [AddCommGroup HF] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ HF) (f : HF →+ H) {ℓ : H →+ (Fin r → ℤ)}
    (hℓ : Function.Bijective ℓ) {M : Matrix (Fin r) (Fin r) ℤ} (hM : IsUnit M.det)
    (h : ∀ i j, ℓ (f (b j)) i = M i j) : Function.Bijective f := by
  have hfun : ∀ x, ℓ (f x) = M.mulVec (b.equivFun x) := fun x => by
    conv_lhs => rw [← b.sum_equivFun x]
    rw [map_sum, map_sum]
    funext i
    simp [map_zsmul, h, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hM' : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).2 hM
  refine ⟨fun x y hxy => b.equivFun.injective ?_, fun y => ?_⟩
  · have h' : M.mulVec (b.equivFun x) = M.mulVec (b.equivFun y) := by rw [← hfun, ← hfun, hxy]
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM] using congrArg M⁻¹.mulVec h'
  · obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM' (ℓ y)
    exact ⟨b.equivFun.symm v, hℓ.1 (by rw [hfun, LinearEquiv.apply_symm_apply, hv])⟩

variable {F K : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The group of a knot complement cut along a surface.**  The group of the complement of `K`
splits over the surface group with the group of the cut complement as base; `det (T S - Sᵀ)` is
an order of the Alexander module of the height, and if `det S` is a unit both push-offs are
bijective on abelianisations. -/
theorem exists_isSplitting_of_surface (hK : IsClosed K) (hKne : K.Nonempty)
    (hF : IsCompact F)
    (hint : ∀ p ∈ F \ K, IsSurfaceAt F p) (hedge : ∀ p ∈ K, IsSurfaceWithEdgeAt F K p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} (hType : Surface.IsOfType F g 1 0) (hB : IsPathConnected (F \ K))
    (hcyc : ∀ x : ↥(Kᶜ), IsCyclic (Abelianization (FundamentalGroup ↥(Kᶜ) x)))
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix.OnSurface F ν S)
    (hdet : (S - S.transpose).det = 1) :
    ∃ (b₀ : ↥(F \ K)) (x : ↥(Kᶜ)) (n : FundamentalGroup ↥(Kᶜ) x →* Multiplicative ℤ)
      (hn : Function.Surjective n) (B : Type) (_ : Group B)
      (p m : FundamentalGroup ↥(F \ K) b₀ →* B) (j : B →* FundamentalGroup ↥(Kᶜ) x)
      (t : FundamentalGroup ↥(Kᶜ) x),
      IsSplitting n p m j t ∧ n.ker = commutator (FundamentalGroup ↥(Kᶜ) x) ∧
        _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module n hn)
          ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det ∧
        (IsUnit S.det → Function.Bijective (Abelianization.map p) ∧
          Function.Bijective (Abelianization.map m)) := by
  have hFcl : IsClosed F := hF.isClosed
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ K := fun p =>
    ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl, fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := hS
  choose β hβrep hβb using hb
  have hU : IsPathConnected (cutOpen F K) :=
    isPathConnected_cutOpen hF hint hedge hKne hB.isConnected.isPreconnected
  obtain ⟨u₀, hu₀⟩ := hU.nonempty
  have hUpc : PathConnectedSpace ↥(cutOpen F K) := isPathConnected_iff_pathConnectedSpace.1 hU
  have hBpc : PathConnectedSpace ↥(F \ K) := isPathConnected_iff_pathConnectedSpace.1 hB
  have hFconn : ConnectedSpace F := hType.connectedSpace
  have hFpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨ε₀, hε₀, Ip, Im, ℓ, hℓp, hℓm, hpush⟩ :=
    exists_pushOff_homs hF hint hedge hν hunit ho hU x₀ ⟨u₀, hu₀⟩ a hsm β hβrep S hSev
  obtain ⟨Φ, hΦ, hΦ0, hΦp, hΦm⟩ := exists_bicollar_real hK hint hν hunit ho hε₀
  have hoff : ∀ (p : ↥(F \ K)) (t : ℝ), t ≠ 0 → Φ (p, t) ∈ cutOpen F K := by
    intro p t ht hmem
    have hq : ((Φ (p, t) : ↥(Kᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ F \ K := ⟨hmem, (Φ (p, t)).2⟩
    have h1 : Φ (⟨_, hq⟩, 0) = Φ (p, t) := Subtype.ext (hΦ0 _)
    exact ht (congrArg Prod.snd (hΦ.injective h1)).symm
  have hUc : (cutOpen F K)ᶜ = Φ '' {p | p.2 = 0} := by
    ext x
    refine ⟨fun hx => ⟨(⟨x, not_not.1 hx, x.2⟩, 0), rfl, Subtype.ext (hΦ0 _)⟩, ?_⟩
    rintro ⟨⟨p, t⟩, rfl, rfl⟩ hx
    exact hx (by rw [hΦ0]; exact p.2.1)
  let ip : C(↥(F \ K), ↥(cutOpen F K)) :=
    ⟨fun p => ⟨Φ (p, 1), hoff p 1 one_ne_zero⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let im : C(↥(F \ K), ↥(cutOpen F K)) :=
    ⟨fun p => ⟨Φ (p, -1), hoff p (-1) (by norm_num)⟩,
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  obtain ⟨b₀⟩ : Nonempty ↥(F \ K) := inferInstance
  let δp : Path (⟨u₀, hu₀⟩ : ↥(cutOpen F K)) (ip b₀) := PathConnectedSpace.somePath _ _
  let δm : Path (⟨u₀, hu₀⟩ : ↥(cutOpen F K)) (im b₀) := PathConnectedSpace.somePath _ _
  let t : FundamentalGroup ↥(Kᶜ) u₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (VanKampen.crossLoop hΦ.continuous ip im (fun _ => rfl) (fun _ => rfl) δp δm))
  let val : C(↥(cutOpen F K), ↥(Kᶜ)) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨n, hn, hnU, hnt, hrelCut, hunivCut⟩ := Alexander.exists_module_of_cut_crossLoop Φ hΦ
    (cutOpen F K) (isOpen_cutOpen hFcl) hU hUc ip im (fun _ => rfl) (fun _ => rfl) ⟨u₀, hu₀⟩ b₀
    δp δm
  have hcycI := hcyc u₀
  have hker : n.ker = commutator (FundamentalGroup ↥(Kᶜ) u₀) :=
    MonoidHom.ker_eq_commutator_of_isCyclic_abelianization n hn
  have hsplit : IsSplitting n (VanKampen.pushHom ip δp) (VanKampen.pushHom im δm)
      (FundamentalGroup.map val ⟨u₀, hu₀⟩) t :=
    { map_t := hnt
      map_base := fun c => hnU c
      conj := fun c => VanKampen.crossLoop_mul_map_pushHom hΦ hU hUc ip im _ _ δp δm c
      lift := fun F' h hF' => by
        obtain ⟨Ψ, h1, h2⟩ := VanKampen.exists_monoidHom_of_collar hΦ (isOpen_cutOpen hFcl) hU hUc
          ip im (fun _ => rfl) (fun _ => rfl) δp δm F' h hF'
        exact ⟨Ψ, ⟨h1, h2⟩, fun Ψ' hΨ' => VanKampen.monoidHom_ext_of_collar hΦ
          (isOpen_cutOpen hFcl) hU hUc ip im (fun _ => rfl) (fun _ => rfl) δp δm
          (hΨ'.1.trans h1.symm) (hΨ'.2.trans h2.symm)⟩ }
  -- the surface without the knot and the surface have the same group
  have hbij : Function.Bijective (FundamentalGroup.map (inclDiff F K) b₀) := by
    let φ : ↥(F \ K) ≃ₜ {p : F // Surface.IsPlanarAt p} :=
      { toFun := fun p => ⟨inclDiff F K p, (hplanar _).2 p.2.2⟩
        invFun := fun p => ⟨p.1, p.1.2, (hplanar _).1 p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let φc : C(↥(F \ K), {p : F // Surface.IsPlanarAt p}) := ⟨φ, φ.continuous⟩
    let vp : C({p : F // Surface.IsPlanarAt p}, F) := ⟨Subtype.val, continuous_subtype_val⟩
    have h3 : (FundamentalGroup.map (inclDiff F K) b₀ : _ → _) =
        FundamentalGroup.map vp (φ b₀) ∘ FundamentalGroup.map φc b₀ :=
      funext fun w => FundamentalGroup.map_comp_apply vp φc b₀ w
    rw [h3]
    exact (hType.bijective_map_isPlanarAt (φ b₀)).comp
      (FundamentalGroup.map_bijective_of_homotopyEquiv φ.toHomotopyEquiv b₀)
  let path : Path x₀ (inclDiff F K b₀) := PathConnectedSpace.somePath _ _
  let e : FundamentalGroup ↥(F \ K) b₀ ≃* FundamentalGroup F x₀ :=
    (MulEquiv.ofBijective _ hbij).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath path.symm)
  have hloop : ∀ c : FundamentalGroup ↥(F \ K) b₀, ∃ c' : C(Circle, ↥(F \ K)),
      FundamentalGroup.RepresentsLoop (VanKampen.pushHom ip δp c) (ip.comp c') ∧
      FundamentalGroup.RepresentsLoop (VanKampen.pushHom im δm c) (im.comp c') ∧
      FundamentalGroup.RepresentsLoop (e c) ((inclDiff F K).comp c') := by
    intro c
    induction c using Quotient.inductionOn with | _ l =>
    obtain ⟨c', hc'⟩ := FundamentalGroup.exists_circleMap l
    have h := FundamentalGroup.representsLoop_fromPath l c' hc'
    exact ⟨c', VanKampen.representsLoop_pushHom ip δp h, VanKampen.representsLoop_pushHom im δm h,
      (FundamentalGroup.representsLoop_mulEquivOfPath_iff path.symm).2 (h.map (inclDiff F K))⟩
  have hIp : ∀ c, Additive.ofMul (Abelianization.of (VanKampen.pushHom ip δp c)) =
      Ip (Additive.ofMul (Abelianization.of (e c))) ∧
      Additive.ofMul (Abelianization.of (VanKampen.pushHom im δm c)) =
      Im (Additive.ofMul (Abelianization.of (e c))) := by
    intro c
    obtain ⟨c', h1, h2, h3⟩ := hloop c
    exact hpush ip im hΦp hΦm c' _ _ _ h1 h2 h3
  -- the Alexander module
  let jk : FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩ →* n.ker :=
    (FundamentalGroup.map val ⟨u₀, hu₀⟩).codRestrict n.ker hnU
  let κ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩)) →+
      Alexander.Module n hn :=
    show _ →+ Additive (Abelianization n.ker) from MonoidHom.toAdditive (Abelianization.map jk)
  have hκ : ∀ w, κ (Additive.ofMul (Abelianization.of w)) =
      Alexander.Module.mk n hn ⟨_, hnU w⟩ := fun w => rfl
  have hp : ∀ i k, ℓ (Ip (b k)) i = S i k := fun i k => by rw [hβb k]; exact hℓp i k
  have hm : ∀ i k, ℓ (Im (b k)) i = S k i := fun i k => by rw [hβb k]; exact hℓm i k
  have huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization (FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩)) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! G : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M, ∀ h, G (κ h) = f h := by
    intro M _ _ f hf
    obtain ⟨G, hG, hGu⟩ := hunivCut M f fun c gp gm hgp hgm => by
      obtain ⟨h, hh⟩ := FundamentalGroup.exists_representsLoop x₀ ((inclDiff F K).comp c)
      obtain ⟨h1, h2⟩ := hpush ip im hΦp hΦm c gp gm h hgp hgm hh
      rw [h1, h2]
      exact hf _
    refine ⟨G, fun y => ?_, fun G' hG' => hGu G' fun w => ?_⟩
    · obtain ⟨w, rfl⟩ := exists_eq_ofMul_abelianizationOf y
      rw [hκ]
      exact hG w
    · rw [← hκ]
      exact hG' _
  have hrel : ∀ x, κ (Im x) = (T 1 : ℤ[T;T⁻¹]) • κ (Ip x) := by
    intro x
    obtain ⟨h, rfl⟩ := exists_eq_ofMul_abelianizationOf x
    obtain ⟨c, rfl⟩ := e.surjective h
    obtain ⟨c', h1, h2, -⟩ := hloop c
    rw [← (hIp c).1, ← (hIp c).2, hκ, hκ]
    exact hrelCut c' _ _ h1 h2
  have htriv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M],
      (∀ x : M, (T 1 : ℤ[T;T⁻¹]) • x = x) → ∀ G : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M, G = 0 :=
    fun M _ _ hM G => Alexander.Module.linearMap_eq_zero_of_ker_eq_commutator n hn hker hM G
  refine ⟨b₀, u₀, n, hn, _, inferInstance, _, _, _, t, hsplit, hker,
    Alexander.isOrder_det_of_seifert_presentation b κ Ip Im ℓ S hp hm hdet hrel huniv htriv,
    fun hunitS => ?_⟩
  have hℓ : Function.Bijective ℓ := Alexander.bijective_of_det_sub_transpose_eq_one b Ip Im ℓ S
    hp hm hdet (Alexander.surjective_sub_of_forall_linearMap_eq_zero κ Ip Im huniv htriv)
  have key : ∀ (u : FundamentalGroup ↥(F \ K) b₀ →*
        FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩)
      (I : Additive (Abelianization (FundamentalGroup F x₀)) →+
        Additive (Abelianization (FundamentalGroup ↥(cutOpen F K) ⟨u₀, hu₀⟩))),
      Function.Bijective I →
      (∀ c, Additive.ofMul (Abelianization.of (u c)) = I (Additive.ofMul (Abelianization.of (e c))))
      → Function.Bijective (Abelianization.map u) := by
    intro u I hI hu
    have hfun : (Abelianization.map u : _ → _) =
        Additive.toMul ∘ I ∘ Additive.ofMul ∘ e.abelianizationCongr := by
      funext y
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective y
      exact congrArg Additive.toMul (hu c)
    rw [hfun]
    exact Additive.toMul.bijective.comp (hI.comp
      (Additive.ofMul.bijective.comp e.abelianizationCongr.bijective))
  exact ⟨key _ Ip (bijective_of_isUnit_det b Ip hℓ hunitS hp) fun c => (hIp c).1,
    key _ Im (bijective_of_isUnit_det b Im hℓ (M := S.transpose)
      (by rwa [Matrix.det_transpose]) fun i k => by rw [Matrix.transpose_apply, hm])
      fun c => (hIp c).2⟩

end Knot

namespace TwistedAlexanderB

/-- The orders of the Alexander module are the images under `T ↦ T⁻¹` of the polynomials of the
trivial representation. -/
theorem isOrderB_alexanderModule_iff {G : Type} [Group G] (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (Δ : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) (invert Δ) ↔
      IsGroupPolynomial φ (Representation.trivial ℤ G ℤ) 1 Δ := by
  refine (Alexander.isOrder_H1_iff φ hφ
    (Rep.of (coefficientRep φ (Representation.trivial ℤ G ℤ))) (fun g => ?_)
    (TensorProduct.AlgebraTensorModule.rid ℤ ℤ[T;T⁻¹] ℤ[T;T⁻¹]) Δ).symm
  change ∀ a : ℤ[T;T⁻¹] ⊗[ℤ] ℤ, coefficientRep φ (Representation.trivial ℤ G ℤ) g a = _
  intro a
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul p r =>
    change (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) •
      (Representation.trivial ℤ G ℤ g).baseChange ℤ[T;T⁻¹] (TensorProduct.tmul ℤ p r) = _
    rw [LinearMap.baseChange_tmul, Representation.trivial_apply]

/-- If `det (T S - Sᵀ)`, `S` of even size `r`, agrees up to a unit and inversion of the variable
with a monic polynomial of breadth `r`, then `S` is unimodular. -/
theorem isUnit_det_of_isMonic_of_breadth {g : ℕ} (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    {Δ : ℤ[T;T⁻¹]} (hmon : Δ.IsMonic) (hbr : Δ.breadth = ((2 * g : ℕ) : WithBot ℕ))
    (h : Associated ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det Δ ∨
      Associated ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det (invert Δ)) :
    IsUnit S.det := by
  set d := ((T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C).det with hd
  have hd' : d = (-S.transpose).seifertAlexander := by
    rw [hd, Matrix.seifertAlexander]
    congr 1
    ext i j
    simp [sub_eq_neg_add, add_comm]
  have hsupp : ∀ n, d.coeff n ≠ 0 → 0 ≤ n ∧ n ≤ (2 * g : ℕ) := fun n hn => by
    by_contra hcon
    refine hn ?_
    rw [hd']
    exact Knot.CrowellMurasugi.coeff_seifertAlexander_eq_zero _
      (by simp only [Fintype.card_fin]; omega)
  have htop : d.coeff (2 * g : ℕ) = S.det := by
    simpa [hd] using Alexander.coeff_det_T_smul_sub_transpose S
  have hbot : d.coeff 0 = S.det := by
    have h1 := Knot.CrowellMurasugi.coeff_seifertAlexander_reflect (-S.transpose)
      ((2 * g : ℕ) : ℤ)
    rw [← hd', Fintype.card_fin, sub_self, htop, pow_mul, neg_one_sq, one_pow, one_mul] at h1
    exact h1
  obtain ⟨N, hN, hu⟩ := hmon
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    exact hu.ne_zero rfl
  obtain ⟨a, b, hab, ha, hb, hrange, hbr'⟩ := exists_extremes_breadth hΔ0
  rw [hbr'] at hbr
  have hdiff : b - a = (2 * g : ℕ) := by
    have h' : (b - a).toNat = 2 * g := by exact_mod_cast hbr
    omega
  have hbN : b = N := le_antisymm
    (WithBot.coe_le_coe.1 (hN ▸ Finset.le_max (Finsupp.mem_support_iff.2 hb)))
    (hrange N hu.ne_zero).2
  subst hbN
  -- a unit times `Δ`, or times `invert Δ`
  have hunit : ∀ u : (ℤ[T;T⁻¹])ˣ, ∃ (k : ℤ) (ε : ℤ), IsUnit ε ∧
      ∀ (f : ℤ[T;T⁻¹]) (n : ℤ), (f * u).coeff (n + k) = ε * f.coeff n := by
    intro u
    obtain ⟨k, hk | hk⟩ := int_isUnit_iff.1 u.isUnit
    · refine ⟨k, 1, isUnit_one, fun f n => ?_⟩
      rw [hk, mul_comm, T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff n fun x _ => by omega]
    · refine ⟨k, -1, isUnit_one.neg, fun f n => ?_⟩
      rw [hk, mul_neg, mul_comm, T, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff n fun x _ => by omega]
      ring
  rcases h with h | h <;> obtain ⟨u, hu'⟩ := h.symm <;> obtain ⟨k, ε, hε, hmul⟩ := hunit u
  · have h1 : d.coeff (b + k) = ε * Δ.coeff b := by rw [← hu', hmul]
    have h2 : d.coeff (a + k) = ε * Δ.coeff a := by rw [← hu', hmul]
    have h1' := hsupp _ (h1 ▸ mul_ne_zero hε.ne_zero hb)
    have h2' := hsupp _ (h2 ▸ mul_ne_zero hε.ne_zero ha)
    rw [show b + k = ((2 * g : ℕ) : ℤ) by omega, htop] at h1
    exact h1 ▸ hε.mul hu
  · have h1 : d.coeff (-b + k) = ε * Δ.coeff b := by rw [← hu', hmul, invert_apply, neg_neg]
    have h2 : d.coeff (-a + k) = ε * Δ.coeff a := by rw [← hu', hmul, invert_apply, neg_neg]
    have h1' := hsupp _ (h1 ▸ mul_ne_zero hε.ne_zero hb)
    have h2' := hsupp _ (h2 ▸ mul_ne_zero hε.ne_zero ha)
    rw [show -b + k = 0 by omega, hbot] at h1
    exact h1 ▸ hε.mul hu

/-- **The splitting of a knot group under the degree condition.**  If for the generator `φ` the
twisted Alexander polynomials are monic of breadth `|G| (2 g(K) - 1) + div φ_α`, the group of the
exterior splits with height `φ` over a free group of rank `2 g(K)` with finitely generated base,
by injective push-offs that are bijective on the homomorphisms to abelian groups. -/
theorem exists_isSplitting_of_isMonic
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    (x₀ : T.exterior) (φ : FundamentalGroup T.exterior x₀ →* Multiplicative ℤ)
    (hφ : Subgroup.zpowers φ = ⊤)
    (hcond : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup T.exterior x₀ →* G),
      Function.Surjective α →
        ∃ Δ : LaurentPolynomial ℤ,
          IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
            ((Nat.card G * (2 * Knot.genus K - 1) + (φ.comp α.ker.subtype).divisibility : ℤ) :
              WithBot ℤ)) :
    ∃ (B : Type) (_ : Group B)
      (p m : FreeGroup (Fin (Knot.genus K) ⊕ Fin (Knot.genus K)) →* B)
      (j : B →* FundamentalGroup T.exterior x₀) (t : FundamentalGroup T.exterior x₀),
      IsSplitting φ p m j t ∧ Function.Injective p ∧ Function.Injective m ∧
        Function.Injective j ∧ Group.FG B ∧
        ∀ (C : Type) [CommGroup C], (Function.Bijective fun β : B →* C => β.comp p) ∧
          Function.Bijective fun β : B →* C => β.comp m := by
  obtain ⟨hs, hker⟩ := surjective_and_ker_eq_commutator_of_zpowers_eq_top T x₀ φ hφ
  -- the knot in space and its surface
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  have hgenus : Knot.genus K = Knot.genus k := by
    rw [Knot.genus_eq_of_isotopic_sphere hk, Knot.genus_toSphere]
  obtain ⟨F₀, hF₀⟩ := Knot.exists_isSeifertSurface k
  obtain ⟨F, hF, hg⟩ := Knot.exists_isSeifertSurface_genus hF₀
  obtain ⟨ν, S, ⟨-, hint, hedge, hν, hunit, ho⟩, hOn⟩ := hF.exists_isSeifertMatrixOn hg
  have hB := hF.isPathConnected_diff
  have hfree := fun b₀ => hF.nonempty_mulEquiv_freeGroup hg b₀
  have hFc := hF.isCompact
  rw [Knot.carrier_eq_range_of_knot k] at hint hedge hB hfree
  have hK : IsClosed (range (k 0)) := (k.isCompact_range_component 0).isClosed
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w h1 h2 => (ho γ w h1 h2).1
  have hdet : (S - S.transpose).det = 1 := by
    obtain ⟨y₀, a, b, hsm, hb, hSev⟩ := id hOn
    exact (Knot.det_seifertMatrix_sub_transpose hK hFc hint hedge hν hunit ho' hg
      (fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
        fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩) a hsm b hb S hSev).2
  obtain ⟨b₀, x, n, hn, B, _, p, m, j, t, hsplit, hkern, hord, hab⟩ :=
    Knot.exists_isSplitting_of_surface hK (range_nonempty _) hFc hint hedge hν hunit ho' hg hB
      (Knot.isCyclic_abelianization_fundamentalGroup_compl_range k) hOn hdet
  obtain ⟨eA⟩ := hfree b₀
  -- the group of the exterior and that of the complement in space
  obtain ⟨Ψ, hΨ⟩ := hk.exists_mapDiffeo_sphere
  have hcar : Ψ.toHomeomorph '' K.carrier = k.toSphere.carrier := by
    rw [← hΨ, Knot.Link.carrier_mapDiffeo]
    rfl
  let y := T.exteriorHomotopyEquiv x₀
  let E : ↥K.complement ≃ₜ ↥k.toSphere.complement :=
    Ψ.toHomeomorph.subtype fun z => by
      show z ∉ K.carrier ↔ Ψ.toHomeomorph z ∉ k.toSphere.carrier
      rw [← hcar, Ψ.toHomeomorph.injective.mem_set_image]
  obtain ⟨f⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_toSphere k x (E y)
  let eT := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x₀
  let θ : FundamentalGroup T.exterior x₀ ≃* FundamentalGroup ↥(range (k 0))ᶜ x :=
    eT.trans ((MulEquiv.ofBijective (FundamentalGroup.map E y)
      (FundamentalGroup.map_homeomorph_bijective E y)).trans f)
  obtain ⟨φ', hφ'⟩ : ∃ φ', φ.comp θ.symm.toMonoidHom = φ' := ⟨_, rfl⟩
  have hθ : φ'.comp θ.toMonoidHom = φ := by
    ext g
    simp [← hφ']
  have hs' : Function.Surjective φ' := hφ' ▸ hs.comp θ.symm.surjective
  have hker' : φ'.ker = commutator (FundamentalGroup ↥(range (k 0))ᶜ x) := by
    rw [← Alexander.map_commutator_mulEquiv θ, ← hker]
    ext z
    simp [← hφ', MonoidHom.mem_ker]
  -- the trivial quotient
  obtain ⟨Δ, hΔ, hmon, hbr⟩ := hcond PUnit 1 fun u => ⟨1, Subsingleton.elim _ _⟩
  set α : FundamentalGroup T.exterior x₀ →* PUnit := 1
  have hαtop : α.ker = ⊤ := MonoidHom.ker_one
  let eK : ↥α.ker ≃* FundamentalGroup T.exterior x₀ :=
    (MulEquiv.subgroupCongr hαtop).trans Subgroup.topEquiv
  have hsK : Function.Surjective (φ.comp α.ker.subtype) :=
    hs.comp fun g => ⟨⟨g, hαtop ▸ Subgroup.mem_top g⟩, rfl⟩
  have hΔT : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hs) (invert Δ) := by
    have h1 : IsGroupPolynomial (φ.comp α.ker.subtype)
        (Representation.trivial ℤ ↥α.ker ℤ) 1 Δ :=
      Module.IsOrderB.map_linearEquiv (groupModuleLeftRegularEquiv φ α
        (fun u => ⟨1, Subsingleton.elim _ _⟩) 1)
        ((isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).1 hΔ)
    exact (Alexander.isOrder_congr (φ.comp α.ker.subtype) hsK φ hs eK (by ext g; rfl) _).1
      ((isOrderB_alexanderModule_iff _ hsK Δ).2 h1)
  have hΔ' := (Alexander.isOrder_congr φ hs φ' hs' θ hθ _).1 hΔT
  have hdiv : (φ.comp α.ker.subtype).divisibility = 1 :=
    divisibility_eq_one_of_surjective _ hsK
  have hbr' : Δ.breadth = ((2 * Knot.genus k : ℕ) : WithBot ℕ) := by
    rw [Nat.card_unique, hdiv, hgenus] at hbr
    refine WithBot.map_injective Nat.cast_injective (hbr.trans ?_)
    show _ = (((2 * Knot.genus k : ℕ) : ℤ) : WithBot ℤ)
    congr 1
    push_cast
    ring
  -- the splitting with height `φ'`
  obtain ⟨p', m', j', t', hsplit', hunimod⟩ : ∃ (p' m' : FundamentalGroup ↥(F \ range (k 0)) b₀ →* B)
      (j' : B →* FundamentalGroup ↥(range (k 0))ᶜ x) (t' : FundamentalGroup ↥(range (k 0))ᶜ x),
      IsSplitting φ' p' m' j' t' ∧
        Function.Bijective (Abelianization.map p') ∧ Function.Bijective (Abelianization.map m') := by
    rcases Alexander.eq_or_eq_inv_of_ker_eq hn hs' (hkern.trans hker'.symm) with h | h
    · refine ⟨p, m, j, t, h ▸ hsplit, hab (isUnit_det_of_isMonic_of_breadth S hmon hbr' (Or.inr ?_))⟩
      subst h
      exact Alexander.associated_of_isOrder hord hΔ'
    · refine ⟨m, p, j, t⁻¹, h ▸ hsplit.inv,
        (hab (isUnit_det_of_isMonic_of_breadth S hmon hbr' (Or.inl ?_))).symm⟩
      subst h
      have h1 := (Alexander.isOrder_inv_iff n hn hs' (invert Δ)).2 hΔ'
      rw [involutive_invert] at h1
      exact Alexander.associated_of_isOrder hord h1
  have hfin := hsplit'.congr θ.symm (φ' := φ) hφ' eA.symm
  have hab' : ∀ (C : Type) [CommGroup C],
      (Function.Bijective fun β : B →* C => β.comp (p'.comp eA.symm.toMonoidHom)) ∧
        Function.Bijective fun β : B →* C => β.comp (m'.comp eA.symm.toMonoidHom) := by
    intro C _
    have hA : ∀ u : FundamentalGroup ↥(F \ range (k 0)) b₀ →* B,
        Function.Bijective (Abelianization.map u) →
        Function.Bijective fun β : B →* C => β.comp (u.comp eA.symm.toMonoidHom) := by
      intro u hu
      have hu' : Function.Bijective (Abelianization.map (u.comp eA.symm.toMonoidHom)) := by
        rw [← Abelianization.map_comp]
        exact hu.comp eA.symm.abelianizationCongr.bijective
      exact MonoidHom.bijective_comp_of_bijective_abelianizationMap hu' C
    exact ⟨hA p' hunimod.1, hA m' hunimod.2⟩
  -- deficiency one
  obtain ⟨n', r, ⟨eP⟩⟩ := K.exists_deficiency_one_presentation y
  let q : FreeGroup (Fin (n' + 1)) →* FundamentalGroup T.exterior x₀ :=
    (eP.trans eT.symm).toMonoidHom.comp (PresentedGroup.mk (Set.range r))
  have hq : Function.Surjective q :=
    (eP.trans eT.symm).surjective.comp (PresentedGroup.mk_surjective _)
  have hqk : q.ker = Subgroup.normalClosure (Set.range r) := by
    have h : q.ker = (PresentedGroup.mk (Set.range r)).ker := by
      ext w
      exact (eP.trans eT.symm).map_eq_one_iff
    rw [h]
    exact QuotientGroup.ker_mk' _
  have : Group.FG (FundamentalGroup T.exterior x₀) := Group.fg_of_surjective hq
  obtain ⟨hip, him⟩ := hfin.injective_pushOffs (MulEquiv.refl _) hq
    (fun i => MonoidHom.mem_ker.1 (hqk.ge (Subgroup.subset_normalClosure ⟨i, rfl⟩))) hqk.le hab'
  rw [hgenus]
  exact ⟨B, _, _, _, _, _, hfin, hip, him, hfin.injective hip him, hfin.fg_base hip him, hab'⟩

end TwistedAlexanderB
