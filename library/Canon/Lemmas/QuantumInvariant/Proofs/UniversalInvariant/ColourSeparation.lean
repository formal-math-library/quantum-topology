/-
Each colouring of the components of a link separately: the coloured trace of a closed braid from the
universal invariant of a bottom tangle.
-/
import Canon.Bridge.Proofs.HenningsSmall.BraidValue
import Canon.Bridge.Proofs.QuantumLie.HomologySphereLie
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeylTwist
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.ChargedBraid
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.ChargedTangle
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.ColouredTrace
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.FramedClosure
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.Separation

/-!
# The coloured trace of a closed braid from the universal invariant

Let a framed link be the closure of a bottom tangle and of a braid, and let a module of the quantum
group belong to each component. Then the trace of the braid in these modules is the product of their
quantum traces at the universal invariant of the bottom tangle.

A ribbon Hopf algebra gives this only for the sum over all colourings of the components by a set of
modules. With charges on the modules and all framings of the link, the twists of the modules are
pairwise different, and the terms of the sums are determined.

## Main results

* `QuantumInvariant.sum_prod_mul_lift_universalInvariant`: the sum over all colourings.
* `QuantumInvariant.colouredTrace_of_framing`: the trace of the closed braid and the framings.
* `QuantumInvariant.mk_colouredTrace_eq_lift`: each colouring.
-/

noncomputable section

open scoped Manifold TensorProduct
open Canon (BraidBeads.closedWordValue IsRibbonElement IsAdInvariant balancedElement)
open Canon.BottomTangleDiagram Canon.FormalQuantumGroup QuantumGroup

namespace QuantumInvariant

section Charged

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) {J : Type*} [Fintype J] {χ : J → H →ₗ[k] k}
  (hχ : ∀ j, IsAdInvariant (χ j)) (θ : J → kˣ) (hθ : ∀ j x, χ j (v * x) = θ j * χ j x)
  {Γ : Type*} [CommRing Γ] [Fintype Γ] [DecidableEq Γ] (ψ : AddChar Γ kˣ) (c : J → Γ)

include hχ hθ in
/-- **The sum over all colourings.** For invariant functionals with charges, on which the ribbon
element is a scalar, the products of the functionals at the universal invariant of a bottom tangle,
times the twists to the powers of the framings and the character at the linking matrix, add up to
the bead value of every braid that closes to the link with these framings. -/
theorem sum_prod_mul_lift_universalInvariant {w : List (List Diagram.Elementary)} {n m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : Diagram.Sliced.IsClosureLink w n L) (f : Fin n → ℤ) {u : List (Fin (m + 1 - 1) × Bool)}
    {e : Fin n → ReshetikhinTuraev.Component u}
    (hu : Braid.IsFramedClosure u ⟨L.toLink, fun i => L.framing i + f i⟩ e) :
    ∑ g : Fin n → J, (∏ i, (((θ (g i))⁻¹ * ψ (c (g i) * c (g i))) ^ f i : kˣ) : k) *
        (((∏ i, ∏ j, ψ (c (g i) * c (g j)) ^ L.toLink.linkingMatrix L.framing i j : kˣ) : k) *
          PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
            fun i => χ (g i)) (Canon.universalInvariant hv hw.1.toDiagram)) =
      BraidBeads.closedWordValue
        (ChargedAlgebra.isRibbonElement_ribbon ((Units.coeHom k).compAddChar ψ) hv)
        ((∑ j, χ j ∘ₗ (ChargedAlgebra.ev k (c j)).toLinearMap) ∘ₗ
          LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement
            (ChargedAlgebra.isRibbonElement_ribbon ((Units.coeHom k).compAddChar ψ) hv)))) u := by
  set ψ' := (Units.coeHom k).compAddChar ψ
  set hv' := ChargedAlgebra.isRibbonElement_ribbon ψ' hv
  set χ' : J → ChargedAlgebra Γ H →ₗ[k] k := fun j => χ j ∘ₗ (ChargedAlgebra.ev k (c j)).toLinearMap
    with hχ'
  obtain ⟨F, l, hF, hl⟩ := hw.exists_representsFramed_isLabelledClosure f hu
  have hsum : IsAdInvariant (∑ j, χ' j) := fun a x => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => ChargedAlgebra.isAdInvariant_comp_ev (hχ j) (c j) a x
  have hscalar : ∀ j x, χ' j (ChargedAlgebra.ribbon ψ' v * x) =
      (θ j * ψ (-(c j * c j)) : kˣ) * χ' j x := fun j x => by
    show χ j (ChargedAlgebra.ev k (c j) (_ * x)) = _
    rw [map_mul, ChargedAlgebra.ev_ribbon, smul_mul_assoc, map_smul, hθ, Units.val_mul, mul_assoc]
    exact mul_left_comm ..
  rw [← lift_universalInvariant_eq_closedWordValue hv' hsum hw.1.toDiagram hF hl]
  have hpow : ∀ i, (∑ j, χ' j) ∘ₗ LinearMap.mulLeft k
      ((hv'.isUnit.unit ^ (-f i) : (ChargedAlgebra Γ H)ˣ) : ChargedAlgebra Γ H) =
      ∑ j, (((θ j)⁻¹ * ψ (c j * c j)) ^ f i : kˣ) • χ' j := fun i => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_ribbon_zpow_mul hv' _ (hscalar j), AddChar.map_neg_eq_inv, zpow_neg, ← inv_zpow,
      mul_inv, inv_inv]
    rfl
  simp only [hpow]
  refine Eq.trans ?_ (LinearMap.congr_fun (lift_mkPiAlgebra_compLinearMap_sum
    (fun i j => ((((θ j)⁻¹ * ψ (c j * c j)) ^ f i : kˣ) : k)) χ') _).symm
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ => congrArg (_ * ·) (.symm ?_)
  exact ChargedTangle.lift_universalInvariant (ev := ChargedAlgebra.ev k)
    (R' := ChargedAlgebra.rMatrix ψ' R) (R := R) (v' := ChargedAlgebra.ribbon ψ' v) (v := v)
    ChargedAlgebra.ev_antipode (β := fun a b => ψ (a * b))
    (fun a b => by rw [neg_mul, AddChar.map_neg_eq_inv])
    (fun a b => by rw [mul_neg, AddChar.map_neg_eq_inv]) (ChargedAlgebra.evPair_rMatrix ψ' R) hv' hv
    (ChargedAlgebra.ev_balancedElement ψ' hv) hw (c ∘ g) fun i => χ (g i)

end Charged

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {d : I → ℂˣ} {w₀ : List I}

/-- The twist of a colour is inverse to the scalar of the ribbon element. -/
theorem laurentParam_zpow_scaledCasimir (h : IsStandardData C.toOther d w₀)
    (hd : ∃ i, C.d i = 1) (g : I → ℕ) :
    (laurentParam ((C.index : ℂ)⁻¹)) ^ IsKnotValue.scaledCasimir C (fun i => (g i : ℤ)) =
      (Units.map (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).toMonoidHom
        (ribbonScalar C.toOther w₀ ℂ fun i => (g i : ℤ)))⁻¹ := by
  have : Nonempty I := ⟨hd.choose⟩
  have hC : C.IsFiniteType := SharedLemmasB.isFiniteType_of_toOther h.isFiniteType
  have h1 := Published3.Links.WeylTwist.twistScalar_eq hC hd (laurentParam ((C.index : ℂ)⁻¹)) g
  rw [h.ribbonScalar_eq_formalRMatrixRoot_zpow, zpow_neg, map_inv, inv_inv, map_zpow]
  refine h1.trans (congrArg (· ^ _) ?_)
  rw [laurentParam_inv_index_zpow hC (Int.ediv_mul_cancel
    (C.natCast_connectionIndex_toOther hC ▸ Int.natCast_dvd_natCast.2
      h.isFiniteType.weightDenominator_dvd_connectionIndex)), laurentParam]
  refine congrArg (fun t : ℂ => Units.map _ (Canon.QuantumGroup.formalExp t)) ?_
  simp
  ring

/-- **The trace of a closed braid and the framings.** A change of the framings by `f` multiplies the
trace by the twists of the colours to the powers `f`. -/
theorem colouredTrace_of_framing (hd : ∃ i, C.d i = 1) (h : IsStandardData C.toOther d w₀)
    {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
    (Λ : ∀ j, LatticeRep C.toOther (1 : ℂ) d (size j)) {g : J → I → ℕ} {top : ∀ j, Fin (size j)}
    (hΛ : ∀ j, IsSimpleLattice (Λ j) (fun i => (g j i : ℤ)) (top j)) {n m m' : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {u : List (Fin (m - 1) × Bool)} {e : Fin n → ReshetikhinTuraev.Component u}
    (hu : Braid.IsFramedClosure u L e) (f : Fin n → ℤ) {u' : List (Fin (m' - 1) × Bool)}
    {e' : Fin n → ReshetikhinTuraev.Component u'}
    (hu' : Braid.IsFramedClosure u' ⟨L.toLink, fun i => L.framing i + f i⟩ e')
    {κ : ReshetikhinTuraev.Component u → J} {κ' : ReshetikhinTuraev.Component u' → J}
    (hκ : κ' ∘ e' = κ ∘ e) :
    colouredTrace Λ h (κ' ∘ ReshetikhinTuraev.Component.mk u') u' =
      ((∏ i, (ribbonScalar C.toOther w₀ ℂ fun j => (g (κ (e i)) j : ℤ)) ^ (-f i) :
        (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
          colouredTrace Λ h (κ ∘ ReshetikhinTuraev.Component.mk u) u := by
  have h1 := (isLinkValue_colouredTrace hd h Λ hΛ hu κ).of_framing fun i => L.framing i + f i
  have h2 := isLinkValue_colouredTrace hd h Λ hΛ hu' κ'
  have hκ' : (fun c i => (g (κ' (e' c)) i : ℤ)) = fun c i => (g (κ (e c)) i : ℤ) :=
    funext fun c => funext fun i => by rw [← Function.comp_apply (f := κ'), hκ]; rfl
  rw [hκ'] at h2
  refine IsFractionRing.injective (PowerSeries ℂ) (LaurentSeries ℂ) ((h2.unique h1).trans ?_)
  rw [map_mul]
  congr 1
  simp only [laurentParam_zpow_scaledCasimir h hd, add_sub_cancel_left]
  simp only [inv_zpow', Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← map_zpow]
  rfl

/-- The linking matrix of a link with the framings changed. -/
theorem prod_prod_zpow_linkingMatrix_add {G : Type*} [CommGroup G] {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (fr f : Fin n → ℤ)
    (β : Fin n → Fin n → G) :
    ∏ i, ∏ j, β i j ^ L.linkingMatrix (fun i => fr i + f i) i j =
      (∏ i, β i i ^ f i) * ∏ i, ∏ j, β i j ^ L.linkingMatrix fr i j := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : ∀ j, β i j ^ L.linkingMatrix (fun i => fr i + f i) i j =
      (if i = j then β i j ^ f i else 1) * β i j ^ L.linkingMatrix fr i j := fun j => by
    rcases eq_or_ne i j with rfl | hij
    · simp [Knot.Link.linkingMatrix, zpow_add, mul_comm]
    · simp [Knot.Link.linkingMatrix, hij]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, if_true]

/-- **Each colouring.** If a framed link is the closure of a bottom tangle and of a braid, the trace
of the braid in the modules of the components is the product of their quantum traces at the
universal invariant of the bottom tangle. -/
theorem mk_colouredTrace_eq_lift [IsSymmetrisedCartan C.toOther.a d] (hd : ∃ i, C.d i = 1)
    (h : IsStandardData C.toOther d w₀)
    {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
    (Λ : ∀ j, LatticeRep C.toOther (1 : ℂ) d (size j)) {g : J → I → ℕ} {top : ∀ j, Fin (size j)}
    (hΛ : ∀ j, IsSimpleLattice (Λ j) (fun i => (g j i : ℤ)) (top j))
    (htop : ∀ j, (Λ j).IsHighest (top j) fun i => (g j i : ℤ))
    {w : List (List Diagram.Elementary)} {n m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hw : Diagram.Sliced.IsClosureLink w n L)
    {u : List (Fin (m - 1) × Bool)} {e : Fin n → ReshetikhinTuraev.Component u}
    (hu : Braid.IsFramedClosure u L e) (κ : ReshetikhinTuraev.Component u → J) (N : ℕ) :
    Ideal.Quotient.mk _ (colouredTrace Λ h (κ ∘ ReshetikhinTuraev.Component.mk u) u) =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (TruncScalar ℂ N) (Fin n)
          (TruncScalar ℂ N)).compLinearMap fun i =>
        truncFunctional (N := N) ((Λ (κ (e i))).toMatrixRep.balancedTrace w₀))
        (Canon.universalInvariant (isRibbonElement_truncRibbon (N := N) h) hw.1.toDiagram) := by
  have hI : Nonempty I := ⟨hd.choose⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := by
      rcases m with _ | m
      · rfl
      · exact (hu.bijective.surjective (ReshetikhinTuraev.Component.mk u 0)).choose.elim0
    obtain rfl : u = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    refine Eq.trans ?_ (congrArg _ (Canon.universalInvariant_of_slices_nil _ _
      (Canon.BottomTangleDiagram.slices_eq_nil _))).symm
    simp [colouredTrace, colourPivot, Matrix.trace]
  obtain ⟨p, hp, ψ₀, c, hψ⟩ := exists_addChar_mul_self_ne J
  let π : PowerSeries ℂ →+* TruncScalar ℂ N := Ideal.Quotient.mk _
  let ψ : AddChar (ZMod p) (TruncScalar ℂ N)ˣ := AddChar.toMonoidHomEquiv.symm
    (AddChar.toMonoidHomEquiv ((π.comp PowerSeries.C).toMonoidHom.compAddChar ψ₀)).toHomUnits
  have hv := isRibbonElement_truncRibbon (N := N) h
  let χ := fun j => truncFunctional (N := N) ((Λ j).toMatrixRep.balancedTrace w₀)
  let θ : J → (PowerSeries ℂ)ˣ := fun j => ribbonScalar C.toOther w₀ ℂ fun i => (g j i : ℤ)
  let θ' : J → (TruncScalar ℂ N)ˣ := fun j => Units.map π.toMonoidHom (θ j)
  let E : Fin n ≃ ReshetikhinTuraev.Component u := Equiv.ofBijective e hu.bijective
  let B : (Fin n → J) → (TruncScalar ℂ N)ˣ := fun g =>
    ∏ i, ∏ j, ψ (c (g i) * c (g j)) ^ L.toLink.linkingMatrix L.framing i j
  suffices key : (fun g : Fin n → J => (B g : TruncScalar ℂ N) *
        π (colouredTrace Λ h ((g ∘ E.symm) ∘ ReshetikhinTuraev.Component.mk u) u)) = fun g =>
      (B g : TruncScalar ℂ N) * PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (TruncScalar ℂ N)
        (Fin n) (TruncScalar ℂ N)).compLinearMap fun i => χ (g i))
          (Canon.universalInvariant hv hw.1.toDiagram) by
    refine Eq.trans (congrArg (fun f => π (colouredTrace Λ h (f ∘ ReshetikhinTuraev.Component.mk u)
      u)) (funext fun a => ?_)) ((B (κ ∘ e)).isUnit.mul_left_cancel (congrFun key (κ ∘ e)))
    exact congrArg κ (E.apply_symm_apply a).symm
  have hone : ∀ j, PowerSeries.constantCoeff (((θ j)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 :=
    fun j => by
      have h1 := congrArg (PowerSeries.constantCoeff (R := ℂ)) (θ j).mul_inv
      rwa [map_mul, map_one, show PowerSeries.constantCoeff (θ j : PowerSeries ℂ) = 1 from
        Canon.QuantumGroup.constantCoeff_formalExp _, one_mul] at h1
  refine eq_of_sum_prod_pow_mul_eq (ξ := fun j => (((θ' j)⁻¹ * ψ (c j * c j) : (TruncScalar ℂ N)ˣ) :
    TruncScalar ℂ N)) (isUnit_sub_of_addChar_ne hψ π hone) fun f => ?_
  obtain ⟨m', u', e', hu'⟩ := Knot.IntFramedLink.exists_isFramedClosure
    (⟨L.toLink, fun i => L.framing i + f i⟩ : Knot.IntFramedLink (𝓡 3) _ n)
  obtain ⟨m', rfl⟩ : ∃ m'', m' = m'' + 1 := by
    rcases m' with _ | m'
    · obtain ⟨a, -⟩ := Quotient.exists_rep (e' ⟨0, hn⟩)
      exact a.elim0
    · exact ⟨m', rfl⟩
  have key := sum_prod_mul_lift_universalInvariant hv (χ := χ)
    (fun j => (Λ j).toMatrixRep.isAdInvariant_truncFunctional_balancedTrace h) θ'
    (fun j x => truncFunctional_balancedTrace_truncRibbon_mul h (htop j) (hΛ j)
        (fun i => Int.natCast_nonneg _) x) ψ c hw (fun i => (f i : ℤ)) hu'
  rw [ChargedBraid.closedWordValue_eq_sum_colouredTrace h Λ (fun j => ⟨_, _, hΛ j⟩) ψ c hu'] at key
  simp only [zpow_natCast, Units.val_pow_eq_pow_val] at key
  refine Eq.trans ?_ key.symm
  let E' : Fin n ≃ ReshetikhinTuraev.Component u' := Equiv.ofBijective e' hu'.bijective
  refine Fintype.sum_equiv (E'.arrowCongr (Equiv.refl J)) _ _ fun x => ?_
  have hx : ((E'.arrowCongr (Equiv.refl J)) x) ∘ e' = (x ∘ E.symm) ∘ e := funext fun i => by
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq]
    exact congrArg x ((E'.symm_apply_apply i).trans (E.symm_apply_apply i).symm)
  have hxe : ∀ i, (E'.arrowCongr (Equiv.refl J)) x (e' i) = x i := fun i =>
    (congrFun hx i).trans (congrArg x (E.symm_apply_apply i))
  rw [colouredTrace_of_framing hd h Λ hΛ hu (fun i => (f i : ℤ)) hu' hx]
  have hxE : ∀ i, (x ∘ E.symm) (e i) = x i := fun i => congrArg x (E.symm_apply_apply i)
  simp only [hxe, hxE]
  have hθ' : π ((∏ i, (θ (x i)) ^ (-(f i : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      ((∏ i, (θ' (x i))⁻¹ ^ f i : (TruncScalar ℂ N)ˣ) : TruncScalar ℂ N) := by
    simp only [zpow_neg, zpow_natCast]
    exact congrArg Units.val (map_prod (Units.map π.toMonoidHom) _ _)
  have hB := congrArg (Units.val (α := TruncScalar ℂ N)) (prod_prod_zpow_linkingMatrix_add L.toLink
    L.framing (fun i => (f i : ℤ)) fun i j => ψ (c (x i) * c (x j)))
  refine Eq.trans ?_ (congrArg₂ (· * ·) hB
    ((map_mul π _ _).trans (congrArg (· * _) hθ'))).symm
  simp only [zpow_natCast, mul_pow, Finset.prod_mul_distrib, Units.val_mul, Units.coe_prod,
    Units.val_pow_eq_pow_val, B]
  ring

end QuantumInvariant
