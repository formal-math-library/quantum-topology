/-
Transfers of the universal bundle of a capped surface with any given value of the Euler class.
-/
import Canon.Lemmas.StableMappingClass.Capping.Existence
import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence
import Canon.Lemmas.StableMappingClass.FibreIntegral.FundamentalClass
import Canon.Lemmas.StableMappingClass.Examples.CappedPushes
import Canon.Lemmas.StableMappingClass.ExtensionClass.SurfaceCycle
import Canon.StableMappingClass.SurfaceBundle

/-!
# Integration along the fibres of a universal bundle of capped surfaces

The fundamental cycle of the fibre is a cycle on which the vertical Euler class is not zero, so
classes are integrated along transfers on which it takes any given nonzero value.

## Main results

* `StableMappingClass.exists_capping_integral`.
* `StableMappingClass.iCocycles_zero_eq_of_π_eq`.
-/

open CategoryTheory groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

section Cycle

variable {G B : Type} [Group G] [Group B] {g : ℕ}

/-- The first letter of a handle in a bundle. -/
private def letterA (ι : Surface.surfaceGroup g →* B) (i : Fin g) : B :=
  ι (Surface.surfaceGroup.genA i)

/-- The second letter of a handle in a bundle. -/
private def letterB (ι : Surface.surfaceGroup g →* B) (i : Fin g) : B :=
  ι (Surface.surfaceGroup.genB i)

/-- The commutator of a handle in a bundle. -/
private def handleWord (ι : Surface.surfaceGroup g →* B) (i : Fin g) : B :=
  letterA ι i * letterB ι i * (letterB ι i * letterA ι i)⁻¹

/-- The fundamental cycle of the fibre, as a chain. -/
private def fundamentalChain (ι : Surface.surfaceGroup g →* B) : FibreChain ℚ G B 2 :=
  let s (u v : B) : FibreChain ℚ G B 2 := Finsupp.single (1, ![u, v]) 1
  ∑ i, (s (letterA ι i) (letterB ι i) - s (letterB ι i) (letterA ι i) -
    s (handleWord ι i) (letterB ι i * letterA ι i) +
    s (Fin.partialProd (handleWord ι) i.castSucc) (handleWord ι i))

/-- The product of the commutators is trivial. -/
private theorem prod_handleWord (ι : Surface.surfaceGroup g →* B) :
    Fin.partialProd (handleWord ι) (Fin.last g) = 1 := by
  refine Eq.trans ?_ ((congrArg ι Surface.surfaceGroup.prod_handles).trans (map_one ι))
  simp only [Fin.partialProd, Fin.val_last, List.take_of_length_le, List.length_ofFn, le_refl,
    map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp [handleWord, letterA, letterB, mul_inv_rev, mul_assoc]

/-- The fundamental chain is a cycle of the fibre. -/
private theorem fundamentalChain_cycle {p : B →* G} {ι : Surface.surfaceGroup g →* B}
    (hι : ∀ v, p (ι v) = 1) : fibreBoundary p 1 (fundamentalChain (G := G) ι) = 0 := by
  have e : ∀ u v : B, p u = 1 →
      fibreBoundary p 1 (Finsupp.single (1, ![u, v]) (1 : ℚ)) =
        Finsupp.single (1, ![v]) 1 - Finsupp.single (1, ![u * v]) 1 +
          Finsupp.single (1, ![u]) 1 := by
    intro u v hu
    rw [fibreBoundary_single, Fin.sum_univ_two]
    have h1 : (fun i : Fin 1 => ![u, v] i.succ) = ![v] := by funext i; fin_cases i; rfl
    have h2 : Fin.contractNth 0 (· * ·) ![u, v] = ![u * v] := by funext i; fin_cases i; rfl
    have h3 : Fin.contractNth 1 (· * ·) ![u, v] = ![u] := by funext i; fin_cases i; rfl
    rw [h1, h2, h3]
    simp [hu]
    abel
  have hA : ∀ i, p (letterA ι i) = 1 := fun i => hι _
  have hB : ∀ i, p (letterB ι i) = 1 := fun i => hι _
  have hh : ∀ i, p (handleWord ι i) = 1 := fun i => by simp [handleWord, hA, hB]
  have hP : ∀ j, p (Fin.partialProd (handleWord ι) j) = 1 := fun j => by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih => rw [Fin.partialProd_succ, map_mul, ih, hh, one_mul]
  let f (j : Fin (g + 1)) : FibreChain ℚ G B 1 :=
    Finsupp.single (1, ![Fin.partialProd (handleWord ι) j]) 1
  simp only [fundamentalChain, map_sum]
  rw [Finset.sum_congr rfl (g := fun i => f i.castSucc - f i.succ) fun i _ => ?_,
    Finset.sum_sub_distrib]
  · have h1 := Fin.sum_univ_castSucc f
    have h2 := Fin.sum_univ_succ f
    have h0 : f 0 = f (Fin.last g) := by
      simp only [f, Fin.partialProd_zero]
      exact congrArg (fun b => Finsupp.single ((1 : G), ![b]) (1 : ℚ))
        (prod_handleWord ι).symm
    rw [h1, h0] at h2
    linear_combination (norm := abel) h2
  · simp only [map_add, map_sub, f, Fin.partialProd_succ, e _ _ (hA i), e _ _ (hB i),
      e _ _ (hh i), e _ _ (hP _)]
    rw [show handleWord ι i * (letterB ι i * letterA ι i) = letterA ι i * letterB ι i from
      inv_mul_cancel_right _ _]
    abel

end Cycle

/-- There are no coboundaries in degree zero: the class determines the cocycle. -/
theorem iCocycles_zero_eq_of_π_eq {k G : Type} [CommRing k] [Group G]
    {w w' : cocycles (Rep.trivial k G k) 0}
    (h : π (Rep.trivial k G k) 0 w = π (Rep.trivial k G k) 0 w') (x : Fin 0 → G) :
    iCocycles (Rep.trivial k G k) 0 w x = iCocycles (Rep.trivial k G k) 0 w' x := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  have h' : π (Rep.trivial k G k) 0 (w - w') = 0 := by rw [map_sub, h, sub_self]
  rw [TrivialCup.π_eq_zero_iff] at h'
  obtain ⟨v, hv⟩ := h'
  rw [← hv, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i,
    (inhomogeneousCochains _).shape _ _ (by simp)]
  rfl

open Surface in
/-- No nontrivial power of the surface relator is central in the free group: the free group acts
on the line by affine maps, with the relator acting as a translation. -/
private theorem eq_zero_of_surfaceRelator_pow_central {g n : ℕ} (hg : 1 ≤ g)
    (h : ∀ v : FreeGroup (Fin g ⊕ Fin g),
      v * surfaceRelator g ^ n = surfaceRelator g ^ n * v) : n = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Equiv.Perm ℚ, ∀ x, A x = 2 * x :=
    ⟨⟨fun x => 2 * x, fun x => x / 2, fun x => show 2 * x / 2 = x by ring,
      fun x => show 2 * (x / 2) = x by ring⟩, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Equiv.Perm ℚ, ∀ x, T x = x + 1 :=
    ⟨Equiv.addRight 1, fun _ => rfl⟩
  have hTk : ∀ (k : ℕ) (x : ℚ), (T ^ k) x = x + k := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hT]
      push_cast
      ring
  have hAT : A * T = T * T * A := Equiv.ext fun x => by
    simp only [Equiv.Perm.mul_apply, hA, hT]
    ring
  have hc : A * (T * (A⁻¹ * T⁻¹)) = T := by
    rw [← mul_assoc, ← mul_assoc, hAT, mul_inv_cancel_right, mul_inv_cancel_right]
  let φ : FreeGroup (Fin g ⊕ Fin g) →* Equiv.Perm ℚ :=
    FreeGroup.lift (Sum.elim (fun _ => A) fun _ => T)
  have hφ : φ (surfaceRelator g) = T ^ g := by
    simp [φ, surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def, mul_assoc, hc]
  have hof : φ (FreeGroup.of (Sum.inl ⟨0, hg⟩)) = A := by simp [φ]
  have h' := congrArg φ (h (FreeGroup.of (Sum.inl ⟨0, hg⟩)))
  rw [map_mul, map_mul, map_pow, hφ, hof, ← pow_mul] at h'
  have h0 := DFunLike.congr_fun h' (0 : ℚ)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hTk, hTk, hA, hA] at h0
  have h1 : ((g * n : ℕ) : ℚ) = 0 := by linear_combination h0
  exact (Nat.mul_eq_zero.1 (Nat.cast_eq_zero.1 h1)).resolve_left (by omega)

open Set Function Surface FundamentalGroup in
/-- A boundary twist of a surface of positive genus with one boundary circle has infinite order. -/
theorem not_isOfFinOrder_boundaryTwist {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} (hS : IsOfType S g 1 0) (hg : 1 ≤ g)
    {t : Surface.Mod o (∅ : Set S)} (ht : IsLeftBoundaryTwist o t) : ¬ IsOfFinOrder t := by
  have := hS.t2Space
  have hb : (𝓡∂ 2).boundary S = {y : S | ¬ IsPlanarAt y} :=
    boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin
  have hpc : IsPathConnected ((𝓡∂ 2).boundary S) := by
    have h := BirmanCraggs.isPathConnected_boundary_of_isOfType hS
    rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt, ← hb] at h
  obtain ⟨x, hx⟩ := hpc.nonempty
  obtain ⟨b, hbe, hbx, -, -, hr, hact⟩ :=
    exists_boundaryAction_eq_conj hpc.isConnected.isPreconnected ht hx
  subst hbx
  obtain ⟨μ', hμ'⟩ := hS.exists_mulEquiv_circleClass (bottomCircle hbe.continuous)
    (fun z w h => (Prod.ext_iff.1 (hbe.injective h)).1) fun z => by
      have hz : bottomCircle hbe.continuous z ∈ (𝓡∂ 2).boundary S := hr ▸ mem_range_self z
      rwa [hb] at hz
  set B := bottomClass hbe.continuous (rfl : b (1, ⊥) = b (1, ⊥))
  let μ : FundamentalGroup S (b (1, ⊥)) ≃* FreeGroup (Fin g ⊕ Fin g) := μ'
  have hμB : μ B = surfaceRelator g := hμ'
  intro hfin
  obtain ⟨n, hn, htn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have heq := congrArg (boundaryAction hx) htn
  rw [map_pow, map_one, hact, ← map_pow] at heq
  refine hn.ne' (eq_zero_of_surfaceRelator_pow_central hg fun v => ?_)
  have h : μ (B ^ n * μ.symm v * (B ^ n)⁻¹) = μ (μ.symm v) :=
    congrArg μ (DFunLike.congr_fun heq (μ.symm v))
  simp only [map_mul, map_inv, map_pow, MulEquiv.apply_symm_apply, hμB] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

/-- **Some capped surface of genus two has transfers of every nonzero value**: for a class `a` of
degree two of its bundle made from the vertical Euler class, a transfer starting at a fundamental
class of the fibre, where the Euler class takes the value `r`, has an integral. -/
theorem exists_capping_integral {r : ℚ} (hr : r ≠ 0) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S)
      (Sg : Surface.ClosedOriented (Surface.standard 2) 2) (e : S → Surface.standard 2)
      (x : Surface.standard 2)
      (cap : Surface.Mod o (∅ : Set S) →*
        Surface.Mod Sg.orientation ({x} : Set (Surface.standard 2)))
      (ev : groupCohomology (Rep.trivial ℚ (bundleGroup o Sg.orientation x cap) ℚ) 2),
      IsGluingOn o Sg.orientation e 0 1 ∧ x ∉ Set.range e ∧
        IsPointedExtensionHom o Sg.orientation x cap e ∧
        IsVerticalEulerClass o Sg.orientation x cap ev ∧
        ∀ a, ∃ T b, IsFibreValue (bundleProj o Sg.orientation x cap) ev (T 0 ![]) r ∧
          IsFibreIntegral (bundleProj o Sg.orientation x cap) T (n := 0) a b := by
  obtain ⟨S, _, _, _, o, Sg, e, x, cap, t, hS, he, hx, hcap, hs, ht, hc, hk⟩ :=
    exists_capping_exact 2
  have := hS.t2Space
  have := hS.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  obtain ⟨b, hb, -, -, ι, y, y', -, -, -, -, -, hy, hy', hm, hrange, hinj⟩ :=
    CappedPushes.exists_fibre hS Sg.isOfType (by omega) he hx hcap ht hs hk
  have htw : ¬ IsOfFinOrder t := not_isOfFinOrder_boundaryTwist hS (by omega) ht
  obtain ⟨c, hcl⟩ := exists_isExtensionClass (k := ℚ) hs hc htw hk
  let ev := groupCohomology.map (bundlePoint o Sg.orientation x cap)
    (𝟙 (Rep.trivial ℚ (bundleGroup o Sg.orientation x cap) ℚ)) 2 c
  have hev : IsVerticalEulerClass o Sg.orientation x cap ev :=
    ⟨⟨e, he, hx, hcap⟩, t, c, ht, hcl, rfl⟩
  obtain ⟨z, hz, hsum⟩ := hcl.exists_cycle_sum (bundlePoint o Sg.orientation x cap)
    (letterA ι) (letterB ι) y y' hy hy' (prod_handleWord ι) hm
  let f := (MonoidHom.ofInjective (hinj le_rfl)).trans (MulEquiv.subgroupCongr hrange)
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ (by omega : 1 ≤ 2) f
  have hp : Function.Surjective (bundleProj o Sg.orientation x cap) :=
    fun φ => ⟨⟨(φ, cap φ), rfl⟩, rfl⟩
  have hι : ∀ v, bundleProj o Sg.orientation x cap (ι v) = 1 :=
    fun v => MonoidHom.mem_ker.1 (hrange ▸ ⟨v, rfl⟩)
  refine ⟨S, _, _, _, o, Sg, e, x, cap, ev, he, hx, hcap, hev, fun a => ?_⟩
  have hval : IsFibreValue (bundleProj o Sg.orientation x cap) ev (fundamentalChain ι)
      (2 - 2 * ((2 : ℕ) : ℚ)) := by
    refine ⟨fundamentalChain_cycle hι, z, hz, Eq.trans ?_ (hsum.trans (by norm_num))⟩
    simp only [fundamentalChain, map_sum, map_add, map_sub, chainEval_single, one_mul]
    rfl
  obtain ⟨b, ⟨T, hT, hb⟩, -⟩ := existsUnique_isTransferIntegral hp e₂
    (fun j hj => isZero_groupHomology_surfaceGroup ℚ (by omega : 1 ≤ 2) f _ hj)
    (by norm_num) hval r (n := 0) a
  exact ⟨T, b, hT, fun _ h => exists_fibreBoundary_eq_sub_smul hp e₂ hr hT h,
    fun _ _ h => eq_zero_of_fibreBoundary_eq_smul hr hT h, hb⟩

end StableMappingClass
