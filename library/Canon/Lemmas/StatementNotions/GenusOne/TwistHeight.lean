/-
The codimension of the fixed points of the twist by a commuting pair.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CoveringWeyl
import Canon.Lemmas.StatementNotions.GenusOne.PairFactor
import Canon.Lemmas.StatementNotions.GenusOne.PairHeight
import Canon.Lemmas.StatementNotions.GenusOne.PointStabiliser
import Canon.Lemmas.StatementNotions.GenusOne.TorusConjugates
import Canon.Lemmas.StatementNotions.GenusOne.TorusOrbits
import Canon.Lemmas.StatementNotions.GenusOne.TorusReflections
import Canon.Lemmas.StatementNotions.GenusOne.Twist

/-!
# The fixed points of the twist by a commuting pair

Near a commuting pair `(x, y)` let `u` be the lower triangular factor of the commutator, and let an
automorphism `ψ` of the functions conjugate `x` by `u y`. Where `ψ` fixes `x`, the two points
commute, and then `u = 1`. If `ψ` acts on the germs of functions on the torus by an element `v` of
the Weyl group, then the eigenvalues of `x` are fixed by `u v` there, with `u` in the Weyl group of
a centraliser. So the codimension of the commuting pairs bounds that of the fixed points.

## Main results

* `StatementNotions.GenusOne.exists_point_of_stableGerms`: the eigenvalues.
* `StatementNotions.GenusOne.IsLowerFactor.sub_mem`: the triangular factor where a point is `1`.
* `StatementNotions.GenusOne.le_height_of_forall_twist_sub_mem`: **the codimension.**
-/

open AddMonoidAlgebra AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety
open IsLocalRing Module QuantumGroup FurtherNotions.QuantumGroup.ReductiveDatum SatakeCategory
open StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

section Torus

variable {k Λ M : Type*} [Field k] [AddCommGroup Λ] [AddCommGroup M] {f : Λ →+ M}

/-- The pullback of a function along a map of tori that is compatible with automorphisms. -/
theorem domCongr_mapDomain {v : Λ ≃ₗ[ℤ] Λ} {v' : M ≃ₗ[ℤ] M} (h : ∀ x, v' (f x) = f (v x))
    (a : AddMonoidAlgebra k Λ) : domCongr k k v'.toAddEquiv (mapDomain f a) =
      mapDomain f (domCongr k k v.toAddEquiv a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, mapDomain_add, ha, hb]
  | single x c => simp [h]

/-- Expansions at points with the same image. -/
theorem expand_mapDomain {s s' : Multiplicative M →* kˣ}
    (h : ∀ x, s (.ofAdd (f x)) = s' (.ofAdd (f x))) (m : ℕ) (a : AddMonoidAlgebra k Λ) :
    torusGerm.expand s m (mapDomain f a) = torusGerm.expand s' m (mapDomain f a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single x c => rw [mapDomain_single, torusGerm.expand_single, torusGerm.expand_single, h]

variable [CharZero k] [Module.Free ℤ M] {W : Subgroup (M ≃ₗ[ℤ] M)} [Finite W]
  {s : Multiplicative M →* kˣ}

/-- **A point of the torus of a quotient group from a point of the invariant germs** that `v`
fixes: some `u v` fixes it, with `u` in the stabiliser. -/
theorem exists_point_of_stableGerms (m : ℕ) {W₀ : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W₀]
    (hW : ∀ w ∈ pointStabiliser W s, ∃ u ∈ W₀, ∀ x, w (f x) = f (u x)) {v : Λ ≃ₗ[ℤ] Λ}
    (hv : ∀ u ∈ W₀, v * u * v⁻¹ ∈ W₀) {v' : M ≃ₗ[ℤ] M} (hv' : ∀ x, v' (f x) = f (v x))
    (hvs : ∀ x, s (.ofAdd (f (v x))) = s (.ofAdd (f x))) {E : Type*} [Field E] [IsAlgClosed E]
    [Algebra k E] {g : stableGerms W s →ₐ[k] E}
    (hg : ∀ y y' : stableGerms W s, (y' : torusGerm k M) = v' • (y : torusGerm k M) → g y' = g y) :
    ∃ t : AddMonoidAlgebra k Λ →ₐ[k] E, ∃ u ∈ W₀,
      (∀ F : torusInvariants k W, ∀ a, F.1 = mapDomain f a → t a = g (expandInvariants W s m F)) ∧
      (∀ γ, t (.single (u (v γ)) 1) = t (.single γ 1)) ∧
      ∀ γ, t (.single γ 1) = 1 → s (.ofAdd (f γ)) = 1 := by
  have : Infinite k := .of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have : Algebra.IsIntegral (stableGerms W s) (torusGerm k M) :=
    Algebra.IsInvariant.isIntegral _ _ (pointStabiliser W s)
  obtain ⟨t', ht'⟩ := exists_ringHom_comp_eq (f := algebraMap (stableGerms W s) (torusGerm k M))
    (algebraMap_isIntegral_iff.2 this) (g : stableGerms W s →+* E)
    (((RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective).trans_le bot_le)
  replace ht' (y : stableGerms W s) : t' y = g y := RingHom.congr_fun ht' y
  let T : torusGerm k M →ₐ[k] E :=
    { t' with commutes' := fun c => (ht' (algebraMap k _ c)).trans (g.commutes c) }
  let t : AddMonoidAlgebra k Λ →ₐ[k] E :=
    (T.comp (torusGerm.expand s m)).comp (mapDomainAlgHom k k f)
  have ht (a) : t a = T (torusGerm.expand s m (mapDomain f a)) := rfl
  have hfix {a} (ha : a ∈ torusInvariants k W₀) :
      torusGerm.expand s m (mapDomain f a) ∈ stableGerms W s := fun w => by
    obtain ⟨u, hu, hwu⟩ := hW w w.2
    change w.1 • torusGerm.expand s m (mapDomain f a) = _
    rw [torusGerm.smul_expand, w.2.2, domCongr_mapDomain hwu, ha u hu]
  have hinv (a) (ha : a ∈ torusInvariants k W₀) : t (domCongr k k v.toAddEquiv a) = t a := by
    have h1 : domCongr k k v.toAddEquiv a ∈ torusInvariants k W₀ := fun u hu => by
      have h2 : v⁻¹ * u * v ∈ W₀ := (Subgroup.mem_normalizer_iff''.1
        (Subgroup.mem_normalizer_fintype (S := (W₀ : Set (Λ ≃ₗ[ℤ] Λ))) hv) u).1 hu
      rw [← domCongr_mul, ← mul_inv_cancel_left v (u * v), domCongr_mul, ← mul_assoc, ha _ h2]
    have h2 := hg ⟨_, hfix ha⟩ ⟨_, hfix h1⟩ (by
      rw [torusGerm.smul_expand, domCongr_mapDomain hv']
      refine expand_mapDomain (fun x => ?_) m _
      have h2 : v'.symm (f x) = f (v.symm x) := by
        rw [LinearEquiv.symm_apply_eq, hv', v.apply_symm_apply]
      rw [movePoint_apply, toAdd_ofAdd, h2, ← hvs (v.symm x), v.apply_symm_apply])
    rw [← ht', ← ht'] at h2
    exact h2
  obtain ⟨w, hw, hwt⟩ := exists_forall_apply_eq_of_torusInvariants (k := k) (W := W₀)
    (τ := (lift k E Λ).symm (t.comp (domCongr k k v.toAddEquiv))) (t := (lift k E Λ).symm t)
    fun a ha => by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hinv a ha
  refine ⟨t, v * w⁻¹ * v⁻¹, hv _ (inv_mem hw), fun F a hF => ?_, fun γ => ?_, fun γ hγ => ?_⟩
  · rw [ht, ← hF]
    exact ht' (expandInvariants W s m F)
  · have h1 := hwt (w⁻¹ γ)
    rw [show w (w⁻¹ γ) = γ from w.apply_symm_apply γ] at h1
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, show v⁻¹ (v γ) = γ from v.symm_apply_apply γ]
    simpa using h1
  · rw [ht, mapDomain_single] at hγ
    have h1 : torusGerm.expand s m (.single (f γ) 1 - 1) ∈ maximalIdeal (torusGerm k M) :=
      le_maximalIdeal (RingHom.ker_ne_top T.toRingHom) (by
        change T _ = 0
        rw [map_sub, map_sub, hγ, map_one, map_one, sub_self])
    rw [torusGerm.expand_mem_maximalIdeal, RingHom.mem_ker, map_sub, torusValue_single, map_one,
      one_mul, sub_eq_zero] at h1
    exact Units.ext h1

end Torus

/-- The lower triangular factor of a point is `1` where the point is `1`. -/
theorem IsLowerFactor.sub_mem {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] [Algebra ℂ S] {w u : Points ℂ (ClassicalFunctions G) S}
    (h : IsLowerFactor (maximalIdeal S) w u) {J : Ideal S} (hJ : J ≠ ⊤)
    (hw : ∀ f, w.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ J) (f : ClassicalFunctions G) :
    u.hom f - algebraMap ℂ S (Coalgebra.counit f) ∈ J := by
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ
  have : IsLocalRing (S ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
  let π := Ideal.Quotient.mkₐ ℂ J
  obtain ⟨hu, t, p, hut, hpt, hpu⟩ := h
  have h1 : IsLowerFactor (maximalIdeal (S ⧸ J)) 1 (Points.map π u) := by
    refine ⟨fun f => ?_, fun x => π (t x), Points.map π p, hut.map π, hpt.map π, ?_⟩
    · rw [← π.commutes]
      change π (u.hom f) - π _ ∈ _
      rw [← map_sub]
      exact map_nonunit (Ideal.Quotient.mk J) _ (hu f)
    · rw [← map_mul, hpu]
      exact map_mk_eq_one_iff.2 hw
  have h2 : IsLowerFactor (maximalIdeal (S ⧸ J)) 1 (1 : Points ℂ (ClassicalFunctions G) (S ⧸ J)) :=
    ⟨fun f => by rw [Points.one_hom_apply, sub_self]; exact zero_mem _, _, 1, isTriangular_one _,
      isTriangular_one _, one_mul 1⟩
  exact map_mk_eq_one_iff.1 (h1.eq
    (fun f => by rw [Points.one_hom_apply, sub_self]; exact zero_mem _) h2) f

variable {I : Type} [Fintype I] [DecidableEq I] {Λ M : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {G : ReductiveDatum I Λ} {G' : ReductiveDatum I M} {f : Λ →+ M}

/-- **The codimension of the fixed points of the twist** by a commuting pair. -/
theorem le_height_of_forall_twist_sub_mem
    -- the covering group
    (hC : G'.cartan = G.cartan) (hroot : ∀ i, f (G.root i) = G'.root i)
    (hcoroot : ∀ i x, G'.coroot i (f x) = G.coroot i x)
    (hG' : ∀ μ : I → ℤ, ∃ x, ∀ i, G'.coroot i x = μ i)
    -- the torus
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : Function.Surjective φ₀)
    {d : ClassicalFunctions G} (hd : d ∈ classFunctions ℂ (ClassicalFunctions G))
    (hd' : ∀ τ, (torusPoints φ₀ τ).hom d = 0 →
      ∃ β, characterValue ((rootDatum G).root β) τ = 1)
    {s : Multiplicative M →* ℂˣ} {v : Λ ≃ₗ[ℤ] Λ}
    (hv : FixesRegular G (s.comp (AddMonoidHom.toMultiplicative f)) v) {v' : M ≃ₗ[ℤ] M}
    (hv' : ∀ x, v' (f x) = f (v x)) {W : Subgroup (M ≃ₗ[ℤ] M)}
    (hW : W = Subgroup.closure (Set.range (rootDatum G').reflection))
    -- the functions near the pair and the twist
    {S : Type} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra ℂ S]
    [Algebra (FramedRing (ClassicalFunctions G) 1) S]
    [IsScalarTower ℂ (FramedRing (ClassicalFunctions G) 1) S]
    [Module.Flat (FramedRing (ClassicalFunctions G) 1) S]
    {x y u : Points ℂ (ClassicalFunctions G) S}
    (hx : x = (universalPoint _ 1 (.inl 0)).map (IsScalarTower.toAlgHom ℂ _ S))
    (hy : y = (universalPoint _ 1 (.inr 0)).map (IsScalarTower.toAlgHom ℂ _ S))
    (hu : IsLowerFactor (maximalIdeal S) ((commutatorProduct
      (universalPoint (ClassicalFunctions G) 1)).map (IsScalarTower.toAlgHom ℂ _ S)) u)
    {ψ : S →ₐ[ℂ] S}
    (hψx : x.map ψ = u * y * x * (u * y)⁻¹)
    (hψ : ∀ a, ψ a - a ∈ Ideal.span (Set.range fun b => ψ (x.hom b) - x.hom b))
    (hrel : (relationIdeal (ClassicalFunctions G) 1).map (algebraMap _ S) ≤
      Ideal.span (Set.range fun b => ψ (x.hom b) - x.hom b))
    -- the germs
    {h : stableGerms W s →+* S} {m : ℕ}
    (hh : ∀ c ∈ classFunctions ℂ (ClassicalFunctions G), ∃ F : torusInvariants ℂ W,
      F.1 = mapDomain f (φ₀ c) ∧ h (expandInvariants W s m F) = x.hom c)
    (hψh : ∀ y y' : stableGerms W s, (y' : torusGerm ℂ M) = v' • (y : torusGerm ℂ M) →
      ψ (h y) = h y')
    -- the function
    {n : ℕ} (hn : n + finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) ≤
      finrank ℂ (lieAlgebra ℂ (ClassicalFunctions G)))
    {b : FramedRing (ClassicalFunctions G) 1}
    (hb : ∀ p ∈ (relationIdeal (ClassicalFunctions G) 1).minimalPrimes,
      (universalPoint (ClassicalFunctions G) 1 (.inl 0)).hom d ∉ p → b ∉ p)
    {Q : Ideal S} [Q.IsPrime] (hQ : ∀ a, ψ (x.hom a) - x.hom a ∈ Q) :
    n ≤ Q.height ∧ (algebraMap _ S b ∈ Q → (n + 1 : ℕ) ≤ Q.height) := by
  have hQ' : relationIdeal (ClassicalFunctions G) 1 ≤ Q.comap (algebraMap _ S) :=
    Ideal.map_le_iff_le_comap.1 (hrel.trans (Ideal.span_le.2 (Set.range_subset_iff.2 hQ)))
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have : Finite G'.cartan.roots := G'.isFiniteType.finite_roots
  have : Finite W := hW ▸ finite_closure_reflection
  have : Finite (pointWeylGroup G (s.comp (AddMonoidHom.toMultiplicative f))) := by
    have := finite_closure_reflection (P := rootDatum G)
    exact Finite.of_injective _ (Subgroup.inclusion_injective
      (Subgroup.closure_mono (Set.image_subset_range _ _)))
  refine le_height_of_relationIdeal_le hφ₀ hd hd' hv (fun E _ _ _ j hj => ?_) hn hb hQ'
  have hJ : (relationIdeal (ClassicalFunctions G) 1).map (algebraMap _ S) ≤ RingHom.ker j :=
    Ideal.map_le_iff_le_comap.2 hj
  -- the triangular factor is trivial at `j`, and the two points commute
  have hw (a) : ((commutatorProduct (universalPoint (ClassicalFunctions G) 1)).map
      (IsScalarTower.toAlgHom ℂ _ S)).hom a - algebraMap ℂ S (Coalgebra.counit a) ∈
        (relationIdeal (ClassicalFunctions G) 1).map (algebraMap _ S) := by
    have h1 := Ideal.mem_map_of_mem (algebraMap _ S)
      (Ideal.subset_span ⟨a, rfl⟩ : _ ∈ relationIdeal (ClassicalFunctions G) 1)
    rwa [map_sub, ← IsScalarTower.algebraMap_apply] at h1
  have hu1 : u.map j = 1 := Points.ext fun a => by
    have h1 := hJ (hu.sub_mem (fun h => RingHom.ker_ne_top j (top_le_iff.1 (h ▸ hJ))) hw a)
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at h1
    exact h1.trans (Points.one_hom_apply a).symm
  have hxy : y.map j * x.map j * (y.map j)⁻¹ = x.map j := by
    have h1 := SurfaceRelations.commutatorProduct_map_universalPoint
      (φ := j.comp (IsScalarTower.toAlgHom ℂ (FramedRing (ClassicalFunctions G) 1) S)) hj
    simp only [commutatorProduct, List.ofFn_succ, List.ofFn_zero, List.prod_singleton] at h1
    rw [mul_inv_eq_iff_eq_mul, hx, hy]
    exact (commutatorElement_eq_one_iff_mul_comm.1 h1).symm
  -- so the twist is trivial
  have hjψ (a : S) : j (ψ a) = j a := by
    rw [← sub_eq_zero, ← map_sub]
    refine (Ideal.span_le.2 (Set.range_subset_iff.2 fun c => ?_) : _ ≤ RingHom.ker j) (hψ a)
    have h1 : (x.map ψ).map j = x.map j := by
      rw [hψx, map_mul, map_inv, map_mul, map_mul, hu1, one_mul, hxy]
    refine (map_sub j _ _).trans (sub_eq_zero.2 ?_)
    exact AlgHom.congr_fun (congrArg Points.hom h1) c
  -- the point of the torus
  let g : stableGerms W s →ₐ[ℂ] E :=
    { (j : S →+* E).comp h with
      commutes' := fun z => by
        obtain ⟨F, hF, hFz⟩ := hh (algebraMap ℂ _ z) (Subalgebra.algebraMap_mem _ z)
        obtain rfl : F = algebraMap ℂ _ z := Subtype.ext (hF.trans (by
          rw [AlgHomClass.commutes]
          exact (mapDomainAlgHom ℂ ℂ f).commutes z))
        rw [AlgHom.commutes, AlgHom.commutes] at hFz
        exact (congrArg j hFz).trans (j.commutes z) }
  obtain ⟨t, w, hw, h1, h2, h3⟩ := exists_point_of_stableGerms m
    (W₀ := pointWeylGroup G (s.comp (AddMonoidHom.toMultiplicative f)))
    (fun w hw => (exists_forall_apply_eq_of_covering hC hroot hcoroot
      ((pointStabiliser_eq_pointWeylGroup hG' s).le (hW ▸ hw))).1)
    (fun u hu => conj_mem_pointWeylGroup hv.mem hv.apply_point hu) hv' hv.apply_point (g := g)
    fun y y' hy => (congrArg j (hψh y y' hy)).symm.trans (hjψ _)
  refine ⟨t, w, hw, fun c hc => ?_, h2, fun β hβ => h3 _ hβ⟩
  obtain ⟨F, hF, hFc⟩ := hh c hc
  refine (h1 F _ hF).trans ((congrArg j hFc).trans ?_)
  rw [hx]
  rfl

end StatementNotions.GenusOne
