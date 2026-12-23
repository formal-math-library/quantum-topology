import Canon.NumberTheory.Automorphic.LGroup.Pinning
import Canon.NT.Witnesses.NumberTheory.Automorphic.LGroup

noncomputable section

open CategoryTheory HopfAlgebra NT.Witnesses.NumberTheory.Automorphic.LGroup
open scoped Pointwise

namespace LGroupPinningSanity

/-- The base `{-(e₁ - e₂)}` of the root datum of `GL₂` (the lower triangular Borel). -/
def gl2BaseOpp : gl2Datum.Base where
  support := {false}
  linearIndepOn_root := by
    simpa using LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.root) (i := false)
      (gl2Datum.ne_zero false)
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem i := by
    cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨false, Finset.mem_singleton_self false, rfl⟩)
    · have h : -gl2Datum.root true = gl2Datum.root false := by simp [gl2Datum_root]
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨false, Finset.mem_singleton_self false, rfl⟩)
  coroot_mem_or_neg_mem i := by
    cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨false, Finset.mem_singleton_self false, rfl⟩)
    · have h : -gl2Datum.coroot true = gl2Datum.coroot false := by
        show -((1 : ℤ), (-1 : ℤ)) = ((-1 : ℤ), (1 : ℤ)); simp
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨false, Finset.mem_singleton_self false, rfl⟩)

/-- The L-group datum of split `GL₂` (`Ĝ = GL₂`, trivial action) for an arbitrary `Γ`. -/
def gl2D (Γ : Type*) [Group Γ] [TopologicalSpace Γ] :
    RootPairing.LGroupDatum (Γ := Γ) gl2RootDatum 1 where
  Hopf := GL2 ℂ
  dualGroup := gl2Split
  dualEquiv := RootPairing.Equiv.id gl2Datum
  pinning := gl2Pinning
  action := 1
  isPinnedAut _ := by
    refine ⟨fun _ t => ?_, Equiv.refl _, fun _ _ _ => rfl⟩
    change torusPoint _ t = torusPoint _ _
    refine congrArg _ (MonoidHom.ext fun y => congrArg t ?_)
    change y = Multiplicative.ofAdd
      ((RootPairing.Equiv.weightEquiv _ _ (RootPairing.Equiv.id gl2Datum)).symm
        ((RootPairing.Equiv.weightEquiv _ _ (RootPairing.Equiv.id gl2Datum)) y.toAdd))
    rw [LinearEquiv.symm_apply_apply, ofAdd_toAdd]
  action_rootPoint _ i := ⟨i.2, fun _ _ => rfl⟩
  isOpen_ker := by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ

/-- `ℤ/2` with the discrete topology, a Galois group of order 2. -/
instance : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {P : RootDatum ι X Y}
  {μ : Γ →* P.Aut}

/-- The identity L-map of an L-group. -/
def idLMap (D : RootPairing.LGroupDatum P μ) : D.LMap D where
  toHom := MonoidHom.id _
  rightHom_comp := MonoidHom.comp_id _
  exists_bialgHom := by
    first
    | trivial
    | exact ⟨BialgHom.id ℂ D.Hopf, fun _ => AlgHom.ext fun _ => rfl⟩
  continuous_toHom := continuous_id

/-- The point `[[1, c], [0, 1]]` of `GL₂(ℂ)`. -/
def upperPt (c : ℂ) : (convPointsFunctor ℂ (GL2 ℂ)).obj (.of ℂ ℂ) :=
  rootPoint (rootHomGL2 ℂ true) c

/-- The upper triangular matrices in `GL₂(ℚ)` (entry `(1, 0)` zero). -/
def upperTri : Subgroup (Points ℚ (GL2 ℚ) ℚ) where
  carrier := {g | g.val.ofConv (x 1 0) = 0}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, mul_val, Fin.sum_univ_two] at *
    rw [hg, hh]; ring
  one_mem' := by
    show (Algebra.ofId ℚ ℚ) (Bialgebra.counitAlgHom ℚ (GL2 ℚ) (x 1 0)) = 0
    rw [counit_x]; simp
  inv_mem' {g} hg := by
    have hg' : g.val.ofConv (x 1 0) = 0 := hg
    have e1 := congrArg (fun q : Points ℚ (GL2 ℚ) ℚ => q.val.ofConv (x 1 0)) (mul_inv_cancel g)
    simp only [mul_val, Fin.sum_univ_two, hg', zero_mul, zero_add] at e1
    have e0 : (1 : Points ℚ (GL2 ℚ) ℚ).val.ofConv (x 1 0) = 0 := by
      show (Algebra.ofId ℚ ℚ) (Bialgebra.counitAlgHom ℚ (GL2 ℚ) (x 1 0)) = 0
      rw [counit_x]; simp
    have hd := congrArg g.val.ofConv (det_mul_dinv (k := ℚ))
    simp only [map_mul, map_sub, map_one, hg', mul_zero, sub_zero] at hd
    have h11 : g.val.ofConv (x 1 1) ≠ 0 := fun h0 => by
      rw [h0, mul_zero, zero_mul] at hd; exact zero_ne_one hd
    exact (mul_eq_zero.mp (e1.trans e0)).resolve_left h11

/-- The character `χ ↦ 2^{χ(1, 0)}` of `X^*(T)`, i.e. evaluation at `t = diag(2, 1)`. -/
def evalDiag : AddMonoidAlgebra ℚ XG →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ XG
    (cocharacterPoint (Module.Dual.eval ℤ (ℤ × ℤ) (1, 0)) (Units.mk0 (2 : ℚ) two_ne_zero))

/-- Every root homomorphism of `GL₂` for `α = e₁ - e₂` has vanishing `(1, 0)` entry. -/
lemma rootHom_x10_eq_zero {u : GL2 ℚ →ₐ[ℚ] Polynomial ℚ}
    (hu : IsRootHom (torusGL2 ℚ : GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ XG) (gl2Datum.root true) u) :
    u (x 1 0) = 0 := by
  obtain ⟨-, -, h3⟩ := hu
  have h := congrArg (· * torusPoint (torusGL2 ℚ : GL2 ℚ →ₐ[ℚ] AddMonoidAlgebra ℚ XG)
    (universalTorusPoint ℚ XG)) h3
  simp only [inv_mul_cancel_right] at h
  have e := congrArg (fun g => Polynomial.mapAlgHom evalDiag (g.val.ofConv (x 1 0))) h
  simp only [mul_val, Fin.sum_univ_two, rootPoint_val, torusPoint_val, map_add, map_mul,
    ← Polynomial.aeval_algHom_apply] at e
  simp [torusAlgHom_x, universalTorusPoint, evalDiag, cocharacterPoint, gl2Datum_root,
    ← Polynomial.comp_eq_aeval] at e
  ext n
  have hn := congrArg (Polynomial.coeff · n) e
  simp only [Polynomial.coeff_mul_C, Polynomial.comp_C_mul_X_coeff]
    at hn
  have hc : (2 : ℚ) ^ n * 2 - 1 ≠ 0 := by
    have : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  rw [Polynomial.coeff_zero]
  refine (mul_eq_zero.mp (?_ : (u (x 1 0)).coeff n * ((2 : ℚ) ^ n * 2 - 1) = 0)).resolve_right hc
  linear_combination -hn

lemma gl2_isPos_eq : {i | gl2Base.IsPos i} = {true} := Set.ext fun i => gl2Base_isPos_iff i

/-- The positive roots `{e₁ - e₂}` of the upper triangular base of `GL₂` form a positive system.
Catalogue: nt-def-based-root-datum. -/
theorem isAxiomaticPositiveSystem_gl2 :
    gl2Datum.IsAxiomaticPositiveSystem {i | gl2Base.IsPos i} := by
  rw [gl2_isPos_eq]
  refine ⟨fun i => ?_, fun i hi j hj k hk => ?_⟩
  · show i ∈ ({true} : Set Bool) ↔ Equiv.swap true false i ∉ ({true} : Set Bool)
    cases i <;> simp
  · rw [Set.mem_singleton_iff] at hi hj ⊢
    subst hi hj
    cases k
    · have := LinearMap.congr_fun hk (1, 0)
      norm_num [gl2Datum_root] at this
    · rfl

/-- Non-instance: the set of all roots `{±(e₁ - e₂)}` of `GL₂` is not a positive system.
Catalogue: nt-def-based-root-datum. -/
theorem not_isAxiomaticPositiveSystem_univ : ¬ gl2Datum.IsAxiomaticPositiveSystem Set.univ :=
  fun h => (h.1 true).1 (Set.mem_univ _) (Set.mem_univ _)

/-- The simple roots of the positive system of the base `{e₁ - e₂}` are that base.
Catalogue: nt-def-based-root-datum. -/
theorem simpleRoots_gl2 :
    gl2Datum.simpleRoots {i | gl2Base.IsPos i} = (gl2Base.support : Set Bool) := by
  rw [gl2_isPos_eq]
  ext i
  change (i ∈ ({true} : Set Bool) ∧ _) ↔ i ∈ ({true} : Finset Bool)
  simp only [Set.mem_singleton_iff, forall_eq, Finset.mem_singleton]
  refine ⟨fun h => h.1, ?_⟩
  rintro rfl
  refine ⟨rfl, fun h => ?_⟩
  have := LinearMap.congr_fun h (1, 0)
  norm_num [gl2Datum_root] at this

/-- Non-instance: the Weyl reflection `s_α` of `GL₂` is an automorphism of the root datum but not
an isomorphism of based root data (it sends `e₁ - e₂` to `e₂ - e₁`).
Catalogue: nt-def-based-root-datum. -/
theorem not_mapsBase_reflection :
    ¬ (RootPairing.Equiv.reflection gl2Datum true).MapsBase gl2Base gl2Base := by
  intro h
  have h2 : Equiv.swap true false true ∈ ({true} : Finset Bool) :=
    (h true).2 (Finset.mem_singleton_self true)
  simp at h2

/-- Non-instance: `s_α ∉ Aut(Ψ₀(GL₂, B, T))`.
Catalogue: nt-def-based-root-datum. -/
theorem reflection_not_mem_aut : RootPairing.Equiv.reflection gl2Datum true ∉ gl2Base.aut := by
  intro h
  have h1 : (RootPairing.Equiv.indexHom gl2Datum (RootPairing.Equiv.reflection gl2Datum true)) •
      true ∈ (gl2Base.support : Set Bool) := by
    rw [← MulAction.mem_stabilizer_iff.mp (Subgroup.mem_comap.mp h)]
    exact Set.smul_mem_smul_set (Finset.mem_singleton_self true)
  have h2 : Equiv.swap true false true ∈ ({true} : Finset Bool) := h1
  simp at h2

/-- Characterisation: `Aut(Ψ₀)` is exactly the set of automorphisms of the root datum that are
isomorphisms of based root data `(P, b) ≅ (P, b)`. Fails if `Base.aut` is shrunk (e.g. to `⊥`) or
enlarged, or if `MapsBase` is made stronger or weaker than the condition that `g` maps the
base `b` to itself.
Catalogue: nt-def-based-root-datum. -/
theorem mem_aut_iff_mapsBase {ι₀ R₀ M₀ N₀ : Type*} [CommRing R₀] [AddCommGroup M₀]
    [Module R₀ M₀] [AddCommGroup N₀] [Module R₀ N₀] {Q : RootPairing ι₀ R₀ M₀ N₀} (b : Q.Base)
    (g : Q.Aut) : g ∈ b.aut ↔ RootPairing.Equiv.MapsBase g b b := by
  rw [RootPairing.Base.aut, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
  have hσ : ∀ i, RootPairing.Equiv.indexHom Q g • i = g.indexEquiv i := fun _ => rfl
  refine ⟨fun h i => ⟨fun hi => ?_, fun hi => ?_⟩, fun h => Set.ext fun x => ⟨?_, fun hx => ?_⟩⟩
  · have hi' : g.indexEquiv i ∈ RootPairing.Equiv.indexHom Q g • (b.support : Set ι₀) := by
      rw [h]; exact hi
    obtain ⟨j, hj, hji⟩ := Set.mem_smul_set.mp hi'
    rw [hσ] at hji
    rwa [g.indexEquiv.injective hji] at hj
  · have := Set.smul_mem_smul_set (a := RootPairing.Equiv.indexHom Q g) (Finset.mem_coe.mpr hi)
    rw [h, hσ] at this
    exact this
  · rintro ⟨y, hy, rfl⟩
    exact (h y).2 hy
  · refine Set.mem_smul_set.mpr ⟨g.indexEquiv.symm x, (h _).1 ?_, ?_⟩
    · simpa using hx
    · rw [hσ]; simp

/-- Test (Getz–Hahn's example): for `GL₂` and `α = e₁ - e₂`, `exp_α(c) = [[1, c], [0, 1]]` lies
in `U_α(R)`.
Catalogue: nt-con-root-subgroup. -/
theorem upper_mem_rootSubgroup (R : Type) [CommRing R] [Algebra ℚ R] (c : R) :
    rootPoint (rootHomGL2 ℚ true) c ∈ (gl2Split (k := ℚ)).rootSubgroup true R :=
  Subgroup.subset_closure ⟨rootHomGL2 ℚ true, isRootHom_gl2 true, c, rfl⟩

/-- Non-instance: the lower unipotent `[[1, 0], [1, 1]] ∈ U_{-α}(ℚ)` is not in `U_α(ℚ)`.
Catalogue: nt-con-root-subgroup. -/
theorem lower_not_mem_rootSubgroup :
    rootPoint (rootHomGL2 ℚ false) (1 : ℚ) ∉ (gl2Split (k := ℚ)).rootSubgroup true ℚ := by
  intro hmem
  have hle : (gl2Split (k := ℚ)).rootSubgroup true ℚ ≤ upperTri := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨u, hu, c, rfl⟩
    show Polynomial.aeval c (u (x 1 0)) = 0
    rw [rootHom_x10_eq_zero hu, map_zero]
  have h := hle hmem
  change Polynomial.aeval (1 : ℚ) (rootHomGL2 ℚ false (x 1 0)) = 0 at h
  rw [rootHomGL2_false_x] at h
  simp at h

/-- `u_α ∈ U_α(k)` for every pinning.
Catalogue: nt-def-pinning. -/
theorem simpleRootElement_mem {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
    {G : SplitReductiveGroup k H ι X Y} (p : G.Pinning) (i : p.base.support) :
    p.simpleRootElement i ∈ G.rootSubgroup i k :=
  Subgroup.subset_closure ⟨p.rootHom i, p.isRootHom i, 1, rfl⟩

/-- `u_α ≠ 1` for every pinning over a nontrivial ring (Getz–Hahn: `u_α ∈ U_α − 1`).
Catalogue: nt-def-pinning. -/
theorem simpleRootElement_ne_one {k : Type*} [CommRing k] [Nontrivial k] {H : Type*} [CommRing H]
    [HopfAlgebra k H] {G : SplitReductiveGroup k H ι X Y} (p : G.Pinning)
    (i : p.base.support) : p.simpleRootElement i ≠ 1 := by
  intro h
  obtain ⟨hsurj, hhom, -⟩ := p.isRootHom i
  obtain ⟨a, ha⟩ := hsurj Polynomial.X
  have key : ∀ (φ : MvPolynomial (Fin 2) k →ₐ[k] k) (y : MvPolynomial (Fin 2) k),
      pointsMap k H φ (rootPoint (p.rootHom i) y) = rootPoint (p.rootHom i) (φ y) :=
    fun φ y => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
      (Polynomial.aeval_algHom_apply φ y (p.rootHom i h)).symm))
  have h0 : rootPoint (p.rootHom i) (0 : k) = 1 := by
    have := congrArg (pointsMap k H (MvPolynomial.aeval fun _ => (0 : k))) hhom
    rw [map_mul, key, key, key] at this
    simp only [map_add, MvPolynomial.aeval_X, add_zero] at this
    exact mul_left_cancel (this.symm.trans (mul_one _).symm)
  have e1 : (rootPoint (p.rootHom i) (1 : k)).val.ofConv a = 1 := by
    show Polynomial.aeval (1 : k) (p.rootHom i a) = 1
    rw [ha, Polynomial.aeval_X]
  have e0 : (rootPoint (p.rootHom i) (0 : k)).val.ofConv a = 0 := by
    show Polynomial.aeval (0 : k) (p.rootHom i a) = 0
    rw [ha, Polynomial.aeval_X]
  exact one_ne_zero (e1.symm.trans ((congrArg (fun g : Points k H k => g.val.ofConv a)
    (h.trans h0.symm)).trans e0))

/-- The pinning element of `GL₂` at `e₁ - e₂` is `[[1, 1], [0, 1]]` (entry `(0, 1)` is `1`).
Catalogue: nt-def-pinning. -/
theorem gl2_simpleRootElement_x01 :
    ((gl2Pinning (k := ℚ)).simpleRootElement ⟨true, Finset.mem_singleton_self true⟩).val.ofConv
      (x 0 1) = 1 := by
  show Polynomial.aeval (1 : ℚ) (rootHomGL2 ℚ true (x 0 1)) = 1
  rw [rootHomGL2_true_x]; simp

/-- The Langlands dual group of split `GL₂` over `ℚ` based at its upper triangular Borel:
`lGroupGL2` (`Ĝ = GL₂` over `ℂ` with its upper triangular pinning, trivial `*`-action). -/
def gl2BasedLGroupDatum : RootPairing.BasedLGroupDatum gl2RootDatum gl2Base.flip
    (1 : Field.absoluteGaloisGroup ℚ →* gl2RootDatum.Aut) where
  toLGroupDatum := lGroupGL2
  isBased _ := Iff.rfl

/-- Test (`^L GL₂° = GL₂`): the L-group datum of `GL₂` with `Ĝ = GL₂` and its upper triangular
pinning is the Langlands dual group of `GL₂` based at the upper triangular Borel. Fails if the
based-ness law is made unsatisfiable for the standard datum (e.g. requires `Δ` rather than `Δ^∨`
on a different index convention).
Catalogue: nt-def-langlands-dual-group-4. -/
theorem exists_basedLGroupDatum_gl2 :
    ∃ D : RootPairing.BasedLGroupDatum gl2RootDatum gl2Base.flip
      (1 : Field.absoluteGaloisGroup ℚ →* gl2RootDatum.Aut), D.toLGroupDatum = lGroupGL2 :=
  ⟨gl2BasedLGroupDatum, rfl⟩

/-- Non-instance: the same datum is not a dual group based at the lower triangular Borel (its
pinning of `Ĝ = GL₂` is upper triangular).
Catalogue: nt-def-langlands-dual-group-4. -/
theorem basedLGroupDatum_opp_ne (D : RootPairing.BasedLGroupDatum gl2RootDatum gl2BaseOpp.flip
    (1 : Field.absoluteGaloisGroup ℚ →* gl2RootDatum.Aut)) : D.toLGroupDatum ≠ lGroupGL2 := by
  obtain ⟨D, hb⟩ := D
  rintro rfl
  have h2 : true ∈ ({false} : Finset Bool) := (hb true).2 (Finset.mem_singleton_self true)
  simp at h2

/-- Non-instance: the trivial homomorphism `^L GL₂ → ^L GL₂` (over `Γ = ℤ/2`) is not an L-map: it
does not commute with the projections to `Γ`.
Catalogue: nt-def-l-map. -/
theorem not_exists_lMap_one :
    ¬ ∃ f : (gl2D (Multiplicative (ZMod 2))).LMap (gl2D _), f.toHom = 1 := by
  rintro ⟨f, hf⟩
  have h := (DFunLike.congr_fun f.rightHom_comp
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)))).symm.trans
      (congrArg SemidirectProduct.rightHom (DFunLike.congr_fun hf _))
  simp only [SemidirectProduct.rightHom_inr, MonoidHom.one_apply, map_one] at h
  revert h
  decide

/-- An L-map `^L GL₂ → ^L GL₂` is algebraic on `Ĝ`: the `(0, 1)` entry of the image of
`[[1, c], [0, 1]]` is a polynomial in `c` (fails for entrywise complex conjugation).
Catalogue: nt-def-l-map. -/
theorem lMap_upper_polynomial (f : (gl2D Γ).LMap (gl2D Γ)) :
    ∃ q : Polynomial ℂ, ∀ c : ℂ, (show Points ℂ (GL2 ℂ) ℂ from
      (f.toHom (SemidirectProduct.inl (upperPt c))).left).val.ofConv (x 0 1) = q.eval c := by
  obtain ⟨φ, hφ⟩ := f.exists_bialgHom
  refine ⟨rootHomGL2 ℂ true (φ (x 0 1)), fun c => ?_⟩
  rw [← Polynomial.coe_aeval_eq_eval]
  exact DFunLike.congr_fun (hφ (upperPt c)) (x 0 1)

/-- The identity of `^L G` is an L-map. Fails if a law of `LMap` excludes the identity (e.g. the
inducing bialgebra map is required to go `ℂ[Ĥ] → ℂ[Ĝ]`, or the projections are composed the wrong
way).
Catalogue: nt-def-l-map. -/
theorem exists_lMap_id (D : RootPairing.LGroupDatum P μ) :
    ∃ f : D.LMap D, f.toHom = MonoidHom.id _ :=
  ⟨idLMap D, rfl⟩

/-- The identity L-map of `^L GL₂ = GL₂(ℂ) × Gal(ℚ̄/ℚ)` (the identity map: a degenerate case). -/
def gl2IdLMap : lGroupGL2.LMap lGroupGL2 := idLMap lGroupGL2

variable {W : Type*} [Group W] [TopologicalSpace W]

/-- Pushing an L-parameter forward along the identity L-map gives it back. Fails if the pushforward
keeps only the `Γ`-component `w ↦ (1, π w)` (the only other parameter that is defined for every
L-map without choices).
Catalogue: nt-con-pushforward-of-an-l-parameter-along-an-l-map. -/
theorem mapLParameter_id (D : RootPairing.LGroupDatum P μ) (π : W →* Γ)
    (φ : {φ : W →* D.LGroup // MonoidHom.IsLParameter SemidirectProduct.rightHom π φ}) :
    (idLMap D).mapLParameter π φ = φ :=
  Subtype.ext (MonoidHom.id_comp _)

end LGroupPinningSanity
