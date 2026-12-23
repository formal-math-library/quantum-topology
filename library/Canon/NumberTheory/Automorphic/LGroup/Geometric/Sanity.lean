import Canon.NumberTheory.Automorphic.LGroup.Geometric
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2

noncomputable section

open CategoryTheory HopfAlgebra HopfAlgebra.SplitReductiveGroup ReductivePinningSanity.GL2

namespace LGroupGeometricSanity

/-- Multiplication `R × R → R` is a perfect pairing. -/
instance mulIsPerfPair (R : Type*) [CommRing R] : (LinearMap.mul R R).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- The empty root pairing on `(R, R)`: the root datum of `𝔾_m` when `R = ℤ`. -/
def emptyPairing (R : Type*) [CommRing R] : RootPairing Empty R R R where
  toLinearMap := LinearMap.mul R R
  root := Function.Embedding.ofIsEmpty
  coroot := Function.Embedding.ofIsEmpty
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- The empty base of the empty root pairing. -/
def emptyBase (R : Type*) [CommRing R] : (emptyPairing R).Base where
  support := ∅
  linearIndepOn_root := by simp only [Finset.coe_empty, linearIndepOn_empty]
  linearIndepOn_coroot := by simp only [Finset.coe_empty, linearIndepOn_empty]
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

/-- With no roots the big cell is the torus: `H → k[X] → k[X][x_α : α ∈ ∅]`. -/
lemma bigCellMap_nil {k H X ι : Type} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup X] (torus : H →ₐ[k] AddMonoidAlgebra k X) (u : ι → (H →ₐ[k] Polynomial k))
    (h : H) : bigCellMap torus u [] [] h = MvPolynomial.C (torus h) := by
  simp only [bigCellMap, List.map_nil, List.prod_nil, one_mul, mul_one]
  change AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
    ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X))
    (torus h) = _
  have key : AddMonoidAlgebra.lift k (MvPolynomial ι (AddMonoidAlgebra k X)) X
      ((MvPolynomial.C : AddMonoidAlgebra k X →+* _).toMonoidHom.comp (AddMonoidAlgebra.of k X)) =
      IsScalarTower.toAlgHom k (AddMonoidAlgebra k X) (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    AddMonoidAlgebra.algHom_ext (fun x => by
      rw [AddMonoidAlgebra.lift_single, one_smul, IsScalarTower.toAlgHom_apply,
        MvPolynomial.algebraMap_eq]
      rfl) (Subsingleton.elim _ _)
  rw [key, IsScalarTower.toAlgHom_apply, MvPolynomial.algebraMap_eq]

/-- The split torus `𝔾_m = Spec k[ℤ]`, split reductive with no roots. -/
def splitTorus (k : Type) [CommRing k] :
    SplitReductiveGroup k (AddMonoidAlgebra k ℤ) Empty ℤ ℤ where
  rootDatum := emptyPairing ℤ
  torus := BialgHom.id k _
  torus_surjective x := ⟨x, rfl⟩
  exists_rootHom := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, emptyBase ℤ, [], [],
    List.nodup_nil, List.nodup_nil, fun i => i.elim, fun i => i.elim,
    fun x y hxy => MvPolynomial.C_injective _ _
      ((bigCellMap_nil _ _ x).symm.trans (hxy.trans (bigCellMap_nil _ _ y))),
    1, by simp only [map_one, isUnit_one], fun a => by
      obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective Empty a
      exact ⟨c, 0, by rw [pow_zero, mul_one, bigCellMap_nil]; rfl⟩⟩

/-- `χ ↦ (χ(1, 0), χ(0, 1))`, `X^*(T) ≅ ℤ²` for the diagonal torus of `GL₂`. -/
def evalBasis : Module.Dual ℤ (ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ where
  toFun χ := (χ (1, 0), χ (0, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalBasis_apply (χ : Module.Dual ℤ (ℤ × ℤ)) :
    evalBasis χ = (χ (1, 0), χ (0, 1)) :=
  rfl

/-- `evalBasis` is bijective. -/
lemma bijective_evalBasis : Function.Bijective evalBasis := by
  refine ⟨fun χ ψ h => ?_, fun v => ⟨v.1 • LinearMap.fst ℤ ℤ ℤ + v.2 • LinearMap.snd ℤ ℤ ℤ, ?_⟩⟩
  · simp only [evalBasis_apply, Prod.mk.injEq] at h
    exact LinearMap.prod_ext (LinearMap.ext_ring h.1) (LinearMap.ext_ring h.2)
  · simp

/-- `χ(a, b) = a χ(1, 0) + b χ(0, 1)`. -/
lemma dual_apply_pair (χ : Module.Dual ℤ (ℤ × ℤ)) (a b : ℤ) :
    χ (a, b) = a * χ (1, 0) + b * χ (0, 1) := by
  have : ((a, b) : ℤ × ℤ) = a • ((1 : ℤ), (0 : ℤ)) + b • ((0 : ℤ), (1 : ℤ)) := by simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The root datum of `GL₂` is isomorphic to its dual (`e₁ - e₂ ↦ (1, -1)`). -/
def gl2DatumEquivFlip : RootPairing.Equiv gl2Datum gl2Datum.flip where
  weightMap := evalBasis
  coweightMap := evalBasis
  indexEquiv := Equiv.refl Bool
  weight_coweight_transpose := by
    ext χ ψ
    simp only [RootPairing.flip, LinearMap.coe_comp, Function.comp_apply]
    simp
    rw [dual_apply_pair χ (ψ (1, 0)) (ψ (0, 1)), dual_apply_pair ψ (χ (1, 0)) (χ (0, 1))]
    ring
  root_weightMap := by
    ext b <;> cases b <;> simp [gl2Datum_root]
  coroot_coweightMap := by
    ext b <;> cases b <;> simp [gl2Datum_root]
  bijective_weightMap := bijective_evalBasis
  bijective_coweightMap := bijective_evalBasis

/-- The empty root datum of `𝔾_m` is its own dual (`X = Y = ℤ`, pairing `(x, y) ↦ xy`). -/
def torusEquivFlip : RootPairing.Equiv (emptyPairing ℤ) (emptyPairing ℤ).flip where
  weightMap := LinearMap.id
  coweightMap := LinearMap.id
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := by
    ext
    simp [RootPairing.flip, emptyPairing]
  root_weightMap := funext fun i => i.elim
  coroot_coweightMap := funext fun i => i.elim
  bijective_weightMap := Function.bijective_id
  bijective_coweightMap := Function.bijective_id

/-- The automorphism `-1` of the root datum of `𝔾_m` (that of `t ↦ t⁻¹`). -/
def negAut : (emptyPairing ℤ).Aut where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := by
    ext
    simp [RootPairing.flip, emptyPairing]
  root_weightMap := funext fun i => i.elim
  coroot_coweightMap := funext fun i => i.elim
  bijective_weightMap := (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).bijective
  bijective_coweightMap := (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ).bijective

variable (E : Type) [CommRing E]

/-- The dual `𝔾_m` over `E` of the split torus `𝔾_m` over `k`. -/
def torusDual (k : Type) [CommRing k] : (splitTorus k).LanglandsDualGroup E Empty ℤ ℤ where
  coord := AddMonoidAlgebra E ℤ
  split := splitTorus E
  equiv := torusEquivFlip

/-- The pinning of the dual torus (no simple roots). -/
def torusPinning (k : Type) [CommRing k] : (torusDual E k).split.Pinning :=
  ⟨emptyBase ℤ, fun i => i.1.elim, fun i => i.1.elim⟩

section Dual

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y} {E' : Type*} [CommRing E'] {ι' X' Y' : Type*} [Finite ι']
  [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']

/-- Characterisation: the roots of `Ǧ` are the coroots of `G`, in the lattice `X^*(Ť) = X_*(T)`.
Catalogue: rt-def-langlands-dual-group-11. -/
theorem weightMap_root (Gv : G.LanglandsDualGroup E' ι' X' Y') (i : ι') :
    Gv.equiv.weightMap (Gv.split.rootDatum.root i) = G.rootDatum.coroot (Gv.equiv.indexEquiv i) :=
  RootPairing.Hom.root_weightMap_apply _ _ i Gv.equiv.toHom

/-- Characterisation: the coroots of `Ǧ` are the roots of `G`, in `X_*(Ť) = X^*(T)`.
Catalogue: rt-def-langlands-dual-group-11. -/
theorem coweightMap_root (Gv : G.LanglandsDualGroup E' ι' X' Y') (i : ι) :
    Gv.equiv.coweightMap (G.rootDatum.root i) = Gv.split.rootDatum.coroot
      (Gv.equiv.indexEquiv.symm i) :=
  RootPairing.Hom.coroot_coweightMap_apply _ _ i Gv.equiv.toHom

/-- Agreement: the split group `Ǧ` of a Langlands dual group is a Langlands dual of `G` in the
sense of `SplitReductiveGroup.IsLanglandsDual` (rt-def-langlands-dual-group-18).
Catalogue: rt-def-langlands-dual-group-11. -/
theorem isLanglandsDual_split (Gv : G.LanglandsDualGroup E' ι' X' Y') :
    G.IsLanglandsDual Gv.split :=
  ⟨Gv.equiv⟩

universe v

variable {E₁ A : Type v} [CommRing E₁] [CommRing A] [HopfAlgebra E₁ A]
  {Gv' : SplitReductiveGroup E₁ A ι' X' Y'}

/-- The Langlands dual group with split group `Gv'`, for `G.IsLanglandsDual Gv'`. -/
def ofIsLanglandsDual (h : G.IsLanglandsDual Gv') : G.LanglandsDualGroup E₁ ι' X' Y' :=
  ⟨A, Gv', Classical.choice h⟩

/-- Agreement (converse): every `Ǧ` with `G.IsLanglandsDual Ǧ` is the split group of a Langlands
dual group of `G`.
Catalogue: rt-def-langlands-dual-group-11. -/
theorem split_ofIsLanglandsDual (h : G.IsLanglandsDual Gv') : (ofIsLanglandsDual h).split = Gv' :=
  rfl

end Dual

/-- Test (dual torus, `G = T`): the dual of `𝔾_m` is `𝔾_m`, with character and cocharacter
lattices exchanged (`X^*(Ť) = X_*(T) = ℤ`).
Catalogue: rt-def-langlands-dual-group-11. -/
theorem nonempty_dual_splitTorus (k : Type) [CommRing k] :
    Nonempty ((splitTorus k).LanglandsDualGroup E Empty ℤ ℤ) :=
  ⟨torusDual E k⟩

/-- Test (`ᴸG°` of `GL_n` is `GL_n`, `n = 2`): `GL₂` over `ℂ` is a Langlands dual of `GL₂`.
Catalogue: rt-def-langlands-dual-group-10. -/
theorem nonempty_dual_gl2 (k : Type) [CommRing k] [IsDomain k] :
    Nonempty ((gl2Split (k := k)).LanglandsDualGroup ℂ Bool XG (ℤ × ℤ)) :=
  ⟨⟨GL2 ℂ, gl2Split, gl2DatumEquivFlip⟩⟩

/-- Non-instance: no torus is a Langlands dual of `GL₂` (the coroots of `GL₂` must be roots).
Catalogue: rt-def-langlands-dual-group-11. -/
theorem not_nonempty_dual_gl2_torus (k : Type) [CommRing k] [IsDomain k] :
    ¬ Nonempty ((gl2Split (k := k)).LanglandsDualGroup E Empty ℤ ℤ) :=
  fun ⟨Gv⟩ => isEmptyElim (Gv.equiv.indexEquiv.symm true)

section Action

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y} {E' : Type*} [CommRing E'] {ι' X' Y' : Type*} [Finite ι']
  [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']

/-- Degenerate: the identity of `Ǧ` is the pinned automorphism dual to the identity of the root
datum (a split group over `𝔽_q` has trivial analytic Frobenius).
Catalogue: rt-def-analytic-frobenius-action-dual-group. -/
theorem isDualPinnedAut_one (Gv : G.LanglandsDualGroup E' ι' X' Y') (pv : Gv.split.Pinning) :
    Gv.IsDualPinnedAut pv 1 1 := by
  refine ⟨fun R t => ?_, Equiv.refl _, fun _ _ _ => rfl⟩
  change torusPoint _ t = torusPoint _ _
  congr 1
  refine MonoidHom.ext fun x => congrArg t ?_
  change x = Multiplicative.ofAdd ((RootPairing.Equiv.weightEquiv _ _ Gv.equiv).symm
    ((RootPairing.Equiv.weightEquiv _ _ Gv.equiv) (Multiplicative.toAdd x)))
  simp

/-- Degenerate: every `Γ` acts on a split `G` and its dual trivially, so `ᴸG = Ǧ × Γ` exists.
Catalogue: rt-def-langlands-dual-group-10. -/
theorem nonempty_dualAction (Gv : G.LanglandsDualGroup E' ι' X' Y') (pv : Gv.split.Pinning)
    (Γ : Type*) [Group Γ] : Nonempty (Gv.DualAction pv Γ) :=
  ⟨⟨1, 1, fun _ => isDualPinnedAut_one Gv pv⟩⟩

/-- Characterisation: `σ ↦ a` is a homomorphism: the duals of `σ` and `τ` compose to the dual of
`σ * τ`.
Catalogue: rt-def-analytic-frobenius-action-dual-group. -/
theorem isDualPinnedAut_mul (Gv : G.LanglandsDualGroup E' ι' X' Y') (pv : Gv.split.Pinning)
    {σ τ : G.rootDatum.Aut} {a b : Aut (convPointsFunctor E' Gv.coord)}
    (ha : Gv.IsDualPinnedAut pv σ a) (hb : Gv.IsDualPinnedAut pv τ b) :
    Gv.IsDualPinnedAut pv (σ * τ) (a * b) := by
  obtain ⟨ha1, πa, ha2⟩ := ha
  obtain ⟨hb1, πb, hb2⟩ := hb
  refine ⟨fun R t => ?_, πb.trans πa, fun i R x => ?_⟩
  · change (a.hom.app R).hom ((b.hom.app R).hom (torusPoint _ t)) = _
    rw [hb1, ha1]
    congr 1
    ext x
    simp
  · change (a.hom.app R).hom ((b.hom.app R).hom _) = _
    rw [hb2, ha2]
    rfl

end Action

/-- Non-instance: the identity of `𝔾_m` is not dual to the automorphism `-1` of its root datum
(the dual of `-1` is inversion `t ↦ t⁻¹`).
Catalogue: rt-def-analytic-frobenius-action-dual-group. -/
theorem not_isDualPinnedAut_one_negAut [Nontrivial E] (k : Type) [CommRing k] :
    ¬ (torusDual E k).IsDualPinnedAut (torusPinning E k) negAut 1 := by
  rintro ⟨h, -⟩
  have h2 := congrArg (fun p : Points E (AddMonoidAlgebra E ℤ) (AddMonoidAlgebra E ℤ) =>
    WithConv.ofConv p.val (AddMonoidAlgebra.single (1 : ℤ) (1 : E)))
    (h (CommAlgCat.of E (AddMonoidAlgebra E ℤ)) (AddMonoidAlgebra.of E ℤ))
  change AddMonoidAlgebra.lift E (AddMonoidAlgebra E ℤ) ℤ (AddMonoidAlgebra.of E ℤ)
      (AddMonoidAlgebra.single 1 1) =
    AddMonoidAlgebra.lift E (AddMonoidAlgebra E ℤ) ℤ ((AddMonoidAlgebra.of E ℤ).comp _)
      (AddMonoidAlgebra.single 1 1) at h2
  rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single, one_smul, one_smul] at h2
  have h3 := congrArg Multiplicative.toAdd (AddMonoidAlgebra.of_injective h2)
  have h4 : RootPairing.Equiv.weightEquiv _ _ torusEquivFlip (1 : ℤ) =
      RootPairing.Equiv.weightEquiv _ _ torusEquivFlip
        ((RootPairing.Equiv.weightEquiv _ _ torusEquivFlip).symm (-1)) :=
    congrArg (RootPairing.Equiv.weightEquiv _ _ torusEquivFlip) h3
  rw [LinearEquiv.apply_symm_apply] at h4
  exact absurd (h4 : (1 : ℤ) = -1) (by decide)

/-- Non-instance: `Γ = {±1}` acting on the root datum of `𝔾_m` by `±1` does not act trivially
on the dual torus: `-1` must act by inversion.
Catalogue: rt-def-langlands-dual-group-10. -/
theorem not_exists_dualAction_trivial [Nontrivial E] (k : Type) [CommRing k] :
    ¬ ∃ D : (torusDual E k).DualAction (torusPinning E k) (emptyPairing ℤ).Aut,
      D.onRootDatum = MonoidHom.id _ ∧ D.act = 1 := by
  rintro ⟨D, h1, h2⟩
  have := D.isDualPinnedAut negAut
  simp only [h1, h2, MonoidHom.one_apply] at this
  exact not_isDualPinnedAut_one_negAut E k this

section Semidirect

universe u

variable {E₀ : Type u} [CommRing E₀] {Γ : Type*} [Group Γ] {N : CommAlgCat.{u} E₀ ⥤ GrpCat.{u}}

/-- Characterisation: in `Ĝ(R) ⋊ Γ`, conjugation by `γ` is `act(γ)` on `Ĝ(R)`.
Catalogue: rt-def-geometric-langlands-dual-group-l-g-geo. -/
theorem inr_mul_inl_mul_inr_inv (act : Γ →* Aut N) (R : CommAlgCat.{u} E₀) (γ : Γ)
    (n : N.obj R) :
    (SemidirectProduct.inr γ * SemidirectProduct.inl n * (SemidirectProduct.inr γ)⁻¹ :
      LanglandsDual.SemidirectLGroup act R) =
      SemidirectProduct.inl (((act γ).hom.app R).hom n) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  rfl

/-- Degenerate: for trivial `Γ`, `ᴸG^geo(R) = Ĝ(R)`.
Catalogue: rt-def-geometric-langlands-dual-group-l-g-geo. -/
theorem inl_surjective_of_subsingleton [Subsingleton Γ] (act : Γ →* Aut N)
    (R : CommAlgCat.{u} E₀) :
    Function.Surjective
      (SemidirectProduct.inl : N.obj R →* LanglandsDual.SemidirectLGroup act R) :=
  fun x => ⟨x.left, SemidirectProduct.ext rfl (Subsingleton.elim _ _)⟩

end Semidirect

section Algebraic

universe u

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y} {E₀ : Type u} [Field E₀] {ι' X' Y' : Type*} [Finite ι']
  [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']
  {Gv : G.LanglandsDualGroup E₀ ι' X' Y'} {pv : Gv.split.Pinning} {Γ : Type u} [Group Γ]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [TotallyDisconnectedSpace Γ]

/-- Characterisation: `Γ_k` embeds in `ᴸG^alg(E)` as the constant points `γ ↦ (1, γ)`.
Catalogue: rt-def-langlands-dual-group-19. -/
theorem injective_inr_const_algebraicLGroup (D : Gv.DualAction pv Γ)
    (hfin : D.act.ker.FiniteIndex) (hopen : IsOpen (D.act.ker : Set Γ))
    (hN : LanglandsDual.IsProductPreserving (convPointsFunctor E₀ Gv.coord)) :
    ∃ f : Γ → (D.algebraicLGroup hfin hopen hN).obj (CommAlgCat.of E₀ E₀),
      Function.Injective f := by
  refine ⟨fun γ => (SemidirectProduct.inr (ContinuousMap.const (PrimeSpectrum E₀) γ) :
    SemidirectProduct _ C(PrimeSpectrum E₀, Γ) _), fun γ δ h => ?_⟩
  have := congrArg (fun x : SemidirectProduct _ C(PrimeSpectrum E₀, Γ) _ =>
    x.right (Classical.arbitrary _)) h
  simpa using this

/-- Characterisation: `Ǧ(E)` embeds in `ᴸG^alg(E)` as `n ↦ (n, 1)`.
Catalogue: rt-def-langlands-dual-group-19. -/
theorem injective_inl_algebraicLGroup (D : Gv.DualAction pv Γ)
    (hfin : D.act.ker.FiniteIndex) (hopen : IsOpen (D.act.ker : Set Γ))
    (hN : LanglandsDual.IsProductPreserving (convPointsFunctor E₀ Gv.coord)) :
    ∃ f : Points E₀ Gv.coord E₀ → (D.algebraicLGroup hfin hopen hN).obj (CommAlgCat.of E₀ E₀),
      Function.Injective f :=
  ⟨fun n => (SemidirectProduct.inl n : SemidirectProduct _ C(PrimeSpectrum E₀, Γ) _),
    SemidirectProduct.inl_injective⟩

/-- Satisfiability of `hN`: the points functor of every affine group scheme `Spec A` over `E₁`
preserves finite products, `G(R^ι) = G(R)^ι` and `G(R × S) = G(R) × G(S)`.
Catalogue: rt-def-langlands-dual-group-19. -/
theorem isProductPreserving_convPointsFunctor (E₁ A : Type u) [CommRing E₁] [CommRing A]
    [HopfAlgebra E₁ A] : LanglandsDual.IsProductPreserving (convPointsFunctor E₁ A) where
  bijective_pi ι _ R _ _ := by
    refine ⟨fun u v huv => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
      funext fun i => ?_)), fun p => ⟨Points.ofAlgHom E₁ A
        (AlgHom.pi fun i => WithConv.ofConv (p i).val), funext fun i => Units.ext ?_⟩⟩
    · exact congrArg (fun w : Points E₁ A R => WithConv.ofConv w.val h) (congrFun huv i)
    · rfl
  bijective_prod R S _ _ _ _ := by
    refine ⟨fun u v huv => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
      Prod.ext ?_ ?_)), fun p => ⟨Points.ofAlgHom E₁ A
        ((WithConv.ofConv p.1.val).prod (WithConv.ofConv p.2.val)),
          Prod.ext (Units.ext ?_) (Units.ext ?_)⟩⟩
    · exact congrArg (fun w : Points E₁ A R => WithConv.ofConv w.val h) (congrArg Prod.fst huv)
    · exact congrArg (fun w : Points E₁ A S => WithConv.ofConv w.val h) (congrArg Prod.snd huv)
    · rfl
    · rfl

/-- `γ ↦` the constant point `Spec R → Γ` with value `γ`. -/
def constHom (R : Type u) [CommRing R] : Γ →* C(PrimeSpectrum R, Γ) where
  toFun := ContinuousMap.const _
  map_one' := rfl
  map_mul' _ _ := rfl

/-- In `N ⋊[φ] G`, conjugation by `g` is `φ g`. -/
lemma inr_mul_inl_mul_inv {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N) (g : G) (n : N) :
    (SemidirectProduct.inr g * SemidirectProduct.inl n * (SemidirectProduct.inr g)⁻¹ :
      N ⋊[φ] G) = SemidirectProduct.inl (φ g n) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]

omit [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] in
/-- The constant point `γ` acts on `N(R)` by `act_alg(γ)`. -/
lemma proConstSMul_const {N : CommAlgCat.{u} E₀ ⥤ GrpCat.{u}}
    (a : LanglandsDual.AlgebraicAction Γ N) (hN : LanglandsDual.IsProductPreserving N)
    (R : Type u) [CommRing R] [Algebra E₀ R] (γ : Γ) (n : N.obj (.of E₀ R)) :
    a.proConstSMul hN R (ContinuousMap.const _ γ) n = ((a.toMonoidHom γ).hom.app _).hom n := by
  change hN.piecewise (LanglandsDual.ProConstant.fiberSum E₀ (a.reduce _)) _ = _
  rw [LanglandsDual.ProConstant.fiberSum_eq_evalAlgHom E₀ (q₀ := QuotientGroup.mk γ)
    (fun _ => rfl), hN.piecewise_evalAlgHom]
  rfl

/-- Characterisation: `Ǧ(E)` and `Γ_k` embed in `ᴸG^alg(E)` as `n ↦ (n, 1)` and `γ ↦ (1, γ)`, and
conjugation by `γ` is `act_alg(γ)`: `γ n γ⁻¹ = act_alg(γ)(n)`.
Catalogue: rt-def-langlands-dual-group-19. -/
theorem algebraicLGroup_conj (D : Gv.DualAction pv Γ)
    (hfin : D.act.ker.FiniteIndex) (hopen : IsOpen (D.act.ker : Set Γ))
    (hN : LanglandsDual.IsProductPreserving (convPointsFunctor E₀ Gv.coord)) :
    ∃ (i : (convPointsFunctor E₀ Gv.coord).obj (CommAlgCat.of E₀ E₀) →*
        (D.algebraicLGroup hfin hopen hN).obj (CommAlgCat.of E₀ E₀))
      (j : Γ →* (D.algebraicLGroup hfin hopen hN).obj (CommAlgCat.of E₀ E₀)),
      Function.Injective i ∧ Function.Injective j ∧
      ∀ γ n, j γ * i n * (j γ)⁻¹ = i (((D.act γ).hom.app _).hom n) := by
  refine ⟨(SemidirectProduct.inl : _ →* SemidirectProduct _ C(PrimeSpectrum E₀, Γ) _),
    (SemidirectProduct.inr : _ →* SemidirectProduct _ C(PrimeSpectrum E₀, Γ) _).comp
      (constHom E₀), SemidirectProduct.inl_injective, fun γ δ h => ?_, fun γ n => ?_⟩
  · have := congrArg (fun x : SemidirectProduct _ C(PrimeSpectrum E₀, Γ) _ =>
      x.right (Classical.arbitrary _)) h
    exact this
  · refine (inr_mul_inl_mul_inv _ (constHom E₀ γ) n).trans ?_
    exact congrArg SemidirectProduct.inl
      (proConstSMul_const ⟨D.act, hfin, hopen⟩ hN E₀ γ n)

end Algebraic

section RealForm

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {H : Type} [CommRing H] [HopfAlgebra ℂ H] {G : SplitReductiveGroup ℂ H ι X Y}
  {ι' X' Y' : Type*} [Finite ι'] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X']
  [Module.Finite ℤ Y'] {Gv : G.LanglandsDualGroup ℂ ι' X' Y'} {pv : Gv.split.Pinning}
  {θ : H ≃ₐc[ℂ] H}

/-- Characterisation: a real form carrying an L-group datum is quasi-split (`θ B' = B'⁻`).
Catalogue: rt-def-l-group. -/
theorem RealFormAction.isQuasiSplit (R : Gv.RealFormAction pv θ) : G.IsQuasiSplit θ := by
  obtain ⟨g, b, hT, hpos⟩ := R.exists_opposite
  refine ⟨R.involutive, g, _, b, hT, fun i hi => ?_⟩
  refine ⟨G.rootDatum.reflectionPerm ((R.onRootDatum Complex.conjAe).indexEquiv i)
    ((R.onRootDatum Complex.conjAe).indexEquiv i), fun h =>
      (RootPairing.Base.IsPos.neg_iff_not b _).mp h (hpos i hi), ?_⟩
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  change -(RootPairing.Equiv.weightEquiv _ _ (R.onRootDatum Complex.conjAe)
    (G.rootDatum.root i)) = _
  rw [RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply]

/-- Characterisation: `conj` acts on `G^∨` by an involution `θ^∨`.
Catalogue: rt-def-l-group. -/
theorem RealFormAction.act_conj_mul_self (R : Gv.RealFormAction pv θ) :
    R.act Complex.conjAe * R.act Complex.conjAe = 1 := by
  rw [← map_mul, show Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) from
    AlgEquiv.ext fun x => by simp, map_one]

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
/-- `Int(1) = id`. -/
lemma conjAlgHom_one : conjAlgHom (1 : Points ℂ H ℂ) = AlgHom.id ℂ H := by
  simp only [conjAlgHom, map_one, one_mul, inv_one, mul_one]
  rfl

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
/-- Functoriality of `pointsMap`. -/
lemma pointsMap_pointsMap {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (ψ : ℂ →ₐ[ℂ] R) (g : Points ℂ H ℂ) :
    pointsMap ℂ H φ (pointsMap ℂ H ψ g) = pointsMap ℂ H (φ.comp ψ) g := rfl

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
/-- `Int(g') ∘ Int(g)` has comorphism `Int(g)^* ∘ Int(g')^* = Int(g' g)^*`. -/
lemma conjAlgHom_comp (g g' : Points ℂ H ℂ) :
    (conjAlgHom g).comp (conjAlgHom g') = conjAlgHom (g' * g) := by
  have hu : pointsMap ℂ H (conjAlgHom g) (universalPoint ℂ H) =
      pointsMap ℂ H (Algebra.ofId ℂ H) g * universalPoint ℂ H *
        (pointsMap ℂ H (Algebra.ofId ℂ H) g)⁻¹ := Units.ext rfl
  have hι : (conjAlgHom g).comp (Algebra.ofId ℂ H) = Algebra.ofId ℂ H := Subsingleton.elim _ _
  change (pointsMap ℂ H (conjAlgHom g) (pointsMap ℂ H (Algebra.ofId ℂ H) g' *
    universalPoint ℂ H * (pointsMap ℂ H (Algebra.ofId ℂ H) g')⁻¹)).val.ofConv = _
  rw [map_mul, map_mul, map_inv, hu, pointsMap_pointsMap, hι, conjAlgHom, map_mul]
  congr 2
  group

omit [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] in
/-- `Int(g)^*` has right inverse `Int(g⁻¹)^*`. -/
lemma conjAlgHom_comp_inv (g : Points ℂ H ℂ) :
    (conjAlgHom g).comp (conjAlgHom g⁻¹) = AlgHom.id ℂ H := by
  rw [conjAlgHom_comp, inv_mul_cancel, conjAlgHom_one]

open AddMonoidAlgebra in
/-- On a split reductive group with a root, the identity does not define a quasi-split
real form. -/
lemma not_isQuasiSplit_refl (G : SplitReductiveGroup ℂ H ι X Y) [Nonempty ι] :
    ¬ G.IsQuasiSplit (BialgEquiv.refl ℂ H) := by
  rintro ⟨-, g, f, b, hf, hpos⟩
  have hf' : ∀ x, f x = x := fun x => by
    obtain ⟨h, hh⟩ := G.torus_surjective (single x 1)
    have := congrArg (fun φ => φ (conjAlgHom g⁻¹ h)) hf
    change G.torus ((conjAlgHom g).comp (conjAlgHom g⁻¹) h) =
      mapDomainBialgHom ℂ f (G.torus ((conjAlgHom g).comp (conjAlgHom g⁻¹) h)) at this
    rw [conjAlgHom_comp_inv, AlgHom.id_apply, hh, mapDomainBialgHom_single] at this
    exact ((single_left_inj one_ne_zero).1 this).symm
  obtain ⟨i⟩ := ‹Nonempty ι›
  let := G.rootDatum.indexNeg
  obtain hi | hi := RootPairing.Base.IsPos.or_neg b i
  · obtain ⟨j, hj, hij⟩ := hpos i hi
    rw [hf', G.rootDatum.root.injective.eq_iff] at hij
    exact hj (hij ▸ hi)
  · obtain ⟨j, hj, hij⟩ := hpos _ hi
    rw [hf', G.rootDatum.root.injective.eq_iff] at hij
    exact hj (hij ▸ hi)

/-- Non-instance: the compact form `θ = id` of a group with a root carries no L-group datum: `σ`
would have to negate every root, and so preserves no positive system (`U(2)` is not quasi-split).
Catalogue: rt-def-l-group. -/
theorem realFormAction_refl_isEmpty [Nonempty ι] :
    IsEmpty (Gv.RealFormAction pv (BialgEquiv.refl ℂ H)) :=
  ⟨fun R => not_isQuasiSplit_refl G (RealFormAction.isQuasiSplit R)⟩

end RealForm

section Tannakian

open Limits AlgebraicTopology

/-- Agreement: `H^i(X; ℂ) = Hom(H_i(X; ℂ), ℂ)` is a direct summand of `H^*(X; ℂ)` for every `i`.
Catalogue: rt-con-tannakian-reconstruction-langlands-dual-group. -/
theorem injective_of_totalCohomology (X : TopCat.{0}) (i : ℕ) :
    Function.Injective (DirectSum.of (fun i => Module.Dual ℂ
      (((singularHomologyFunctor (ModuleCat.{0} ℂ) i).obj
        (ModuleCat.of ℂ ℂ)).obj X)) i : _ → TotalSingularCohomology X) :=
  DirectSum.of_injective i

/-- Agreement: the Tannakian dual group is Mathlib's `GL(H^*(X; ℂ))`.
Catalogue: rt-con-tannakian-reconstruction-langlands-dual-group. -/
theorem nonempty_tannakianDualGroup_mulEquiv (X : TopCat.{0}) :
    Nonempty (LanglandsDual.TannakianDualGroup X ≃*
      LinearMap.GeneralLinearGroup ℂ (TotalSingularCohomology X)) :=
  ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ _).symm⟩

/-- `H_n(X; ℂ) = 0` for `n ≠ 0` and `X` totally disconnected. -/
lemma homology_subsingleton_of_ne (X : TopCat.{0}) [TotallyDisconnectedSpace X] {n : ℕ}
    (hn : n ≠ 0) :
    Subsingleton (((singularHomologyFunctor (ModuleCat ℂ) n).obj (ModuleCat.of ℂ ℂ)).obj X) :=
  ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℂ) n _ X hn)

/-- `H_n(∅; ℂ) = 0` for every `n`. -/
lemma homology_subsingleton_of_isEmpty (X : TopCat.{0}) [TotallyDisconnectedSpace X]
    [IsEmpty X] (n : ℕ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat ℂ) n).obj (ModuleCat.of ℂ ℂ)).obj X) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ModuleCat.isZero_iff_subsingleton.1 (IsZero.of_iso ?_
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace
        (ModuleCat ℂ) (ModuleCat.of ℂ ℂ) X))
    rw [IsZero.iff_id_eq_zero]
    exact Sigma.hom_ext _ _ (fun i => isEmptyElim i)
  · exact homology_subsingleton_of_ne X hn

/-- `H^*(∅; ℂ) = 0`. -/
lemma totalSingularCohomology_subsingleton (X : TopCat.{0}) [TotallyDisconnectedSpace X]
    [IsEmpty X] : Subsingleton (TotalSingularCohomology X) := by
  refine ⟨fun x y => DirectSum.ext_component ℂ fun i => ?_⟩
  have := homology_subsingleton_of_isEmpty X i
  exact LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]

/-- `H^*(X; ℂ) = H^0(X; ℂ) = ℂ` for a one-point space `X`. -/
lemma totalSingularCohomology_finrank_of_unique (X : TopCat.{0}) [TotallyDisconnectedSpace X]
    [Unique X] : Module.finrank ℂ (TotalSingularCohomology X) = 1 := by
  classical
  let c := DirectSum.component ℂ ℕ
    (fun i => Module.Dual ℂ
      (((singularHomologyFunctor (ModuleCat ℂ) i).obj (ModuleCat.of ℂ ℂ)).obj X)) 0
  have hc : Function.Bijective c := by
    refine ⟨fun x y h => DirectSum.ext_component ℂ fun i => ?_,
      fun m => ⟨DirectSum.lof ℂ ℕ _ 0 m, DirectSum.component.lof_self _ _ _⟩⟩
    rcases eq_or_ne i 0 with rfl | hi
    · exact h
    · have := homology_subsingleton_of_ne X hi
      exact LinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero]
  let e0 :
      ((singularHomologyFunctor (ModuleCat ℂ) 0).obj (ModuleCat.of ℂ ℂ)).obj X ≃ₗ[ℂ] ℂ :=
    (singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat ℂ) (ModuleCat.of ℂ ℂ) X ≪≫ coproductUniqueIso _).toLinearEquiv
  rw [(LinearEquiv.ofBijective c hc).finrank_eq,
    (e0.symm.dualMap.trans (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ)).finrank_eq,
    Module.finrank_self]

/-- Test (`n = 1`: `Gr_{ω₁} = ℙ⁰` is a point): `H^*(pt; ℂ)` has dimension `1`, so the Tannakian
dual group is `GL₁(ℂ)`.
Catalogue: rt-con-tannakian-reconstruction-langlands-dual-group. -/
theorem totalSingularCohomology_point_finrank :
    Module.finrank ℂ (TotalSingularCohomology (TopCat.of PUnit)) = 1 :=
  totalSingularCohomology_finrank_of_unique _

/-- Degenerate: the Tannakian dual group of the empty space is trivial (`H^*(∅; ℂ) = 0`).
Catalogue: rt-con-tannakian-reconstruction-langlands-dual-group. -/
theorem tannakianDualGroup_empty_subsingleton :
    Subsingleton (LanglandsDual.TannakianDualGroup (TopCat.of PEmpty)) := by
  have := totalSingularCohomology_subsingleton (TopCat.of PEmpty)
  exact ⟨fun f g => LinearEquiv.ext fun z => Subsingleton.elim _ _⟩

end Tannakian

section ADLV

open AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

section General

variable (k : Type*) [Field k] [Fintype k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
  (L : Type*) [Field L] [IsAlgClosed L] [Algebra k L]

/-- Characterisation: `h · X(μ, b) ⊆ X(μ, h b σ(h)⁻¹)`: `X(μ, b)` depends on `b` through its
`σ`-conjugacy class, and `J_b` acts on it.
Catalogue: rt-def-affine-deligne-lusztig-variety. -/
theorem smul_mem_affineDeligneLusztig {B : P.Base} {cochar : N → H →ₐc[k] LaurentPolynomial k}
    {μ : N} {b : LoopGroup k H L} {x : AffineGrassmannian k H L} (h : LoopGroup k H L)
    (hx : x ∈ affineDeligneLusztig k H B cochar μ L b) :
    h • x ∈ affineDeligneLusztig k H B cochar μ L
      (h * b * (LoopGroup.map k H (FiniteField.frobeniusAlgHom k L) h)⁻¹) := by
  obtain ⟨g, rfl, hg⟩ := hx
  refine ⟨h * g, rfl, ?_⟩
  convert hg using 1
  rw [map_mul]
  group

/-- Degenerate: for dominant `μ`, the base point `G(O)` lies in `X(μ, t^μ)`.
Catalogue: rt-def-affine-deligne-lusztig-variety. -/
theorem one_mem_affineDeligneLusztig_tPow (B : P.Base)
    (cochar : N → H →ₐc[k] LaurentPolynomial k) (μ : N)
    (hμ : ∀ i ∈ B.support, 0 ≤ P.toLinearMap (P.root i) μ) :
    (QuotientGroup.mk 1 : AffineGrassmannian k H L) ∈
      affineDeligneLusztig k H B cochar μ L
        (LoopGroup.map k H (Algebra.ofId k L) (tPow k H (cochar μ))) :=
  ⟨1, rfl, μ, ⟨hμ, by rw [sub_self]; exact zero_mem _⟩, 1, 1, by simp⟩

end General

/-- The cocharacter `t ↦ diag(t^a, t^b)` of `GL₂` for `y = (a, b)`: the diagonal torus
followed by `χ ↦ χ(y)` on characters. -/
def gl2Cochar (k : Type) [CommRing k] (y : ℤ × ℤ) : GL2 k →ₐc[k] LaurentPolynomial k :=
  (AddMonoidAlgebra.mapDomainBialgHom k
    ((LinearMap.applyₗ (R := ℤ) y : XG →ₗ[ℤ] ℤ) : XG →+ ℤ)).comp (torusGL2 k)

/-- The zero cocharacter of `GL₂` is `h ↦ ε(h)`. -/
lemma gl2Cochar_zero_apply (k : Type) [CommRing k] (h : GL2 k) :
    gl2Cochar k 0 h = algebraMap k (LaurentPolynomial k) (Coalgebra.counit h) := by
  have key (a : AddMonoidAlgebra k XG) : AddMonoidAlgebra.mapDomainBialgHom k
      ((LinearMap.applyₗ (R := ℤ) (0 : ℤ × ℤ) : XG →ₗ[ℤ] ℤ) : XG →+ ℤ) a =
      algebraMap k (LaurentPolynomial k) (Coalgebra.counit a) := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single χ r =>
      rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.counit_single]
      simp [LaurentPolynomial.algebraMap_apply]
  rw [gl2Cochar, BialgHom.comp_apply, key, CoalgHomClass.counit_comp_apply]

/-- `t^0 = 1` in `GL₂(k((t)))`. -/
lemma tPow_gl2Cochar_zero (k : Type) [CommRing k] :
    tPow k (GL2 k) (gl2Cochar k 0) = 1 :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => by
    change LaurentPolynomial.toLaurentSeriesAlgHom k (gl2Cochar k 0 h) = _
    rw [gl2Cochar_zero_apply, AlgHom.commutes]
    rfl))

/-- Characterisation (`Inv ≤ μ`, not `= μ`): for `GL₂`, the base point `G(O)` lies in
`X(α^∨, 1)`, since `0 ≤ α^∨`, although `1 ∉ G(O) t^{α^∨} G(O)` (it is not in the open stratum).
Catalogue: rt-def-affine-deligne-lusztig-variety. -/
theorem gl2_one_mem_affineDeligneLusztig_coroot (k : Type) [Field k] [Fintype k]
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra k L] :
    (QuotientGroup.mk 1 : AffineGrassmannian k (GL2 k) L) ∈
      affineDeligneLusztig k (GL2 k) gl2Base (gl2Cochar k) (gl2Datum.coroot true) L 1 := by
  refine ⟨1, rfl, 0, ⟨fun i _ => by simp, ?_⟩, 1, 1, ?_⟩
  · rw [sub_zero]
    exact AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩
  · simp [tPow_gl2Cochar_zero]

section Gm

variable (k : Type*) [Field k]

/-- The cocharacter `T ↦ Tⁿ` of `𝔾_m = Spec k[T, T⁻¹]`. -/
def gmCochar (n : ℤ) : LaurentPolynomial k →ₐc[k] LaurentPolynomial k :=
  AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.mulLeft n)

variable {k} in
/-- The value `g(T)` of a point `g ∈ 𝔾_m(R)`. -/
def gmEv {R : Type*} [CommRing R] [Algebra k R] (g : Points k (LaurentPolynomial k) R) : R :=
  (g : WithConv (LaurentPolynomial k →ₐ[k] R)).ofConv (LaurentPolynomial.T 1)

variable {k} in
/-- `(fg)(T) = f(T) g(T)`. -/
lemma gmEv_mul {R : Type*} [CommRing R] [Algebra k R]
    (f g : Points k (LaurentPolynomial k) R) : gmEv (f * g) = gmEv f * gmEv g := by
  simp only [gmEv, Units.val_mul, AlgHom.convMul_def, AlgHom.coe_comp, Function.comp_apply,
    Bialgebra.comulAlgHom_apply, LaurentPolynomial.comul_T, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]

variable {k} in
/-- `g(T) g⁻¹(T) = 1`. -/
lemma gmEv_mul_inv {R : Type*} [CommRing R] [Algebra k R]
    (g : Points k (LaurentPolynomial k) R) : gmEv g * gmEv g⁻¹ = 1 := by
  rw [← gmEv_mul, mul_inv_cancel]
  simp only [gmEv, Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.counit_T, map_one]

/-- `t^0 = 1` in `𝔾_m(k((t)))`. -/
lemma tPow_gmCochar_zero : tPow k (LaurentPolynomial k) (gmCochar k 0) = 1 := by
  refine Units.ext (WithConv.ofConv_injective
    (AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)))
  change LaurentPolynomial.toLaurentSeriesAlgHom k
      (gmCochar k 0 (AddMonoidAlgebra.single n 1)) =
    algebraMap k (LaurentSeries k)
      (Coalgebra.counit (AddMonoidAlgebra.single n (1 : k)))
  rw [gmCochar, AddMonoidAlgebra.mapDomainBialgHom_single,
    show AddMonoidHom.mulLeft (0 : ℤ) n = 0 from zero_mul n, ← AddMonoidAlgebra.one_def, map_one]
  simp only [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, LaurentPolynomial.counit_T]

/-- `t^n(T) = tⁿ`, base-changed to `L`. -/
lemma gmEv_map_tPow_gmCochar (L : Type*) [Field L] [Algebra k L] (n : ℤ) :
    gmEv (LoopGroup.map k (LaurentPolynomial k) (Algebra.ofId k L)
      (tPow k (LaurentPolynomial k) (gmCochar k n))) = HahnSeries.single n 1 := by
  change LaurentSeries.mapAlgHom (Algebra.ofId k L)
      (LaurentPolynomial.toLaurentSeriesAlgHom k
        (gmCochar k n (AddMonoidAlgebra.single 1 1))) = _
  rw [gmCochar, AddMonoidAlgebra.mapDomainBialgHom_single,
    LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single, Algebra.smul_def,
    map_one, one_mul]
  simp only [LaurentSeries.mapAlgHom, Algebra.toRingHom_ofId, AddMonoidHom.coe_mulLeft, mul_one,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, AlgHom.coe_mk, RingHom.coe_mk]
  exact (HahnSeries.map_single ((algebraMap k L : k →+* L) : ZeroHom k L)).trans
    (congrArg (HahnSeries.single n) (map_one (algebraMap k L)))

/-- A nonzero Hahn series has a nonzero coefficient at its order. -/
lemma coeff_order_ne_zero' {L : Type*} [Field L] {x : LaurentSeries L} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact HahnSeries.leadingCoeff_ne_zero.2 hx

/-- A Laurent series coming from a power series has order `≥ 0`. -/
lemma order_ofPowerSeries_nonneg {L : Type*} [Field L] (f : PowerSeries L) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ L f).order := by
  by_contra h
  rw [not_le] at h
  have hf : HahnSeries.ofPowerSeries ℤ L f ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.order_zero] at h
    exact lt_irrefl _ h
  have hneg : ∀ m : ℤ, m < 0 → (HahnSeries.ofPowerSeries ℤ L f).coeff m = 0 := fun m hm => by
    rw [HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨n, hn⟩
    have : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    simp only [Nat.castOrderEmbedding_apply] at hn
    omega
  exact coeff_order_ne_zero' hf (hneg _ h)

/-- Coefficientwise application of an injective ring map preserves the order. -/
lemma order_map_of_injective {L : Type*} [Field L] (f : L →+* L)
    (hf : Function.Injective f) (x : LaurentSeries L) :
    (x.map f).order = x.order := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [show (0 : LaurentSeries L).map f = 0 from by ext; simp]
  have hmap : ∀ i, (x.map f).coeff i = 0 ↔ x.coeff i = 0 := fun i => by
    rw [HahnSeries.map_coeff]
    exact map_eq_zero_iff f hf
  have hx' : x.map f ≠ 0 := fun h0 => coeff_order_ne_zero' hx
    ((hmap _).1 (by rw [h0, HahnSeries.coeff_zero]))
  exact le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero fun h => coeff_order_ne_zero' hx ((hmap _).1 h))
    (HahnSeries.order_le_of_coeff_ne_zero fun h =>
      coeff_order_ne_zero' hx' ((hmap _).2 h))

/-- Non-instance (exclusion): for `G = 𝔾_m`, `X(0, t) = ∅`: `g⁻¹ t σ(g)` has valuation `1`
(`σ` preserves valuations), so it never lies in `(LG)_{≤0} = G(O)` (`κ(t) = 1 ≠ 0`).
Catalogue: rt-def-affine-deligne-lusztig-variety. -/
theorem affineDeligneLusztig_gm_zero_t [Fintype k] (L : Type*) [Field L] [IsAlgClosed L]
    [Algebra k L] :
    affineDeligneLusztig k (LaurentPolynomial k) (emptyBase ℤ) (gmCochar k) 0 L
      (LoopGroup.map k _ (Algebra.ofId k L) (tPow k (LaurentPolynomial k) (gmCochar k 1))) =
        ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x => ?_
  rintro ⟨g, -, lam, ⟨-, hlam⟩, a, c, hac⟩
  have hl : lam = 0 := by
    simpa only [emptyBase, Finset.coe_empty, Set.image_empty, AddSubmonoid.closure_empty,
      zero_sub, AddSubmonoid.mem_bot, neg_eq_zero] using hlam
  subst hl
  rw [tPow_gmCochar_zero, map_one, mul_one, ← map_mul] at hac
  set w := a * c
  have h1 := congrArg gmEv hac
  rw [gmEv_mul, gmEv_mul, gmEv_map_tPow_gmCochar] at h1
  change gmEv g⁻¹ * HahnSeries.single 1 1 *
      (gmEv g).map (FiniteField.frobeniusAlgHom k L : L →+* L) =
    HahnSeries.ofPowerSeries ℤ L (gmEv w) at h1
  have hg := gmEv_mul_inv g
  have hw : HahnSeries.ofPowerSeries ℤ L (gmEv w) * HahnSeries.ofPowerSeries ℤ L (gmEv w⁻¹) =
      1 := by
    rw [← map_mul, gmEv_mul_inv, map_one]
  have hg0 := left_ne_zero_of_mul_eq_one hg
  have hg0' := right_ne_zero_of_mul_eq_one hg
  have hw0 := left_ne_zero_of_mul_eq_one hw
  have hw0' := right_ne_zero_of_mul_eq_one hw
  have ht0 : HahnSeries.single (1 : ℤ) (1 : L) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hσ := order_map_of_injective (FiniteField.frobeniusAlgHom k L : L →+* L)
    (RingHom.injective _) (gmEv g)
  have hσ0 : (gmEv g).map (FiniteField.frobeniusAlgHom k L : L →+* L) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h1
    exact hw0 h1.symm
  have hgo := congrArg HahnSeries.order hg
  rw [HahnSeries.order_mul hg0 hg0', HahnSeries.order_one] at hgo
  have hwo := congrArg HahnSeries.order hw
  rw [HahnSeries.order_mul hw0 hw0', HahnSeries.order_one] at hwo
  have hwn := order_ofPowerSeries_nonneg (gmEv w)
  have hwn' := order_ofPowerSeries_nonneg (gmEv w⁻¹)
  have h2 := congrArg HahnSeries.order h1
  rw [HahnSeries.order_mul (mul_ne_zero hg0' ht0) hσ0, HahnSeries.order_mul hg0' ht0,
    HahnSeries.order_single one_ne_zero, hσ] at h2
  omega

end Gm

end ADLV

end LGroupGeometricSanity
