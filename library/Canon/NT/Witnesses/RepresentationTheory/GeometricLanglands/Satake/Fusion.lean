import Canon.RepresentationTheory.GeometricLanglands.Satake.Fusion
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace NT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Fusion

/-- Sheaves of `ℚ`-vector spaces on the discrete space `X`. -/
abbrev Sh (X : Type) : Type 1 := Discrete (ULift.{1} X) ⥤ ModuleCat.{0} ℚ

/-- The map of index categories induced by `f : X → Y`. -/
def pullIdx {X Y : Type} (f : X → Y) : Discrete (ULift.{1} X) ⥤ Discrete (ULift.{1} Y) :=
  Discrete.functor fun x => ⟨⟨f x.down⟩⟩

/-- `f^*M = M ∘ f`. -/
abbrev shPull {X Y : Type} (f : X → Y) : Sh Y ⥤ Sh X :=
  (Functor.whiskeringLeft _ _ _).obj (pullIdx f)

/-- `(f_!M)_y = ⊕_{f x = y} M_x`. -/
def shPush {X Y : Type} (f : X → Y) : Sh X ⥤ Sh Y where
  obj M := Discrete.functor fun y => ∐ fun x : {x : X // f x = y.down} => M.obj ⟨⟨x.1⟩⟩
  map α := Discrete.natTrans fun y => Limits.Sigma.map fun x => α.app ⟨⟨x.1⟩⟩
  map_id M := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by simp
  map_comp α β := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by simp

/-- The identity shift (only the heart of `D(X)` is modelled). -/
def trivialShift (X : Type) : ShiftMkCore (Sh X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by simp
  zero_add_hom_app _ _ := by simp
  add_zero_hom_app _ _ := by simp

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def pushIdIso {X : Type} (M : Sh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ≅ M.obj ⟨⟨y⟩⟩ where
  hom := Sigma.desc fun x => M.map (Discrete.eqToHom (ULift.ext _ _ x.2))
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    rw [Sigma.ι_desc_assoc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [Sigma.ι_desc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id]

lemma pushIdIso_inv_naturality {X : Type} {M N : Sh X} (α : M ⟶ N) (y : X) :
    α.app ⟨⟨y⟩⟩ ≫ (pushIdIso N y).inv =
      (pushIdIso M y).inv ≫ ((shPush fun x : X => x).map α).app ⟨⟨y⟩⟩ := by
  simp only [pushIdIso, shPush, Discrete.natTrans_app]
  exact (Sigma.ι_map (fun x : {x : X // x = y} => α.app ⟨⟨x.1⟩⟩) ⟨y, rfl⟩).symm

/-- The sheaf formalism of sheaves of `ℚ`-vector spaces on discrete spaces. -/
def shModel : ShriekSheafFormalism.{1} (Type) where
  D X := Sh X
  hasShift X := hasShiftMk _ _ (trivialShift X)
  pull f := shPull fun x => f x
  pushShriek f := shPush fun x => f x
  pullId X := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pullComp f g := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pushShriekId X := (NatIso.ofComponents
    (fun M => Discrete.natIso fun y => (pushIdIso M y.as.down).symm)
    (fun α => by
      ext y : 2
      exact pushIdIso_inv_naturality α y.as.down)).symm

/-- The constant sheaf `ℚ` on `Z` extended by zero. -/
def skyscraper {X : Type} (Z : Set X) : shModel.D X :=
  (Discrete.functor fun x => ModuleCat.of ℚ (PLift (x.down ∈ Z) → ℚ) : Sh X)

/-- The Frobenius of `Z = {0, 1, 2}`: it fixes `0` and swaps the conjugate points `1, 2`. -/
def frobZ : (Fin 3 : Type) ⟶ Fin 3 := TypeCat.ofHom (Equiv.swap 1 2)

/-- The open stratum `U = {0} ↪ Z`. -/
def jU : (({0} : Set (Fin 3)) : Type) ⟶ Fin 3 := TypeCat.ofHom Subtype.val

lemma frobZ_comm : 𝟙 _ ≫ jU = jU ≫ frobZ := by
  ext ⟨u, hu⟩
  rw [Set.mem_singleton_iff] at hu
  subst hu
  rfl

/-- `S|_U ≅ ℚ`: the skyscraper at `0` restricted to `U = {0}`. -/
def icRestrict : (shModel.pull jU).obj (skyscraper {0}) ≅ 𝟙_ (shModel.D ({0} : Set (Fin 3))) :=
  Discrete.natIso fun u =>
    haveI : Unique (PLift (u.as.down.1 ∈ ({0} : Set (Fin 3)))) := ⟨⟨⟨u.as.down.2⟩⟩, fun _ => rfl⟩
    (LinearEquiv.funUnique (PLift (u.as.down.1 ∈ ({0} : Set (Fin 3)))) ℚ ℚ).toModuleIso

lemma swap_mem_iff (x : Fin 3) : Equiv.swap (1 : Fin 3) 2 x ∈ ({0} : Set (Fin 3)) ↔
    x ∈ ({0} : Set (Fin 3)) := by
  fin_cases x <;> decide

/-- `F₁ : Frob^*S ≅ S` for the skyscraper `S` at the Frobenius-fixed point `0`. -/
def frobIso : (shModel.pull frobZ).obj (skyscraper {0}) ≅ skyscraper {0} :=
  Discrete.natIso fun x =>
    (LinearEquiv.funCongrLeft ℚ ℚ (Equiv.plift.trans ((Equiv.ofIff (swap_mem_iff x.as.down)).trans
      Equiv.plift.symm))).symm.toModuleIso

lemma shModel_comp_app {X : Type} {A B D : shModel.D X} (f : A ⟶ B) (g : B ⟶ D)
    (x : Discrete (ULift.{1} X)) :
    NatTrans.app (f ≫ g) x = NatTrans.app f x ≫ NatTrans.app g x := rfl

lemma shModel_eqToHom_app {X : Type} {A B : shModel.D X} (h : A = B)
    (x : Discrete (ULift.{1} X)) :
    NatTrans.app (eqToHom h) x = eqToHom (Functor.congr_obj h x) := by
  subst h
  rfl

/-- The Frobenius comparison `F₁` of the intersection complex of `U = {0} ⊆ {0, 1, 2}`, the
Frobenius swapping the two boundary points.
Catalogue: nt-not-frobenius-comparison-isomorphism-f1-for-the-satake-sheaf-on. -/
def frobeniusComparison :
    shModel.FrobeniusComparison jU frobZ (𝟙 _) frobZ_comm icRestrict where
  iso := frobIso
  restrict := by
    refine NatTrans.ext (funext fun ⟨⟨⟨u, hu⟩⟩⟩ => ?_)
    rw [Set.mem_singleton_iff] at hu
    subst hu
    simp only [shModel_comp_app, shModel_eqToHom_app]
    ext v
    refine funext fun p => ?_
    rfl

section Torus

open HopfAlgebra RootPairing AlgebraicGeometry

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

/-- The coordinate ring `ℚ[ℤ] = ℚ[T, T⁻¹]` of `𝔾_m` over `ℚ`. -/
abbrev GmRing : Type := AddMonoidAlgebra ℚ ℤ

/-- `𝔾_m` over `ℚ`. -/
abbrev gm : SplitReductiveGroup ℚ GmRing Empty ℤ ℤ := splitTorus ℚ

/-- The (empty) base of the root datum of `𝔾_m`. -/
abbrev gmBase : gm.rootDatum.Base := emptyBase ℤ

/-- `T(O)` acts trivially on `Gr_T` (`T = 𝔾_m` is commutative). -/
lemma arc_smul_eq (g : ArcGroup ℚ GmRing ℚ) (x : AffineGrassmannian ℚ GmRing ℚ) :
    ArcGroup.toLoopGroup ℚ GmRing ℚ g • x = x := by
  induction x using QuotientGroup.induction_on with
  | H h =>
    change (QuotientGroup.mk (ArcGroup.toLoopGroup ℚ GmRing ℚ g * h) :
      AffineGrassmannian ℚ GmRing ℚ) = QuotientGroup.mk h
    rw [mul_comm]
    refine QuotientGroup.eq.2 ?_
    rw [mul_inv_rev, inv_mul_cancel_right]
    exact ⟨g⁻¹, map_inv _ _⟩

end Torus

section Satake

open AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld Module
open scoped BeilinsonDrinfeld

/-- The level `N̂ = {1}` on the curve with points `{0, 1}`. -/
abbrev lvl : Set (Fin 2) := {1}

/-- The place `v = 0 ∉ N̂`. -/
def v0 : ↥lvlᶜ := ⟨0, by decide⟩

/-- The single leg, fixed at `v`. -/
def alpha : Fin 1 → Option ↥lvlᶜ := fun _ => some v0

/-- The single part `I₁ = I`. -/
def part : Fin 1 → Fin 1 := fun _ => 0

/-- The local `L`-groups of the split torus: the dual torus `Ĝ = 𝔾_m(ℚ) = ℚˣ` at every place. -/
abbrev LGm : Option ↥lvlᶜ → Type := fun _ => ℚˣ

/-- The embeddings `ι_v : ^LG_v → ^LG`: the identity of `ℚˣ` (`𝔾_m` is split at every place). -/
def iotaGm : ∀ v : ↥lvlᶜ, LGm (some v) →* LGm none := fun _ => MonoidHom.id _

/-- `∏ᵢ ^LG_{α(i)}`. -/
abbrev DualI : Type := ∀ i : Fin 1, LGm (alpha i)

/-- The maximal torus `τ : T̂^I → ∏ᵢ ^LG_{α(i)}`, `T̂ = Ĝ = ℚˣ`: the identity. -/
def tauGm : (Fin 1 → ℚˣ) →* DualI := MonoidHom.id _

/-- The character `t ↦ t^λ` of `T̂ = ℚˣ` of the coweight `λ ∈ ℤ`. -/
def chiGm (l : ℤ) : ℚˣ →* ℚˣ := zpowGroupHom l

/-- The weight space `W_λ = {w | τ(t) w = ∏ᵢ tᵢ^{λᵢ} w}` of a representation of `Γ` along a
torus `τΓ : T̂^I → Γ`. -/
def wt {Γ : Type} [Group Γ] (τΓ : (Fin 1 → ℚˣ) →* Γ) (W : FDRep ℚ Γ) (l : Fin 1 → ℤ) :
    Submodule ℚ W :=
  ⨅ t : Fin 1 → ℚˣ, LinearMap.ker
    (W.ρ (τΓ t) - ((∏ i, chiGm (l i) (t i) : ℚˣ) : ℚ) • LinearMap.id)

lemma mem_wt {Γ : Type} [Group Γ] {τΓ : (Fin 1 → ℚˣ) →* Γ} {W : FDRep ℚ Γ} {l : Fin 1 → ℤ}
    {w : W} : w ∈ wt τΓ W l ↔
      ∀ t, W.ρ (τΓ t) w = ((∏ i, chiGm (l i) (t i) : ℚˣ) : ℚ) • w := by
  simp only [wt, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

lemma hom_ρ {Γ : Type} [Group Γ] {W W' : FDRep ℚ Γ} (f : W ⟶ W') (g : Γ) (w : W) :
    f.hom.hom.hom (W.ρ g w) = W'.ρ g (f.hom.hom.hom w) :=
  LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (f.comm g)) w

/-- A map of representations preserves weight spaces. -/
def wtMap {Γ : Type} [Group Γ] (τΓ : (Fin 1 → ℚˣ) →* Γ) {W W' : FDRep ℚ Γ} (f : W ⟶ W')
    (l : Fin 1 → ℤ) : wt τΓ W l →ₗ[ℚ] wt τΓ W' l :=
  f.hom.hom.hom.restrict fun w hw => mem_wt.2 fun t => by
    rw [← hom_ρ, mem_wt.1 hw t, map_smul]

/-- The element `(2) ∈ T̂^I`, separating the characters. -/
def t2 : Fin 1 → ℚˣ := fun _ => Units.mk0 (2 : ℚ) two_ne_zero

lemma chi_t2 (l : Fin 1 → ℤ) :
    ((∏ i, chiGm (l i) (t2 i) : ℚˣ) : ℚ) = (2 : ℚ) ^ l 0 := by
  simp [chiGm, t2]

lemma chi_t2_injective :
    Function.Injective fun l : Fin 1 → ℤ => ((∏ i, chiGm (l i) (t2 i) : ℚˣ) : ℚ) := by
  intro l l' h
  simp only [chi_t2] at h
  have h0 := zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) h
  funext i
  rw [Subsingleton.elim i 0]
  exact h0

/-- The coweights with `2^λ` an eigenvalue of `τ(2)` on `W`: a finite set containing the
weights. -/
def wtSupport (W : FDRep ℚ DualI) : Finset (Fin 1 → ℤ) :=
  ((Module.End.finite_hasEigenvalue (W.ρ (tauGm t2))).preimage
    (chi_t2_injective.injOn)).toFinset

lemma mem_wtSupport {W : FDRep ℚ DualI} {l : Fin 1 → ℤ} (h : finrank ℚ (wt tauGm W l) ≠ 0) :
    l ∈ wtSupport W := by
  rw [wtSupport, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
  have hne : wt tauGm W l ≠ ⊥ := fun h' => h (by rw [h', finrank_bot])
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (mem_wt.1 hw t2), hw0⟩

/-- The `T̂^I`-weight multiplicities `λ ↦ dim W_λ`. -/
def gmWeights (W : FDRep ℚ DualI) : (Fin 1 → ℤ) →₀ ℕ :=
  Finsupp.onFinset (wtSupport W) (fun l => finrank ℚ (wt tauGm W l)) fun _ h => mem_wtSupport h

/-- `Gr_I^a` for `𝔾_m`. -/
abbrev GrLoc (a : Fin 1 → Option ↥lvlᶜ) : Type := legLocus ℚ GmRing lvl part a

/-- The coweights `λ` with `z ∈ Gr_{I,λ}`. -/
abbrev Cw {a : Fin 1 → Option ↥lvlᶜ} (z : GrLoc a) : Type :=
  {l : Fin 1 → ℤ // z.1.2 ∈ schubertFibre ℚ GmRing gm gmBase z.1.1 part l}

/-- The torus Satake sheaf on `Gr_I^a`: `S(W)_z = ⊕_{z ∈ Gr_{I,λ}} W_λ`. -/
def satakeObj (a : Fin 1 → Option ↥lvlᶜ) {Γ : Type} [Group Γ] (τΓ : (Fin 1 → ℚˣ) →* Γ)
    (W : FDRep ℚ Γ) : shModel.D (GrLoc a) :=
  (Discrete.functor fun z => ModuleCat.of ℚ (∀ l : Cw z.down, wt τΓ W l.1) : Sh (GrLoc a))

/-- `S(f)`: a map of representations acts on every weight space. -/
def satakeMap (a : Fin 1 → Option ↥lvlᶜ) {Γ : Type} [Group Γ] (τΓ : (Fin 1 → ℚˣ) →* Γ)
    {W W' : FDRep ℚ Γ} (f : W ⟶ W') :
    (satakeObj a τΓ W : Sh (GrLoc a)) ⟶ (satakeObj a τΓ W' : Sh (GrLoc a)) :=
  Discrete.natTrans fun z => (ModuleCat.ofHom (LinearMap.pi fun l : Cw z.as.down =>
      (wtMap τΓ f l.1).comp (LinearMap.proj l)) :
    ModuleCat.of ℚ (∀ l : Cw z.as.down, wt τΓ W l.1) ⟶
      ModuleCat.of ℚ (∀ l : Cw z.as.down, wt τΓ W' l.1))

/-- `W ↦ S(W)` on `Gr_I^a`. -/
def satake (a : Fin 1 → Option ↥lvlᶜ) {Γ : Type} [Group Γ] (τΓ : (Fin 1 → ℚˣ) →* Γ) :
    FDRep ℚ Γ ⥤ shModel.D (GrLoc a) where
  obj := satakeObj a τΓ
  map := satakeMap a τΓ
  map_id W := by
    refine NatTrans.ext (funext fun z => ?_)
    ext v
    rfl
  map_comp f g := by
    refine NatTrans.ext (funext fun z => ?_)
    ext v
    rfl

/-- The untwisted torus Satake sheaves `W' ↦ S_{I,W'}` on `Gr_I` over `(X ∖ N̂)^I`. -/
def satakeUntwisted : FDRep ℚ (Fin 1 → LGm none) ⥤ shModel.D (GrLoc fun _ => none) :=
  satake (fun _ => none) (MonoidHom.id _)

/-- `i : Gr_I^α ↪ Gr_I`. -/
def inclLoc : GrLoc alpha ⟶ GrLoc fun _ => none :=
  TypeCat.ofHom (legLocusInclusion ℚ GmRing lvl part alpha)

/-- `S(Res_ι W') ≅ i^*S₀(W')`: both have stalk `⊕_{z ∈ Gr_{I,λ}} W'_λ` at `z`. -/
def restrictionIso : Action.res _ (MonoidHom.piMap fun i =>
      Option.rec (motive := fun a => LGm a →* LGm none) (MonoidHom.id _) iotaGm (alpha i)) ⋙
      satake alpha tauGm ≅
    satakeUntwisted ⋙ shModel.pull inclLoc :=
  NatIso.ofComponents (fun W' => Discrete.natIso fun _ => Iso.refl _) (fun f => by
    refine NatTrans.ext (funext fun z => ?_)
    ext v
    rfl)

/-- `G(O)` acts trivially on `Gr_I^α` for the torus. -/
lemma legAction_eq (q : (Fin 2 → ArcGroup ℚ GmRing ℚ) ⊗ GrLoc alpha) :
    legAction ℚ GmRing lvl part alpha q = q.2 := by
  obtain ⟨g, ⟨⟨x, c⟩, hz⟩⟩ := q
  apply Subtype.ext
  show (⟨x, fun y j => g y.1 • c y j⟩ : Σ x, Chains ℚ GmRing x 1) = ⟨x, c⟩
  rw [Sigma.mk.injEq]
  exact ⟨rfl, heq_of_eq (funext fun y => funext fun j => arc_smul_eq (g y.1) (c y j))⟩

/-- A sheaf on `X` vanishing off `T` is extended by zero from `T`: `j_!j^*M ≅ M`. -/
def extendRestrictIso {X : Type} (T : Set X) (M : shModel.D X)
    (hM : ∀ x ∉ T, IsZero ((M : Sh X).obj ⟨⟨x⟩⟩)) :
    (shModel.pushShriek (TypeCat.ofHom (Subtype.val : T → X))).obj
      ((shModel.pull (TypeCat.ofHom (Subtype.val : T → X))).obj M) ≅ M :=
  Discrete.natIso fun x => by
    by_cases hx : x.as.down ∈ T
    · letI : Unique {w : T // w.1 = x.as.down} :=
        ⟨⟨⟨⟨x.as.down, hx⟩, rfl⟩⟩, fun w => Subtype.ext (Subtype.ext w.2)⟩
      change (∐ fun w : {w : T // w.1 = x.as.down} => (M : Sh X).obj ⟨⟨w.1.1⟩⟩) ≅
        (M : Sh X).obj x
      exact coproductUniqueIso (β := {w : T // w.1 = x.as.down})
        (fun w => (M : Sh X).obj ⟨⟨w.1.1⟩⟩)
    · refine IsZero.iso ?_ (hM _ hx)
      refine (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun w => ?_)
      exact (hx (w.2 ▸ w.1.2)).elim

lemma isZero_satakeObj {W : FDRep ℚ DualI} {z : GrLoc alpha}
    (hz : z ∉ legSchubertLocus ℚ GmRing gm gmBase lvl part alpha (gmWeights W)) :
    IsZero (((satakeObj alpha tauGm W : Sh (GrLoc alpha))).obj ⟨⟨z⟩⟩) := by
  have : ∀ l : Cw z, Subsingleton (wt tauGm W l.1) := by
    intro l
    have h0 : gmWeights W l.1 = 0 := by
      by_contra h
      exact hz (show z.1.2 ∈ schubertFibreOfRep ℚ GmRing gm gmBase z.1.1 part (gmWeights W) from
        Set.mem_iUnion₂.2 ⟨l.1, Finsupp.mem_support_iff.2 h, l.2⟩)
    have hb : wt tauGm W l.1 = ⊥ := Submodule.finrank_eq_zero.1 h0
    rw [hb]
    infer_instance
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (∀ l : Cw z, wt tauGm W l.1))

/-- The geometric Satake sheaves of the split torus `𝔾_m` over `ℚ` with one leg fixed at the
place `v = 0` (level `N̂ = {1}`), in the formalism of sheaves of `ℚ`-vector spaces on discrete
spaces: `S(W)_z = ⊕_{z ∈ Gr_{I,λ}} W_λ`, the weight spaces of `W` for the dual torus
`Ĝ = ℚˣ = ^LG_v = ^LG` (`ι_v = id`, `τ = id`, `χ λ = (t ↦ t^λ)`), with
`weights W = (λ ↦ dim W_λ)` and `S₀` the untwisted torus Satake sheaves on `Gr_I`, so that
`S(Res W') = i^*S₀(W')`. `G(O)` acts trivially on `Gr_T`; only the heart is modelled (shift `0`).
Catalogue: nt-con-twisted-satake-sheaves-with-some-legs-fixed-at-unramified-pl. -/
def twistedSatake : AlgebraicGeometry.BeilinsonDrinfeld.TwistedSatakeSheaves ℚ GmRing gm gmBase
    lvl part alpha shModel ℚ LGm iotaGm satakeUntwisted ℚˣ tauGm chiGm gmWeights ⊤ 0 where
  constant_on_parts _ _ _ := rfl
  weights_eq _ _ := Finsupp.onFinset_apply
  functor := satake alpha tauGm
  restriction := restrictionIso
  perverse _ := trivial
  equivariant W := ⟨Discrete.natIso fun q => (satakeObj alpha tauGm W : Sh (GrLoc alpha)).mapIso
    (Discrete.eqToIso (ULift.ext _ _ (legAction_eq q.as.down)))⟩
  supported _ := ⟨extendRestrictIso _ _ fun _ hz => isZero_satakeObj hz⟩

end Satake

end NT.Witnesses.RepresentationTheory.GeometricLanglands.Satake.Fusion
