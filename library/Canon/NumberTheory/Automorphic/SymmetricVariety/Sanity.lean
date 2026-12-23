import Canon.NumberTheory.Automorphic.SymmetricVariety
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Laurent

universe u

open CategoryTheory Topology
open scoped TensorProduct

noncomputable section

namespace AlgebraicGroup.SymmetricVariety.Sanity

section General

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- The moment map on points is `g ↦ g σ(g)⁻¹` (the source's `g g^{-σ}`), not `σ(g)⁻¹ g`.
Catches the opposite order. Catalogue: nt-con-moment-map-for-a-symmetric-variety. -/
theorem momentMap_app (σ : G ⟶ G) (R : CommAlgCat.{u} F) (g : G.obj R) :
    (momentMap σ).app R g = g * ((σ.app R).hom g)⁻¹ := rfl

theorem app_map (σ : G ⟶ G) {R S : CommAlgCat.{u} F} (f : R ⟶ S) (g : G.obj R) :
    (σ.app S).hom ((G.map f).hom g) = (G.map f).hom ((σ.app R).hom g) := by
  have h := congrArg (fun φ => GrpCat.Hom.hom φ g) (σ.naturality f)
  simpa only [GrpCat.hom_comp, MonoidHom.comp_apply] using h

theorem momentMap_map (σ : G ⟶ G) {R S : CommAlgCat.{u} F} (f : R ⟶ S) (g : G.obj R) :
    (momentMap σ).app S ((G.map f).hom g) = (G.map f).hom ((momentMap σ).app R g) := by
  rw [momentMap_app, momentMap_app, map_mul, map_inv, app_map]

/-- Degenerate case `σ = 𝟙`: the fixed subgroup is all of `G`.
Catches: fixed points of `σ²`; a fixed subgroup of `σ` taken as `ker σ`.
Catalogue: nt-def-symmetric-subgroup. -/
theorem fixedSubgroup_id (R : CommAlgCat.{u} F) : fixedSubgroup (𝟙 G) R = ⊤ := by
  simp [fixedSubgroup]

/-- Degenerate case `σ = 𝟙`: the moment map is constant, `B_𝟙(g) = g g⁻¹ = 1`.
Catches the variant `g ↦ g σ(g)`. Catalogue: nt-con-moment-map-for-a-symmetric-variety. -/
theorem momentMap_id (R : CommAlgCat.{u} F) (g : G.obj R) : (momentMap (𝟙 G)).app R g = 1 := by
  rw [momentMap_app]
  simp

/-- Equivariance: `B_σ(h₁ g h₂) = h₁ B_σ(g) h₁⁻¹` for `h₁, h₂ ∈ G^σ(R)`.
Catches a definition `g ↦ σ(g)⁻¹ g`, which conjugates by `h₂⁻¹`.
Catalogue: nt-con-moment-map-for-a-symmetric-variety. -/
theorem momentMap_mul_mul (σ : G ⟶ G) (R : CommAlgCat.{u} F) {h₁ h₂ : G.obj R}
    (hh₁ : h₁ ∈ fixedSubgroup σ R) (hh₂ : h₂ ∈ fixedSubgroup σ R) (g : G.obj R) :
    (momentMap σ).app R (h₁ * g * h₂) = h₁ * @id (G.obj R) ((momentMap σ).app R g) * h₁⁻¹ := by
  have e₁ : (σ.app R).hom h₁ = h₁ := hh₁
  have e₂ : (σ.app R).hom h₂ = h₂ := hh₂
  rw [momentMap_app, momentMap_app, map_mul, map_mul, e₁, e₂, id]
  group

/-- `C_K(A)(R)` centralises `A(S)` after every base change `R → S`.
Catches a definition with the centraliser taken at `R` only. Catalogue:
nt-def-little-weyl-group-of-a-symmetric-variety. -/
theorem commute_of_mem_centralizerIn {K A : ∀ R : CommAlgCat.{u} F, Subgroup (G.obj R)}
    {R : CommAlgCat.{u} F} {h : G.obj R} (hh : h ∈ centralizerIn K A R) {S : CommAlgCat.{u} F}
    (f : R ⟶ S) {a : G.obj S} (ha : a ∈ A S) : a * (G.map f).hom h = (G.map f).hom h * a :=
  Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1
    (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hh).2 S) f)) a ha

/-- The kernel of the conjugation action `normalizerInConj` of `N_K(A)(R)` on `A` is `C_K(A)(R)`,
so `W = N ⧸ ker` is `N_H(T)/C_H(T)`.
Catches a definition with `C_K(A) = K`. Catalogue: nt-def-little-weyl-group-of-a-symmetric-variety. -/
theorem ker_normalizerInConj (K A : ∀ R : CommAlgCat.{u} F, Subgroup (G.obj R))
    (R : CommAlgCat.{u} F) :
    (normalizerInConj K A R).ker = (centralizerIn K A R).subgroupOf (normalizerIn K A R) := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 n.2).1, Subgroup.mem_iInf.2 fun S =>
      Subgroup.mem_iInf.2 fun f => Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2
        fun a ha => ?_)⟩
    have e := congrArg (fun φ => (((φ S f) ⟨a, ha⟩ : A S) : G.obj S)) h
    change (G.map f).hom n * a * ((G.map f).hom n)⁻¹ = a at e
    rw [mul_inv_eq_iff_eq_mul] at e
    exact e.symm
  · intro h
    have h' := (Subgroup.mem_inf.1 h).2
    funext S f
    refine MulEquiv.ext fun a => Subtype.ext ?_
    have hc := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1
      (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h' S) f)) a a.2
    change (G.map f).hom n * a * ((G.map f).hom n)⁻¹ = a
    rw [mul_inv_eq_iff_eq_mul]
    exact hc.symm

section Corep

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- Naturality of coordinates: `(G(φ) x)^* = φ ∘ x^*`. -/
theorem coordHom_map {S T : CommAlgCat.{u} F} (φ : S ⟶ T) (x : G.obj S) :
    coordHom G ((G.map φ).hom x) = φ.hom.comp (coordHom G x) := by
  have h : (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm ((G.map φ).hom x) =
      (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x ≫ φ := by
    apply (G ⋙ forget GrpCat).corepresentableBy.homEquiv.injective
    rw [Equiv.apply_symm_apply, Functor.CorepresentableBy.homEquiv_comp, Equiv.apply_symm_apply]
    rfl
  simp only [coordHom, h]
  rfl

/-- Every point is the image of the universal point under its coordinates. -/
theorem map_coordHom_coreprx {S : CommAlgCat.{u} F} (x : G.obj S) :
    (G.map (CommAlgCat.ofHom (coordHom G x))).hom (G ⋙ forget GrpCat).coreprx = x := by
  have h := ((G ⋙ forget GrpCat).corepresentableBy.homEquiv_eq
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x)).symm
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- Points of `G(Ω)` are Zariski closed. -/
theorem isClosed_singleton_zariski (Ω : Type u) [Field Ω] [Algebra F Ω]
    (x₀ : G.obj (CommAlgCat.of F Ω)) : IsClosed[zariskiTopology G Ω] {x₀} := by
  let _ := zariskiTopology G Ω
  rw [← isOpen_compl_iff]
  have : ({x₀}ᶜ : Set (G.obj (CommAlgCat.of F Ω))) = ⋃ a, {x | Algebra.TensorProduct.productMap
      (AlgHom.id F Ω) (coordHom G x) ((1 : Ω) ⊗ₜ a - coordHom G x₀ a ⊗ₜ 1) ≠ 0} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      map_sub, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_one, one_mul,
      mul_one, sub_ne_zero]
    refine ⟨fun hx => ?_, fun ⟨a, ha⟩ hx => ha (by rw [hx])⟩
    by_contra! h
    exact hx ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective
      (CommAlgCat.hom_ext (AlgHom.ext h)))
  rw [this]
  exact isOpen_iUnion fun a => TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩

/-- The image of `B_σ` lies in `Q`: `B_σ(g) ∈ Q(S)` for all `g ∈ G(S)`.
Catches: `Q` cut out by the reversed inclusion of kernels. Catalogue:
nt-con-moment-map-for-a-symmetric-variety. -/
theorem momentMap_mem_momentImage (σ : G ⟶ G) {S : CommAlgCat.{u} F} (g : G.obj S) :
    (momentMap σ).app S g ∈ momentImage σ S := by
  show RingHom.ker _ ≤ RingHom.ker _
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  rw [← map_coordHom_coreprx g, momentMap_map, coordHom_map, AlgHom.comp_apply]
  exact (congrArg (CommAlgCat.ofHom (coordHom G g)).hom ha).trans (map_zero _)

/-- A point whose image under an injective `f : R → S` lies in `B_σ(G(S))` lies in `Q(R)`.
Catches a definition that uses the pointwise image. Catalogue: nt-con-moment-map-for-a-symmetric-variety. -/
theorem mem_momentImage_of_map (σ : G ⟶ G) {R S : CommAlgCat.{u} F} (f : R ⟶ S)
    (hf : Function.Injective f.hom) {x : G.obj R} (y : G.obj S)
    (h : (G.map f).hom x = (momentMap σ).app S y) : x ∈ momentImage σ R := by
  show RingHom.ker _ ≤ RingHom.ker _
  intro a ha
  have h1 := momentMap_mem_momentImage σ y ha
  rw [← h, RingHom.mem_ker, coordHom_map, AlgHom.comp_apply] at h1
  rw [RingHom.mem_ker]
  exact hf (h1.trans (map_zero f.hom).symm)

/-- `N°` is stable under base change when `N` is. -/
theorem map_mem_identityComponentOf {N : ∀ R : CommAlgCat.{u} F, Set (G.obj R)}
    (hN : ∀ (R S : CommAlgCat.{u} F) (f : R ⟶ S) (g : G.obj R), g ∈ N R → (G.map f).hom g ∈ N S)
    {R S : CommAlgCat.{u} F} (f : R ⟶ S) {g : G.obj R} (hg : g ∈ identityComponentOf N R) :
    (G.map f).hom g ∈ identityComponentOf N S := by
  have hle : identityComponentOf N R ≤ (identityComponentOf N S).comap (G.map f).hom := by
    refine (Subgroup.closure_le _).2 fun x hx => Subgroup.mem_comap.2 (Subgroup.subset_closure
      ⟨hN R S f x hx.1, fun Ω _ _ _ f' => ?_⟩)
    have := hx.2 Ω (f ≫ f')
    rwa [G.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] at this
  exact hle hg

/-- `H = (G^σ)°` is stable under base change. -/
theorem map_mem_symmetricSubgroup (σ : G ⟶ G) {R S : CommAlgCat.{u} F} (f : R ⟶ S)
    {g : G.obj R} (hg : g ∈ symmetricSubgroup σ R) : (G.map f).hom g ∈ symmetricSubgroup σ S :=
  map_mem_identityComponentOf (fun R S f g hg => by
    have hg' : (σ.app R).hom g = g := hg
    show (σ.app S).hom ((G.map f).hom g) = (G.map f).hom g
    rw [app_map, hg']) f hg

variable {T : CommAlgCat.{u} F ⥤ CommGrpCat.{u}} (σ : G ⟶ G)
  (ι : T ⋙ forget₂ CommGrpCat GrpCat ⟶ G)

/-- The normaliser `N_H(T)` is a subfunctor: stable under every base change `R → S`.
Catches a normaliser of `T(R)` in `H(R)` taken at `R` only. Catalogue:
nt-def-little-weyl-group-of-a-symmetric-variety. -/
theorem map_mem_normalizerIn {R S : CommAlgCat.{u} F} (f : R ⟶ S) {h : G.obj R}
    (hh : h ∈ normalizerIn (symmetricSubgroup σ) (fun S => (ι.app S).hom.range) R) :
    (G.map f).hom h ∈ normalizerIn (symmetricSubgroup σ) (fun S => (ι.app S).hom.range) S := by
  have hh' := Subgroup.mem_inf.1 hh
  refine Subgroup.mem_inf.2 ⟨map_mem_symmetricSubgroup σ f hh'.1, Subgroup.mem_iInf.2 fun S' =>
    Subgroup.mem_iInf.2 fun f' => Subgroup.mem_comap.2 ?_⟩
  have := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hh'.2 S') (f ≫ f'))
  rwa [G.map_comp, GrpCat.hom_comp, MonoidHom.comp_apply] at this

/-- Representatives of `W(T, H)` lie in `H = (G^σ)°`, not merely in `G^σ` or `G`.
Catches a definition using `W(T, G^σ)` in place of `W(T, H)`. Catalogue:
nt-def-little-weyl-group-of-a-symmetric-variety. -/
theorem out_mem_symmetricSubgroup {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (w : LittleWeylGroup σ ι Ω) :
    ((Quotient.out w : normalizerIn (symmetricSubgroup σ) (fun S => (ι.app S).hom.range)
      (CommAlgCat.of F Ω)) : G.obj (CommAlgCat.of F Ω)) ∈
        symmetricSubgroup σ (CommAlgCat.of F Ω) :=
  (Subgroup.mem_inf.1 (Quotient.out w).2).1

/-- For commutative `G` the little Weyl group is trivial (`N_H(T) = C_H(T)`).
Catches a definition with `W = N_H(T)` without the quotient. Catalogue:
nt-def-little-weyl-group-of-a-symmetric-variety. -/
theorem littleWeylGroup_subsingleton (hG : ∀ (R : CommAlgCat.{u} F) (a b : G.obj R), a * b = b * a)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] :
    Subsingleton (LittleWeylGroup σ ι Ω) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [QuotientGroup.eq, ker_normalizerInConj, Subgroup.mem_subgroupOf]
  exact Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (a⁻¹ * b).2).1, Subgroup.mem_iInf.2 fun S =>
    Subgroup.mem_iInf.2 fun f => Subgroup.mem_comap.2
      (Subgroup.mem_centralizer_iff.2 fun h _ => hG S _ _)⟩

end Corep

end General

/-- `𝔾_m`, `A ↦ Aˣ`, as a commutative group functor. -/
def gm (k : Type) [Field k] : CommAlgCat.{0} k ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of Aˣ
  map f := CommGrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_m`, `A ↦ Aˣ`, as a group functor. -/
def gmG (k : Type) [Field k] : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The involution `t ↦ t⁻¹` of `𝔾_m`. -/
def gmInv (k : Type) [Field k] : gmG k ⟶ gmG k where
  app A := GrpCat.ofHom (invMonoidHom : Aˣ →* Aˣ)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun x => (map_inv ((gmG k).map f).hom x).symm)

/-- `𝔾_m ⊆ 𝔾_m`, the identity. -/
def gmIncl (k : Type) [Field k] : gm k ⋙ forget₂ CommGrpCat GrpCat ⟶ gmG k where
  app A := GrpCat.ofHom (MonoidHom.id Aˣ)
  naturality _ _ _ := rfl

/-- The squaring map `𝔾_m → 𝔾_m` (not an embedding). -/
def gmSqIncl (k : Type) [Field k] : gm k ⋙ forget₂ CommGrpCat GrpCat ⟶ gmG k where
  app A := GrpCat.ofHom (powMonoidHom 2 : Aˣ →* Aˣ)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (map_pow ((gmG k).map f).hom x 2).symm)

/-- The value in `A` of a point of `𝔾_m(A)`. -/
def gmVal {k : Type} [Field k] {A : CommAlgCat.{0} k} (x : (gmG k).obj A) : A :=
  ((show Aˣ from x) : A)

/-- A unit as a point of `𝔾_m(A)`. -/
def gmMk {k : Type} [Field k] {A : CommAlgCat.{0} k} (x : Aˣ) : (gmG k).obj A := x

theorem gmExt {k : Type} [Field k] {A : CommAlgCat.{0} k} {x y : (gmG k).obj A}
    (h : gmVal x = gmVal y) : x = y :=
  Units.ext h

/-- `Hom(k[T, T⁻¹], Y) ≃ Yˣ`, `f ↦ f(T)`. -/
def gmHomEquiv (k : Type) [Field k] (Y : CommAlgCat.{0} k) :
    (CommAlgCat.of k (LaurentPolynomial k) ⟶ Y) ≃ Yˣ where
  toFun f := ⟨f.hom (LaurentPolynomial.T 1), f.hom (LaurentPolynomial.T (-1)),
    by rw [← map_mul, ← LaurentPolynomial.T_add]; simp,
    by rw [← map_mul, ← LaurentPolynomial.T_add]; simp⟩
  invFun u := CommAlgCat.ofHom (AddMonoidAlgebra.lift k Y ℤ
    ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
  left_inv f := by
    apply CommAlgCat.hom_ext
    rw [CommAlgCat.hom_ofHom]
    conv_rhs => rw [← (AddMonoidAlgebra.lift k Y ℤ).apply_symm_apply f.hom]
    congr 1
    apply MonoidHom.ext_mint
    simp [AddMonoidAlgebra.lift_symm_apply]
  right_inv u := by
    apply Units.ext
    show (AddMonoidAlgebra.lift k Y ℤ ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
      (AddMonoidAlgebra.single 1 1) = Units.val (α := ↑Y) u
    have hz : zpowersHom Yˣ u (Multiplicative.ofAdd 1) = u := zpow_one (u : Yˣ)
    rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, hz]
    rfl

/-- `𝔾_m` (commutative) is corepresented by `k[T, T⁻¹]`. -/
def gmCorep (k : Type) [Field k] :
    (gm k ⋙ forget CommGrpCat).CorepresentableBy (CommAlgCat.of k (LaurentPolynomial k)) where
  homEquiv {Y} := gmHomEquiv k Y
  homEquiv_comp g f := by apply Units.ext; rfl

/-- `𝔾_m` is corepresented by `k[T, T⁻¹]`. -/
def gmGCorep (k : Type) [Field k] :
    (gmG k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k (LaurentPolynomial k)) where
  homEquiv {Y} := gmHomEquiv k Y
  homEquiv_comp g f := by apply Units.ext; rfl

instance (k : Type) [Field k] : (gmG k ⋙ forget GrpCat).IsCorepresentable :=
  (gmGCorep k).isCorepresentable

theorem isTorus_gm (k : Type) [Field k] : AlgebraicTorus.IsTorus (gm k) :=
  ⟨(gmCorep k).isCorepresentable, k, inferInstance, inferInstance, 1, inferInstance,
    inferInstance, fun R _ _ _ _ => (MulEquiv.funUnique (Fin 1) Rˣ).symm,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- `x^*(T) = x` for a point `x ∈ 𝔾_m(S)`. -/
theorem coordHom_gmVal {k : Type} [Field k] {S : CommAlgCat.{0} k} (x : (gmG k).obj S) :
    coordHom (gmG k) x (gmVal (gmG k ⋙ forget GrpCat).coreprx) = gmVal x :=
  congrArg gmVal (map_coordHom_coreprx x)

/-- `𝔾_a`, `A ↦ (A, +)`, as a commutative group functor. -/
def ga : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0} where
  obj A := CommGrpCat.of (Multiplicative A)
  map f := CommGrpCat.ofHom (AddMonoidHom.toMultiplicative (f.hom : _ →+ _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾_a` as a group functor. -/
def gaG : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Multiplicative A)
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative (f.hom : _ →+ _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The involution `x ↦ -x` of `𝔾_a`. -/
def gaNeg : gaG ⟶ gaG where
  app A := GrpCat.ofHom (invMonoidHom : Multiplicative A →* Multiplicative A)
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun x => (map_inv (gaG.map f).hom x).symm)

/-- `𝔾_a ⊆ 𝔾_a`, the identity. -/
def gaIncl : ga ⋙ forget₂ CommGrpCat GrpCat ⟶ gaG where
  app _ := GrpCat.ofHom (MonoidHom.id _)
  naturality _ _ _ := rfl

/-- `𝔾_a` is not a torus. -/
theorem not_isTorus_ga : ¬ AlgebraicTorus.IsTorus ga := by
  rintro ⟨-, L, _, _, n, -, -, e, -⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let m : Multiplicative L ≃* (Fin n → Lˣ) := e L
  rcases n with _ | n
  · have hs : Subsingleton (Multiplicative L) := m.toEquiv.subsingleton
    exact zero_ne_one (Multiplicative.ofAdd.injective
      (Subsingleton.elim (Multiplicative.ofAdd (0 : L)) (Multiplicative.ofAdd 1)))
  · let y : Fin (n + 1) → Lˣ := fun _ => -1
    have hy : y * y = 1 := funext fun _ => by simp [y]
    have h1 : m.symm y * m.symm y = 1 := by rw [← map_mul, hy, map_one]
    have h2' : Multiplicative.toAdd (m.symm y) + Multiplicative.toAdd (m.symm y) = 0 :=
      congrArg Multiplicative.toAdd h1
    have h3 : m.symm y = 1 := by
      simpa using congrArg Multiplicative.ofAdd (add_self_eq_zero.1 h2')
    have h4 : y = 1 := by simpa using congrArg m h3
    have h5 := congrArg (fun z : Fin (n + 1) → Lˣ => ((z 0 : Lˣ) : L)) h4
    simp only [y, Units.val_neg, Units.val_one, Pi.one_apply] at h5
    norm_num at h5

/-- In `𝔾_m(Ω)`, the Zariski component of `1` in a set of square roots of `1` is `{1}`. -/
theorem eq_one_of_mem_cc {Ω : Type} [Field Ω] [Algebra ℚ Ω]
    {s : Set ((gmG ℚ).obj (CommAlgCat.of ℚ Ω))} (hs : ∀ x ∈ s, x * x = 1) (h1 : 1 ∈ s)
    {x : (gmG ℚ).obj (CommAlgCat.of ℚ Ω)}
    (hx : x ∈ @connectedComponentIn _ (zariskiTopology (gmG ℚ) Ω) s 1) : x = 1 := by
  let _ := zariskiTopology (gmG ℚ) Ω
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  let m : (gmG ℚ).obj (CommAlgCat.of ℚ Ω) := gmMk (-1)
  have hm : m ≠ 1 := fun h => by
    have h' := congrArg gmVal h
    change (-1 : Ω) = 1 at h'
    norm_num at h'
  have hpm : ∀ y ∈ s, y = 1 ∨ y = m := fun y hy => by
    have hy' := congrArg gmVal (hs y hy)
    change gmVal y * gmVal y = 1 at hy'
    rcases mul_self_eq_one_iff.1 hy' with h | h
    · exact Or.inl (gmExt h)
    · exact Or.inr (gmExt h)
  have hcs := connectedComponentIn_subset s 1
  rcases (isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn)
      {m}ᶜ {1}ᶜ (isClosed_singleton_zariski Ω m).isOpen_compl
      (isClosed_singleton_zariski Ω 1).isOpen_compl
      (fun y _ => by
        by_cases h : y = m
        · exact Or.inr (by rw [Set.mem_compl_singleton_iff, h]; exact hm)
        · exact Or.inl h)
      (Set.eq_empty_iff_forall_notMem.2 fun y ⟨hy, hym, hy1⟩ =>
        (hpm y (hcs hy)).elim hy1 hym) with h | h
  · exact ((hpm x (hcs hx)).resolve_right (h hx))
  · exact absurd rfl (h (mem_connectedComponentIn h1))

/-- `N°(ℚ) = 1` for any subfunctor `N ∋ 1` of `𝔾_m` over `ℚ` inside `μ₂`.
Catches a definition with the connectedness condition dropped. Catalogue: nt-def-symmetric-subgroup. -/
theorem identityComponentOf_eq_bot {N : ∀ R : CommAlgCat.{0} ℚ, Set ((gmG ℚ).obj R)}
    (hN : ∀ R, ∀ x ∈ N R, x * x = 1) (h1 : ∀ R, (1 : (gmG ℚ).obj R) ∈ N R) :
    identityComponentOf N (CommAlgCat.of ℚ ℚ) = ⊥ := by
  refine eq_bot_iff.2 ((Subgroup.closure_le _).2 fun g ⟨_, hg⟩ => ?_)
  have h := eq_one_of_mem_cc (hN _) (h1 _)
    (hg (AlgebraicClosure ℚ) (CommAlgCat.ofHom (Algebra.ofId ℚ _)))
  have h2 : algebraMap ℚ (AlgebraicClosure ℚ) (gmVal g) = algebraMap ℚ (AlgebraicClosure ℚ) 1 := by
    rw [map_one]
    exact congrArg gmVal h
  exact Subgroup.mem_bot.2 (gmExt ((algebraMap ℚ (AlgebraicClosure ℚ)).injective h2))

theorem mul_self_of_mem_fixedSubgroup_gmInv {R : CommAlgCat.{0} ℚ} {x : (gmG ℚ).obj R}
    (hx : x ∈ fixedSubgroup (gmInv ℚ) R) : x * x = 1 := by
  have hx' : x⁻¹ = x := hx
  calc x * x = x * x⁻¹ := by rw [hx']
    _ = 1 := mul_inv_cancel x

/-- `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- For `σ = (·)⁻¹` on `𝔾_m` over `ℚ`, `G^σ(ℚ) = μ₂(ℚ)`: `-1 ∈ G^σ(ℚ)`, `2 ∉ G^σ(ℚ)`.
Catches a definition using the fixed points of `σ²`, which are all of `𝔾_m`. Catalogue: nt-def-symmetric-subgroup. -/
theorem fixedSubgroup_gmInv :
    gmMk (-1) ∈ fixedSubgroup (gmInv ℚ) (CommAlgCat.of ℚ ℚ) ∧
      gmMk two ∉ fixedSubgroup (gmInv ℚ) (CommAlgCat.of ℚ ℚ) := by
  refine ⟨show ((-1 : ℚˣ))⁻¹ = -1 from Units.ext (by norm_num), fun h => ?_⟩
  have h' := congrArg Units.val (show (two : ℚˣ)⁻¹ = two from h)
  simp only [two, Units.val_inv_eq_inv_val, Units.val_mk0] at h'
  norm_num at h'

/-- For `σ = (·)⁻¹` on `𝔾_m` over `ℚ`, `H(ℚ) = (μ₂)°(ℚ) = 1`, although `-1 ∈ G^σ(ℚ)`.
Catches a definition that drops the identity component or takes `H = G^σ`. Catalogue: nt-def-symmetric-subgroup. -/
theorem symmetricSubgroup_gmInv : symmetricSubgroup (gmInv ℚ) (CommAlgCat.of ℚ ℚ) = ⊥ :=
  identityComponentOf_eq_bot (fun _ _ hx => mul_self_of_mem_fixedSubgroup_gmInv hx)
    (fun R => Subgroup.one_mem (fixedSubgroup (gmInv ℚ) R))

/-- Over an algebraically closed `Ω ⊇ ℚ`, `σ = (·)⁻¹` on `𝔾_m` has `H(Ω) = (μ₂)°(Ω) = 1`. -/
theorem symmetricSubgroup_gmInv_of_isAlgClosed (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    [Algebra ℚ Ω] : symmetricSubgroup (gmInv ℚ) (CommAlgCat.of ℚ Ω) = ⊥ := by
  refine eq_bot_iff.2 ((Subgroup.closure_le _).2 fun g ⟨hg1, hg⟩ => ?_)
  have h := eq_one_of_mem_cc (fun _ hx => mul_self_of_mem_fixedSubgroup_gmInv hx)
    (Subgroup.one_mem _) (hg Ω (𝟙 _))
  rw [CategoryTheory.Functor.map_id] at h
  exact Subgroup.mem_bot.2 h

/-- In `G/H = 𝔾_m/(μ₂)°` over `Ω = ℚ̄`, the class of `-1` is not the base point.
Catches: a definition using `G/G^σ`, in which `-1` is trivial. Catalogue: nt-def-symmetric-subgroup. -/
theorem symmetricSpace_mk_neg_one_ne :
    (QuotientGroup.mk (gmMk (-1)) : SymmetricSpace (gmInv ℚ) (AlgebraicClosure ℚ)) ≠
      QuotientGroup.mk 1 := fun h => by
  have : CharZero (AlgebraicClosure ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [QuotientGroup.eq, symmetricSubgroup_gmInv_of_isAlgClosed, Subgroup.mem_bot,
    inv_mul_eq_one] at h
  have h' := congrArg gmVal h
  change (-1 : AlgebraicClosure ℚ) = 1 at h'
  norm_num at h'

/-- `𝔾_m ⊆ 𝔾_m` is `σ`-split for `σ = (·)⁻¹`.
Catches a definition whose split condition is `σ(t) = t`. Catalogue: nt-def-split-torus. -/
theorem isSigmaSplitTorus_gm_inv (k : Type) [Field k] : IsSigmaSplitTorus (gmInv k) (gmIncl k) :=
  ⟨isTorus_gm k, fun _ _ _ h => h, fun _ _ => rfl⟩

/-- Instance: the rank-one `σ`-split torus `𝔾_m ⊆ 𝔾_m` over `ℚ` for the involution `σ = (·)⁻¹`
(`G^σ = μ₂`, `H = 1`, `T_σ = 𝔾_m`). Catalogue: nt-def-split-torus -/
theorem isSigmaSplitTorus_gm_inv_rat : IsSigmaSplitTorus (gmInv ℚ) (gmIncl ℚ) :=
  isSigmaSplitTorus_gm_inv ℚ

/-- Non-instance: `𝔾_m ⊆ 𝔾_m` is not `σ`-split for `σ = 𝟙` over `ℚ` (`2 ≠ 2⁻¹`).
Catches: dropping the split condition. Catalogue: nt-def-split-torus. -/
theorem not_isSigmaSplitTorus_gm_id : ¬ IsSigmaSplitTorus (𝟙 (gmG ℚ)) (gmIncl ℚ) := fun h => by
  have e := h.map_inv (CommAlgCat.of ℚ ℚ) two
  change two = two⁻¹ at e
  have e' := congrArg Units.val e
  simp only [two, Units.val_inv_eq_inv_val, Units.val_mk0] at e'
  norm_num at e'

/-- Non-instance: the squaring map `𝔾_m → 𝔾_m` satisfies `σ(t²) = (t²)⁻¹` for `σ = (·)⁻¹` but is
not an embedding (`(-1)² = 1²`).
Catches a definition without injectivity. Catalogue: nt-def-split-torus. -/
theorem not_isSigmaSplitTorus_gmSq : ¬ IsSigmaSplitTorus (gmInv ℚ) (gmSqIncl ℚ) := fun h => by
  have e : ((gmSqIncl ℚ).app (CommAlgCat.of ℚ ℚ)).hom (-1 : ℚˣ) =
      ((gmSqIncl ℚ).app (CommAlgCat.of ℚ ℚ)).hom 1 := by
    change (-1 : ℚˣ) ^ 2 = (1 : ℚˣ) ^ 2
    simp
  have h3 : (-1 : ℚˣ) = 1 := h.injective _ e
  have h4 := congrArg Units.val h3
  norm_num at h4

/-- Non-instance: `𝔾_a` with `x ↦ -x` satisfies `σ(x) = x⁻¹` (in `Multiplicative`) but is not a
torus. Catches a definition with the torus condition dropped. Catalogue: nt-def-split-torus. -/
theorem not_isSigmaSplitTorus_ga : ¬ IsSigmaSplitTorus gaNeg gaIncl := fun h =>
  not_isTorus_ga h.isTorus

theorem one_add_eps_mul : (1 + DualNumber.eps : DualNumber ℚ) * (1 - DualNumber.eps) = 1 := by
  rw [add_mul, one_mul, mul_sub, mul_one, DualNumber.eps_mul_eps, sub_zero, sub_add_cancel]

/-- The unit `1 + ε ∈ ℚ[ε]ˣ`. -/
def onePlusEps : (DualNumber ℚ)ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := one_add_eps_mul
  inv_val := by rw [mul_comm]; exact one_add_eps_mul

/-- For `σ = (·)⁻¹` on `T = 𝔾_m`, `T^σ = (μ₂)°` has `T^σ(ℚ) = 1`.
Catches a definition that builds `T^σ` from `σ(t) = t⁻¹`, i.e. all of `𝔾_m`. Catalogue:
nt-con-t-and-t-for-a-stable-torus-t. -/
theorem fixedSubtorus_gmInv : fixedSubtorus (gmInv ℚ) (gmIncl ℚ) (CommAlgCat.of ℚ ℚ) = ⊥ :=
  identityComponentOf_eq_bot
    (fun _ _ hx => mul_self_of_mem_fixedSubgroup_gmInv hx.2)
    (fun _ => ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩)

/-- For `σ = 𝟙` on `T = 𝔾_m`, `T_σ = (μ₂)°` has `T_σ(ℚ) = 1`.
Catches definitions with swapped notions or with the identity component dropped (`-1` is `𝟙`-split). Catalogue:
nt-con-t-and-t-for-a-stable-torus-t. -/
theorem splitSubtorus_id : splitSubtorus (𝟙 (gmG ℚ)) (gmIncl ℚ) (CommAlgCat.of ℚ ℚ) = ⊥ :=
  identityComponentOf_eq_bot (fun _ x hx => by
      have hx' : x = x⁻¹ := hx.2
      calc x * x = x * x⁻¹ := by rw [← hx']
        _ = 1 := mul_inv_cancel x)
    (fun _ => ⟨Subgroup.one_mem _, inv_one.symm⟩)

/-- For `σ = (·)⁻¹` on `T = 𝔾_m`, `T_σ = 𝔾_m` contains `1 + ε ∈ 𝔾_m(ℚ[ε])`, which is
not `σ`-fixed. Catches `T_σ` built from `σ(t) = t`. Catalogue:
nt-con-t-and-t-for-a-stable-torus-t. -/
theorem onePlusEps_mem_splitSubtorus_gmInv :
    gmMk onePlusEps ∈ splitSubtorus (gmInv ℚ) (gmIncl ℚ) (CommAlgCat.of ℚ (DualNumber ℚ)) := by
  refine Subgroup.subset_closure ⟨⟨MonoidHom.mem_range.2 ⟨onePlusEps, rfl⟩, rfl⟩,
    fun Ω _ _ _ f => ?_⟩
  have he : f.hom DualNumber.eps = 0 := by
    have : f.hom DualNumber.eps * f.hom DualNumber.eps = 0 := by
      rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
    exact mul_self_eq_zero.1 this
  have hmap : ((gmG ℚ).map f).hom (gmMk onePlusEps) = 1 := by
    apply gmExt
    change f.hom (1 + DualNumber.eps) = 1
    rw [map_add, map_one, he, add_zero]
  rw [hmap]
  let _ := zariskiTopology (gmG ℚ) Ω
  exact mem_connectedComponentIn ⟨Subgroup.one_mem _, inv_one.symm⟩

/-- `(g ∘ f)_Ω = g_Ω ∘ (id ⊗ f)` on `Ω ⊗ A`. -/
theorem productMap_comp_apply {F Ω A B : Type*} [Field F] [CommRing Ω] [Algebra F Ω]
    [CommRing A] [Algebra F A] [CommRing B] [Algebra F B] (f : A →ₐ[F] B) (g : B →ₐ[F] Ω)
    (p : Ω ⊗[F] A) : Algebra.TensorProduct.productMap (AlgHom.id F Ω) (g.comp f) p =
      Algebra.TensorProduct.productMap (AlgHom.id F Ω) g
        (Algebra.TensorProduct.map (AlgHom.id F Ω) f p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul ω a => rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- The point `T ∈ 𝔾_m(k[T, T⁻¹])`. -/
def gmT (k : Type) [Field k] : (gmG k).obj (CommAlgCat.of k (LaurentPolynomial k)) :=
  gmHomEquiv k _ (𝟙 _)

/-- The point `x ∈ 𝔾_m(A)` is the image of `T` under `T ↦ x`. -/
theorem gm_map_gmT {k : Type} [Field k] {A : CommAlgCat.{0} k} (x : (gmG k).obj A) :
    ((gmG k).map ((gmHomEquiv k A).symm x)).hom (gmT k) = x :=
  Units.ext (congrArg Units.val ((gmHomEquiv k A).apply_symm_apply x))

/-- `x^* = ev_x ∘ T^*`: coordinates on `𝔾_m` factor through `k[T, T⁻¹]`. -/
theorem coordHom_gm {k : Type} [Field k] {A : CommAlgCat.{0} k} (x : (gmG k).obj A) :
    coordHom (gmG k) x = ((gmHomEquiv k A).symm x).hom.comp (coordHom (gmG k) (gmT k)) := by
  conv_lhs => rw [← gm_map_gmT x]
  rw [coordHom_map]

/-- `ev_x(T^n) = x^n`. -/
theorem gmHomEquiv_symm_T {k : Type} [Field k] {A : CommAlgCat.{0} k} (x : Aˣ) (n : ℤ) :
    ((gmHomEquiv k A).symm x).hom (LaurentPolynomial.T n) = ((x ^ n : Aˣ) : A) := by
  show (AddMonoidAlgebra.lift k A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ x)))
    (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply]
  rfl

/-- Clearing denominators: for `q ∈ Ω ⊗ ℚ[T, T⁻¹]` there are `N` and `P ∈ Ω[X]` with
`x^N q(x) = P(x)` for all `x ∈ Ωˣ`. -/
theorem exists_pow_mul_eval (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    (q : Ω ⊗[ℚ] LaurentPolynomial ℚ) : ∃ (N : ℕ) (P : Polynomial Ω), ∀ x : Ωˣ,
      (x : Ω) ^ N * Algebra.TensorProduct.productMap (AlgHom.id ℚ Ω)
        ((gmHomEquiv ℚ (CommAlgCat.of ℚ Ω)).symm x).hom q = P.eval (x : Ω) := by
  induction q using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, fun x => by rw [map_zero, mul_zero, Polynomial.eval_zero]⟩
  | tmul ω a =>
    obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow a
    refine ⟨n, Polynomial.C ω * f.map (algebraMap ℚ Ω), fun x => ?_⟩
    set e := ((gmHomEquiv ℚ (CommAlgCat.of ℚ Ω)).symm x).hom
    have he : e.comp Polynomial.toLaurentAlg = Polynomial.aeval (x : Ω) := by
      refine Polynomial.algHom_ext ?_
      rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.coe_toLaurentAlg,
        Polynomial.toLaurent_X, gmHomEquiv_symm_T, zpow_one]
    have h1 : e (Polynomial.toLaurent f) = Polynomial.aeval (x : Ω) f := by
      rw [← he, AlgHom.comp_apply, Polynomial.coe_toLaurentAlg]
    rw [hf, map_mul, gmHomEquiv_symm_T, zpow_natCast, Units.val_pow_eq_pow_val] at h1
    rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_map_algebraMap, ← h1]
    ring
  | add p q hp hq =>
    obtain ⟨N₁, P₁, h₁⟩ := hp
    obtain ⟨N₂, P₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, Polynomial.X ^ N₂ * P₁ + Polynomial.X ^ N₁ * P₂, fun x => ?_⟩
    rw [map_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, ← h₁, ← h₂]
    ring

/-- A basic Zariski open of `𝔾_m(Ω)` is empty or cofinite. -/
theorem gm_basicOpen (Ω : Type) [Field Ω] [Algebra ℚ Ω]
    (p : Ω ⊗[ℚ] (gmG ℚ ⋙ forget GrpCat).coreprX) :
    {x : (gmG ℚ).obj (CommAlgCat.of ℚ Ω) | Algebra.TensorProduct.productMap (AlgHom.id ℚ Ω)
      (coordHom (gmG ℚ) x) p ≠ 0} = ∅ ∨
    {x : (gmG ℚ).obj (CommAlgCat.of ℚ Ω) | Algebra.TensorProduct.productMap (AlgHom.id ℚ Ω)
      (coordHom (gmG ℚ) x) p ≠ 0}ᶜ.Finite := by
  obtain ⟨N, P, hP⟩ := exists_pow_mul_eval Ω
    (Algebra.TensorProduct.map (AlgHom.id ℚ Ω) (coordHom (gmG ℚ) (gmT ℚ)) p)
  have hv : ∀ x : (gmG ℚ).obj (CommAlgCat.of ℚ Ω), Algebra.TensorProduct.productMap
      (AlgHom.id ℚ Ω) (coordHom (gmG ℚ) x) p = 0 ↔ P.eval (x : Ωˣ).val = 0 := by
    intro x
    have e := productMap_comp_apply (Ω := Ω) (coordHom (gmG ℚ) (gmT ℚ))
      ((gmHomEquiv ℚ (CommAlgCat.of ℚ Ω)).symm x).hom p
    rw [← coordHom_gm] at e
    rw [e, ← hP x, mul_eq_zero, or_iff_right (pow_ne_zero _ (x : Ωˣ).ne_zero)]
  by_cases hP0 : P = 0
  · left
    exact Set.eq_empty_iff_forall_notMem.2 fun x hx =>
      hx ((hv x).2 (by rw [hP0, Polynomial.eval_zero]))
  · right
    refine ((Polynomial.finite_setOfPred_isRoot hP0).preimage
      (Units.val_injective (α := Ω)).injOn).subset fun x hx => ?_
    exact (hv x).1 (not_not.1 hx)

/-- Every Zariski open of `𝔾_m(Ω)` is empty or cofinite. -/
theorem gm_isOpen (Ω : Type) [Field Ω] [Algebra ℚ Ω] {s : Set ((gmG ℚ).obj (CommAlgCat.of ℚ Ω))}
    (hs : IsOpen[zariskiTopology (gmG ℚ) Ω] s) : s = ∅ ∨ sᶜ.Finite := by
  change TopologicalSpace.GenerateOpen _ s at hs
  induction hs with
  | basic s hs =>
    obtain ⟨p, rfl⟩ := hs
    exact gm_basicOpen Ω p
  | univ => exact Or.inr (by rw [Set.compl_univ]; exact Set.finite_empty)
  | inter s t _ _ hs ht =>
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    rcases ht with rfl | ht
    · exact Or.inl (Set.inter_empty s)
    exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
  | sUnion S _ h =>
    by_cases hS : ∃ t ∈ S, t.Nonempty
    · obtain ⟨t, ht, hne⟩ := hS
      rcases h t ht with rfl | hfin
      · exact absurd hne Set.not_nonempty_empty
      exact Or.inr (hfin.subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem ht)))
    · push Not at hS
      exact Or.inl (Set.sUnion_eq_empty.2 hS)

/-- `𝔾_m(Ω)` is Zariski connected (indeed irreducible) for an infinite field `Ω ⊇ ℚ`. -/
theorem isPreconnected_univ_gm (Ω : Type) [Field Ω] [Algebra ℚ Ω] [Infinite Ω] :
    @IsPreconnected _ (zariskiTopology (gmG ℚ) Ω) Set.univ := by
  let _ := zariskiTopology (gmG ℚ) Ω
  have hinf : (Set.univ : Set ((gmG ℚ).obj (CommAlgCat.of ℚ Ω))).Infinite := fun hfin => by
    have : Finite ((gmG ℚ).obj (CommAlgCat.of ℚ Ω)) := Set.finite_univ_iff.1 hfin
    have h0 : ({0}ᶜ : Set Ω).Finite :=
      (Set.finite_range (fun x : (gmG ℚ).obj (CommAlgCat.of ℚ Ω) => gmVal x)).subset
        fun y hy => ⟨gmMk (Units.mk0 y hy), rfl⟩
    exact Set.infinite_univ (by rw [← Set.union_compl_self {(0 : Ω)}]; exact
      (Set.finite_singleton 0).union h0)
  refine IsPreirreducible.isPreconnected fun u v hu hv ⟨x, _, hx⟩ ⟨y, _, hy⟩ => ?_
  rcases gm_isOpen Ω hu with rfl | hu'
  · exact absurd hx (Set.notMem_empty x)
  rcases gm_isOpen Ω hv with rfl | hv'
  · exact absurd hy (Set.notMem_empty y)
  obtain ⟨z, hz⟩ := (hinf.sdiff (hu'.union hv')).nonempty
  refine ⟨z, trivial, ?_⟩
  have := hz.2
  rw [← Set.compl_inter, Set.mem_compl_iff, not_not] at this
  exact this

/-- `N°(ℚ) = N(ℚ)` for `N = 𝔾_m` (any subfunctor containing every point). -/
theorem mem_identityComponentOf_gm {N : ∀ R : CommAlgCat.{0} ℚ, Set ((gmG ℚ).obj R)}
    (hN : ∀ R x, x ∈ N R) {R : CommAlgCat.{0} ℚ} (g : (gmG ℚ).obj R) :
    g ∈ identityComponentOf N R :=
  Subgroup.subset_closure ⟨hN R g, fun Ω _ _ _ f => by
    let _ := zariskiTopology (gmG ℚ) Ω
    exact (isPreconnected_univ_gm Ω).subset_connectedComponentIn (Set.mem_univ 1)
      (fun x _ => hN _ x) (Set.mem_univ _)⟩

/-- For `σ = 𝟙` on `𝔾_m` over `ℚ`, `H = (G^𝟙)° = 𝔾_m`, so `2 ∈ H(ℚ)` (`2` is not `1` at any
geometric point: `H` is not the geometric kernel).
Catches: `identityComponentOf N` taken as the points whose geometric points are all `1`.
Catalogue: nt-def-symmetric-subgroup. -/
theorem two_mem_symmetricSubgroup_id :
    gmMk two ∈ symmetricSubgroup (𝟙 (gmG ℚ)) (CommAlgCat.of ℚ ℚ) :=
  mem_identityComponentOf_gm (fun _ _ => rfl) _

/-- For `σ = (·)⁻¹` on `T = 𝔾_m`, `T_σ = 𝔾_m`, so `2 ∈ T_σ(ℚ)`.
Catches a definition that takes `identityComponentOf N` as the geometric kernel, and one that takes `T_σ` from `σ(t) = t`.
Catalogue: nt-con-t-and-t-for-a-stable-torus-t. -/
theorem two_mem_splitSubtorus_gmInv :
    gmMk two ∈ splitSubtorus (gmInv ℚ) (gmIncl ℚ) (CommAlgCat.of ℚ ℚ) :=
  by refine mem_identityComponentOf_gm (fun _ x => ?_) _; exact ⟨⟨x, rfl⟩, rfl⟩

/-- For `σ = 𝟙` on `T = 𝔾_m`, `T^σ = T = 𝔾_m`, so `2 ∈ T^𝟙(ℚ)`.
Catches: `identityComponentOf N` taken as the geometric kernel; a definition taking `T^σ` from `σ(t) = t⁻¹`.
Catalogue: nt-con-t-and-t-for-a-stable-torus-t. -/
theorem two_mem_fixedSubtorus_id :
    gmMk two ∈ fixedSubtorus (𝟙 (gmG ℚ)) (gmIncl ℚ) (CommAlgCat.of ℚ ℚ) :=
  by refine mem_identityComponentOf_gm (fun _ x => ?_) _; exact ⟨⟨x, rfl⟩, rfl⟩

/-- A natural map of corepresentable functors is Zariski continuous on `Ω`-points. -/
theorem continuous_zariski {F : Type u} [Field F] {G₁ G₂ : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    [(G₁ ⋙ forget GrpCat).IsCorepresentable] [(G₂ ⋙ forget GrpCat).IsCorepresentable]
    (φ : G₁ ⋙ forget GrpCat ⟶ G₂ ⋙ forget GrpCat) (Ω : Type u) [CommRing Ω] [Algebra F Ω] :
    Continuous[zariskiTopology G₁ Ω, zariskiTopology G₂ Ω]
      (fun x => φ.app (CommAlgCat.of F Ω) x) := by
  let _ := zariskiTopology G₁ Ω
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨a, rfl⟩
  have hc : ∀ x : G₁.obj (CommAlgCat.of F Ω), coordHom G₂ (φ.app _ x) =
      (coordHom G₁ x).comp (coordHom G₂ (φ.app _ (G₁ ⋙ forget GrpCat).coreprx)) := by
    intro x
    conv_lhs => rw [← map_coordHom_coreprx x]
    have e : φ.app _ ((G₁.map (CommAlgCat.ofHom (coordHom G₁ x))).hom
        (G₁ ⋙ forget GrpCat).coreprx) = (G₂.map (CommAlgCat.ofHom (coordHom G₁ x))).hom
          (φ.app _ (G₁ ⋙ forget GrpCat).coreprx) := NatTrans.naturality_apply φ _ _
    rw [e, coordHom_map]
    rfl
  have h : IsOpen[zariskiTopology G₁ Ω] {x | Algebra.TensorProduct.productMap (AlgHom.id F Ω)
      (coordHom G₁ x) (Algebra.TensorProduct.map (AlgHom.id F Ω)
        (coordHom G₂ (φ.app _ (G₁ ⋙ forget GrpCat).coreprx)) a) ≠ 0} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩
  convert h using 1
  ext x
  show _ ≠ _ ↔ _ ≠ _
  rw [hc, productMap_comp_apply]

/-- `GL₂`, `A ↦ GL₂(A)`, as a group functor. -/
abbrev gl2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (GL (Fin 2) A)
  map f := GrpCat.ofHom (Units.map (f.hom.mapMatrix (m := Fin 2)).toRingHom.toMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coordinate ring `ℚ[x_{ij}, e]/(e det(x) - 1)` of `GL₂`. -/
abbrev glPoly : Type := MvPolynomial (Option (Fin 2 × Fin 2)) ℚ

/-- The matrix `(x_{ij})` over `glPoly`. -/
def glPolyMat : Matrix (Fin 2) (Fin 2) glPoly := Matrix.of fun i j => MvPolynomial.X (some (i, j))

/-- The ideal `(e det(x) - 1)`. -/
abbrev glIdeal : Ideal glPoly := Ideal.span {MvPolynomial.X none * glPolyMat.det - 1}

/-- The coordinate ring of `GL₂`. -/
abbrev glRing : Type := glPoly ⧸ glIdeal

theorem glRing_rel : Ideal.Quotient.mkₐ ℚ glIdeal (MvPolynomial.X none) *
    ((Ideal.Quotient.mkₐ ℚ glIdeal).mapMatrix glPolyMat).det = 1 := by
  rw [← AlgHom.map_det, ← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mkₐ ℚ glIdeal),
    ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- The universal point of `GL₂`. -/
def glUniv : GL (Fin 2) glRing :=
  ((Matrix.isUnit_iff_isUnit_det _).2
    (IsUnit.of_mul_eq_one_right _ glRing_rel)).unit

/-- The coordinates `glRing → Y` of a point `g ∈ GL₂(Y)`. -/
def glLift {Y : Type} [CommRing Y] [Algebra ℚ Y] (g : GL (Fin 2) Y) : glRing →ₐ[ℚ] Y :=
  Ideal.Quotient.liftₐ glIdeal (MvPolynomial.aeval fun o => o.elim
    (((Matrix.GeneralLinearGroup.det g)⁻¹ : Yˣ) : Y)
      fun ij => (g : Matrix (Fin 2) (Fin 2) Y) ij.1 ij.2)
    fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have hm : (MvPolynomial.aeval fun o => o.elim (((Matrix.GeneralLinearGroup.det g)⁻¹ : Yˣ) : Y)
        fun ij => (g : Matrix (Fin 2) (Fin 2) Y) ij.1 ij.2).mapMatrix glPolyMat =
          (g : Matrix (Fin 2) (Fin 2) Y) := Matrix.ext fun i j => MvPolynomial.aeval_X _ _
    rw [map_mul, map_sub, map_mul, AlgHom.map_det, hm, MvPolynomial.aeval_X, map_one]
    simp only [Option.elim_none]
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Units.inv_mul, sub_self, mul_zero]

theorem glLift_mat {Y : Type} [CommRing Y] [Algebra ℚ Y] (g : GL (Fin 2) Y) :
    (glLift g).mapMatrix (glUniv : Matrix (Fin 2) (Fin 2) glRing) = g :=
  Matrix.ext fun i j => by
    show ((glLift g).comp (Ideal.Quotient.mkₐ ℚ glIdeal)) (MvPolynomial.X (some (i, j))) = _
    rw [glLift, Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]
    rfl

/-- `GL₂` is corepresented by `glRing`. -/
def gl2Corep : (gl2 ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℚ glRing) where
  homEquiv {Y} :=
    { toFun f := Units.map (f.hom.mapMatrix (m := Fin 2)).toRingHom.toMonoidHom glUniv
      invFun g := CommAlgCat.ofHom (glLift (show GL (Fin 2) Y from g))
      left_inv f := by
        refine CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext ℚ (MvPolynomial.algHom_ext ?_))
        rintro (_ | ⟨i, j⟩)
        · show ((glLift _).comp (Ideal.Quotient.mkₐ ℚ glIdeal)) (MvPolynomial.X none) =
            f.hom (Ideal.Quotient.mkₐ ℚ glIdeal (MvPolynomial.X none))
          rw [glLift, Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]
          have h1 := congrArg f.hom glRing_rel
          rw [map_mul, AlgHom.map_det, map_one] at h1
          exact (Units.eq_inv_of_mul_eq_one_left
            (by rw [Matrix.GeneralLinearGroup.val_det_apply, mul_comm]; exact h1)).symm
        · exact congr_fun (congr_fun (glLift_mat
            (Units.map (f.hom.mapMatrix (m := Fin 2)).toRingHom.toMonoidHom glUniv)) i) j
      right_inv g := Units.ext (glLift_mat g) }
  homEquiv_comp _ _ := Units.ext (Matrix.ext fun _ _ => rfl)

instance : (gl2 ⋙ forget GrpCat).IsCorepresentable := gl2Corep.isCorepresentable

@[simp] theorem gl2_map_apply {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) (g : GL (Fin 2) A)
    (i j : Fin 2) :
    (((gl2.map f).hom g : GL (Fin 2) B) : Matrix (Fin 2) (Fin 2) B) i j =
      f.hom ((g : Matrix (Fin 2) (Fin 2) A) i j) := rfl

/-- `J = diag(1, -1) ∈ GL₂(A)`. -/
def glJ (A : CommAlgCat.{0} ℚ) : GL (Fin 2) A :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem gl2_map_glJ {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) : (gl2.map f).hom (glJ A) = glJ B :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [glJ])

theorem glJ_map {A B : CommAlgCat.{0} ℚ} (f : A ⟶ B) :
    Units.map (f.hom.mapMatrix (m := Fin 2)).toRingHom.toMonoidHom (glJ A) = glJ B :=
  gl2_map_glJ f

theorem glJ_mul_self (A : CommAlgCat.{0} ℚ) : glJ A * glJ A = 1 :=
  Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [glJ, Matrix.mul_apply, Fin.sum_univ_two])

/-- The involution `σ = Ad diag(1, -1)` of `GL₂`. -/
def gl2Sigma : gl2 ⟶ gl2 where
  app A := GrpCat.ofHom (MulAut.conj (glJ A)).toMonoidHom
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun g => by
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply, GrpCat.hom_ofHom,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [map_mul, map_mul, map_inv, glJ_map])

theorem gl2Sigma_app {A : CommAlgCat.{0} ℚ} (g : GL (Fin 2) A) :
    (gl2Sigma.app A).hom g = glJ A * g * (glJ A)⁻¹ := rfl

theorem half_mul_two {A : Type} [CommRing A] [Algebra ℚ A] : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

/-- `[[a, b], [b, a]]` with `a = (t + t⁻¹)/2`, `b = (t - t⁻¹)/2`, so `a² - b² = 1`. -/
def glTorusMat {A : Type} [CommRing A] [Algebra ℚ A] (t : Aˣ) : Matrix (Fin 2) (Fin 2) A :=
  !![algebraMap ℚ A 2⁻¹ * (t + ↑t⁻¹), algebraMap ℚ A 2⁻¹ * (t - ↑t⁻¹);
    algebraMap ℚ A 2⁻¹ * (t - ↑t⁻¹), algebraMap ℚ A 2⁻¹ * (t + ↑t⁻¹)]

theorem glTorusMat_mul {A : Type} [CommRing A] [Algebra ℚ A] (t s : Aˣ) :
    glTorusMat t * glTorusMat s = glTorusMat (t * s) := by
  have hc := half_mul_two (A := A)
  set c := algebraMap ℚ A 2⁻¹
  have e : ((t * s)⁻¹ : Aˣ) = t⁻¹ * s⁻¹ := mul_inv t s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [glTorusMat, e, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination ((t : A) * s + ↑t⁻¹ * ↑s⁻¹) * c * hc
  · linear_combination ((t : A) * s - ↑t⁻¹ * ↑s⁻¹) * c * hc
  · linear_combination ((t : A) * s - ↑t⁻¹ * ↑s⁻¹) * c * hc
  · linear_combination ((t : A) * s + ↑t⁻¹ * ↑s⁻¹) * c * hc

theorem glTorusMat_one {A : Type} [CommRing A] [Algebra ℚ A] : glTorusMat (1 : Aˣ) = 1 := by
  have hc := half_mul_two (A := A)
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [glTorusMat, inv_one, Units.val_one, sub_self,
    mul_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true]
  · linear_combination hc
  · linear_combination hc

/-- `t ↦ [[a, b], [b, a]]`, `𝔾_m ≅ {a² - b² = 1} ⊆ GL₂` over `ℚ`-algebras. -/
def glTorusHom (A : Type) [CommRing A] [Algebra ℚ A] : Aˣ →* GL (Fin 2) A where
  toFun t := ⟨glTorusMat t, glTorusMat t⁻¹, by rw [glTorusMat_mul, mul_inv_cancel, glTorusMat_one],
    by rw [glTorusMat_mul, inv_mul_cancel, glTorusMat_one]⟩
  map_one' := Units.ext glTorusMat_one
  map_mul' t s := Units.ext (glTorusMat_mul t s).symm

/-- The `σ`-split torus `{[[a, b], [b, a]] | a² - b² = 1} ⊆ GL₂`, as `𝔾_m → GL₂`. -/
def gl2Torus : gm ℚ ⋙ forget₂ CommGrpCat GrpCat ⟶ gl2 where
  app A := GrpCat.ofHom (glTorusHom A)
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext (Matrix.ext fun i j => by
    change glTorusMat (Units.map (f.hom : (A : Type) →* (B : Type)) t) i j =
      f.hom (glTorusMat (A := A) t i j)
    fin_cases i <;> fin_cases j <;> simp [glTorusMat] <;> rfl))

theorem glJ_conj_torus {A : CommAlgCat.{0} ℚ} (t : Aˣ) :
    glJ A * (gl2Torus.app A).hom t * (glJ A)⁻¹ = (gl2Torus.app A).hom t⁻¹ := by
  change glJ A * glTorusHom A t * (glJ A)⁻¹ = glTorusHom A t⁻¹
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    simp [glJ, glTorusHom, glTorusMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `t ↦ diag(1, t)`, `𝔾_m → GL₂`. -/
def glDiagHom (A : Type) [CommRing A] : Aˣ →* GL (Fin 2) A where
  toFun t := ⟨!![1, 0; 0, (t : A)], !![1, 0; 0, ↑t⁻¹],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  map_one' := Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' t s := Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- `t ↦ diag(1, t)` as a morphism of group functors `𝔾_m ⟶ GL₂`. -/
def gl2Diag : gmG ℚ ⟶ gl2 where
  app A := GrpCat.ofHom (glDiagHom A)
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext (Matrix.ext fun i j => by
    change (glDiagHom B (Units.map (f.hom : (A : Type) →* (B : Type)) t) : Matrix _ _ B) i j =
      f.hom ((glDiagHom A t : Matrix _ _ A) i j)
    fin_cases i <;> fin_cases j <;> (simp [glDiagHom]; try rfl)))

/-- `J = diag(1, -1)` lies in `H = (GL₂^σ)°` (the diagonal torus), via `t ↦ diag(1, t)`. -/
theorem glJ_mem_symmetricSubgroup (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω] :
    glJ (CommAlgCat.of ℚ Ω) ∈ symmetricSubgroup gl2Sigma (CommAlgCat.of ℚ Ω) := by
  refine Subgroup.subset_closure ⟨show glJ _ * glJ _ * (glJ _)⁻¹ = glJ _ from
    mul_inv_cancel_right _ _, fun Ω' _ _ _ f => ?_⟩
  let _ := zariskiTopology gl2 Ω'
  let _ := zariskiTopology (gmG ℚ) Ω'
  rw [gl2_map_glJ]
  have hs : @IsPreconnected (GL (Fin 2) Ω') (zariskiTopology gl2 Ω')
      (Set.range fun t : (gmG ℚ).obj (CommAlgCat.of ℚ Ω') => glDiagHom Ω' t) := by
    rw [← Set.image_univ]
    exact (isPreconnected_univ_gm Ω').image _
      (continuous_zariski (Functor.whiskerRight gl2Diag (forget GrpCat)) Ω').continuousOn
  refine hs.subset_connectedComponentIn ⟨1, map_one (glDiagHom Ω')⟩ ?_
    ⟨gmMk (-1), Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [glDiagHom, glJ, gmMk])⟩
  rintro _ ⟨t, rfl⟩
  change glJ (CommAlgCat.of ℚ Ω') * glDiagHom Ω' t * (glJ (CommAlgCat.of ℚ Ω'))⁻¹ =
    glDiagHom Ω' t
  exact Units.ext (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [glDiagHom, glJ, Matrix.mul_apply, Fin.sum_univ_two])

/-- `J` normalises the torus `{[[a, b], [b, a]]}` after every base change, and lies in `H`. -/
theorem glJ_mem_normalizerIn (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω] :
    glJ (CommAlgCat.of ℚ Ω) ∈ normalizerIn (symmetricSubgroup gl2Sigma)
      (fun S => (gl2Torus.app S).hom.range) (CommAlgCat.of ℚ Ω) := by
  refine Subgroup.mem_inf.2 ⟨glJ_mem_symmetricSubgroup Ω, Subgroup.mem_iInf.2 fun S =>
    Subgroup.mem_iInf.2 fun f => Subgroup.mem_comap.2 ?_⟩
  rw [gl2_map_glJ, Subgroup.mem_set_normalizer_iff]
  intro h
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t⁻¹, (glJ_conj_torus t).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t⁻¹, ?_⟩
    have hJ : (glJ S)⁻¹ = glJ S := inv_eq_of_mul_eq_one_right (glJ_mul_self S)
    refine (glJ_conj_torus (A := S) t).symm.trans ?_
    rw [ht, hJ]
    calc glJ S * (glJ S * h * glJ S) * glJ S = (glJ S * glJ S) * h * (glJ S * glJ S) := by group
      _ = h := by rw [glJ_mul_self, one_mul, mul_one]

/-- For `GL₂` over `ℚ` with `σ = Ad diag(1, -1)` and the `σ`-split torus
`{[[a, b], [b, a]] | a² - b² = 1}`, the little Weyl group `W(T_σ, H)(ℚ̄)` is nontrivial:
`J = diag(1, -1) ∈ H` normalises `T_σ` (`J t J⁻¹ = t⁻¹`) without centralising it (`W = ℤ/2`).
Catches: `W` always trivial (`N ⧸ N`), `C_H(T)` replaced by `N_H(T)`. Catalogue:
nt-def-little-weyl-group-of-a-symmetric-variety. -/
theorem littleWeylGroup_gl2_nontrivial :
    ¬ Subsingleton (LittleWeylGroup gl2Sigma gl2Torus (AlgebraicClosure ℚ)) := fun h => by
  have : CharZero (AlgebraicClosure ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  have e : (QuotientGroup.mk ⟨_, glJ_mem_normalizerIn (AlgebraicClosure ℚ)⟩ :
      LittleWeylGroup gl2Sigma gl2Torus (AlgebraicClosure ℚ)) = 1 := Subsingleton.elim _ _
  rw [QuotientGroup.eq_one_iff, ker_normalizerInConj, Subgroup.mem_subgroupOf] at e
  let t : (AlgebraicClosure ℚ)ˣ := Units.mk0 2 two_ne_zero
  have hc := commute_of_mem_centralizerIn e (𝟙 _) (a := (gl2Torus.app _).hom t) ⟨t, rfl⟩
  rw [gl2_map_glJ] at hc
  change glTorusHom _ t * glJ _ = glJ _ * glTorusHom _ t at hc
  have h01 := congrArg (fun M : GL (Fin 2) (AlgebraicClosure ℚ) =>
    (M : Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ)) 0 1) hc
  simp [glJ, glTorusHom, glTorusMat, Matrix.mul_apply, Fin.sum_univ_two, t] at h01
  norm_num at h01

/-- For `σ = (·)⁻¹` on `𝔾_m`, `B_σ(g) = g²`.
Catches: `g ↦ g σ(g)` (constant `1` here). Catalogue: nt-con-moment-map-for-a-symmetric-variety. -/
theorem momentMap_gmInv {k : Type} [Field k] (R : CommAlgCat.{0} k) (g : (gmG k).obj R) :
    (momentMap (gmInv k)).app R g = g * g := by
  rw [momentMap_app]
  show g * (g⁻¹)⁻¹ = g * g
  rw [inv_inv]

/-- `2 ∈ Q(ℚ)` for `σ = (·)⁻¹`, via a square root of `2` in any algebraically closed `Ω ⊇ ℚ`. -/
theorem two_mem_momentImage_gmInv_of (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra ℚ Ω] :
    gmMk two ∈ momentImage (gmInv ℚ) (CommAlgCat.of ℚ ℚ) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Ω) (n := 2) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hs
    exact two_ne_zero hs.symm
  refine mem_momentImage_of_map (gmInv ℚ) (S := CommAlgCat.of ℚ Ω)
    (CommAlgCat.ofHom (Algebra.ofId ℚ Ω)) (algebraMap ℚ Ω).injective
    (gmMk (A := CommAlgCat.of ℚ Ω) (Units.mk0 s hs0)) ?_
  apply gmExt
  rw [momentMap_gmInv]
  change algebraMap ℚ Ω 2 = s * s
  rw [map_ofNat, ← hs, sq]

/-- For `σ = (·)⁻¹` on `𝔾_m` over `ℚ`, `Q = 𝔾_m` (squaring is onto after base change),
so `2 ∈ Q(ℚ)` although `2` is not a square in `ℚ`.
Catches taking `Q(R)` to be the pointwise image `B_σ(G(R))`. Catalogue:
nt-con-moment-map-for-a-symmetric-variety. -/
theorem two_mem_momentImage_gmInv : gmMk two ∈ momentImage (gmInv ℚ) (CommAlgCat.of ℚ ℚ) :=
  two_mem_momentImage_gmInv_of (AlgebraicClosure ℚ)

/-- For `σ = 𝟙` on `𝔾_m` over `ℚ`, `Q = {1}`: `2 ∉ Q(ℚ)` (`T - 1` vanishes on `Q`).
Catches: `Q = G` or a `Q` not cut out by the kernel of `B_σ^*`. Catalogue:
nt-con-moment-map-for-a-symmetric-variety. -/
theorem two_not_mem_momentImage_id : gmMk two ∉ momentImage (𝟙 (gmG ℚ)) (CommAlgCat.of ℚ ℚ) :=
  fun h => by
  have ha : gmVal (gmG ℚ ⋙ forget GrpCat).coreprx - 1 ∈ RingHom.ker (coordHom (gmG ℚ)
      ((momentMap (𝟙 (gmG ℚ))).app _ (gmG ℚ ⋙ forget GrpCat).coreprx)) := by
    rw [RingHom.mem_ker, momentMap_id, map_sub, map_one, coordHom_gmVal]
    exact sub_self _
  have h2 := h ha
  rw [RingHom.mem_ker, map_sub, map_one, coordHom_gmVal] at h2
  change (2 : ℚ) - 1 = 0 at h2
  norm_num at h2

end AlgebraicGroup.SymmetricVariety.Sanity
