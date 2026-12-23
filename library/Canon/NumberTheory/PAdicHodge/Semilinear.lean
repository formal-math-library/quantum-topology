import Canon.NumberTheory.PAdicHodge.Sen.Operator
import Mathlib.CategoryTheory.GradedObject

open CategoryTheory TensorProduct

universe u v w

/-- An *`(E,Γ)`-module*, `E` a commutative ring on which the group `Γ` acts by ring automorphisms:
an `E`-module `M` with an action of `Γ` by additive maps that is semilinear, `γ(e m) = γ(e) γ(m)`.
Equivalently a left module over the twisted group ring `E[Γ]`.
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.1.
Catalogue: nt-def-semilinear-representation-2. -/
structure SemilinearModuleCat (E : Type u) (Γ : Type v) [CommRing E] [Group Γ]
    [MulSemiringAction Γ E] where
  /-- The underlying `E`-module. -/
  carrier : Type u
  /-- The additive group structure of the carrier. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The `E`-module structure of the carrier. -/
  [isModule : Module E carrier]
  /-- The action of `Γ` by additive maps. -/
  act : Γ →* AddMonoid.End carrier
  /-- Semilinearity: `γ(e m) = γ(e) γ(m)`. -/
  act_smul (γ : Γ) (e : E) (m : carrier) : act γ (e • m) = (γ • e) • act γ m

namespace SemilinearModuleCat
variable {E : Type u} {Γ : Type v} [CommRing E] [Group Γ] [MulSemiringAction Γ E]

/-- An `(E,Γ)`-module coerces to its underlying type. -/
instance : CoeSort (SemilinearModuleCat E Γ) (Type u) := ⟨carrier⟩
attribute [instance] isAddCommGroup isModule

/-- A morphism of `(E,Γ)`-modules: a `Γ`-equivariant `E`-linear map.
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.1.
Catalogue: nt-def-semilinear-representation-2. -/
@[ext] structure Hom (M N : SemilinearModuleCat E Γ) where
  /-- The underlying `E`-linear map. -/
  hom : M →ₗ[E] N
  /-- `Γ`-equivariance. -/
  comm (γ : Γ) (m : M) : hom (M.act γ m) = N.act γ (hom m)

/-- The category of `(E,Γ)`-modules.
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.1.
Catalogue: nt-def-semilinear-representation-2. -/
instance : Category (SemilinearModuleCat E Γ) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun γ m => by rw [LinearMap.comp_apply, f.comm, g.comm]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `γ` on `M ⊗_E N`: the additive map `d ⊗ d' ↦ γd ⊗ γd'` (well defined by semilinearity).
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.2.
Catalogue: nt-con-tensor-product-and-internal-hom-of-e-modules. -/
noncomputable def tensorAct (M N : SemilinearModuleCat E Γ) (γ : Γ) : M ⊗[E] N →+ M ⊗[E] N :=
  liftAddHom (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun n => M.act γ m ⊗ₜ[E] N.act γ n)
    fun _ _ => by rw [map_add, tmul_add]) fun _ _ => by
      ext; simp only [map_add, add_tmul, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply])
    fun (e : E) m n => by simp only [AddMonoidHom.mk'_apply, M.act_smul, N.act_smul, smul_tmul]

/-- `γ(d ⊗ d') = γd ⊗ γd'`.
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.2.
Catalogue: nt-con-tensor-product-and-internal-hom-of-e-modules. -/
@[simp] theorem tensorAct_tmul (M N : SemilinearModuleCat E Γ) (γ : Γ) (m : M) (n : N) :
    tensorAct M N γ (m ⊗ₜ n) = M.act γ m ⊗ₜ N.act γ n :=
  liftAddHom_tmul _ _ _ _

/-- `M ⊗_E N` with `γ(d ⊗ d') = γd ⊗ γd'`, an `(E,Γ)`-module.
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.2.
Catalogue: nt-con-tensor-product-and-internal-hom-of-e-modules. -/
noncomputable def tensorObj (M N : SemilinearModuleCat E Γ) : SemilinearModuleCat E Γ where
  carrier := M ⊗[E] N
  act :=
    { toFun := tensorAct M N
      map_one' := AddMonoidHom.ext fun t => show tensorAct M N 1 t = t from
        t.induction_on (by simp only [map_zero]) (fun m n => by
          simp only [tensorAct_tmul, map_one, AddMonoid.End.coe_one, id_eq])
          fun x y hx hy => by simp only [map_add, hx, hy]
      map_mul' := fun γ δ => AddMonoidHom.ext fun t =>
        show tensorAct M N (γ * δ) t = tensorAct M N γ (tensorAct M N δ t) from
        t.induction_on (by simp only [map_zero]) (fun m n => by
          simp only [tensorAct_tmul, map_mul, AddMonoid.End.coe_mul, Function.comp_apply])
          fun x y hx hy => by simp only [map_add, hx, hy] }
  act_smul γ e t := show tensorAct M N γ (e • t) = (γ • e) • tensorAct M N γ t from
    t.induction_on (by simp only [smul_zero, map_zero]) (fun m n => by
      simp only [smul_tmul', tensorAct_tmul, M.act_smul])
      fun x y hx hy => by simp only [smul_add, map_add, hx, hy]

/-- `Hom_E(M, N)` with `(γη)(d) = γ(η(γ⁻¹d))`, an `(E,Γ)`-module.
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.2.
Catalogue: nt-con-tensor-product-and-internal-hom-of-e-modules. -/
def ihom (M N : SemilinearModuleCat E Γ) : SemilinearModuleCat E Γ where
  carrier := M →ₗ[E] N
  act :=
    { toFun := fun γ => AddMonoidHom.mk' (fun η =>
        { toFun := fun d => N.act γ (η (M.act γ⁻¹ d))
          map_add' := fun _ _ => by simp only [map_add]
          map_smul' := fun e d => by
            simp only [M.act_smul, map_smul, N.act_smul, smul_inv_smul, RingHom.id_apply] })
        fun _ _ => by ext; simp only [LinearMap.add_apply, map_add, LinearMap.coe_mk, AddHom.coe_mk]
      map_one' := AddMonoidHom.ext fun η => LinearMap.ext fun d =>
        show N.act 1 (η (M.act 1⁻¹ d)) = η d by
          simp only [map_one, inv_one, AddMonoid.End.coe_one, id_eq]
      map_mul' := fun γ δ => AddMonoidHom.ext fun η => LinearMap.ext fun d =>
        show N.act (γ * δ) (η (M.act (γ * δ)⁻¹ d)) =
          N.act γ (N.act δ (η (M.act δ⁻¹ (M.act γ⁻¹ d)))) by
          simp only [map_mul, mul_inv_rev, AddMonoid.End.coe_mul, Function.comp_apply] }
  act_smul γ e η := LinearMap.ext fun d =>
    show N.act γ ((e • η) (M.act γ⁻¹ d)) = (γ • e) • N.act γ (η (M.act γ⁻¹ d)) by
      rw [LinearMap.smul_apply, N.act_smul]

end SemilinearModuleCat

/-- The finite-dimensional `(E,Γ)`-modules, `E` a field: the objects of `Rep_E(Γ)`.
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.4.
Catalogue: nt-def-rep-e-finite-dimensional-e-modules-e-a-field. -/
def SemilinearModuleCat.finiteDimensional (E : Type u) (Γ : Type v) [Field E] [Group Γ]
    [MulSemiringAction Γ E] : ObjectProperty (SemilinearModuleCat E Γ) :=
  fun M => FiniteDimensional E M

/-- `Rep_E(Γ)`, the full subcategory of `(E,Γ)`-modules that are finite-dimensional over `E`.
See more: Fontaine, Représentations p-adiques semi-stables, §4.1.4.
Catalogue: nt-def-rep-e-finite-dimensional-e-modules-e-a-field. -/
abbrev FDSemilinearModuleCat (E : Type u) (Γ : Type v) [Field E] [Group Γ]
    [MulSemiringAction Γ E] : Type _ :=
  (SemilinearModuleCat.finiteDimensional E Γ).FullSubcategory

/-- `Grad_K`: `ℤ`-graded `K`-vector spaces `(Dᵢ)_{i ∈ ℤ}` (`D = ⊕ Dᵢ`), degree-preserving maps.
See more: Fontaine, Représentations p-adiques semi-stables, §3.4, unnumbered.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
abbrev GradedVectCat (K : Type u) [Field K] : Type (u + 1) := GradedObject ℤ (ModuleCat.{u} K)

/-- An object of `Fil_K`: a `K`-vector space `D` with a decreasing (`Filⁱ⁺¹ ⊆ Filⁱ`), exhaustive
(`⋃ Filⁱ = D`) and separated (`⋂ Filⁱ = 0`) filtration indexed by `ℤ`.
See more: Fontaine, Représentations p-adiques semi-stables, §3.4, unnumbered.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
structure FilteredVectCat (K : Type u) [Field K] where
  /-- The underlying vector space. -/
  carrier : Type u
  /-- The additive group structure of the carrier. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- The `K`-vector space structure of the carrier. -/
  [isModule : Module K carrier]
  /-- `Filⁱ D`. -/
  fil : ℤ → Submodule K carrier
  /-- Decreasing: `Filʲ ⊆ Filⁱ` for `i ≤ j`. -/
  antitone : Antitone fil
  /-- Exhaustive: `⋃ Filⁱ = D`. -/
  exhaustive : ⨆ i, fil i = ⊤
  /-- Separated: `⋂ Filⁱ = 0`. -/
  separated : ⨅ i, fil i = ⊥

namespace FilteredVectCat
variable {K : Type u} [Field K]

/-- A filtered vector space coerces to its underlying type. -/
instance : CoeSort (FilteredVectCat K) (Type u) := ⟨carrier⟩
attribute [instance] isAddCommGroup isModule

/-- A morphism of `Fil_K`: a linear map with `f(Filⁱ D₁) ⊆ Filⁱ D₂` for all `i`.
See more: Fontaine, Représentations p-adiques semi-stables, §3.4, unnumbered.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
@[ext] structure Hom (D₁ D₂ : FilteredVectCat K) where
  /-- The underlying linear map. -/
  hom : D₁ →ₗ[K] D₂
  /-- Compatibility with the filtrations: `f(Filⁱ D₁) ⊆ Filⁱ D₂`. -/
  map_fil (i : ℤ) : (D₁.fil i).map hom ≤ D₂.fil i

/-- The category `Fil_K`.
See more: Fontaine, Représentations p-adiques semi-stables, §3.4, unnumbered.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
instance : Category (FilteredVectCat K) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ => (Submodule.map_id _).le⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun i => (Submodule.map_comp _ _ _).trans_le
    ((Submodule.map_mono (f.map_fil i)).trans (g.map_fil i))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `f` is strictly compatible with the filtrations: `f(Filⁱ D₁) = f(D₁) ∩ Filⁱ D₂` for all `i`.
See more: Fontaine, Représentations p-adiques semi-stables, §3.4, unnumbered.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
def IsStrict {D₁ D₂ : FilteredVectCat K} (f : D₁ ⟶ D₂) : Prop :=
  ∀ i, (D₁.fil i).map f.hom = LinearMap.range f.hom ⊓ D₂.fil i

/-- `D₁ → D₂ → D₃` is exact in `Fil_K`: exact on underlying spaces, both maps strict.
See more: Fontaine, Représentations p-adiques semi-stables, §3.4, unnumbered.
Catalogue: nt-def-category-of-graded-resp-filtered-vector-spaces. -/
def IsStrictExact {D₁ D₂ D₃ : FilteredVectCat K} (f : D₁ ⟶ D₂) (g : D₂ ⟶ D₃) : Prop :=
  Function.Exact f.hom g.hom ∧ IsStrict f ∧ IsStrict g

end FilteredVectCat

/-- `B_alg`: the subring of `B` generated by the periods `d(v)` (`d : V → B` `E`-linear,
`G`-equivariant) of `B`-admissible finite-dimensional `V`; for `B = C`, `C_alg`.
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 3.9 v).
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
def Representation.algPeriods (E : Type u) (G : Type v) (B : Type w) [Field E] [Group G]
    [CommRing B] [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] : Subring B :=
  Subring.closure {b | ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module E V)
    (_ : FiniteDimensional E V) (ρ : Representation E G V) (d : V →ₗ[E] B),
    IsPeriodAdmissible B ρ ∧ (∀ g v, d (ρ g v) = g • d v) ∧ b ∈ LinearMap.range d}

/-- `C_HT`: the subring of `C` generated by the periods `d(v)` of Hodge–Tate `p`-adic
representations `V` of `G_K` (`Σᵢ hᵢ(V) = dim V`); `(B_HT)_alg = C_HT[t, t⁻¹]`.
See more: Fontaine, Représentations p-adiques semi-stables, Remarque 3.9 v).
Catalogue: nt-con-the-subring-c-ht-of-c-and-the-strict-inclusion-c-alg-c-ht. -/
def Representation.hodgeTatePeriods (p : ℕ) [Fact p.Prime] (K Kbar C : Type*) [Field K] [Field Kbar]
    [Algebra K Kbar] [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
    [SMulCommClass Gal(Kbar/K) ℚ_[p] C] : Subring C :=
  Subring.closure {c | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[p] V)
    (_ : FiniteDimensional ℚ_[p] V) (ρ : Representation ℚ_[p] Gal(Kbar/K) V) (d : V →ₗ[ℚ_[p]] C),
    ∑ᶠ i, ρ.hodgeTateNumber C i = Module.finrank ℚ_[p] V ∧ (∀ g v, d (ρ g v) = g • d v) ∧
      c ∈ LinearMap.range d}
