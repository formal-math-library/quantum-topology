import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StrataFunctor
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Direct sums of fibres on the strata

Constant sheaves with values in a direct sum are direct sums of constant sheaves. So the fibres of a
direct sum of complexes on a stratum are the direct sums of the fibres.

## Main results

* `WebsterWilliamson.QuotientStack.nonempty_locallyConstantSheaf_biproduct`
* `WebsterWilliamson.Charts.HasFibre.biproduct`
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace WebsterWilliamson

open Charts

/-- A morphism that commutes with two automorphisms commutes with their powers. -/
theorem zpow_hom_comp {C : Type*} [Category* C] {X Y : C} {θ : Aut X} {ψ : Aut Y} {f : X ⟶ Y}
    (h : θ.hom ≫ f = f ≫ ψ.hom) (n : ℤ) : (θ ^ n).hom ≫ f = f ≫ (ψ ^ n).hom := by
  let H : Subgroup (Aut X × Aut Y) :=
    { carrier := {p | p.1.hom ≫ f = f ≫ p.2.hom}
      mul_mem' {p p'} hp hp' := by
        change (p'.1.hom ≫ p.1.hom) ≫ f = f ≫ p'.2.hom ≫ p.2.hom
        rw [Category.assoc, hp, reassoc_of% hp']
      one_mem' := (Category.id_comp f).trans (Category.comp_id f).symm
      inv_mem' {p} hp := (Iso.inv_comp_eq (α := (p.1 : X ≅ X))).2 <|
        ((Iso.eq_comp_inv (α := (p.2 : Y ≅ Y))).2 hp.symm).trans (Category.assoc _ _ _) }
  exact H.zpow_mem (x := (θ, ψ)) h n

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {M N : ℕᵒᵖ ⥤ ModuleCat.{0} O} {θ : Aut M}
  {ψ : Aut N}

variable (F) in
/-- The map of sheaves of locally constant functions that a map of the values induces. -/
def locallyConstantMap {f : M ⟶ N} (h : θ.hom ≫ f = f ≫ ψ.hom) (Z : Set (SemiInvariant S)) :
    locallyConstantSheaf F M θ Z ⟶ locallyConstantSheaf F N ψ Z := ObjectProperty.homMk
  { app p := ModuleCat.ofHom (LocallyConstant.mapₗ O (f.app (.op p.unop.level)).hom)
    naturality p _ g := ModuleCat.hom_ext <| LinearMap.ext fun
      (s : LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level))) ↦
        LocallyConstant.ext fun P ↦ by
          have h' : valueMap M θ g.unop ≫ f.app _ = f.app _ ≫ valueMap N ψ g.unop := by
            rw [valueMap, valueMap, Category.assoc, ← NatTrans.comp_app, zpow_hom_comp h,
              NatTrans.comp_app, NatTrans.naturality_assoc]
          exact ConcreteCategory.congr_hom h' (s (Chart.locusMap Z g.unop P)) }

variable (Z : Set (SemiInvariant S))

theorem locallyConstantMap_comp_eq_id {f : M ⟶ N} {g : N ⟶ M} (hf : θ.hom ≫ f = f ≫ ψ.hom)
    (hg : ψ.hom ≫ g = g ≫ θ.hom) (h : f ≫ g = 𝟙 M) :
    locallyConstantMap F hf Z ≫ locallyConstantMap F hg Z = 𝟙 _ :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext
    fun (x : LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level))) ↦
      LocallyConstant.ext fun P ↦ congr(($h).app _ (x P)))))

theorem locallyConstantMap_comp_eq_zero {P : ℕᵒᵖ ⥤ ModuleCat.{0} O} {ω : Aut P} {f : M ⟶ N}
    {g : N ⟶ P} (hf : θ.hom ≫ f = f ≫ ψ.hom) (hg : ψ.hom ≫ g = g ≫ ω.hom) (h : f ≫ g = 0) :
    locallyConstantMap F hf Z ≫ locallyConstantMap F hg Z = 0 :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext
    fun (x : LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level))) ↦
      LocallyConstant.ext fun P ↦ congr(($h).app _ (x P)))))

theorem locallyConstantMap_comp_eq_sum {ι : Type*} [Fintype ι] {P : ι → ℕᵒᵖ ⥤ ModuleCat.{0} O}
    {ω : ∀ i, Aut (P i)} {f : ∀ i, M ⟶ P i} {g : ∀ i, P i ⟶ N}
    (hf : ∀ i, θ.hom ≫ f i = f i ≫ (ω i).hom) (hg : ∀ i, (ω i).hom ≫ g i = g i ≫ ψ.hom)
    {e : M ⟶ N} (he : ∑ i, f i ≫ g i = e) (h : θ.hom ≫ e = e ≫ ψ.hom) :
    ∑ i, locallyConstantMap F (hf i) Z ≫ locallyConstantMap F (hg i) Z =
      locallyConstantMap F h Z := by
  subst he
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext (LinearMap.ext
    fun (x : LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level))) ↦
      LocallyConstant.ext fun P ↦ ?_)))
  let e : (locallyConstantSheaf F M θ Z ⟶ locallyConstantSheaf F N ψ Z) →+
      N.obj (.op p.unop.level) :=
    .mk' (fun g ↦ (show LocallyConstant (p.unop.locus Z) (N.obj (.op p.unop.level)) from
      g.hom.app p x) P) fun _ _ ↦ rfl
  let e' : (M ⟶ N) →+ N.obj (.op p.unop.level) := .mk' (fun f ↦ f.app _ (x P)) fun _ _ ↦ rfl
  exact (map_sum e _ _).trans (map_sum e' (fun i ↦ f i ≫ g i) _).symm

/-- Direct sums of constant sheaves. -/
theorem nonempty_locallyConstantSheaf_biproduct {r : ℕ} {N : Fin r → ℕᵒᵖ ⥤ ModuleCat.{0} O}
    (ψ : ∀ i, Aut (N i)) {b : Bicone N} (hb : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt) {θ : Aut b.pt}
    (hπ : ∀ i, θ.hom ≫ b.π i = b.π i ≫ (ψ i).hom) (hι : ∀ i, (ψ i).hom ≫ b.ι i = b.ι i ≫ θ.hom) :
    Nonempty (locallyConstantSheaf F b.pt θ Z ≅
      ⨁ fun i ↦ locallyConstantSheaf F (N i) (ψ i) Z) := by
  let B : Bicone fun i ↦ locallyConstantSheaf F (N i) (ψ i) Z :=
    { pt := locallyConstantSheaf F b.pt θ Z
      π i := locallyConstantMap F (hπ i) Z
      ι i := locallyConstantMap F (hι i) Z
      ι_π i j := by
        have h := b.ι_π i j
        split_ifs at h ⊢ with hij
        · subst hij
          exact locallyConstantMap_comp_eq_id Z _ _ h
        · exact locallyConstantMap_comp_eq_zero Z _ _ h }
  have h := locallyConstantMap_comp_eq_sum (F := F) Z hπ hι hb
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal B h)⟩

/-- Isomorphic values give isomorphic sheaves. -/
theorem nonempty_locallyConstantSheaf_iso (e : M ≅ N) (h : θ.hom ≫ e.hom = e.hom ≫ ψ.hom) :
    Nonempty (locallyConstantSheaf F M θ Z ≅ locallyConstantSheaf F N ψ Z) := by
  have h' : ψ.hom ≫ e.inv = e.inv ≫ θ.hom := by
    rw [← cancel_epi e.hom, ← reassoc_of% h, e.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  exact ⟨locallyConstantMap F h Z, locallyConstantMap F h' Z,
    locallyConstantMap_comp_eq_id Z h h' e.hom_inv_id,
    locallyConstantMap_comp_eq_id Z h' h e.inv_hom_id⟩

variable {ℓ : ℕ}

instance : (adicSystem O ℓ).Additive where
  map_add {V W f g} := by
    ext m : 2
    exact MonoidalPreadditive.whiskerLeft_add (X := _) (f := f) (g := g)

/-- The direct sum of automorphisms. -/
def sumAut {r : ℕ} {V : Fin r → ModuleCat.{0} O} (φ : ∀ i, Aut (V i)) : Aut (⨁ V) :=
  biproduct.mapIso φ

theorem nonempty_fibre_biproduct {r : ℕ} {V : Fin r → ModuleCat.{0} O} (φ : ∀ i, Aut (V i)) :
    Nonempty (locallyConstantSheaf F ((adicSystem O ℓ).obj (⨁ V))
        ((adicSystem O ℓ).mapIso (sumAut φ)) Z ≅
      ⨁ fun i ↦ locallyConstantSheaf F ((adicSystem O ℓ).obj (V i))
        ((adicSystem O ℓ).mapIso (φ i)) Z) := by
  refine nonempty_locallyConstantSheaf_biproduct Z (fun i ↦ (adicSystem O ℓ).mapIso (φ i))
    (b := (adicSystem O ℓ).mapBicone (biproduct.bicone V)) ?_ (fun i ↦ ?_) fun i ↦ ?_
  · refine Eq.trans ?_ ((adicSystem O ℓ).map_id (⨁ V))
    rw [← biproduct.total, Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ((adicSystem O ℓ).map_comp _ _).symm
  · exact ((adicSystem O ℓ).map_comp _ _).symm.trans ((congrArg (adicSystem O ℓ).map
      (biproduct.map_π (fun i ↦ (φ i).hom) i)).trans ((adicSystem O ℓ).map_comp _ _))
  · exact ((adicSystem O ℓ).map_comp _ _).symm.trans ((congrArg (adicSystem O ℓ).map
      (biproduct.ι_map (fun i ↦ (φ i).hom) i).symm).trans ((adicSystem O ℓ).map_comp _ _))

/-- The constant sheaf with the fibre `O`. -/
theorem nonempty_fibre_scalarSheaf (u : Oˣ) :
    Nonempty (locallyConstantSheaf F ((adicSystem O ℓ).obj (ModuleCat.of O O))
        ((adicSystem O ℓ).mapIso (scalarAut _ u)) Z ≅
      locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z) := by
  refine nonempty_locallyConstantSheaf_iso Z (Functor.isoWhiskerLeft _
    (MonoidalCategory.rightUnitorNatIso (ModuleCat.{0} O))) ?_
  ext m : 2
  let W := (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
    (Ideal.span {(ℓ : O)}))).obj m
  have h : MonoidalCategory.whiskerLeft W ((u : O) • 𝟙 (ModuleCat.of O O)) ≫
      (MonoidalCategory.rightUnitor W).hom =
        (MonoidalCategory.rightUnitor W).hom ≫ ((u : O) • 𝟙 W) := by
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id]
    exact congrArg _ (Category.id_comp _)
  exact h

end QuotientStack

theorem isogenies_hom {C : Type*} [Category* C] [Preadditive C] (ℓ : ℕ) {X Y : C} (e : X ≅ Y) :
    MorphismProperty.isogenies C ℓ e.hom :=
  ⟨e.inv, 0, by simp only [pow_zero, one_smul, e.hom_inv_id],
    by simp only [pow_zero, one_smul, e.inv_hom_id]⟩

/-- A finite direct sum of isogenies is an isogeny. -/
theorem isogenies_biproduct {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {ℓ r : ℕ} {X Y : Fin r → C} {f : ∀ i, X i ⟶ Y i}
    (hf : ∀ i, MorphismProperty.isogenies C ℓ (f i)) :
    MorphismProperty.isogenies C ℓ (biproduct.map f) := by
  choose g n h₁ h₂ using hf
  have hn (i : Fin r) : ∑ i, n i - n i + n i = ∑ i, n i :=
    Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  refine ⟨biproduct.map fun i ↦ ℓ ^ (∑ i, n i - n i) • g i, ∑ i, n i, ?_, ?_⟩
  · refine biproduct.hom_ext _ _ fun i ↦ ?_
    simp [h₁, smul_smul, ← pow_add, hn]
  · refine biproduct.hom_ext _ _ fun i ↦ ?_
    simp [h₂, smul_smul, ← pow_add, hn]

open DerivedCategory QuotientStack

/-- Additive functors preserve isogenies between direct sums. -/
theorem exists_isogenies_biproduct {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {P Q : DerivedCategory.Plus A → DerivedCategory.Plus A} {ℓ r : ℕ}
    {K : Fin r → DerivedCategory.Plus A} {X : Fin r → A} {Y : A} {j : ℤ}
    (h : ∀ i, ∃ f : (Plus.homologyFunctor A j).obj (P (K i)) ⟶
      (Plus.homologyFunctor A 0).obj (Q ((Plus.singleFunctor A 0).obj (X i))),
        MorphismProperty.isogenies A ℓ f)
    (hP : ∃ (G : DerivedCategory.Plus A ⥤ DerivedCategory.Plus A) (_ : G.CommShift ℤ),
      G.IsTriangulated ∧ ∀ K, G.obj K = P K)
    (hQ : ∃ (G : DerivedCategory.Plus A ⥤ DerivedCategory.Plus A) (_ : G.CommShift ℤ),
      G.IsTriangulated ∧ ∀ K, G.obj K = Q K)
    (e : Nonempty (Y ≅ ⨁ X)) :
    ∃ f : (Plus.homologyFunctor A j).obj (P (⨁ K)) ⟶
      (Plus.homologyFunctor A 0).obj (Q ((Plus.singleFunctor A 0).obj Y)),
        MorphismProperty.isogenies A ℓ f := by
  obtain ⟨G, _, _, hG⟩ := hP
  obtain ⟨H, _, _, hH⟩ := hQ
  obtain rfl : P = G.obj := (funext hG).symm
  obtain rfl : Q = H.obj := (funext hH).symm
  choose f hf using h
  obtain ⟨e⟩ := e
  let H' := Plus.singleFunctor A 0 ⋙ H ⋙ Plus.homologyFunctor A 0
  exact ⟨_, isogenies_comp (isogenies_hom ℓ ((G ⋙ Plus.homologyFunctor A j).mapBiproduct K))
    (isogenies_comp (isogenies_biproduct hf)
      (isogenies_hom ℓ (H'.mapIso e ≪≫ H'.mapBiproduct X).symm))⟩

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {ℓ : ℕ}
  {J : Finset (Fin w.length)} {b : Bool} {j : ℤ} {r : ℕ}
  {K : Fin r → DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)}
  {V : Fin r → ModuleCat.{0} O} {φ : ∀ i, Aut (V i)}

/-- The fibres of a direct sum are the direct sums of the fibres. -/
theorem Charts.HasFibre.biproduct (h : ∀ i, HasFibre ℓ J b (K i) j (φ i)) :
    HasFibre ℓ J b (⨁ K) j (sumAut φ) := by
  have h₁ i := (h i).1
  have h₂ i := (h i).2.1
  let e := (ModuleCat.biproductIsoPi V).symm.toLinearEquiv
  obtain ⟨X, hX⟩ : ∃ X : Fin r → WeilSheaf (braidStack w k) F O, ∀ i, locallyConstantSheaf F
      ((adicSystem O ℓ).obj (V i)) ((adicSystem O ℓ).mapIso (φ i)) ∅ = X i := ⟨_, fun _ ↦ rfl⟩
  have h₃ i := hX i ▸ (h i).2.2
  refine ⟨.equiv e, .of_equiv e, @exists_isogenies_biproduct _ _ _ _ _ _ _ _ _ _ _ _ h₃
    (exists_isTriangulated_stratumPart J b) (exists_isTriangulated_stratumPart J false) ?_⟩
  rw [← funext hX]
  exact nonempty_fibre_biproduct _ φ

end WebsterWilliamson
