import Canon.Models.SingularCohomologyPoint

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite TopPair SingularExcision

namespace SingularCohomology

variable (R : Type u) [CommRing R] {M N : ModuleCat.{u} R}

/-- Composition with `f : M ⟶ N`, from `Hom_R(-, M)` to `Hom_R(-, N)` on chain complexes. -/
def homFunctorMap (f : M ⟶ N) : homFunctor R M ⟶ homFunctor R N :=
  Functor.whiskerLeft (HomologicalComplex.opFunctor _ _)
    (NatTrans.mapHomologicalComplex ((linearYoneda R (ModuleCat.{u} R)).map f) _)

/-- Composition with `f : M ⟶ N`, from `S^*(X, Y; M)` to `S^*(X, Y; N)`, natural in the pair. -/
def cochainMap (f : M ⟶ N) : cochainFunctor R M ⟶ cochainFunctor R N :=
  Functor.whiskerLeft (chainFunctor R).op (homFunctorMap R f)

/-- The map `f_* : Hⁿ(X, Y; M) → Hⁿ(X, Y; N)` induced by `f : M ⟶ N`, natural in the pair; the
identity of the zero group for `n < 0`. -/
def coeffMap (f : M ⟶ N) (n : ℤ) : cohomology R M n ⟶ cohomology R N n :=
  match n with
  | Int.ofNat k => Functor.whiskerRight (cochainMap R f)
      (HomologicalComplex.homologyFunctor _ _ k ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  | Int.negSucc _ => 𝟙 _

/-- The morphism of cohomology sequences of a pair induced by `f : M ⟶ N`. -/
def pairCoseqCoeff (f : M ⟶ N) (P : TopPair.{u}) : pairCoseq R M P ⟶ pairCoseq R N P where
  τ₁ := (homFunctorMap R f).app _
  τ₂ := (homFunctorMap R f).app _
  τ₃ := (homFunctorMap R f).app _
  comm₁₂ := ((homFunctorMap R f).naturality _).symm
  comm₂₃ := ((homFunctorMap R f).naturality _).symm

/-- In degree `k ≥ 0`, `f_*` commutes with the connecting map of a pair. -/
theorem coeffMap_comm_δNat (f : M ⟶ N) (k : ℕ) (P : TopPair.{u}) :
    (δ R M (Int.ofNat k)).app (op P) ≫ (coeffMap R f (Int.ofNat (k + 1))).app (op P) =
      (coeffMap R f (Int.ofNat k)).app (op (incl.obj P.snd)) ≫
        (δ R N (Int.ofNat k)).app (op P) := by
  rw [δ_ofNat_app, δ_ofNat_app]
  change (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map _ ≫
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        (HomologicalComplex.homologyMap ((pairCoseqCoeff R f P).τ₁) (k + 1)) =
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        (HomologicalComplex.homologyMap ((pairCoseqCoeff R f P).τ₃) k) ≫
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (HomologicalComplex.HomologySequence.δ_naturality (pairCoseqCoeff R f P)
    (pairCoseq_shortExact R M P) (pairCoseq_shortExact R N P) k (k + 1) rfl)

/-- `f_*` commutes with the connecting maps: `f_*(δ x) = δ(f_* x)`, in every degree. -/
theorem coeffMap_comm_δ (f : M ⟶ N) (q : ℤ) (P : TopPair.{u}) (x) :
    ((coeffMap R f (q + 1)).app (op P)).hom (((δ R M q).app (op P)).hom x) =
      ((δ R N q).app (op P)).hom (((coeffMap R f q).app (op (incl.obj P.snd))).hom x) := by
  cases q with
  | ofNat k => exact ConcreteCategory.congr_hom (coeffMap_comm_δNat R f k P) x
  | negSucc k =>
    simp [δ_negSucc]
    rfl

/-- The maps `f_*` in the form of the maps of a stable operation of degree `0`:
`H^q(X, Y; M) → Hᵏ(X, Y; N)` for `q + 0 = k`. -/
def coeffφ (f : M ⟶ N) (q k : ℤ) (h : q + 0 = k) (P : TopPair.{u}) :
    (cohomology R M q).obj (op P) → (cohomology R N k).obj (op P) := fun x =>
  (eqToHom (congrArg (fun m => (cohomology R N m).obj (op P)) (by omega : q = k))).hom
    (((coeffMap R f q).app (op P)).hom x)

/-- `coeffφ` at `k = q` is `f_*`. -/
theorem coeffφ_self (f : M ⟶ N) (q : ℤ) (h : q + 0 = q) (P : TopPair.{u}) (x) :
    coeffφ R f q q h P x = ((coeffMap R f q).app (op P)).hom x := by
  simp only [coeffφ, eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]

/-- `f_*` is natural in the pair, in the form of the field `natural` of a stable operation. -/
theorem coeffφ_natural (f : M ⟶ N) (q k : ℤ) (h : q + 0 = k) {P Q : TopPair.{u}} (g : P ⟶ Q)
    (x) : coeffφ R f q k h P (((cohomology R M q).map g.op).hom x) =
      ((cohomology R N k).map g.op).hom (coeffφ R f q k h Q x) := by
  obtain rfl : k = q := by omega
  exact ConcreteCategory.congr_hom ((coeffMap R f _).naturality g.op) x

/-- `f_*` commutes with the connecting maps, in the form of the field `comm_δ` of a stable
operation. -/
theorem coeffφ_comm_δ (f : M ⟶ N) (q k : ℤ) (h : q + 0 = k) (h' : q + 1 + 0 = k + 1)
    (P : TopPair.{u}) (x) :
    coeffφ R f (q + 1) (k + 1) h' P (((δ R M q).app (op P)).hom x) =
      ((δ R N k).app (op P)).hom (coeffφ R f q k h (incl.obj P.snd) x) := by
  obtain rfl : k = q := by omega
  exact coeffMap_comm_δ R f _ P x

/-- `f_*` is additive. -/
theorem coeffφ_add (f : M ⟶ N) (q k : ℤ) (h : q + 0 = k) (P : TopPair.{u}) (x y) :
    coeffφ R f q k h P (x + y) = coeffφ R f q k h P x + coeffφ R f q k h P y := by
  simp only [coeffφ, map_add]

/-- `f_*` sends `0` to `0`. -/
theorem coeffφ_zero (f : M ⟶ N) (q k : ℤ) (h : q + 0 = k) (P : TopPair.{u}) :
    coeffφ R f q k h P 0 = 0 := by
  simp only [coeffφ, map_zero]

/-- `f_*` commutes with multiplication by integers. -/
theorem coeffφ_zsmul (f : M ⟶ N) (q k : ℤ) (h : q + 0 = k) (P : TopPair.{u}) (c : ℤ) (x) :
    coeffφ R f q k h P (c • x) = c • coeffφ R f q k h P x := by
  simp only [coeffφ, map_zsmul]

/-- `H⁰` of a cochain complex vanishing in degree `1`, identified with its degree-`0` term, is
natural. -/
theorem homologyZeroIso_naturality {K L : HomologicalComplex (ModuleCat.{u} R)
    (ComplexShape.down ℕ).symm} (φ : K ⟶ L) (hK : IsZero (K.X 1)) (hL : IsZero (L.X 1)) :
    HomologicalComplex.homologyMap φ 0 ≫ (homologyZeroIso R L hL).hom =
      (homologyZeroIso R K hK).hom ≫ φ.f 0 := by
  rw [← cancel_epi (K.homologyπ 0)]
  simp [homologyZeroIso, HomologicalComplex.homologyπ_naturality_assoc]

/-- The identification `H⁰(pt; M) ≅ Hom_R(S_0(pt; R), M)` behind `coeffEquiv`. -/
abbrev ptIso (M : ModuleCat.{u} R) :=
  (homologyIsoOfHomotopyEquiv R M (ptHomotopyEquiv R) 0).symm ≪≫
    homologyZeroIso R _ (isZero_homFunctor_single₀_X R M (ptChains R) 0)

/-- `f_*` on `H⁰(pt)` is composition with `f` on `Hom_R(S_0(pt; R), -)`. -/
theorem homologyMap_ptIso (f : M ⟶ N) :
    HomologicalComplex.homologyMap ((homFunctorMap R f).app
        (op ((chainFunctor R).obj (incl.obj pt)))) 0 ≫
        (ptIso R N).hom =
      (ptIso R M).hom ≫
        ((homFunctorMap R f).app (op ((ChainComplex.single₀ (ModuleCat.{u} R)).obj
          (ptChains R)))).f 0 := by
  have h1 := congrArg (fun φ => HomologicalComplex.homologyMap φ 0)
    ((homFunctorMap R f).naturality (ptHomotopyEquiv R).inv.op)
  simp only [HomologicalComplex.homologyMap_comp] at h1
  simp only [ptIso, Iso.trans_hom, Iso.symm_hom, homologyIsoOfHomotopyEquiv, Category.assoc]
  rw [← homologyZeroIso_naturality R _ _ (isZero_homFunctor_single₀_X R N (ptChains R) 0),
    ← Category.assoc, ← h1, Category.assoc]

/-- Under `coeffEquiv`, `f_* : H⁰(pt; M) → H⁰(pt; N)` is `f`. -/
theorem coeffEquiv_coeffMap (f : M ⟶ N) (x : (incl.op ⋙ cohomology R M 0).obj (op pt)) :
    coeffEquiv R N (((coeffMap R f 0).app (op (incl.obj pt))).hom x) =
      f.hom (coeffEquiv R M x) :=
  congrArg (fun g => (Sigma.ι (fun _ : pt.{u} => ModuleCat.of R R) PUnit.unit ≫ g).hom 1)
    (ConcreteCategory.congr_hom (homologyMap_ptIso R f) x)

/-- Under `coeffEquiv`, `coeffφ` on `H⁰(pt)` is `f`. -/
theorem coeffEquiv_coeffφ (f : M ⟶ N) (h : (0 : ℤ) + 0 = 0)
    (x : (incl.op ⋙ cohomology R M 0).obj (op pt)) :
    coeffEquiv R N (coeffφ R f 0 0 h (incl.obj pt) x) = f.hom (coeffEquiv R M x) := by
  rw [coeffφ_self]
  exact coeffEquiv_coeffMap R f x

end SingularCohomology
