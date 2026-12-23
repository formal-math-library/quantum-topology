import Canon.Models.SingularCup
import Canon.Models.SingularCohomologyPoint


universe u

noncomputable section

open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial SingularExcision
  SingularCohomology

namespace SingularCup

variable (R : Type u) [CommRing R]

local notation "𝐇" => SingularCohomology.cohomology R (ModuleCat.of R R)


def pairIso (P : TopPair.{u}) : P ≅ TopPair.ofSubset (Set.range P.map) where
  hom := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨P.isEmbedding_map.toHomeomorph,
    P.isEmbedding_map.toHomeomorph.continuous⟩) (by ext; rfl)
  inv := TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨P.isEmbedding_map.toHomeomorph.symm,
    P.isEmbedding_map.toHomeomorph.symm.continuous⟩) (by
      ext x
      exact congrArg Subtype.val (P.isEmbedding_map.toHomeomorph.apply_symm_apply x))
  hom_inv_id := MorphismProperty.Comma.Hom.ext' (Comma.hom_ext _ _
    (by ext y; exact P.isEmbedding_map.toHomeomorph.symm_apply_apply y) rfl)
  inv_hom_id := MorphismProperty.Comma.Hom.ext' (Comma.hom_ext _ _
    (by ext y; exact P.isEmbedding_map.toHomeomorph.apply_symm_apply y)
    rfl)

def pairEquiv (P : TopPair.{u}) (k : ℕ) :
    (𝐇 (Int.ofNat k)).obj (op P) ≃+ relativeSingularCohomology R R P.fst {Set.range P.map} k :=
  ((𝐇 (Int.ofNat k)).mapIso (pairIso P).op).symm.addCommGroupIsoToAddEquiv.trans
    (agreeCohomology R R P.fst (Set.range P.map) k)

def absSet (X : TopCat.{u}) : Set X := Set.range (incl.obj X).map

def absEquiv (X : TopCat.{u}) (k : ℕ) :
    (incl.op ⋙ 𝐇 (Int.ofNat k)).obj (op X) ≃+ relativeSingularCohomology R R X {absSet X} k :=
  pairEquiv R (incl.obj X) k

theorem mapsTo_range {P Q : TopPair.{u}} (f : P ⟶ Q) :
    Set.MapsTo (Hom.fst f) (Set.range P.map) (Set.range Q.map) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨Hom.snd f y, Hom.w_apply f y⟩

theorem pairEquiv_apply (P : TopPair.{u}) (k : ℕ) (y : (𝐇 (Int.ofNat k)).obj (op P)) :
    pairEquiv R P k y = agree R R P.fst (Set.range P.map) k
      (((𝐇 (Int.ofNat k)).map (pairIso P).inv.op).hom y) := rfl

theorem pairIso_inv_comp {P Q : TopPair.{u}} (f : P ⟶ Q) :
    (pairIso P).inv ≫ f = pairMap (Hom.fst f) (mapsTo_range f) ≫ (pairIso Q).inv := by
  apply MorphismProperty.Comma.Hom.ext'
  apply Comma.hom_ext
  · ext y
    apply Q.isEmbedding_map.injective
    have h1 := Hom.w_apply f (P.isEmbedding_map.toHomeomorph.symm y)
    have h2 := congrArg Subtype.val (P.isEmbedding_map.toHomeomorph.apply_symm_apply y)
    have h3 := congrArg Subtype.val (Q.isEmbedding_map.toHomeomorph.apply_symm_apply
      ⟨Hom.fst f y.1, mapsTo_range f y.2⟩)
    exact h1.trans ((congrArg (Hom.fst f) h2).trans h3.symm)
  · rfl

theorem pairEquiv_natural (P Q : TopPair.{u}) (f : P ⟶ Q) (k : ℕ)
    (x : (𝐇 (Int.ofNat k)).obj (op Q)) :
    pairEquiv R P k (((𝐇 (Int.ofNat k)).map f.op).hom x) =
      relativeSingularCohomologyMap R R (Hom.fst f) (mapsTo_range f) k (pairEquiv R Q k x) := by
  rw [pairEquiv_apply, pairEquiv_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← op_comp, pairIso_inv_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact agree_naturality R R (Hom.fst f) (mapsTo_range f) k _

theorem absSet_eq_empty (X : TopCat.{u}) : absSet X = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨y, _⟩
  exact y.elim

theorem one_mem_cocycles (X : TopCat.{u}) :
    (fun _ => (1 : R)) ∈ relativeSingularCocycles R R X {absSet X} 0 := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · simp only [relativeSingularCochains, Submodule.mem_iInf]
    rintro σ ⟨A, hA, hσ⟩
    rw [Set.mem_singleton_iff] at hA
    subst hA
    rw [absSet_eq_empty, Set.subset_empty_iff] at hσ
    exact absurd hσ (Set.range_nonempty _).ne_empty
  · simp only [singularCocycles, LinearMap.mem_ker]
    funext σ
    simp [singularCochainCoboundary, Fin.sum_univ_two]

def oneCocycle (X : TopCat.{u}) : relativeSingularCocycles R R X {absSet X} 0 :=
  ⟨fun _ => 1, one_mem_cocycles R X⟩


def castDeg (P : TopPair.{u}) {n n' : ℤ} (h : n = n') : (𝐇 n).obj (op P) →+ (𝐇 n').obj (op P) :=
  (eqToHom (congrArg (fun n => (𝐇 n).obj (op P)) h)).hom

def relCupNat (P : TopPair.{u}) (a b : ℕ) :
    (incl.op ⋙ 𝐇 (Int.ofNat a)).obj (op P.fst) →+ (𝐇 (Int.ofNat b)).obj (op P) →+
      (𝐇 (Int.ofNat (a + b))).obj (op P) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (pairEquiv R P (a + b)).symm
      (cupRel R P.fst (absSet P.fst) (Set.range P.map) a b
        (absEquiv R P.fst a x) (pairEquiv R P b y)))
      fun y y' => by simp only [map_add])
    fun x x' => by
      ext y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      erw [map_add (absEquiv R P.fst a) x x', LinearMap.map_add₂, map_add]

def relCupZ (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m) :
    (incl.op ⋙ 𝐇 k).obj (op P.fst) →+ (𝐇 n).obj (op P) →+ (𝐇 m).obj (op P) :=
  match k, n, h with
  | Int.ofNat a, Int.ofNat b, h =>
      (relCupNat R P a b).compr₂ (castDeg R P (h : Int.ofNat (a + b) = m))
  | Int.ofNat _, Int.negSucc _, _ => 0
  | Int.negSucc _, _, _ => 0

def mulZ (X : TopCat.{u}) {n m k : ℤ} (h : n + m = k) :
    (incl.op ⋙ 𝐇 n).obj (op X) →+ (incl.op ⋙ 𝐇 m).obj (op X) →+ (incl.op ⋙ 𝐇 k).obj (op X) :=
  relCupZ R (incl.obj X) h

def toPt (X : TopCat.{u}) : X ⟶ TopCat.of PUnit.{u + 1} :=
  TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

def oneZ (X : TopCat.{u}) : (incl.op ⋙ 𝐇 0).obj (op X) :=
  ((incl.op ⋙ 𝐇 0).map (toPt X).op).hom ((coeffEquiv R (ModuleCat.of R R)).symm (1 : R))

theorem map_oneZ {X Y : TopCat.{u}} (f : X ⟶ Y) :
    ((incl.op ⋙ 𝐇 0).map f.op).hom (oneZ R Y) = oneZ R X := by
  rw [oneZ, oneZ, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem coeffEquiv_oneZ :
    coeffEquiv R (ModuleCat.of R R) (oneZ R (TopCat.of PUnit.{u + 1})) = (1 : R) := by
  have e : toPt (TopCat.of PUnit.{u + 1}) = 𝟙 _ := rfl
  rw [oneZ, e, op_id, CategoryTheory.Functor.map_id]
  exact (coeffEquiv R (ModuleCat.of R R)).apply_symm_apply (1 : R)

theorem oneZ_pt_ne_zero [Nontrivial R] : oneZ R (TopCat.of PUnit.{u + 1}) ≠ 0 := fun h =>
  one_ne_zero ((coeffEquiv_oneZ R).symm.trans
    ((congrArg (coeffEquiv R (ModuleCat.of R R)) h).trans (map_zero _)))

theorem zsmul_oneZ_pt_ne (c : ℤ) (hc : c ≠ 1) :
    c • oneZ ℤ (TopCat.of PUnit.{1}) ≠ oneZ ℤ (TopCat.of PUnit.{1}) := fun h => hc <| by
  have e := congrArg (coeffEquiv ℤ (ModuleCat.of ℤ ℤ)) h
  rwa [map_zsmul, coeffEquiv_oneZ, smul_eq_mul, mul_one] at e

theorem map_fst_j (P : TopPair.{u}) {k : ℤ} (x : (incl.op ⋙ 𝐇 k).obj (op P.fst)) :
    ((incl.op ⋙ 𝐇 k).map (Hom.fst (j P)).op).hom x = x := by
  have e : (incl.op ⋙ 𝐇 k).map (Hom.fst (j P)).op = 𝟙 _ := (incl.op ⋙ 𝐇 k).map_id (op P.fst)
  rw [e]
  rfl


theorem map_relCupZ (P Q : TopPair.{u}) (f : P ⟶ Q) {k n m : ℤ} (h : k + n = m)
    (x : (incl.op ⋙ 𝐇 k).obj (op Q.fst)) (y : (𝐇 n).obj (op Q)) :
    ((𝐇 m).map f.op).hom (relCupZ R Q h x y) =
      relCupZ R P h (((incl.op ⋙ 𝐇 k).map (Hom.fst f).op).hom x) (((𝐇 n).map f.op).hom y) := by
  rcases k with a | a <;> rcases n with b | b
  · subst h
    apply (pairEquiv R P (a + b)).injective
    change pairEquiv R P (a + b) (((𝐇 _).map f.op).hom ((castDeg R Q rfl)
        ((pairEquiv R Q (a + b)).symm _))) =
      pairEquiv R P (a + b) ((castDeg R P rfl) ((pairEquiv R P (a + b)).symm _))
    simp only [castDeg, eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]
    rw [pairEquiv_natural, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      cupRel_natural R (Hom.fst f) (B := absSet P.fst) (B' := absSet Q.fst)
        (mapsTo_range (incl.map (Hom.fst f))) (mapsTo_range f)]
    congr 1
    · exact congrArg _ (pairEquiv_natural R _ _ (incl.map (Hom.fst f)) a x).symm
    · exact (pairEquiv_natural R _ _ f b y).symm
  all_goals
    simp only [relCupZ, AddMonoidHom.zero_apply, map_zero]

theorem relCupZ_restrict (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m)
    (x : (incl.op ⋙ 𝐇 k).obj (op P.fst)) (y : (𝐇 n).obj (op P)) :
    ((𝐇 m).map (j P).op).hom (relCupZ R P h x y) =
      mulZ R P.fst h x (((𝐇 n).map (j P).op).hom y) := by
  have e := map_relCupZ R _ _ (j P) h x y
  rw [map_fst_j] at e
  exact e


namespace UnitClass

theorem core (σ : (TopCat.toSSet.obj pt.{u}) _⦋0⦌) :
    gen R pt (Set.range (incl.obj pt.{u}).map) 0 σ ≫
      ((chainFunctor R).map (pairIso (incl.obj pt)).inv).f 0 ≫ (ptHomotopyEquiv R).hom.f 0 =
      (Limits.Sigma.ι (fun _ : pt.{u} => ModuleCat.of R R) PUnit.unit :
        ModuleCat.of R R ⟶ ptChains R) := by
  have h1 : relπ R (TopPair.ofSubset (Set.range (incl.obj pt.{u}).map)) ≫
      (chainFunctor R).map (pairIso (incl.obj pt)).inv = relπ R (incl.obj pt) := by
    rw [relπ_map]
    exact (congrArg (· ≫ relπ R (incl.obj pt))
      ((TopCat.singularChainComplex R).map_id _)).trans (Category.id_comp _)
  refine Eq.trans ?_ ((congrArg (fun φ => (TopCat.toSSet.obj pt).ιChainComplex σ ≫
    HomologicalComplex.Hom.f φ 0 ≫ (ptHomotopyEquiv R).hom.f 0) h1).trans ?_)
  · rfl
  simp only [ptHomotopyEquiv, HomotopyEquiv.trans_hom, HomotopyEquiv.ofIso, Iso.trans_hom,
    Iso.symm_hom, HomologicalComplex.comp_f, ChainComplex.alternatingConstHomotopyEquiv,
    singularChainComplexFunctorIsoOfTotallyDisconnectedSpace, Category.assoc]
  have hcancel : ∀ {Z : ModuleCat.{u} R} (x : ((TopCat.singularChainComplex R).obj pt).X 0 ⟶ Z),
      (relπ R (incl.obj pt)).f 0 ≫ (absIso R pt).inv.f 0 ≫ x = x := fun x => by
    rw [← Category.assoc, ← HomologicalComplex.comp_f]
    erw [(absIso R pt).hom_inv_id]
    rw [HomologicalComplex.id_f]
    exact Category.id_comp x
  erw [hcancel]
  change (TopCat.toSSet.obj pt).ιChainComplex σ ≫ (Limits.sigmaConst.obj (ModuleCat.of R R)).map
      (pt.toSSetIsoConst.hom.app (op ⦋0⦌)) ≫ (AlternatingFaceMapComplex.ε.app
        (SimplicialObject.Augmented.const.obj (ptChains R))).f 0 = _
  rw [AlternatingFaceMapComplex.ε_app_f_zero]
  change _ ≫ _ ≫ 𝟙 _ = _
  simp only [SSet.ιChainComplex, Limits.sigmaConst]
  erw [Category.comp_id, Limits.Sigma.ι_comp_map', Category.id_comp]
  rfl

theorem pt_case :
    pairEquiv R (incl.obj pt) 0 ((coeffEquiv R (ModuleCat.of R R)).symm 1) =
      Submodule.Quotient.mk (oneCocycle R pt) := by
  set y := (coeffEquiv R (ModuleCat.of R R)).symm 1 with hy
  have hy1 : coeffEquiv R (ModuleCat.of R R) y = 1 := by rw [hy, AddEquiv.apply_symm_apply]
  set K := (homFunctor R (ModuleCat.of R R)).obj
    (op ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ptChains R)))
  set E := homologyIsoOfHomotopyEquiv R (ModuleCat.of R R) (ptHomotopyEquiv R) 0
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 0)).1 inferInstance (E.inv.hom y)
  have hyc : y = E.hom.hom ((K.homologyπ 0).hom c) := by
    rw [hc]
    change y = (E.inv ≫ E.hom).hom y
    rw [Iso.inv_hom_id]
    rfl
  rw [pairEquiv_apply]
  clear_value y
  subst hyc
  have hc1 : ((Limits.Sigma.ι (fun _ : pt.{u} => ModuleCat.of R R) PUnit.unit :
      ModuleCat.of R R ⟶ ptChains R) ≫ (K.iCycles 0).hom c).hom 1 = 1 := by
    refine Eq.trans ?_ hy1
    change _ = homPtChainsEquiv R (ModuleCat.of R R) ((homologyZeroIso R K
      (isZero_homFunctor_single₀_X R (ModuleCat.of R R) (ptChains R) 0)).hom.hom
        (E.inv.hom (E.hom.hom ((K.homologyπ 0).hom c))))
    have hz : K.homologyπ 0 ≫ (homologyZeroIso R K
        (isZero_homFunctor_single₀_X R (ModuleCat.of R R) (ptChains R) 0)).hom = K.iCycles 0 := by
      simp [homologyZeroIso]
    rw [comp_eq_apply E.hom_inv_id, ModuleCat.id_apply, comp_eq_apply hz]
    rfl
  change agree R R pt (absSet pt) 0 ((HomologicalComplex.homologyMap
    ((cochainFunctor R (ModuleCat.of R R)).map (pairIso (incl.obj pt)).inv.op) 0).hom
      ((HomologicalComplex.homologyMap ((homFunctor R (ModuleCat.of R R)).map
        (ptHomotopyEquiv R).hom.op) 0).hom ((K.homologyπ 0).hom c))) = _
  rw [square_apply (HomologicalComplex.homologyπ_naturality _ 0) c]
  erw [square_apply (HomologicalComplex.homologyπ_naturality
    ((cochainFunctor R (ModuleCat.of R R)).map (pairIso (incl.obj pt)).inv.op) 0)]
  erw [agree_homologyπ]
  erw [cyclesToRel_apply]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  change ev R R pt (absSet pt) 0 (((relComplex R R pt (absSet pt)).iCycles 0).hom
    ((HomologicalComplex.cyclesMap ((cochainFunctor R (ModuleCat.of R R)).map
      (pairIso (incl.obj pt)).inv.op) 0).hom ((HomologicalComplex.cyclesMap
        ((homFunctor R (ModuleCat.of R R)).map (ptHomotopyEquiv R).hom.op) 0).hom c))) σ = 1
  erw [square_apply (HomologicalComplex.cyclesMap_i _ 0),
    square_apply (HomologicalComplex.cyclesMap_i _ 0)]
  change (gen R pt (absSet pt) 0 σ ≫ ((chainFunctor R).map (pairIso (incl.obj pt)).inv).f 0 ≫
    (ptHomotopyEquiv R).hom.f 0 ≫ (K.iCycles 0).hom c).hom 1 = 1
  have e := congrArg (fun g => (g ≫ (K.iCycles 0).hom c).hom 1) (core R σ)
  exact e.trans hc1

end UnitClass

theorem absEquiv_oneZ (X : TopCat.{u}) :
    absEquiv R X 0 (oneZ R X) = Submodule.Quotient.mk (oneCocycle R X) := by
  have e := pairEquiv_natural R (incl.obj X) (incl.obj pt) (incl.map (toPt X)) 0
    ((coeffEquiv R (ModuleCat.of R R)).symm 1)
  refine e.trans ?_
  rw [UnitClass.pt_case R]
  exact congrArg Submodule.Quotient.mk (Subtype.ext rfl)

theorem castDeg_symm_mk (P : TopPair.{u}) {m b : ℕ} (e : m = b)
    (hh : Int.ofNat m = Int.ofNat b)
    (z : relativeSingularCocycles R R P.fst {Set.range P.map} m)
    (w : relativeSingularCocycles R R P.fst {Set.range P.map} b)
    (f : ⦋b⦌ ⟶ ⦋m⦌) (hf : ∀ i, ((f.toOrderHom i : Fin (m + 1)) : ℕ) = i)
    (hz : ∀ σ, (z : (TopCat.toSSet.obj P.fst) _⦋m⦌ → R) σ =
      (w : (TopCat.toSSet.obj P.fst) _⦋b⦌ → R) ((TopCat.toSSet.obj P.fst).map f.op σ)) :
    castDeg R P hh ((pairEquiv R P m).symm (Submodule.Quotient.mk z)) =
      (pairEquiv R P b).symm (Submodule.Quotient.mk w) := by
  subst e
  have hf' : f = 𝟙 _ := by
    ext i
    exact hf i
  subst hf'
  have hzw : z = w := Subtype.ext (funext fun σ => by
    rw [hz]
    simp)
  subst hzw
  simp [castDeg]

theorem one_relCupZ (P : TopPair.{u}) {n : ℤ} (h : 0 + n = n) (y : (𝐇 n).obj (op P)) :
    relCupZ R P h (oneZ R P.fst) y = y := by
  rcases n with b | b
  · obtain ⟨c, rfl⟩ := (pairEquiv R P b).symm.surjective y
    induction c using Submodule.Quotient.induction_on with | _ w => ?_
    change castDeg R P h ((pairEquiv R P (0 + b)).symm
      (cupRel R P.fst (absSet P.fst) (Set.range P.map) 0 b (absEquiv R P.fst 0 (oneZ R P.fst))
        (pairEquiv R P b ((pairEquiv R P b).symm (Submodule.Quotient.mk w))))) = _
    rw [absEquiv_oneZ R P.fst, AddEquiv.apply_symm_apply, cupRel_mk]
    exact castDeg_symm_mk R P (Nat.zero_add b) h _ w
      (SimplexCategory.subinterval 0 b le_rfl) (fun i => by simp [SimplexCategory.subinterval])
      (fun σ => one_mul _)
  · exact (subsingleton_cohomology_of_neg R _ (Int.negSucc_lt_zero b) _).elim _ _

theorem cupRel_oneCocycle (X : TopCat.{u}) (p : ℕ)
    (x : relativeSingularCohomology R R X {absSet X} p) :
    cupRel R X (absSet X) (absSet X) p 0 x (Submodule.Quotient.mk (oneCocycle R X)) = x := by
  induction x using Submodule.Quotient.induction_on with | _ z => ?_
  rw [cupRel_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (cup_one R X p z.1))

theorem mulZ_one (X : TopCat.{u}) {n : ℤ} (h : n + 0 = n) (x : (incl.op ⋙ 𝐇 n).obj (op X)) :
    mulZ R X h x (oneZ R X) = x := by
  rcases n with a | a
  · change (pairEquiv R (incl.obj X) a).symm
      (cupRel R X (absSet X) (absSet X) a 0 (absEquiv R X a x) (absEquiv R X 0 (oneZ R X))) = x
    rw [absEquiv_oneZ R X, cupRel_oneCocycle R X]
    exact (pairEquiv R (incl.obj X) a).symm_apply_apply x
  · have := subsingleton_cohomology_of_neg R (ModuleCat.of R R) (Int.negSucc_lt_zero a)
      (op (incl.obj X))
    exact @Subsingleton.elim _ this _ _


theorem castDeg_symm (P : TopPair.{u}) {n n' : ℕ} (e : n = n')
    (t : relativeSingularCohomology R R P.fst {Set.range P.map} n)
    (t' : relativeSingularCohomology R R P.fst {Set.range P.map} n') (h : HEq t t')
    (h' : Int.ofNat n = Int.ofNat n') :
    castDeg R P h' ((pairEquiv R P n).symm t) = (pairEquiv R P n').symm t' := by
  subst e
  cases h
  simp only [castDeg, eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]

theorem castDeg_self (P : TopPair.{u}) {n : ℤ} (h : n = n) (x : (𝐇 n).obj (op P)) :
    castDeg R P h x = x := by
  simp only [castDeg, eqToHom_refl, AddCommGrpCat.hom_id, AddMonoidHom.id_apply]

theorem pairEquiv_relCupZ (Q : TopPair.{u}) (p q : ℕ)
    (h : Int.ofNat p + Int.ofNat q = Int.ofNat (p + q))
    (x : (incl.op ⋙ 𝐇 (Int.ofNat p)).obj (op Q.fst)) (y : (𝐇 (Int.ofNat q)).obj (op Q)) :
    pairEquiv R Q (p + q) (relCupZ R Q h x y) = cupRel R Q.fst (absSet Q.fst) (Set.range Q.map)
      p q (absEquiv R Q.fst p x) (pairEquiv R Q q y) := by
  change pairEquiv R Q (p + q) (castDeg R Q h ((pairEquiv R Q (p + q)).symm _)) = _
  rw [castDeg_self, AddEquiv.apply_symm_apply]

theorem relCupZ_assoc (P : TopPair.{u}) {k l n kl ln m : ℤ} (h₁ : k + l = kl)
    (h₂ : kl + n = m) (h₃ : l + n = ln) (h₄ : k + ln = m) (x : (incl.op ⋙ 𝐇 k).obj (op P.fst))
    (y : (incl.op ⋙ 𝐇 l).obj (op P.fst)) (z : (𝐇 n).obj (op P)) :
    relCupZ R P h₂ (mulZ R P.fst h₁ x y) z = relCupZ R P h₄ x (relCupZ R P h₃ y z) := by
  cases k with
  | negSucc a =>
    have : Subsingleton ((incl.op ⋙ 𝐇 (Int.negSucc a)).obj (op P.fst)) :=
      subsingleton_cohomology_of_neg R (ModuleCat.of R R) (Int.negSucc_lt_zero a)
        (op (incl.obj P.fst))
    rw [Subsingleton.elim x 0]
    simp only [map_zero, AddMonoidHom.zero_apply]
  | ofNat a =>
  cases l with
  | negSucc b =>
    have : Subsingleton ((incl.op ⋙ 𝐇 (Int.negSucc b)).obj (op P.fst)) :=
      subsingleton_cohomology_of_neg R (ModuleCat.of R R) (Int.negSucc_lt_zero b)
        (op (incl.obj P.fst))
    rw [Subsingleton.elim y 0]
    simp only [map_zero, AddMonoidHom.zero_apply]
  | ofNat b =>
  cases n with
  | negSucc c =>
    have := subsingleton_cohomology_of_neg R (ModuleCat.of R R) (Int.negSucc_lt_zero c) (op P)
    rw [Subsingleton.elim z 0]
    simp only [map_zero]
  | ofNat c =>
  obtain rfl : kl = Int.ofNat (a + b) := h₁.symm
  obtain rfl : ln = Int.ofNat (b + c) := h₃.symm
  obtain rfl : m = Int.ofNat (a + b + c) := h₂.symm
  simp only [relCupZ, mulZ, AddMonoidHom.compr₂_apply, relCupNat, AddMonoidHom.mk'_apply]
  erw [AddMonoidHom.compr₂_apply]
  rw [castDeg_self]
  erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  symm
  apply castDeg_symm R P (Nat.add_assoc a b c).symm
  exact cupRel_assoc R _ _ _ _ _ _ _ _ _

end SingularCup
