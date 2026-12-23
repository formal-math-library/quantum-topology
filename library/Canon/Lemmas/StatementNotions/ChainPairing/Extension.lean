/-
Changing a chain map out of a tensor product by a homotopy.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Contractible

/-!
# Pairings with prescribed values on a subcomplex

Let the first factor of a tensor product have a subcomplex that is a summand in every degree.  Then
a chain map out of the tensor product can be changed by a homotopy so that its restriction to the
subcomplex is any given map homotopic to the old one.

## Main results

* `StatementNotions.ChainPairing.exists_homotopy_whiskerRight_eq`: the general case.
* `StatementNotions.ChainPairing.exists_homotopy_chainComplexMap_eq`: chains of a simplicial subset.
-/

open CategoryTheory Function Limits MonoidalCategory Opposite Set Simplicial
open ChainFactorization

universe u

noncomputable section

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R] {A A' B Y Z : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The maps of a tensor product that linear maps of its first factor give. -/
def mapLeft (r : ∀ p, A.X p ⟶ A'.X p) (n : ℕ) : (A ⊗ Y).X n ⟶ (A' ⊗ Y).X n :=
  HomologicalComplex.mapBifunctorDesc fun p q (h : p + q = n) =>
    r p ▷ Y.X q ≫ HomologicalComplex.ιTensorObj A' Y p q n h

theorem ι_mapLeft (r : ∀ p, A.X p ⟶ A'.X p) {p q n : ℕ} (h : p + q = n) :
    HomologicalComplex.ιTensorObj A Y p q n h ≫ mapLeft r n =
      r p ▷ Y.X q ≫ HomologicalComplex.ιTensorObj A' Y p q n h :=
  HomologicalComplex.ι_mapBifunctorDesc (K₁ := A) (K₂ := Y) (F := curriedTensor (ModuleCat.{u} R))
    (c := ComplexShape.down ℕ) (A := (A' ⊗ Y).X n) (fun p q (h : p + q = n) =>
      r p ▷ Y.X q ≫ HomologicalComplex.ιTensorObj A' Y p q n h) _ _ h

theorem whiskerRight_f_mapLeft (g : B ⟶ A) (r : ∀ p, A.X p ⟶ A'.X p) (n : ℕ) :
    (g ▷ Y).f n ≫ mapLeft r n = mapLeft (fun p => g.f p ≫ r p) n := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have e : HomologicalComplex.ιTensorObj B Y p q n h ≫ (g ▷ Y).f n =
      g.f p ▷ Y.X q ≫ HomologicalComplex.ιTensorObj A Y p q n h := by
    refine (HomologicalComplex.ι_mapBifunctorMap g (𝟙 Y)
      (curriedTensor (ModuleCat.{u} R)) (.down ℕ) p q n h).trans ?_
    simp
  refine Eq.trans ?_ (ι_mapLeft (Y := Y) (fun p => g.f p ≫ r p) h).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapLeft r n) e).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ι_mapLeft r h)).trans ?_)
  rw [comp_whiskerRight, Category.assoc]

theorem mapLeft_id (n : ℕ) : mapLeft (A := A) (Y := Y) (fun _ => 𝟙 _) n = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  refine (ι_mapLeft (Y := Y) (fun p => 𝟙 (A.X p)) h).trans ?_
  rw [id_whiskerRight, Category.id_comp]
  exact (Category.comp_id _).symm

theorem mapLeft_zero (n : ℕ) : mapLeft (A := A) (A' := A') (Y := Y) (fun _ => 0) n = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  refine (ι_mapLeft (Y := Y) (fun p => (0 : A.X p ⟶ A'.X p)) h).trans ?_
  rw [comp_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp]

/-- Let `ι` have a retraction `r` in every degree.  Then a pairing can be changed by a homotopy so
that its restriction along `ι` is any given map homotopic to the old one; this does not change it
on the images of maps on which `r` vanishes. -/
theorem exists_homotopy_whiskerRight_eq {ι : A' ⟶ A} {r : ∀ p, A.X p ⟶ A'.X p}
    (hr : ∀ p, ι.f p ≫ r p = 𝟙 _) (a : A ⊗ Y ⟶ Z) {f : A' ⊗ Y ⟶ Z}
    (h : Homotopy f (ι ▷ Y ≫ a)) : ∃ e : A ⊗ Y ⟶ Z, Nonempty (Homotopy e a) ∧ ι ▷ Y ≫ e = f ∧
      ∀ {B : ChainComplex (ModuleCat.{u} R) ℕ} (g : B ⟶ A), (∀ p, g.f p ≫ r p = 0) →
        g ▷ Y ≫ e = g ▷ Y ≫ a := by
  let N : A ⊗ Y ⟶ Z := Homotopy.nullHomotopicMap' fun n m _ => mapLeft r n ≫ h.hom n m
  have hN {B : ChainComplex (ModuleCat.{u} R) ℕ} (g : B ⟶ A) (s : ∀ p, B.X p ⟶ A'.X p)
      (hs : ∀ p, g.f p ≫ r p = s p) :
      g ▷ Y ≫ N = Homotopy.nullHomotopicMap' fun n m _ => mapLeft s n ≫ h.hom n m := by
    refine (Homotopy.comp_nullHomotopicMap' _ _).trans ?_
    congr 1
    funext n m _
    rw [← Category.assoc, whiskerRight_f_mapLeft, funext hs]
  refine ⟨a + N, ⟨((Homotopy.refl a).add (Homotopy.nullHomotopy' _)).trans
    (Homotopy.ofEq (add_zero a))⟩, ?_, fun {B} g hg => ?_⟩
  · rw [Preadditive.comp_add, hN ι _ hr]
    ext i : 1
    rw [HomologicalComplex.add_f_apply, h.comm i, add_comm]
    refine congrArg (· + _) ?_
    simp only [mapLeft_id, Category.id_comp]
    refine congrArg (fun h => dNext i h + prevD i h) (funext₂ fun i j => ?_)
    split_ifs with hij
    · rfl
    · exact (h.zero i j hij).symm
  · rw [Preadditive.comp_add, hN g _ hg]
    simp only [mapLeft_zero, zero_comp]
    refine add_eq_left.2 (HomologicalComplex.hom_ext _ _ fun i => ?_)
    have h0 : dNext i (0 : ∀ i j, (B ⊗ Y).X i ⟶ Z.X j) + prevD i 0 = 0 := by
      rw [map_zero, map_zero, add_zero]
    exact (congrArg (fun h => dNext i h + prevD i h) (funext₂ fun i j => ite_self 0)).trans h0

section Simplices

variable (R) {K L : SSet.{u}}

open scoped Classical in
/-- The linear map of chains that takes a simplex in the image of `i` back to a preimage, and every
other simplex to zero. -/
def retraction (i : K ⟶ L) (n : ℕ) : (L.chainComplex (ModuleCat.of R R)).X n ⟶
    (K.chainComplex (ModuleCat.of R R)).X n :=
  ModuleCat.ofHom (chainLift R fun σ : L _⦋n⦌ =>
    if h : ∃ τ : K _⦋n⦌, i.app _ τ = σ then simplexChain R h.choose else 0)

theorem retraction_app {i : K ⟶ L} (hi : ∀ n, Injective (i.app n)) {n : ℕ} (τ : K _⦋n⦌) :
    (retraction R i n).hom (simplexChain R (i.app (op ⦋n⦌) τ)) = simplexChain R τ := by
  classical
  have h : ∃ τ' : K _⦋n⦌, i.app (op ⦋n⦌) τ' = i.app _ τ := ⟨τ, rfl⟩
  refine (chainLift_simplexChain R (fun σ : L _⦋n⦌ =>
    if h : ∃ τ : K _⦋n⦌, i.app _ τ = σ then simplexChain R h.choose else 0) _).trans ?_
  exact (dif_pos h).trans (congrArg (simplexChain R) (hi _ h.choose_spec))

theorem retraction_of_notMem {i : K ⟶ L} {n : ℕ} {σ : L _⦋n⦌} (hσ : σ ∉ range (i.app (op ⦋n⦌))) :
    (retraction R i n).hom (simplexChain R σ) = 0 := by
  classical
  exact (chainLift_simplexChain R (fun σ : L _⦋n⦌ =>
    if h : ∃ τ : K _⦋n⦌, i.app _ τ = σ then simplexChain R h.choose else 0) _).trans (dif_neg hσ)

variable {R} in
/-- A chain map out of the tensor product with the chains of a simplicial set `L` can be changed by
a homotopy so that its restriction to the chains of a simplicial subset `K` is any given map
homotopic to the old one.  This does not change it on the vertices outside `K`. -/
theorem exists_homotopy_chainComplexMap_eq {i : K ⟶ L} (hi : ∀ n, Injective (i.app n))
    (a : L.chainComplex (ModuleCat.of R R) ⊗ Y ⟶ Z)
    {f : K.chainComplex (ModuleCat.of R R) ⊗ Y ⟶ Z}
    (h : Homotopy f (SSet.chainComplexMap i (ModuleCat.of R R) ▷ Y ≫ a)) :
    ∃ e : L.chainComplex (ModuleCat.of R R) ⊗ Y ⟶ Z, Nonempty (Homotopy e a) ∧
      SSet.chainComplexMap i (ModuleCat.of R R) ▷ Y ≫ e = f ∧
      ∀ v : L _⦋0⦌, v ∉ range (i.app (op ⦋0⦌)) →
        unitHom (simplexChain R v) ▷ Y ≫ e = unitHom (simplexChain R v) ▷ Y ≫ a := by
  have hr (n : ℕ) : (SSet.chainComplexMap i (ModuleCat.of R R)).f n ≫ retraction R i n = 𝟙 _ := by
    exact ModuleCat.hom_ext (chain_ext R fun τ => (congrArg (retraction R i n).hom
      (chainComplexMap_simplexChain R i τ)).trans (retraction_app R hi τ))
  refine (exists_homotopy_whiskerRight_eq hr a h).imp fun e he =>
    ⟨he.1, he.2.1, fun v hv => he.2.2 _ fun p => ?_⟩
  rcases p with _ | p
  · have h0 : ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (simplexChain R v)) ≫
        retraction R i 0 = 0 := ModuleCat.hom_ext <| LinearMap.ext_ring <|
      (congrArg (retraction R i 0).hom (one_smul R _)).trans (retraction_of_notMem R hv)
    rw [unitHom, HomologicalComplex.mkHomFromSingle_f, Category.assoc, h0, comp_zero]
  · exact (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (ModuleCat.of R R) (p + 1)
      p.succ_ne_zero).eq_of_src _ _

end Simplices

end StatementNotions.ChainPairing

end
