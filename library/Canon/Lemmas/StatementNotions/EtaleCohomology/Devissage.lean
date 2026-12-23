/-
Equivalences of torsion cohomology from absolutely integrally closed domains.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.IntegralDescent
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Connected
import Mathlib.RingTheory.Ideal.Oka

/-!
# Dévissage to absolutely integrally closed domains

A homomorphism of `A`-algebras is an equivalence of torsion cohomology if it is one after base
change to every integrally closed domain with algebraically closed field of fractions that is
integral over `A`.

## Main results

* `EtaleCohomology.FunctorComplex.exists_d_eq_of_isBoundaryOn`: dévissage for cocycles that descend
  along integral extensions.
* `EtaleCohomology.UnitsResolution.isTorsionEquiv_of_forall_isAlgClosed`: dévissage for
  equivalences.
-/

universe u v

open CategoryTheory Limits MonoidalCategory TensorProduct

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [CommRing A]

/-- Flasque functors vanish at the zero ring. -/
lemma IsFlasque.eq_zero_of_subsingleton {F : CommAlgCat.{u} A ⥤ AddCommGrpCat.{v}}
    (hF : IsFlasque F) (E : Type u) [CommRing E] [Algebra A E] [Subsingleton E]
    (x : F.obj (.of A E)) : x = 0 := by
  obtain ⟨y, hy⟩ := (hF.bijective_prod E E).2 (x, 0)
  have h : AlgHom.fst A E E = AlgHom.snd A E E := AlgHom.ext fun _ ↦ Subsingleton.elim _ _
  rw [h] at hy
  exact (congr_arg Prod.fst hy).symm.trans (congr_arg Prod.snd hy)

section Quotient

variable (C : Set (Ideal A))

/-- The quotients by the ideals in `C`. -/
def quotientDiagram : C ⥤ CommAlgCat.{u} A where
  obj I := .of A (A ⧸ I.1)
  map f := CommAlgCat.ofHom (Ideal.Quotient.factorₐ A (leOfHom f))
  map_id _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ rfl)
  map_comp _ _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ rfl)

/-- The quotient by the union of the ideals in `C`. -/
def quotientCocone : Cocone (quotientDiagram C) where
  pt := .of A (A ⧸ sSup C)
  ι :=
    { app I := CommAlgCat.ofHom (Ideal.Quotient.factorₐ A (le_sSup I.2))
      naturality _ _ _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ rfl) }

variable {C}

/-- The quotient by a directed union of ideals is a colimit. -/
def isColimitQuotientCocone (hC : DirectedOn (· ≤ ·) C) (hne : C.Nonempty) :
    IsColimit (quotientCocone C) where
  desc s := CommAlgCat.ofHom (Ideal.Quotient.liftₐ (sSup C) (Algebra.ofId A s.pt) fun a ha ↦ by
    obtain ⟨I, hI, haI⟩ := (Submodule.mem_sSup_of_directed hne hC).1 ha
    have h := (s.ι.app ⟨I, hI⟩).hom.commutes a
    have h0 : algebraMap A (A ⧸ I) a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 haI
    exact h.symm.trans ((congr_arg (s.ι.app ⟨I, hI⟩).hom h0).trans (map_zero _)))
  fac _ _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ (Subsingleton.elim _ _))
  uniq _ _ _ := CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ (Subsingleton.elim _ _))

end Quotient

namespace FunctorComplex

variable {G : FunctorComplex.{v} (CommAlgCat.{u} A)} {n : ℤ}

/-- The cocycle `z` over `A` is a coboundary over `E`. -/
def IsBoundaryOn (z : G.obj (n + 1) (.of A A)) (E : CommAlgCat.{u} A) : Prop :=
  ∃ w, G.d n E w = G.map (n + 1) (CommAlgCat.ofHom (Algebra.ofId A E)) z

variable {z : G.obj (n + 1) (.of A A)}

lemma map_map_ofId {E E' : CommAlgCat.{u} A} (f : E ⟶ E') :
    G.map (n + 1) f (G.map (n + 1) (CommAlgCat.ofHom (Algebra.ofId A E)) z) =
      G.map (n + 1) (CommAlgCat.ofHom (Algebra.ofId A E')) z := by
  rw [← map_comp]
  exact congr_arg (fun g ↦ G.map (n + 1) g z) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

lemma IsBoundaryOn.map {E E' : CommAlgCat.{u} A} (h : G.IsBoundaryOn z E) (f : E ⟶ E') :
    G.IsBoundaryOn z E' := by
  obtain ⟨w, hw⟩ := h
  exact ⟨G.map n f w, by rw [d_map, hw, map_map_ofId]⟩

variable (hG : ∀ n, IsFlasque (G.X n))

include hG

/-- A cocycle that is a coboundary over two algebras is one over their product. -/
lemma IsBoundaryOn.prod {R S : Type u} [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (hR : G.IsBoundaryOn z (.of A R)) (hS : G.IsBoundaryOn z (.of A S)) :
    G.IsBoundaryOn z (.of A (R × S)) := by
  obtain ⟨w, hw⟩ := hR
  obtain ⟨w', hw'⟩ := hS
  obtain ⟨y, hy⟩ := ((hG n).bijective_prod R S).2 (w, w')
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
  have key {T : CommAlgCat.{u} A} (f : .of A (R × S) ⟶ T)
      (hf : G.d n T (G.map n f y) = G.map (n + 1) (CommAlgCat.ofHom (Algebra.ofId A T)) z) :
      G.map (n + 1) f (G.d n _ y) =
        G.map (n + 1) f (G.map (n + 1) (CommAlgCat.ofHom (Algebra.ofId A (R × S))) z) := by
    rw [← d_map, hf, map_map_ofId]
  exact ⟨y, ((hG (n + 1)).bijective_prod R S).1 (Prod.ext (key _ hw) (key _ hw'))⟩

/-- A cocycle that is a coboundary over the quotient by a directed union of ideals is one over the
quotient by one of them. -/
lemma IsBoundaryOn.exists_mem {C : Set (Ideal A)} (hC : DirectedOn (· ≤ ·) C) (hne : C.Nonempty)
    (h : G.IsBoundaryOn z (.of A (A ⧸ sSup C))) : ∃ I ∈ C, G.IsBoundaryOn z (.of A (A ⧸ I)) := by
  obtain ⟨w, hw⟩ := h
  have := hne.to_subtype
  have : IsDirectedOrder C := directedOn_iff_isDirectedOrder.1 hC
  have hc := isColimitQuotientCocone hC hne
  have := (hG n).preservesFilteredColimits
  have := (hG (n + 1)).preservesFilteredColimits
  obtain ⟨I, w, rfl⟩ := exists_map_eq_of_isColimit (F := G.X n) hc w
  have key {E T : CommAlgCat.{u} A} (f : E ⟶ T) (w : G.obj n E) :
      G.map (n + 1) f (G.d n E w - G.map (n + 1) (CommAlgCat.ofHom (Algebra.ofId A E)) z) =
        G.d n T (G.map n f w) - G.map (n + 1) (CommAlgCat.ofHom (Algebra.ofId A T)) z := by
    rw [map_sub, ← d_map, map_map_ofId]
  obtain ⟨J, f, hf⟩ := exists_map_eq_zero_of_isColimit (F := G.X (n + 1)) hc
    ((key ((quotientCocone C).ι.app I) w).trans (sub_eq_zero.2 hw))
  exact ⟨J, J.2, _, sub_eq_zero.1 ((key ((quotientDiagram C).map f) w).symm.trans hf)⟩

/-- A cocycle over `A` is a coboundary if it is one over all integral domains with algebraically
closed field of fractions that are integrally closed and integral over `A`, and if coboundaries
descend along integral extensions. -/
theorem exists_d_eq_of_isBoundaryOn
    (hdesc : ∀ (X A' : Type u) [CommRing X] [CommRing A'] [Algebra A X] [Algebra A A']
      [Algebra.IsIntegral A X] [Algebra.IsIntegral A A'],
      Set.range (PrimeSpectrum.comap (algebraMap A X)) ⊆
        Set.range (PrimeSpectrum.comap (algebraMap A A')) →
      G.IsBoundaryOn z (.of A A') → G.IsBoundaryOn z (.of A X))
    (hV : ∀ (V : Type u) [CommRing V] [IsDomain V] [IsIntegrallyClosed V]
      [IsAlgClosed (FractionRing V)] [Algebra A V] [Algebra.IsIntegral A V],
      G.IsBoundaryOn z (.of A V)) : ∃ w, G.d n (.of A A) w = z := by
  have hP : Ideal.IsOka fun I : Ideal A ↦ G.IsBoundaryOn z (.of A (A ⧸ I)) := by
    refine ⟨⟨0, ?_⟩, fun {I a} h h' ↦ hdesc _ _ ?_ (h.prod hG h')⟩
    · have : Subsingleton (A ⧸ (⊤ : Ideal A)) := inferInstance
      rw [map_zero]
      exact ((hG (n + 1)).eq_zero_of_subsingleton (A ⧸ (⊤ : Ideal A)) _).symm
    · have hr (J : Ideal A) : Set.range (PrimeSpectrum.comap (algebraMap A (A ⧸ J))) =
          PrimeSpectrum.zeroLocus J := by
        rw [Ideal.Quotient.algebraMap_eq, range_comap_of_surjective _ _
          Ideal.Quotient.mk_surjective, Ideal.mk_ker]
      rw [hr]
      intro p hp
      have hl : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (A ⧸ I ⊔ Ideal.span {a}))) ∨
          p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (A ⧸ I.colon (Ideal.span {a})))) := by
        rw [hr, hr]
        by_cases ha : a ∈ p.asIdeal
        · exact .inl (sup_le hp ((Ideal.span_singleton_le_iff_mem _).2 ha))
        · refine .inr fun b hb ↦ (p.isPrime.mem_or_mem (hp ?_)).resolve_right ha
          exact Ideal.mem_colon_span_singleton.1 hb
      obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := hl
      · exact ⟨PrimeSpectrum.comap (RingHom.fst _ _) q, rfl⟩
      · exact ⟨PrimeSpectrum.comap (RingHom.snd _ _) q, rfl⟩
  have h (I : Ideal A) : G.IsBoundaryOn z (.of A (A ⧸ I)) := by
    refine hP.forall_of_forall_prime' (fun C _ hC I hI h ↦ ?_) (fun I hI ↦ ?_) I
    · exact h.exists_mem hG hC.directedOn ⟨I, hI⟩
    · obtain ⟨V, K, _, _, _, _, _, _, _, _, _, _⟩ := exists_isIntegrallyClosed_isAlgClosed (A ⧸ I)
      let := ((algebraMap (A ⧸ I) V).comp (algebraMap A (A ⧸ I))).toAlgebra
      have : IsScalarTower A (A ⧸ I) V := .of_algebraMap_eq' rfl
      have : Algebra.IsIntegral A V := .trans (A ⧸ I)
      have : IsAlgClosed (FractionRing V) :=
        .of_ringEquiv K _ (FractionRing.algEquiv V K).symm.toRingEquiv
      refine hdesc _ V ?_ (hV V)
      rintro _ ⟨q, rfl⟩
      obtain ⟨q, rfl⟩ := Algebra.IsIntegral.comap_surjective (A ⧸ I) V q
      exact ⟨q, rfl⟩
  obtain ⟨w, hw⟩ := (h ⊥).map (CommAlgCat.ofHom (AlgEquiv.quotientBot A A).toAlgHom)
  refine ⟨w, hw.trans (Eq.trans ?_ (G.map_id (n + 1) z))⟩
  exact congr_arg (fun g ↦ G.map (n + 1) g z) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

end FunctorComplex

open FunctorComplex

/-- The last two factors of `(X ⊗ B) ⊗ R` can be exchanged. -/
def rightComm (X B R : CommAlgCat.{u} A) : (X ⊗ B) ⊗ R ≅ (X ⊗ R) ⊗ B :=
  α_ X B R ≪≫ whiskerLeftIso X (β_ B R) ≪≫ (α_ X R B).symm

lemma rightComm_naturality (X B : CommAlgCat.{u} A) {R R' : CommAlgCat.{u} A} (f : R ⟶ R') :
    (rightComm X B R).hom ≫ (X ◁ f) ▷ B = (X ⊗ B) ◁ f ≫ (rightComm X B R').hom := by
  have h := congr_arg (X ◁ ·) (BraidedCategory.braiding_naturality_right B f)
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at h
  simp [rightComm, h]

lemma toObj_rightComm (X B R : CommAlgCat.{u} A) :
    toObj (toTensorRight B) X ▷ R ≫ (rightComm X B R).hom = toObj (toTensorRight B) (X ⊗ R) :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext rfl rfl)

namespace UnitsResolution

variable {k : Type u} [CommRing k] {J : UnitsResolution.{u, v} k} {N : ℕ} [Algebra k A]

/-- If a morphism of `A`-algebras is an equivalence in degrees up to `n + 1` after integral
extensions of scalars, its classes in degree `n + 2` descend along integral extensions. -/
theorem isBoundaryOn_of_range_subset (hN0 : N ≠ 0) (hN : IsUnit (N : A)) {R R' : CommAlgCat.{u} A}
    {f : R ⟶ R'} {n : ℤ} {G : FunctorComplex.{v} (CommAlgCat.{u} A)}
    (hG : G = (J.torsionComplex N).restrictScalars A)
    (hf : ∀ D : CommAlgCat.{u} A, Algebra.IsIntegral A D → ∀ j ≤ n, G.IsEquivAt j (D ◁ f))
    {z : (G.cone ((tensoringRight _).map f)).obj (n + 1 + 1) (.of A A)}
    (hz : (G.cone ((tensoringRight _).map f)).d _ _ z = 0) {X A' : CommAlgCat.{u} A}
    [Algebra.IsIntegral A X] [Algebra.IsIntegral A A']
    (hX : Set.range (PrimeSpectrum.comap (algebraMap A X)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A A'))) (h : IsBoundaryOn z A') :
    IsBoundaryOn z X := by
  let M := G.cone ((tensoringRight _).map f)
  obtain ⟨w, hw⟩ := h.map (CommAlgCat.ofHom Algebra.TensorProduct.includeRight : A' ⟶ X ⊗ A')
  rw [← map_map_ofId (toObj (toTensorRight A') X)] at hw
  let y := M.map _ (CommAlgCat.ofHom (Algebra.ofId A X)) z
  have hy : M.d _ X y = 0 := by rw [d_map, hz, map_zero]
  have hR (R : CommAlgCat.{u} A) : Set.range (PrimeSpectrum.comap (algebraMap A (X ⊗[A] R))) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap A A')) :=
    (PrimeSpectrum.range_comap_algebraMap_subset A X (X ⊗[A] R)).trans hX
  have hf' : G.integralEquivs n ((X ◁ f) ▷ A') := fun D _ j hj ↦ by
    have : Algebra.IsIntegral A (A' ⊗[A] D) := .trans A'
    have : Algebra.IsIntegral A (X ⊗[A] (A' ⊗[A] D)) := .trans X
    exact ((hf (X ⊗ (A' ⊗ D)) this j hj).of_iso (rightComm _ _ _) (rightComm _ _ _)
      (rightComm_naturality _ _ f)).of_iso (α_ _ _ _).symm (α_ _ _ _).symm
        (associator_inv_naturality_left _ _ _).symm
  obtain ⟨w, w', h1, h2⟩ : ∃ (w : G.obj (n + 1 + 1) ((X ⊗ A') ⊗ R))
      (w' : G.obj (n + 1) ((X ⊗ A') ⊗ R')),
      G.d _ _ w = G.map _ (toObj (toTensorRight A') X ▷ R) y.1 ∧
        G.map _ ((X ⊗ A') ◁ f) w - G.d _ _ w' = G.map _ (toObj (toTensorRight A') X ▷ R') y.2 :=
    ⟨w.1, w.2, congr_arg Prod.fst hw, congr_arg Prod.snd hw⟩
  obtain ⟨v, v', h1, h2⟩ := exists_of_integralEquivs A' hN0 hN hG (hR R) (hR R') hf'
    (x := y.1) (y := y.2) (congr_arg Prod.fst hy) (sub_eq_zero.1 (congr_arg Prod.snd hy))
    (u := G.map _ (rightComm X A' R).hom w) (v := G.map _ (rightComm X A' R').hom w')
    (by rw [d_map, h1, ← FunctorComplex.map_comp, toObj_rightComm])
    (by rw [← FunctorComplex.map_comp, rightComm_naturality, FunctorComplex.map_comp, d_map,
      ← map_sub, h2, ← FunctorComplex.map_comp, toObj_rightComm])
  exact ⟨(v, v'), Prod.ext h1 h2⟩

end UnitsResolution

lemma FunctorComplex.isEquivAt_restrictScalars_iff {k : Type u} [CommRing k] [Algebra k A]
    {G : FunctorComplex.{v} (CommAlgCat.{u} k)} {E E' : Type u} [CommRing E] [CommRing E']
    [Algebra A E] [Algebra A E'] [Algebra k E] [Algebra k E'] [IsScalarTower k A E]
    [IsScalarTower k A E'] (f : E →ₐ[A] E') {n : ℤ} :
    (G.restrictScalars A).IsEquivAt n (CommAlgCat.ofHom f) ↔
      G.IsEquivAt n (CommAlgCat.ofHom (f.restrictScalars k)) :=
  ⟨fun h ↦ IsEquivAt.of_iso (f := (EtaleCohomology.restrictScalars k A).map (CommAlgCat.ofHom f)) h
    (restrictScalarsIso A E) (restrictScalarsIso A E') rfl,
    fun h ↦ h.of_iso (restrictScalarsIso A E).symm (restrictScalarsIso A E').symm rfl⟩

namespace UnitsResolution

variable {k : Type u} [CommRing k] {J : UnitsResolution.{u, v} k} {N : ℕ}

private lemma isEquivAt_of_isAlgClosed (hN0 : N ≠ 0) (m : ℕ) :
    ∀ j : ℤ, j + 3 ≤ m → ∀ (A R R' : Type u) [CommRing A] [CommRing R] [CommRing R']
      [Algebra k A] [Algebra k R] [Algebra k R'] [Algebra A R] [Algebra A R'] [IsScalarTower k A R]
      [IsScalarTower k A R'] (f : R →ₐ[A] R'), IsUnit (N : A) →
      (∀ (V : Type u) [CommRing V] [IsDomain V] [IsIntegrallyClosed V]
        [IsAlgClosed (FractionRing V)] [Algebra k V] [Algebra A V] [IsScalarTower k A V]
        [Algebra.IsIntegral A V], J.IsTorsionEquiv N
          ((Algebra.TensorProduct.map (.id V V) f).restrictScalars k)) →
      (J.torsionComplex N).IsEquivAt j (CommAlgCat.ofHom (f.restrictScalars k)) := by
  induction m with
  | zero =>
    intro j hj A R R' _ _ _ _ _ _ _ _ _ _ f _ _ x y _ _
    exact ⟨0, 0, (map_zero _).trans (FlasqueComplex.torsionComplex_eq_zero (by omega) _ x).symm,
      FlasqueComplex.torsionComplex_eq_zero (by omega) _ _ |>.trans
        (FlasqueComplex.torsionComplex_eq_zero (by omega) _ y).symm⟩
  | succ m ih =>
    intro j hj A R R' _ _ _ _ _ _ _ _ _ _ f hN hf
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    let G := (J.torsionComplex N).restrictScalars A
    let M := G.cone ((tensoringRight _).map (CommAlgCat.ofHom f))
    have hG (n : ℤ) : IsFlasque (G.X n) := (J.isFlasque_torsionComplex N n).restrictScalars A
    have hM (n : ℤ) : IsFlasque (M.X n) :=
      ((hG (n + 1)).tensorRight (.of A R)).prod ((hG n).tensorRight (.of A R'))
    have hf' (D : CommAlgCat.{u} A) (_ : Algebra.IsIntegral A D) (j : ℤ) (hj : j ≤ n) :
        G.IsEquivAt j (D ◁ CommAlgCat.ofHom f) := by
      let := ((algebraMap A D).comp (algebraMap k A)).toAlgebra
      have : IsScalarTower k A D := .of_algebraMap_eq' rfl
      refine (isEquivAt_restrictScalars_iff (Algebra.TensorProduct.map (.id A D) f)).2
        (ih j (by omega) D (D ⊗[A] R) (D ⊗[A] R') (Algebra.TensorProduct.map (.id D D) f)
          (by simpa using hN.map (algebraMap A D)) fun V _ _ _ _ _ _ _ _ ↦ ?_)
      let := ((algebraMap D V).comp (algebraMap A D)).toAlgebra
      have : IsScalarTower A D V := .of_algebraMap_eq' rfl
      have : IsScalarTower k A V := .of_algebraMap_eq fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k D V, IsScalarTower.algebraMap_apply k A D]
        rfl
      have : Algebra.IsIntegral A V := .trans D
      refine (hf V).of_algEquiv
        ((Algebra.TensorProduct.cancelBaseChange A D V V R).symm.restrictScalars k)
        ((Algebra.TensorProduct.cancelBaseChange A D V V R').symm.restrictScalars k)
        (AlgHom.ext fun x ↦ ?_)
      induction x with
      | zero => simp
      | add x y hx hy => rw [map_add, hx, hy, map_add]
      | tmul v r => simp
    have key : M.IsExactAt (n + 1) (.of A A) := fun z hz ↦ by
      refine exists_d_eq_of_isBoundaryOn hM (fun X A' _ _ _ _ _ _ hX h ↦ ?_)
        fun V _ _ _ _ _ _ ↦ ?_
      · exact isBoundaryOn_of_range_subset hN0 hN rfl hf' hz hX h
      · let := ((algebraMap A V).comp (algebraMap k A)).toAlgebra
        have : IsScalarTower k A V := .of_algebraMap_eq' rfl
        have h := (isEquivAt_restrictScalars_iff (Algebra.TensorProduct.map (.id A V) f)).2
          (FlasqueComplex.isTorsionEquiv_iff.1 (hf V) (n + 1))
        exact (isExactAt_cone_iff ((tensoringRight _).map (CommAlgCat.ofHom f))).2 h _ (by
          rw [d_map, hz, map_zero])
    exact (isEquivAt_restrictScalars_iff f).1 (((isExactAt_cone_iff _).1 key).of_iso (λ_ _) (λ_ _)
      (leftUnitor_naturality (CommAlgCat.ofHom f)).symm)

/-- **Dévissage to absolutely integrally closed domains**: a homomorphism of `A`-algebras is an
equivalence of torsion cohomology if it is one after base change to every integrally closed domain
with algebraically closed field of fractions that is integral over `A`. -/
theorem isTorsionEquiv_of_forall_isAlgClosed (hN0 : N ≠ 0) {A R R' : Type u} [CommRing A]
    [CommRing R] [CommRing R'] [Algebra k A] [Algebra k R] [Algebra k R'] [Algebra A R]
    [Algebra A R'] [IsScalarTower k A R] [IsScalarTower k A R'] (f : R →ₐ[A] R')
    (hN : IsUnit (N : A))
    (hf : ∀ (V : Type u) [CommRing V] [IsDomain V] [IsIntegrallyClosed V]
      [IsAlgClosed (FractionRing V)] [Algebra k V] [Algebra A V] [IsScalarTower k A V]
      [Algebra.IsIntegral A V], J.IsTorsionEquiv N
        ((Algebra.TensorProduct.map (.id V V) f).restrictScalars k)) :
    J.IsTorsionEquiv N (f.restrictScalars k) :=
  FlasqueComplex.isTorsionEquiv_iff.2 fun j ↦
    isEquivAt_of_isAlgClosed hN0 (j + 3).toNat j (by omega) A R R' f hN hf

end UnitsResolution

end StatementNotions.EtaleCohomology
