import Canon.Lemmas.RingTheory.AmitsurUnits
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.StrictLocalization
import Canon.Lemmas.StatementNotions.EtaleCohomology.EtaleProduct
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Basic
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# The étale topology on algebras of finite type

A family of maps from an algebra of finite type covers it if every geometric point lifts to an étale
member of the family. A covering family contains a single étale cover, once it is closed under
finite products. Units can be glued along covering families.
-/

universe u

open CategoryTheory Opposite TensorProduct

namespace StatementNotions.EtaleCohomology

variable {k : Type u} [CommRing k]

section

variable {A A' B : FGAlgCat.{u} k} (f : A ⟶ B) (g : A ⟶ A')

/-- Every étale map of algebras of finite type has étale base changes. -/
lemma exists_baseChange (hf : f.hom.hom.toRingHom.Etale) :
    ∃ (B' : FGAlgCat.{u} k) (f' : A' ⟶ B') (g' : B ⟶ B'),
    g ≫ f' = f ≫ g' ∧ f'.hom.hom.toRingHom.Etale ∧
    (f.hom.hom.toRingHom.FaithfullyFlat → f'.hom.hom.toRingHom.FaithfullyFlat) ∧
    ∀ (K : Type u) [CommRing K] [Algebra k K] (φ : A'.obj →ₐ[k] K) (ψ : B.obj →ₐ[k] K),
      φ.comp g.hom.hom = ψ.comp f.hom.hom → ∃ χ : B'.obj →ₐ[k] K, χ.comp f'.hom.hom = φ := by
  algebraize [f.hom.hom.toRingHom, g.hom.hom.toRingHom]
  have : IsScalarTower k A.obj B.obj := .of_algebraMap_eq fun x ↦ (f.hom.hom.commutes x).symm
  have : IsScalarTower k A.obj A'.obj := .of_algebraMap_eq fun x ↦ (g.hom.hom.commutes x).symm
  have : Algebra.FiniteType k (A'.obj ⊗[A.obj] B.obj) :=
    .trans (S := A'.obj) inferInstance inferInstance
  refine ⟨FGAlgCat.of k (A'.obj ⊗[A.obj] B.obj),
    ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft),
    ObjectProperty.homMk (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k)),
    ?_, ?_, ?_, ?_⟩
  · ext x
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A'.obj) (B := B.obj) x
  · exact (RingHom.etale_algebraMap (R := A'.obj) (S := A'.obj ⊗[A.obj] B.obj)).2 inferInstance
  · intro hf'
    have : Module.FaithfullyFlat A.obj B.obj := hf'
    exact (RingHom.faithfullyFlat_algebraMap_iff (R := A'.obj) (S := A'.obj ⊗[A.obj] B.obj)).2
      inferInstance
  · intro K _ _ φ ψ h
    algebraize [φ.toRingHom, (φ.comp g.hom.hom).toRingHom]
    have : IsScalarTower A.obj A'.obj K := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower k A'.obj K := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    let ψ' : B.obj →ₐ[A.obj] K := { ψ with commutes' x := (DFunLike.congr_fun h x).symm }
    let χ := Algebra.TensorProduct.lift (Algebra.ofId A'.obj K) ψ' fun _ _ ↦ .all _ _
    exact ⟨χ.restrictScalars k, AlgHom.ext χ.commutes⟩

end

variable (k) in
/-- The étale topology on algebras of finite type. A family of maps from an algebra covers it if
every geometric point of the algebra lifts to an étale member of the family. -/
def etaleTopology : GrothendieckTopology (FGAlgCat.{u} k)ᵒᵖ where
  sieves X := {S | ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K] (φ : X.unop.obj →ₐ[k] K),
    ∃ (Y : (FGAlgCat.{u} k)ᵒᵖ) (f : Y ⟶ X) (ψ : Y.unop.obj →ₐ[k] K), S f ∧
      f.unop.hom.hom.toRingHom.Etale ∧ ψ.comp f.unop.hom.hom = φ}
  top_mem' X K _ _ _ φ := ⟨X, 𝟙 X, φ, trivial, .of_bijective Function.bijective_id, by ext; simp⟩
  pullback_stable' X X' S g hS K _ _ _ φ := by
    obtain ⟨Y, f, ψ, hf, hf', h⟩ := hS K (φ.comp g.unop.hom.hom)
    obtain ⟨B', f', g', h1, h2, -, h3⟩ := exists_baseChange f.unop g.unop hf'
    obtain ⟨χ, hχ⟩ := h3 K φ ψ h.symm
    exact ⟨op B', f'.op, χ, by
      have := S.downward_closed hf g'.op
      rwa [← Quiver.Hom.op_unop f, ← op_comp, ← h1] at this, h2, hχ⟩
  transitive' X S hS R hR K _ _ _ φ := by
    obtain ⟨Y, f, ψ, hf, hf', rfl⟩ := hS K φ
    obtain ⟨Z, g, χ, hg, hg', rfl⟩ := hR hf K ψ
    exact ⟨Z, g ≫ f, χ, hg, RingHom.Etale.stableUnderComposition _ _ hf' hg', rfl⟩

/-- A covering sieve that is closed under finite products contains a faithfully flat étale map. -/
lemma exists_faithfullyFlat {A : FGAlgCat.{u} k} {S : Sieve (op A)}
    (hS : S ∈ etaleTopology k (op A)) (T : ∀ ⦃B : FGAlgCat.{u} k⦄, (A ⟶ B) → Prop)
    (hT : ∀ ⦃B⦄ (f : A ⟶ B), S f.op → T f)
    (hT₀ : ∀ ⦃B⦄ (f : A ⟶ B), Subsingleton B.obj → T f)
    (hT₂ : ∀ ⦃B C⦄ (f : A ⟶ B) (g : A ⟶ C), T f → T g →
      T (ObjectProperty.homMk (CommAlgCat.ofHom (f.hom.hom.prod g.hom.hom)) :
        A ⟶ FGAlgCat.of k (B.obj × C.obj))) :
    ∃ (B : FGAlgCat.{u} k) (f : A ⟶ B), T f ∧ f.hom.hom.toRingHom.Etale ∧
      f.hom.hom.toRingHom.FaithfullyFlat := by
  suffices h : ∃ (B : FGAlgCat.{u} k) (f : A ⟶ B), T f ∧ f.hom.hom.toRingHom.Etale ∧
      Set.univ ⊆ Set.range (PrimeSpectrum.comap f.hom.hom.toRingHom) by
    obtain ⟨B, f, h1, h2, h3⟩ := h
    exact ⟨B, f, h1, h2, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
      ⟨(RingHom.Etale.iff_flat_and_formallyUnramified.1 h2).1,
        Set.range_eq_univ.1 (Set.univ_subset_iff.1 h3)⟩⟩
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · have : Subsingleton (FGAlgCat.of k (PEmpty.{u + 1} → A.obj)).obj :=
      inferInstanceAs (Subsingleton (PEmpty → A.obj))
    let f : A ⟶ FGAlgCat.of k (PEmpty.{u + 1} → A.obj) :=
      ObjectProperty.homMk (CommAlgCat.ofHom ((Algebra.ofId A.obj _).restrictScalars k))
    exact ⟨_, f, hT₀ _ this, (RingHom.etale_algebraMap (R := A.obj)
      (S := PEmpty.{u + 1} → A.obj)).2 inferInstance, Set.empty_subset _⟩
  · rintro s t hst ⟨B, f, h1, h2, h3⟩
    exact ⟨B, f, h1, h2, hst.trans h3⟩
  · rintro s t ⟨B, f, hf, hf', hs⟩ ⟨C, g, hg, hg', ht⟩
    refine ⟨_, _, hT₂ f g hf hg, ?_, ?_⟩
    · algebraize [f.hom.hom.toRingHom, g.hom.hom.toRingHom]
      exact (RingHom.etale_algebraMap (R := A.obj) (S := B.obj × C.obj)).2
        (etale_prod A.obj B.obj C.obj)
    · rintro p (hp | hp)
      · obtain ⟨q, rfl⟩ := hs hp
        exact ⟨PrimeSpectrum.comap (RingHom.fst B.obj C.obj) q, rfl⟩
      · obtain ⟨q, rfl⟩ := ht hp
        exact ⟨PrimeSpectrum.comap (RingHom.snd B.obj C.obj) q, rfl⟩
  · intro p _
    let K := AlgebraicClosure p.asIdeal.ResidueField
    obtain ⟨Y, f, ψ, hf, hf', h⟩ := hS K ((Algebra.ofId A.obj K).restrictScalars k)
    refine ⟨Set.range (PrimeSpectrum.comap f.unop.hom.hom.toRingHom), ?_, Y.unop, f.unop, hT _ hf,
      hf', subset_rfl⟩
    rw [nhdsWithin_univ]
    refine IsOpen.mem_nhds ?_ ⟨PrimeSpectrum.comap ψ.toRingHom ⊥, ?_⟩
    · algebraize [f.unop.hom.hom.toRingHom]
      exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := A.obj) (S := Y.unop.obj)).isOpen_range
    · ext x
      have h1 : ψ (f.unop.hom.hom x) = algebraMap A.obj K x := DFunLike.congr_fun h x
      have h2 : algebraMap A.obj K x = 0 ↔ x ∈ p.asIdeal := by
        rw [IsScalarTower.algebraMap_apply A.obj p.asIdeal.ResidueField K,
          FaithfulSMul.algebraMap_eq_zero_iff, Ideal.algebraMap_residueField_eq_zero]
      rw [← h2, ← h1]
      rfl

lemma mem_etaleTopology_of_faithfullyFlat {A B : FGAlgCat.{u} k} {S : Sieve (op A)} {f : A ⟶ B}
    (hf : S f.op) (h : f.hom.hom.toRingHom.Etale) (h' : f.hom.hom.toRingHom.FaithfullyFlat) :
    S ∈ etaleTopology k (op A) := by
  intro K _ _ _ φ
  algebraize [f.hom.hom.toRingHom, φ.toRingHom]
  have : Module.FaithfullyFlat A.obj B.obj := h'
  have : IsScalarTower k A.obj B.obj := .of_algebraMap_eq fun x ↦ (f.hom.hom.commutes x).symm
  have : IsScalarTower k A.obj K := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  obtain ⟨s⟩ := HasEtaleSections.nonempty_algHom (C := K) (K ⊗[A.obj] B.obj)
  let ψ : B.obj →ₐ[A.obj] K :=
    (s.restrictScalars A.obj).comp Algebra.TensorProduct.includeRight
  exact ⟨op B, f.op, ψ.restrictScalars k, hf, h, AlgHom.ext ψ.commutes⟩

lemma eq_of_forall_eq {A : FGAlgCat.{u} k} {S : Sieve (op A)} (hS : S ∈ etaleTopology k (op A))
    {a b : A.obj} (h : ∀ ⦃B⦄ (f : A ⟶ B), S f.op → f.hom.hom a = f.hom.hom b) : a = b := by
  obtain ⟨B, f, hf, -, hf'⟩ := exists_faithfullyFlat hS (fun _ f ↦ f.hom.hom a = f.hom.hom b) h
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ _ hf hg ↦ Prod.ext hf hg)
  exact hf'.injective hf

section

variable {A : FGAlgCat.{u} k} {S : Sieve (op A)} (x : ∀ ⦃B⦄ (f : A ⟶ B), S f.op → B.objˣ)

lemma eq_of_eq {C : FGAlgCat.{u} k} {f g : A ⟶ C} (h : f = g) (hf : S f.op) :
    x f hf = x g (h ▸ hf) := by
  subst h
  rfl

/-- The unit `m` restricts to the units `x` on a sieve. -/
def IsGluing ⦃D : FGAlgCat.{u} k⦄ (φ : A ⟶ D) (m : D.objˣ) : Prop :=
  ∀ ⦃E⦄ (g : D ⟶ E) (h : S (φ ≫ g).op), Units.map g.hom.hom m = x (φ ≫ g) h

variable {x} (hx : ∀ ⦃B C⦄ (f : A ⟶ B) (hf : S f.op) (g : B ⟶ C),
  Units.map g.hom.hom (x f hf) = x (f ≫ g) (S.downward_closed hf g.op))

include hx in
lemma IsGluing.sub_mem_map_ker {P D E : FGAlgCat.{u} k} {φ : A ⟶ P} {φ' : A ⟶ D} {m : D.objˣ}
    (hm : IsGluing x φ' m) {p : P ⟶ D} (hp : Function.Surjective p.hom.hom) (hφ : φ ≫ p = φ')
    {n : P.objˣ} (hn : Units.map p.hom.hom n = m) (g : P ⟶ E) (h : S (φ ≫ g).op) :
    g.hom.hom n - x (φ ≫ g) h ∈ (RingHom.ker p.hom.hom).map g.hom.hom := by
  subst hφ hn
  let I := (RingHom.ker p.hom.hom).map g.hom.hom
  let π : E ⟶ FGAlgCat.of k (E.obj ⧸ I) :=
    ObjectProperty.homMk (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I))
  let l := Ideal.Quotient.liftₐ (RingHom.ker p.hom.hom) ((Ideal.Quotient.mkₐ k I).comp g.hom.hom)
    fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)
  let q : D ⟶ FGAlgCat.of k (E.obj ⧸ I) := ObjectProperty.homMk (CommAlgCat.ofHom
    (l.comp (Ideal.quotientKerAlgEquivOfSurjective hp).symm.toAlgHom))
  have hq : p ≫ q = g ≫ π := by
    ext a
    have : (Ideal.quotientKerAlgEquivOfSurjective hp).symm (p.hom.hom a) =
        Ideal.Quotient.mk _ a := (AlgEquiv.symm_apply_eq _).2 rfl
    exact congr_arg l this
  have h1 : (φ ≫ p) ≫ q = (φ ≫ g) ≫ π := by simp [hq]
  have h3 := (hm q (h1 ▸ S.downward_closed h π.op)).trans
    ((eq_of_eq x h1 _).trans (hx (φ ≫ g) h π).symm)
  refine Ideal.Quotient.eq.1 (Eq.trans ?_ (congr_arg Units.val h3))
  exact (congr_arg (fun f : P ⟶ _ ↦ f.hom.hom n) hq).symm

include hx in
lemma IsGluing.prod {D D' : FGAlgCat.{u} k} {φ : A ⟶ D} {φ' : A ⟶ D'} {m : D.objˣ} {m' : D'.objˣ}
    (hm : IsGluing x φ m) (hm' : IsGluing x φ' m') :
    IsGluing x (ObjectProperty.homMk (CommAlgCat.ofHom (φ.hom.hom.prod φ'.hom.hom)) :
      A ⟶ FGAlgCat.of k (D.obj × D'.obj)) (MulEquiv.prodUnits.symm (m, m')) := by
  intro E g h
  let p : FGAlgCat.of k (D.obj × D'.obj) ⟶ D :=
    ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.fst k D.obj D'.obj))
  let p' : FGAlgCat.of k (D.obj × D'.obj) ⟶ D' :=
    ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.snd k D.obj D'.obj))
  have h1 := hm.sub_mem_map_ker hx (p := p) Prod.fst_surjective (by rfl)
    (n := MulEquiv.prodUnits.symm (m, m')) (by rfl) g h
  have h2 := hm'.sub_mem_map_ker hx (p := p') Prod.snd_surjective (by rfl)
    (n := MulEquiv.prodUnits.symm (m, m')) (by rfl) g h
  have h3 : (RingHom.ker p.hom.hom).map g.hom.hom * (RingHom.ker p'.hom.hom).map g.hom.hom = ⊥ := by
    rw [← Ideal.map_mul, eq_bot_iff, Ideal.map_le_iff_le_comap, Ideal.mul_le]
    rintro a (ha : a.1 = 0) b (hb : b.2 = 0)
    have : a * b = 0 := Prod.ext (by simp [ha]) (by simp [hb])
    simp [this]
  have h4 : ((0, 1) : D.obj × D'.obj) + (1, 0) = 1 := by simp
  refine Units.ext (sub_eq_zero.1 ?_)
  rw [← mul_one (_ - _), ← map_one g.hom.hom, ← h4, map_add, mul_add]
  have h5 := Ideal.mul_mem_mul (Ideal.mem_map_of_mem g.hom.hom (show ((0, 1) : D.obj × D'.obj) ∈
    RingHom.ker p.hom.hom from rfl)) h2
  have h6 := Ideal.mul_mem_mul h1 (Ideal.mem_map_of_mem g.hom.hom
    (show ((1, 0) : D.obj × D'.obj) ∈ RingHom.ker p'.hom.hom from rfl))
  rw [h3, Ideal.mem_bot] at h5 h6
  rw [mul_comm] at h5
  exact (congr_arg₂ _ h5 h6).trans (add_zero 0)

end

/-- Units on a covering sieve that agree under all maps come from a unit. -/
lemma exists_units {A : FGAlgCat.{u} k} {S : Sieve (op A)} (hS : S ∈ etaleTopology k (op A))
    (x : ∀ ⦃B⦄ (f : A ⟶ B), S f.op → B.objˣ)
    (hx : ∀ ⦃B C⦄ (f : A ⟶ B) (hf : S f.op) (g : B ⟶ C),
      Units.map g.hom.hom (x f hf) = x (f ≫ g) (S.downward_closed hf g.op)) :
    ∃ a : A.objˣ, ∀ ⦃B⦄ (f : A ⟶ B) (hf : S f.op), Units.map f.hom.hom a = x f hf := by
  obtain ⟨B, f, ⟨m, hm⟩, hf, hf'⟩ := exists_faithfullyFlat hS
    (fun D φ ↦ ∃ m : D.objˣ, IsGluing x φ m)
    (fun D φ hφ ↦ ⟨x φ hφ, fun E g _ ↦ hx φ hφ g⟩)
    (fun D φ _ ↦ ⟨1, fun E g _ ↦ by
      have : Subsingleton E.obj := g.hom.hom.toRingHom.codomain_trivial
      exact Subsingleton.elim _ _⟩)
    (fun D D' φ φ' ⟨m, hm⟩ ⟨m', hm'⟩ ↦ ⟨_, hm.prod hx hm'⟩)
  algebraize [f.hom.hom.toRingHom]
  have : Module.FaithfullyFlat A.obj B.obj := hf'
  have : IsScalarTower k A.obj B.obj := .of_algebraMap_eq fun x ↦ (f.hom.hom.commutes x).symm
  have : Algebra.FiniteType k (B.obj ⊗[A.obj] B.obj) :=
    .trans (S := B.obj) inferInstance inferInstance
  let p : B ⟶ FGAlgCat.of k (B.obj ⊗[A.obj] B.obj) :=
    ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)
  let q : B ⟶ FGAlgCat.of k (B.obj ⊗[A.obj] B.obj) :=
    ObjectProperty.homMk (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k))
  have h1 : f ≫ p = f ≫ q := by
    ext x
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (A := B.obj) (B := B.obj) x
  have h2 : p.hom.hom (m : B.obj) = q.hom.hom (m : B.obj) := by
    refine eq_of_forall_eq ((etaleTopology k).pullback_stable (f ≫ p).op hS) fun E g hg ↦ ?_
    have h3 : f ≫ p ≫ g = f ≫ q ≫ g := by simp only [← Category.assoc, h1]
    have h4 : S (f ≫ p ≫ g).op := by simpa using hg
    exact congr_arg Units.val ((hm (p ≫ g) h4).trans
      ((eq_of_eq x h3 h4).trans (hm (q ≫ g) (h3 ▸ h4)).symm))
  obtain ⟨a, ha⟩ := Algebra.TensorProduct.mem_range_algebraMap_of_tmul_one_eq h2
  obtain ⟨a, rfl⟩ := isUnit_of_map_unit (algebraMap A.obj B.obj) a (ha ▸ m.isUnit)
  refine ⟨a, fun D g hg ↦ ?_⟩
  obtain ⟨D', f', g', h3, -, h4, -⟩ := exists_baseChange f g hf
  refine Units.ext ((h4 hf').injective ?_)
  have h5 : S (f ≫ g').op := h3 ▸ S.downward_closed hg f'.op
  have h6 := (hx g hg f').trans ((eq_of_eq x h3 _).trans (hm g' h5).symm)
  have h7 : f'.hom.hom (g.hom.hom a) = g'.hom.hom (f.hom.hom a) :=
    congr_arg (fun f : A ⟶ D' ↦ f.hom.hom (a : A.obj)) h3
  exact h7.trans ((congr_arg g'.hom.hom ha).trans (congr_arg Units.val h6).symm)

end StatementNotions.EtaleCohomology
