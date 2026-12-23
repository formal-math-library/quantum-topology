import Canon.NumberTheory.Automorphic.LGroup.Parameter.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

noncomputable section

open HopfAlgebra LanglandsDual

namespace LGroupParameterBasicSanity

section Frob

variable {F Fs : Type*} [Field F] [Field Fs] [Algebra F Fs] (B : ValuationSubring Fs)

/-- Characterisation (residue-field form): `g` is a geometric Frobenius at `B` iff it inverts the
arithmetic Frobenius on the residue field, `g • x^q = x` for every `x ∈ k(B)`, `q = #k(v)`.
Catalogue: rt-def-geometric-frobenius-2. -/
theorem isGeomFrobAt_iff_residue (g : B.decompositionSubgroup F) :
    B.IsGeomFrobAt g ↔ ∀ x : IsLocalRing.ResidueField B,
      g • x ^ Nat.card (IsLocalRing.ResidueField (B.comap (algebraMap F Fs))) = x := by
  constructor
  · rintro ⟨_, h⟩ x
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    rw [← h b, ← IsLocalRing.ResidueField.residue_smul]
    exact congrArg _ (smul_inv_smul g b)
  · intro h
    refine ⟨g.2, fun b => ?_⟩
    rw [IsLocalRing.ResidueField.residue_smul, inv_smul_eq_iff]
    exact (h _).symm

/-- Characterisation: `g` is a geometric Frobenius at `B` iff `g⁻¹` is the arithmetic Frobenius,
`g⁻¹ • x = x^q` on `k(B)`.
Catalogue: rt-def-geometric-frobenius-2. -/
theorem isGeomFrobAt_iff_inv (g : B.decompositionSubgroup F) :
    B.IsGeomFrobAt g ↔ ∀ x : IsLocalRing.ResidueField B,
      g⁻¹ • x = x ^ Nat.card (IsLocalRing.ResidueField (B.comap (algebraMap F Fs))) := by
  rw [isGeomFrobAt_iff_residue]
  constructor
  · intro h x
    have := congrArg (g⁻¹ • ·) (h x)
    simpa only [smul_pow', inv_smul_smul] using this.symm
  · intro h x
    rw [← h x, smul_inv_smul]

/-- Characterisation: two geometric Frobenius elements at `B` differ by an inertia element.
Catalogue: rt-def-geometric-frobenius-2. -/
theorem mul_inv_mem_inertia {g g' : B.decompositionSubgroup F} (hg : B.IsGeomFrobAt g)
    (hg' : B.IsGeomFrobAt g') : g' * g⁻¹ ∈ B.inertiaSubgroup F := by
  rw [isGeomFrobAt_iff_inv] at hg hg'
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  refine RingEquiv.ext fun x => ?_
  change (g' * g⁻¹) • x = x
  rw [mul_smul, hg x, ← hg' x, smul_inv_smul]

/-- Agreement with the library's geometric Frobenius `ValuationSubring.IsGeomFrobenius`
(`Canon.NumberTheory.GaloisRepresentation.AdicLocalSystem`, rt-def-frobenius-conjugacy-class):
`IsGeomFrobAt` is its alias on the decomposition group.
Catalogue: rt-def-geometric-frobenius-2. -/
theorem isGeomFrobAt_iff_isGeomFrobenius (g : B.decompositionSubgroup F) :
    B.IsGeomFrobAt g ↔ B.IsGeomFrobenius (g : Fs ≃ₐ[F] Fs) :=
  Iff.rfl

/-- Degenerate: if the residue field `k(v)` is infinite there is no geometric Frobenius at `B`.
Catalogue: rt-def-geometric-frobenius-2. -/
theorem not_isGeomFrobAt_of_infinite
    [Infinite (IsLocalRing.ResidueField (B.comap (algebraMap F Fs)))]
    (g : B.decompositionSubgroup F) : ¬ B.IsGeomFrobAt g := by
  intro h
  have := (isGeomFrobAt_iff_residue B g).mp h 0
  rw [Nat.card_eq_zero_of_infinite, pow_zero, smul_one] at this
  exact one_ne_zero this

end Frob

section Galois

variable {F Fs : Type*} [Field F] [Field Fs] [Algebra F Fs] {M : Type*} [Monoid M]

/-- Degenerate: the trivial homomorphism is unramified at every place (including places with no
place of `Fs` above them).
Catalogue: rt-def-l-parameter. -/
theorem isUnramifiedAt_one (v : ValuationSubring F) :
    IsUnramifiedAt (1 : (Fs ≃ₐ[F] Fs) →* M) v :=
  fun _ _ _ _ => rfl

/-- Agreement with the library's `MonoidHom.IsUnramifiedAt` (`…AdicLocalSystem`): unramified at
`v` is unramified at every place of `Fs` over `v`.
Catalogue: rt-def-l-parameter. -/
theorem isUnramifiedAt_iff (σ : (Fs ≃ₐ[F] Fs) →* M) (v : ValuationSubring F) :
    IsUnramifiedAt σ v ↔
      ∀ B : ValuationSubring Fs, B.comap (algebraMap F Fs) = v → σ.IsUnramifiedAt B :=
  Iff.rfl

/-- Characterisation: the Frobenius set of the identity consists of the geometric Frobenius
elements at the places over `v`.
Catalogue: rt-def-l-parameter. -/
theorem mem_frobeniusSet_id {v : ValuationSubring F} {g : Fs ≃ₐ[F] Fs} :
    g ∈ frobeniusSet (MonoidHom.id _) v ↔ ∃ (B : ValuationSubring Fs)
      (hg : g ∈ B.decompositionSubgroup F),
        B.comap (algebraMap F Fs) = v ∧ B.IsGeomFrobAt ⟨g, hg⟩ := by
  constructor
  · rintro ⟨B, g', hB, hg', rfl⟩
    exact ⟨B, g'.2, hB, hg'⟩
  · rintro ⟨B, hg, hB, hfr⟩
    exact ⟨B, ⟨g, hg⟩, hB, hfr, rfl⟩

/-- Characterisation: `σ(Fr_v)` is the image under `σ` of the Frobenius elements at `v`.
Catalogue: rt-def-l-parameter. -/
theorem frobeniusSet_eq_image (σ : (Fs ≃ₐ[F] Fs) →* M) (v : ValuationSubring F) :
    frobeniusSet σ v = σ '' frobeniusSet (MonoidHom.id _) v := by
  ext m
  constructor
  · rintro ⟨B, g, hB, hg, rfl⟩
    exact ⟨g, ⟨B, g, hB, hg, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨B, g, hB, hg, rfl⟩, rfl⟩
    exact ⟨B, g, hB, hg, rfl⟩

variable {E : Type} [Field E] [TopologicalSpace E] {Hv : Type} [CommRing Hv] [HopfAlgebra E Hv]

/-- Characterisation: a map into `Ǧ(E)` is continuous iff every coordinate `x ↦ f(x)(h)` is.
Catalogue: rt-def-l-parameter. -/
theorem continuous_pointsTopology_iff {X : Type*} [TopologicalSpace X] (f : X → Points E Hv E) :
    @Continuous _ _ _ (pointsTopology E Hv) f ↔
      ∀ h : Hv, Continuous fun x => (f x : WithConv (Hv →ₐ[E] E)).ofConv h := by
  rw [pointsTopology, continuous_induced_rng, continuous_pi_iff]
  rfl

/-- Degenerate: the trivial homomorphism is an L-parameter.
Catalogue: rt-def-l-parameter. -/
theorem nonempty_lParameter : Nonempty (LParameter E Hv F Fs) :=
  ⟨{ toHom := 1
     continuous := by
       let _ := pointsTopology E Hv
       exact continuous_const
     finite_ramified := Set.finite_empty.subset fun v hv => hv (isUnramifiedAt_one v) }⟩

/-- An L-parameter is unramified somewhere when `F` has infinitely many places.
Catalogue: rt-def-l-parameter. -/
theorem LParameter.exists_isUnramifiedAt [Infinite (ValuationSubring F)]
    (σ : LParameter E Hv F Fs) : ∃ v, IsUnramifiedAt σ.toHom v := by
  by_contra h
  simp only [not_exists] at h
  exact Set.infinite_univ (σ.finite_ramified.subset fun v _ => h v)

end Galois

section Tame

variable {E : Type} [Field E] {Hv : Type} [CommRing Hv] [HopfAlgebra E Hv]

/-- The right translation by `1` is the identity (counit law).
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
theorem rightTranslation_one : rightTranslation (1 : Points E Hv E) = LinearMap.id := by
  refine LinearMap.ext fun f => ?_
  change TensorProduct.rid E Hv (Coalgebra.counit.lTensor Hv (Coalgebra.comul f)) = f
  rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

/-- Degenerate: `1 ∈ Ǧ(E)` is unipotent.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
theorem isUnipotentPoint_one : IsUnipotentPoint (1 : Points E Hv E) := by
  rw [IsUnipotentPoint, rightTranslation_one, eq_top_iff]
  intro f _
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1, by
    simp only [one_smul, pow_one, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
      Module.End.one_apply, sub_self]⟩

/-- Degenerate: `1 ∈ Ǧ(E)` is semisimple.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
theorem isSemisimplePoint_one : IsSemisimplePoint (1 : Points E Hv E) := by
  rw [IsSemisimplePoint, rightTranslation_one]
  exact Module.End.isSemisimple_id

/-- Degenerate: the trivial pair `(γ, N) = (1, 1)` is an admissible tame parameter for every `q`.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
theorem nonempty_admissibleTameParameter (q : ℕ) : Nonempty (AdmissibleTameParameter E Hv q) :=
  ⟨⟨1, 1, by simp only [mul_one, inv_one, one_pow], isSemisimplePoint_one, isUnipotentPoint_one⟩⟩

/-- Characterisation: Frobenius acts on monodromy by `γ(·)γ⁻¹`, so `γ⁻¹ N^q γ = N`.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
theorem AdmissibleTameParameter.inv_conj_pow {q : ℕ} (φ : AdmissibleTameParameter E Hv q) :
    φ.frob⁻¹ * φ.monodromy ^ q * φ.frob = φ.monodromy := by
  rw [← φ.conj_eq]
  group

/-- Characterisation: for commutative `Ǧ` (a torus) the relation forces `N^(q-1) = 1`.
Catalogue: rt-def-admissible-tamely-ramified-homomorphism. -/
theorem AdmissibleTameParameter.pow_pred_eq_one_of_comm {q : ℕ} (hq : 1 ≤ q)
    (hcomm : ∀ a b : Points E Hv E, a * b = b * a) (φ : AdmissibleTameParameter E Hv q) :
    φ.monodromy ^ (q - 1) = 1 := by
  have h := φ.conj_eq
  rw [hcomm φ.frob φ.monodromy, mul_assoc, mul_inv_cancel, mul_one] at h
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have h' : 1 * φ.monodromy = φ.monodromy ^ k * φ.monodromy := by
    rw [one_mul, ← pow_succ]
    exact h
  simpa only [add_tsub_cancel_right] using (mul_right_cancel h').symm

end Tame

section Component

variable {E : Type} [Field E] {Hv : Type} [CommRing Hv] [HopfAlgebra E Hv]

/-- The Zariski topology on `Ǧ(E)` is coarser than the topology of `E` (for `E` with closed points):
its basic opens `{g | g(f) ≠ 0}` are open.
Catalogue: rt-def-component-group-centralizer. -/
theorem continuous_id_pointsTopology_pointsZariski [TopologicalSpace E] [T1Space E] :
    @Continuous _ _ (pointsTopology E Hv) (pointsZariski E Hv) id := by
  let _ := pointsTopology E Hv
  rw [pointsZariski, continuous_induced_rng,
    PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨f, rfl⟩
  have hc : Continuous fun g : Points E Hv E => (g : WithConv (Hv →ₐ[E] E)).ofConv f :=
    (continuous_pointsTopology_iff id).mp continuous_id f
  convert (isOpen_compl_singleton (x := (0 : E))).preimage hc using 1
  ext g
  simp only [CompTriple.comp_eq, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.preimage_compl,
    Set.mem_compl_iff, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
    SetLike.mem_coe, RingHom.mem_ker, Set.mem_singleton_iff]

/-- Characterisation: elements of the identity component of `Z(γ, N)` are trivial in `C(γ, N)`.
Catalogue: rt-def-component-group-centralizer. -/
theorem componentGroup_mk_eq_one [IsAlgClosed E] (γ N : Points E Hv E)
    (z : Subgroup.centralizer ({γ, N} : Set (Points E Hv E)))
    (hz : (z : Points E Hv E) ∈ @connectedComponentIn _ (pointsZariski E Hv)
      (Subgroup.centralizer {γ, N} : Set (Points E Hv E)) 1) :
    (z : ComponentGroup E Hv γ N) = 1 :=
  (QuotientGroup.eq_one_iff z).mpr (Subgroup.subset_normalClosure hz)

/-- Degenerate: if the centraliser `Z(γ, N)` is Zariski-connected, `C(γ, N)` is trivial (the case
of `GL_n` in the source).
Catalogue: rt-def-component-group-centralizer. -/
theorem subsingleton_componentGroup_of_isPreconnected [IsAlgClosed E] (γ N : Points E Hv E)
    (h : @IsPreconnected _ (pointsZariski E Hv)
      (Subgroup.centralizer {γ, N} : Set (Points E Hv E))) :
    Subsingleton (ComponentGroup E Hv γ N) := by
  let _ := pointsZariski E Hv
  have hsub : (Subgroup.centralizer {γ, N} : Set (Points E Hv E)) ⊆
      connectedComponentIn (Subgroup.centralizer {γ, N} : Set (Points E Hv E)) 1 :=
    h.subset_connectedComponentIn (Subgroup.one_mem _) le_rfl
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact QuotientGroup.eq.mpr (Subgroup.subset_normalClosure (hsub (a⁻¹ * b).2))

/-- Degenerate: for a connected centraliser every irreducible representation of `C(γ, N)` is an
extra parameter.
Catalogue: rt-def-component-group-centralizer. -/
theorem isComponentGroupParameter_of_isPreconnected [IsAlgClosed E] {γ N : Points E Hv E}
    (h : @IsPreconnected _ (pointsZariski E Hv)
      (Subgroup.centralizer {γ, N} : Set (Points E Hv E)))
    {V : Type*} [AddCommGroup V] [Module E V] (ρ : Representation E (ComponentGroup E Hv γ N) V)
    (hρ : ρ.IsIrreducible) : IsComponentGroupParameter ρ := by
  have := subsingleton_componentGroup_of_isPreconnected γ N h
  exact ⟨hρ, fun z => by rw [Subsingleton.elim (centerToComponentGroup E Hv γ N z) 1, map_one]⟩

/-- Characterisation: an extra parameter is trivial on the image of the centre of `ᴸG`.
Catalogue: rt-def-component-group-centralizer. -/
theorem IsComponentGroupParameter.comp_center [IsAlgClosed E] {γ N : Points E Hv E} {V : Type*}
    [AddCommGroup V] [Module E V] {ρ : Representation E (ComponentGroup E Hv γ N) V}
    (hρ : IsComponentGroupParameter ρ) : ρ.comp (centerToComponentGroup E Hv γ N) = 1 :=
  MonoidHom.ext fun z => hρ.2 z

end Component

section Packet

variable {E : Type} [Field E] {Hv : Type} [CommRing Hv] [HopfAlgebra E Hv] {q : ℕ} {Irr : Type*}
  (rec : Irr → AdmissibleTameParameter E Hv q)

/-- Every representation lies in the packet of its own parameter.
Catalogue: rt-def-l-packet. -/
theorem mem_lPacket_self (π : Irr) : π ∈ LPacket rec (rec π) :=
  ⟨1, by simp only [one_mul, inv_one, mul_one], by simp only [one_mul, inv_one, mul_one]⟩

/-- Test (the `GL_n` case of the source): if `rec` is injective up to `Ǧ(E)`-conjugacy, every
packet of a parameter in the image of `rec` is a singleton.
Catalogue: rt-def-l-packet. -/
theorem lPacket_eq_singleton
    (hinj : ∀ π π' (g : Points E Hv E), g * (rec π).frob * g⁻¹ = (rec π').frob →
      g * (rec π).monodromy * g⁻¹ = (rec π').monodromy → π = π') (π : Irr) :
    LPacket rec (rec π) = {π} := by
  ext π'
  constructor
  · rintro ⟨g, h1, h2⟩
    exact hinj π' π g h1 h2
  · rintro rfl
    exact mem_lPacket_self rec π'

/-- Degenerate: the packet of `φ` is empty iff no `rec π` is `Ǧ(E)`-conjugate to `φ`.
Catalogue: rt-def-l-packet. -/
theorem lPacket_eq_empty_iff (φ : AdmissibleTameParameter E Hv q) :
    LPacket rec φ = ∅ ↔ ∀ (π : Irr) (g : Points E Hv E),
      ¬ (g * (rec π).frob * g⁻¹ = φ.frob ∧ g * (rec π).monodromy * g⁻¹ = φ.monodromy) := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun π => not_exists

/-- Degenerate: with no representations (`Irr` empty) every packet is empty.
Catalogue: rt-def-l-packet. -/
theorem lPacket_eq_empty_of_isEmpty [IsEmpty Irr] (φ : AdmissibleTameParameter E Hv q) :
    LPacket rec φ = ∅ :=
  Set.eq_empty_of_isEmpty _

/-- Packets depend only on the `Ǧ(E)`-conjugacy class of the parameter.
Catalogue: rt-def-l-packet. -/
theorem lPacket_eq_of_conj {φ ψ : AdmissibleTameParameter E Hv q} (g : Points E Hv E)
    (hγ : g * φ.frob * g⁻¹ = ψ.frob) (hN : g * φ.monodromy * g⁻¹ = ψ.monodromy) :
    LPacket rec φ = LPacket rec ψ := by
  have hγ' : φ.frob = g⁻¹ * ψ.frob * g := by rw [← hγ]; group
  have hN' : φ.monodromy = g⁻¹ * ψ.monodromy * g := by rw [← hN]; group
  ext π
  constructor
  · rintro ⟨k, hk1, hk2⟩
    exact ⟨g * k, by rw [← hγ, ← hk1]; group, by rw [← hN, ← hk2]; group⟩
  · rintro ⟨k, hk1, hk2⟩
    exact ⟨g⁻¹ * k, by rw [hγ', ← hk1]; group, by rw [hN', ← hk2]; group⟩

end Packet

section Global

variable {F Fs : Type*} [Field F] [Field Fs] [Algebra F Fs] {E : Type} [Field E]
  [TopologicalSpace E] {Hv : Type} [CommRing Hv] [HopfAlgebra E Hv]

/-- Degenerate: with no automorphic representations (`A` empty) the empty relation is a Langlands
correspondence; totality (`exists_corresponds`) is then vacuous.
Catalogue: rt-def-langlands-correspondence. -/
theorem nonempty_langlandsCorrespondence {A : Type*} [IsEmpty A]
    (hecke : A → ValuationSubring F → ConjClasses (Points E Hv E)) :
    Nonempty (LanglandsCorrespondence E Hv F Fs hecke) :=
  ⟨⟨fun _ _ => False, fun _ _ h => h.elim, isEmptyElim⟩⟩

/-- Totality: every `π` has an L-parameter attached.
Catalogue: rt-def-langlands-correspondence. -/
theorem LanglandsCorrespondence.nonempty_lParameter {A : Type*}
    {hecke : A → ValuationSubring F → ConjClasses (Points E Hv E)}
    (C : LanglandsCorrespondence E Hv F Fs hecke) (π : A) : Nonempty (LParameter E Hv F Fs) :=
  let ⟨σ, _⟩ := C.exists_corresponds π
  ⟨σ⟩

/-- Two parameters attached to the same `π` have conjugate Frobenius elements at almost all places.
Catalogue: rt-def-langlands-correspondence. -/
theorem isConj_of_corresponds {A : Type*}
    {hecke : A → ValuationSubring F → ConjClasses (Points E Hv E)}
    (C : LanglandsCorrespondence E Hv F Fs hecke) {π : A} {σ σ' : LParameter E Hv F Fs}
    (h : C.Corresponds π σ) (h' : C.Corresponds π σ') :
    ∀ᶠ v in Filter.cofinite, ∀ x ∈ frobeniusSet σ.toHom v, ∀ y ∈ frobeniusSet σ'.toHom v,
      IsConj x y :=
  ((C.compatible π σ h).and (C.compatible π σ' h')).mono fun _ hv x hx y hy =>
    ConjClasses.mk_eq_mk_iff_isConj.mp ((hv.1 x hx).trans (hv.2 y hy).symm)

end Global

section Transfer

open SemidirectProduct

variable {F Fs : Type*} [Field F] [Field Fs] [Algebra F Fs] {E : Type} [Field E]
  {Hv : Type} [CommRing Hv] [HopfAlgebra E Hv] {AG : Type*}
  (heckeG : AG → ValuationSubring F → ConjClasses (Points E Hv E))

/-- Test (the source's `H = 1` case): transfer from the trivial group (`Ȟ = Spec E`, `ᴸH = Gal`)
along `h ⋊ g ↦ σ(g)`, with the Hecke class of `H = 1` at `v` the Frobenius class (every geometric
Frobenius over `v` lies in it), is the Langlands compatibility of `σ` with the Hecke classes.
Catalogue: rt-def-langlands-functoriality-principle. -/
theorem isFunctorialTransfer_trivial_iff (σ : (Fs ≃ₐ[F] Fs) →* Points E Hv E)
    (c : ValuationSubring F → ConjClasses
      (SemidirectLGroup (1 : _ →* CategoryTheory.Aut (convPointsFunctor E E)) (.of E E)))
    (hc : ∀ v, ∀ g ∈ frobeniusSet (MonoidHom.id _) v, ConjClasses.mk (inr g) = c v) (πG : AG) :
    IsFunctorialTransfer (σ.comp rightHom) (fun (_ : Unit) => c) heckeG () πG ↔
      ∀ᶠ v in Filter.cofinite, ∀ x ∈ frobeniusSet σ v, ConjClasses.mk x = heckeG πG v := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun v => ?_)
  constructor
  · rintro h x ⟨B, g, hB, hg, rfl⟩
    exact h (inr (g : Fs ≃ₐ[F] Fs)) (hc v _ ⟨B, g, hB, hg, rfl⟩) ⟨B, g, hB, hg, rfl⟩
  · rintro h x - ⟨B, g, hB, hg, hx⟩
    refine h _ ⟨B, g, hB, hg, ?_⟩
    rw [MonoidHom.comp_apply, rightHom_eq_right, ← hx, MonoidHom.id_apply]

/-- Degenerate: transfer along the trivial `φ = 1` holds iff at almost all places at which the
Hecke class of `πH` meets the Frobenius coset, the Hecke class of `πG` is trivial.
Catalogue: rt-def-langlands-functoriality-principle. -/
theorem isFunctorialTransfer_one_iff {Hh : Type} [CommRing Hh] [HopfAlgebra E Hh]
    {act : (Fs ≃ₐ[F] Fs) →* CategoryTheory.Aut (convPointsFunctor E Hh)} {AH : Type*}
    (heckeH : AH → ValuationSubring F → ConjClasses (SemidirectLGroup act (.of E E)))
    (πH : AH) (πG : AG) :
    IsFunctorialTransfer (1 : SemidirectLGroup act (.of E E) →* Points E Hv E) heckeH heckeG πH πG ↔
      ∀ᶠ v in Filter.cofinite, (∃ x : SemidirectLGroup act (.of E E),
        ConjClasses.mk x = heckeH πH v ∧ x.right ∈ frobeniusSet (MonoidHom.id _) v) →
          heckeG πG v = ConjClasses.mk 1 := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun v => ?_)
  constructor
  · rintro h ⟨x, hx, hfr⟩
    exact (h x hx hfr).symm
  · intro h x hx hfr
    exact (h ⟨x, hx, hfr⟩).symm

/-- The trivial action of `Gal(Fs/F)` on `Ȟ` (split `H`): `ᴸH = Ȟ(E) ⋊ Gal` is `Ȟ(E) × Gal`. -/
def splitEquiv {Hh : Type} [CommRing Hh] [HopfAlgebra E Hh] :
    SemidirectLGroup (1 : (Fs ≃ₐ[F] Fs) →* CategoryTheory.Aut (convPointsFunctor E Hh)) (.of E E)
      ≃* Points E Hh E × (Fs ≃ₐ[F] Fs) where
  toFun x := (x.left, x.right)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The split case as the trivial action: for `φ = φ₀ ∘ splitEquiv` with `φ₀ : Ȟ(E) × Gal → Ǧ(E)`,
and Hecke classes of `πH` in `ᴸH` whose Frobenius-coset elements `h ⋊ Fr` are those with `h` in
the `Ȟ(E)`-class `cH πH v`, transfer is: at almost all `v`, `φ₀(h, Fr) ∈ γ_v(πG)` for every
`h ∈ cH πH v` and every geometric Frobenius `Fr` over `v`.
Catalogue: rt-def-langlands-functoriality-principle. -/
theorem isFunctorialTransfer_split_iff {Hh : Type} [CommRing Hh] [HopfAlgebra E Hh] {AH : Type*}
    (φ₀ : Points E Hh E × (Fs ≃ₐ[F] Fs) →* Points E Hv E)
    (heckeH : AH → ValuationSubring F → ConjClasses (SemidirectLGroup
      (1 : (Fs ≃ₐ[F] Fs) →* CategoryTheory.Aut (convPointsFunctor E Hh)) (.of E E)))
    (cH : AH → ValuationSubring F → ConjClasses (Points E Hh E)) (πH : AH)
    (hc : ∀ v h, ∀ fr ∈ frobeniusSet (MonoidHom.id _) v,
      (ConjClasses.mk ⟨h, fr⟩ = heckeH πH v ↔ ConjClasses.mk h = cH πH v)) (πG : AG) :
    IsFunctorialTransfer (φ₀.comp splitEquiv.toMonoidHom) heckeH heckeG πH πG ↔
      ∀ᶠ v in Filter.cofinite, ∀ h, ConjClasses.mk h = cH πH v →
        ∀ fr ∈ frobeniusSet (MonoidHom.id _) v, ConjClasses.mk (φ₀ (h, fr)) = heckeG πG v := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun v => ?_)
  constructor
  · intro H h hh fr hfr
    exact H ⟨h, fr⟩ ((hc v h fr hfr).mpr hh) hfr
  · intro H x hx hfr
    exact H x.left ((hc v x.left x.right hfr).mp hx) x.right hfr

end Transfer

end LGroupParameterBasicSanity
