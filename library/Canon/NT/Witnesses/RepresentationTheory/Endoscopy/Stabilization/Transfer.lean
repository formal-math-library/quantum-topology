import Canon.RepresentationTheory.Endoscopy.Stabilization.Transfer
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Topology.Connected.Clopen

universe u

open CategoryTheory AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace NT.Witnesses.RepresentationTheory.Endoscopy.Stabilization.Transfer

section Helpers

variable (k : Type u) [CommRing k]

/-- The trivial group functor `R ↦ 1` over `k`. -/
def trivialGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of PUnit.{u + 1})

/-- `Spec k` corepresents the trivial group: `Hom_k(k, R)` is a point. -/
def trivialGroupCorep :
    (trivialGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{u + 1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : (trivialGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (trivialGroupCorep k).isCorepresentable

/-- The unit morphism `1 → G`. -/
def unitHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : trivialGroup k ⟶ G where
  app R := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [trivialGroup]

/-- Every `k`-algebra map into `O(1) ≅ k` is surjective. -/
theorem surjective_hom_ringOfFunctions_trivialGroup {A : CommAlgCat.{u} k}
    (f : A ⟶ ringOfFunctions (trivialGroup k ⋙ forget GrpCat)) : Function.Surjective f.hom := by
  intro b
  let e := (trivialGroupCorep k).isoCoreprX
  refine ⟨algebraMap k A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

/-- The unit `1 → G` is a closed embedding: `O(G) → O(1) = k` is surjective. -/
theorem isClosedEmbedding_unitHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (unitHom k G) :=
  surjective_hom_ringOfFunctions_trivialGroup k _

variable {k}

/-- The comorphism of a composite is the composite of the comorphisms. -/
theorem comorphism_comp {H G G' : CommAlgCat.{u} k ⥤ Type u} [H.IsCorepresentable]
    [G.IsCorepresentable] [G'.IsCorepresentable] (f : H ⟶ G) (g : G ⟶ G') :
    comorphism (f ≫ g) = comorphism g ≫ comorphism f := by
  rw [comorphism, comorphism, comorphism, Functor.CorepresentableBy.homEquiv_symm_comp]
  congr 1
  have h1 : G.corepresentableBy.homEquiv (comorphism f) = f.app _ H.coreprx :=
    G.corepresentableBy.homEquiv.apply_symm_apply _
  have h2 : G.corepresentableBy.homEquiv (comorphism f) = G.map (comorphism f) G.coreprx := by
    rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
  rw [← NatTrans.naturality_apply g]
  change _ = g.app _ (G.map (comorphism f) G.coreprx)
  rw [← h2, h1]
  rfl

/-- The comorphism of the identity is the identity. -/
theorem comorphism_id {G : CommAlgCat.{u} k ⥤ Type u} [G.IsCorepresentable] :
    comorphism (𝟙 G) = 𝟙 _ :=
  G.corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)

/-- The identity of an affine group scheme is a closed embedding. -/
theorem isClosedEmbedding_id (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (𝟙 G) := by
  have h : comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat)) = 𝟙 _ := by
    exact (G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm_apply_apply (𝟙 _)
  intro b
  exact ⟨b, by rw [h]; rfl⟩

/-- A morphism with a retraction is a closed embedding: its comorphism has a section. -/
theorem isClosedEmbedding_of_comp_eq_id {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    [(H ⋙ forget GrpCat).IsCorepresentable] [(G ⋙ forget GrpCat).IsCorepresentable]
    (f : H ⟶ G) (g : G ⟶ H) (h : f ≫ g = 𝟙 H) : IsClosedEmbedding f := by
  have key : comorphism (Functor.whiskerRight g (forget GrpCat)) ≫
      comorphism (Functor.whiskerRight f (forget GrpCat)) = 𝟙 _ := by
    rw [← comorphism_comp, ← Functor.whiskerRight_comp, h, Functor.whiskerRight_id',
      comorphism_id]
  intro b
  exact ⟨(comorphism (Functor.whiskerRight g (forget GrpCat))).hom b,
    congrArg (fun φ => φ.hom b) key⟩

variable (K : Type u) [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

/-- The trivial group `Spec K` is an algebraic group. -/
theorem isAlgebraicGroup_trivialGroup : IsAlgebraicGroup (trivialGroup K) :=
  Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K K))
    (CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX)

/-- The trivial group over a field is smooth. -/
theorem isSmooth_trivialGroup : IsSmooth (trivialGroup K) := by
  refine ⟨isAlgebraicGroup_trivialGroup K, ?_⟩
  have : Algebra.IsGeometricallyReduced K K := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.rid K K (AlgebraicClosure K))
      (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).injective
  let e := CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

/-- The trivial group over a field is connected (`Spec K` is a point). -/
theorem isConnected_trivialGroup : IsConnected (trivialGroup K) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (trivialGroupCorep K).isoCoreprX).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum K) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  exact e.connectedSpace_iff.mp this

/-- A smooth connected `G` as a smooth connected normal subgroup of itself. -/
def selfSubgroup (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
    (hs : IsSmooth G) (hc : IsConnected G) : SmoothConnectedNormalSubgroup G where
  group := G
  ι := 𝟙 G
  isClosedEmbedding := isClosedEmbedding_id G
  isSmooth := hs
  isConnected := hc
  normal R := by
    have : ((𝟙 G : G ⟶ G).app R).hom.range = ⊤ :=
      MonoidHom.range_eq_top.mpr fun x => ⟨x, rfl⟩
    rw [this]
    infer_instance

/-- A smooth algebraic group has reduced ring of functions. -/
theorem isReduced_of_isSmooth (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (h : IsSmooth G) :
    IsReduced (ringOfFunctions (C := CommAlgCat.{u} K) (G ⋙ forget GrpCat)) :=
  haveI := h.2
  Algebra.isReduced_of_isGeometricallyReduced K

/-- A ring map out of a field kills only `0`. -/
theorem eq_zero_of_map_eq_zero_of_isField {R S F : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    [FunLike F R S] [RingHomClass F R S] (hR : IsField R) (g : F) {y : R} (h : g y = 0) :
    y = 0 := by
  by_contra hy
  obtain ⟨z, hz⟩ := hR.mul_inv_cancel hy
  have := congrArg g hz
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

/-- A reduced finite-type `K`-algebra with connected spectrum, finitely many `K̄`-points and a
`K`-point `e` is `K` itself: every `a` equals `e a`. -/
theorem eq_algebraMap_of_finite_algHom {A : Type u} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [_root_.IsReduced A] [PreconnectedSpace (PrimeSpectrum A)]
    [Finite (A →ₐ[K] AlgebraicClosure K)] (e : A →ₐ[K] K) (a : A) :
    a = algebraMap K A (e a) := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  let f : ↥(closedPoints (PrimeSpectrum A)) → (A →ₐ[K] AlgebraicClosure K) := fun p =>
    haveI : p.1.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.2
    haveI : Module.Finite K (A ⧸ p.1.asIdeal) := by
      let := Ideal.Quotient.field p.1.asIdeal
      have : Algebra.FiniteType K (A ⧸ p.1.asIdeal) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K p.1.asIdeal)
          Ideal.Quotient.mk_surjective
      exact finite_of_finite_type_of_isJacobsonRing K (A ⧸ p.1.asIdeal)
    (IsAlgClosed.lift (R := K) (S := A ⧸ p.1.asIdeal)).comp (Ideal.Quotient.mkₐ K _)
  have hf : ∀ p x, f p x = 0 ↔ x ∈ p.1.asIdeal := fun p x => by
    have : p.1.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp p.2
    simp only [f, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hF := (Ideal.Quotient.maximal_ideal_iff_isField_quotient p.1.asIdeal).mp inferInstance
    exact ⟨fun h => eq_zero_of_map_eq_zero_of_isField hF _ h, fun h => by rw [h, map_zero]⟩
  have hinj : Function.Injective f := fun p q h => Subtype.ext <| PrimeSpectrum.ext <|
    Ideal.ext fun x => by rw [← hf, ← hf, h]
  have := Finite.of_injective f hinj
  have := JacobsonSpace.discreteTopology (Set.toFinite (closedPoints (PrimeSpectrum A)))
  have hP : ∀ J : Ideal A, J.IsPrime → RingHom.ker e ≤ J := fun J hJ => by
    have : (⟨J, hJ⟩ : PrimeSpectrum A) = ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ :=
      isPreconnected_univ.subsingleton trivial trivial
    rw [show J = RingHom.ker e from congrArg PrimeSpectrum.asIdeal this]
  have hb : IsNilpotent (a - algebraMap K A (e a)) := nilpotent_iff_mem_prime.mpr fun J hJ =>
    hP J hJ (by simp only [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self])
  exact sub_eq_zero.mp (IsReduced.eq_zero _ hb)

end Helpers

section GmSq

variable (K : Type u) [Field K]

/-- The projection `p : 𝔾_m² → 𝔾_m`, `(a, b) ↦ a`. -/
def projFst : splitTorus K 2 ⟶ splitTorus K 1 where
  app _ := GrpCat.ofHom
    { toFun := fun t _ => t 0, map_one' := rfl, map_mul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- The retraction `𝔾_m² → 𝔾_m`, `(a, b) ↦ b`, of the inclusion of `1 × 𝔾_m`. -/
def projSnd : splitTorus K 2 ⟶ splitTorus K 1 where
  app _ := GrpCat.ofHom
    { toFun := fun t _ => t 1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

/-- `b ↦ (1, b)` on points. -/
def inclSndHom (M : Type u) [Monoid M] : (Fin 1 → M) →* (Fin 2 → M) :=
  (MonoidHom.mulSingle (fun _ : Fin 2 => M) 1).comp (Pi.evalMonoidHom (fun _ : Fin 1 => M) 0)

theorem inclSndHom_zero {M : Type u} [Monoid M] (t : Fin 1 → M) : inclSndHom M t 0 = 1 :=
  Pi.mulSingle_eq_of_ne (M := fun _ : Fin 2 => M) (i := 0) (i' := 1) (by decide) (t 0)

theorem inclSndHom_one {M : Type u} [Monoid M] (t : Fin 1 → M) : inclSndHom M t 1 = t 0 :=
  Pi.mulSingle_eq_same (M := fun _ : Fin 2 => M) 1 _

theorem inclSndHom_comp {M N : Type u} [Monoid M] [Monoid N] (f : M →* N) (t : Fin 1 → M) :
    inclSndHom N (f ∘ t) = f ∘ inclSndHom M t :=
  funext <| Fin.forall_fin_two.mpr
    ⟨by simp only [Function.comp_apply, inclSndHom_zero, map_one],
      by simp only [Function.comp_apply, inclSndHom_one]⟩

/-- The inclusion `𝔾_m → 𝔾_m²`, `b ↦ (1, b)`, of the kernel `C̃' = 1 × 𝔾_m`. -/
def inclSnd : splitTorus K 1 ⟶ splitTorus K 2 where
  app R := GrpCat.ofHom (inclSndHom (R : Type u)ˣ)
  naturality R S φ := by
    ext t
    exact inclSndHom_comp (Units.map (φ.hom : R →* S)) t

theorem inclSnd_app_zero (R : CommAlgCat.{u} K) (t : (splitTorus K 1).obj R) :
    ((inclSnd K).app R).hom t 0 = 1 :=
  inclSndHom_zero (M := (R : Type u)ˣ) t

theorem inclSnd_app_one (R : CommAlgCat.{u} K) (t : (splitTorus K 1).obj R) :
    ((inclSnd K).app R).hom t 1 = t 0 :=
  inclSndHom_one (M := (R : Type u)ˣ) t

theorem inclSnd_comp_projSnd : inclSnd K ≫ projSnd K = 𝟙 _ := by
  ext R t
  funext i
  fin_cases i
  exact inclSnd_app_one K R t

/-- `1 × 𝔾_m ⊆ 𝔾_m²` as a closed subgroup (it has the retraction `(a, b) ↦ b`). -/
def kernelTorus : ClosedSubgroup (splitTorus K 2) where
  group := splitTorus K 1
  ι := inclSnd K
  isClosedEmbedding := isClosedEmbedding_of_comp_eq_id _ _ (inclSnd_comp_projSnd K)

/-- `𝔾_m` is a torus of rank `1` (split already over `K`). -/
theorem isTorus_splitTorus_one : IsTorus (splitTorus K 1) :=
  ⟨1, ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)⟩⟩

/-- `p = (a, b) ↦ a` is surjective on points (split by `a ↦ (a, 1)`). -/
theorem projFst_surjective (R : CommAlgCat.{u} K) : Function.Surjective ((projFst K).app R).hom :=
  fun y => ⟨fun _ => y 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

/-- `ker p = 1 × 𝔾_m` on `R`-points. -/
theorem ker_projFst (R : CommAlgCat.{u} K) :
    ((projFst K).app R).hom.ker = ((kernelTorus K).ι.app R).hom.range := by
  ext t
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro h
    have h0 : t 0 = 1 := congrFun h 0
    refine ⟨fun _ => t 1, funext fun i => ?_⟩
    fin_cases i
    · exact (inclSnd_app_zero K R _).trans h0.symm
    · exact inclSnd_app_one K R _
  · rintro ⟨s, rfl⟩
    funext i
    exact inclSnd_app_zero K R s

/-- Every point of `𝔾_m²` is central: `𝔾_m²` is commutative. -/
theorem range_le_center (R : CommAlgCat.{u} K) :
    ((kernelTorus K).ι.app R).hom.range ≤ AlgebraicGroup.center (splitTorus K 2) R :=
  fun _ _ => ⟨trivial, fun _ _ _ _ => funext fun _ => mul_comm _ _⟩

/-- The commutator subgroup of the commutative group `𝔾_m²(R)` is trivial. -/
theorem commutator_splitTorus (R : CommAlgCat.{u} K) :
    commutator ((splitTorus K 2).obj R) = ⊥ := by
  rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro x _ y _
  exact funext fun _ => mul_comm _ _

/-- `1 → 𝔾_m²` is the derived subgroup: `[𝔾_m²(K̄), 𝔾_m²(K̄)] = 1`. -/
theorem isDerivedSubgroup_unitHom : IsDerivedSubgroup (unitHom K (splitTorus K 2)) :=
  ⟨isClosedEmbedding_unitHom K _, isSmooth_trivialGroup K, by
    rw [commutator_splitTorus]
    exact MonoidHom.range_one⟩

end GmSq

end NT.Witnesses.RepresentationTheory.Endoscopy.Stabilization.Transfer
