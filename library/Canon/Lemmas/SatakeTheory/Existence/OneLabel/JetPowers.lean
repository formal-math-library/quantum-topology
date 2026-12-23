import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetPoints
import Canon.Lemmas.SatakeTheory.Existence.QuotientFrames

/-!
# Points of the lattice ambient with several jets

The points of the lattice ambient with `m` jets of changes of coordinate and arcs are those of the
ambient over a smooth domain with universal jets.

## Main definitions and results

* `SatakeTheory.OneLabel.exists_universalJets`: the domain and the jets.
* `SatakeTheory.OneLabel.jetPowersIso`: the points.
* `SatakeTheory.OneLabel.jetPowersIso_projection`, `SatakeTheory.OneLabel.jetPowersIso_discJetAction`:
  the projection and the action of the jets.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement Opposite TensorProduct

namespace SatakeTheory.OneLabel

/-- Some maps from a smooth domain with a rational point are the values of universal ones into such
a domain. -/
theorem exists_universalMaps {k : Type u} [Field k] [IsAlgClosed k] (C : Type u) [CommRing C]
    [Algebra k C] [Algebra.Smooth k C] [IsDomain C] (ε : C →ₐ[k] k) (m : ℕ) :
    ∃ (K : CommAlgCat.{u} k) (i : Fin m → C →ₐ[k] K), Algebra.Smooth k K ∧ IsDomain K ∧
      Nonempty (K →ₐ[k] k) ∧ ∀ (R : Type u) [CommRing R] [Algebra k R],
        Function.Bijective fun (φ : K →ₐ[k] R) a => φ.comp (i a) := by
  induction m with
  | zero =>
    refine ⟨.of k k, Fin.elim0, inferInstance, inferInstance, ⟨AlgHom.id k k⟩, fun R _ _ =>
      ⟨fun φ ψ _ => Subsingleton.elim φ ψ, fun f => ⟨Algebra.ofId k R, Subsingleton.elim _ _⟩⟩⟩
  | succ m ih =>
    obtain ⟨K, i, hs, hd, ⟨η⟩, hi⟩ := ih
    have : Algebra.Smooth k (C ⊗[k] K) := .comp k C _
    refine ⟨.of k (C ⊗[k] K), Fin.cons Algebra.TensorProduct.includeLeft
      fun a => Algebra.TensorProduct.includeRight.comp (i a), this,
      LanglandsSatake.isDomain_tensorProduct C K, ⟨Algebra.TensorProduct.productMap ε η⟩,
      fun R _ _ => ⟨fun φ ψ h => ?_, fun f => ?_⟩⟩
    · refine Algebra.TensorProduct.ext (congrFun h 0) ((hi R).1 (funext fun a => ?_))
      exact congrFun h a.succ
    · obtain ⟨φ, hφ⟩ := (hi R).2 fun a => f a.succ
      refine ⟨Algebra.TensorProduct.productMap (f 0) φ, funext (Fin.cases ?_ fun a => ?_)⟩
      · exact Algebra.TensorProduct.productMap_left _ _
      · exact (AlgHom.ext fun x => by simp).trans (congrFun hφ a)

section Family

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (K : CommAlgCat.{u} k)

/-- The ambient over an algebra, as a scheme over the field. -/
abbrev ambientFamily : Over (Spec (CommRingCat.of k)) :=
  (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj (ρ.latticeAmbient N K)

variable {K} {R S : CommAlgCat.{u} k} (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k)
  (φ : K →ₐ[k] R)

theorem specMap_algebraMap : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k K)) = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
  (Spec.map_comp _ _).symm.trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap)

/-- A point of the ambient and a map to its algebra, as a point of the family. -/
def familyPoint : (algSpec (.of k)).obj (op R) ⟶ ambientFamily ρ N K :=
  Over.homMk ((LanglandsSatake.isPullback_ambientProjection ρ N K).lift x.left
      (Spec.map (CommRingCat.ofHom φ.toRingHom))
      ((Over.w x).trans (specMap_algebraMap φ).symm))
    ((Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) (IsPullback.lift_snd _ _ _ _)).trans
        (specMap_algebraMap φ)))

variable {N}

theorem familyPoint_projection : familyPoint ρ N x φ ≫ ρ.ambientProjection N K = x :=
  Over.OverMorphism.ext (IsPullback.lift_fst _ _ _ _)

theorem familyPoint_hom : (familyPoint ρ N x φ).left ≫ (ρ.latticeAmbient N K).hom =
    Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  IsPullback.lift_snd _ _ _ _

/-- Every point of the family is of this form. -/
theorem exists_familyPoint (y : (algSpec (.of k)).obj (op R) ⟶ ambientFamily ρ N K) :
    ∃ x φ, familyPoint ρ N x φ = y := by
  obtain ⟨f, hf⟩ := Spec.map_surjective (y.left ≫ (ρ.latticeAmbient N K).hom)
  have h : CommRingCat.ofHom (algebraMap k K) ≫ f = CommRingCat.ofHom (algebraMap k R) :=
    Spec.map_injective ((Spec.map_comp _ _).trans
      ((congrArg (· ≫ Spec.map _) hf).trans ((Category.assoc _ _ _).trans (Over.w y))))
  let φ : K →ₐ[k] R := { f.hom with commutes' := fun r => congr($h r) }
  refine ⟨y ≫ ρ.ambientProjection N K, φ, Over.OverMorphism.ext
    ((LanglandsSatake.isPullback_ambientProjection ρ N K).hom_ext ?_ ?_)⟩
  · exact congrArg Over.Hom.left (familyPoint_projection ρ _ φ)
  · exact (familyPoint_hom ρ _ φ).trans hf

theorem map_familyPoint (f : R ⟶ S) : (algSpec (.of k)).map f.op ≫ familyPoint ρ N x φ =
    familyPoint ρ N ((algSpec (.of k)).map f.op ≫ x) (f.hom.comp φ) := by
  refine Over.OverMorphism.ext
    ((LanglandsSatake.isPullback_ambientProjection ρ N K).hom_ext ?_ ?_)
  · refine (congrArg Over.Hom.left ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (familyPoint_projection ρ x φ)))).trans
        (congrArg Over.Hom.left (familyPoint_projection ρ _ _)).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (((algSpec (.of k)).map f.op).left ≫ ·)
      (familyPoint_hom ρ x φ))).trans (Eq.trans ?_ (familyPoint_hom ρ _ _).symm)
    exact (Spec.map_comp _ _).symm

end Family

section Powers

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N M m : ℕ} {K : CommAlgCat.{u} k} {g : Fin m → DiscJet k H K M}
  (hg : ∀ R : CommAlgCat.{u} k, Function.Bijective fun (φ : K →ₐ[k] R) a => DiscJet.map φ (g a))

/-- The map to an algebra that takes universal jets to some jets. -/
def jetValue {R : CommAlgCat.{u} k} (γ : Fin m → DiscJet k H R M) : K →ₐ[k] R :=
  (Equiv.ofBijective _ (hg R)).symm γ

include hg in
theorem map_jetValue {R : CommAlgCat.{u} k} (γ : Fin m → DiscJet k H R M) (a : Fin m) :
    DiscJet.map (jetValue hg γ) (g a) = γ a :=
  congrFun ((Equiv.ofBijective _ (hg R)).apply_symm_apply γ) a

theorem jetValue_map {R : CommAlgCat.{u} k} (φ : K →ₐ[k] R) :
    jetValue hg (fun a => DiscJet.map φ (g a)) = φ :=
  (Equiv.ofBijective _ (hg R)).symm_apply_apply φ

theorem jetValue_comp {R S : CommAlgCat.{u} k} (f : R ⟶ S) (γ : Fin m → DiscJet k H R M) :
    jetValue hg (fun a => DiscJet.map f.hom (γ a)) = f.hom.comp (jetValue hg γ) := by
  rw [← jetValue_map hg (f.hom.comp (jetValue hg γ))]
  exact congrArg (jetValue hg) (funext fun a => by rw [DiscJet.map_comp, map_jetValue])

theorem familyPoint_jetValue_bijective (R : CommAlgCat.{u} k) : Function.Bijective
    fun x : ((algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k) × (Fin m → DiscJet k H R M) =>
      familyPoint ρ N x.1 (jetValue hg x.2) := by
  refine ⟨fun x y (h : familyPoint ρ N x.1 (jetValue hg x.2) =
    familyPoint ρ N y.1 (jetValue hg y.2)) => Prod.ext ?_
      ((Equiv.ofBijective _ (hg R)).symm.injective ?_), fun y => ?_⟩
  · rw [← familyPoint_projection ρ x.1 (jetValue hg x.2), h, familyPoint_projection]
  · have e := familyPoint_hom ρ x.1 (jetValue hg x.2)
    rw [h, familyPoint_hom] at e
    exact AlgHom.coe_ringHom_injective congr(($(Spec.map_injective e)).hom).symm
  · obtain ⟨x, φ, rfl⟩ := exists_familyPoint ρ y
    exact ⟨(x, fun a => DiscJet.map φ (g a)), congrArg (familyPoint ρ N x) (jetValue_map hg φ)⟩

variable {A : ActedFunctor (DiscJet.functor k H M)}
  (θ : A.space ≅ (Scheme.schemePoints (CommRingCat.of k)).obj (ρ.latticeAmbient N k))

/-- For jets acting on the ambient, the points of the ambient with some jets are those of the family
over the algebra of universal jets. -/
def jetPowersIso : actedPowers A m ≅
    (Scheme.schemePoints (CommRingCat.of k)).obj (ambientFamily ρ N K) :=
  NatIso.ofComponents
    (fun R => Equiv.toIso (((θ.app R).toEquiv.prodCongr (Equiv.refl _)).trans
      (Equiv.ofBijective _ (familyPoint_jetValue_bijective hg R))))
    fun {R S} f => by
      ext ⟨x, γ⟩
      have hx : θ.hom.app S (A.space.map f x) = (algSpec (.of k)).map f.op ≫ θ.hom.app R x :=
        NatTrans.naturality_apply θ.hom f x
      exact (congrArg₂ (familyPoint ρ N) hx (jetValue_comp hg f γ)).trans
        (map_familyPoint ρ (θ.hom.app R x) (jetValue hg γ) f).symm

variable {R : CommAlgCat.{u} k} (x : A.space.obj R) (γ : Fin m → DiscJet k H R M)

/-- The point of the ambient among those of the family. -/
theorem jetPowersIso_projection : ((Scheme.schemePoints (CommRingCat.of k)).map
    (ρ.ambientProjection N K)).app R ((jetPowersIso hg θ).hom.app R (x, γ)) = θ.hom.app R x :=
  familyPoint_projection ρ _ _

/-- **The jets of the family move the point.** -/
theorem jetPowersIso_discJetAction (h : 2 * N ≤ M) (hA : ∀ (γ : DiscJet k H R M),
      θ.hom.app R (A.act R γ x) =
        (ρ.discJetPoints N).act R (DiscJet.truncate h γ) (θ.hom.app R x)) (a : Fin m) :
    ((Scheme.schemePoints (CommRingCat.of k)).map
      (ρ.discJetAction N (DiscJet.truncate h (g a)))).app R ((jetPowersIso hg θ).hom.app R (x, γ)) =
        θ.hom.app R (A.act R (γ a) x) := by
  refine (ρ.comp_discJetAction (DiscJet.truncate h (g a)) (jetValue hg γ)
    (familyPoint ρ N (θ.hom.app R x) (jetValue hg γ)) (familyPoint_hom ρ _ _)).trans
      ((congrArg₂ (fun (γ : DiscJet k H R (2 * N)) y => (ρ.discJetPoints N).act R γ y) ?_
        (familyPoint_projection ρ _ _)).trans (hA _).symm)
  rw [← DiscJet.truncate_map, map_jetValue]

end Powers

/-- **Tuples of jets are the values of universal ones over a smooth domain.** -/
theorem exists_universalJets (k H : Type u) [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.Smooth k H] [IsDomain H] (M m : ℕ) :
    ∃ (K : CommAlgCat.{u} k) (g : Fin m → DiscJet k H K M), Algebra.Smooth k K ∧
      IsDomain K ∧ Nonempty (K →ₐ[k] k) ∧ ∀ R : CommAlgCat.{u} k,
        Function.Bijective fun (φ : K →ₐ[k] R) a => DiscJet.map φ (g a) := by
  have := DiscJet.smooth_coordRing k H M
  have := DiscJet.isDomain_coordRing k H M
  obtain ⟨ε, -⟩ := (DiscJet.map_universal_bijective k H M).2 (1 : DiscJet k H k M)
  obtain ⟨K, i, hs, hd, hε, hi⟩ := exists_universalMaps (DiscJet.CoordRing k H M) ε m
  refine ⟨K, fun a => DiscJet.map (i a) (DiscJet.universal k H M), hs, hd, hε, fun R => ?_⟩
  have h := (Function.Bijective.piMap fun _ : Fin m =>
    DiscJet.map_universal_bijective k H M (R := R)).comp (hi R)
  have e : (fun (φ : K →ₐ[k] R) a => DiscJet.map (φ.comp (i a)) (DiscJet.universal k H M)) =
      fun φ a => DiscJet.map φ (DiscJet.map (i a) (DiscJet.universal k H M)) :=
    funext fun φ => funext fun a => DiscJet.map_comp (i a) φ _
  exact e ▸ h

end SatakeTheory.OneLabel

end
