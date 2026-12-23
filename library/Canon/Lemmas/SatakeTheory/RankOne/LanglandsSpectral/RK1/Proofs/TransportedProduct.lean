import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TrivialisationPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.Proofs.PairTorsors
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianTransport.TrivialisedFamilies

/-!
# The transported torsors take sums to products

A torsor on `A × V` with an addition and a formal section gives torsors at the pairs of a point
of `V` and a point of `A` over the reduced quotient.  Where the torsors at two such pairs are
trivialised, so is the one at their sum, by the sum of the two points, and the elements comparing
the trivialisations multiply.  As the trivialised pairs are étale locally all of them, the family
of torsors takes the addition of `A` to the operation of the classifying stack.

Original citation: Mazur, Messing, Universal extensions and one dimensional crystalline cohomology.
See more: Cais, Canonical extensions of Néron models of Jacobians, arXiv:0909.1849, Section 2,
(2.1)–(2.2) and Proposition 2.2; Anschütz, Lecture notes on étale cohomology, Definition 4.38.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_pairTorsorsMap_mul`: the family is additive.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat DeRhamCrystal SatakeTheory.RankOne.DeRhamCrystal
  HopfAlgebra
open HopfAlgebra.AffineTorsor SatakeTheory.RankOne.HopfAlgebra.AffineTorsor
open SatakeTheory.RankOne.LanglandsStatement.RankOne
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open SatakeTheory.RankOne.LanglandsStatement.CentralTwistFixtures
open scoped MonObj

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- The nerve of a composite of functors followed by a map. -/
theorem nerveMap_comp_comp {C D D' : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    [Category.{u} D'] (F : C ⥤ D) (G : D ⥤ D') {E : SSet.{u + 1}} (ξ : nerve D' ⟶ E) :
    nerveMap (F ⋙ G) ≫ ξ = nerveMap F ≫ nerveMap G ≫ ξ :=
  rfl

section PairMap

variable {V A A' : Over (Spec (CommRingCat.of k))}

/-- The map of pairs given by a morphism applied to the second points. -/
def pairMap (f : A ⟶ A') : PairPoints V A ⥤ PairPoints V A' :=
  CategoryOfElements.map (Functor.whiskerLeft (CategoryOfElements.π _)
    (Functor.whiskerLeft (discreteReduction k)
      ((Scheme.schemePoints (CommRingCat.of k)).map f)))

/-- The pairs as a prestack on algebras. -/
def pairPrestack (V A : Over (Spec (CommRingCat.of k))) : ClassicalPrestack k :=
  ClassicalPrestack.elementsPrestack
    (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj V))
    (CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj V) ⋙
      discreteReduction k ⋙ (Scheme.schemePoints (CommRingCat.of k)).obj A)

end PairMap

section Local

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A torsor is trivial over every algebra that receives one over which the torsor it comes
from is trivial. -/
theorem exists_trivialisation_of_factor {a b : LocallyTrivialTorsor k H} (m : a ⟶ b)
    {S : Type u} [CommRing S] [Algebra k S] {f : a.base →ₐ[k] S} {U : AffineTorsor k H S}
    (u : AffineTorsor.Hom f a.torsor U)
    (v : AffineTorsor.Hom (Algebra.ofId k S) (unit k H) U) (g : S →ₐ[k] b.base)
    (hg : ∀ x, m.base.hom x = g (f x)) : Nonempty b.Trivialisations :=
  exists_trivialisation_of_hom ((U.baseChangeHom g).comp u hg) m.map
    ((U.baseChangeHom g).mapTrivialisation v)

/-- An étale covering of the algebra of a point lifts to one that trivialises a family of torsors
at the point. -/
theorem exists_trivialising_covering (X : ClassicalPrestack k)
    (P : X.toBasedCategory ⥤ᵇ (ClassicalPrestack.torsors k H).toBasedCategory) (y : X.obj) :
    ∃ (y' : X.obj) (φ : y ⟶ y'), (X.p.map φ).hom.toRingHom.Etale ∧
      (X.p.map φ).hom.toRingHom.FaithfullyFlat ∧
        Nonempty (P.obj y').Trivialisations := by
  obtain ⟨S, _, _, f, hf₁, hf₂, U, ⟨u⟩, ⟨v⟩⟩ := (P.obj y).isLocallyTrivial
  obtain ⟨y', φ, hφ⟩ := X.exists_lift y
    (eqToHom (P.w_obj y).symm ≫ CommAlgCat.ofHom f)
  have hy' : X.p.obj y' = CommAlgCat.of k S := @IsHomLift.codomain_eq _ _ _ _ X.p _ _ _ _ _ φ hφ
  have he : X.p.map φ =
      eqToHom (P.w_obj y).symm ≫ CommAlgCat.ofHom f ≫ eqToHom hy'.symm := by
    simpa using @IsHomLift.fac' _ _ _ _ X.p _ _ _ _ _ φ hφ
  have hb : ∀ {R R' : CommAlgCat.{u} k} (h : R = R'),
      Function.Bijective (eqToHom h).hom.toRingHom :=
    fun h => ConcreteCategory.bijective_of_isIso (eqToHom h)
  refine ⟨y', φ, ?_, ?_, ?_⟩
  · rw [he]
    exact RingHom.Etale.stableUnderComposition (eqToHom (P.w_obj y).symm).hom.toRingHom
      ((eqToHom hy'.symm).hom.toRingHom.comp f.toRingHom) (RingHom.Etale.of_bijective (hb _))
      (RingHom.Etale.stableUnderComposition f.toRingHom _ hf₁ (RingHom.Etale.of_bijective (hb _)))
  · rw [he]
    exact RingHom.FaithfullyFlat.stableUnderComposition (eqToHom (P.w_obj y).symm).hom.toRingHom
      ((eqToHom hy'.symm).hom.toRingHom.comp f.toRingHom)
      (RingHom.FaithfullyFlat.of_bijective (hb _))
      (RingHom.FaithfullyFlat.stableUnderComposition f.toRingHom _ hf₂
        (RingHom.FaithfullyFlat.of_bijective (hb _)))
  · refine exists_trivialisation_of_factor (P.map φ) u v
      (eqToHom (hy'.symm.trans (P.w_obj y').symm)).hom fun x => ?_
    have e : (P.map φ).base = eqToHom (P.w_obj y) ≫ X.p.map φ ≫ eqToHom (P.w_obj y').symm :=
      Functor.congr_hom P.w φ
    rw [e, he]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

end Local

section Sum

variable [CharZero k] [IsAlgClosed k]
  {V A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [Smooth A.hom]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  (S : Φ.FormalSection) (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

/-- The torsors at the pairs, over algebras. -/
def pairTorsorsBased {A' : Over (Spec (CommRingCat.of k))} (f : A' ⟶ A) :
    (pairPrestack V A').toBasedCategory ⥤ᵇ
      (ClassicalPrestack.torsors k (LaurentPolynomial k)).toBasedCategory where
  toFunctor := pairMap f ⋙ pairTorsors S he₀
  w := rfl

/-- The pairs at which both torsors are trivial. -/
def bothTrivial : ObjectProperty (pairPrestack V (A ⊗ A)).obj := fun c =>
  Nonempty ((pairTorsorsBased S he₀ (fst A A)).obj c).Trivialisations ∧
    Nonempty ((pairTorsorsBased S he₀ (snd A A)).obj c).Trivialisations

/-- Trivialisations move forward. -/
theorem bothTrivial_of_hom {a b : (pairPrestack V (A ⊗ A)).obj} (f : a ⟶ b) :
    bothTrivial S he₀ a → bothTrivial S he₀ b := fun h =>
  ⟨h.1.map ((pairTorsorsBased S he₀ (fst A A)).map f).map.mapTrivialisation,
    h.2.map ((pairTorsorsBased S he₀ (snd A A)).map f).map.mapTrivialisation⟩

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] [Smooth A.hom] in
/-- The product of the two components of a point of the square is its sum. -/
theorem comp_fst_mul_comp_snd {Z Z' : Over (Spec (CommRingCat.of k))} (i : Z' ⟶ Z)
    (x : Z ⟶ A ⊗ A) : (i ≫ x ≫ fst A A) * (i ≫ x ≫ snd A A) = i ≫ x ≫ μ[A] := by
  rw [← MonObj.comp_mul, ← MonObj.comp_mul, Hom.mul_def, lift_fst_snd, Category.id_comp]

omit [CharZero k] [IsAlgClosed k] [IsCommMonObj A] in
/-- The sum of two lifts is close to a lift of the sum. -/
theorem isClose_pointOfPair_mul (c : PairPoints V (A ⊗ A)) :
    IsClose (T := PairPoints.alg.obj c)
      ((fun a b : (Spec (.of (PairPoints.alg.obj c))).asOver (Spec (.of k)) ⟶ A => a * b)
        (pointOfPair ((pairMap (fst A A)).obj c)) (pointOfPair ((pairMap (snd A A)).obj c)))
      (pointOfPair ((pairMap μ[A]).obj c)) := by
  unfold IsClose
  rw [MonObj.comp_mul]
  refine (congrArg₂ (fun a b : (algSpec (CommRingCat.of k)).obj
      (op ((CommAlgCat.nilradicalReduction k).obj (PairPoints.alg.obj c))) ⟶ A => a * b)
    (reductionInclusion_pointOfPair ((pairMap (fst A A)).obj c))
    (reductionInclusion_pointOfPair ((pairMap (snd A A)).obj c))).trans
      (Eq.trans ?_ (reductionInclusion_pointOfPair ((pairMap μ[A]).obj c)).symm)
  exact comp_fst_mul_comp_snd _ (pairSnd c)

/-- The pairs with trivial torsors are étale locally all pairs. -/
theorem exists_bothTrivial_covering (y : (pairPrestack V (A ⊗ A)).obj) :
    ∃ (x : (pairPrestack V (A ⊗ A)).obj) (m : y ⟶ x), bothTrivial S he₀ x ∧
      ((pairPrestack V (A ⊗ A)).p.map m).hom.toRingHom.Etale ∧
        ((pairPrestack V (A ⊗ A)).p.map m).hom.toRingHom.FaithfullyFlat := by
  obtain ⟨y₁, m₁, e₁, f₁, h₁⟩ :=
    exists_trivialising_covering _ (pairTorsorsBased S he₀ (fst A A)) y
  obtain ⟨y₂, m₂, e₂, f₂, h₂⟩ :=
    exists_trivialising_covering _ (pairTorsorsBased S he₀ (snd A A)) y₁
  refine ⟨y₂, m₁ ≫ m₂,
    ⟨h₁.map ((pairTorsorsBased S he₀ (fst A A)).map m₂).map.mapTrivialisation, h₂⟩, ?_, ?_⟩
  · rw [Functor.map_comp]
    exact RingHom.Etale.stableUnderComposition _ _ e₁ e₂
  · rw [Functor.map_comp]
    exact RingHom.FaithfullyFlat.stableUnderComposition _ _ f₁ f₂

omit [CharZero k] [Smooth A.hom] in
include he₀ in
/-- A transported point transported back. -/
theorem eq_transport_of_transport_eq {T : Type u} [CommRing T] [Algebra k T]
    {y z : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot}
    {b b' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V} {h : IsCloseFst T (y ≫ E.proj) b}
    (hy : y ≫ E.proj = b') (hz : z = (S.transport he₀).map y b h)
    (h' : IsCloseFst T (z ≫ E.proj) b') : y = (S.transport he₀).map z b' h' := by
  subst hz hy
  exact ((S.transport he₀).map_self y (.refl _)).symm.trans
    ((S.transport he₀).map_map y b (y ≫ E.proj) h h' (.refl _)).symm

omit [CharZero k] [Smooth A.hom] in
include he₀ in
/-- **The transports of two summands give that of the sum.** -/
theorem eq_transport_add {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (χ : T →ₐ[k] T') {b₁ b₂ b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V}
    {b' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ A ⊗ V}
    (p q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot) (hpq)
    (u v : (Spec (.of T')).asOver (Spec (.of k)) ⟶ E.tot) (huv)
    (hs : IsCloseFst T (Φ.add p q hpq ≫ E.proj) b)
    (hs' : IsCloseFst T' (Φ.add u v huv ≫ E.proj) b')
    (hu : IsCloseFst T' (u ≫ E.proj) (algHomEquivSpec χ ≫ b₁))
    (e₁ : algHomEquivSpec χ ≫ p = (S.transport he₀).map u (algHomEquivSpec χ ≫ b₁) hu)
    (hv : IsCloseFst T' (v ≫ E.proj) (algHomEquivSpec χ ≫ b₂))
    (e₂ : algHomEquivSpec χ ≫ q = (S.transport he₀).map v (algHomEquivSpec χ ≫ b₂) hv)
    {y : (Spec (.of T')).asOver (Spec (.of k)) ⟶ E.tot} (hy : y ≫ E.proj = b')
    (hyr : IsCloseFst T' (y ≫ E.proj) (algHomEquivSpec χ ≫ b))
    (e : algHomEquivSpec χ ≫ (S.transport he₀).map (Φ.add p q hpq) b hs =
      (S.transport he₀).map y (algHomEquivSpec χ ≫ b) hyr) :
    y = (S.transport he₀).map (Φ.add u v huv) b' hs' := by
  let τ := S.transport he₀
  have hpq' : (algHomEquivSpec χ ≫ p) ≫ E.proj ≫ snd A V =
      (algHomEquivSpec χ ≫ q) ≫ E.proj ≫ snd A V := by simp only [Category.assoc, hpq]
  have h₀ : IsCloseFst T' (Φ.add (algHomEquivSpec χ ≫ p) (algHomEquivSpec χ ≫ q) hpq' ≫ E.proj)
      (algHomEquivSpec χ ≫ b) := by
    rw [← Φ.comp_add _ _ _ hpq, Category.assoc]
    exact hs.comp χ
  let d := lift (((algHomEquivSpec χ ≫ b₁) ≫ fst A V) * ((algHomEquivSpec χ ≫ b₂) ≫ fst A V))
    ((algHomEquivSpec χ ≫ b₁) ≫ snd A V)
  have hd : IsCloseFst T' (Φ.add u v huv ≫ E.proj) d := by
    rw [Φ.add_proj]
    refine ⟨?_, ?_⟩
    · simp only [d, lift_fst]
      simpa only [Category.assoc] using hu.1.mul hv.1
    · simp only [d, lift_snd]
      simpa only [Category.assoc] using hu.2
  have hsum : τ.map (Φ.add u v huv) d hd =
      Φ.add (algHomEquivSpec χ ≫ p) (algHomEquivSpec χ ≫ q) hpq' := by
    refine (S.transport_add he₀ u v huv _ _ hu hv ?_ hd).trans (Φ.add_congr e₁.symm e₂.symm _ _)
    rw [← e₁, ← e₂]
    exact hpq'
  have hy₁ : IsCloseFst T' ((algHomEquivSpec χ ≫ τ.map (Φ.add p q hpq) b hs) ≫ E.proj) b' := by
    rw [Category.assoc, τ.map_proj, ← hy]
    exact hyr.symm
  refine (eq_transport_of_transport_eq S he₀ hy e hy₁).trans ?_
  have h₁ : algHomEquivSpec χ ≫ τ.map (Φ.add p q hpq) b hs =
      τ.map (τ.map (Φ.add u v huv) d hd) (algHomEquivSpec χ ≫ b) (by rw [hsum]; exact h₀) :=
    ((τ.comp_map χ _ _ hs (by rw [Φ.comp_add]; exact h₀)).trans
      (τ.map_congr (Φ.comp_add _ _ _ _) rfl (h' := h₀))).trans (τ.map_congr hsum.symm rfl)
  have h₂ : IsCloseFst T' (Φ.add u v huv ≫ E.proj) (algHomEquivSpec χ ≫ b) :=
    hd.trans (by rw [← hsum, τ.map_proj] at h₀; exact h₀)
  refine (τ.map_congr (h₁.trans (τ.map_map _ _ _ hd _ h₂)) rfl (h' := ?_)).trans
    (τ.map_map _ _ _ h₂ _ hs')
  rw [τ.map_proj]
  exact h₂.symm.trans hs'

omit [CharZero k] [Smooth A.hom] in
include he₀ in
/-- The transport of a sum of translates is the translate of that of the sum. -/
theorem transport_add_act {T : Type u} [CommRing T] [Algebra k T]
    (p q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot) (hpq)
    (g h : (Spec (.of T)).asOver (Spec (.of k)) ⟶ multiplicativeGroup k) (hgh)
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V}
    (hs : IsCloseFst T (Φ.add p q hpq ≫ E.proj) b)
    (hs' : IsCloseFst T (Φ.add (lift p g ≫ E.act) (lift q h ≫ E.act) hgh ≫ E.proj) b) :
    (S.transport he₀).map (Φ.add (lift p g ≫ E.act) (lift q h ≫ E.act) hgh) b hs' =
      lift ((S.transport he₀).map (Φ.add p q hpq) b hs) (g * h) ≫ E.act := by
  have hh : p ≫ E.proj ≫ snd A V = (lift q h ≫ E.act) ≫ E.proj ≫ snd A V :=
    hpq.trans (SchemeTorsor.act_proj_snd q h).symm
  have h₁ : Φ.add (lift p g ≫ E.act) (lift q h ≫ E.act) hgh =
      lift (Φ.add p q hpq) (g * h) ≫ E.act := by
    rw [Φ.add_act_left p _ g hh hgh, Φ.add_act_right p q h hpq hh, E.act_act_comm,
      ← E.action.act_mul]
  have h₂ : IsCloseFst T ((lift (Φ.add p q hpq) (g * h) ≫ E.act) ≫ E.proj) b := h₁ ▸ hs'
  exact ((S.transport he₀).map_congr h₁ rfl (h' := h₂)).trans (S.transport_act he₀ _ _ _ hs h₂)

/-- The element comparing two trivialisations along an arrow of pairs. -/
abbrev pairElem {A' : Over (Spec (CommRingCat.of k))} (f : A' ⟶ A) {C : Type (u + 1)}
    [Category.{u} C] (G : C ⥤ PairPoints V A')
    (φ : ∀ c, ((G ⋙ pairMap f ⋙ pairTorsors S he₀).obj c).Trivialisations) {c c' : C}
    (e : c ⟶ c') : Points k (LaurentPolynomial k) (PairPoints.alg.obj (G.obj c')) :=
  trivialisedElem (G ⋙ pairMap f ⋙ pairTorsors S he₀) φ e

/-- The point of the torsor of a trivialisation at a pair. -/
abbrev pairPoint {A' : Over (Spec (CommRingCat.of k))} (f : A' ⟶ A) (c : PairPoints V A')
    (φ : ((pairTorsors S he₀).obj ((pairMap f).obj c)).Trivialisations) :
    (Spec (.of (PairPoints.alg.obj c))).asOver (Spec (.of k)) ⟶ E.tot :=
  trivialisationPoint (SchemeTorsor.exists_affineRestriction E
    (pairLift ((pairMap f).obj c))).some φ

/-- The maps of the torsors at the pairs are transports. -/
theorem isTransportHom_pairTorsors {c c' : PairPoints V A} (e : c ⟶ c') :
    IsTransportHom (S.transport he₀) (SchemeTorsor.exists_affineRestriction E (pairLift c)).some
      (SchemeTorsor.exists_affineRestriction E (pairLift c')).some
      ((pairTorsors S he₀).map e).map :=
  isTransportHom_arrowTransport (fun χ h => h.comp χ) (S.transport he₀)
    (fun p a b h h' => S.transport_act he₀ p a b h h') PairPoints.alg pairLift
    (fun f => isCloseFst_pairLift f) e

/-- The image of the point of a trivialisation is the transport of the translate of the next. -/
theorem exists_comp_pairPoint {A' : Over (Spec (CommRingCat.of k))} (f : A' ⟶ A)
    {c c' : PairPoints V A'} (e : c ⟶ c')
    (φ : ((pairTorsors S he₀).obj ((pairMap f).obj c)).Trivialisations)
    (φ' : ((pairTorsors S he₀).obj ((pairMap f).obj c')).Trivialisations)
    (g : Points k (LaurentPolynomial k) (PairPoints.alg.obj c'))
    (hg : translateLeft g⁻¹ φ' =
      ((pairMap f ⋙ pairTorsors S he₀).map e).map.mapTrivialisation φ) :
    ∃ h : IsCloseFst _ ((lift (pairPoint S he₀ f c' φ') (groupPoint g) ≫ E.act) ≫ E.proj)
        (algHomEquivSpec (PairPoints.alg.map e).hom ≫ pairLift ((pairMap f).obj c)),
      algHomEquivSpec (PairPoints.alg.map e).hom ≫ pairPoint S he₀ f c φ =
        (S.transport he₀).map (lift (pairPoint S he₀ f c' φ') (groupPoint g) ≫ E.act)
          (algHomEquivSpec (PairPoints.alg.map e).hom ≫ pairLift ((pairMap f).obj c)) h := by
  let m := ((pairMap f ⋙ pairTorsors S he₀).map e).map
  have hu : lift (pairPoint S he₀ f c' φ') (groupPoint g) ≫ E.act =
      pairPoint S he₀ f c' (m.mapTrivialisation φ) := by
    rw [← hg]
    refine Eq.trans ?_ (trivialisationPoint_translateLeft _ _ _).symm
    rw [inv_inv]
  have hclose := isCloseFst_pairLift ((pairMap f).map e)
  have hrel : IsCloseFst _ (pairPoint S he₀ f c' (m.mapTrivialisation φ) ≫ E.proj)
      (algHomEquivSpec (PairPoints.alg.map e).hom ≫ pairLift ((pairMap f).obj c)) := by
    rw [pairPoint, trivialisationPoint_proj]
    exact hclose
  exact ⟨hu ▸ hrel, (map_trivialisationPoint (fun χ h => h.comp χ) hclose
    (isTransportHom_pairTorsors S he₀ ((pairMap f).map e)) φ hrel).trans
      ((S.transport he₀).map_congr hu.symm rfl)⟩

omit [CharZero k] [IsAlgClosed k] [IsAbelianVariety A] [IsCommMonObj A] in
private theorem pairLift_pairMap_snd [IsSeparated A.hom] {A' : Over (Spec (CommRingCat.of k))}
    (f : A' ⟶ A) (c : PairPoints V A') :
    pairLift ((pairMap f).obj c) ≫ snd A V = pairFst c :=
  lift_snd _ _

/-- **Trivialisations at two pairs give one at the sum**, with the product of the elements. -/
theorem exists_sumTrivialisations {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ PairPoints V (A ⊗ A))
    (φ₁ : ∀ c, ((G ⋙ pairMap (fst A A) ⋙ pairTorsors S he₀).obj c).Trivialisations)
    (φ₂ : ∀ c, ((G ⋙ pairMap (snd A A) ⋙ pairTorsors S he₀).obj c).Trivialisations) :
    ∃ φ : ∀ c, ((G ⋙ pairMap μ[A] ⋙ pairTorsors S he₀).obj c).Trivialisations,
      ∀ {c c' : C} (e : c ⟶ c'),
        pairElem S he₀ μ[A] G φ e =
          pairElem S he₀ (fst A A) G φ₁ e * pairElem S he₀ (snd A A) G φ₂ e := by
  let p := fun c => pairPoint S he₀ (fst A A) (G.obj c) (φ₁ c)
  let q := fun c => pairPoint S he₀ (snd A A) (G.obj c) (φ₂ c)
  have hp : ∀ c, p c ≫ E.proj = pairLift ((pairMap (fst A A)).obj (G.obj c)) := fun c =>
    trivialisationPoint_proj _ _
  have hq : ∀ c, q c ≫ E.proj = pairLift ((pairMap (snd A A)).obj (G.obj c)) := fun c =>
    trivialisationPoint_proj _ _
  have hpq : ∀ c, p c ≫ E.proj ≫ snd A V = q c ≫ E.proj ≫ snd A V := fun c => by
    rw [← Category.assoc, ← Category.assoc, hp, hq]
    exact (pairLift_pairMap_snd _ _).trans (pairLift_pairMap_snd _ _).symm
  have hs : ∀ c, IsCloseFst _ (Φ.add (p c) (q c) (hpq c) ≫ E.proj)
      (pairLift ((pairMap μ[A]).obj (G.obj c))) := fun c => by
    rw [Φ.add_proj, ← Category.assoc, ← Category.assoc, ← Category.assoc, hp, hq]
    refine ⟨?_, ?_⟩
    · simp only [pairLift, lift_fst]
      exact isClose_pointOfPair_mul (G.obj c)
    · exact (lift_snd _ _).trans
        ((pairLift_pairMap_snd _ _).trans (pairLift_pairMap_snd _ _).symm)
  choose φ hφ using fun c => exists_trivialisationPoint_eq
    (SchemeTorsor.exists_affineRestriction E (pairLift ((pairMap μ[A]).obj (G.obj c)))).some
    ((S.transport he₀).map (Φ.add (p c) (q c) (hpq c)) _ (hs c))
    ((S.transport he₀).map_proj _ _ _)
  refine ⟨φ, fun {c c'} e =>
    (eq_trivialisedElem (G ⋙ pairMap μ[A] ⋙ pairTorsors S he₀) φ ?_).symm⟩
  let g₁ := pairElem S he₀ (fst A A) G φ₁ e
  let g₂ := pairElem S he₀ (snd A A) G φ₂ e
  let χ := (PairPoints.alg.map (G.map e)).hom
  obtain ⟨hu₁, e₁⟩ := exists_comp_pairPoint S he₀ (fst A A) (G.map e) (φ₁ c) (φ₁ c') g₁
    (translateLeft_trivialisedElem (G ⋙ pairMap (fst A A) ⋙ pairTorsors S he₀) φ₁ e)
  obtain ⟨hu₂, e₂⟩ := exists_comp_pairPoint S he₀ (snd A A) (G.map e) (φ₂ c) (φ₂ c') g₂
    (translateLeft_trivialisedElem (G ⋙ pairMap (snd A A) ⋙ pairTorsors S he₀) φ₂ e)
  have huv : (lift (p c') (groupPoint g₁) ≫ E.act) ≫ E.proj ≫ snd A V =
      (lift (q c') (groupPoint g₂) ≫ E.act) ≫ E.proj ≫ snd A V :=
    (SchemeTorsor.act_proj_snd _ _).trans
      ((hpq c').trans (SchemeTorsor.act_proj_snd _ _).symm)
  refine trivialisationPoint_injective
    (SchemeTorsor.exists_affineRestriction E (pairLift ((pairMap μ[A]).obj (G.obj c')))).some ?_
  let m := ((G ⋙ pairMap μ[A] ⋙ pairTorsors S he₀).map e).map
  let y := pairPoint S he₀ μ[A] (G.obj c') (m.mapTrivialisation (φ c))
  have hy : y ≫ E.proj = pairLift ((pairMap μ[A]).obj (G.obj c')) :=
    trivialisationPoint_proj _ _
  have hclose := isCloseFst_pairLift ((pairMap μ[A]).map (G.map e))
  have hyr : IsCloseFst _ (y ≫ E.proj)
      (algHomEquivSpec χ ≫ pairLift ((pairMap μ[A]).obj (G.obj c))) := hy.symm ▸ hclose
  have hy' := map_trivialisationPoint (fun χ h => h.comp χ) hclose
    (isTransportHom_pairTorsors S he₀ ((pairMap μ[A]).map (G.map e))) (φ c) hyr
  rw [hφ c] at hy'
  have hsum : (lift (p c') (groupPoint g₁) ≫ E.act) ≫ E.proj =
      p c' ≫ E.proj ∧ (lift (q c') (groupPoint g₂) ≫ E.act) ≫ E.proj = q c' ≫ E.proj :=
    ⟨by rw [Category.assoc, E.act_proj, lift_fst_assoc],
      by rw [Category.assoc, E.act_proj, lift_fst_assoc]⟩
  have hs' : IsCloseFst _ (Φ.add _ _ huv ≫ E.proj)
      (pairLift ((pairMap μ[A]).obj (G.obj c'))) := by
    refine (congrArg (IsCloseFst _ · _) ?_).mpr (hs c')
    rw [Φ.add_proj, Φ.add_proj]
    simp only [← Category.assoc]
    rw [hsum.1, hsum.2]
  have hstep := eq_transport_add S he₀ χ (p c) (q c) (hpq c) _ _ huv (hs c) hs' hu₁ e₁ hu₂ e₂
    hy hyr hy'
  refine (trivialisationPoint_translateLeft _ _ _).trans ?_
  rw [inv_inv, hφ c']
  refine Eq.trans ?_ ((transport_add_act S he₀ (p c') (q c') (hpq c') _ _ huv
      (hs c') hs').symm.trans
    hstep.symm)
  rw [← groupPoint_mul]

variable {Z : Over (animatedAlgebras k : SSet.{u + 1})}
  {ζ : classifyingPoints k (LaurentPolynomial k) ⟶ Z}
  {m : Over.mk (pullback.snd Z.hom Z.hom ≫ Z.hom) ⟶ Z}
  {ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z}

/-- The torsors at the pairs mapped by a morphism, on the classifying stack. -/
def pairFamily {A' : Over (Spec (CommRingCat.of k))} (f : A' ⟶ A)
    (ψ : (ClassicalPrestack.torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z) :
    (pairPrestack V A').animatedPoints ⟶ Z :=
  ClassicalPrestack.animatedPointsMap (pairTorsorsBased S he₀ f) ≫ ψ

omit [CharZero k] [IsAlgClosed k] in
/-- The commutativity of the multiplicative group on points. -/
theorem affineGroupFunctor_mul_comm (R : CommAlgCat.{u} k)
    (g h : (affineGroupFunctor k (LaurentPolynomial k)).obj R) : g * h = h * g :=
  @mul_comm (HopfAlgebra.Points k (LaurentPolynomial k) R) _ g h

private theorem eq_eqToHom_of_app {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    {τ : F ⟶ G} (h : F = G) (hτ : ∀ c, τ.app c = eqToHom (Functor.congr_obj h c)) :
    τ = eqToHom h :=
  NatTrans.ext (funext fun c => (hτ c).trans (eqToHom_app h c).symm)

/-- **The family of torsors of a formal section is additive.** -/
theorem areNaturallyEquivalentOver_pairTorsorsMap_mul
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    (hZ : IsDerivedStack Z)
    (hψ : AreNaturallyEquivalentOver Z.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k (LaurentPolynomial k)) ≫ ψ).left
        ζ.left)
    (hm : AreNaturallyEquivalentOver Z.hom ((ClassicalPrestack.pairsToSquare ζ).left ≫ m.left)
      ((ClassicalPrestack.animatedPointsMap (ClassicalPrestack.classifyingHom
        (ClassicalPrestack.groupMul _ affineGroupFunctor_mul_comm))).left ≫ ζ.left)) :
    AreNaturallyEquivalentOver Z.hom (pairFamily S he₀ μ[A] ψ).left
      (pullback.lift (pairFamily S he₀ (fst A A) ψ).left (pairFamily S he₀ (snd A A) ψ).left
        ((Over.w _).trans (Over.w _).symm) ≫ m.left) := by
  classical
  have := animatedAlgebras.quasicategory k
  let P := bothTrivial S he₀
  have hP : ∀ {a b : (pairPrestack V (A ⊗ A)).obj}, (a ⟶ b) → P a → P b :=
    fun f => bothTrivial_of_hom S he₀ f
  let incl := ClassicalPrestack.restrictPointsι (pairPrestack V (A ⊗ A)) P hP
  have : incl.toFunctor.Full := inferInstanceAs P.ι.Full
  have : incl.toFunctor.Faithful := inferInstanceAs P.ι.Faithful
  have hloc := ClassicalPrestack.isLocalAlong_animatedPointsMap hconerve incl (fun y => by
    obtain ⟨x, f, hx, h₁, h₂⟩ := exists_bothTrivial_covering S he₀ y
    exact ⟨⟨x, hx⟩, f, h₁, h₂⟩) hZ
  let R : (pairPrestack V (A ⊗ A)).animatedPoints ⟶ Z :=
    Over.homMk (pullback.lift (pairFamily S he₀ (fst A A) ψ).left
      (pairFamily S he₀ (snd A A) ψ).left ((Over.w _).trans (Over.w _).symm) ≫ m.left) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m)).trans ?_)
        exact (pullback.lift_snd_assoc _ _ _ _).trans (Over.w _))
  refine hloc.areNaturallyEquivalentOver hZ.1 (f := pairFamily S he₀ μ[A] ψ) (f' := R) ?_
  let G : P.FullSubcategory ⥤ PairPoints V (A ⊗ A) := P.ι
  let φ₁ : ∀ c, ((G ⋙ pairMap (fst A A) ⋙ pairTorsors S he₀).obj c).Trivialisations :=
    fun c => c.property.1.some
  let φ₂ : ∀ c, ((G ⋙ pairMap (snd A A) ⋙ pairTorsors S he₀).obj c).Trivialisations :=
    fun c => c.property.2.some
  obtain ⟨φ, hφ⟩ := exists_sumTrivialisations S he₀ G φ₁ φ₂
  let T₁ := trivialisedPoints (G ⋙ pairMap (fst A A) ⋙ pairTorsors S he₀) φ₁
  let T₂ := trivialisedPoints (G ⋙ pairMap (snd A A) ⋙ pairTorsors S he₀) φ₂
  let T : P.FullSubcategory ⥤ (ClassicalPrestack.classifying (ClassicalPrestack.groupSquare
      (affineGroupFunctor k (LaurentPolynomial k)))).obj :=
    { obj := fun c => ⟨PairPoints.alg.obj (G.obj c), PUnit.unit⟩
      map := fun e => ⟨PairPoints.alg.map (G.map e), ((T₁.map e).elem, (T₂.map e).elem), rfl⟩
      map_id := fun c => ActedFunctor.QuotientPoint.Hom.ext
        (congrArg ActedFunctor.QuotientPoint.Hom.base (T₁.map_id c) :)
        (Prod.ext (congrArg ActedFunctor.QuotientPoint.Hom.elem (T₁.map_id c) :)
          (congrArg ActedFunctor.QuotientPoint.Hom.elem (T₂.map_id c) :))
      map_comp := fun e e' => ActedFunctor.QuotientPoint.Hom.ext
        (congrArg ActedFunctor.QuotientPoint.Hom.base (T₁.map_comp e e') :)
        (Prod.ext (congrArg ActedFunctor.QuotientPoint.Hom.elem (T₁.map_comp e e') :)
          (congrArg ActedFunctor.QuotientPoint.Hom.elem (T₂.map_comp e e') :)) }
  obtain ⟨α₁, hα₁⟩ := exists_iso_trivialisedPoints _ φ₁
  obtain ⟨α₂, hα₂⟩ := exists_iso_trivialisedPoints _ φ₂
  obtain ⟨α₃, hα⟩ := exists_iso_trivialisedPoints _ φ
  let α : (T ⋙ (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupMul _
        affineGroupFunctor_mul_comm)).toFunctor) ⋙ torsorClassifyingFunctor k _ ⟶
      G ⋙ pairMap μ[A] ⋙ pairTorsors S he₀ :=
    { app := α₃.app
      naturality := fun c c' e => by
        have he : (T ⋙ (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupMul _
            affineGroupFunctor_mul_comm)).toFunctor).map e =
            (trivialisedPoints (G ⋙ pairMap μ[A] ⋙ pairTorsors S he₀) φ).map e :=
          ActedFunctor.QuotientPoint.Hom.ext rfl (hφ e).symm
        exact (congrArg (fun t => (torsorClassifyingFunctor k _).map t ≫ α₃.app c') he).trans
          (α₃.naturality e) }
  have h := areNaturallyEquivalentOver_of_trivialised (P := G ⋙ pairMap (fst A A) ⋙
      pairTorsors S he₀) (Q := G ⋙ pairMap (snd A A) ⋙ pairTorsors S he₀)
    (W := G ⋙ pairMap μ[A] ⋙ pairTorsors S he₀) (d := G ⋙ PairPoints.alg)
    affineGroupFunctor_mul_comm m hZ.1 hψ hm T α₁ α₂ α rfl rfl rfl rfl
    (eq_eqToHom_of_app _ hα₁)
    (eq_eqToHom_of_app _ hα₂)
    (eq_eqToHom_of_app _ hα)
  refine (congrArg₂ (AreNaturallyEquivalentOver Z.hom) ?_ ?_).mp h
  · exact nerveMap_comp_comp G (pairMap μ[A] ⋙ pairTorsors S he₀) ψ.left
  · refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [pullback.lift_fst]
      exact nerveMap_comp_comp G (pairMap (fst A A) ⋙ pairTorsors S he₀) ψ.left
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [pullback.lift_snd]
      exact nerveMap_comp_comp G (pairMap (snd A A) ⋙ pairTorsors S he₀) ψ.left

end Sum

end SatakeTheory.RankOne.LanglandsSpectral

end
