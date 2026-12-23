import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ExtComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.SmallExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.InverseImage
import Canon.Lemmas.WeightDuality.CochainSections

/-!
# Complexes of sheaves of maps on small étale sites

Let `v` be a functor from a site `C` to a site `D`, and `N` a complex of sheaves of modules on `D`
whose cohomology sheaves come from `C`. Then the restriction of the complex `Hom(N, I)` to `C` is
quasi-isomorphic to the complex `Hom` of the restrictions, for bounded below complexes `I` of
injective sheaves. This applies to the small étale site of an affine scheme over a quotient stack,
if the cohomology sheaves of `N` are compatible with inverse images.

## Main results

* `WeightDuality.quasiIso_inverseImageHom`: the general theorem.
* `WeightDuality.quasiIso_smallHom`: small étale sites.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex AlgebraicGeometry WebsterWilliamson
open QuotientStack

noncomputable section

namespace WeightDuality

section Cochains

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B] {R : Type*}
  [Ring R] [Linear R A] [Linear R B] {K L : CochainComplex A ℤ} {K' L' : CochainComplex B ℤ}

/-- Bijections between the maps of the members give a bijection between the cochains. -/
def cochainCongr (e : ∀ p q, (K.X p ⟶ L.X q) ≃ₗ[R] (K'.X p ⟶ L'.X q)) (n : ℤ) :
    Cochain K L n ≃ₗ[R] Cochain K' L' n :=
  LinearEquiv.piCongrRight fun T ↦ e T.p T.q

/-- If the bijections commute with the differentials, then so does that between the cochains. -/
theorem cochainCongr_δ {e : ∀ p q, (K.X p ⟶ L.X q) ≃ₗ[R] (K'.X p ⟶ L'.X q)}
    (h₁ : ∀ p q q' f, e p q' (f ≫ L.d q q') = e p q f ≫ L'.d q q')
    (h₂ : ∀ p p' q f, e p q (K.d p p' ≫ f) = K'.d p p' ≫ e p' q f) {n m : ℤ} (z : Cochain K L n) :
    cochainCongr e m (δ n m z) = δ n m (cochainCongr e n z) := by
  by_cases h : n + 1 = m
  · ext p q hpq : 1
    rw [δ_v n m h _ p q hpq _ _ rfl rfl]
    refine (congrArg (e p q) (δ_v n m h z p q hpq _ _ rfl rfl)).trans (((e p q).map_add _ _).trans
      (congrArg₂ (· + ·) (h₁ _ _ _ _) ?_))
    rcases Int.units_eq_one_or m.negOnePow with h | h
    · rw [h, one_smul, one_smul]
      exact h₂ _ _ _ _
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
      exact ((e p q).map_neg _).trans (congrArg Neg.neg (h₂ _ _ _ _))
  · rw [δ_shape n m h, δ_shape n m h, map_zero]

end Cochains

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {F G : A ⥤ B}
  [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A transformation of exact functors is a quasi-isomorphism on a complex, if it is an isomorphism
on the cohomology objects. -/
theorem quasiIso_mapHomologicalComplex_app (α : F ⟶ G) {K : CochainComplex A ℤ}
    (h : ∀ n, IsIso (α.app (K.homology n))) :
    QuasiIso ((NatTrans.mapHomologicalComplex α (.up ℤ)).app K) := by
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 ?_⟩
  have h₁ : IsIso (((K.sc n).mapHomologyIso F).inv ≫ ShortComplex.homologyMap
      ((K.sc n).mapNatTrans α) ≫ ((K.sc n).mapHomologyIso G).hom) :=
    (NatTrans.app_homology α (K.sc n)) ▸ h n
  have h₂ := IsIso.of_isIso_comp_left ((K.sc n).mapHomologyIso F).inv
    (ShortComplex.homologyMap ((K.sc n).mapNatTrans α) ≫ ((K.sc n).mapHomologyIso G).hom)
  exact IsIso.of_isIso_comp_right (ShortComplex.homologyMap ((K.sc n).mapNatTrans α))
    ((K.sc n).mapHomologyIso G).hom

end

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} (v : C ⥤ D)
  [v.IsContinuous J K] {R : Type} [CommRing R]

variable (J K R) in
/-- The restriction of a sheaf to an object of the smaller site, extended by zero to the larger
site. -/
abbrev inducedRestriction (c : C) : Sheaf K (ModuleCat.{0} R) ⥤ Sheaf K (ModuleCat.{0} R) :=
  (siteRestriction J K v R ⋙ (extendedRestriction J R).obj c) ⋙ v.sheafPullback _ J K

variable (J K R) in
/-- The restriction to an object of the smaller site maps to that to the object of the larger
site. -/
abbrev inducedMap (c : C) : inducedRestriction J K v R c ⟶
    (extendedRestriction K R).obj (v.obj c) :=
  counitSquare (v.sheafAdjunctionContinuous (ModuleCat.{0} R) J K) (compareRestriction J v c)

variable (J) in
/-- The maps from the restriction of a sheaf to an object of the smaller site, extended by zero, are
the maps between the restrictions on the smaller site. -/
def inducedEquiv (c : C) (N I : Sheaf K (ModuleCat.{0} R)) :
    ((inducedRestriction J K v R c).obj N ⟶ I) ≃ₗ[R]
      ((Over.forget c).op ⋙ v.op ⋙ N.obj ⟶ (Over.forget c).op ⋙ v.op ⋙ I.obj) :=
  (linearHomEquiv (v.sheafAdjunctionContinuous (ModuleCat.{0} R) J K) R _ I).trans
    (restrictedMapsEquiv c ((siteRestriction J K v R).obj N) ((siteRestriction J K v R).obj I))

variable {v} {c : C} {N N' I I' : Sheaf K (ModuleCat.{0} R)}

theorem inducedEquiv_comp (ψ : (inducedRestriction J K v R c).obj N ⟶ I) (φ : I ⟶ I') :
    inducedEquiv J v c N I' (ψ ≫ φ) = inducedEquiv J v c N I ψ ≫
      Functor.whiskerLeft (Over.forget c).op (Functor.whiskerLeft v.op φ.hom) :=
  (congrArg (restrictedMapsEquiv c ((siteRestriction J K v R).obj N)
    ((siteRestriction J K v R).obj I'))
      ((v.sheafAdjunctionContinuous (ModuleCat.{0} R) J K).homEquiv_naturality_right ψ φ)).trans
        (restrictedMapsEquiv_comp (J := J) _ _)

theorem inducedEquiv_map_comp (φ : N' ⟶ N) (ψ : (inducedRestriction J K v R c).obj N ⟶ I) :
    inducedEquiv J v c N' I ((inducedRestriction J K v R c).map φ ≫ ψ) =
      Functor.whiskerLeft (Over.forget c).op (Functor.whiskerLeft v.op φ.hom) ≫
        inducedEquiv J v c N I ψ :=
  (congrArg (restrictedMapsEquiv c ((siteRestriction J K v R).obj N')
    ((siteRestriction J K v R).obj I))
      ((v.sheafAdjunctionContinuous (ModuleCat.{0} R) J K).homEquiv_naturality_left
        ((siteRestriction J K v R ⋙ (extendedRestriction J R).obj c).map φ) ψ)).trans
          (restrictedMapsEquiv_map_comp (J := J) _ _)

theorem inducedEquiv_inducedMap_comp (ψ : ((extendedRestriction K R).obj (v.obj c)).obj N ⟶ I) :
    inducedEquiv J v c N I ((inducedMap J K v R c).app N ≫ ψ) =
      restrictOver (restrictedMapsEquiv (v.obj c) N I ψ) := by
  let adj := v.sheafAdjunctionContinuous (ModuleCat.{0} R) J K
  have h : adj.homEquiv _ _ ((inducedMap J K v R c).app N ≫ ψ) =
      compareApp J v c N ≫ (siteRestriction J K v R).map ψ := by
    refine (adj.homEquiv _ _).symm.injective ?_
    rw [Equiv.symm_apply_apply, adj.homEquiv_counit, Functor.map_comp, Category.assoc]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (adj.counit.naturality ψ).symm)
  exact (congrArg (restrictedMapsEquiv c _ _) h).trans (NatTrans.ext (funext fun b ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦
      restrictedApp_compareApp_comp J v c ψ b.unop.hom s)))

end

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} (v : C ⥤ D)
  [v.IsContinuous J K] {R : Type} [CommRing R]
  {N I : CochainComplex (Sheaf K (ModuleCat.{0} R)) ℤ}

instance : (v.sheafPullback (ModuleCat.{0} R) J K).Additive :=
  (v.sheafAdjunctionContinuous (ModuleCat.{0} R) J K).left_adjoint_additive

variable (J N I) in
/-- The same bijection for cochains. -/
def inducedCochains (c : C) (n : ℤ) :
    Cochain (((inducedRestriction J K v R c).mapHomologicalComplex _).obj N) I n ≃ₗ[R]
      Cochain (restrictedComplex ((inverseImageComplex J K R v).obj N) c)
        (restrictedComplex ((inverseImageComplex J K R v).obj I) c) n :=
  cochainCongr (fun p q ↦ inducedEquiv J v c (N.X p) (I.X q)) n

theorem inducedCochains_δ {c : C} {n m : ℤ} (z) :
    inducedCochains J v N I c m (δ n m z) = δ n m (inducedCochains J v N I c n z) :=
  cochainCongr_δ (fun _ _ _ _ ↦ inducedEquiv_comp _ _) (fun _ _ _ _ ↦ inducedEquiv_map_comp _ _) z

theorem inducedCochains_ofHom_comp {c : C} {n : ℤ}
    (z : Cochain ((extendedComplex K R (v.obj c)).obj N) I n) :
    inducedCochains J v N I c n ((Cochain.ofHom
      ((NatTrans.mapHomologicalComplex (inducedMap J K v R c) _).app N)).comp z (zero_add n)) =
        pullCochain v c (cochainEquiv (v.obj c) z) := by
  ext p q h : 1
  refine (congrArg (inducedEquiv J v c (N.X p) (I.X q)) ?_).trans
    (inducedEquiv_inducedMap_comp (z.v p q h))
  exact (Cochain.zero_cochain_comp_v _ _ _ _ _).trans (congrArg (· ≫ _) (Cochain.ofHom_v _ _))

variable [v.IsCocontinuous J K] [PreservesFiniteLimits (v.sheafPullback (ModuleCat.{0} R) J K)]

/-- Let `N` be a complex whose cohomology sheaves come from a smaller site. Then the restriction of
the complex `Hom(N, I)` to the smaller site is quasi-isomorphic to `Hom` of the restrictions. -/
theorem quasiIso_inverseImageHom (hN : ∀ n c, IsInducedOver v c (N.homology n)) [I.IsKInjective] :
    QuasiIso ((inverseImageHom J K R v).app (op N, I)) := by
  have := (v.sheafAdjunctionContinuous (ModuleCat.{0} R) J K).leftAdjoint_preservesColimits
  have (X : Cᵒᵖ) : QuasiIso ((NatTrans.mapHomologicalComplex (inducedMap J K v R X.unop)
      (.up ℤ)).app N) :=
    quasiIso_mapHomologicalComplex_app _ fun n ↦ (hN n _).isIso _
  have : QuasiIso (((sheafToPresheaf J _).mapHomologicalComplex _).map
      ((inverseImageHom J K R v).app (op N, I))) :=
    quasiIso_of_cochains _
      (P := fun X ↦ ((inducedRestriction J K v R X.unop).mapHomologicalComplex _).obj N)
      (P' := fun X ↦ (extendedComplex K R (v.obj X.unop)).obj N) (I := I)
      (fun X ↦ (NatTrans.mapHomologicalComplex (inducedMap J K v R X.unop) _).app N)
      (fun n X ↦ sectionEquiv (K := N) (L := I) (n := n) (op (v.obj X.unop)))
      (fun n X ↦ (Shrink.linearEquiv R _).trans (inducedCochains J v N I X.unop n).symm)
      (fun n m X x ↦ sectionEquiv_d (op (v.obj X.unop)) x)
      (fun n m X x ↦ (inducedCochains J v N I X.unop m).injective
        (((inducedCochains J v N I X.unop m).apply_symm_apply _).trans
          (((Shrink.linearEquiv R _).apply_symm_apply _).trans (Eq.symm
            ((inducedCochains_δ v _).trans (congrArg (δ n m)
              ((inducedCochains J v N I X.unop n).apply_symm_apply _)))))))
      fun n X x ↦ (inducedCochains J v N I X.unop n).injective
        (((inducedCochains J v N I X.unop n).apply_symm_apply _).trans
          (((Shrink.linearEquiv R _).apply_symm_apply _).trans (Eq.symm
            ((inducedCochains_ofHom_comp v _).trans (congrArg (pullCochain v X.unop)
              ((cochainEquiv (v.obj X.unop)).apply_symm_apply _))))))
  exact quasiIso_of_presheaves _

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] (p : LisseEtale S F) {R : Type} [CommRing R]

/-- The restriction of injective sheaves to the affine étale schemes over `p` is injective. -/
instance : (smallRestriction R p).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((smallToLisse p).sheafAdjunctionContinuous _ _ _)

/-- Let the cohomology sheaves of a complex `M` on a quotient stack be compatible with inverse
images. Then the restriction of the complex `Hom(M, I)` to the small étale site of a scheme over the
stack is quasi-isomorphic to `Hom` of the restrictions. -/
theorem quasiIso_smallHom
    {M I : CochainComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) ℤ}
    (hM : ∀ n, IsCartesian S F R (M.homology n)) [I.IsKInjective] :
    QuasiIso ((inverseImageHom (Scheme.AffineEtale.topology p.spectrum) (lisseEtaleTopology S F) R
      (smallToLisse p)).app (op M, I)) :=
  quasiIso_inverseImageHom (smallToLisse p) fun n ↦ (hM n).isInducedOver

end

end WeightDuality
