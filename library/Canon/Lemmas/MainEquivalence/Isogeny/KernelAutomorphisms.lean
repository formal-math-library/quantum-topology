import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.MainEquivalence.Isogeny.TwistedBundles
import Canon.MainEquivalence.IsogenyHom

/-!
# Automorphisms of bundles that are trivial on induced bundles

Let `F` be the kernel of `π : G ⟶ G'`, a finite central subgroup.  The points of `F` act on the
bundles of `G` on a curve and trivially on the induced bundles of `G'`.  Conversely two maps of
bundles of `G` with the same induced map differ by a function on the base with values in `F`.  This
function is constant on clopen parts.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_translateBy`: automorphisms of torsors.
* `SatakeTheory.MainEquivalence.exists_idempotents_of_map_eq`: maps of bundles.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry LanglandsTheory.BunPicard
  LanglandsStatement Opposite
open scoped MonObj

namespace SatakeTheory.MainEquivalence

section Points

/-- **A point of a finite reduced scheme is constant on clopen parts**, over an algebraically closed
field. -/
theorem exists_idempotents_of_algHom {k K R : Type*} [Field k] [IsAlgClosed k] [CommRing K]
    [Algebra k K] [Module.Finite k K] [IsReduced K] [CommRing R] [Algebra k R] (c : K →ₐ[k] R) :
    ∃ (n : ℕ) (e : Fin n → R) (z : Fin n → K →ₐ[k] k), CompleteOrthogonalIdempotents e ∧
      ∀ i {S : Type v} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S), φ (e i) = 1 →
        φ.comp c = (Algebra.ofId k S).comp (z i) := by
  classical
  have : IsArtinianRing K := .of_finite k K
  let _ : Fintype (MaximalSpectrum K) := .ofFinite _
  let E := IsArtinianRing.equivPi K
  let σ := (Fintype.equivFin (MaximalSpectrum K)).symm
  let e (m : MaximalSpectrum K) : K := E.symm (Pi.single m 1)
  have he : CompleteOrthogonalIdempotents e :=
    (CompleteOrthogonalIdempotents.single _).map E.symm.toRingEquiv.toRingHom
  have hb (m : MaximalSpectrum K) : Function.Bijective (algebraMap k (K ⧸ m.asIdeal)) :=
    have := m.isMaximal
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let z (m : MaximalSpectrum K) : K →ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k (K ⧸ m.asIdeal)) (hb m)).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ k m.asIdeal)
  have hz (m : MaximalSpectrum K) (x : K) : x * e m = algebraMap k K (z m x) * e m := by
    refine E.injective (funext fun l => ?_)
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, AlgEquiv.apply_symm_apply]
    obtain rfl | h := eq_or_ne l m
    · exact congrArg (· * _) ((AlgEquiv.ofBijective (Algebra.ofId k (K ⧸ l.asIdeal))
        (hb l)).apply_symm_apply (Ideal.Quotient.mk l.asIdeal x)).symm
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]
  refine ⟨_, fun i => c (e (σ i)), fun i => z (σ i),
    ((CompleteOrthogonalIdempotents.equiv σ).2 he).map c.toRingHom, fun i S _ _ φ h =>
      AlgHom.ext fun x => ?_⟩
  simpa [h] using congrArg (fun y => φ (c y)) (hz (σ i) x)

/-- Maps to an affine scheme factor through a map to an affine scheme with the same functions. -/
theorem exists_comp_eq_of_isIso_appTop {B : Scheme.{u}} {Y S T : Over B} [IsAffine B]
    [IsAffine S.left] [IsAffine T.left] (p : Y ⟶ S) [IsIso p.left.appTop] (z : Y ⟶ T) :
    ∃ f : S ⟶ T, p ≫ f = z := by
  let f : S.left ⟶ T.left :=
    S.left.toSpecΓ ≫ Spec.map (z.left.appTop ≫ inv p.left.appTop) ≫ T.left.isoSpec.inv
  have hf : p.left ≫ f = z.left := by
    refine (cancel_mono T.left.isoSpec.hom).1 (Eq.trans ?_ (Scheme.toSpecΓ_naturality z.left).symm)
    simp [f, Scheme.toSpecΓ_naturality_assoc]
  refine ⟨Over.homMk f (ext_of_isAffine ((cancel_mono p.left.appTop).1 ?_)),
    Over.OverMorphism.ext hf⟩
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, reassoc_of% hf, Over.w, Over.w]

/-- Maps from a family of curves to an affine scheme are constant on the curves. -/
theorem exists_snd_comp_eq {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R A : Type u} [CommRing R]
    [Algebra k R] [CommRing A] [Algebra k A]
    (z : X ⊗ (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶
      (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))) :
    ∃ c : A →ₐ[k] R, snd _ _ ≫ algHomEquivSpec c = z := by
  let S := (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k))
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have : IsAffine S.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  have : IsAffine ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k))).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  have : IsIso (snd X S).left.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_appTop_snd
      (IsPullback.of_hasPullback X.hom S.hom) (bijective_appTop_of_universallyClosed X.hom))
  obtain ⟨f, hf⟩ := exists_comp_eq_of_isIso_appTop (snd X S) z
  exact ⟨algHomEquivSpec.symm f,
    (congrArg (snd X S ≫ ·) (algHomEquivSpec.apply_symm_apply _)).trans hf⟩

end Points

section Torsors

variable {B : Scheme.{u}} {F G G' : Over B} [GrpObj G] {j : F ⟶ G} {π : G ⟶ G'}

/-- A subgroup that `π` forgets maps to the unit. -/
theorem comp_eq_one [GrpObj G'] [IsMonHom π] (hπ : centralMul j ≫ π = fst G F ≫ π) :
    j ≫ π = 1 := by
  have h := lift (1 : F ⟶ G) (𝟙 F) ≫= hπ
  rwa [centralMul, MonObj.comp_mul_assoc, lift_fst_assoc, lift_fst, lift_snd_assoc, one_mul,
    Category.id_comp, MonObj.one_comp] at h

/-- The points of a kernel are points of the group. -/
theorem mono_of_isPullback (hπ : IsPullback (centralMul j) (fst G F) π π) : Mono j where
  right_cancellation {T} z w h := by
    have key : lift (1 : T ⟶ G) z = lift 1 w := hπ.hom_ext
      (by simp only [centralMul, MonObj.comp_mul, lift_fst, lift_snd_assoc, h]) (by simp)
    simpa using key =≫ snd G F

/-- **An automorphism of a torsor that is trivial on the induced torsor** is the translation by a
map of the base to the kernel. -/
theorem exists_eq_translateBy [GrpObj G'] (hj : SchemeTorsor.IsCentralPoint j) [IsMonHom π]
    [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    (hπ : IsPullback (centralMul j) (fst G F) π π) {Y : Over B} {P : SchemeTorsor G Y} (u : P ⟶ P)
    (hu : u.hom ≫ toInducedAlong π P = toInducedAlong π P) :
    ∃ z : Y ⟶ F, u.hom = (P.translateBy (hj.comp z)).hom := by
  have := mono_of_isPullback hπ
  obtain ⟨c, hc, -⟩ := P.existsUnique_translation (𝟙 _) u.hom (by simp)
  have hc' : c ≫ π = 1 := by
    refine ((inducedAlong π P).existsUnique_translation (toInducedAlong π P) _ rfl).unique ?_
      ((inducedAlong π P).action.act_one_point _)
    rw [← hc, Category.assoc, act_toInducedAlong, comp_lift_assoc] at hu
    simpa using hu
  let w := hπ.lift c 1 (by rw [hc', MonObj.one_comp])
  have hw₁ : w ≫ centralMul j = c := hπ.lift_fst _ _ _
  have hw₂ : w ≫ fst G F = 1 := hπ.lift_snd _ _ _
  have hw : (w ≫ snd G F) ≫ j = c := by
    rw [← hw₁, centralMul, MonObj.comp_mul, hw₂, one_mul, Category.assoc]
  have hinv : P.act ≫ c = fst P.tot G ≫ c := by
    have h := u.act_hom
    rw [← hc, comp_lift_assoc, Category.comp_id, comp_lift_assoc, Category.comp_id] at h
    have h₁ : lift (fst P.tot G) (snd P.tot G * (P.act ≫ c)) ≫ P.act =
        lift (fst P.tot G) ((fst P.tot G ≫ c) * snd P.tot G) ≫ P.act := by
      rw [P.action.act_mul, P.action.act_mul, lift_fst_snd, Category.id_comp, h]
    have h₂ := hj (fst P.tot G ≫ w ≫ snd G F) (snd P.tot G)
    rw [Category.assoc, hw] at h₂
    exact mul_left_cancel (((P.existsUnique_translation _ _
      (by rw [Category.assoc, lift_act_proj])).unique h₁ rfl).trans h₂)
  obtain ⟨z, hz, -⟩ := P.existsUnique_desc (w ≫ snd G F) (by
    rw [← cancel_mono j, Category.assoc, hw, hinv, Category.assoc, hw])
  exact ⟨z, hc.symm.trans (congrArg (fun a => lift (𝟙 _) a ≫ P.act)
    (by rw [← Category.assoc, hz, hw]))⟩

/-- The quotient of two maps of torsors with the same induced map is trivial on the induced
torsor. -/
theorem hom_comp_toInducedAlong [GrpObj G'] [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
    [LocallyOfFinitePresentation G'.hom] {Y Y' : Over B} {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G Y'} {f f' : Y' ⟶ Y} {m : MapOver f Q P} {m' : MapOver f' Q P}
    (h : (inducedMapOver π m).hom = (inducedMapOver π m').hom) {u : MapOver (𝟙 _) Q Q}
    (hu : u.hom ≫ m.hom = m'.hom) : u.hom ≫ toInducedAlong π Q = toInducedAlong π Q := by
  refine (inducedMapOver π m).isPullback.hom_ext ?_ (by simp [u.isPullback.w])
  rw [Category.assoc, toInducedAlong_inducedMapOver, reassoc_of% hu,
    ← toInducedAlong_inducedMapOver, ← h, toInducedAlong_inducedMapOver]

/-- The twist of a translation of a torsor is the translation of the twist. -/
theorem toInducedAlong_translate [GrpObj F] [IsMonHom j] [IsMonHom (centralMul j)]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {Y : Over B}
    {P : SchemeTorsor G Y} {E : SchemeTorsor F Y} {f : Y ⟶ Y} {m : MapOver f P P}
    {n : MapOver f E E} {a : Y ⟶ G} (hm : m.hom = lift (𝟙 _) (P.proj ≫ a) ≫ P.act)
    (hn : n.hom = 𝟙 _) : toInducedAlong (centralMul j) (P.prod E) ≫
        lift (𝟙 _) ((twist (centralMul j) P E).proj ≫ a) ≫ (twist (centralMul j) P E).act =
      (prodMapOver m n).hom ≫ toInducedAlong (centralMul j) (P.prod E) := by
  have h₁ : (prodMapOver m n).hom =
      lift (𝟙 _) (lift ((P.prod E).proj ≫ a) 1) ≫ (P.prod E).act := by
    refine (P.isPullback_prodFst E).hom_ext ?_ ?_
    · rw [prodMapOver_hom_fst, hm, Category.assoc, act_prodFst, comp_lift_assoc, comp_lift_assoc]
      simp [prod_proj]
    · rw [prodMapOver_hom_snd, hn, Category.comp_id, Category.assoc, act_prodSnd, comp_lift_assoc,
        lift_fst_assoc, lift_snd_assoc, lift_snd, Category.id_comp]
      exact (E.action.act_one_point _).symm
  have h₂ : lift ((P.prod E).proj ≫ a) 1 ≫ centralMul j = (P.prod E).proj ≫ a := by
    rw [centralMul, MonObj.comp_mul, lift_fst, lift_snd_assoc, MonObj.one_comp, mul_one]
  rw [h₁, Category.assoc, act_toInducedAlong, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
    lift_snd_assoc, h₂, toInducedAlong_proj_assoc, Category.id_comp, Category.comp_id]

end Torsors

section Bundles

variable {k : CommRingCat.{u}} {X F G : Over (Spec k)} [GrpObj G] {j : F ⟶ G}
  (hj : SchemeTorsor.IsCentralPoint j)

/-- The points of a central subgroup that `π` forgets act trivially on the induced bundles. -/
theorem bunStackMap_map_centralHom {G' : Over (Spec k)} [GrpObj G'] {π : G ⟶ G'} [IsMonHom π]
    [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    (hπ : centralMul j ≫ π = fst G F ≫ π) (z : 𝟙_ (Over (Spec k)) ⟶ F) (A : BunPoint X G) :
    (bunStackMap X π).map (centralHom hj z A) = 𝟙 ((bunStackMap X π).obj A) := by
  have hid : X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := by simp
  refine BunPoint.Hom.ext rfl (congrArg MapOver.hom (eq_inducedMapOver (π := π)
    (centralHom hj z A).torsor (θ := .idMap (inducedAlong π A.torsor) hid) ?_).symm)
  change _ ≫ 𝟙 _ = (lift (𝟙 _) (A.torsor.proj ≫ toUnit _ ≫ z ≫ j) ≫ A.torsor.act) ≫ _
  have h : (A.torsor.proj ≫ toUnit _ ≫ z ≫ j) ≫ π = 1 := by
    simp only [Category.assoc, comp_eq_one hπ, MonObj.comp_one]
  rw [Category.assoc, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, h,
    Category.id_comp, Category.comp_id]
  exact ((inducedAlong π A.torsor).action.act_one_point _).symm

/-- The points of a central subgroup act in the same way on a bundle and on its twists. -/
theorem bunTwist_map_centralHom [GrpObj F] [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (ξ : SchemeTorsor F X) (z : 𝟙_ (Over (Spec k)) ⟶ F)
    (A : BunPoint X G) :
    haveI := isMonHom_centralMul hj
    (bunTwist (centralMul j) ξ).map (centralHom hj z A) =
      centralHom hj z ((bunTwist (centralMul j) ξ).obj A) := by
  have := isMonHom_centralMul hj
  have hid : X ◁ (algSpec k).map (𝟙 A.algebra).op = 𝟙 _ := by simp
  exact BunPoint.Hom.ext rfl (congrArg MapOver.hom (eq_inducedMapOver (π := centralMul j)
    (prodMapOver (centralHom hj z A).torsor (pullbackFstMap ξ _))
      (θ := (centralHom hj z ((bunTwist (centralMul j) ξ).obj A)).torsor)
        (toInducedAlong_translate rfl (congrArg MapOver.hom (pullbackFstMap_id ξ hid)))).symm)

end Bundles

section Field

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A point of a central subgroup that acts trivially on a bundle over an algebra that is not zero
is the unit. -/
theorem eq_one_of_centralHom_eq_id {F G : Over (Spec (CommRingCat.of k))} [GrpObj F] [GrpObj G]
    {j : F ⟶ G} [IsMonHom j] [Mono j] (hj : SchemeTorsor.IsCentralPoint j) [Surjective X.hom]
    {A : BunPoint X G} [Nontrivial A.algebra] {z : 𝟙_ (Over _) ⟶ F}
    (h : centralHom hj z A = 𝟙 A) : z = 1 := by
  let S := (algSpec (CommRingCat.of k)).obj (op A.algebra)
  have h₁ : lift (𝟙 _) (A.torsor.proj ≫ toUnit _ ≫ z ≫ j) ≫ A.torsor.act = 𝟙 _ :=
    congrArg (fun m => (BunPoint.Hom.torsor m).hom) h
  have h₂ := (A.torsor.existsUnique_translation (𝟙 _) (𝟙 _) rfl).unique h₁
    (A.torsor.action.act_one_point _)
  have : Nonempty S.left := inferInstanceAs (Nonempty (PrimeSpectrum A.algebra))
  have : Surjective S.hom := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective (snd X S).left := inferInstanceAs (Surjective (Limits.pullback.snd X.hom S.hom))
  have := A.torsor.surjective
  have hs : Surjective A.torsor.tot.hom := by
    rw [← Over.w A.torsor.proj, ← Over.w (snd X S)]
    infer_instance
  have := Flat.epi_of_flat_of_surjective A.torsor.tot.hom
  have h₃ : toUnit A.torsor.tot ≫ z = toUnit A.torsor.tot ≫ 1 := by
    rw [← cancel_mono j, Category.assoc, MonObj.comp_one, MonObj.one_comp, ← h₂,
      comp_toUnit_assoc]
  exact Over.OverMorphism.ext ((cancel_epi A.torsor.tot.hom).1 (congrArg CommaMorphism.left h₃))

/-- **Maps of bundles with the same induced map** differ by points of the kernel on clopen parts. -/
theorem exists_idempotents_of_map_eq [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {K : Type u}
    [CommRing K] [HopfAlgebra k K] [Module.Finite k K] [IsReduced K]
    {G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G'] {j : hopfGroup k K ⟶ G}
    [IsMonHom j] (hj : SchemeTorsor.IsCentralPoint j) {π : G ⟶ G'} [IsMonHom π] [IsAffineHom G'.hom]
    [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
    (hπ : IsPullback (centralMul j) (fst G _) π π) {A C : BunPoint X G} {m m' : A ⟶ C}
    (h : (bunStackMap X π).map m = (bunStackMap X π).map m') :
    ∃ (n : ℕ) (e : Fin n → C.algebra) (z : Fin n → (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ _)),
      CompleteOrthogonalIdempotents e ∧ ∀ i {D : BunPoint X G} (φ : C ⟶ D),
        φ.map.hom (e i) = 1 → m' ≫ φ = m ≫ φ ≫ centralHom hj (z i) D := by
  have hm : m.map = m'.map := (congrArg (fun f => BunPoint.Hom.map f) h :)
  have hi : (inducedMapOver π m.torsor).hom = (inducedMapOver π m'.torsor).hom :=
    (congrArg (fun f => (BunPoint.Hom.torsor f).hom) h :)
  let u : MapOver (𝟙 _) C.torsor C.torsor :=
    m.torsor.lift m'.torsor (𝟙 _) (by rw [Category.id_comp, hm])
  have hu : u.hom ≫ m.torsor.hom = m'.torsor.hom := MapOver.lift_hom_fst _ _ _ _
  obtain ⟨z, hz⟩ := exists_eq_translateBy hj hπ (u.toIso rfl).hom (hom_comp_toInducedAlong hi hu)
  obtain ⟨c, rfl⟩ := exists_snd_comp_eq z
  obtain ⟨n, e, x, he, hx⟩ := exists_idempotents_of_algHom.{u} c
  have : IsIso (toUnit (hopfGroup k k)) :=
    have : IsIso ((Over.forget _).map (toUnit (hopfGroup k k))) :=
      inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
    isIso_of_reflects_iso _ (Over.forget _)
  refine ⟨n, e, fun i => inv (toUnit (hopfGroup k k)) ≫ algHomEquivSpec (x i), he,
    fun i D φ hφ => ?_⟩
  have hc : (algSpec (CommRingCat.of k)).map φ.map.op ≫ algHomEquivSpec c =
      algHomEquivSpec (Algebra.ofId k D.algebra) ≫ algHomEquivSpec (x i) :=
    (algHomEquivSpec_comp φ.map.hom c).symm.trans
      ((congrArg algHomEquivSpec (hx i φ.map.hom hφ)).trans (algHomEquivSpec_comp _ _))
  have ht : toUnit (X ⊗ (algSpec (CommRingCat.of k)).obj (op D.algebra)) ≫
      inv (toUnit (hopfGroup k k)) = snd X _ ≫ algHomEquivSpec (Algebra.ofId k D.algebra) :=
    (cancel_mono (toUnit (hopfGroup k k))).1 (toUnit_unique _ _)
  have ht' : toUnit (X ⊗ (algSpec (CommRingCat.of k)).obj (op D.algebra)) ≫
      inv (toUnit (hopfGroup k k)) ≫ algHomEquivSpec (x i) =
        X ◁ (algSpec (CommRingCat.of k)).map φ.map.op ≫ snd X _ ≫ algHomEquivSpec c :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ algHomEquivSpec (x i)) ht).trans
      ((Category.assoc _ _ _).trans ((congrArg (snd X _ ≫ ·) hc.symm).trans
        (whiskerLeft_snd_assoc X _ _).symm)))
  refine BunPoint.Hom.ext ((congrArg (· ≫ φ.map) hm.symm).trans
    (congrArg (m.map ≫ ·) (Category.comp_id φ.map).symm)) ?_
  change φ.torsor.hom ≫ m'.torsor.hom = (_ ≫ φ.torsor.hom) ≫ m.torsor.hom
  rw [← hu]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.torsor.hom) ?_)
  exact (congrArg (φ.torsor.hom ≫ ·) hz).trans (comp_translateBy φ.torsor.isPullback.w
    φ.torsor.act_hom (hj.comp (snd X _ ≫ algHomEquivSpec c))
      (hj.comp (toUnit _ ≫ inv (toUnit (hopfGroup k k)) ≫ algHomEquivSpec (x i)))
        ((congrArg (· ≫ j) ht').trans (Category.assoc _ _ _)))

end Field

end SatakeTheory.MainEquivalence

end
