import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AddedAutomorphisms
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorsorSlices
import Canon.Lemmas.MainEquivalence.UniversalPoints.Elements
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Crystals and morphisms whose fibres are affine spaces

Let a morphism of prestacks in groupoids have universal points, and let their algebras be polynomial
algebras locally on the target. Then pullback of crystals along the morphism is fully faithful.

## Main results

* `SatakeTheory.MainEquivalence.full_and_faithful_pullbackCrystals_elementsProj`
* `SatakeTheory.MainEquivalence.isEquivalence_pullbackCrystals`
* `SatakeTheory.MainEquivalence.full_and_faithful_of_polynomial`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isPullback_dgPointsMap_of_points isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Pullback of crystals to elements with coordinates** is fully faithful. -/
theorem full_and_faithful_pullbackCrystals_of_coordinates {P : ClassicalPrestack k}
    {A : P.obj ⥤ Type u} {n : ℕ} (c : ∀ z, A.obj z → Fin n → P.p.obj z)
    (hc : ∀ z, Function.Bijective (c z)) (hn : ∀ {z z' : P.obj} (m : z ⟶ z') (a : A.obj z) (i),
      c z' (A.map m a) i = (P.p.map m).hom (c z a i)) :
    (pullbackCrystals (elementsProj P A)).Full ∧
      (pullbackCrystals (elementsProj P A)).Faithful := by
  let e (z) := Equiv.ofBijective _ (hc z)
  have he {z z' : P.obj} (m : z ⟶ z') (v : Fin n → P.p.obj z) :
      A.map m ((e z).symm v) = (e z').symm fun i => (P.p.map m).hom (v i) :=
    (e z').eq_symm_apply.2 (funext fun i => (hn m _ i).trans
      (congrArg (fun v => (P.p.map m).hom (v i)) ((e z).apply_symm_apply v)))
  refine full_and_faithful_pullbackCrystals_of_contraction (s := fun z => (e z).symm 0)
    (fun m => (he m 0).trans (congrArg _ (funext fun i => map_zero _)))
    (fun z a t => (e z).symm fun i => t * c z a i) (fun m a t => (he m _).trans
      (congrArg _ (funext fun i => ?_))) (fun z a => congrArg _ (funext fun i => zero_mul _))
      fun z a => ?_
  · rw [map_mul, hn]
  · simp only [one_mul]
    exact (e z).symm_apply_apply a

variable {V : ClassicalPrestack k} {F : V.obj ⥤ Type u}

/-- Elements over the points under `y`, if the universal one has a polynomial algebra. -/
theorem full_and_faithful_pullbackCrystals_slice {y b : V.obj} {m : y ⟶ b} {e : F.obj b}
    (hu : ∀ {c : V.obj} (f : y ⟶ c) (x : F.obj c), ∃! g : b ⟶ c, m ≫ g = f ∧ F.map g e = x)
    {n : ℕ} (ε : V.p.obj b ≃ₐ[k] MvPolynomial (Fin n) (V.p.obj y))
    (hε : ∀ a, ε ((V.p.map m).hom a) = MvPolynomial.C a) :
    (pullbackCrystals (elementsProj (elementsPrestack V (coyoneda.obj (op y)))
      (CategoryOfElements.π _ ⋙ F))).Full ∧
    (pullbackCrystals (elementsProj (elementsPrestack V (coyoneda.obj (op y)))
      (CategoryOfElements.π _ ⋙ F))).Faithful := by
  let g (z : (coyoneda.obj (op y)).Elements) (x : F.obj z.1) : b ⟶ z.1 := (hu z.2 x).choose
  have hg (z) (x) : m ≫ g z x = z.2 := (hu z.2 x).choose_spec.1.1
  have hg' (z) (x) : F.map (g z x) e = x := (hu z.2 x).choose_spec.1.2
  have hg'' {z : (coyoneda.obj (op y)).Elements} {x : F.obj z.1} {χ : b ⟶ z.1} (h : m ≫ χ = z.2)
      (h' : F.map χ e = x) : g z x = χ := ((hu z.2 x).choose_spec.2 χ ⟨h, h'⟩).symm
  have hC (a) : ε.symm (.C a) = (V.p.map m).hom a := ε.symm_apply_eq.2 (hε a).symm
  have hgm (z x a) : (V.p.map (g z x)).hom (ε.symm (.C a)) = (V.p.map z.2).hom a := by
    rw [hC, ← hg z x, V.p.map_comp]
    rfl
  refine full_and_faithful_pullbackCrystals_of_coordinates
    (c := fun z x i => (V.p.map (g z x)).hom (ε.symm (.X i)))
    (fun z => ⟨fun x x' h => ?_, fun v => ?_⟩) fun {z z'} f x i => ?_
  · refine (hg' z x).symm.trans ((congrArg (fun χ => F.map χ e)
      (V.hom_ext_of_factor m ?_ ((hg z x).trans (hg z x').symm))).trans (hg' z x'))
    refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
    obtain ⟨a, rfl⟩ := ε.symm.surjective a
    have key : ((V.p.map (g z x)).hom.toRingHom.comp ε.symm.toRingEquiv.toRingHom) =
        (V.p.map (g z x')).hom.toRingHom.comp ε.symm.toRingEquiv.toRingHom :=
      MvPolynomial.ringHom_ext (fun a => (hgm z x a).trans (hgm z x' a).symm) fun i => congrFun h i
    exact DFunLike.congr_fun key a
  · let φ : V.p.obj b →ₐ[k] V.p.obj z.1 :=
      { toRingHom := (MvPolynomial.eval₂Hom (V.p.map z.2).hom.toRingHom v).comp
          ε.toRingEquiv.toRingHom
        commutes' := fun r => by
          refine (congrArg (MvPolynomial.eval₂Hom (V.p.map z.2).hom.toRingHom v)
            (ε.commutes r)).trans ?_
          exact (MvPolynomial.eval₂Hom_C _ _ _).trans ((V.p.map z.2).hom.commutes r) }
    obtain ⟨χ, hχ, hχ'⟩ := V.exists_factor m z.2 (CommAlgCat.ofHom φ)
      (CommAlgCat.hom_ext (AlgHom.ext fun a => ((congrArg (MvPolynomial.eval₂Hom _ v)
        (hε a)).trans (MvPolynomial.eval₂Hom_C _ _ _)).symm))
    refine ⟨F.map χ e, funext fun i => ?_⟩
    dsimp only
    rw [hg'' hχ' rfl, hχ]
    exact (congrArg (MvPolynomial.eval₂Hom _ v) (ε.apply_symm_apply _)).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)
  · have h : g z' (F.map f.1 x) = g z x ≫ f.1 := hg'' ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ f.1) (hg z x)).trans f.2)) ((F.map_comp_apply _ _ _).trans
        (congrArg (F.map f.1) (hg' z x)))
    exact congrArg (fun χ : V.p.obj b ⟶ _ => χ.hom (ε.symm (.X i)))
      ((congrArg V.p.map h).trans (V.p.map_comp _ _))

/-- The restriction of a map to a couniversal object is invertible if pullback is fully faithful
after the restriction. -/
theorem isIso_map_of_couniversal {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] {P : C ⥤ D} {A : D ⥤ D'} {S : C ⥤ C'} {P' : C' ⥤ D'} [P'.Full] [P'.Faithful]
    (w : S ⋙ P' = P ⋙ A) {K M : C} {ε : P.obj M ⟶ P.obj K}
    (h : ∀ N, Function.Bijective fun φ : N ⟶ S.obj M =>
      P'.map φ ≫ eqToHom (Functor.congr_obj w M) ≫ A.map ε)
    {u : K ⟶ M} (hu : P.map u ≫ ε = 𝟙 _) : IsIso (S.map u) := by
  let j := eqToIso w
  replace h (N) : Function.Bijective fun φ : N ⟶ S.obj M => P'.map φ ≫ j.hom.app M ≫ A.map ε := by
    simpa [j] using h N
  obtain ⟨ψ, hψ⟩ := P'.map_surjective (j.hom.app M ≫ A.map ε ≫ j.inv.app K)
  have := isIso_of_yoneda_map_bijective ψ fun N => by
    refine (Function.Bijective.of_comp_iff' ⟨P'.map_injective, P'.map_surjective⟩ _).1 ?_
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mpr
      (((Iso.homCongr (Iso.refl _) (j.symm.app K)).bijective.comp (h N)))
    simp [hψ]
  have h₁ : S.map u ≫ ψ = 𝟙 _ := P'.map_injective (by
    rw [P'.map_comp, hψ, P'.map_id]
    have h₂ := j.hom.naturality u
    rw [Functor.comp_map, Functor.comp_map] at h₂
    rw [reassoc_of% h₂, ← A.map_comp_assoc, hu]
    simp)
  have : IsIso (S.map u ≫ ψ) := by
    rw [h₁]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ψ

/-- **Pullback to prestacks of elements is fully faithful** if it is over points that reach all
others. -/
theorem full_and_faithful_pullbackCrystals_elementsProj (hF : HasSmoothElements F) {I : Type*}
    {a : I → V.obj} (ha : ∀ x, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
      ∃ (i : I) (y : V.obj) (m : x ⟶ y), Nonempty (a i ⟶ y) ∧ (V.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))
    (h : ∀ i, (pullbackCrystals (elementsProj (elementsPrestack V (coyoneda.obj (op (a i))))
        (CategoryOfElements.π _ ⋙ F))).Full ∧
      (pullbackCrystals (elementsProj (elementsPrestack V (coyoneda.obj (op (a i))))
        (CategoryOfElements.π _ ⋙ F))).Faithful) :
    (pullbackCrystals (elementsProj V F)).Full ∧
      (pullbackCrystals (elementsProj V F)).Faithful := by
  have := quasicategory_dgAlgebra k
  obtain ⟨R, ⟨adj⟩, -⟩ := exists_rightAdjoint_elementsProj hF
  have hu (K) : IsIso (adj.unit.app K) := by
    refine isIso_of_forall_valuesAt ha _ fun i => ?_
    let σ := elementsProj V (coyoneda.obj (op (a i)))
    let P' := elementsProj (elementsPrestack V (coyoneda.obj (op (a i)))) (σ.toFunctor ⋙ F)
    obtain ⟨_, _⟩ : (pullbackCrystals P').Full ∧ (pullbackCrystals P').Faithful := h i
    let A := elementsTransport σ (𝟙 (σ.toFunctor ⋙ F))
    have w : deRhamMap A ≫ deRhamMap (elementsProj V F) = deRhamMap P' ≫ deRhamMap σ :=
      (LanglandsTheory.Hecke.deRhamMap_comp _ _).symm.trans ((deRhamMap_congr
        (F := A.comp (elementsProj V F)) (G := P'.comp σ) rfl).trans
          (LanglandsTheory.Hecke.deRhamMap_comp _ _))
    have hsq := isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap (t := A) (a := P') (b := elementsProj V F) (s := σ)
        (isPullback_nerveMap_elementsMap (T := σ.toFunctor) (F := F) (Iso.refl _)) w) w
    have hPA : pullbackCrystals σ ⋙ pullbackCrystals P' =
        pullbackCrystals (elementsProj V F) ⋙ pullbackCrystals A :=
      (pullbackCrystals_comp (K := P'.comp σ) rfl).trans
        (pullbackCrystals_comp (F := A) (G := elementsProj V F) (K := P'.comp σ) rfl).symm
    obtain ⟨M, ε, h₁, h₂⟩ : ∃ (M : StableHomotopy (isStableCategory_qcoh V.deRham))
        (ε : (pullbackCrystals (elementsProj V F)).obj M ⟶
          (pullbackCrystals (elementsProj V F)).obj K),
        (∀ N, Function.Bijective fun φ : N ⟶ M => (pullbackCrystals (elementsProj V F)).map φ ≫ ε) ∧
        ∀ N, Function.Bijective fun φ : N ⟶ (pullbackCrystals σ).obj M =>
          (pullbackCrystals P').map φ ≫ eqToHom (Functor.congr_obj hPA M) ≫
            (pullbackCrystals A).map ε :=
      CoarseFunctor.exists_couniversal_of_leftFibration
        (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _))
        (hasPointwisePushforward_elementsProj hF) hsq w
        ((pullbackCrystals (elementsProj V F)).obj K)
    obtain ⟨v, hv⟩ := (h₁ _).2 (adj.counit.app ((pullbackCrystals (elementsProj V F)).obj K))
    have : IsIso v := isIso_of_yoneda_map_bijective v fun N => by
      refine (Function.Bijective.of_comp_iff' (h₁ N) _).1 ?_
      refine (congrArg Function.Bijective (funext fun φ => ?_)).mpr
        (adj.homEquiv N _).symm.bijective
      refine (congrArg (· ≫ ε) ((pullbackCrystals (elementsProj V F)).map_comp φ v)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv).trans
        (adj.homEquiv_counit _ _ _).symm)
    have h₃ : IsIso ((pullbackCrystals σ).map (adj.unit.app K ≫ v)) :=
      isIso_map_of_couniversal hPA (ε := ε) h₂ (by
        refine (congrArg (· ≫ ε) ((pullbackCrystals (elementsProj V F)).map_comp _ v)).trans ?_
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hv).trans
          (adj.left_triangle_components K)))
    rw [Functor.map_comp] at h₃
    exact IsIso.of_isIso_comp_right _ ((pullbackCrystals σ).map v)
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  exact ⟨adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful⟩

section Universal

variable {E : ClassicalPrestack k} (u : E.toBasedCategory ⥤ᵇ (elementsPrestack V F).toBasedCategory)
  [u.toFunctor.IsEquivalence]

omit [CharZero k] in
/-- Initial points over `y` are universal elements. -/
theorem existsUnique_of_isInitial {y : V.obj}
    {b : StructuredArrow y (u.comp (elementsProj V F)).toFunctor} (hb : IsInitial b) {c : V.obj}
    (f : y ⟶ c) (x : F.obj c) :
    ∃! g : (u.obj b.right).1 ⟶ c, b.hom ≫ g = f ∧ F.map g (u.obj b.right).2 = x := by
  let U : E.obj ⥤ F.Elements := u.toFunctor
  have : U.IsEquivalence := ‹_›
  let θ : U.obj (U.objPreimage ⟨c, x⟩) ≅ ⟨c, x⟩ := U.objObjPreimageIso _
  let s : StructuredArrow y (u.comp (elementsProj V F)).toFunctor :=
    StructuredArrow.mk (Y := U.objPreimage ⟨c, x⟩) (f ≫ θ.inv.1)
  let t : b ⟶ s := hb.to s
  have ht : b.hom ≫ (U.map t.right).1 = f ≫ θ.inv.1 := StructuredArrow.w t
  have hθ : θ.inv.1 ≫ θ.hom.1 = 𝟙 c := congrArg Subtype.val θ.inv_hom_id
  refine ⟨(U.map t.right ≫ θ.hom).1, ⟨?_, (U.map t.right ≫ θ.hom).2⟩, fun g hg => ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.hom.1) ht).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hθ).trans (Category.comp_id f))
  · let ρ : U.obj b.right ⟶ ⟨c, x⟩ := ⟨g, hg.2⟩
    obtain ⟨r, hr⟩ := U.map_surjective (ρ ≫ θ.inv)
    have h : StructuredArrow.homMk r ((congrArg (b.hom ≫ ·) (congrArg Subtype.val hr)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ.inv.1) hg.1))) = t := hb.hom_ext _ _
    have h₁ : ρ = U.map t.right ≫ θ.hom := by
      rw [← h]
      exact (Iso.comp_inv_eq θ).1 hr.symm
    exact congrArg Subtype.val h₁

/-- Pullback of crystals along an equivalence. -/
theorem isEquivalence_pullbackCrystals {W : ClassicalPrestack k}
    (u : E.toBasedCategory ⥤ᵇ W.toBasedCategory) [u.toFunctor.IsEquivalence] :
    (pullbackCrystals u).IsEquivalence :=
  StableHomotopy.isEquivalence_map (isEquivalence_dmodPullback_of_smooth
    (fun a b _ => ⟨u.toFunctor.map_injective, u.toFunctor.map_surjective⟩) fun a _ p => by
      let θ := u.toFunctor.objObjPreimageIso a
      let e := CommAlgCat.algEquivOfIso (W.p.mapIso θ.symm)
      exact ⟨u.toFunctor.objPreimage a, θ.inv, RingHom.Smooth.of_bijective e.bijective,
        (PrimeSpectrum.comapEquiv e.toRingEquiv).symm.surjective p⟩)

end Universal

variable {E : ClassicalPrestack k} {q : E.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- **Pullback of crystals is fully faithful if the fibres are affine spaces.** -/
theorem full_and_faithful_of_polynomial (hq : HasUniversalPoints q)
    (h : ∀ x : V.obj, IsReduced (V.p.obj x) →
      ∀ P : PrimeSpectrum (V.p.obj x), ∃ (y : V.obj) (m : x ⟶ y),
        (V.p.map m).hom.toRingHom.Smooth ∧
        P ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom) ∧
        ∀ b : StructuredArrow y q.toFunctor, IsInitial b → ∃ (n : ℕ)
          (e : E.p.obj b.right ≃ₐ[k] MvPolynomial (Fin n) (V.p.obj y)),
          ∀ a, e ((algebraMapOver b).hom a) = MvPolynomial.C a) :
    (pullbackCrystals q).Full ∧ (pullbackCrystals q).Faithful := by
  obtain ⟨F, u, hF, hu, _⟩ := exists_elements_of_hasUniversalPoints hq
  obtain ⟨q, w⟩ := q
  subst hu
  have hu := isEquivalence_pullbackCrystals u
  obtain ⟨_, _⟩ := full_and_faithful_pullbackCrystals_elementsProj hF
    (I := {y // ∀ b : StructuredArrow y (u.comp (elementsProj V F)).toFunctor, IsInitial b →
      ∃ (n : ℕ) (e : E.p.obj b.right ≃ₐ[k] MvPolynomial (Fin n) (V.p.obj y)),
        ∀ a, e ((algebraMapOver b).hom a) = MvPolynomial.C a}) (a := Subtype.val)
    (fun x hx P => by
      obtain ⟨y, m, hm, hP, hy⟩ := h x hx P
      exact ⟨⟨y, hy⟩, y, m, ⟨𝟙 y⟩, hm, hP⟩) fun y => by
      obtain ⟨b, ⟨hb⟩, -⟩ := hq y.1
      obtain ⟨n, e, he⟩ := y.2 b hb
      exact full_and_faithful_pullbackCrystals_slice (existsUnique_of_isInitial u hb)
        ((CommAlgCat.algEquivOfIso
          (eqToIso ((u.comp (elementsProj V F)).w_obj b.right))).trans e) he
  have e : pullbackCrystals (elementsProj V F) ⋙ pullbackCrystals u =
    pullbackCrystals (u.comp (elementsProj V F)) := pullbackCrystals_comp rfl
  exact e ▸ ⟨inferInstance, inferInstance⟩

end SatakeTheory.MainEquivalence
