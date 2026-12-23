import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.AffineStages
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# Covers of the affine parts of a prestack

If a prestack is an increasing union of affine parts, then each part is covered by the points of the
algebra of its universal point.  These map fully faithfully to the prestack over reduced algebras.

## Main results

* `SatakeTheory.CoarseFunctor.AffineStages.exists_cover`
-/

universe u

open CategoryTheory Opposite DerivedGeometry LanglandsSpectral AlgebraicGeometry

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {Z : ClassicalPrestack k}

/-- Equalities of algebras are smooth and reach all primes. -/
theorem smooth_eqToHom {A B : CommAlgCat.{u} k} {f : A ⟶ B} (e : A = B) (h : f = eqToHom e)
    (p : PrimeSpectrum A) :
    f.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f.hom.toRingHom) := by
  subst e h
  exact ⟨RingHom.Smooth.id _, p, rfl⟩

section

variable (z : Z.obj)

/-- **The points of an algebra of a point with at most one map to each reduced point** are a full
subcategory on reduced points. -/
theorem bijective_map_pointsTo
    (hz : ∀ a : Z.obj, _root_.IsReduced (Z.p.obj a) → Subsingleton (z ⟶ a))
    (a b : (coyoneda.obj (op (Z.p.obj z))).Elements) (hb : _root_.IsReduced b.1) :
    Function.Bijective ((pointsTo z).map : (a ⟶ b) → _) := by
  have hmap : ∀ φ : a ⟶ b, Z.p.map ((pointsTo z).map φ) =
      eqToHom (obj_pointLift z a) ≫ φ.1 ≫ eqToHom (obj_pointLift z b).symm :=
    fun φ => (existsUnique_pointLiftMap z φ).choose_spec.1.1
  refine ⟨fun φ φ' h => CategoryOfElements.ext _ _ _ ?_, fun ψ => ?_⟩
  · have := (hmap φ).symm.trans ((congrArg Z.p.map h).trans (hmap φ'))
    exact (cancel_mono _).1 ((cancel_epi _).1 this)
  · have e : pointLiftHom z a ≫ ψ = pointLiftHom z b :=
      (hz _ ((obj_pointLift z b).symm ▸ hb)).elim _ _
    have e' : (a.2 ≫ eqToHom (obj_pointLift z a).symm) ≫ Z.p.map ψ =
        b.2 ≫ eqToHom (obj_pointLift z b).symm :=
      (congrArg (· ≫ Z.p.map ψ) (map_pointLiftHom z a)).symm.trans ((Z.p.map_comp _ _).symm.trans
        ((congrArg Z.p.map e).trans (map_pointLiftHom z b)))
    have key : ∀ {A A' B B' C : CommAlgCat.{u} k} (hA : A' = A) (hB : B' = B) (f : C ⟶ A)
        (h : C ⟶ B) (p : A' ⟶ B'), (f ≫ eqToHom hA.symm) ≫ p = h ≫ eqToHom hB.symm →
        ∃ g : A ⟶ B, f ≫ g = h ∧ p = eqToHom hA ≫ g ≫ eqToHom hB.symm := by
      rintro A _ B _ C rfl rfl f h p e
      exact ⟨p, by simpa using e, by simp⟩
    obtain ⟨g, hg, hp⟩ := key (obj_pointLift z a) (obj_pointLift z b) _ _ _ e'
    let φ : a ⟶ b := CategoryOfElements.homMk a b g hg
    exact ⟨φ, ((existsUnique_pointLiftMap z φ).choose_spec.2 ψ ⟨hp, e⟩).symm⟩

/-- They cover the reduced points that receive a map. -/
theorem coversLocus_pointsTo {S : Set Z.obj}
    (hS : ∀ a : Z.obj, _root_.IsReduced (Z.p.obj a) → (a ∈ S ↔ Nonempty (z ⟶ a))) :
    CoversLocus (pointsTo z) S where
  mem b hb := (hS _ ((obj_pointLift z b).symm ▸ hb)).2 ⟨pointLiftHom z b⟩
  exists_smooth a ha hred p := by
    obtain ⟨m⟩ := (hS a hred).1 ha
    let b : (coyoneda.obj (op (Z.p.obj z))).Elements := ⟨Z.p.obj a, Z.p.map m⟩
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Z.existsUnique_factor m (pointLiftHom z b)
      (eqToHom (obj_pointLift z b).symm) (map_pointLiftHom z b).symm
    exact ⟨b, χ, smooth_eqToHom _ hχ p⟩

end

/-- Along an isomorphism of functors covers and full subcategories on reduced points are kept. -/
theorem ofFunctorMap_comp {F₀ F₁ : CommAlgCat.{u} k ⥤ Type u} (α : F₀ ≅ F₁)
    {Φ : (ClassicalPrestack.ofFunctor F₁).toBasedCategory ⥤ᵇ Z.toBasedCategory} {S : Set Z.obj}
    (hΦ : CoversLocus Φ S)
    (hff : ∀ a b : F₁.Elements, _root_.IsReduced b.1 → Function.Bijective (Φ.map : (a ⟶ b) → _)) :
    CoversLocus ((ClassicalPrestack.ofFunctorMap α.hom).comp Φ) S ∧
      ∀ a b : F₀.Elements, _root_.IsReduced b.1 → Function.Bijective
        (((ClassicalPrestack.ofFunctorMap α.hom).comp Φ).map : (a ⟶ b) → _) := by
  refine ⟨⟨fun b hb => hΦ.mem _ hb, fun a ha hred p => ?_⟩, fun a b hb => ?_⟩
  · obtain ⟨⟨B, b⟩, m, hm⟩ := hΦ.exists_smooth a ha hred p
    obtain ⟨b, rfl⟩ : ∃ b', α.hom.app B b' = b := ⟨α.inv.app B b, α.inv_hom_id_app_apply B b⟩
    exact ⟨⟨B, b⟩, m, hm⟩
  · refine (hff _ _ hb).comp ⟨fun f g h => CategoryOfElements.ext _ _ _
      (congrArg (fun m => m.1) h), fun f => ⟨CategoryOfElements.homMk a b f.1 ?_, rfl⟩⟩
    have h := (NatTrans.naturality_apply α.hom f.1 a.2).trans f.2
    exact (α.hom_inv_id_app_apply _ _).symm.trans
      ((congrArg (α.inv.app b.1) h).trans (α.hom_inv_id_app_apply _ _))

/-- **Each part is covered by the scheme of its universal point**, which maps fully faithfully to
the prestack over reduced algebras. -/
theorem AffineStages.exists_cover (T : AffineStages Z) (n : ℕ) :
    ∃ Φ : (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj
        ((algSpec (.of k)).obj (op (Z.p.obj (T.point n)))))).toBasedCategory ⥤ᵇ Z.toBasedCategory,
      CoversLocus Φ (T.part n) ∧ ∀ a b : (ClassicalPrestack.ofFunctor
        ((Scheme.schemePoints (.of k)).obj ((algSpec (.of k)).obj
          (op (Z.p.obj (T.point n)))))).obj, _root_.IsReduced b.1 →
            Function.Bijective (Φ.map : (a ⟶ b) → _) :=
  ⟨_, ofFunctorMap_comp (coyonedaIsoSchemePoints (Z.p.obj (T.point n))).symm
    (coversLocus_pointsTo _ (T.mem_part_iff n)) (bijective_map_pointsTo _ (T.subsingleton_hom n))⟩

end SatakeTheory.CoarseFunctor
