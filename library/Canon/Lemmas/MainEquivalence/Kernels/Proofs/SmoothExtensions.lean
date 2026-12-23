import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SmoothColours

/-!
# Sheaves that vanish at extensions of smooth families

Let `x` be a family of points over an algebra of finite type with an ideal.  A sheaf vanishes at all
points under `x` where the ideal generates the unit ideal as soon as every smooth connected family
of such points has a dominant extension along which the sheaf vanishes.

## Main results

* `SatakeTheory.MainEquivalence.zeroColours_of_smoothExtensions`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor restrictPointsι)
open LanglandsTheory.Kashiwara (CutOut)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {T : ClassicalPrestack k} {x : T.obj}

/-- The chosen point over the map of algebras of a morphism maps to the target. -/
theorem nonempty_pointLift_hom {a : T.obj} (m : x ⟶ a) :
    Nonempty (pointLift x ⟨T.p.obj a, T.p.map m⟩ ⟶ a) := by
  let e : (coyoneda.obj (op (T.p.obj x))).Elements := ⟨T.p.obj a, T.p.map m⟩
  obtain ⟨θ, -, -⟩ := T.exists_factor (pointLiftHom x e) m (eqToHom (obj_pointLift x e)) (by
    rw [map_pointLiftHom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  exact ⟨θ⟩

/-- The points of an affine scheme at which an ideal of finite type vanishes or generates the unit
ideal. -/
theorem cutOut_ideal {A : CommAlgCat.{u} k} {I : Ideal A} (hI : I.FG) :
    CutOut (ofFunctor (coyoneda.obj (op A))) {z | I.map z.2.hom = ⊥} {z | I.map z.2.hom = ⊤} :=
  fun z _ => by
  classical
  obtain ⟨s, rfl⟩ := hI
  refine ⟨s.image z.2.hom, fun b φ _ => ?_⟩
  have h : (Ideal.span (s : Set A)).map b.2.hom =
      Ideal.span (φ.1.hom '' (s.image z.2.hom : Finset z.1)) := by
    rw [Ideal.map_span, Finset.coe_image, Set.image_image]
    exact congrArg Ideal.span (Set.image_congr fun y _ =>
      (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom φ.2) y).symm)
  refine ⟨(congrArg (· = ⊥) h).to_iff.trans (Ideal.span_eq_bot.trans ?_),
    (congrArg (· = ⊤) h).to_iff⟩
  simp only [Set.forall_mem_image]
  rfl

/-- **Sheaves that vanish at extensions of smooth families** vanish at all points under `x` where
the ideal generates the unit ideal. -/
theorem zeroColours_of_smoothExtensions [CharZero k] [Algebra.FiniteType k (T.p.obj x)]
    (I : Ideal (T.p.obj x)) {K : sheafColours T.deRham}
    (h : ∀ {a : T.obj} (u : x ⟶ a), Algebra.Smooth k (T.p.obj a) → IsDomain (T.p.obj a) →
      I.map (T.p.map u).hom = ⊤ → ∃ (b : T.obj) (m : a ⟶ b), Nontrivial (T.p.obj b) ∧
        Function.Injective (T.p.map m).hom ∧
          IsZero ((colourPullback (deRhamMap (pointsTo b))).obj K)) :
    zeroColours {a | ∃ u : x ⟶ a, I.map (T.p.map u).hom = ⊤} K := by
  have := isEquivalence_toSheafColours T.deRham
  have e := (toSheafColours T.deRham).objObjPreimageIso K
  generalize (toSheafColours T.deRham).objPreimage K = N at e
  rw [zeroColours_iff e]
  let W : ClassicalPrestack k := ofFunctor (coyoneda.obj (op (T.p.obj x)))
  let D : ObjectProperty W.obj := fun z => I.map z.2.hom = ⊤
  have hD {R S : CommAlgCat.{u} k} {f : T.p.obj x ⟶ R} (i : R ⟶ S) (hf : I.map f.hom = ⊤) :
      I.map (f ≫ i).hom = ⊤ :=
    (Ideal.map_map f.hom.toRingHom i.hom.toRingHom).symm.trans
      ((congrArg (Ideal.map i.hom.toRingHom) hf).trans (Ideal.map_top _))
  have hD' {z w : W.obj} (φ : z ⟶ w) (hz : D z) : D w :=
    (congrArg (fun f : T.p.obj x ⟶ w.1 => I.map f.hom = ⊤) φ.2).mp (hD φ.1 hz)
  have := Algebra.FiniteType.isNoetherianRing k (T.p.obj x)
  -- the inverse image on the points of the algebra of `x`
  have hN : ZeroOver {z | D z} ((crystalPullback (pointsTo x)).obj N) := by
    let x₀ : W.obj := ⟨T.p.obj x, 𝟙 (T.p.obj x)⟩
    refine Set.univ_inter {z | D z} ▸ zeroOver_of_smoothPoints (W := W)
      (fun a _ => ⟨x₀, ‹_›, ⟨⟨a.2, Category.id_comp (X := T.p.obj x) a.2⟩⟩⟩)
      cutOut_univ (cutOut_ideal I.fg_of_isNoetherianRing) fun a ha hs hd => ?_
    obtain ⟨b, m, hb, hm, hz⟩ := h (pointLiftHom x a) ((obj_pointLift x a).symm ▸ hs)
      ((obj_pointLift x a).symm ▸ hd) ((map_pointLiftHom x a).symm ▸ hD _ ha.2)
    let b' : W.obj := ⟨T.p.obj b, T.p.map (pointLiftHom x a ≫ m)⟩
    obtain ⟨θ, -, -⟩ := T.exists_factor (pointLiftHom x a ≫ m) (pointLiftHom x b')
      (eqToHom (obj_pointLift x b').symm) (map_pointLiftHom x b')
    refine ⟨b', ⟨eqToHom (obj_pointLift x a).symm ≫ T.p.map m, ?_⟩, hb, ?_, ?_⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_pointLiftHom x a).symm).trans
        (T.p.map_comp _ _).symm)
    · exact hm.comp (ConcreteCategory.bijective_of_isIso (eqToHom (obj_pointLift x a).symm)).1
    · have hz' := (zeroOver_pullback_iff (G := pointsTo x)).2 fun y hy =>
        zeroOver_reached ((isZero_colourPullback_iff_of_iso e _).1 hz) y hy.1
      refine isZero_iff_zeroOver_univ.2 ((zeroOver_pullback_iff (O := Set.univ)).2 ?_)
      rintro y ⟨-, c, hc⟩
      exact hz' y (hc ▸ reached_pointsTo (θ ≫ (pointsTo x).map (pointLiftHom b' c)))
  let ι := restrictPointsι W D hD'
  have hι : IsZero ((crystalPullback ι).obj ((crystalPullback (pointsTo x)).obj N)) := by
    refine isZero_iff_zeroOver_univ.2 ((zeroOver_pullback_iff (G := ι) (O := Set.univ)).2 ?_)
    rintro y ⟨-, z, hz⟩
    exact hN y (hz ▸ z.property)
  have hι' : IsZero ((crystalPullback (ι.comp (pointsTo x))).obj N) := by
    rwa [crystalPullback_comp]
  rintro y ⟨u, hu⟩
  exact zeroOver_reached hι' y ⟨⟨⟨_, T.p.map u⟩, hu⟩, nonempty_pointLift_hom u⟩

end SatakeTheory.MainEquivalence

end
