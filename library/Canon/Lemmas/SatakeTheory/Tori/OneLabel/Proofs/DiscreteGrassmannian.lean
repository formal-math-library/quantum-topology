import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.Detection
import Canon.Lemmas.LanglandsTheory.ChartDetect.SectionCover
import Canon.Lemmas.LanglandsTheory.Tori.Position
import Canon.Lemmas.LanglandsSpectral.TORI.DetLineTorus
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionMaps

/-!
# Varieties quasi-finite over the affine Grassmannian of a torus

The affine Grassmannian of a torus is discrete: a variety with finitely many rational points over
each of its rational points is a point.

## Main results

* `SatakeTheory.Tori.surjective_algebraMap_of_finite`: domains with finitely many points that lift to
  a larger domain.
* `SatakeTheory.Tori.surjective_algebraMap_of_torus`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
open ClassicalLanglands InfinityCat LanglandsStatement LanglandsTheory LanglandsTheory.ChainMoves
open LanglandsStatement.FactorisationOperation (labelMap)
open scoped MonObj

namespace SatakeTheory.Tori

/-- **A domain is the field** when only finitely many of its rational points are images of those of
a non-empty open of a variety that dominates it. -/
theorem surjective_algebraMap_of_finite {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B] {i : A →ₐ[k] B}
    (hi : Function.Injective i) {g : B} (hg : g ≠ 0)
    (h : {f : A →ₐ[k] k | ∃ z : B →ₐ[k] k, z g ≠ 0 ∧ z.comp i = f}.Finite) :
    Function.Surjective (algebraMap k A) := by
  classical
  intro a
  let S := h.toFinset.image fun f => f a
  let q := g * ∏ s ∈ S, (i a - algebraMap k B s)
  have hq : q ∈ Ideal.jacobson (⊥ : Ideal B) := Ideal.mem_sInf.2 fun {m} ⟨_, hm⟩ => by
    obtain ⟨z, rfl⟩ := exists_algHom_ker_eq (k := k) m
    rw [RingHom.mem_ker]
    by_cases hz : z g = 0
    · exact (map_mul z _ _).trans (by rw [hz, zero_mul])
    · refine (map_mul z _ _).trans (mul_eq_zero_of_right _ ?_)
      rw [map_prod]
      refine Finset.prod_eq_zero (i := z (i a)) (Finset.mem_image.2
        ⟨z.comp i, h.mem_toFinset.2 ⟨z, hz, rfl⟩, rfl⟩) ?_
      rw [map_sub, z.commutes]
      exact sub_self _
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  rw [this.out Ideal.isPrime_bot.isRadical, Ideal.mem_bot, mul_eq_zero,
    Finset.prod_eq_zero_iff] at hq
  obtain ⟨s, -, hs⟩ := hq.resolve_left hg
  exact ⟨s, hi ((i.commutes s).trans (sub_eq_zero.1 hs).symm)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {x : testScheme (CommAlgCat.of k k) ⟶ X}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Over a larger variety a family of points of the affine Grassmannian of a torus has one position
on a non-empty open. -/
theorem exists_cover_positionShape (hT : Function.Injective P.torus)
    (a : (grassmannianGerbeAt (H := H) x).obj) [IsDomain ((grassmannianGerbeAt (H := H) x).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbeAt (H := H) x).p.obj a)] :
    ∃ (b : (grassmannianGerbeAt (H := H) x).obj) (m : a ⟶ b)
      (g : (grassmannianGerbeAt (H := H) x).p.obj b) (l : Λ →+ ℤ),
      IsDomain ((grassmannianGerbeAt (H := H) x).p.obj b) ∧
      Algebra.FiniteType k ((grassmannianGerbeAt (H := H) x).p.obj b) ∧
      Function.Injective ((grassmannianGerbeAt (H := H) x).p.map m).hom ∧ g ≠ 0 ∧
      ∀ (c : (grassmannianGerbeAt (H := H) x).obj) (f : b ⟶ c),
        IsUnit (((grassmannianGerbeAt (H := H) x).p.map f).hom g) →
          HasPositionShape c.obj.obj P l := by
  let Y := grassmannianGerbeAt (H := H) x
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj
  have : IsDomain A.point.chain.algebra := ‹IsDomain (Y.p.obj a)›
  have : Algebra.FiniteType k A.point.chain.algebra := ‹Algebra.FiniteType k (Y.p.obj a)›
  obtain ⟨R, _, _, _, hR, i, hi, -, hsec⟩ := exists_section_after_cover
    (A.point.chain.discOn Set.univ) (punctured_discOn A)
    (A.point.chain.torsor ((ChainPoint.endNode A.isHecke).around Set.univ))
  obtain ⟨b, m, e, hm⟩ :=
    exists_pushforward (X := Y) a (A := CommAlgCat.of k R) (CommAlgCat.ofHom i)
  have hm' : CommAlgCat.ofHom i ≫ e.inv = Y.p.map m := (Iso.comp_inv_eq e).2 hm.symm
  let B : RootedGrassmannianPoint k H X 0 := b.obj.obj
  let f : A ⟶ B := m.hom.hom
  let ε := CommAlgCat.algEquivOfIso e
  have hB : IsDomain (Y.p.obj b) := ε.toMulEquiv.isDomain _
  have : IsDomain B.point.chain.algebra := hB
  obtain ⟨t, ht⟩ := hsec (B.point.chain.discOn Set.univ) (ChainPoint.pushDiscHom f.hom.chain
    (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)) (punctured_discOn B) e.inv.hom
      (congrArg CommAlgCat.Hom.hom (hm'.trans (Category.id_comp _).symm))
  let T := ChainPoint.pushTorsor f.hom.chain (L := Set.univ) (L' := Set.univ) (endNode_le_lift f)
  let s := T.isPullback.lift t (𝟙 _) (ht.trans (Category.id_comp _).symm)
  have hs : s ≫ (B.point.chain.torsor
      ((ChainPoint.endNode B.isHecke).around Set.univ)).proj = 𝟙 _ := T.isPullback.lift_snd _ _ _
  obtain ⟨c, hc, -⟩ := existsUnique_isMove B.startNode_le_offNode
    ((ChainPoint.endNode B.isHecke).around_le_offPoints _) B.frame_proj hs
  obtain ⟨g, hg, l, hl⟩ := exists_positionShape_of_isMove hT hs hc ⊥
  refine ⟨b, m, g, l, hB, Algebra.FiniteType.equiv hR ε.symm, hm' ▸ ε.symm.injective.comp hi, hg,
    fun c f hf => hl _ f.hom.hom hf⟩

/-- Rational points of one position in the affine Grassmannian of a torus are isomorphic. -/
theorem exists_hom_of_isAt (hH : HopfAlgebra.IsReductive k H) (hT : Function.Injective P.torus)
    {l : Λ →+ ℤ} {a b : (grassmannianGerbeAt (H := H) x).obj}
    (ea : (grassmannianGerbeAt (H := H) x).p.obj a ≅ CommAlgCat.of k k)
    (eb : (grassmannianGerbeAt (H := H) x).p.obj b ≅ CommAlgCat.of k k)
    (ha : HasPositionShape a.obj.obj P l) (hb : HasPositionShape b.obj.obj P l) :
    ∃ f : a ⟶ b, (grassmannianGerbeAt (H := H) x).p.map f = ea.hom ≫ eb.inv := by
  have := LanglandsSpectral.isCocomm_of_injective hT
  have : IsCommMonObj (hopfGroup k H) :=
    inferInstanceAs (IsCommMonObj ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  let A : RootedGrassmannianPoint k H X 0 := a.obj.obj
  let B : RootedGrassmannianPoint k H X 0 := b.obj.obj
  let e : A.point.chain.algebra ≅ B.point.chain.algebra := ea ≪≫ eb.symm
  let ra : k ≃+* A.point.chain.algebra := (CommAlgCat.algEquivOfIso ea.symm).toRingEquiv
  let rb : k ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eb.symm).toRingEquiv
  have : IsLocalRing A.point.chain.algebra := ra.isLocalRing
  have : IsLocalRing B.point.chain.algebra := rb.isLocalRing
  have hA : ∀ i, A.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x := a.property
  have hB : ∀ i, B.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra)) ≫ x := b.property
  have hp : ∀ i, B.point.chain.points i = testHom e.hom ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i) := fun i => by
    rw [hA, hB, ← Category.assoc, ← PuncturedDiscData.testHom_comp]
    exact congrArg (fun g => testHom g ≫ x)
      (CommAlgCat.hom_ext (AlgHom.ext fun r => (e.hom.hom.commutes r).symm))
  obtain ⟨f, hf⟩ := exists_hom_of_hasPositionShape hH (A := A) (B := B) (fun c _ => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (rb.symm c)
    exact ⟨rb z, by rw [← map_mul, ← hz, RingEquiv.apply_symm_apply]⟩) _ hp ha hb
  exact ⟨ObjectProperty.homMk (ObjectProperty.homMk f), hf⟩

/-- **The affine Grassmannian of a torus is discrete.** -/
theorem surjective_algebraMap_of_torus (hH : HopfAlgebra.IsReductive k H)
    (hT : Function.Injective P.torus) (a : (grassmannianGerbeAt (H := H) x).obj)
    [IsDomain ((grassmannianGerbeAt (H := H) x).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbeAt (H := H) x).p.obj a)]
    (hfin : HasFiniteRationalFibres _ a) :
    Function.Surjective (algebraMap k ((grassmannianGerbeAt (H := H) x).p.obj a)) := by
  let Y := grassmannianGerbeAt (H := H) x
  obtain ⟨b, m, g, l, _, _, hm, hg, hl⟩ := exists_cover_positionShape hT a
  refine surjective_algebraMap_of_finite hm hg ?_
  rcases Set.eq_empty_or_nonempty {f : Y.p.obj a →ₐ[k] k | ∃ z : Y.p.obj b →ₐ[k] k,
    z g ≠ 0 ∧ z.comp (Y.p.map m).hom = f} with h | ⟨_, z₀, hz₀, rfl⟩
  · exact h ▸ Set.finite_empty
  have key : ∀ z : Y.p.obj b →ₐ[k] k, z g ≠ 0 → ∃ (c : Y.obj) (n : b ⟶ c)
      (e : Y.p.obj c ≅ CommAlgCat.of k k), Y.p.map n ≫ e.hom = CommAlgCat.ofHom z ∧
        HasPositionShape c.obj.obj P l := fun z hz => by
    obtain ⟨c, n, e, hn⟩ := exists_pushforward (X := Y) b (A := CommAlgCat.of k k)
      (CommAlgCat.ofHom z)
    refine ⟨c, n, e, hn, hl c n ?_⟩
    refine (isUnit_map_iff (CommAlgCat.algEquivOfIso e) _).1 ?_
    exact (congrArg IsUnit (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hn) g)).mpr
      (isUnit_iff_ne_zero.2 hz)
  obtain ⟨c, n, e, hn, hc⟩ := key z₀ hz₀
  have := hfin c ⟨e⟩
  refine (Set.finite_range fun φ : {f : Y.p.obj a ⟶ Y.p.obj c // ∃ φ : a ⟶ c, Y.p.map φ = f} =>
    (φ.1 ≫ e.hom).hom).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c', n', e', hn', hc'⟩ := key z hz
  obtain ⟨f, hf⟩ := exists_hom_of_isAt hH hT e' e hc' hc
  refine ⟨⟨_, m ≫ n' ≫ f, rfl⟩, congrArg CommAlgCat.Hom.hom (?_ :
    Y.p.map (m ≫ n' ≫ f) ≫ e.hom = Y.p.map m ≫ CommAlgCat.ofHom z)⟩
  rw [Y.p.map_comp, Y.p.map_comp, hf]
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
  exact congrArg (Y.p.map m ≫ ·) hn'

end SatakeTheory.Tori

end
