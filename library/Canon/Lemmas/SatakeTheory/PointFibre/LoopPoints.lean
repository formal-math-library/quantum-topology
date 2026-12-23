import Canon.Lemmas.LanglandsTheory.Grassmannian.RootSign
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Discs
import Canon.Lemmas.LanglandsTheory.RootedMorphisms.Rigidity
import Canon.Lemmas.LanglandsTheory.UnitLocus.Rigid
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes
import Canon.Lemmas.SatakeTheory.PointFibre.RationalClasses
import Canon.Lemmas.SatakeTheory.PointWindow.LevelClass

/-!
# Morphisms of rational points of the Grassmannian and cosets of loops

For a connected reductive group over an algebraically closed field of characteristic zero the
rational points of the Grassmannian with roots at a rational point `x` of the curve are glued by
loops.  Two of them have a morphism exactly when the loops differ by an arc on the right, so their
isomorphism classes are `G(k((t))) / G(k[[t]])`.  A rational point has exactly two automorphisms,
the signs of its root.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.3.6 and Section 3.1.

## Main results

* `SatakeTheory.PointFibre.exists_points_hom_iff`: morphisms and cosets.
* `SatakeTheory.PointFibre.natCard_hom_self`: automorphisms.
* `SatakeTheory.PointFibre.exists_hom_eq_id_iff`: the identity of the chain keeps one trivialisation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement InfinityCat HopfAlgebra
open LanglandsTheory.RootedMorphisms (IsSigns signHom signHom_one exists_signs)

namespace SatakeTheory.PointFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The identity of the chain with roots is a morphism to the chain with another trivialisation only
if the two trivialisations are equal. -/
theorem exists_hom_eq_id_iff [IsProper X.hom] {n : ℕ} (A : RootedGrassmannianPoint k H X n)
    {F : testScheme (PuncturedDiscData.functionsFunctor.obj (A.point.chain.discOn Set.univ)) ⟶
      (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).tot}
    (hF : F ≫ (A.point.chain.torsor ((ChainPoint.startNode A.isHecke).around Set.univ)).proj =
      𝟙 _) :
    (∃ f : RootedGrassmannianPoint.Hom A ⟨A.point, A.operation_eq, F, hF⟩, f.hom = 𝟙 A.point) ↔
      F = A.frame := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨_, _, h⟩, rfl⟩
    exact (RootedGrassmannianPoint.startMap (𝟙 A.point)).isPullback.hom_ext
      (h.trans (RootedGrassmannianPoint.frame_eq_id A).symm) (hF.trans A.frame_proj.symm)
  · subst h
    exact ⟨𝟙 A, rfl⟩

variable [IsSmoothProjectiveCurve X.hom]

/-- A morphism between rational points of the fibre at a rational point is an isomorphism. -/
theorem nonempty_hom_iff_iso {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (a b : (grassmannianGerbeAt (H := H) x).obj)
    (ea : a.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k)
    (eb : b.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k) :
    Nonempty (RootedGrassmannianPoint.Hom a.obj.obj b.obj.obj) ↔ Nonempty (a ≅ b) := by
  refine ⟨fun ⟨φ⟩ => ?_, fun ⟨ψ⟩ => ⟨ψ.hom.hom.hom⟩⟩
  let ψ : a ⟶ b := ObjectProperty.homMk (ObjectProperty.homMk φ)
  have hψ : (grassmannianGerbeAt (H := H) x).p.map ψ = (ea ≪≫ eb.symm).hom := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
    obtain ⟨c, rfl⟩ := (CommAlgCat.algEquivOfIso ea.symm).surjective r
    exact ((φ.hom.chain.map.hom.comp (CommAlgCat.algEquivOfIso ea.symm).toAlgHom).commutes
        c).trans (((ea ≪≫ eb.symm).hom.hom.comp
          (CommAlgCat.algEquivOfIso ea.symm).toAlgHom).commutes c).symm
  have := (grassmannianGerbeAt (H := H) x).isStronglyCocartesian ψ
  have : IsIso ((grassmannianGerbeAt (H := H) x).p.map ψ) := hψ ▸ Iso.isIso_hom _
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (grassmannianGerbeAt (H := H) x).p
    ((grassmannianGerbeAt (H := H) x).p.map ψ) ψ
  exact ⟨asIso ψ⟩

variable [IsAlgClosed k] [CharZero k]

/-- **The rational points of the Grassmannian at a point of the curve are the cosets of the arcs
in the loops**: every loop gives one, the points of two loops have a morphism exactly when the loops
differ by an arc on the right, and there are no others. -/
theorem exists_points_hom_iff [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ A : LoopGroup k H k → RootedGrassmannianPoint k H X 0,
      (∀ g, ∃ e : CommAlgCat.of k k ≅ (A g).point.chain.algebra,
        ∀ i, testHom e.hom ≫ x = (A g).point.chain.points i) ∧
      (∀ g h, Nonempty (RootedGrassmannianPoint.Hom (A g) (A h)) ↔
        ∃ a, g * ArcGroup.toLoopGroup k H k a = h) ∧
      ∀ (B : RootedGrassmannianPoint k H X 0) (e : CommAlgCat.of k k ≅ B.point.chain.algebra),
        (∀ i, testHom e.hom ≫ x = B.point.chain.points i) →
          ∃ g, Nonempty (RootedGrassmannianPoint.Hom (A g) B) := by
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType k H›
  obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer (ratPoint x)
  choose a e he using fun g : LoopGroup k H k =>
    exists_pointClass_eq (H := H) ht hH (loopTorsorClass k H (CommAlgCat.of k k) g)
  have hid {R : CommAlgCat.{u} k} (f : CommAlgCat.of k k ⟶ R) :
      f = CommAlgCat.ofHom (Algebra.ofId k R) := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hiff (a b : (grassmannianGerbeAt (H := H) x).obj)
      (ea : a.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k)
      (eb : b.obj.obj.point.chain.algebra ≅ CommAlgCat.of k k) :
      Nonempty (RootedGrassmannianPoint.Hom a.obj.obj b.obj.obj) ↔
        (torsorGrassmannian (hopfGroup k H)).map ea.hom (pointClass a.obj.obj ht a.property) =
          (torsorGrassmannian (hopfGroup k H)).map eb.hom
            (pointClass b.obj.obj ht b.property) := by
    rw [nonempty_hom_iff_iso a b ea eb, nonempty_iso_iff_pointClass_eq ht hH a b ea eb]
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [← hc, ← Functor.map_comp_apply]
      simp
    · rw [Iso.trans_hom, Functor.map_comp_apply, hc, ← Functor.map_comp_apply]
      simp
  refine ⟨fun g => (a g).obj.obj, fun g => ⟨(e g).symm, fun i => ?_⟩, fun g h => ?_,
    fun B eB hB => ?_⟩
  · rw [(a g).property i, hid (e g).symm.hom]
  · rw [hiff (a g) (a h) (e g) (e h), he, he]
    exact SatakeTheory.OneLabel.loopTorsorClass_eq_iff (R := CommAlgCat.of k k)
  · let b : (grassmannianGerbeAt (H := H) x).obj :=
      ⟨⟨B, LanglandsTheory.Grassmannian.hasBaseChanges_point hH B⟩, fun i => by
        rw [← hB i, hid eB.hom]⟩
    obtain ⟨g, hg⟩ := exists_loopTorsorClass_eq ((torsorGrassmannian (hopfGroup k H)).map
      eB.symm.hom (pointClass b.obj.obj ht b.property))
    exact ⟨g, (hiff (a g) b (e g) eB.symm).2 ((he g).trans hg)⟩

/-- An endomorphism of a rational point is the identity on the chain. -/
theorem chain_eq_id {A : RootedGrassmannianPoint k H X 0}
    (e : A.point.chain.algebra ≅ CommAlgCat.of k k) (φ : RootedGrassmannianPoint.Hom A A) :
    φ.hom.chain = ChainPoint.Hom.id A.point.chain := by
  have hl : Nonempty (FactorisationOperation.Label A.point.chain.operation) ∧
      Subsingleton (FactorisationOperation.Label A.point.chain.operation) := by
    rw [A.operation_eq]
    exact ⟨⟨(0 : Fin 1)⟩, inferInstanceAs (Subsingleton (Fin 1))⟩
  obtain ⟨⟨i₀⟩, _⟩ := hl
  have hid : CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra) = e.inv :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer
    (ratPoint (testHom e.hom ≫ A.point.chain.points i₀))
  obtain ⟨s, hs⟩ := exists_lastSection ht (A := A) (fun i => by
    rw [Subsingleton.elim i i₀, ← Category.assoc, ← PuncturedDiscData.testHom_comp, hid,
      e.hom_inv_id, PuncturedDiscData.testHom_id]
    exact (Category.id_comp _).symm) e
  exact LanglandsTheory.UnitLocus.chain_eq_of_section hs φ (𝟙 A)
    ((cancel_epi e.inv).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _)))

/-- **A rational point has exactly two automorphisms**, the signs of its root. -/
theorem natCard_hom_self [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (A : RootedGrassmannianPoint k H X 0)
    (e : A.point.chain.algebra ≅ CommAlgCat.of k k) :
    Nat.card (RootedGrassmannianPoint.Hom A A) = 2 := by
  have hρ : (FactorisationOperation.heckeInputs A.point.chain.operation).Subsingleton := by
    rw [A.operation_eq]
    exact fun a _ b _ => Subsingleton.elim (α := Fin 1) a b
  have := LocalHecke.subsingleton_rootSet hρ
  have ⟨D⟩ := LanglandsTheory.Grassmannian.nonempty_rootSet A
  have : IsDomain A.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso e).toMulEquiv.isDomain k
  have h2 : (2 : A.point.chain.algebra) ≠ 0 := fun h => two_ne_zero (α := k) <|
    (map_ofNat (CommAlgCat.algEquivOfIso e) 2).symm.trans
      ((congrArg (CommAlgCat.algEquivOfIso e) h).trans (map_zero _))
  obtain ⟨σ, -, -, hσ⟩ := LanglandsTheory.Grassmannian.exists_involution_ne_id A h2
  have hs (φ : RootedGrassmannianPoint.Hom A A) :
      ∃ ε, ∃ hε : IsSigns A.point ε, signHom hε = φ.hom ∧ (ε = 1 ∨ ε = -1) := by
    obtain ⟨⟨ε, hε⟩, h⟩ := exists_signs
      (LanglandsTheory.RootedMorphisms.isRigid_of_isReductive hH A.point.chain) (chain_eq_id e φ)
    refine ⟨ε, hε, h, (mul_self_eq_one_iff.1 (hε.1 D)).imp (fun h => funext fun D' => ?_)
      fun h => funext fun D' => ?_⟩ <;> rw [Subsingleton.elim D' D, h] <;> rfl
  refine Nat.card_eq_two_iff.2 ⟨𝟙 A, σ, hσ.symm, Set.eq_univ_of_forall fun φ => ?_⟩
  obtain ⟨ε, hε, h, rfl | rfl⟩ := hs φ
  · exact Or.inl (RootedGrassmannianPoint.Hom.ext (h.symm.trans (signHom_one hε)))
  obtain ⟨ε', hε', h', rfl | rfl⟩ := hs σ
  · exact (hσ (RootedGrassmannianPoint.Hom.ext (h'.symm.trans (signHom_one hε')))).elim
  · exact Or.inr (RootedGrassmannianPoint.Hom.ext (h.symm.trans h'))

end SatakeTheory.PointFibre

end
