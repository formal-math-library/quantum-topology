import Canon.Lemmas.MainEquivalence.Hecke.DeformedSections
import Canon.Lemmas.MainEquivalence.Uniformisation.DiscShifts
import Canon.Lemmas.MainEquivalence.Uniformisation.NearDiscs

/-!
# All deformations of a bundle with a section are given by loops

Torsors of a reductive group off a point of a curve do not deform to first order.  So a first-order
deformation of a bundle with a frame on the disc at the point is the bundle changed by a loop
`1 + ε v`.  The same holds for a bundle with a section on the disc at a moving point, after a change
of the coordinate.

## Main results

* `ClassicalLanglands.Glueing.exists_hom_variation`: deformations of bundles with a frame.
* `SatakeTheory.MainEquivalence.exists_isDeformedBy`: deformations of bundles with a section on the
  disc at a moving point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral Opposite
open LanglandsStatement.PuncturedDiscData (testHom_comp)
open scoped LaurentSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage y)} {ht : IsUniformizerAt y t}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {P Q : OffPoint (hopfGroup k H) (pointCover ht)}
  [CharZero k] [AlgebraicGeometry.IsIntegral X.left] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (h : Q.algebra = dualNumbers P.algebra)

include hH

/-- All first-order deformations off the point are given by loops. -/
theorem OffPoint.exists_hom_variation {m : Q ⟶ P}
    (hm : m.map = eqToHom h ≫ ofDualNumbers P.algebra) :
    ∃ (v : tangentSpace k H P.algebra⸨X⸩) (j : Q ⟶ P.variation v),
      j.map = eqToHom h ∧ j ≫ P.ofVariation v = m := by
  obtain ⟨A, T, s, hs⟩ := Q
  obtain rfl : A = dualNumbers P.algebra := h
  obtain ⟨f, T', h⟩ := m
  obtain rfl : f = ofDualNumbers P.algebra := hm
  obtain ⟨r, hr⟩ := isRigid_pointCover ht hH (ofDualNumbers P.algebra) (toDualNumbers P.algebra)
    (isSplitThickening_fstHom k P.algebra P.algebra) T P.torsor T'
  obtain ⟨g, w, u, hu, h'⟩ := exists_move_hom (Q := ⟨_, T, s, hs⟩)
    ⟨ofDualNumbers P.algebra, T', h⟩ (toDualNumbers P.algebra) rfl r hr
  obtain ⟨c, rfl⟩ : ∃ c, loopSection k H (dualNumbers P.algebra) c = g :=
    ⟨Points.ofAlgHom k H (algHomEquivSpec.symm g), algHomEquivSpec.apply_symm_apply g⟩
  obtain ⟨v, rfl⟩ := exists_tangentLoop_eq (g := c) (Points.toAlgHom_injective
    (algHomEquivSpec.injective (((puncturedDiscOverMap_loopSection (k := k) (H := H)
      _ _).symm.trans w).trans algHomEquivSpec_one.symm)))
  refine ⟨v, factor u (𝟙 (P.variation v)) (𝟙 (dualNumbers P.algebra))
    ((Category.comp_id _).trans hu).symm, rfl, hom_ext_of_factor u (Category.id_comp _) ?_⟩
  rw [comp_factor_assoc, Category.id_comp, h']
  rfl

/-- **All first-order deformations of a bundle with a frame on the disc are given by loops.** -/
theorem Glueing.exists_hom_variation (F : Glueing Q) (E : Glueing P) (q : F.toBun ⟶ E.toBun)
    (hq : q.map = eqToHom h ≫ ofDualNumbers P.algebra)
    (hf : E.frame ≫ q.torsor.hom = (pointCover ht).disc.map q.map.op ≫ F.frame) :
    ∃ (v : tangentSpace k H P.algebra⸨X⸩) (G : Glueing (P.variation v)) (j : F.toBun ⟶ G.toBun),
      j.map = eqToHom h ∧
        G.frame ≫ j.torsor.hom = (pointCover ht).disc.map (eqToHom h).op ≫ F.frame ∧
          j ≫ G.hom E (P.ofVariation v) = q := by
  obtain ⟨v, j, hj, h'⟩ := OffPoint.exists_hom_variation hH h (m := F.restrictHom E q hf) hq
  obtain ⟨G⟩ := Glueing.nonempty (P.variation v)
  refine ⟨v, G, F.hom G j, hj, hj ▸ F.frame_hom G j, ?_⟩
  rw [F.hom_comp G E, h', F.hom_restrictHom]

end ClassicalLanglands

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P E : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {σ : PointSection P x} {n : P ⟶ E} {r : DiscFrame ht E}
  (hr : r.hom ≫ n.torsor.hom = discOverMap n.map ≫ σ.series hV hs hx)
  {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)
  (hn : testHom n.map ≫ x = toUnit _ ≫ y)

include hr hst hn

/-- **All first-order deformations of a bundle with a section on the disc at a moving point are
given by loops.** -/
theorem exists_isDeformedBy [CharZero k] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) (D : tangentVectors n.map.hom) :
    ∃ v, IsDeformedBy hV hs hx σ n r D v := by
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  let K := dualNumbers E.algebra
  let δ : P.algebra ⟶ K := CommAlgCat.ofHom (expansionAlong n.map.hom D)
  have hδ : δ ≫ ofDualNumbers E.algebra = n.map :=
    CommAlgCat.hom_ext (AlgHom.ext (fst_expansionAlong n.map.hom D))
  -- the bundle over the dual numbers
  let R : BunPoint X (hopfGroup k H) := ⟨K, P.torsor.pullback (X ◁ testHom δ)⟩
  let p : P ⟶ R := { map := δ, torsor := .ofPullback _ _ }
  obtain ⟨q, hq, hpq⟩ := (bunStack X (hopfGroup k H)).exists_factor p n
    (ofDualNumbers E.algebra) hδ.symm
  -- the disc at the moving point
  let c := D.1 (curveValue x hx s)
  have hx' : ⊤ ≤ (testHom δ ≫ x).left ⁻¹ᵁ V := fun _ _ => hx trivial
  have hc : (curveValue (testHom δ ≫ x) hx' s : DualNumber E.algebra).snd = c := by
    rw [← map_curveValue rfl hx hx']
    exact snd_expansionAlong n.map.hom D _
  have hι : discOverMap δ ≫ movingι hV hs ⟨P.algebra, x, hx⟩ =
      (discShift c ≫ discMapOver ht K) ≫ X ◁ testHom δ := by
    rw [← hc, ← movingι_eq_discShift hV hs ht hst hx' (by
      rw [← Category.assoc, ← testHom_comp, hδ, hn])]
    exact movingι_naturality hV hs (A := ⟨P.algebra, x, hx⟩) (B := ⟨K, testHom δ ≫ x, hx'⟩) ⟨δ, rfl⟩
  have hσ : σ.series hV hs hx ≫ P.torsor.proj = movingι hV hs ⟨P.algebra, x, hx⟩ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (discToCurve_eq σ.isDiscToCurve (isDiscToCurve_pointDiscι _)))
  -- the frame on the fixed disc
  let f := p.torsor.isPullback.lift (discShift (-c) ≫ discOverMap δ ≫ σ.series hV hs hx)
    (discMapOver ht K) (by
      rw [Category.assoc, Category.assoc, hσ, hι, Category.assoc,
        reassoc_of% discShift_comp (neg_add_cancel c)]
      rfl)
  have hf : f ≫ p.torsor.hom = discShift (-c) ≫ discOverMap δ ≫ σ.series hV hs hx :=
    p.torsor.isPullback.lift_fst _ _ _
  have hf' : f ≫ R.torsor.proj = discMapOver ht K := p.torsor.isPullback.lift_snd _ _ _
  have hq' : r.hom ≫ q.torsor.hom = discOverMap (ofDualNumbers E.algebra) ≫ f := by
    refine p.torsor.isPullback.hom_ext ?_ ?_
    · have h₁ : q.torsor.hom ≫ p.torsor.hom = n.torsor.hom := congrArg (fun z => z.torsor.hom) hpq
      rw [Category.assoc, h₁, hr, Category.assoc, hf, reassoc_of% discOverMap_discShift (-c), ← hδ,
        discOverMap_comp, Category.assoc]
    · rw [Category.assoc, q.torsor.isPullback.w, Category.assoc, hf', ← Category.assoc, r.hom_proj]
      exact (congrArg (fun z => discMapOver ht E.algebra ≫ X ◁ testHom z) hq).trans
        (discOverMap_discMapOver ht (ofDualNumbers E.algebra)).symm
  obtain ⟨v, G, j, hj, hG, hjq⟩ := Glueing.exists_hom_variation hH rfl
    (Glueing.ofFrame (C := pointCover ht) R f hf')
    (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj) q
    (hq.trans (Category.id_comp _).symm) (hq'.trans (congrArg (discOverMap · ≫ f) hq.symm))
  have hG' : G.frame ≫ j.torsor.hom = f :=
    hG.trans ((congrArg (· ≫ f) (discOverMap_id _)).trans (Category.id_comp f))
  have hj' : p.map ≫ j.map = δ := (congrArg (δ ≫ ·) hj).trans (Category.comp_id δ)
  refine ⟨v, G, p ≫ j, hj', (Category.assoc _ _ _).trans ((congrArg (p ≫ ·) hjq).trans hpq), ?_⟩
  refine (congrArg (discShift c ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ p.torsor.hom) hG').trans hf))).trans ?_
  rw [reassoc_of% discShift_comp (add_neg_cancel c)]
  exact congrArg (discOverMap · ≫ σ.series hV hs hx) hj'.symm

end SatakeTheory.MainEquivalence

end
