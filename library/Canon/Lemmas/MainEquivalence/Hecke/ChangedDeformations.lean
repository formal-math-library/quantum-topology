import Canon.Lemmas.MainEquivalence.Hecke.ChangedSections
import Canon.Lemmas.MainEquivalence.Hecke.DeformedSections
import Canon.Lemmas.MainEquivalence.Uniformisation.AgreeingMaps
import Canon.Lemmas.MainEquivalence.Uniformisation.DiscShifts
import Canon.Lemmas.MainEquivalence.Uniformisation.NearDiscs
import Canon.Lemmas.MainEquivalence.Uniformisation.NearbyPoints
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# First-order deformations of bundles changed by a loop at a moving point

## Main results

* `SatakeTheory.MainEquivalence.PointSection.exists_agreeOff`: maps of bundles changed by loops.
* `SatakeTheory.MainEquivalence.exists_hom_variation`: their deformations.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral Opposite HopfAlgebra LaurentSeries
open LanglandsStatement.PuncturedDiscData (testHom_id testHom_comp)
open SchemeTorsor (MapOver)
open scoped MonObj LaurentSeries

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {P : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {σ : PointSection P x}

/-- **Maps of bundles changed by loops**, over an algebra where the moving point is near a fixed one
and has the same disc, up to a change of the coordinate. -/
theorem PointSection.exists_agreeOff {A K : CommAlgCat.{u} k}
    {M : Modification A (fun _ : PUnit.{u + 1} => x) P.torsor} {g : LoopGroup k H A}
    (hc : σ.modificationClass (fun _ => rfl) hV hs hx M = loopTorsorClass k H A g)
    {R : OffPoint (hopfGroup k H) (pointCover ht)} {G : Glueing R} {m : P ⟶ G.toBun}
    {δ : A ⟶ R.algebra} (hδ : m.map = CommAlgCat.ofHom M.map ≫ δ) (f : R.algebra ⟶ K)
    (hf : Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom))
    (h₀ : testHom f ≫ testHom m.map ≫ x = toUnit _ ≫ y)
    {d : discOver k R.algebra ⟶ discOver k R.algebra} [IsIso d]
    {p : puncturedDiscOver k R.algebra ⟶ puncturedDiscOver k R.algebra} [Epi p]
    (hp : p ≫ puncturedDiscInclusion k R.algebra = puncturedDiscInclusion k R.algebra ≫ d)
    (hd : movingι hV hs ⟨R.algebra, testHom m.map ≫ x, fun _ _ => hx trivial⟩ =
      d ≫ discMapOver ht R.algebra)
    (hm : d ≫ G.frame ≫ m.torsor.hom = discOverMap m.map ≫ σ.series hV hs hx)
    {l : LoopGroup k H R.algebra}
    (hl : p ≫ loopSection k H R.algebra l = puncturedDiscOverMap δ ≫ loopSection k H A g)
    (G' : Glueing (R.move (loopSection k H R.algebra l))) :
    ∃ m' : MapOver (X ◁ testHom δ) G'.torsor M.source,
      Glueing.AgreeOff (.ofPullback P.torsor (offToBase (fun _ => x) M.map)) M.off G G' m.torsor
        m' := by
  have hx' : testHom m.map ≫ x = testHom δ ≫ movedPoint x M.map := by
    rw [hδ, testHom_comp, Category.assoc]
  -- the part off the point
  obtain ⟨u, hu⟩ := exists_off_graphsComplement ht f hf h₀ PUnit.{u + 1}
  let w : (pointCover ht).off.obj (op R.algebra) ⟶
      graphsComplement (paramTuple (fun _ : PUnit.{u + 1} => x) M.map) :=
    u ≫ graphsComplementMap (testHom δ) _ _ fun _ => hx'
  have hw : w ≫ graphsComplementι _ =
      (pointCover ht).offMap.app (op R.algebra) ≫ X ◁ testHom δ := by
    rw [Category.assoc, graphsComplementMap_ι, reassoc_of% hu]
  have hw' : w ≫ offToBase (fun _ : PUnit.{u + 1} => x) M.map =
      (pointCover ht).offMap.app (op R.algebra) ≫ X ◁ testHom m.map := by
    rw [hδ, testHom_comp, MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hw]
    rfl
  -- the sections on the punctured disc
  obtain ⟨r, hr, hr'⟩ := σ.exists_series_of_class hV hs (fun _ => rfl) hx hc
  obtain ⟨q, hq, hq'⟩ : ∃ q : puncturedDiscOver k A ⟶
      (P.torsor.pullback (offToBase (fun _ : PUnit.{u + 1} => x) M.map)).tot,
      q ≫ P.torsor.pullbackFst _ = puncturedDiscOverMap (CommAlgCat.ofHom M.map) ≫
        puncturedDiscInclusion k P.algebra ≫ σ.series hV hs hx ∧
      q ≫ M.off.hom =
        lift (puncturedDiscInclusion k A ≫ r) (loopSection k H A g⁻¹) ≫ M.source.act :=
    ⟨_, (Category.assoc _ _ _).trans (σ.seriesOff_bandSection_fst hV hs (fun _ => rfl) hx M.map),
      (Category.assoc _ _ _).trans hr'.symm⟩
  refine Glueing.exists_agreeOff hw' hw hp (z := puncturedDiscOverMap δ ≫ q) ?_
    (r := discOverMap δ ≫ r) ?_ ?_ G'
  · rw [Category.assoc]
    refine (congrArg (_ ≫ ·) hq).trans ?_
    rw [hm, ← Category.assoc, ← puncturedDiscOverMap_comp', ← hδ, ← Category.assoc,
      puncturedDiscOverMap_comp, Category.assoc]
  · rw [Category.assoc, hr]
    refine (movingι_naturality hV hs (A := ⟨A, movedPoint x M.map, fun _ _ => hx trivial⟩)
      (B := ⟨R.algebra, testHom m.map ≫ x, fun _ _ => hx trivial⟩) ⟨δ, hx'⟩).trans ?_
    rw [hd, Category.assoc]
    rfl
  · have h₁ : (loopSection k H A g⁻¹ : puncturedDiscOver k A ⟶ hopfGroup k H) *
        loopSection k H A g = 1 :=
      (loopSection_mul k H A g⁻¹ g).symm.trans (by rw [inv_mul_cancel]; exact algHomEquivSpec_one)
    have h₂ : lift (q ≫ M.off.hom) (loopSection k H A g) ≫ M.source.act =
        puncturedDiscInclusion k A ≫ r := by
      rw [hq']
      refine (M.source.action.act_mul _ _ _).symm.trans ?_
      rw [h₁]
      exact M.source.action.act_one_point _
    rw [hl, Category.assoc, ← comp_lift_assoc, h₂, ← Category.assoc, puncturedDiscOverMap_comp,
      Category.assoc]

variable {E Q : BunPoint X (hopfGroup k H)} {n : P ⟶ E} {r : DiscFrame ht E}
  {ψ : P.algebra ⟶ Q.algebra} {g : LoopGroup k H Q.algebra} (hg : IsChangedBy hV hs hx σ ψ g)
  (hr : r.hom ≫ n.torsor.hom = discOverMap n.map ≫ σ.series hV hs hx)
  {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)
  (hn : testHom n.map ≫ x = toUnit _ ≫ y) {e : Q.algebra ⟶ E.algebra} (he : ψ ≫ e = n.map)
  {g₀ : LoopGroup k H E.algebra} (hg₀ : pointsMap k H (mapCoeffAlgHom e.hom) g = g₀)
  (F : Glueing (r.offPoint.move (loopSection k H E.algebra g₀)))

include hg hr hst hn he hg₀

/-- **Deformations of a bundle changed by a loop.** A first-order deformation of the given bundle
with its section on the disc at the moving point, and one of the loop, give a deformation of the
changed bundle. -/
theorem exists_hom_variation : ∃ u : Q ⟶ F.toBun, u.map = e ∧
    ∀ (δ : Q.algebra ⟶ dualNumbers E.algebra), δ ≫ ofDualNumbers E.algebra = e →
      ∀ (v : tangentSpace k H E.algebra⸨X⸩)
      (G : Glueing (r.offPoint.variation v)) (m : P ⟶ G.toBun), m.map = ψ ≫ δ →
      m ≫ G.hom (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj)
        (r.offPoint.ofVariation v) = n →
      discShift ((m.map.hom (curveValue x hx s) : DualNumber E.algebra).snd) ≫ G.frame ≫
        m.torsor.hom = discOverMap m.map ≫ σ.series hV hs hx →
      ∀ l : LoopGroup k H (dualNumbers E.algebra),
        pointsMap k H (dualShift ((m.map.hom (curveValue x hx s) : DualNumber E.algebra).snd)) l =
          pointsMap k H (mapCoeffAlgHom δ.hom) g →
        ∀ (h : (pointCover ht).meet.map (r.offPoint.ofVariation v).map.op ≫
            loopSection k H (dualNumbers E.algebra) l = loopSection k H E.algebra g₀)
          (G' : Glueing ((r.offPoint.variation v).move
            (loopSection k H (dualNumbers E.algebra) l))),
          ∃ m' : Q ⟶ G'.toBun, m'.map = δ ∧
            m' ≫ G'.hom F (OffPoint.moveHom (r.offPoint.ofVariation v) h) = u := by
  obtain ⟨A, S⟩ := Q
  change P.algebra ⟶ A at ψ
  change A ⟶ E.algebra at e
  obtain ⟨(M : Modification A (fun _ : PUnit.{u + 1} => x) P.torsor), hM,
    (hS : M.source = S), hc⟩ := hg
  subst hS
  obtain rfl : CommAlgCat.ofHom M.map = ψ := CommAlgCat.hom_ext hM
  have hι {z : testScheme E.algebra ⟶ X} (hz : z = toUnit _ ≫ y) (hz' : ⊤ ≤ z.left ⁻¹ᵁ V) :
      movingι hV hs ⟨E.algebra, z, hz'⟩ = discMapOver ht E.algebra := by
    subst hz
    exact movingι_toUnit hV hs ht hst hz'
  obtain ⟨u, hu⟩ := PointSection.exists_agreeOff hc
    (G := Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj) (m := n) he.symm (𝟙 E.algebra)
    (fun z => ⟨z, rfl⟩) (by rw [testHom_id, Category.id_comp, hn]) (d := 𝟙 _) (p := 𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((hι hn _).trans (Category.id_comp _).symm) ((Category.id_comp _).trans hr) (l := g₀)
    ((Category.id_comp _).trans
      ((congrArg _ hg₀.symm).trans (puncturedDiscOverMap_loopSection k H e g).symm)) F
  refine ⟨BunPoint.Hom.mk e u, rfl, fun δ hδ v G m hm hmn hmσ l hl h G' => ?_⟩
  have hm₀ : testHom (ofDualNumbers E.algebra) ≫ testHom m.map ≫ x = toUnit _ ≫ y := by
    have h₁ : m.map ≫ ofDualNumbers E.algebra = n.map := congrArg BunPoint.Hom.map hmn
    rw [← Category.assoc, ← testHom_comp, h₁, hn]
  have hd := (movingι_eq_discShift hV hs ht hst (x := testHom m.map ≫ x) (fun _ _ => hx trivial)
    hm₀).trans (congrArg (fun c : (dualNumbers E.algebra : Type u) =>
      discShift (c : DualNumber E.algebra).snd ≫ discMapOver ht (dualNumbers E.algebra))
        (map_curveValue (φ := m.map) rfl hx _ s).symm)
  have hK := DerivedGeometry.isSplitThickening_fstHom k E.algebra E.algebra
  obtain ⟨m', hm'⟩ := PointSection.exists_agreeOff hc hm (ofDualNumbers E.algebra)
    (PrimeSpectrum.isHomeomorph_comap (ofDualNumbers E.algebra).hom.toRingHom
      (fun a => ⟨1, one_pos, _, (hK.section_apply a).trans (pow_one a).symm⟩)
      fun a ha => ⟨2, (pow_two a).trans (hK.mul_eq_zero a a ha ha)⟩).surjective hm₀
    (algHomEquivSpec_dualShift_comp _) hd hmσ (l := l) ((algHomEquivSpec_comp _ _).symm.trans
      ((congrArg (loopSection k H (dualNumbers E.algebra)) hl).trans
        (puncturedDiscOverMap_loopSection k H δ g).symm)) G'
  let j : r.offPoint.variation v ⟶ r.offPoint := r.offPoint.ofVariation v
  have hj : (G.hom (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj) j).torsor.hom ≫
      m.torsor.hom = n.torsor.hom := congrArg (fun z => z.torsor.hom) hmn
  have hb : X ◁ (algSpec (.of k)).map ((𝟭 (CommAlgCat.{u} k)).map j.map).op ≫ X ◁ testHom δ =
      X ◁ testHom e := by
    rw [← hδ, testHom_comp, MonoidalCategory.whiskerLeft_comp]
    rfl
  exact ⟨BunPoint.Hom.mk δ m', rfl, BunPoint.Hom.ext hδ (hm'.hom_comp hu (j := j) hj h hb)⟩

end SatakeTheory.MainEquivalence

end
