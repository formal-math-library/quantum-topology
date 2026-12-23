import Canon.Lemmas.MainEquivalence.Hecke.DeformedSections
import Canon.Lemmas.MainEquivalence.Hecke.VersalSections
import Canon.Lemmas.MainEquivalence.Uniformisation.DiscShifts
import Canon.Lemmas.MainEquivalence.Uniformisation.NearDiscs

/-!
# Deformations of versal families of bundles

A family of bundles with a versal section on the disc at a moving point has all first-order
deformations that loops give, with any motion of the point, up to arcs that are `1` to high order.

## Main results

* `SatakeTheory.MainEquivalence.PointSection.IsVersal.exists_hom`: maps to bundles over thickenings.
* `SatakeTheory.MainEquivalence.exists_isDeformedBy_of_isVersal`: the deformations.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement Opposite
open AlgebraicGeometry.SchemeTorsor (MapOver lift_act_comp_hom)
open SatakeTheory.OneLabel (truncateArc)
open scoped LaurentSeries PowerSeries

namespace ClassicalLanglands

section Versal

open scoped MonObj

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] {Φ : J ⥤ CommAlgCat.{u} k}
  {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscFamily Φ X} {S : MorphismProperty J}
  {K : ∀ A : J, Set (C.disc.obj (op A) ⟶ G)} {P Q Q₀ : OffPoint G C}

/-- Moving the point by a product. -/
theorem OffPoint.point_move_mul {g g' h h' : C.meet.obj (op P.algebra) ⟶ G} (hg : g' = g * h)
    (hh : h = h') : (P.move g').point = ((P.move g).move h').point := by
  subst hh hg
  exact P.torsor.action.act_mul _ _ _

/-- The change of the section that versality allows is trivial where the map is given. -/
theorem OffPoint.IsVersal.exists_comp_eq_one (hP : P.IsVersal S K) (q : Q ⟶ Q₀) (hq : S q.map)
    (n₀ : P ⟶ Q₀) : ∃ h ∈ K Q.algebra, C.meet.map q.map.op ≫ C.toDisc.app _ ≫ h = 1 ∧
      ∃ n : P ⟶ Q.move (C.toDisc.app _ ≫ h), n.map ≫ q.map = n₀.map ∧
        q.torsor.hom ≫ n.torsor.hom = n₀.torsor.hom := by
  obtain ⟨h, hh, n, hn, hn'⟩ := hP q hq n₀
  refine ⟨h, hh, ?_, n, hn, hn'⟩
  refine Q₀.torsor.eq_of_lift_comp_act_eq (r := Q₀.point) ?_
  rw [Q₀.torsor.action.act_one_point]
  refine n₀.torsor.isPullback.hom_ext ?_ ?_
  · have h₁ : (lift Q.point (C.toDisc.app _ ≫ h) ≫ Q.torsor.act) ≫ n.torsor.hom =
        C.meet.map n.map.op ≫ P.point := n.point
    rw [← hn', ← Category.assoc, lift_act_comp_hom, q.point, ← comp_lift_assoc, Category.assoc, h₁,
      hn', n₀.point, ← hn, op_comp, Functor.map_comp, Category.assoc]
  · rw [Category.assoc, Q₀.torsor.act_proj, lift_fst_assoc]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {K : ∀ A : J, Set (C.disc.obj (op A) ⟶ hopfGroup k H)} {P Q Q₀ : OffPoint (hopfGroup k H) C}

omit [Algebra.FiniteType k H] in
/-- A bundle with a section on the disc is glued from its restriction. -/
def Glueing.ofTorsor {A : J}
    (E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A))))
    (s : C.disc.obj (op A) ⟶ E.tot) (hs : s ≫ E.proj = C.discMap.app (op A)) :
    Glueing (OffPoint.ofTorsor E s hs) where
  torsor := E
  off := .ofPullback _ _
  frame := s
  frame_proj := hs
  comm := OffPoint.framePoint_fst E s hs

/-- A bundle that a loop makes, with its section on the disc moved. -/
theorem Glueing.exists_moveDisc {g g' : C.meet.obj (op P.algebra) ⟶ hopfGroup k H}
    (F : Glueing (P.move g)) (d : C.disc.obj (op P.algebra) ⟶ hopfGroup k H)
    (h : (P.move g').point = ((P.move g).move (C.toDisc.app _ ≫ d)).point)
    {Z : BunPoint X (hopfGroup k H)} (u : Z ⟶ F.toBun) :
    ∃ (F' : Glueing (P.move g')) (u' : Z ⟶ F'.toBun), u'.map = u.map ∧
      F'.frame ≫ u'.torsor.hom = (lift F.frame d ≫ F.torsor.act) ≫ u.torsor.hom ∧
        ∀ (E : Glueing Q) (m : P.move g ⟶ Q) (m' : P.move g' ⟶ Q), m'.map = m.map →
          m'.torsor.hom = m.torsor.hom → u' ≫ F'.hom E m' = u ≫ F.hom E m := by
  let F' : Glueing (P.move g') :=
    { torsor := F.torsor
      off := F.off
      frame := lift F.frame d ≫ F.torsor.act
      frame_proj := by rw [Category.assoc, F.torsor.act_proj, lift_fst_assoc, F.frame_proj]
      comm := by
        show (P.move g').point ≫ F.off.hom = _
        rw [h]
        show (lift (P.move g).point (C.toDisc.app _ ≫ d) ≫ P.torsor.act) ≫ F.off.hom = _
        rw [Category.assoc, F.off.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, F.comm,
          comp_lift_assoc] }
  refine ⟨F', u, rfl, rfl, fun E m m' h h' => congrArg (u ≫ ·) ?_⟩
  exact (Glueing.eq_hom (E := F') (F := E) (m := m') (t := F.hom E m) (congrArg Φ.map h.symm)
    ((F.off_hom E m).trans (congrArg (· ≫ F.off.hom) h'.symm))).symm

/-- **Maps of a bundle with a versal section** lift along thickenings, up to a change of the section
that is trivial where the map is given. -/
theorem OffPoint.IsVersal.exists_mapOver (hP : P.IsVersal S K) (M : Glueing P) (N : Glueing Q)
    (N₀ : Glueing Q₀) {f : Q.algebra ⟶ Q₀.algebra} (hf : S f)
    (q : MapOver (X ◁ (algSpec (.of k)).map (Φ.map f).op) N₀.torsor N.torsor)
    (hq : N₀.frame ≫ q.hom = C.disc.map f.op ≫ N.frame) {w₀ : P.algebra ⟶ Q₀.algebra}
    (t₀ : MapOver (X ◁ (algSpec (.of k)).map (Φ.map w₀).op) N₀.torsor M.torsor)
    (ht₀ : N₀.frame ≫ t₀.hom = C.disc.map w₀.op ≫ M.frame) :
    ∃ h ∈ K Q.algebra, C.meet.map f.op ≫ C.toDisc.app _ ≫ h = 1 ∧ ∃ (w : P.algebra ⟶ Q.algebra)
      (t : MapOver (X ◁ (algSpec (.of k)).map (Φ.map w).op) N.torsor M.torsor), w ≫ f = w₀ ∧
        q.hom ≫ t.hom = t₀.hom ∧
          (lift N.frame h ≫ N.torsor.act) ≫ t.hom = C.disc.map w.op ≫ M.frame := by
  obtain ⟨q', rfl, hq'⟩ := N.exists_hom_of_frame N₀ f q hq
  obtain ⟨n₀, rfl, hn₀⟩ := M.exists_hom_of_frame N₀ w₀ t₀ ht₀
  obtain ⟨h, hh, h₁, n, hn, hn'⟩ := hP.exists_comp_eq_one q' hf n₀
  obtain ⟨t, ht, ht'⟩ :
      ∃ t : MapOver (X ◁ (algSpec (.of k)).map (Φ.map n.map).op) N.torsor M.torsor,
        N.off.hom ≫ t.hom = n.torsor.hom ≫ M.off.hom ∧
          (lift N.frame h ≫ N.torsor.act) ≫ t.hom = C.disc.map n.map.op ≫ M.frame :=
    M.exists_mapOver (N.reframe h rfl) n
  refine ⟨h, hh, h₁, n.map, t, hn, congrArg MapOver.hom
    (LanglandsSpectral.mapOver_eq_of_hasGlueCharts (C.hasGlueCharts (op Q₀.algebra)) N₀.off
      (m := q.compOver t ?_) (m' := t₀) ?_), ht'⟩
  · rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp, ← Functor.map_comp, hn]
  · show N₀.off.hom ≫ q.hom ≫ t.hom = N₀.off.hom ≫ t₀.hom
    rw [← Category.assoc, ← hq', Category.assoc, ht, ← Category.assoc, hn', hn₀]

end Versal

end ClassicalLanglands

namespace SatakeTheory.MainEquivalence

section Lift

open scoped MonObj

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {P E G : BunPoint X (hopfGroup k H)} {C : CommAlgCat.{u} k}
  {ν : testScheme C ⟶ X} {hν : ⊤ ≤ ν.left ⁻¹ᵁ V} {e : C ⟶ P.algebra}
  {σ : PointSection P (pointUnder ν (Under.mk e))} {m : ℕ}

/-- **Maps of a bundle with a versal section** lift along thickenings, with any motion of the point,
up to an arc that is `1` to high order. -/
theorem PointSection.IsVersal.exists_hom (hσ : σ.IsVersal hν hV hs m) {g : G ⟶ E}
    (hg : squareZeroThickenings k g.map) (n : P ⟶ E) {b : C ⟶ G.algebra}
    (hb : b ≫ g.map = e ≫ n.map) {d : discOver k G.algebra ⟶ G.torsor.tot}
    (hd : d ≫ G.torsor.proj = movingι hV hs ((pointsUnder hν).obj (Under.mk b)))
    {r : discOver k E.algebra ⟶ E.torsor.tot}
    (hr : r ≫ E.torsor.proj = movingι hV hs ((pointsUnder hν).obj (Under.mk (e ≫ n.map))))
    (hrd : r ≫ g.torsor.hom = discOverMap g.map ≫ d)
    (hrn : r ≫ n.torsor.hom = discOverMap n.map ≫ σ.seriesFrame hν hV hs) :
    ∃ h ∈ levelArcs (hopfGroup k H) m G.algebra,
      puncturedDiscOverMap g.map ≫ puncturedDiscInclusion k G.algebra ≫ h = 1 ∧
        ∃ t : P ⟶ G, e ≫ t.map = b ∧ t ≫ g = n ∧ (lift d h ≫ G.torsor.act) ≫ t.torsor.hom =
          discOverMap t.map ≫ σ.seriesFrame hν hV hs := by
  let f : Under.mk b ⟶ Under.mk (e ≫ n.map) := Under.homMk g.map hb
  let D := discsUnder hν hV hs PUnit.{u + 1}
  let M := Glueing.ofTorsor (C := D) (A := Under.mk e) P.torsor (σ.seriesFrame hν hV hs)
    (σ.seriesFrame_proj hν hV hs)
  obtain ⟨h, hh, h₁, w, t, hw, ht, ht'⟩ := hσ.exists_mapOver M
    (Glueing.ofTorsor (C := D) (A := Under.mk b) G.torsor d hd)
    (Glueing.ofTorsor (C := D) (A := Under.mk (e ≫ n.map)) E.torsor r hr) (f := f) hg g.torsor hrd
    (w₀ := Under.homMk n.map rfl) n.torsor hrn
  exact ⟨h, hh, h₁, ⟨w.right, t⟩, Under.w w, BunPoint.Hom.ext (congrArg (·.right) hw) ht, ht'⟩

end Lift

section Arc

open scoped MonObj

variable {k : Type u} [Field k] {K : CommAlgCat.{u} k} {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Arcs that are trivial at `ε = 0` do not change under `t ↦ t + ε c`. -/
theorem discShift_tangentArc (c : K) (w : tangentSpace k H K⟦X⟧) :
    discShift c ≫ (algHomEquivSpec (tangentArc w).val.ofConv : _ ⟶ hopfGroup k H) =
      algHomEquivSpec (tangentArc w).val.ofConv := by
  have h : (PowerSeries.C (TrivSqZeroExt.inr c) : (DualNumber K)⟦X⟧) *
      PowerSeries.C DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps, TrivSqZeroExt.inr_mul_inr, map_zero]
  have h' : PowerSeries.derivationT k (DualNumber K)
      (PowerSeries.C (DualNumber.eps : DualNumber K)) = 0 := by
    simp [PowerSeries.derivationT]
  refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun x => ?_))
  refine (flowAlong_apply _ (C_inr_mul_self' c) _).trans (add_eq_left.2 ?_)
  refine (congrArg (fun z => _ * PowerSeries.derivationT k (DualNumber K) z)
    (toAlgHom_firstOrderPoint _ C_eps_mul_C_eps' w x)).trans ?_
  rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz, h', smul_zero, zero_add,
    smul_eq_mul, ← mul_assoc, h, zero_mul]

/-- Arcs that are trivial at `ε = 0` off the centre. -/
theorem exists_tangentArc_eq_of_loopSection {a : ArcGroup k H (dualNumbers K)}
    (h : puncturedDiscOverMap (ofDualNumbers K) ≫
      loopSection k H _ (ArcGroup.toLoopGroup k H (dualNumbers K) a) = 1) :
    ∃ w : tangentSpace k H K⟦X⟧, tangentArc w = a := by
  have h₁ : (loopGroupPresheaf k H).map (ofDualNumbers K)
      (ArcGroup.toLoopGroup k H (dualNumbers K) a) = 1 :=
    loopSection_injective ((puncturedDiscOverMap_loopSection k H _ _).symm.trans
      (h.trans algHomEquivSpec_one.symm))
  refine exists_tangentArc_eq (pointsMap_injective
    (φ := LaurentSeries.ofPowerSeriesAlgHom k K) HahnSeries.ofPowerSeries_injective ?_)
  rw [pointsMap_pointsMap, ← ofPowerSeriesAlgHom_mapAlgHom, ← pointsMap_pointsMap, map_one]
  exact h₁

end Arc

/-- The loops `1 + ε v` and arcs `1 + ε w` move the point one after the other. -/
theorem point_variation_add {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
    {ht : IsUniformizerAt y t} {H : Type u} [CommRing H] [HopfAlgebra k H]
    (P : OffPoint (hopfGroup k H) (pointCover ht)) (v : tangentSpace k H P.algebra⸨X⸩)
    (w : tangentSpace k H P.algebra⟦X⟧) : (P.variation (v + integral w)).point =
      ((P.variation v).move ((pointCover ht).toDisc.app _ ≫
        algHomEquivSpec (tangentArc w).val.ofConv)).point := by
  have h := loopSection_mul k H _ (tangentLoop v) (tangentLoop (integral w))
  rw [← tangentLoop_add] at h
  exact OffPoint.point_move_mul (P := P.push (toDualNumbers P.algebra)) h
    ((congrArg (loopSection k H _) (tangentLoop_integral w)).trans
      (loopSection_toLoopGroup k H _ (tangentArc w)))

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {P E : BunPoint X (hopfGroup k H)} {n : P ⟶ E} {r : DiscFrame ht E} {C : CommAlgCat.{u} k}
  {ν : testScheme C ⟶ X} {hν : ⊤ ≤ ν.left ⁻¹ᵁ V} {η : C ⟶ P.algebra}
  {σ : PointSection P (pointUnder ν (Under.mk η))} {m : ℕ} (hσ : σ.IsVersal hν hV hs m)
  (hr : r.hom ≫ n.torsor.hom =
    discOverMap n.map ≫ σ.series hV hs (x := pointUnder ν (Under.mk η)) fun _ _ => hν trivial)
  {hy : ratPointImage y ∈ V} (hst : X.left.presheaf.germ V _ hy s = t)
  (hn : testHom n.map ≫ pointUnder ν (Under.mk η) = toUnit _ ≫ y)

include hσ hr hst hn

/-- **Families with a versal section have all deformations** that loops give, with any motion of the
point, up to arcs that are `1` to high order. -/
theorem exists_isDeformedBy_of_isVersal (v : tangentSpace k H E.algebra⸨X⸩)
    {b : C ⟶ dualNumbers E.algebra} (hb : b ≫ ofDualNumbers E.algebra = η ≫ n.map) :
    ∃ (D : tangentVectors n.map.hom) (w : tangentSpace k H E.algebra⟦X⟧),
      (∀ c, D.1 (η.hom c) = (b.hom c : DualNumber E.algebra).snd) ∧
        truncateArc H (dualNumbers E.algebra) m (tangentArc w) = 1 ∧
          IsDeformedBy hV hs (x := pointUnder ν (Under.mk η)) (fun _ _ => hν trivial) σ n r D
            (v + integral w) := by
  obtain ⟨G⟩ := Glueing.nonempty (r.offPoint.variation v)
  let E₀ := Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj
  let g : G.toBun ⟶ E := G.hom E₀ (r.offPoint.ofVariation v)
  have hg : r.hom ≫ g.torsor.hom = discOverMap (ofDualNumbers E.algebra) ≫ G.frame :=
    G.frame_hom E₀ _
  let f : Under.mk b ⟶ Under.mk (η ≫ n.map) := Under.homMk (ofDualNumbers E.algebra) hb
  have hx₀ : pointUnder ν (Under.mk (η ≫ n.map)) = toUnit _ ≫ y :=
    (pointUnder_eq ν (Under.homMk n.map rfl : Under.mk η ⟶ Under.mk (η ≫ n.map))).trans hn
  have hx : testHom (ofDualNumbers E.algebra) ≫ pointUnder ν (Under.mk b) = toUnit _ ≫ y :=
    (pointUnder_eq ν f).symm.trans hx₀
  have hr₀ {x : testScheme E.algebra ⟶ X} (h : x = toUnit _ ≫ y) (hx : ⊤ ≤ x.left ⁻¹ᵁ V) :
      r.hom ≫ E.torsor.proj = movingι hV hs ⟨E.algebra, x, hx⟩ := by
    subst h
    exact r.hom_proj.trans (movingι_toUnit hV hs ht hst hx).symm
  let c : E.algebra := (curveValue (pointUnder ν (Under.mk b)) (fun _ _ => hν trivial) s :
    DualNumber E.algebra).snd
  obtain ⟨h, hh, h₁, u, hu, hug, hu'⟩ := hσ.exists_hom (g := g)
    ⟨TrivSqZeroExt.fst_surjective, (isSplitThickening_fstHom k _ _).mul_eq_zero⟩ n hb
    (d := discShift c ≫ G.frame) ((Category.assoc _ _ _).trans ((congrArg (discShift c ≫ ·)
      G.frame_proj).trans (movingι_eq_discShift hV hs ht hst _ hx).symm)) (hr₀ hx₀ _)
    (hg.trans ((congrArg (· ≫ G.frame) (discOverMap_discShift c).symm).trans
      (Category.assoc _ _ _))) hr
  obtain ⟨a, rfl⟩ : ∃ a : ArcGroup k H (dualNumbers E.algebra),
      algHomEquivSpec a.val.ofConv = h :=
    ⟨Points.ofAlgHom k H (algHomEquivSpec.symm h), algHomEquivSpec.apply_symm_apply h⟩
  obtain ⟨w, rfl⟩ := exists_tangentArc_eq_of_loopSection (a := a)
    ((congrArg (_ ≫ ·) (loopSection_toLoopGroup k H _ a)).trans h₁)
  have hδ : u.map ≫ ofDualNumbers E.algebra = n.map := congrArg BunPoint.Hom.map hug
  let D : tangentVectors n.map.hom := ⟨(dualVector E.algebra).1 ∘ₗ u.map.hom.toLinearMap,
    comp_mem_tangentVectors _ (dualVector E.algebra).2 fun z => by rw [← hδ]; rfl⟩
  have hD (z) : D.1 z = (u.map.hom z : DualNumber E.algebra).snd := rfl
  obtain ⟨G', u', h₁', h₂', h₃'⟩ := G.exists_moveDisc (Q := r.offPoint) _
    (point_variation_add r.offPoint v w) u
  refine ⟨D, w, fun z => congrArg (fun q : C ⟶ dualNumbers E.algebra =>
    (q.hom z : DualNumber E.algebra).snd) hu, ?_, G', u', ?_, ?_, ?_⟩
  · exact Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective
      ((algHomEquivSpec_comp _ _).trans (Eq.trans hh algHomEquivSpec_one.symm))))
  · exact h₁'.trans (CommAlgCat.hom_ext (AlgHom.ext fun z => TrivSqZeroExt.ext
      ((congrArg (fun q : P.algebra ⟶ E.algebra => q.hom z) hδ).trans
        (fst_expansionAlong n.map.hom D z).symm) (snd_expansionAlong n.map.hom D z).symm))
  · have e (z) : (r.offPoint.ofVariation z).map = r.offPoint.ofConstant.map := rfl
    have e' (z) : (r.offPoint.ofVariation z).torsor.hom = r.offPoint.ofConstant.torsor.hom := rfl
    exact (h₃' E₀ (r.offPoint.ofVariation v) (r.offPoint.ofVariation _) ((e _).trans (e _).symm)
      ((e' _).trans (e' _).symm)).trans hug
  · have hc : D.1 (curveValue (pointUnder ν (Under.mk η)) (fun _ _ => hν trivial) s) = c :=
      congrArg TrivSqZeroExt.snd (map_curveValue (pointUnder_eq ν (Under.homMk u.map hu :
        Under.mk η ⟶ Under.mk b)).symm _ _ s)
    refine (congrArg (fun z => discShift z ≫ G'.frame ≫ u'.torsor.hom) hc).trans ?_
    refine (congrArg (discShift c ≫ ·) h₂').trans (Eq.trans ?_
      (hu'.trans (congrArg (fun z => discOverMap z ≫ _) h₁'.symm)))
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ u.torsor.hom) ?_)
    exact (comp_lift_assoc _ _ _ _).trans (congrArg (lift _ · ≫ _) (discShift_tangentArc c w))

end SatakeTheory.MainEquivalence

end
