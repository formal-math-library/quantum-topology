/-
Elements of Floer homology that go to one another under a surgery, along chains of sides.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# Elements that go to one another under a surgery

An element of the Floer homology of a based manifold goes to one of the manifold before a surgery,
when the exchanges of the handlebodies at a side below the tube carry the values of the first to
those of the second. This does not depend on the side, as long as the sides are joined by bends and
isotopies off the tube.

## Main results

* `RefinedNotions.hasStructures_hatClasses`: pairs of handlebodies without classes.
* `RefinedNotions.carries_of_eqvGen`: exchanges that carry elements to each other.
* `RefinedNotions.ClassTheory.GoesTo.of_eqvGen`: elements that go to one another at sides joined off
  the tube.
-/

noncomputable section

open CategoryTheory Set Function Canon FloerAnalysis HeegaardFloer StatementNotions
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FurtherProofs.ContactClass GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology Polynomial

namespace RefinedNotions

/-- **Pairs of handlebodies without classes** have no homology. -/
theorem hasStructures_hatClasses : hatClasses.HasStructures := fun _ _ _ _ _ _ hn hd hl hu =>
  exists_isDiagramPair_or_subsingleton_of_isAdmissible hn hd hl hu

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  {k : (reversed X₀).SpinClass} {s t : (reversed X).SpinClass} {E : DualTube X X₀ T}
  {hk : ∀ n : FloerVertex (reversed X₀) .hat k, (n.diagram.spinGenerators k).Nonempty}
  {ht : ∀ n : FloerVertex (reversed X) .hat t, (n.diagram.spinGenerators t).Nonempty}
  {i₀ j₀ : (vertexSteps (pairReading .hat k) hk).Index}
  {i j : (vertexSteps (pairReading .hat t) ht).Index}
  {gU : Diffeo i₀.2.surface i.2.surface} {gV : Diffeo j₀.2.surface j.2.surface}

/-- The reading of an element of a group in the pair of a carried side. -/
def carriedMap (hU : IsCarriedSide (vertexSteps (pairReading .hat k) hk)
    (vertexSteps (pairReading .hat t) ht) E.toBase (@IsUpperExchange) gU) :
    i₀.1.floerGroup ⟶ pairHomology i.2.pair :=
  (homologyFunctor (ZMod 2)).map ((pairReading .hat k).homAll i₀.2.isDiagramPair ≫ hU.hom hatHoms)

private theorem comp_eq_of_comp_eq {C : Type*} [Category C] {A A' B B' D D' : C} {β : A ⟶ A'}
    {r : A' ⟶ B'} {v : B' ⟶ D'} {r' : A ⟶ B} {b : B ⟶ B'} {u : B ⟶ D} {c : D ⟶ D'}
    (h : β ≫ r = r' ≫ b) (h' : b ≫ v = u ≫ c) : β ≫ r ≫ v = (r' ≫ u) ≫ c := by
  rw [reassoc_of% h, h', Category.assoc]

/-- **Steps** carry readings of elements to readings of the same elements. -/
theorem carriedMap_eq_of_areJoined {hU : IsCarriedSide (vertexSteps (pairReading .hat k) hk)
      (vertexSteps (pairReading .hat t) ht) E.toBase (@IsUpperExchange) gU}
    {hV : IsCarriedSide (vertexSteps (pairReading .hat k) hk)
      (vertexSteps (pairReading .hat t) ht) E.toBase (@IsUpperExchange) gV}
    (hj : hU.AreJoined hV hatHoms) {x₀ : i₀.1.floerGroup} {y₀ : j₀.1.floerGroup}
    (h₀ : FloerLimit.of i₀.1 x₀ = FloerLimit.of j₀.1 y₀) {x : i.1.floerGroup} {y : j.1.floerGroup}
    (h : FloerLimit.of i.1 x = FloerLimit.of j.1 y)
    (e : carriedMap hU x₀ = readGroup i.2.isDiagramPair x) :
    carriedMap hV y₀ = readGroup j.2.isDiagramPair y := by
  obtain ⟨b, c, ⟨β, hβ, eb⟩, ⟨γ, hγ, ec⟩, e'⟩ := hj
  obtain rfl : groupMap β.hom x₀ = y₀ :=
    (bijective_floerLimit_of j₀.1).1 ((hβ.floerLimit_of_apply x₀).trans h₀)
  obtain rfl : groupMap γ.hom x = y :=
    (bijective_floerLimit_of j.1).1 ((hγ.floerLimit_of_apply x).trans h)
  have h1 : groupMap β.hom ≫ carriedMap hV = carriedMap hU ≫ (homologyFunctor (ZMod 2)).map c.hom :=
    ((homologyFunctor (ZMod 2)).map_comp _ _).symm.trans ((congrArg _ (comp_eq_of_comp_eq eb
      e')).trans ((homologyFunctor (ZMod 2)).map_comp _ _))
  have h2 : groupMap γ.hom ≫ readGroup j.2.isDiagramPair =
      readGroup i.2.isDiagramPair ≫ (homologyFunctor (ZMod 2)).map c.hom :=
    ((homologyFunctor (ZMod 2)).map_comp _ _).symm.trans ((congrArg _ ec).trans
      ((homologyFunctor (ZMod 2)).map_comp _ _))
  have h3 := congrArg (fun g => g x₀) h1
  have h4 := congrArg (fun g => g x) h2
  refine h3.trans (Eq.trans ?_ h4.symm)
  exact congrArg ((homologyFunctor (ZMod 2)).map c.hom) e

/-- **The map of a carried side** is that of the exchange. -/
theorem carriedMap_apply (hU : IsCarriedSide (vertexSteps (pairReading .hat k) hk)
      (vertexSteps (pairReading .hat t) ht) E.toBase (@IsUpperExchange) gU)
    {P : BodyPair i.2.surface} (hP : BodyPair.move gU i₀.2.pair = P)
    (h : IsUpperExchange P i.2.pair) {d : i₀.1.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ i.2.surface}
    (hd : ∀ x, d x = gU (i₀.2.chart x)) (hd' : IsDiagramPair k i₀.1.diagram d P)
    (x : i₀.1.floerGroup) : carriedMap hU x = exchangeMap h (readGroup hd' x) := by
  subst hP
  obtain rfl : i₀.2.chart.trans gU.toDiffeomorph = d := Diffeomorph.ext fun x => (hd x).symm
  have e : carriedMap hU = readGroup hd' ≫ exchangeMap h := by
    refine Eq.trans (congrArg (homologyFunctor (ZMod 2)).map ?_) (Functor.map_comp _ _ _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ hatHoms.hom h)
      ((pairReading .hat k).homAll_map gU i₀.2.isDiagramPair rfl hd'))
  exact congrArg (fun f => f x) e

variable {f : X.carrier → ℝ} {W W' : BasedSide X} (hh : ∀ x, levelFn T x = 0 → f =ᶠ[𝓝 x] fun y =>
  1 - levelFn T y) (hw : X.basepoint ∉ T.closedTube)
  (hpos : (∀ n : FloerVertex (reversed X₀) .hat k, 0 < n.diagram.genus) ∨
    ∀ t, ∀ n : FloerVertex (reversed X) .hat t, 0 < n.diagram.genus)
  (hWW : Relation.EqvGen (IsTubeStep f T) W W') (hW : W.IsBelow f T.closedTube)
  {a : FloerLimit (reversed X₀) .hat k}
include hh hw hpos hWW hW

/-- **Chains of steps** carry the values of the exchanges along. -/
theorem carries_of_eqvGen
    (hk : ∀ n : FloerVertex (reversed X₀) .hat k, (n.diagram.spinGenerators k).Nonempty)
    (ht : ∀ n : FloerVertex (reversed X) .hat t, (n.diagram.spinGenerators t).Nonempty)
    {c : FloerLimit (reversed X) .hat t} (H : hatClasses.Carries E W a c) :
    hatClasses.Carries E W' a c := by
  rintro F i₀ i hi W₀ hW₀ P Q h _ _ ⟨n₀, d₀, hd₀, x, hn₀, hi₀, hx, rfl⟩
    ⟨n, d, hd, y, hn, hid, hy, rfl⟩
  have hn₀ : n₀.side.carrier = E.toBase ⁻¹' W'.carrier := hn₀ ▸ hW₀
  obtain ⟨U₀, hU₀⟩ := DualTube.exists_side E hh hw hW
  let m₀ := vertexOver .hat k (turnedSide U₀)
  have hm₀ : m₀.side.carrier = E.toBase ⁻¹' W.carrier :=
    (congrArg BasedSide.carrier (side_vertexOver _)).trans hU₀
  let m := vertexOver .hat t (turnedSide W)
  have hmW : m.side = turnedSide W := side_vertexOver _
  have hg := genus_eq_of_isBelow E hw hW hm₀ hmW
  obtain ⟨u⟩ := nonempty_vertexReading (hpos.elim (· _) fun h => hg ▸ h t m) (hk _)
  obtain ⟨v⟩ := nonempty_vertexReading (hpos.elim (fun h => hg ▸ h _) (· t m)) (ht _)
  obtain ⟨g, hU⟩ := exists_isCarriedSide (hne₀ := hk) (hne := ht) E hh hw (pairReading .hat k)
    (pairReading .hat t) u v hW hm₀ hmW
  let j₀ : (vertexSteps (pairReading .hat t) ht).Index := ⟨m, v⟩
  let i₁ : (vertexSteps (pairReading .hat k) hk).Index := ⟨n₀, F, d₀, P, hd₀⟩
  let j₁ : (vertexSteps (pairReading .hat t) ht).Index := ⟨n, F, d, Q, hd⟩
  have hi₁ : ∀ z, i₁.2.incl z = i₀ z := fun z =>
    (hi₀ _).symm.trans (congrArg i₀ (d₀.apply_symm_apply z))
  have hj₁ : ∀ z, j₁.2.incl z = i z := fun z =>
    (hid _).symm.trans (congrArg i (d.apply_symm_apply z))
  have hP : BodyPair.move (.refl F) P = P := bodyPairs.move_refl P
  have hV : IsCarriedSide (i₀ := i₁) (i := j₁) (vertexSteps (pairReading .hat k) hk)
      (vertexSteps (pairReading .hat t) ht) E.toBase (@IsUpperExchange) (.refl F) :=
    ⟨hn₀.trans (congrArg (fun V => E.toBase ⁻¹' V.carrier) hn.symm),
      fun z => (hj₁ z).trans ((hi z).symm.trans (congrArg _ (hi₁ z).symm)),
      (hP.symm ▸ h : IsUpperExchange (BodyPair.move (.refl F) P) Q)⟩
  have hR : (vertexSteps (pairReading .hat k) hk).IsStrong ∨
      (vertexSteps (pairReading .hat t) ht).IsStrong :=
    hpos.imp (fun h => isStrong_vertexSteps hk ⟨h, fun {n _ _ _} => IsSurfaceMap.areHomotopic (h n)⟩
      (towersAgree_pairModel .hat)) fun h => isStrong_vertexSteps ht ⟨h t, fun {n _ _ _} =>
        IsSurfaceMap.areHomotopic (h t n)⟩ (towersAgree_pairModel .hat)
  obtain ⟨x', hx'⟩ := (bijective_floerLimit_of m₀).2 a
  obtain ⟨y', hy'⟩ := (bijective_floerLimit_of m).2 c
  have hJ : hU.AreJoined hV hatHoms := areJoined_of_eqvGen (i := j₀) (j := j₁) E hR (fun W hW =>
    exists_isCarriedSide_vertexOver E hh hw _ _ (hpos.imp_right (· t)) hW) hWW hmW hn hU hV
  refine (carriedMap_apply hV hP h (fun _ => rfl) hd₀ x).symm.trans (carriedMap_eq_of_areJoined hJ
    (hx'.trans hx.symm) (hy'.trans hy.symm) ?_)
  have hd := u.isDiagramPair.map g
  refine (carriedMap_apply hU rfl hU.rel (fun _ => rfl) hd x').trans
    (H (i₀ := u.incl.comp ⟨g.symm, g.symm.toDiffeomorph.continuous⟩) (fun x => ?_) hm₀ hU.rel
      ⟨m₀, _, hd, x', rfl, fun y => ?_, hx', rfl⟩
        ⟨m, _, v.isDiagramPair, y', hmW, v.incl_chart, hy', rfl⟩)
  · exact (hU.incl_apply _).symm.trans (congrArg v.incl (g.toDiffeomorph.apply_symm_apply x))
  · exact (congrArg u.incl (g.toDiffeomorph.symm_apply_apply _)).trans (u.incl_chart y)

/-- **Elements that go to one another** at a side below the tube do so at all sides to which it is
joined off the tube. -/
theorem ClassTheory.GoesTo.of_eqvGen {b : FloerLimit (reversed X) .hat s}
    (H : hatClasses.GoesTo E W a b) (hW' : W'.IsBelow f T.closedTube) :
    hatClasses.GoesTo E W' a b :=
  H.of_carries hasStructures_hatClasses hw hW' fun hk _ ht _ =>
    carries_of_eqvGen hh hw hpos hWW hW hk ht

end RefinedNotions

end
