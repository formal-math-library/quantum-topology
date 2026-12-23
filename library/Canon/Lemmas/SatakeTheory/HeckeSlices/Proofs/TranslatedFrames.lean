import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.BundleExtensions
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopFrames

/-!
# Modifications glued along frames moved by loops

A bundle on a curve that agrees off the graph of a point with the inverse image of `P` is a
modification of `P`.  Its class is that of a loop if it has a frame on the disc that the loop moves
to that of `P`.

## Main results

* `SatakeTheory.HeckeSlices.exists_translated_frame`: frames moved by loops along thickenings.
* `SatakeTheory.HeckeSlices.exists_off`: bundles that agree off the graph are modifications.
* `SatakeTheory.HeckeSlices.isLoopFrame_mul`: their frames.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra
open ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open scoped MonObj

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R S S₀ : CommAlgCat.{u} k}

theorem arcMap_one : arcMap (1 : ArcGroup k H S) = 1 :=
  (MonoidHom.mk' (arcMap (A := S)) fun a b : ArcGroup k H S =>
    algHomEquivSpec_mul a.val b.val).map_one

variable {X : Over (Spec (CommRingCat.of k))} {x : specOver R ⟶ X}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  {E N : SchemeTorsor (hopfGroup k H) (X ⊗ specOver S)} {g : (R : Type u) →ₐ[k] S}

/-- **A bundle that agrees off the graph with one over `P`** is a modification of `P`. -/
theorem exists_off (a : MapOver (graphsComplementι (paramTuple (oneTuple x) g))
      (E.pullback (graphsComplementι (paramTuple (oneTuple x) g))) N)
    (r : MapOver (X ◁ algHomEquivSpec g) N P) :
    ∃ (l : MapOver (𝟙 _) (P.pullback (offToBase (oneTuple x) g))
        (E.pullback (graphsComplementι (paramTuple (oneTuple x) g))))
      (off : MapOver (graphsComplementι (paramTuple (oneTuple x) g))
        (P.pullback (offToBase (oneTuple x) g)) E),
      off.hom = l.hom ≫ E.pullbackFst _ ∧
        l.hom ≫ a.hom ≫ r.hom = P.pullbackFst (offToBase (oneTuple x) g) := by
  obtain ⟨b, hb⟩ : ∃ b : MapOver (offToBase (oneTuple x) g)
      (E.pullback (graphsComplementι (paramTuple (oneTuple x) g))) P, b.hom = a.hom ≫ r.hom :=
    ⟨a.compOver r rfl, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : MapOver (𝟙 _) (P.pullback (offToBase (oneTuple x) g))
      (E.pullback (graphsComplementι (paramTuple (oneTuple x) g))),
      l.hom ≫ b.hom = P.pullbackFst _ :=
    ⟨b.lift (.ofPullback P _) _ (Category.id_comp _), MapOver.lift_hom_fst _ _ _ _⟩
  exact ⟨l, l.compOver (.ofPullback E _) (Category.id_comp _), rfl, by rw [← hb, hl]⟩

variable [IsSmoothProjectiveCurve X.hom]

/-- Over a larger algebra it is a given modification if the bundles are. -/
theorem off_comp_eq_offMap {M : Modification S₀ (oneTuple x) P} {f : S ⟶ S₀}
    (hg : f.hom.comp g = M.map) {e : MapOver (X ◁ algHomEquivSpec f.hom) M.source E}
    {m : MapOver (complementMap (oneTuple x) hg) (P.pullback (offToBase (oneTuple x) M.map))
      (E.pullback (graphsComplementι (paramTuple (oneTuple x) g)))}
    (hm : m.hom ≫ E.pullbackFst _ = M.off.hom ≫ e.hom)
    {a : MapOver (graphsComplementι (paramTuple (oneTuple x) g))
      (E.pullback (graphsComplementι (paramTuple (oneTuple x) g))) N}
    {n : MapOver (X ◁ algHomEquivSpec f.hom) (P.pullback (X ◁ algHomEquivSpec M.map)) N}
    (hn : (offTarget M).hom ≫ n.hom = m.hom ≫ a.hom) {r : MapOver (X ◁ algHomEquivSpec g) N P}
    (hr : n.hom ≫ r.hom = P.pullbackFst (X ◁ algHomEquivSpec M.map))
    {l : MapOver (𝟙 _) (P.pullback (offToBase (oneTuple x) g))
      (E.pullback (graphsComplementι (paramTuple (oneTuple x) g)))}
    (hl : l.hom ≫ a.hom ≫ r.hom = P.pullbackFst (offToBase (oneTuple x) g)) :
    M.off.hom ≫ e.hom = (offMap (oneTuple x) P hg).hom ≫ l.hom ≫ E.pullbackFst _ := by
  obtain ⟨b, hb⟩ : ∃ b : MapOver (offToBase (oneTuple x) g)
      (E.pullback (graphsComplementι (paramTuple (oneTuple x) g))) P, b.hom = a.hom ≫ r.hom :=
    ⟨a.compOver r rfl, rfl⟩
  have h : m.hom = (offMap (oneTuple x) P hg).hom ≫ l.hom := by
    refine b.isPullback.hom_ext ?_ ?_
    · rw [hb, ← Category.assoc, ← hn, Category.assoc, hr, Category.assoc, hl, offMap_hom_fst]
      exact MapOver.lift_hom_fst _ _ _ _
    · rw [m.isPullback.w, Category.assoc, l.isPullback.w, Category.comp_id,
        (offMap (oneTuple x) P hg).isPullback.w]
  rw [← hm, h, Category.assoc]

variable [IsAlgClosed k] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx P)

/-- **The frame of a modification by a loop extends** along a map of algebras with the loop and the
frame on the disc. -/
theorem exists_translated_frame {M : Modification S₀ (oneTuple x) P} {f : S ⟶ S₀}
    {q : specOver S ⟶ X} {hq : ⊤ ≤ q.left ⁻¹ᵁ V}
    {e : MapOver (X ◁ algHomEquivSpec f.hom) M.source E} {g : LoopGroup k H S}
    {τ₀ : discOver k S₀ ⟶ M.source.tot}
    (h₀ : IsLoopFrame σ M ((loopGroupPresheaf k H).map f g) τ₀) {τ : DiscFrame hV hs hq E}
    (hτ : τ₀ ≫ e.hom = discOverMap f ≫ τ.hom) :
    ∃ t : puncturedDiscOver k S ⟶ (E.pullback (graphsComplementι (oneTuple q))).tot,
      t ≫ (E.pullback (graphsComplementι (oneTuple q))).proj = puncturedOff hV hs hq ∧
      lift (t ≫ E.pullbackFst (graphsComplementι (oneTuple q))) (loopSection k H S g) ≫ E.act =
        puncturedDiscInclusion k S ≫ τ.hom ∧
      sourceFrame σ M ≫ e.hom = puncturedDiscOverMap f ≫ t ≫ E.pullbackFst _ := by
  let c := loopSection k H S g
  let t := lift (puncturedDiscInclusion k S ≫ τ.hom) c⁻¹ ≫ E.act
  have ht : t ≫ E.proj = puncturedOff hV hs hq ≫ graphsComplementι (oneTuple q) := by
    rw [act_lift_proj, Category.assoc, τ.hom_proj, puncturedOff_ι]
  have ht' : lift t c ≫ E.act = puncturedDiscInclusion k S ≫ τ.hom := by
    rw [← E.action.act_mul, inv_mul_cancel, E.action.act_one_point]
  refine ⟨(E.isPullback_pullbackFst _).lift _ _ ht, IsPullback.lift_snd _ _ _ _, ?_, ?_⟩
  · rw [IsPullback.lift_fst, ht']
  · have h1 : lift (sourceFrame σ M ≫ e.hom) (puncturedDiscOverMap f ≫ c) ≫ E.act =
        lift (puncturedDiscOverMap f ≫ t) (puncturedDiscOverMap f ≫ c) ≫ E.act := by
      rw [← comp_lift_assoc, ht', ← inclusion_comp f rfl, ← hτ, ← Category.assoc, h₀.comp_eq,
        act_lift_mapOver, puncturedDiscOverMap_loopSection]
    have h2 := congrArg (fun z => lift z (puncturedDiscOverMap f ≫ c)⁻¹ ≫ E.act) h1
    rwa [← E.action.act_mul, ← E.action.act_mul, mul_inv_cancel, E.action.act_one_point,
      E.action.act_one_point, ← (E.isPullback_pullbackFst _).lift_fst _ _ ht] at h2

variable (M : Modification S (oneTuple x) P)

/-- The frame off the graph moved by an arc, from that of a glued bundle. -/
theorem lift_offFrame_eq {a : MapOver (graphsComplementι (paramTuple (oneTuple x) M.map))
      (M.source.pullback (graphsComplementι (paramTuple (oneTuple x) M.map))) N}
    {r : MapOver (X ◁ algHomEquivSpec M.map) N P}
    {l : MapOver (𝟙 _) (P.pullback (offToBase (oneTuple x) M.map))
      (M.source.pullback (graphsComplementι (paramTuple (oneTuple x) M.map)))}
    (hl : l.hom ≫ a.hom ≫ r.hom = P.pullbackFst (offToBase (oneTuple x) M.map))
    {t : puncturedDiscOver k S ⟶
      (M.source.pullback (graphsComplementι (paramTuple (oneTuple x) M.map))).tot}
    (ht : t ≫ (M.source.pullback (graphsComplementι (paramTuple (oneTuple x) M.map))).proj =
      paramOff hV hs hx M.map) {τ : discOver k S ⟶ N.tot}
    (hτ : t ≫ a.hom = puncturedDiscInclusion k S ≫ τ) {b : ArcGroup k H S}
    (hb : τ ≫ r.hom = lift (discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom) (arcMap b) ≫ P.act) :
    lift (offFrame σ M ≫ l.hom) (puncturedDiscInclusion k S ≫ arcMap b) ≫
      (M.source.pullback (graphsComplementι (paramTuple (oneTuple x) M.map))).act = t := by
  obtain ⟨c, hc⟩ : ∃ c : MapOver (offToBase (oneTuple x) M.map)
      (M.source.pullback (graphsComplementι (paramTuple (oneTuple x) M.map))) P,
      c.hom = a.hom ≫ r.hom := ⟨a.compOver r rfl, rfl⟩
  refine c.isPullback.hom_ext ?_ ?_
  · rw [act_lift_mapOver, hc, Category.assoc, hl, offFrame_fst, ← Category.assoc t, hτ,
      Category.assoc, hb, comp_lift_assoc]
  · rw [act_lift_proj, Category.assoc, l.isPullback.w, Category.comp_id, offFrame_proj, ht]

/-- **The frame of a modification** whose frame on the punctured disc is moved by an arc and a loop
to a frame on the disc. -/
theorem isLoopFrame_mul {w t : puncturedDiscOver k S ⟶
      (M.source.pullback (graphsComplementι (paramTuple (oneTuple x) M.map))).tot}
    (hw : w ≫ M.source.pullbackFst _ = sourceFrame σ M) {b : ArcGroup k H S}
    (hb : lift w (puncturedDiscInclusion k S ≫ arcMap b) ≫
      (M.source.pullback (graphsComplementι (paramTuple (oneTuple x) M.map))).act = t)
    (τ : DiscFrame hV hs (le_preimage_paramTuple hx M.map) M.source) {g : LoopGroup k H S}
    (ht : lift (t ≫ M.source.pullbackFst _) (loopSection k H S g) ≫ M.source.act =
      puncturedDiscInclusion k S ≫ τ.hom) :
    IsLoopFrame σ M (ArcGroup.toLoopGroup k H S b * g) τ.hom := by
  refine ⟨τ.hom_proj, ?_⟩
  have h0 : loopSection k H S (ArcGroup.toLoopGroup k H S b) =
    puncturedDiscInclusion k S ≫ arcMap b := loopSection_toLoopGroup k H S b
  rw [loopSection_mul, M.source.action.act_mul, ← ht, ← hb, ← hw, h0]
  exact congrArg (fun z => lift z (loopSection k H S g) ≫ M.source.act)
    (act_lift_mapOver (MapOver.ofPullback M.source _) _ _)

end SatakeTheory.HeckeSlices

end
