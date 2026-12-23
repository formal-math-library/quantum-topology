/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp
import Canon.Lemmas.FurtherTheory.GraphHQFT.MapChange
import Canon.Lemmas.Supplements.GraphHQFT.Union.Unique

/-!
# Parts of parts

## Main results

* `Supplements.GraphHQFT.comp_iso`: the isomorphisms of colours of a composite of embeddings.
* `Supplements.GraphHQFT.exists_trans`: a part of a part of a coloured graph is a part of it.
* `Supplements.GraphHQFT.carries_comp`: identifications with their ends are composed.
-/

open Set Function Topology HQFT RibbonGraphB CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Comp

variable {P Q R : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W} {j' : Q.space.W → R.space.W}
  (E : P.Embedding Q j) (E' : Q.Embedding R j') {r : Fin P.graph.arcs} {p : P.Point} {q : Q.Point}
  {s : R.Point} (γ'' : R.Track s (.inl (E'.arc (E.arc r)))) (γ' : Q.Track q (.inl (E.arc r)))
  (γ : P.Track p (.inl r)) {a b c : G} (ha : MappedGraph.DiffersBy φ γ'' γ' a)
  (hb : MappedGraph.DiffersBy φ γ' γ b) (hc : MappedGraph.DiffersBy φ γ'' γ c) (h : a * b = c)

theorem compOfFrame_iso {τ : ∀ r, Path.Homotopic.Quotient x (R.map (R.graph.copy (.inl r)))}
    {U : Fin R.graph.arcs → C} {σ : ∀ c, Path.Homotopic.Quotient x (R.map (R.graph.copy (.inr c)))}
    {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true}
    (f : R.colouring.Frame τ U σ m) : (E.compOfFrame E' f).iso γ'' γ rfl c hc =
      S.action.compIso h (E'.iso γ'' γ' rfl a ha) (E.iso γ' γ rfl b hb) := by
  let f₁ := (E'.pullFrame f).toFrame
  let f₂ := (E.pullFrame (E'.pullFrame f)).toFrame
  have H : c * quot φ (MappedGraph.image γ) (((τ (E'.arc (E.arc r))).cast rfl
      (E'.map_arc rfl).symm).cast rfl (E.map_arc rfl).symm) =
        quot φ (MappedGraph.image γ'') (τ (E'.arc (E.arc r))) :=
    (hc.mul_quot ((E.comp E').map_arc rfl) _).trans
      (congrArg (quot φ (MappedGraph.image γ'')) (cast_cast_cast _ _ _ _))
  refine S.action.compIso_left_inj H (f₂.iso γ _ rfl) ?_
  have hτ : ∀ r, τ ((E.toGraphEmbedding.comp E'.toGraphEmbedding).arc r) =
      (((τ (E'.arc (E.arc r))).cast rfl (E'.map_arc rfl).symm).cast rfl (E.map_arc rfl).symm).cast
        rfl ((E.toGraphEmbedding.comp E'.toGraphEmbedding).map_arc rfl) :=
    fun _ => (cast_cast_cast _ _ _ _).symm
  refine (compIso_trackIso (E.toGraphEmbedding.comp E'.toGraphEmbedding) hτ
    (fun r => Iso.refl (U (E'.arc (E.arc r))) ≪≫ Iso.refl _) f₂ f.toFrame γ'' γ rfl c hc H).trans ?_
  have h₁ : b * quot φ (MappedGraph.image γ) (((τ (E'.arc (E.arc r))).cast rfl
      (E'.map_arc rfl).symm).cast rfl (E.map_arc rfl).symm) =
        quot φ (MappedGraph.image γ') ((τ (E'.arc (E.arc r))).cast rfl (E'.map_arc rfl).symm) :=
    (hb.mul_quot (E.map_arc rfl) _).trans (congrArg (quot φ _) (by simp))
  have h₂ : a * quot φ (MappedGraph.image γ') ((τ (E'.arc (E.arc r))).cast rfl
      (E'.map_arc rfl).symm) = quot φ (MappedGraph.image γ'') (τ (E'.arc (E.arc r))) :=
    (ha.mul_quot (E'.map_arc rfl) _).trans (congrArg (quot φ _) (by simp))
  rw [S.action.compIso_assoc _ _ _ h H h₁ h₂]
  have h₃ : S.action.compIso h₁ (E.iso γ' γ rfl b hb) (f₂.iso γ _ rfl) = f₁.iso γ' _ rfl :=
    compIso_pullIso E f₁ (fun r => (Q.exists_track (.inl (E.arc r))).choose_spec.some) γ' γ hb rfl
      rfl h₁
  have h₄ : S.action.compIso h₂ (E'.iso γ'' γ' rfl a ha) (f₁.iso γ' _ rfl) = f.iso γ'' _ rfl :=
    compIso_pullIso E' f.toFrame (fun r => (R.exists_track (.inl (E'.arc r))).choose_spec.some) γ''
      γ' ha rfl rfl h₂
  have h₅ : arcIso (E.toGraphEmbedding.comp E'.toGraphEmbedding)
      (fun r => Iso.refl (U (E'.arc (E.arc r))) ≪≫ Iso.refl _) rfl =
        Iso.refl (U (E'.arc (E.arc r))) :=
    (Iso.refl_trans _).trans (Iso.refl_trans _)
  rw [h₃, h₄]
  refine (congrArg (transIso _ _) h₅).trans ?_
  ext
  simp [transIso]

/-- **The isomorphisms of colours of a composite** of embeddings are composed of those of both. -/
theorem comp_iso : (E.comp E').iso γ'' γ rfl c hc =
    S.action.compIso h (E'.iso γ'' γ' rfl a ha) (E.iso γ' γ rfl b hb) :=
  compOfFrame_iso E E' γ'' γ' γ ha hb hc h _

end Comp

/-- The elements by which tracks differ are multiplied. -/
theorem differsBy_trans {P Q R : MappedGraph X x} {s : R.Point} {w'' : ↥R.graph.supportᶜ}
    {γ'' : Path.Homotopic.Quotient s.1 w''} {q : Q.Point} {w' : ↥Q.graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient q.1 w'} {p : P.Point} {w : ↥P.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 w} {a b : G} (ha : MappedGraph.DiffersBy φ γ'' γ' a)
    (hb : MappedGraph.DiffersBy φ γ' γ b) : MappedGraph.DiffersBy φ γ'' γ (a * b) := by
  have h₁ := hb.mul_quot hb.1.symm (MappedGraph.image γ)
  have h₂ := ha.mul_quot ha.1.symm ((MappedGraph.image γ).cast rfl hb.1.symm)
  have h₃ := MappedGraph.differsBy_quot (φ := φ) γ'' γ (ha.1.symm.trans hb.1.symm)
  rw [quot_self, mul_one] at h₁
  rw [← h₁] at h₂
  rwa [← h₂.trans (congrArg (quot φ _) (Path.Homotopic.Quotient.cast_cast _ _ _ _ _))] at h₃

omit [RightRigidCategory C] in
/-- Isomorphisms over `1` are composed as those of the objects. -/
theorem compIso_one_symm {A B D : C} {e : D ≅ (S.action.F 1).obj B} {e' : B ≅ (S.action.F 1).obj A}
    {f : A ≅ B} {g : B ≅ D} (hf : e' ≪≫ S.action.unitIso.app A = f.symm)
    (hg : e ≪≫ S.action.unitIso.app B = g.symm) :
    S.action.compIso (one_mul 1) e e' ≪≫ S.action.unitIso.app A = (f ≪≫ g).symm := by
  rw [S.action.compIso_one, hf]
  ext
  have hn := S.action.unitIso.hom.naturality f.inv
  have hg := congrArg Iso.hom hg
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc,
    Iso.trans_inv] at hg ⊢
  rw [← hg, Category.assoc]
  exact congrArg _ hn

/-- **A part of a part is a part**, and the isomorphisms of colours are composed. -/
theorem exists_trans {P Q T : ColouredXGraph S φ} {h : Q.mapClass.Rep} {h' : T.mapClass.Rep}
    {i : P.space.W → Q.space.W} {j : Q.space.W → T.space.W} (F : P.Part Q h i) (F' : Q.Part T h' j)
    (hi : IsInclusion i) (hj : IsInclusion j)
    (hs : ∀ w, i w ∈ Q.graph.support → w ∈ P.graph.support) :
    ∃ F'' : P.Part T h' (j ∘ i), F''.arc = F'.arc ∘ F.arc ∧ F''.coupon = F'.coupon ∘ F.coupon ∧
      ∀ {p q t r r' r''} (τ : P.Track p (.inl r)) (τ' : Q.Track q (.inl r'))
        (τ'' : T.Track t (.inl r'')) (f g), F.Keeps p q r r' τ τ' f → F'.Keeps q t r' r'' τ' τ'' g →
          F''.Keeps p t r r'' τ τ'' (f ≪≫ g) := by
  obtain ⟨H⟩ : h.1.1.HomotopicRel F'.map.1.1
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) :=
    Quotient.exact (h.2.trans F'.map.2.symm)
  let t : C(↥P.graph.supportᶜ, ↥Q.graph.supportᶜ) := ⟨fun w => ⟨i w, fun h => w.2 (hs _ h)⟩,
    (hi.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ht : ∀ w : ↥P.graph.supportᶜ, (w : P.space.W) ∈ boundaryPoints P.space ∪ P.points →
      (t w : Q.space.W) ∈ boundaryPoints Q.space ∪ Q.points := fun w hw =>
    hw.imp (hi.mem_boundaryPoints _).2 fun hw => F.mapsTo_points hw
  have hF : ∀ w, h.1.1 (t w) = F.map.1.1 w := fun w => F.isPart.2.2.2 w _ rfl
  let L : F.map.1.1.HomotopyRel (F'.map.1.1.comp t)
      (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) :=
    { toFun := fun p => H (p.1, t p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun w => (H.apply_zero _).trans (hF w)
      map_one_left := fun w => H.apply_one _
      prop' := fun s w hw => (H.eq_fst s (ht w hw)).trans (hF w) }
  let E := (embeddingOfPart F hi).moved (g' := GGraph.movedRep F.map L subset_rfl) L H
    fun s w w' hw => congrArg (fun w => H (s, w)) (Subtype.ext hw)
  let E' := embeddingOfPart F' hj
  refine ⟨(E.comp E').part (.of_mapsTo (fun w hw => (hj.mem_boundary_iff _).2
    ((hi.mem_boundary_iff w).2 hw)) fun w =>
      (hj.mem_boundaryPoints _).trans (hi.mem_boundaryPoints w))
    (F'.mapsTo_points.comp F.mapsTo_points), rfl, rfl, fun {p q s r r' r''} τ τ' τ'' f g => ?_⟩
  rintro ⟨rfl, ha, hf⟩ ⟨rfl, hb, hg⟩
  have ha' : GGraph.DiffersBy φ F'.map (GGraph.movedRep F.map L subset_rfl) τ' τ 1 :=
    ha.moved L H fun s => congrArg (fun w => H (s, w))
      (Subtype.ext ((embeddingOfPart F hi).copyPoint_eq (.inl r) _))
  have hc := differsBy_trans
    (P := (P.withMap (GGraph.movedRep F.map L subset_rfl)).toMappedGraph)
    (Q := (Q.withMap F'.map).toMappedGraph) (R := (T.withMap h').toMappedGraph) hb ha'
  rw [one_mul] at hc
  refine ⟨rfl, hc, ?_⟩
  have key := comp_iso E E' τ'' τ' τ hb ha' hc (one_mul 1)
  exact (congrArg (· ≪≫ _) key).trans (compIso_one_symm hf hg)

/-- **Ends of parts of parts**: identifications with them are composed. -/
theorem carries_comp {L M N : ColouredSurface S φ} {U : Set M.M} {V W : Set N.M} {e : L.IsoOnto M U}
    {d : M.IsoOnto N V} (hW : d.toFun '' U = W) {P Q T : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    {h' : T.mapClass.Rep} {i : P.space.W → Q.space.W} {j : Q.space.W → T.space.W} {F : P.Part Q h i}
    {F' : Q.Part T h' j} {F'' : P.Part T h' (j ∘ i)} (hi : IsInclusion i) (hj : IsInclusion j)
    (hF : ∀ {p q t r r' r''} (τ : P.Track p (.inl r)) (τ' : Q.Track q (.inl r'))
      (τ'' : T.Track t (.inl r'')) (f g), F.Keeps p q r r' τ τ' f → F'.Keeps q t r' r'' τ' τ'' g →
        F''.Keeps p t r r'' τ τ'' (f ≪≫ g)) {o : Bool} {r : L.EndIso P o} {s : M.EndIso Q o}
    {t : N.EndIso T o} (hs : r.Carries s e i F.Keeps) (ht : s.Carries t d j F'.Keeps) :
    r.Carries t (e.trans d hW) (j ∘ i) F''.Keeps := by
  refine ⟨fun m => (ht.1 _).trans (congrArg j (hs.1 m)), fun {m a} γ {p q} τ hτ τ' hτ' f hf => ?_⟩
  have key : ∀ (γ' : N.Track (d.point (e.point m)) (d.mark (e.mark a)))
      (hγ : d.track (e.track γ) = γ') (hτ' : MarkedSurface.MapsTrack t.toFun γ' τ'),
      (e.colourIso γ _ rfl ≪≫ d.colourIso (e.track γ) γ' hγ) ≪≫ t.colourIso γ' τ' hτ' =
        r.colourIso γ τ hτ ≪≫ f := by
    rintro _ rfl hτ'
    obtain rfl := r.eq_point hτ
    obtain rfl := r.mapsTrack_iff.1 hτ
    obtain rfl := t.eq_point hτ'
    obtain rfl := t.mapsTrack_iff.1 hτ'
    have hr := congrArg Prod.fst (tip_mark F hi e hs.1 a)
    have ha := differsBy_end F hi e hs.1 γ
    have hr' := congrArg Prod.fst (tip_mark F' hj d ht.1 (e.mark a))
    have ha' := differsBy_end F' hj d ht.1 (e.track γ)
    let f₁ : P.colouring.colour (r.track γ) ≅ Q.colouring.colour (s.track (e.track γ)) :=
      (F.colourIso _ _ hr 1 ha ≪≫ S.action.unitIso.app _).symm
    let f₂ : Q.colouring.colour (s.track (e.track γ)) ≅ T.colouring.colour
        (t.track (d.track (e.track γ))) :=
      (F'.colourIso _ _ hr' 1 ha' ≪≫ S.action.unitIso.app _).symm
    have h₁ := hs.2 γ (r.track γ) hτ (s.track (e.track γ)) (s.mapsTrack_iff.2 rfl) f₁ ⟨hr, ha, rfl⟩
    have h₂ := ht.2 (e.track γ) (s.track (e.track γ)) (s.mapsTrack_iff.2 rfl) _ hτ' f₂
      ⟨hr', ha', rfl⟩
    obtain ⟨_, _, h₃⟩ := hf
    obtain ⟨_, _, h₄⟩ := hF _ _ _ f₁ f₂ ⟨hr, ha, rfl⟩ ⟨hr', ha', rfl⟩
    have h₅ : f = f₁ ≪≫ f₂ := congrArg Iso.symm (h₃.symm.trans h₄)
    exact (Iso.trans_assoc _ _ _).trans ((congrArg (_ ≪≫ ·) h₂).trans
      ((Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ f₂) h₁).trans
        ((Iso.trans_assoc _ _ _).trans (congrArg (_ ≪≫ ·) h₅.symm)))))
  exact key _ (MarkedSurface.IsoOnto.track_trans _ _ hW γ).symm hτ'

end Supplements.GraphHQFT
