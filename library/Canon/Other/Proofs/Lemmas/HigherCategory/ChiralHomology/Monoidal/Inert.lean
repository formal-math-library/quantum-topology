import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Monoidal.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.SubDiscs
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RetractEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.SliceTwist

/-!
# Inert maps of tuples go to coCartesian edges

A map of tuples over an identity of simplices which is inert and covers its targets forgets some
members and keeps the others, so it has a section. Composing discs with the idempotent of the
section forgets the discs in the forgotten members, which an algebra inverts once pushed forward,
as it sends inert maps to coCartesian edges. So a section which extends an algebra and has colimit
cocones on the discs over every tuple sends the map to a coCartesian edge.

## Main results

* `Canon.DiscsAndFamilies.invertsTupleMap_of_isInert`

See more: Lurie, *On the classification of topological field theories*, Section 4.1.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ}

/-- An open part over the same simplex which contains all the points is the whole member. -/
theorem FramedMember.IsOpenPart.eq_of_subset {a : SimplexCategory} {T T' : FramedMember n a}
    (h : T.IsOpenPart (𝟙 a) T') (h' : T'.carrier ⊆ T.carrier) : T = T' := by
  obtain ⟨hT, hf⟩ := h
  obtain ⟨s, c, f⟩ := T
  obtain ⟨s', c', f'⟩ := T'
  obtain rfl : s = s' := Set.Subset.antisymm (fun p hp ↦ by simpa using (hT p hp).1) h'
  obtain rfl : f = f' := hf.trans (Bordism.Framing.ext (funext fun p ↦
    congrArg f'.vec (Bordism.IsOpenPullback.toBase_refl s p)))
  rfl

namespace DiscsAndFamilies

open coherentNerve RelativeExtension
open Bordism.PieceValues (Covers InvertsTupleMap)

/-- An inert map of tuples over an identity of simplices which covers its targets has a section,
whose idempotent fixes the points which it keeps. -/
theorem exists_section_of_isInert {T T' : FamilyTuple n} (φ : T ⟶ T')
    (h : T.simplex = T'.simplex) (hφ : φ.simplexMap = eqToHom h)
    (hi : SegalGamma.IsInert φ.map) (hcov : Covers φ) :
    ∃ ψ : T' ⟶ T, ψ ≫ φ = 𝟙 T' ∧ (φ ≫ ψ).simplexMap = 𝟙 T.simplex ∧
      ∀ i, φ.map.toFun i ≠ none → (φ.map ≫ ψ.map).toFun i = some i := by
  obtain ⟨a, I, mem, tr⟩ := T
  obtain ⟨a', I', mem', tr'⟩ := T'
  obtain rfl : a = a' := h
  obtain ⟨s, f, hop, hdis⟩ := φ
  obtain rfl : s = 𝟙 a := hφ
  choose g hg hg' using hi
  have hmem : ∀ j, mem (g j) = mem' j := fun j ↦
    (hop (g j) j (hg j)).eq_of_subset fun p hp ↦ by
      obtain ⟨q, hq, r, hr, hrp⟩ := hcov j p hp
      obtain rfl : q = g j := hg' j q hq
      obtain rfl : r = p := by
        refine Eq.trans ?_ hrp
        show r = (r.1, TopologicalSimplex.map (𝟙 a) r.2)
        rw [TopologicalSimplex.map_id]
        rfl
      exact hr
  refine ⟨⟨𝟙 a, ⟨fun j ↦ some (g j)⟩, fun j i e ↦ ?_, fun j j' i hne e e' ↦ ?_⟩,
    FamilyTuple.hom_ext (Category.id_comp _) (SegalGamma.Hom.ext (funext hg)),
    Category.id_comp _, fun i e ↦ ?_⟩
  · obtain rfl : g j = i := Option.some.inj e
    show (mem' j).IsOpenPart (𝟙 a) (mem (g j))
    rw [hmem j]
    exact FramedMember.IsOpenPart.refl _
  · refine absurd (Option.some.inj ((hg j).symm.trans ((congrArg f.toFun ?_).trans (hg j')))) hne
    exact (Option.some.inj e).trans (Option.some.inj e').symm
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 e
    show (f.toFun i).bind (fun j ↦ some (g j)) = some i
    rw [hj, Option.bind_some, hg' j i hj]

variable {T T' : FamilyTuple n}

/-- The points of an object over a tuple which do not go to members forgotten by a map. -/
def Kept {X : SegalGamma} (u : X ⟶ T.index) (f : T.index ⟶ T'.index) (i : Fin X.card) : Prop :=
  ∀ p, u.toFun i = some p → f.toFun p ≠ none

/-- The part of an object over a tuple at the points which do not go to members forgotten by a
map. -/
noncomputable def keptPart (B : DiscsAndFamilies n) (u : index B.obj ⟶ T.index)
    (f : T.index ⟶ T'.index) : Retract B := by
  classical
  exact part B (Subtype.val_injective.comp
    (Fintype.equivFin {i // Kept u f i}).symm.injective)

theorem exists_kept_iff {X : SegalGamma} {u : X ⟶ T.index} {f : T.index ⟶ T'.index}
    {i : Fin X.card} [Fintype {i // Kept u f i}] :
    (∃ a, (Subtype.val ∘ (Fintype.equivFin {i // Kept u f i}).symm) a = i) ↔ Kept u f i :=
  ⟨fun ⟨a, ha⟩ ↦ ha ▸ ((Fintype.equivFin {i // Kept u f i}).symm a).2,
    fun hi ↦ ⟨Fintype.equivFin _ ⟨i, hi⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩⟩

/-- A point which is not kept goes to a forgotten member. -/
theorem exists_of_not_kept {X : SegalGamma} {u : X ⟶ T.index} {f : T.index ⟶ T'.index}
    {i : Fin X.card} (hi : ¬Kept u f i) : ∃ p, u.toFun i = some p ∧ f.toFun p = none := by
  by_contra h
  exact hi fun p hp hp' ↦ h ⟨p, hp, hp'⟩

/-- Forgetting the discs in the forgotten members is composition with the idempotent of a split
inert map. -/
theorem precomp_kept_eq_postcomp {X : SegalGamma} {l k : ℕ} (d : DiscsInMembers T.member X l)
    {e : Fin k → Fin X.card} (he : Function.Injective e) (φ : T ⟶ T') (ψ : T' ⟶ T)
    (hk : ∀ i, (∃ a, e a = i) ↔ Kept d.map φ.map i)
    (hs : (φ ≫ ψ).simplexMap = 𝟙 T.simplex)
    (hψ : ∀ i, φ.map.toFun i ≠ none → (φ.map ≫ ψ.map).toFun i = some i) :
    d.precomp (RectilinearFamily.ofMap n (SegalGamma.partProj e ≫ SegalGamma.partIncl e)
      ((SegalGamma.isInjOff_partProj he).comp (SegalGamma.isInjOff_partIncl he)) l) =
      d.postcomp (φ ≫ ψ) := by
  refine DiscsInMembers.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) ?_ fun i h₁ h₂ ↦ ?_
  · show ((SegalGamma.partProj e ≫ SegalGamma.partIncl e).toFun i).bind d.map.toFun =
      (d.map.toFun i).bind (φ.map ≫ ψ.map).toFun
    rcases SegalGamma.partProj_comp_partIncl_cases he i with hi | ⟨hi, hi'⟩ <;> rw [hi]
    · rcases hd : d.map.toFun i with - | p
      · simpa using hd
      · obtain ⟨a, -, ha⟩ := Option.bind_eq_some_iff.1 hi
        simpa [hd] using (hψ p ((hk i).1 ⟨a, Option.some.inj ha⟩ p hd)).symm
    · obtain ⟨p, hp, hp'⟩ := exists_of_not_kept fun h ↦ ((hk i).2 h).elim hi'
      show none = (d.map.toFun i).bind (φ.map ≫ ψ.map).toFun
      rw [hp]
      show none = (φ.map.toFun p).bind ψ.map.toFun
      rw [hp']
      rfl
  · show d.base = (TopologicalSimplex.map (φ ≫ ψ).simplexMap).comp d.base
    rw [hs, TopologicalSimplex.map_id]
    rfl
  · have hi : (SegalGamma.partProj e ≫ SegalGamma.partIncl e).toFun i = some i :=
      (SegalGamma.partProj_comp_partIncl_cases he i).resolve_right fun h' ↦ h₁ <| by
        show ((SegalGamma.partProj e ≫ SegalGamma.partIncl e).toFun i).bind d.map.toFun = none
        rw [h'.1]
        rfl
    simp only [DiscsInMembers.precomp, DiscsInMembers.postcomp, RectilinearFamily.ofMap, hi,
      Option.get_some]
    exact DiscMap.precomp_id _

theorem idem_constAt {C : Type} [EnrichedCategory SSet.{0} C] {B : C} (R : Retract B)
    (L : SimplexCategoryᵒᵖ) : constAt (R.idem (op ⦋0⦌)) L = R.idem L := by
  refine (map_compAt _ _ _).trans (congrArg₂ compAt ?_ ?_)
  all_goals exact map_constAt _ _

/-- The idempotent of a split inert map forgets the discs in the forgotten members, naturally in
the maps of discs over the tuple. -/
noncomputable def keptTwist (φ : T ⟶ T') (ψ : T' ⟶ T)
    (hs : (φ ≫ ψ).simplexMap = 𝟙 T.simplex)
    (hψ : ∀ i, φ.map.toFun i ≠ none → (φ.map ≫ ψ.map).toFun i = some i) :
    SliceTwist (toGamma n) IsDiscs (v := tupleVertex T)
      (compAt (tupleArrow φ) (tupleArrow ψ)) where
  endo {B} u := (keptPart B u φ.map).idem (op ⦋0⦌)
  comp_endo {A B} hA hB L f g := by
    classical
    obtain ⟨X, rfl⟩ : ∃ X, A = DiscsAndFamilies.of (.inl X) := by
      rcases A with X | S
      exacts [⟨X, rfl⟩, Bool.noConfusion hA]
    obtain ⟨Y, rfl⟩ : ∃ Y, B = DiscsAndFamilies.of (.inl Y) := by
      rcases B with Y | S
      exacts [⟨Y, rfl⟩, Bool.noConfusion hB]
    refine (congrArg (compAt · f) (idem_constAt _ L)).trans
      (Eq.trans ?_ (congrArg (compAt f) (idem_constAt _ L)).symm)
    let RA := keptPart (DiscsAndFamilies.of (.inl X) : DiscsAndFamilies n)
      ((toGamma n).map f ≫ g) φ.map
    let RB := keptPart (DiscsAndFamilies.of (.inl Y) : DiscsAndFamilies n) g φ.map
    have h₁ : compAt (RA.idem L) (compAt f (constAt RB.proj L)) = compAt f (constAt RB.proj L) := by
      refine idem_part_comp _ _ fun i hi ↦ ?_
      have hni : ¬Kept ((toGamma n).map f ≫ g) φ.map i := fun h ↦
        (exists_kept_iff.2 h).elim hi
      have hm : indexMap (compAt f (constAt RB.proj L)) = indexMap f ≫ indexMap RB.proj :=
        ((toGamma n).map_comp _ _).trans (congrArg (_ ≫ ·) ((toGamma n).map_restrict _ _))
      rw [hm]
      show ((indexMap f).toFun i).bind (indexMap RB.proj).toFun = none
      obtain ⟨p, hp, hp'⟩ := exists_of_not_kept hni
      obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.1 hp
      refine (congrArg (Option.bind · _) (show (indexMap f).toFun i = some j from hj)).trans ?_
      refine indexMap_part_proj_eq_none _ fun a ha ↦ ?_
      exact exists_kept_iff.1 ⟨a, ha⟩ p hj' hp'
    have h₂ : compAt (RA.idem L) f = compAt (compAt (RA.idem L) f) (RB.idem L) := by
      refine (comp_idem_part _ _ fun i j hij ↦ exists_kept_iff.2 fun p hp hp' ↦ ?_).symm
      have hm : indexMap (compAt (RA.idem L) f) =
          (indexMap RA.proj ≫ indexMap RA.incl) ≫ indexMap f :=
        ((toGamma n).map_comp _ _).trans (congrArg (· ≫ indexMap f)
            (((toGamma n).map_comp _ _).trans
          (congrArg₂ (· ≫ ·) ((toGamma n).map_restrict _ _) ((toGamma n).map_restrict _ _))))
      rw [hm] at hij
      obtain ⟨i', hi', hj'⟩ := Option.bind_eq_some_iff.1 hij
      obtain ⟨a, -, ha⟩ := Option.bind_eq_some_iff.1 hi'
      have hk : Kept ((toGamma n).map f ≫ g) φ.map i' :=
        exists_kept_iff.1 ⟨a, Option.some.inj ha⟩
      refine hk p ?_ hp'
      show ((indexMap f).toFun i').bind g.toFun = some p
      exact (congrArg (Option.bind · g.toFun) hj').trans hp
    show compAt (RA.idem L) f = compAt f (RB.idem L)
    calc
      compAt (RA.idem L) f = compAt (compAt (RA.idem L) f) (RB.idem L) := h₂
      _ = compAt (compAt (RA.idem L) (compAt f (constAt RB.proj L))) (constAt RB.incl L) := by
        rw [compAt_assoc (RA.idem L) (compAt f _) _, compAt_assoc f _ _, compAt_assoc]
      _ = compAt f (RB.idem L) := by rw [h₁, compAt_assoc]
  endo_comp {B} hB L f := by
    classical
    obtain ⟨X, rfl⟩ : ∃ X, B = DiscsAndFamilies.of (.inl X) := by
      rcases B with X | S
      exacts [⟨X, rfl⟩, Bool.noConfusion hB]
    refine (congrArg (compAt · f) (idem_constAt _ L)).trans ?_
    refine (congrArg (compAt · f) (idem_part_discs _ L)).trans ?_
    change DiscsAndFamiliesHom.comp _ f =
      DiscsAndFamiliesHom.comp f (DiscsAndFamiliesHom.families (φ ≫ ψ))
    cases f with
    | embedding d =>
      refine congrArg DiscsAndFamiliesHom.embedding
        (precomp_kept_eq_postcomp d ?_ φ ψ (fun _ ↦ exists_kept_iff) hs hψ)
      exact Subtype.val_injective.comp (Equiv.injective _)

/-- Forgetting the discs of a part is inert, so an algebra sends it to a coCartesian edge. -/
theorem isEquivalenceEdge_part_proj {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra n S)
    (H : NerveSection (toGamma n).toNerve S.diagram)
    (hH : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((inclDiscs n).app m σ) = D.toSection.app σ)
    {X : SegalGamma} {k : ℕ} {e : Fin k → Fin X.card} (he : Function.Injective e) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
      (coherentEdge (part (DiscsAndFamilies.of (.inl X) : DiscsAndFamilies n) he).proj))) := by
  let a : (LittleDiscs.of (n := n) X ⟶[SSet.{0}] LittleDiscs.of (SegalGamma.mk k)).obj (op ⦋0⦌) :=
    RectilinearFamily.ofMap n (SegalGamma.partProj e) (SegalGamma.isInjOff_partProj he) _
  have heq : (inclDiscs n).app (op ⦋1⦌) (coherentEdge a) =
      coherentEdge (part (DiscsAndFamilies.of (.inl X) : DiscsAndFamilies n) he).proj := by
    refine edge_ext rfl rfl (heq_of_eq ?_)
    refine Eq.trans ?_ (edgeMap_coherentEdge _).symm
    exact congrArg DiscsAndFamiliesHom.discs (edgeMap_coherentEdge a)
  have hin : SegalGamma.IsInert
      (NerveSection.chain (LittleDiscs.toGamma n) (coherentEdge a)).hom := by
    have hmap : (NerveSection.chain (LittleDiscs.toGamma n) (coherentEdge a)).hom =
        SegalGamma.partProj e := congrArg RectilinearFamily.map (edgeMap_coherentEdge a)
    rw [hmap]
    exact fun j ↦ ⟨e j, Function.partialInv_left he j,
      fun i hi ↦ ((he.isPartialInv j i).1 hi).symm⟩
  have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) σ)) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌) τ)) := by
    rintro σ _ rfl hσ
    exact hσ
  refine key heq (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_
    (D.inert (coherentEdge a) hin))
  exact (hH (coherentEdge a)).symm

open SSet in
/-- A section which extends an algebra and has colimit cocones on the discs over every tuple sends
inert maps of tuples over identities of simplices which cover their targets to coCartesian
edges. -/
theorem invertsTupleMap_of_isInert {S : SymmetricMonoidalQuasicategory.{u + 1}}
    {D : DiscAlgebra n S}
    {Φ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {_} _ ↦ True}
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      Φ.toNerveSection.app ((inclDiscs n).app m σ) = D.toSection.app σ)
    (hc : ∀ (T : FamilyTuple n) (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ c),
      IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T) h)
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (tuplePoint T) h))
    {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex)
    (hφ : φ.simplexMap = eqToHom h) (hi : SegalGamma.IsInert φ.map) (hcov : Covers φ) :
    InvertsTupleMap Φ.toNerveSection φ := by
  classical
  have hF := S.isQuasicategory
  obtain ⟨ψ, hψφ, hs, hψ⟩ := exists_section_of_isInert φ h hφ hi hcov
  let R := keptTwist φ ψ hs hψ
  -- The edge of the section, pushed along the map.
  have hψe : IsEquivalenceEdge_o (Edge.mk' ((S.diagram.map φ.map).app (op ⦋1⦌)
      (Φ.toNerveSection.app (m := op ⦋1⦌)
        ((ofFamilies n).ofNerve.app (op ⦋1⦌) (ComposableArrows.mk₁ ψ))))) := by
    have hlast : (baseChain (upMap.{u + 1} (toGamma n).toNerve) (m := op ⦋1⦌)
        ⟨arrowEdge (tupleArrow ψ)⟩).obj (Fin.last 1) = T.index :=
      congrArg (fun B : DiscsAndFamilies n ↦ index B.obj)
        (by
          unfold arrowEdge
          exact objAt_pushed_of_last (φ := tupleArrow ψ) rfl :
            objAt (arrowEdge (tupleArrow ψ)) ⟨⟨Fin.last 1⟩⟩ = point (tupleVertex T))
    let k : (baseChain (upMap.{u + 1} (toGamma n).toNerve) (m := op ⦋1⦌)
        ⟨arrowEdge (tupleArrow ψ)⟩).obj (Fin.last 1) ⟶ T'.index := eqToHom hlast ≫ φ.map
    have hcol : ∀ g : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ T'.index,
        g ≍ k → IsColimitCylinder (slicePush.{u + 1} IsDiscs (tupleArrow ψ) ▷ Δ[1] ≫
          sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T) g)
          (vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (tuplePoint T) g) := by
      intro g hg
      obtain rfl : g = φ.map := eq_of_heq (hg.trans (eqToHom_comp_heq _ _))
      have := hF T'.index
      refine isColimitCylinder_slicePush_of_twist R
        (congrArg DiscsAndFamiliesHom.families hψφ) Φ φ.map (hc T T'.index φ.map) fun B hB u ↦ ?_
      obtain ⟨X, rfl⟩ : ∃ X, B = DiscsAndFamilies.of (.inl X) := by
        rcases B with X | S'
        exacts [⟨X, rfl⟩, Bool.noConfusion hB]
      refine Φ.toNerveSection.isEquivalenceEdge_idem hF _
        (isEquivalenceEdge_part_proj D _ (fun σ ↦ hr σ) _) _ ?_
      refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
      let he : Function.Injective (Subtype.val ∘ (Fintype.equivFin {i // Kept u φ.map i}).symm) :=
        Subtype.val_injective.comp (Fintype.equivFin _).symm.injective
      show ((SegalGamma.partProj _).toFun i).bind (fun a ↦ ((SegalGamma.partIncl _).toFun a).bind
        (u ≫ φ.map).toFun) = (u ≫ φ.map).toFun i
      refine (Option.bind_assoc _ _ _).symm.trans ?_
      rcases SegalGamma.partProj_comp_partIncl_cases he i with hi' | ⟨hi', hi''⟩
      · exact (congrArg (Option.bind · _) hi').trans rfl
      · refine (congrArg (Option.bind · _) hi').trans ?_
        obtain ⟨p, hp, hp'⟩ :=
          exists_of_not_kept fun h ↦ ((exists_kept_iff (u := u) (f := φ.map)).2 h).elim hi''
        show none = (u.toFun i).bind φ.map.toFun
        rw [hp]
        exact hp'.symm
    have := hF T'.index
    have hv := isEquivalenceEdge_val_arrowEdge_of_slicePush IsDiscs (tupleArrow ψ) Φ k
      (hc T' T'.index) hcol
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ hv
    refine (Φ.val_eq_toNerveSection _).trans ?_
    have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
        ∀ (a : (NerveSection.chain (toGamma n).toNerve σ).right ⟶ T'.index)
          (b : (NerveSection.chain (toGamma n).toNerve τ).right ⟶ T'.index), a ≍ b →
          (S.diagram.map a).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) σ) =
            (S.diagram.map b).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) τ) := by
      rintro σ _ rfl a b h
      cases h
      rfl
    exact key (arrowEdge_tupleArrow ψ) _ _
      ((heq_of_eq (lastHom_mk _ _)).trans (eqToHom_comp_heq _ _))
  -- The triangle over the section and the map.
  let t : NerveSection (nerveMap (FamilyTuple.toGamma n)) S.diagram :=
    FamilyTuple.ofNerve_toNerve n ▸ Φ.toNerveSection.pullback (ofFamilies n).ofNerve
  have ht : ∀ {A B : FamilyTuple n} (f : A ⟶ B), t.arrowValue f ≍
      Φ.toNerveSection.app (m := op ⦋1⦌)
        ((ofFamilies n).ofNerve.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := fun f ↦ by
    have key : ∀ (q : CategoryTheory.nerve (FamilyTuple n) ⟶ CategoryTheory.nerve SegalGamma)
        (e : (ofFamilies n).ofNerve ≫ (toGamma n).toNerve = q),
        HEq ((e ▸ Φ.toNerveSection.pullback (ofFamilies n).ofNerve :
          NerveSection q S.diagram).app (m := op ⦋1⦌) (ComposableArrows.mk₁ f))
          (Φ.toNerveSection.app (m := op ⦋1⦌)
            ((ofFamilies n).ofNerve.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
      rintro q rfl
      rfl
    exact key _ (FamilyTuple.ofNerve_toNerve n)
  obtain ⟨w, h₀, h₁, h₂⟩ := t.exists_triangle ψ φ
  have := hF ((FamilyTuple.toGamma n).obj T')
  have e := (isEquivalenceEdge_triangle_left w (by
    rw [h₂, eq_of_heq (ht ψ)]
    exact hψe)).2 (by
    rw [h₁, hψφ]
    exact t.isEquivalenceEdge_arrowValue_id T')
  exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (eq_of_heq ((heq_of_eq h₀).trans (ht φ))) e

end DiscsAndFamilies

end Canon
