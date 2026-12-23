import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Monoidal.Basic

/-!
# Disjoint unions go to tensor products

A map of tuples over an identity of simplices which keeps every index and covers its targets
unites disjoint members, so composition with it is bijective on the discs in them. So a section
over discs and families with colimit cocones on the discs over every tuple sends it to an
equivalence: the value at the union is the tensor product of those at the members.

## Main results

* `Canon.DiscsAndFamilies.bijective_postcompMap_of_covers`
* `Canon.DiscsAndFamilies.invertsTupleMap_of_covers`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Set

universe u

namespace Canon.DiscsAndFamilies

open coherentNerve RelativeExtension
open Bordism.PieceValues (Covers InvertsTupleMap)

variable {n : ℕ} {T T' : FamilyTuple n}

/-- Over an identity of simplices, composition with a map of tuples which keeps every index and
covers its targets is bijective on discs in them. -/
theorem bijective_postcompMap_of_covers (φ : T ⟶ T') (h : T.simplex = T'.simplex)
    (hφ : φ.simplexMap = eqToHom h) (hne : ∀ i, φ.map.toFun i ≠ none) (hcov : Covers φ)
    (X : SegalGamma) (L : SimplexCategoryᵒᵖ) :
    Function.Bijective ((postcompMap φ X).app L) := by
  obtain ⟨a, I, mem, tr⟩ := T
  obtain ⟨a', I', mem', tr'⟩ := T'
  obtain rfl : a = a' := h
  obtain ⟨s, f, hop, hdis⟩ := φ
  obtain rfl : s = 𝟙 a := hφ
  have hbase : ∀ g : C(TopologicalSimplex L.unop.len, TopologicalSimplex a.len),
      (TopologicalSimplex.map (𝟙 a)).comp g = g := fun g ↦ by
    rw [TopologicalSimplex.map_id]; rfl
  refine ⟨fun x y e ↦ ?_, fun y ↦ ?_⟩
  · cases x with | embedding d =>
    cases y with | embedding d' =>
    have e' := DiscsAndFamiliesHom.embedding.inj e
    have hm : d.map ≫ f = d'.map ≫ f := congrArg DiscsInMembers.map e'
    have hb : d.base = d'.base :=
      (hbase _).symm.trans ((congrArg DiscsInMembers.base e').trans (hbase _))
    have hne' : ∀ {Z : SegalGamma} {g : Z ⟶ I} {i : Fin Z.card},
        (g ≫ f).toFun i ≠ none ↔ g.toFun i ≠ none := fun {Z g i} ↦
      ⟨fun h e ↦ h (show (g.toFun i).bind f.toFun = none by rw [e]; rfl), fun h ↦ by
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
        show (g.toFun i).bind f.toFun ≠ none
        rw [hj]
        exact hne j⟩
    have key : ∀ i, ((d.map ≫ f).toFun i ≠ none) → ∀ h₁ h₂, d.disc i h₁ = d'.disc i h₂ := by
      intro i hi h₁ h₂
      have : ∀ {D D' : DiscsInMembers mem' X L.unop.len}, D = D' → ∀ g₁ g₂,
          D.disc i g₁ = D'.disc i g₂ := by
        rintro D _ rfl _ _
        rfl
      exact this e' hi ((congrArg (fun g ↦ g.toFun i) hm).symm.trans_ne hi)
    refine congrArg DiscsAndFamiliesHom.embedding
      (DiscsInMembers.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) hb
        fun i h₁ h₂ ↦ key i (hne'.2 h₁) h₁ h₂)
    have hmi : (d.map.toFun i).bind f.toFun = (d'.map.toFun i).bind f.toFun :=
      congrArg (fun g ↦ g.toFun i) hm
    rcases hdi : d.map.toFun i with - | p <;> rcases hdi' : d'.map.toFun i with - | q
    · rfl
    · rw [hdi, hdi'] at hmi
      exact absurd hmi.symm (hne q)
    · rw [hdi, hdi'] at hmi
      exact absurd hmi (hne p)
    · rw [hdi, hdi'] at hmi
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hne p)
      by_contra hpq
      have hpq' : p ≠ q := fun e ↦ hpq (congrArg some e)
      have hi : d.map.toFun i ≠ none := by rw [hdi]; exact Option.some_ne_none p
      have hi' : d'.map.toFun i ≠ none := by rw [hdi']; exact Option.some_ne_none q
      let x : Disc n := ⟨0, Metric.mem_ball_self one_pos⟩
      let s := stdSimplex.vertex (S := ℝ) (X := Fin (L.unop.len + 1)) 0
      refine Set.disjoint_left.1 (hdis p q j hpq' hj (hmi.symm.trans hj))
        ((d.inside i hi p hdi).mem x s) ?_
      rw [key i (hne'.2 hi) hi hi', hb]
      exact (d'.inside i hi' q hdi').mem x s
  · cases y with | embedding d =>
    classical
    have hex : ∀ i (hi : d.map.toFun i ≠ none), ∃ p, f.toFun p = (d.map.toFun i) ∧
        (d.disc i hi).LiesIn (mem p) d.base := by
      intro i hi
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hi
      let e := (Fintype.equivFin {p // f.toFun p = some j}).symm
      let Tj : FamilyTuple n :=
        ⟨a, SegalGamma.mk _, fun z ↦ mem (e z).1, fun z ↦ tr (e z).1⟩
      have hU : Tj.IsUnion (mem' j) :=
        { isOpenPart := fun z ↦ hop _ j (e z).2
          disjoint := fun z z' hz ↦ hdis _ _ j
            (fun h ↦ hz (e.injective (Subtype.ext h))) (e z).2 (e z').2
          exists_mem := fun p hp ↦ by
            obtain ⟨q, hq, r, hr, hpr⟩ := hcov j p hp
            refine ⟨e.symm ⟨q, hq⟩, ?_⟩
            show p ∈ (mem (e (e.symm ⟨q, hq⟩)).1).carrier
            rw [e.apply_symm_apply]
            have hrp : r = p := by
              refine Eq.trans ?_ hpr
              show r = (r.1, TopologicalSimplex.map (𝟙 a) r.2)
              rw [TopologicalSimplex.map_id]
              rfl
            exact hrp ▸ hr }
      obtain ⟨z, hz⟩ := hU.exists_liesIn (d.inside i hi j hj)
      exact ⟨(e z).1, (e z).2.trans hj.symm, hz⟩
    choose tgt htgt hin using hex
    let m : X ⟶ I := ⟨fun i ↦ if hi : d.map.toFun i ≠ none then some (tgt i hi) else none⟩
    have hm : ∀ i, m.toFun i ≠ none → d.map.toFun i ≠ none := fun i h e ↦
      h (dif_neg (not_not_intro e))
    have hmt : ∀ i (hi : d.map.toFun i ≠ none), m.toFun i = some (tgt i hi) := fun i hi ↦
      dif_pos hi
    let c : DiscsInMembers (Y := I) mem X L.unop.len :=
      { map := m
        base := d.base
        disc := fun i h ↦ d.disc i (hm i h)
        inside := fun i h p hp ↦ by
          obtain rfl := Option.some.inj ((hmt i (hm i h)).symm.trans hp)
          exact hin i (hm i h)
        disjoint := fun i i' h h' hii he ↦ by
          refine d.disjoint i i' (hm i h) (hm i' h') hii ?_
          rw [← htgt i (hm i h), ← htgt i' (hm i' h')]
          rw [hmt i (hm i h), hmt i' (hm i' h')] at he
          rw [Option.some.inj he] }
    refine ⟨.embedding c, congrArg DiscsAndFamiliesHom.embedding
      (DiscsInMembers.ext (SegalGamma.Hom.ext (funext fun i ↦ ?_)) (hbase _) fun _ _ _ ↦ rfl)⟩
    show (m.toFun i).bind f.toFun = d.map.toFun i
    by_cases hi : d.map.toFun i ≠ none
    · rw [hmt i hi]
      exact htgt i hi
    · rw [show m.toFun i = none from dif_neg hi]
      exact (not_not.1 hi).symm

variable {S : SymmetricMonoidalQuasicategory.{u + 1}}
  {Φ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {_} _ ↦ True}

/-- A section with colimit cocones on the discs over every tuple sends maps of tuples over
identities of simplices which keep every index and cover their targets to equivalences. -/
theorem invertsTupleMap_of_covers
    (hc : ∀ (T : FamilyTuple n) (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (tuplePoint T) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (toGamma n).toNerve) (P := IsDiscVertex) Φ (tuplePoint T) h)
        (vertexValue (upMap.{u + 1} (toGamma n).toNerve) Φ (tuplePoint T) h))
    (φ : T ⟶ T') (h : T.simplex = T'.simplex) (hφ : φ.simplexMap = eqToHom h)
    (hne : ∀ i, φ.map.toFun i ≠ none) (hcov : Covers φ) :
    InvertsTupleMap Φ.toNerveSection φ := by
  have hQ : ∀ {B : DiscsAndFamilies n}, IsDiscs B → ∀ L, Function.Bijective
      fun f : (B ⟶[SSet.{0}] point (tupleVertex T)).obj L ↦
        compAt f (constAt (tupleArrow φ) L) := by
    rintro (X | T₀) hB L
    · exact bijective_postcompMap_of_covers φ h hφ hne hcov X L
    · exact Bool.noConfusion hB
  have := S.isQuasicategory
  exact invertsTupleMap_of_slicePush hc φ fun c g ↦
    isColimitCylinder_slicePush IsDiscs (tupleArrow φ) hQ (hc T' c g)

end Canon.DiscsAndFamilies
