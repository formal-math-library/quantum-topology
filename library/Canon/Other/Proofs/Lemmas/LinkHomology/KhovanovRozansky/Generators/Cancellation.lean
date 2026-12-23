import Canon.Other.Proofs.Lemmas.Algebra.Homology.BoundedTotalAssociativity
import Canon.Other.Proofs.Lemmas.Knot.Tangle.AttachedBigon
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.AttachFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingUnit
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ShiftedCopies

/-!
# A crossing cancels the opposite one

Attaching a crossing and then the opposite one is, by associativity of gluing, gluing with their
bigon, which the second move turns into two straight strands, the unit of gluing. So attaching a
crossing is fully faithful on the homotopy category.

## Main results

* `nonempty_attachFunctor_comp_iso`: the two functors compose to the identity;
* `fullyFaithfulAttachFunctor`: attaching a crossing is fully faithful.
-/

noncomputable section

open CategoryTheory Limits MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization KhovanovRozansky.Gluing VirtualTangleDiagram ArcCode Marking

variable {m : ℕ} {e : Fin 2 ↪ Fin m} {n : ℕ}

section Associator

variable {ε ε' : Fin m → Bool} {δ δ' : Fin (2 + 2) → Bool} {γ : Fin (2 + 2) → Bool}
  (ha : IsAttached e ε δ ε') (ha' : IsAttached e ε' δ' ε)
  (hb : IsAttached outerEnds δ δ' γ) (hc : IsAttached e ε γ ε)

include ha ha' hb hc in
/-- Attaching two pieces in turn is attaching their composite. -/
lemma assocCompatible_attach :
    AssocCompatible (ha.data n) (ha'.data n) (hb.data n) (hc.data n) (Equiv.sumComm _ _) := by
  have hinner : ∀ c i, innerEnd (m := 2) c ≠ outerEnds i := by decide
  refine ⟨fun i => ?_, fun j => ?_, fun j => ?_⟩
  · show nested (attachLeft e) _ (attachLeft e i) = rename Sum.inr (attachLeft e i)
    by_cases h : ∃ c, i = e c
    · obtain ⟨c, rfl⟩ := h
      simp [attachLeft_end, nested]
    · rw [not_exists] at h
      simp [attachLeft_of_ne h, nested, subst]
  · show nested (attachLeft e) _ (attachRight e j) =
      nested (attachRight e) _ (attachLeft outerEnds j)
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end j
    · rw [show outerEnd c = outerEnds c from rfl, attachLeft_end]
      show nested (attachLeft e) _ (attachRight e (outerEnd c)) = _
      simp [attachRight, endCases_outerEnd, attachLeft_end, nested, subst]
    · rw [attachLeft_of_ne (hinner c)]
      simp [attachRight, endCases_innerEnd, nested, subst]
  · show rename _ (attachRight e j) = nested (attachRight e) _ (attachRight outerEnds j)
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end j
    · simp [attachRight, endCases_outerEnd, nested, subst, show outerEnds c = outerEnd c from rfl]
    · simp [attachRight, endCases_innerEnd, nested, subst]

/-- Associativity in the form for functors of the crossings acting on the codes. -/
def attachAssoc :
    bifunctorComp₁₂ (glueFunctor (hb.data n)).flip (glueFunctor (hc.data n)).flip ≅
      bifunctorComp₂₃ (glueFunctor (ha'.data n)).flip (glueFunctor (ha.data n)).flip :=
  let α := glueFunctorAssoc _ _ _ _ (assocCompatible_attach (n := n) ha ha' hb hc)
  NatIso.ofComponents
    (fun a => NatIso.ofComponents
      (fun b => NatIso.ofComponents (fun c => (((α.app c).app b).app a).symm)
        fun {X Y} f => congrArg (fun g => (g.app b).app a) (α.inv.naturality f))
      fun {X Y} g => by
        ext c
        exact congrArg (fun t => t.app a) ((α.inv.app c).naturality g))
    fun {X Y} k => by
      ext b c
      exact ((α.inv.app c).app b).naturality k

end Associator

section Straight

/-- The strand of an end. -/
def endStrand : Fin (2 + 2) → Fin 2 := endCases id id

/-- Gluing with the complex of two straight strands is the identity. -/
lemma nonempty_straightFunctor_iso {S : VirtualTangleDiagram (2 + 2)}
    [IsEmpty (Fin S.numCrossings)] (hf : S.numFreeCircles = 0)
    (hp : ∀ o, boundaryPartner S o = endCases (m := 2) innerEnd outerEnd o)
    {γ : Fin (2 + 2) → Bool} (hS : S.isInward = γ) {ε : Fin m → Bool}
    (hc : IsAttached e ε γ ε) :
    Nonempty ((glueFunctor (hc.data n)).flip.obj
      (((boundaryMarking S).homotopyCube n hS).X 0) ≅ 𝟭 _) := by
  set P := arcPairing S hS
  -- one row on each strand
  have hhead : ∀ k, P.head k = endCases (m := 2) innerEnd outerEnd (P.tail k) :=
    fun k => hp _
  let g : Fin (numArcs γ) → Fin 2 := fun k => endStrand (P.tail k)
  have hg : Function.Bijective g := by
    refine ⟨fun k k' hk => ?_, fun c => ?_⟩
    · have key : ∀ x y : Fin (2 + 2), endStrand x = endStrand y →
          x = y ∨ x = endCases (m := 2) innerEnd outerEnd y := by decide
      rcases key _ _ hk with h | h
      · have := P.bijective.1 (a₁ := .inr k) (a₂ := .inr k') h
        exact Sum.inr_injective this
      · exact absurd (P.bijective.1 (a₁ := .inr k) (a₂ := .inl k') (h.trans (hhead k').symm))
          Sum.inr_ne_inl
    · obtain ⟨k | k, hk⟩ := P.bijective.2 (outerEnd c)
      · refine ⟨k, ?_⟩
        have key : ∀ x c, endCases (m := 2) innerEnd outerEnd x = outerEnd c →
            endStrand x = c := by decide
        exact key _ _ ((hhead k).symm.trans hk)
      · refine ⟨k, ?_⟩
        have key : ∀ c : Fin 2, endStrand (outerEnd c) = c := by decide
        show endStrand (P.tail k) = c
        rw [show P.tail k = outerEnd c from hk, key]
  let σ := Equiv.ofBijective g hg
  let a : Fin 2 → MvPolynomial (Fin (2 + 2)) ℚ := fun c =>
    arcPolynomial n (X (P.head (σ.symm c))) (X (P.tail (σ.symm c)))
  let b : Fin 2 → MvPolynomial (Fin (2 + 2)) ℚ := fun c =>
    X (P.head (σ.symm c)) - X (P.tail (σ.symm c))
  have ha₂ : ∀ c, (C (a c) : MarkPolynomial Empty (Fin (2 + 2))) = P.first n (σ.symm c) :=
    fun c => map_arcPolynomial _ n _ _
  have hb₂ : ∀ c, (C (b c) : MarkPolynomial Empty (Fin (2 + 2))) = P.second (σ.symm c) :=
    fun c => map_sub _ _ _
  have hw : ∑ c, (C (a c) : MarkPolynomial Empty (Fin (2 + 2))) * C (b c) =
      C (boundaryPotential n γ) := by
    simp only [ha₂, hb₂]
    exact (σ.symm.sum_comp fun k => P.first n k * P.second k).trans (P.sum_first_mul_second n)
  have hb' : ∀ c, subst (attachRight e) (b c) = X c - C (X (e c)) ∨
      subst (attachRight e) (b c) = -(X c - C (X (e c))) := fun c => by
    have hc' : endStrand (P.tail (σ.symm c)) = c := σ.apply_symm_apply c
    simp only [b, hhead]
    generalize P.tail (σ.symm c) = x at hc'
    obtain ⟨d, rfl⟩ | ⟨d, rfl⟩ := exists_end x
    · obtain rfl : d = c := (endCases_outerEnd _ _ d).symm.trans hc'
      exact .inl (by simp [subst, attachRight, endCases_outerEnd, endCases_innerEnd])
    · obtain rfl : d = c := (endCases_innerEnd _ _ d).symm.trans hc'
      exact .inr (by simp [subst, attachRight, endCases_outerEnd, endCases_innerEnd])
  obtain ⟨u⟩ := nonempty_glueUnitIso (κ := Empty) (hc.data n) e attachLeft_end
    (fun i hi => attachLeft_of_ne fun c hc => hi ⟨c, hc.symm⟩) a b (fun _ => 1 - (n : ℤ))
    (fun _ => rfl) hw (fun c => ha₂ c ▸ P.hasTotalDegree_first n _)
    (fun c => hb₂ c ▸ P.hasTotalDegree_second n _) hb'
  -- the only chain object of the strands is that factorization
  let ν := boundaryMarking S
  have : IsEmpty ν.MarklessCircle := ⟨fun f => (finCongr hf f.1).elim0⟩
  let x₀ : ν.Summand n 0 := circleSummand S n isEmptyElim
  let : Unique (ν.Summand n 0) :=
    ⟨⟨x₀⟩, fun x => (eq_circleSummand S n x).trans
      (congrArg (circleSummand S n) (funext fun f => isEmptyElim f))⟩
  let K := koszulFactorization (fun c => C (a c)) (fun c => C (b c)) (fun _ => 1 - (n : ℤ)) 0 hw
    (fun c => ha₂ c ▸ P.hasTotalDegree_first n _)
    (fun c => hb₂ c ▸ P.hasTotalDegree_second n _)
  let i₁ : (P.factorization n).shift 0 0 ≅ K.shift 0 0 :=
    koszulRelabelIso (deg := fun _ => 1 - (n : ℤ)) (deg' := fun _ => 1 - (n : ℤ))
      (Equiv.refl Empty) σ
      (fun k => (ha₂ (σ k)).trans ((congrArg (P.first n) (σ.symm_apply_apply k)).trans
        (rename_id_apply (P.first n k)).symm))
      (fun k => (hb₂ (σ k)).trans ((congrArg P.second (σ.symm_apply_apply k)).trans
        (rename_id_apply (P.second k)).symm))
      (fun _ => rfl) rfl rfl
  have hshift : (P.factorization n).shift (S.numFreeCircles : ZMod 2)
      (ν.circleDegree n (default : ν.Summand n 0).2) = (P.factorization n).shift 0 0 :=
    congrArg₂ _ (by rw [hf, Nat.cast_zero])
      (by rw [Marking.circleDegree, Finset.univ_eq_empty, Finset.sum_empty])
  let i₂ : ν.chains n hS 0 ≅ K :=
    piUniqueIso (ν.summand n hS 0) ≪≫ summandIsoArcs S hS n default ≪≫ eqToIso hshift ≪≫
      i₁ ≪≫
      eqToIso (shift_zero K)
  exact ⟨((glueFunctor (hc.data n)).flip.mapIso
    ((CategoryTheory.Quotient.functor _).mapIso i₂)) ≪≫ u⟩

end Straight

/-- The identity functor on complexes up to homotopy. -/
def mapHomotopyCategoryIso {C : Type*} [Category C] [Preadditive C] {F : C ⥤ C} [F.Additive]
    (i : F ≅ 𝟭 C) (c : ComplexShape ℤ) :
    F.mapHomotopyCategory c ≅ 𝟭 (HomotopyCategory C c) :=
  NatIso.ofComponents
    (fun X => (HomotopyCategory.quotient C c).mapIso
      ((NatIso.mapHomologicalComplex i c ≪≫ Functor.mapHomologicalComplexIdIso C c).app X.as))
    fun {X Y} f => by
      obtain ⟨K⟩ := X
      obtain ⟨L⟩ := Y
      obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C c).map_surjective f
      exact ((HomotopyCategory.quotient C c).map_comp _ _).symm.trans
        ((congrArg _ ((NatIso.mapHomologicalComplex i c ≪≫
          Functor.mapHomologicalComplexIdIso C c).hom.naturality f)).trans
            ((HomotopyCategory.quotient C c).map_comp _ _))

variable {ε ε' : Fin m → Bool} {r : Fin 4} {p : Bool}

/-- Attaching a crossing and then the opposite one at the same ends is the identity. -/
theorem nonempty_attachFunctor_comp_iso (hn : 0 < n) {r' : Fin 4} {p' : Bool} (hr : r' = r.rev)
    (hp : p' = !p) (ha : IsAttached e ε (stripCrossing r p).isInward ε')
    (ha' : IsAttached e ε' (stripCrossing r' p').isInward ε) :
    Nonempty (attachFunctor ha n ⋙ attachFunctor ha' n ≅ 𝟭 _) := by
  subst hr hp
  set B := attachedBigon r p
  set S := straightPair r p
  have := isEmpty_crossing_straightPair r p
  have hb : IsAttached outerEnds (stripCrossing r p).isInward
      (stripCrossing r.rev (!p)).isInward B.isInward := isAttached_attachCrossing _ _ _ _ _
  have hne : ∀ c i, innerEnd (m := 2) c ≠ outerEnds i := by decide
  have hc : IsAttached e ε B.isInward ε :=
    ⟨fun c => (hb.rest _ (hne c)).trans (ha.inner c),
      fun c => (hb.outer c).symm.trans (ha'.outer c), fun _ _ => rfl⟩
  -- the bigon is glued from the two crossings
  obtain ⟨μB, G, hl, hr⟩ := exists_gluedMarking_attachCrossing (stripCrossing r p) outerEnds
    r.rev (!p) (isInward_outerEnds r p) (Marking.ofStripCrossing r p)
    (isEmpty_marklessCircle_ofStripCrossing r p)
  have e₁ : Nonempty (BoundedTotal.total (glueFunctor (hb.data n)).flip
      ((Marking.ofStripCrossing r.rev (!p)).homotopyCube n rfl)
      (GluedMarking.heights (stripCrossing r.rev (!p)))
      ((Marking.ofStripCrossing r p).homotopyCube n rfl) ≅ μB.homotopyCube n rfl) :=
    hb.data_eq n G hl hr rfl rfl rfl ▸ ⟨G.cubeIsoFlip n rfl rfl rfl⟩
  obtain ⟨e₁⟩ := e₁
  -- the second move makes it two straight strands
  obtain ⟨hS', H⟩ := IsShiftedComplex.of_moveEquiv (n := n) hn
    (moveEquiv_attachedBigon r p) B.isInward rfl
  obtain ⟨i⟩ := H μB (boundaryMarking S)
  have hpar : (B.numCrossings : ZMod 2) + S.numCrossings = 0 :=
    show ((2 : ℕ) : ZMod 2) + ((0 : ℕ) : ZMod 2) = 0 by decide
  let h₂ : HomotopyEquiv (μB.homotopyCube n rfl) ((boundaryMarking S).homotopyCube n hS') :=
    HomotopyCategory.homotopyEquivOfIso (((finiteCohomology n _).ι.mapHomotopyCategory _).mapIso
      (i ≪≫ MatrixFactorization.shiftComplexesCongr n _ _ hpar rfl _ ≪≫
        MatrixFactorization.shiftComplexesZero n _ _ _))
  -- supports
  let J' := GluedMarking.heights (stripCrossing r.rev (!p))
  let J := GluedMarking.heights (stripCrossing r p)
  let J₃ := (J' ×ˢ J).image (fun x : ℤ × ℤ => x.1 + x.2) ∪ GluedMarking.heights B
  have hJ₃ : ∀ a ∈ J', ∀ b ∈ J, a + b ∈ J₃ := fun a ha b hb =>
    Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩)
  have hA₀ : ∀ j ∉ ({0} : Finset ℤ),
      IsZero (((boundaryMarking S).homotopyCube n hS').X j) :=
    fun j hj => isZero_homotopyCube _ n hS' fun h => hj <| Finset.mem_singleton.2 <| by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.sum_eq_zero fun c _ => isEmptyElim c
  have hA₃ : ∀ j ∉ J₃, IsZero ((BoundedTotal.total (glueFunctor (hb.data n)).flip
      ((Marking.ofStripCrossing r.rev (!p)).homotopyCube n rfl) J'
      ((Marking.ofStripCrossing r p).homotopyCube n rfl)).X j) := fun j hj =>
    (isZero_homotopyCube μB n rfl fun h => hj (Finset.mem_union_right _ h)).of_iso
      ((HomologicalComplex.eval _ _ j).mapIso e₁)
  have hpart : ∀ o, boundaryPartner S o = endCases (m := 2) innerEnd outerEnd o := fun o => by
    rw [boundaryPartner, edge_straightPair]
    rfl
  have hunit := nonempty_straightFunctor_iso (e := e) (n := n) (numFreeCircles_straightPair r p)
    hpart hS' hc
  obtain ⟨u⟩ := hunit
  exact ⟨BoundedTotal.functorCompIso (attachAssoc ha ha' hb hc)
      (fun j hj => isZero_homotopyCube _ n rfl hj) hJ₃ ≪≫
    BoundedTotal.functorIso _ hA₃ hA₀ ((HomotopyEquiv.ofIso e₁).trans h₂) ≪≫
    BoundedTotal.functorSingletonIso _ _ ≪≫ mapHomotopyCategoryIso u _⟩

lemma IsAttached.opposite (ha : IsAttached e ε (stripCrossing r p).isInward ε') :
    IsAttached e ε' (stripCrossing r.rev (!p)).isInward ε := by
  have key : ∀ (r : Fin 4) p c, (stripCrossing r.rev (!p)).isInward (innerEnd c) =
      !(stripCrossing r p).isInward (outerEnd c) ∧
      (stripCrossing r.rev (!p)).isInward (outerEnd c) =
      !(stripCrossing r p).isInward (innerEnd c) := by decide
  exact ⟨fun c => by rw [(key r p c).1, ha.outer],
    fun c => by rw [(key r p c).2, ha.inner, Bool.not_not], fun i hi => (ha.rest i hi).symm⟩

/-- Attaching a crossing is fully faithful. -/
def fullyFaithfulAttachFunctor (hn : 0 < n)
    (ha : IsAttached e ε (stripCrossing r p).isInward ε') :
    (attachFunctor ha n).FullyFaithful :=
  (CategoryTheory.Equivalence.mk (attachFunctor ha n) (attachFunctor ha.opposite n)
    (nonempty_attachFunctor_comp_iso hn rfl rfl ha ha.opposite).some.symm
    (nonempty_attachFunctor_comp_iso hn (Fin.rev_rev r).symm (Bool.not_not p).symm
      ha.opposite ha).some).fullyFaithfulFunctor

end Canon.LinkHomology.KhovanovRozansky
