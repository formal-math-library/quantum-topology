import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChartGluing
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitPieces
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitModel.Gluing
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLinkUnique
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Union
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine

/-!
# Cutting one edge of a graph clasper

A graph clasper whose edge is cut in the middle has two further constituents, linked leaves at
the ends of the two short edges. Surgery on it is the same as surgery on the clasper itself.

## Main definitions

* `Canon.GraphClasper.cutEdge`: the clasper with one edge cut.

## Main results

* `Canon.GraphClasper.exists_cutEdge_isSurgery_iff`: cutting an edge does not change surgery.
-/

noncomputable section

open Set Topology Module Function Filter
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace GraphClasper

variable (G : GraphClasper o) (e : Fin G.numEdges)

/-- The two short edges into which the edge `e` is cut. -/
def cutPiece (b : Bool) : Fin (G.numEdges + 1) := cond b (Fin.last _) e.castSucc

/-- The end of the cut clasper at which an end of the clasper is. -/
def cutEnd (i : Fin G.numEdges × Bool) : Fin (G.numEdges + 1) × Bool :=
  (if i.1 = e then G.cutPiece e i.2 else i.1.castSucc, i.2)

variable {G e}

theorem cutPiece_injective : Injective (G.cutPiece e) := by
  intro b c h
  cases b <;> cases c <;> simp_all [cutPiece, e.castSucc_ne_last, e.castSucc_ne_last.symm]

theorem cutPiece_ne_castSucc {f : Fin G.numEdges} (hf : f ≠ e) (b : Bool) :
    G.cutPiece e b ≠ f.castSucc := by
  cases b <;> simp [cutPiece, Ne.symm hf, (Fin.castSucc_ne_last f).symm]

theorem exists_eq_cutPiece_or_castSucc (g : Fin (G.numEdges + 1)) :
    (∃ b, g = G.cutPiece e b) ∨ ∃ f, f ≠ e ∧ g = f.castSucc := by
  induction g using Fin.lastCases with
  | last => exact .inl ⟨true, rfl⟩
  | cast f =>
    by_cases hf : f = e
    · exact .inl ⟨false, hf ▸ rfl⟩
    · exact .inr ⟨f, hf, rfl⟩

theorem cutEnd_self (b : Bool) : G.cutEnd e (e, b) = (G.cutPiece e b, b) := by simp [cutEnd]

theorem cutEnd_of_ne {i : Fin G.numEdges × Bool} (hi : i.1 ≠ e) :
    G.cutEnd e i = (i.1.castSucc, i.2) := by simp [cutEnd, hi]

theorem cutEnd_injective : Injective (G.cutEnd e) := by
  rintro ⟨f, b⟩ ⟨f', c⟩ h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  dsimp only at h1
  by_cases hf : f = e <;> by_cases hf' : f' = e <;> simp only [hf, hf', if_true, if_false] at h1
  · rw [hf, hf']
  · exact absurd h1 (cutPiece_ne_castSucc hf' _)
  · exact absurd h1.symm (cutPiece_ne_castSucc hf _)
  · rw [Fin.castSucc_inj.1 h1]

theorem cutEnd_ne_new (i : Fin G.numEdges × Bool) (b : Bool) :
    G.cutEnd e i ≠ (G.cutPiece e b, !b) := by
  rintro h
  obtain ⟨f, c⟩ := i
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  by_cases hf : f = e
  · simp only [hf, if_true] at h1
    have := cutPiece_injective h1
    simp at this
  · simp only [hf, if_false] at h1
    exact cutPiece_ne_castSucc hf _ h1.symm

variable (G e)

/-- The ends of the clasper and the two new ends are the ends of the cut clasper. -/
def cutEndEquiv : (Fin G.numEdges × Bool) ⊕ Bool ≃ Fin (G.numEdges + 1) × Bool :=
  Equiv.ofBijective (Sum.elim (G.cutEnd e) fun b => (G.cutPiece e b, !b)) <| by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; ring⟩
    exact cutEnd_injective.sumElim
      (fun b c h => cutPiece_injective (congrArg Prod.fst h))
      fun i b => cutEnd_ne_new i b

/-- The constituents of the cut clasper are those of the clasper and the two new leaves. -/
def cutConstituent : Fin G.numConstituents ⊕ Bool ≃ Fin (G.numConstituents + 2) :=
  ((Equiv.refl _).sumCongr finTwoEquiv.symm).trans finSumFinEquiv

/-- The kinds of the constituents of the cut clasper. -/
def cutKind : Fin (G.numConstituents + 2) → Constituent :=
  Sum.elim G.kind (fun _ => .leaf) ∘ G.cutConstituent.symm

theorem cutKind_apply (s : Fin G.numConstituents ⊕ Bool) :
    G.cutKind (G.cutConstituent s) = Sum.elim G.kind (fun _ => .leaf) s := by
  simp [cutKind]

/-- The ends of the constituents of the cut clasper. -/
def cutEnds : (Σ v, Fin (G.cutKind v).numEnds) ≃ Fin (G.numEdges + 1) × Bool :=
  (G.cutConstituent.symm.sigmaCongrLeft
      (β := fun s => Fin (Sum.elim G.kind (fun _ => Constituent.leaf) s).numEnds)).trans
    ((Equiv.sumSigmaDistrib fun s : Fin G.numConstituents ⊕ Bool =>
        Fin (Sum.elim G.kind (fun _ => Constituent.leaf) s).numEnds).trans
      ((G.endEquiv.sumCongr (Equiv.sigmaUnique Bool fun _ => Fin 1)).trans (G.cutEndEquiv e)))

theorem cutEnds_apply (s : Fin G.numConstituents ⊕ Bool)
    (x : Fin (G.cutKind (G.cutConstituent s)).numEnds) :
    G.cutEnds e ⟨G.cutConstituent s, x⟩ =
      (G.cutEndEquiv e) ((G.endEquiv.sumCongr (Equiv.sigmaUnique Bool fun _ => Fin 1))
        ((Equiv.sumSigmaDistrib fun s : Fin G.numConstituents ⊕ Bool =>
          Fin (Sum.elim G.kind (fun _ => Constituent.leaf) s).numEnds)
            ⟨s, Fin.cast (congrArg Constituent.numEnds (G.cutKind_apply s)) x⟩)) := by
  have h : G.cutConstituent.symm.sigmaCongrLeft
      (β := fun s => Fin (Sum.elim G.kind (fun _ => Constituent.leaf) s).numEnds)
        ⟨G.cutConstituent s, x⟩ =
      ⟨s, Fin.cast (congrArg Constituent.numEnds (G.cutKind_apply s)) x⟩ :=
    Sigma.ext (G.cutConstituent.symm_apply_apply s)
      ((Fin.heq_ext_iff (congrArg Constituent.numEnds (G.cutKind_apply s))).2 rfl)
  exact congrArg (((Equiv.sumSigmaDistrib fun s : Fin G.numConstituents ⊕ Bool =>
        Fin (Sum.elim G.kind (fun _ => Constituent.leaf) s).numEnds).trans
      ((G.endEquiv.sumCongr (Equiv.sigmaUnique Bool fun _ => Fin 1)).trans (G.cutEndEquiv e)))) h

theorem cutEnds_old (v : Fin G.numConstituents)
    (x : Fin (G.cutKind (G.cutConstituent (.inl v))).numEnds) :
    G.cutEnds e ⟨_, x⟩ =
      G.cutEnd e (G.endEquiv ⟨v, Fin.cast (congrArg Constituent.numEnds
        (G.cutKind_apply (.inl v))) x⟩) :=
  (G.cutEnds_apply e (.inl v) x).trans rfl

theorem cutEnds_new (b : Bool) (x : Fin (G.cutKind (G.cutConstituent (.inr b))).numEnds) :
    G.cutEnds e ⟨_, x⟩ = (G.cutPiece e b, !b) :=
  (G.cutEnds_apply e (.inr b) x).trans rfl

variable (K : Bool → V → V)

/-- The charts of the edges of the cut clasper. -/
def cutEdgeChart (g : Fin (G.numEdges + 1)) : V → M :=
  Fin.lastCases (G.edgeChart e ∘ K true)
    (fun f => if f = e then G.edgeChart e ∘ K false else G.edgeChart f) g

theorem cutEdgeChart_piece (b : Bool) :
    G.cutEdgeChart e K (G.cutPiece e b) = G.edgeChart e ∘ K b := by
  cases b <;> simp [cutEdgeChart, cutPiece]

theorem cutEdgeChart_of_ne {f : Fin G.numEdges} (hf : f ≠ e) :
    G.cutEdgeChart e K f.castSucc = G.edgeChart f := by
  simp [cutEdgeChart, hf]

variable {K} (hK : IsEdgeCut K)

/-- The clasper with the edge `e` cut: the edge becomes two short edges, each with a new leaf at
the cut, and the two leaves link. -/
def cutEdge : GraphClasper o where
  numConstituents := G.numConstituents + 2
  numEdges := G.numEdges + 1
  kind := G.cutKind
  endEquiv := G.cutEnds e
  constituentChart v := Sum.elim G.constituentChart
    (fun b => G.edgeChart e ∘ K b ∘ leafPlace b) (G.cutConstituent.symm v)
  edgeChart := G.cutEdgeChart e K
  constituentChart_isPositiveEmbeddingOn v := by
    obtain ⟨s, rfl⟩ := G.cutConstituent.surjective v
    rw [cutKind_apply, Equiv.symm_apply_apply]
    rcases s with v | b
    · exact G.constituentChart_isPositiveEmbeddingOn v
    · have hU := Constituent.isOpen_chartDomain Constituent.leaf
      exact ((isPositiveEmbeddingOn_leafPlace _ hU).comp_on hU isOpen_univ
        (fun _ _ => trivial) (hK.isPositiveEmbeddingOn _)).comp_on hU isOpen_univ
        (fun _ _ => trivial) (G.edgeChart_isPositiveEmbeddingOn _)
  edgeChart_isPositiveEmbeddingOn g := by
    obtain ⟨b, rfl⟩ | ⟨f, hf, rfl⟩ := exists_eq_cutPiece_or_castSucc (e := e) g
    · rw [cutEdgeChart_piece]
      exact (hK.isPositiveEmbeddingOn _).comp_on isOpen_univ isOpen_univ
        (fun _ _ => trivial) (G.edgeChart_isPositiveEmbeddingOn _)
    · rw [G.cutEdgeChart_of_ne e K hf]
      exact G.edgeChart_isPositiveEmbeddingOn _
  constituents_disjoint v w hvw := by
    obtain ⟨s, rfl⟩ := G.cutConstituent.surjective v
    obtain ⟨t, rfl⟩ := G.cutConstituent.surjective w
    have hst : s ≠ t := fun h => hvw (h ▸ rfl)
    simp only [cutKind_apply, Equiv.symm_apply_apply]
    have key : ∀ v b, Disjoint (G.constituentChart v '' (G.kind v).region)
        ((G.edgeChart e ∘ K b ∘ leafPlace b) '' Constituent.leaf.region) := by
      refine fun v b => disjoint_left.2 ?_
      rintro _ hx ⟨p, hp, rfl⟩
      obtain ⟨j, -, hr, -⟩ := mem_constituent_of_cut hK (i := (e, b))
        (.inr (mem_image_of_mem _ hp.1)) hx
      exact leafPlace_notMem_joint hp.1 hr
    rcases s with v | b <;> rcases t with w | c
    · exact G.constituents_disjoint fun h => hst (h ▸ rfl)
    · exact key v c
    · exact (key w b).symm
    · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
      simp only [Sum.elim_inr, image_comp]
      exact (disjoint_image_iff (edgeChart_injective e)).2
        ((hK.disjoint_not b).mono (image_mono subset_union_right) (image_mono subset_union_right))
  edges_disjoint g g' hg := by
    have key : ∀ f, f ≠ e → ∀ b, Disjoint (G.edgeChart f '' edgeRegion)
        ((G.edgeChart e ∘ K b) '' edgeRegion) := fun f hf b => by
      rw [image_comp]
      exact (G.edges_disjoint hf).mono_right (image_mono (by
        rintro _ ⟨r, hr, rfl⟩
        exact hK.mapsTo b (.inl hr)))
    obtain ⟨b, rfl⟩ | ⟨f, hf, rfl⟩ := exists_eq_cutPiece_or_castSucc (e := e) g <;>
      obtain ⟨c, rfl⟩ | ⟨f', hf', rfl⟩ := exists_eq_cutPiece_or_castSucc (e := e) g' <;>
      dsimp only
    · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
      rw [cutEdgeChart_piece, cutEdgeChart_piece, image_comp, image_comp]
      exact (disjoint_image_iff (edgeChart_injective e)).2
        ((hK.disjoint_not b).mono (image_mono subset_union_left) (image_mono subset_union_left))
    · rw [cutEdgeChart_piece, G.cutEdgeChart_of_ne e K hf']
      exact (key f' hf' b).symm
    · rw [cutEdgeChart_piece, G.cutEdgeChart_of_ne e K hf]
      exact key f hf c
    · rw [G.cutEdgeChart_of_ne e K hf, G.cutEdgeChart_of_ne e K hf']
      exact G.edges_disjoint fun h => hg (h ▸ rfl)
  joined := by
    rintro ⟨v, x⟩
    obtain ⟨s, rfl⟩ := G.cutConstituent.surjective v
    rcases s with v | b
    · set y : Fin (G.kind v).numEnds :=
        Fin.cast (congrArg Constituent.numEnds (G.cutKind_apply (.inl v))) x with hy
      obtain ⟨c, hc⟩ := G.joined ⟨v, y⟩
      refine ⟨c, fun p hp => ?_⟩
      simp only [cutEnds_old, Equiv.symm_apply_apply, Sum.elim_inl,
        turn_cast (G.cutKind_apply (.inl v))]
      refine (hc p hp).trans ?_
      rcases h : G.endEquiv ⟨v, y⟩ with ⟨f, d⟩
      by_cases hf : f = e
      · subst hf
        rw [cutEnd_self, cutEdgeChart_piece, comp_apply,
          hK.fix_joint _ (mem_image_of_mem _ (joinMap_mem_joint c hp))]
        rfl
      · rw [cutEnd_of_ne (show (f, d).1 ≠ e from hf), G.cutEdgeChart_of_ne e K hf]
    · refine ⟨false, fun p _ => ?_⟩
      simp only [cutEnds_new, Equiv.symm_apply_apply, Sum.elim_inr, cutEdgeChart_piece,
        turn_cast (G.cutKind_apply (.inr b))]
      rw [ClasperModels.turn_eq_self (by simp : Constituent.leaf ≠ .node)]
      rfl
  inter_subset v g := by
    obtain ⟨s, rfl⟩ := G.cutConstituent.surjective v
    rintro x ⟨hx, hxg⟩
    simp only [cutKind_apply, Equiv.symm_apply_apply] at hx
    rcases s with v | b <;>
      obtain ⟨c, rfl⟩ | ⟨f, hf, rfl⟩ := exists_eq_cutPiece_or_castSucc (e := e) g <;>
      simp only [Sum.elim_inl, Sum.elim_inr, cutEdgeChart_piece] at hx hxg
    · obtain ⟨r, hr, rfl⟩ := hxg
      obtain ⟨j, hj, -, hm⟩ := mem_constituent_of_cut hK (i := (e, c)) (.inl hr) hx
      refine mem_iUnion₂.2 ⟨Fin.cast (congrArg Constituent.numEnds
        (G.cutKind_apply (.inl v)).symm) j, ?_, ?_⟩
      · rw [cutEnds_old]
        show (G.cutEnd e (G.endEquiv ⟨v, j⟩)).1 = _
        rw [hj, cutEnd_self]
      · simp only [Equiv.symm_apply_apply, Sum.elim_inl, turn_cast (G.cutKind_apply (.inl v))]
        exact hm
    · rw [G.cutEdgeChart_of_ne e K hf] at hxg
      obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 (G.inter_subset v f ⟨hx, hxg⟩)
      refine mem_iUnion₂.2 ⟨Fin.cast (congrArg Constituent.numEnds
        (G.cutKind_apply (.inl v)).symm) j, ?_, ?_⟩
      · rw [cutEnds_old]
        show (G.cutEnd e (G.endEquiv ⟨v, j⟩)).1 = _
        rw [cutEnd_of_ne (hj.trans_ne hf), hj]
      · simp only [Equiv.symm_apply_apply, Sum.elim_inl, turn_cast (G.cutKind_apply (.inl v))]
        exact hm
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨r, hr, hrp⟩ := hxg
      simp only [comp_apply] at hrp
      have hrp' := edgeChart_injective e hrp
      obtain rfl : b = c := by
        by_contra hbc
        obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
        exact disjoint_left.1 (hK.disjoint_not b)
          (mem_image_of_mem _ (.inr (mem_image_of_mem _ hp))) (hrp' ▸ mem_image_of_mem _ (.inl hr))
      refine mem_iUnion₂.2 ⟨Fin.cast (congrArg Constituent.numEnds
        (G.cutKind_apply (.inr b)).symm) (0 : Fin 1), ?_, ?_⟩
      · rw [cutEnds_new]
      · simp only [Equiv.symm_apply_apply, Sum.elim_inr, turn_cast (G.cutKind_apply (.inr b))]
        refine ⟨p, ⟨p, mem_joint_of_leafPlace hp.1 (hK.injective b hrp' ▸ hr), ?_⟩, rfl⟩
        exact ClasperModels.turn_eq_self (by simp : Constituent.leaf ≠ .node) _ p
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [G.cutEdgeChart_of_ne e K hf] at hxg
      exact absurd hxg (disjoint_left.1 (G.edges_disjoint (Ne.symm hf))
        (mem_image_of_mem _ (hK.mapsTo b (.inr (mem_image_of_mem _ hp.1)))))

/-- A new end is at a new leaf. -/
theorem attach_cutEdge_new (b : Bool) :
    (G.cutEdge e hK).attach (G.cutPiece e b, !b) =
      ⟨G.cutConstituent (.inr b), Fin.cast (congrArg Constituent.numEnds
        (G.cutKind_apply (.inr b)).symm) (0 : Fin 1)⟩ :=
  (G.cutEdge e hK).endEquiv.symm_apply_eq.2 (G.cutEnds_new e b _).symm

/-- An end of the clasper is at the same constituent in the cut clasper. -/
theorem attach_cutEdge_old (i : Fin G.numEdges × Bool) :
    (G.cutEdge e hK).attach (G.cutEnd e i) =
      ⟨G.cutConstituent (.inl (G.attach i).1), Fin.cast (congrArg Constituent.numEnds
        (G.cutKind_apply (.inl (G.attach i).1)).symm) (G.attach i).2⟩ := by
  refine (G.cutEdge e hK).endEquiv.symm_apply_eq.2 ?_
  refine ((G.cutEnds_old e (G.attach i).1 _).trans ?_).symm
  exact congrArg (G.cutEnd e) endEquiv_attach

/-- The component of the cut clasper at a new end. -/
theorem halfEdgeImage_cutEdge_new (b : Bool) (S : Set V) :
    (G.cutEdge e hK).halfEdgeImage (G.cutPiece e b, !b) S =
      G.edgeChart e '' (K b '' (leafPlace b '' S ∪ edgeTurn (!b) '' S)) := by
  show (fun x : Σ v, Fin ((G.cutEdge e hK).kind v).numEnds =>
      (G.cutEdge e hK).constituentChart x.1 '' (((G.cutEdge e hK).kind x.1).turn x.2 '' S))
        ((G.cutEdge e hK).attach (G.cutPiece e b, !b)) ∪ _ = _
  rw [attach_cutEdge_new]
  simp only [cutEdge, Equiv.symm_apply_apply, Sum.elim_inr, cutEdgeChart_piece, image_union,
    turn_cast (G.cutKind_apply (.inr b)), image_image,
    ClasperModels.turn_eq_self (by simp : Constituent.leaf ≠ .node), comp_apply]

/-- The component of the cut clasper at an old end. -/
theorem halfEdgeImage_cutEdge_old (i : Fin G.numEdges × Bool) (S : Set V) :
    (G.cutEdge e hK).halfEdgeImage (G.cutEnd e i) S =
      G.constituentChart (G.attach i).1 '' ((G.kind (G.attach i).1).turn (G.attach i).2 '' S) ∪
        (G.cutEdge e hK).edgeChart (G.cutEnd e i).1 '' (edgeTurn i.2 '' S) := by
  show (fun x : Σ v, Fin ((G.cutEdge e hK).kind v).numEnds =>
      (G.cutEdge e hK).constituentChart x.1 '' (((G.cutEdge e hK).kind x.1).turn x.2 '' S))
        ((G.cutEdge e hK).attach (G.cutEnd e i)) ∪ _ = _
  rw [attach_cutEdge_old]
  simp only [cutEdge, Equiv.symm_apply_apply, Sum.elim_inl,
    turn_cast (G.cutKind_apply (.inl (G.attach i).1))]
  rfl

/-- A graph clasper and the clasper with one of its edges cut have the same surgeries. -/
theorem exists_cutEdge_isSurgery_iff [T2Space M] :
    ∃ (K : Bool → V → V) (hK : IsEdgeCut K),
      ∀ {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
        (o' : ManifoldOrientation (𝓡 3) N),
        (G.cutEdge e hK).IsSurgery o' ↔ G.IsSurgery o' := by
  obtain ⟨K, τ, σ, φ, B, hK, hφ, hB, hBE, hBJ, hout, hτB, hτ, hlong⟩ := exists_edgeSplit
  refine ⟨K, hK, fun {N} _ _ _ _ o' => ?_⟩
  set g := G.edgeChart e
  have hgc : Continuous g :=
    continuousOn_univ.1 (G.edgeChart_isPositiveEmbeddingOn e).2.1.continuousOn
  obtain ⟨χ, hχ, hχg, hχout⟩ :=
    (G.edgeChart_isPositiveEmbeddingOn e).exists_gluing hφ hB hτB hout
  have hfixC : ∀ u, EqOn χ id (G.constituentChart u '' (G.kind u).region) := fun u y hy =>
    hχout y fun hm => by
      obtain ⟨r, hr, rfl⟩ := hm
      obtain ⟨-, b, -, hb, -⟩ := exists_joint_of_mem hy (hBE hr)
      exact disjoint_left.1 (hBJ b) hr hb
  have hfixE : ∀ f, f ≠ e → EqOn χ id (G.edgeChart f '' edgeRegion) := fun f hf y hy =>
    hχout y fun hm => disjoint_left.1 (G.edges_disjoint hf) hy (image_mono hBE hm)
  obtain ⟨ρ, hρ⟩ := (G.cutEdge e hK).exists_isSurgeryLink
  let short : Bool → Fin (G.numEdges + 1) × Bool := fun b => (G.cutPiece e b, !b)
  have hTc : ∀ b, coreCircle (g ∘ τ b) = coreCircle (ρ (short b)) := fun b => by
    rw [show coreCircle (g ∘ τ b) = g '' coreCircle (τ b) from
      range_comp g fun z : Circle => τ b (z, 0), (hτ b).1, (hρ.2 (short b)).2.1]
    exact (G.halfEdgeImage_cutEdge_new e hK b hairpin).symm
  obtain ⟨τs, σs, h₁, hτs, hτsc, hline⟩ := hχ.exists_thin
    (W := fun b => range (ρ (short b)))
    (fun b => (hρ.1.tube (short b)).isOpenEmbedding.isOpen_range)
    fun b => (hTc b).subset.trans (coreCircle_subset_range _)
  let F : Bool ⊕ (Fin G.numEdges × Bool) ≃ Fin (G.cutEdge e hK).numEdges × Bool :=
    (Equiv.sumComm _ _).trans (G.cutEndEquiv e)
  have hFl : ∀ b, F (.inl b) = short b := fun _ => rfl
  have hFr : ∀ i, F (.inr i) = G.cutEnd e i := fun _ => rfl
  let R : Bool ⊕ (Fin G.numEdges × Bool) → Circle × ℂ → M :=
    Sum.elim τs fun i => ρ (G.cutEnd e i)
  have hR : ∀ c, range (R c) ⊆ range (ρ (F c)) ∧ coreCircle (R c) = coreCircle (ρ (F c)) := by
    rintro (b | i)
    · exact ⟨(hτs b).trans inter_subset_left, (hτsc b).trans (hTc b)⟩
    · exact ⟨subset_rfl, rfl⟩
  have hlinkR : IsFramedLinkTubes o R := ⟨Sum.rec h₁.link.tube fun i => hρ.1.tube (G.cutEnd e i),
    fun c d hcd => (hρ.1.disjoint (F.injective.ne hcd)).mono (hR c).1 (hR d).1, inferInstance⟩
  have hρR : (G.cutEdge e hK).IsSurgeryLink (R ∘ F.symm) := by
    refine ⟨⟨fun x => hlinkR.tube _, fun x y hxy => hlinkR.disjoint (F.symm.injective.ne hxy),
      inferInstanceAs (Finite (Fin (G.numEdges + 1) × Bool))⟩, fun x => ?_⟩
    obtain ⟨c, rfl⟩ := F.surjective x
    simp only [comp_apply, Equiv.symm_apply_apply]
    refine ⟨(hR c).1.trans (hρ.2 _).1, (hR c).2.trans (hρ.2 _).2.1, ?_⟩
    rcases c with b | i
    · intro z t _
      obtain ⟨s, hs⟩ := hline b z t
      show τs b (z, (t : ℂ)) ∈ (G.cutEdge e hK).halfEdgeImage (short b) framingPlane
      rw [hs]
      exact (G.halfEdgeImage_cutEdge_new e hK b framingPlane).symm ▸
        mem_image_of_mem g ((hτ b).2 z s)
    · exact (hρ.2 (G.cutEnd e i)).2.2
  -- surgery on the cut clasper is surgery on the short components, then on the long ones
  have hcut : (G.cutEdge e hK).IsSurgery o' ↔ IsFramedSurgery o o' R := by
    refine ⟨fun ⟨τ', hτ', hs⟩ => ?_, fun h => ⟨_, hρR, h.reindex F.symm⟩⟩
    have := ((hτ'.isFramedSurgery_iff hρR).1 hs).reindex F
    rwa [Function.comp_assoc, F.symm_comp_self, Function.comp_id] at this
  have hsub : ∀ i, range (ρ (G.cutEnd e i)) ⊆ (⋃ b, coreCircle (τs b))ᶜ := fun i y hy hm => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hlinkR.disjoint (i := .inr i) (j := .inl b) Sum.inr_ne_inl) hy
      (coreCircle_subset_range _ hb)
  have hlk : IsFramedLinkTubes o fun i => χ ∘ ρ (G.cutEnd e i) :=
    ⟨fun i => (hρ.1.tube _).comp_of_subset (hsub i) h₁.injOn
        (fun _ hp => h₁.isLocalDiffeomorphAt hp) fun _ hp => h₁.preservesOrientationAt hp,
      fun i l hil => by
        simp only [range_comp]
        exact Disjoint.image (hρ.1.disjoint (cutEnd_injective.ne hil)) h₁.injOn (hsub i) (hsub l),
      inferInstance⟩
  have hmem : ∀ (i : Fin G.numEdges × Bool) (S : Set V), S ⊆ hairpin ∪ framingPlane →
      G.constituentChart (G.attach i).1 '' ((G.kind (G.attach i).1).turn (G.attach i).2 '' S) ⊆
        G.constituentChart (G.attach i).1 '' (G.kind (G.attach i).1).region := fun i S hS =>
    image_mono (by rintro _ ⟨p, hp, rfl⟩; exact G.turn_model_mem _ _ (.inl (hS hp)))
  have hcarried : ∀ i, coreCircle (χ ∘ ρ (G.cutEnd e i)) = G.halfEdgeImage i hairpin ∧
      ∀ z, ∀ᶠ t : ℝ in 𝓝 0,
        χ (ρ (G.cutEnd e i) (z, (t : ℂ))) ∈ G.halfEdgeImage i framingPlane := by
    intro i
    have himg : ∀ S : Set V, G.halfEdgeImage i S =
        G.constituentChart (G.attach i).1 '' ((G.kind (G.attach i).1).turn (G.attach i).2 '' S) ∪
          G.edgeChart i.1 '' (edgeTurn i.2 '' S) := fun S => rfl
    have hcore := ((hρ.2 (G.cutEnd e i)).2.1).trans (G.halfEdgeImage_cutEdge_old e hK i hairpin)
    have hplane : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, ρ (G.cutEnd e i) (z, (t : ℂ)) ∈ _ := fun z t ht =>
      (G.halfEdgeImage_cutEdge_old e hK i framingPlane).subset ((hρ.2 (G.cutEnd e i)).2.2 z t ht)
    have hCh := (hfixC _).mono (hmem i _ subset_union_left)
    have hCp := (hfixC _).mono (hmem i _ subset_union_right)
    rw [show coreCircle (χ ∘ ρ (G.cutEnd e i)) = χ '' coreCircle (ρ (G.cutEnd e i)) from
      range_comp χ fun z : Circle => ρ (G.cutEnd e i) (z, 0), hcore, image_union,
      hCh.image_eq, image_id, himg]
    obtain ⟨f, b⟩ := i
    by_cases hf : f = e
    · subst f
      obtain ⟨W, hWo, hWh, hWp⟩ := (hlong b).2
      have hedge : (G.cutEdge e hK).edgeChart (G.cutEnd e (e, b)).1 = g ∘ K b := by
        rw [cutEnd_self]; exact G.cutEdgeChart_piece e K b
      rw [hedge] at hplane ⊢
      refine ⟨?_, fun z => ?_⟩
      · congr 1
        conv_rhs => rw [← (hlong b).1]
        simp only [g, image_image, comp_apply, hχg]
      let g' : V → M := fun p => g (K b (edgeTurn b p))
      have hg' : Continuous g' := by
        obtain ⟨L, hL, -⟩ := exists_edgeTurn_linear b
        exact hgc.comp ((continuousOn_univ.1
          (hK.isPositiveEmbeddingOn b).2.1.continuousOn).comp (hL ▸ L.continuous))
      have hcomp : IsCompact (g' '' (framingPlane \ W)) :=
        (isCompact_framingPlane.diff hWo).image hg'
      have hx : ρ (G.cutEnd e (e, b)) (z, 0) ∉ g' '' (framingPlane \ W) := by
        rintro ⟨p, ⟨hp, hpW⟩, he⟩
        refine hpW (hWh (mem_hairpin_of_edgeChart (G := G.cutEdge e hK)
          (i := G.cutEnd e (e, b)) hp ?_))
        rw [hedge, ← (hρ.2 (G.cutEnd e (e, b))).2.1]
        exact ⟨z, he.symm⟩
      have ht : Tendsto (fun t : ℝ => ρ (G.cutEnd e (e, b)) (z, (t : ℂ))) (𝓝 0)
          (𝓝 (ρ (G.cutEnd e (e, b)) (z, 0))) := by
        simpa [Function.comp_def] using
          ((hρ.1.tube (G.cutEnd e (e, b))).isOpenEmbedding.continuous.comp
            (continuous_const.prodMk Complex.continuous_ofReal (f := fun _ : ℝ => z))).tendsto 0
      filter_upwards [ht.eventually (hcomp.isClosed.isOpen_compl.mem_nhds hx),
        Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t hC htI
      rcases hplane z t htI with hm | ⟨_, ⟨p, hp, rfl⟩, he⟩
      · refine .inl ?_
        rw [hCp hm]
        exact hm
      · refine .inr ?_
        rw [← he, comp_apply, hχg]
        exact mem_image_of_mem _ (hWp p ⟨by_contra fun hn => hC ⟨p, ⟨hp, hn⟩, he⟩, hp⟩)
    · have hedge : (G.cutEdge e hK).edgeChart (G.cutEnd e (f, b)).1 = G.edgeChart f := by
        rw [cutEnd_of_ne (show (f, b).1 ≠ e from hf)]; exact G.cutEdgeChart_of_ne e K hf
      rw [hedge] at hplane ⊢
      have hE : ∀ {S : Set V}, S ⊆ hairpin ∪ framingPlane →
          EqOn χ id (G.edgeChart f '' (edgeTurn b '' S)) := fun hS =>
        (hfixE f hf).mono (image_mono (by
          rintro _ ⟨p, hp, rfl⟩; exact edgeTurn_model_mem _ (hS hp)))
      refine ⟨by rw [(hE subset_union_left).image_eq, image_id], fun z => ?_⟩
      filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      have hm := hplane z t ht
      rw [(EqOn.union hCp (hE subset_union_right)) hm]
      exact hm
  obtain ⟨τG, hτG⟩ := G.exists_isSurgeryLink
  have hplanes := hτG.isFramedSurgery_iff_of_plane (o' := o') hlk (fun i => (hcarried i).1)
    fun i => (hcarried i).2
  refine hcut.trans ⟨fun ⟨σ₂, ψ₂, h₂⟩ => ?_, fun ⟨τ', hτ', hs⟩ => ?_⟩
  · obtain ⟨θ, hθ⟩ := h₁.sublink h₂
    exact ⟨τG, hτG, hplanes.2 ⟨_, θ, hθ⟩⟩
  · obtain ⟨σ₂, θ, hθ⟩ := hplanes.1 ((hτ'.isFramedSurgery_iff hτG).1 hs)
    exact ⟨_, _, h₁.combine hlinkR hθ⟩

end GraphClasper

end Canon
