import Canon.Lemmas.InfinityCat.AlgebraPairing
import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.CartesianStructure
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InsertionDetection
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ObjectEdges

/-!
# Inserting words of small objects detects Cartesian edges

Let `D` be the tensor product of presheaves on small infinity-categories and one more presentable
infinity-category `L`.  An edge of objects that starts over `D` is Cartesian if it keeps Cartesian
edges over the functors `L ⟶ D` that tensor with words of small objects.

## Main results

* `Supplements.PrLModel.isCartesianEdge_of_wordInsertions`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat HigherCat
open SSet (Edge ι₀ δ_naturality_apply σ_naturality_apply)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

/-- **Factorisation through a coCartesian edge** over finite pointed sets. -/
theorem exists_factor {V : SSet.{1}} {q : V ⟶ NFin.{1}} (hq : SSet.InnerFibration q)
    {x y z : V _⦋0⦌}
    {a b c : FinPtd.{1}} {ψ : a ⟶ b} {β : b ⟶ c} {p : Edge x y} {f : Edge x z}
    (hp : q.app _ p.edge = (nerve.edgeMk ψ).edge ∧ IsCoCartesianEdge q p.edge)
    (hf : q.app _ f.edge = (nerve.edgeMk (ψ ≫ β)).edge) :
    ∃ g : Edge y z, Nonempty (Edge.CompStruct p g f) ∧ q.app _ g.edge = (nerve.edgeMk β).edge ∧
      (IsCoCartesianEdge q f.edge → IsCoCartesianEdge q g.edge) := by
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff ψ β (ψ ≫ β)).2 rfl
  obtain ⟨σ, h₂, h₁, h⟩ := hp.2.exists_two_simplex f.edge (f.src_eq.trans p.src_eq.symm) t.simplex
    (t.d₂.trans hp.1.symm) (t.d₁.trans hf.symm)
  refine ⟨Edge.mk (V.δ 0 σ) ((V.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm.trans
      ((congrArg _ h₂).trans p.tgt_eq)) ((V.δ_comp_δ_self_apply (i := 0) σ).trans
        ((congrArg _ h₁).trans f.tgt_eq)), ⟨Edge.CompStruct.mk σ h₂ rfl h₁⟩, ?_, fun hf' => ?_⟩
  · change q.app _ (V.δ 0 σ) = _
    rw [δ_naturality_apply, h]
    exact t.d₀
  · exact IsCoCartesianEdge.second_of_triangle hq σ (h₂.symm ▸ hp.2) (h₁.symm ▸ hf')

/-- The functor of a degenerate edge keeps objects. -/
theorem exists_isInvertibleEdge_functor_id {y : CatInfty.{1} _⦋0⦌} (c : (CatInfty.obj y).obj _⦋0⦌) :
    ∃ ε : Edge ((CatInfty.functor (Edge.id y)).hom.app _ c) c, IsInvertibleEdge ε := by
  have := (CatInfty.obj y).property
  obtain ⟨-, -, B, -, h₂⟩ := CatTransfer.isEquivalence_functor (isInvertibleEdge_id y)
  obtain ⟨u, hu⟩ := h₂.exists_edge c
  obtain ⟨v, hv⟩ := h₂.symm.exists_edge c
  obtain ⟨k, hk⟩ := (CatTransfer.areNaturallyEquivalent_functor_compStruct
    (Edge.CompStruct.idComp (Edge.id y))).symm.exists_edge (B.app _ c)
  obtain ⟨l, hl⟩ := exists_isInvertibleEdge_composite
    (hv.map (CatInfty.functor (Edge.id y)).hom) hk
  exact exists_isInvertibleEdge_composite hl hu

namespace PrLModel

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)

/-- Objects of a tensor product of small infinity-categories come from words of objects. -/
theorem exists_word_of_smallObject {k : ℕ} {a m : CatInftyTimes.{0} _⦋0⦌} {c : Edge a m}
    (hc : CatInftyTimes.proj.app _ c.edge = (NFin.fold k).edge ∧
      IsCoCartesianEdge CatInftyTimes.proj c.edge)
    {P : SSet.uliftFunctor.{2}.obj CatInftyTimes.{0} ⟶ CatInfty.{1}}
    (hP : P = CatInftyTimes.raise ≫ CatInftyTimes.product)
    (b : (CatInfty.obj (P.app _ ⟨m⟩)).obj _⦋0⦌) :
    ∃ (w : Edge (CoherentNerve.vertexOf CatFamily.empty : CatInftyTimes.{0} _⦋0⦌) a)
      (z : (CatInfty.obj (P.app _ ⟨CoherentNerve.vertexOf CatFamily.empty⟩)).obj _⦋0⦌),
      ∀ (w' : Edge (CoherentNerve.vertexOf CatFamily.empty) m), Nonempty (Edge.CompStruct w c w') →
        ∃ ε : Edge ((CatInfty.functor (w'.ulift.map P)).hom.app _ z) b, IsInvertibleEdge ε := by
  have hq (y : CatInfty.{1} _⦋0⦌) : SSet.Quasicategory (CatInfty.obj y).obj :=
    (CatInfty.obj y).property
  have hi : IsInvertibleEdge (c.ulift.map P) := by
    subst hP
    refine CatInftyTimes.isInvertibleEdge_product (α := FinPtd.fold k)
      (fun i h => Option.some_ne_none _ h) (c.ulift.map CatInftyTimes.raise) ?_
      (CatInftyTimes.isCoCartesianEdge_raise hc.2)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app CatInftyTimes.raise_comp_proj.{0}
      (op ⦋1⦌)) c.ulift.edge).trans ?_
    exact (congrArg (fun a => NFin.ofULift.app _ ⟨a⟩) hc.1).trans (PrLTensor.ofULift_fold k)
  obtain ⟨-, -, B, -, h₂⟩ := CatTransfer.isEquivalence_functor hi
  obtain ⟨u, hu⟩ := h₂.exists_edge b
  obtain ⟨w, z, ε, hε⟩ := exists_edge_of_smallObject hP (B.app _ b)
  refine ⟨w, z, fun w' ⟨s⟩ => ?_⟩
  obtain ⟨j, hj⟩ := (CatTransfer.areNaturallyEquivalent_functor_compStruct
    (s.ulift.map P)).exists_edge z
  obtain ⟨l, hl⟩ := exists_isInvertibleEdge_composite hj
    (hε.map (CatInfty.functor (c.ulift.map P)).hom)
  exact exists_isInvertibleEdge_composite hl hu

/-- **Inserting words of small objects detects Cartesian edges.** -/
theorem isCartesianEdge_of_wordInsertions {a : CatInftyTimes.{0} _⦋0⦌} {x : S.V _⦋0⦌}
    {L D : (underlying S.proj : SSet.{1}) _⦋0⦌} {n k : ℕ} {ρ : FinPtd.of.{1} n ⟶ FinPtd.of k}
    {j : Fin n} (hρ : ∀ i, ρ i = none ↔ i = j) {r : Edge x (F.functor.app _ a)} {l : Edge x L.1}
    {φ : Edge x D.1}
    (hr : S.proj.app _ r.edge = (nerve.edgeMk ρ).edge ∧ IsCoCartesianEdge S.proj r.edge)
    (hl : S.proj.app _ l.edge = (NFin.rho n j).edge ∧ IsCoCartesianEdge S.proj l.edge)
    (hφ : S.proj.app _ φ.edge = (NFin.fold n).edge ∧ IsCoCartesianEdge S.proj φ.edge)
    {i : Edge (CoherentNerve.vertexOf CatFamily.empty) a → Edge L D}
    (hi : ∀ w, ∃ (e : Edge L.1 x) (u : Edge L.1 (F.functor.app _ _))
      (v : Edge L.1 (F.functor.app _ a)), Nonempty (Edge.CompStruct e l (Edge.id _)) ∧
        Nonempty (Edge.CompStruct e r v) ∧ Nonempty (Edge.CompStruct u (w.map F.functor) v) ∧
          Nonempty (Edge.CompStruct e φ ((i w).map (underlying S.proj).ι)))
    {g : S.objects _⦋1⦌} (hg : S.objectsProj.app _ (S.objects.δ 1 g) = D)
    (h : ∀ w, ∃ t : S.objects _⦋2⦌, S.objects.δ 0 t = g ∧
      S.objectsProj.app _ (S.objects.δ 2 t) = (i w).edge ∧
      SSet.IsCartesianEdge S.objectsProj (S.objects.δ 2 t) ∧
        SSet.IsCartesianEdge S.objectsProj (S.objects.δ 1 t)) :
    SSet.IsCartesianEdge S.objectsProj g := by
  have hS := S.isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have : SSet.Quasicategory NFin.{1} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{1}))
  have : SSet.Quasicategory S.V := SSet.quasicategory_of_innerFibration S.proj
  have : SSet.Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (SSet.Quasicategory (SimplicialNerve CatFamily.{0}))
  -- the tensor product of the first letters
  have ha : CatInftyTimes.proj.app _ a = NFin.pt k :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj _) a).symm.trans
      ((r.map S.proj).tgt_eq.symm.trans ((congrArg (NFin.{1}.δ 0) hr.1).trans
        (nerve.edgeMk ρ).tgt_eq))
  obtain ⟨c, hc₁, hc, hcc⟩ := CatInftyTimes.isCoCartesianFibration_proj.2 a (NFin.fold k).edge
    ((NFin.fold k).src_eq.trans ha.symm)
  let m := CatInftyTimes.δ 0 c
  let C : Edge a m := Edge.mk c hc₁ rfl
  have hm : CatInftyTimes.proj.app _ m = NFin.pt 1 := (C.map CatInftyTimes.proj).tgt_eq.symm.trans
    ((congrArg (NFin.{1}.δ 0) hc).trans (NFin.fold k).tgt_eq)
  -- the pair of it and the last letter
  let ψ : FinPtd.of.{1} n ⟶ FinPtd.of 2 := fun i => some (if i = j then 1 else 0)
  have hx : S.proj.app _ x = NFin.pt n := (φ.map S.proj).src_eq.symm.trans
    ((congrArg (NFin.{1}.δ 1) hφ.1).trans (NFin.fold n).src_eq)
  obtain ⟨p, hp₁, hp, hpc⟩ := hS.2 x (nerve.edgeMk ψ).edge ((nerve.edgeMk ψ).src_eq.trans hx.symm)
  let x' := S.V.δ 0 p
  let p' : Edge x x' := Edge.mk p hp₁ rfl
  have e₀ : ψ ≫ FinPtd.rho 2 0 = ρ ≫ FinPtd.fold k := by
    funext i
    change (some (if i = j then (1 : Fin 2) else 0)).bind (FinPtd.rho 2 0) =
      (ρ i).bind (FinPtd.fold k)
    by_cases h : i = j
    · rw [(hρ i).2 h, if_pos h]
      rfl
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (mt (hρ i).1 h)
      rw [hb, if_neg h]
      rfl
  have e₁ : ψ ≫ FinPtd.rho 2 1 = FinPtd.rho n j := by
    funext i
    change (some (if i = j then (1 : Fin 2) else 0)).bind (FinPtd.rho 2 1) = if i = j then _ else _
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      rfl
  have e₂ : ψ ≫ FinPtd.fold 2 = FinPtd.fold n := rfl
  obtain ⟨rc, hrc⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk r.toTruncated ≫
    HomotopyCategory.homMk (C.map F.functor).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff r (C.map F.functor) rc).2 hrc.symm
  have hFC : S.proj.app _ (C.map F.functor).edge = (NFin.fold k).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj _) c).trans hc
  have hrcp : S.proj.app _ rc.edge = (nerve.edgeMk (ψ ≫ FinPtd.rho 2 0)).edge := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff ρ (FinPtd.fold k) (ψ ≫ FinPtd.rho 2 0)).2 e₀.symm
    exact nerve_edge_eq_of_compStruct (s.map S.proj) t hr.1 hFC
  have hrcc : IsCoCartesianEdge S.proj rc.edge := s.d₁ ▸
    IsCoCartesianEdge.long_of_triangle hS.1 s.simplex (s.d₂.symm ▸ hr.2)
      (s.d₀.symm ▸ F.isCoCartesianEdge _ hcc)
  obtain ⟨r₀, ⟨s₀⟩, hr₀, hr₀'⟩ := exists_factor hS.1 (p := p') ⟨hp, hpc⟩ hrcp
  obtain ⟨r₁, ⟨s₁⟩, hr₁, hr₁'⟩ := exists_factor hS.1 (p := p') ⟨hp, hpc⟩
    (hl.1.trans (congrArg (fun f => (nerve.edgeMk f).edge) e₁.symm))
  obtain ⟨G, ⟨s₂⟩, hG, hG'⟩ := exists_factor hS.1 (p := p') ⟨hp, hpc⟩
    (hφ.1.trans (congrArg (fun f => (nerve.edgeMk f).edge) e₂.symm))
  have c₀ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s₀⟩
  have c₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s₁⟩
  have c₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s₂⟩
  choose e u v h₁ h₂ h₃ h₄ using hi
  choose e' he' using fun w => TwoCells.exists_homMk_eq (HomotopyCategory.homMk (e w).toTruncated ≫
    HomotopyCategory.homMk p'.toTruncated)
  refine isCartesianEdge_of_insertions F hm ⟨hr₀, hr₀' hrcc⟩ ⟨hr₁, hr₁' hl.2⟩ ⟨hG, hG' hφ.2⟩
    (e := e') (fun b => ?_) (fun w z => ?_) (fun w => ?_) hg h
  · obtain ⟨w, z, hw⟩ := exists_word_of_smallObject (c := C) ⟨hc, hcc⟩
      (P := ι₀ ≫ F.yoneda ≫ CatInftyTimes.product) (by rw [← Category.assoc, F.ι₀_yoneda]) b
    obtain ⟨w', hw'⟩ := TwoCells.exists_homMk_eq (E := CatInftyTimes.{0})
      (HomotopyCategory.homMk (V := (SSet.truncation 2).obj CatInftyTimes.{0}) w.toTruncated ≫
        HomotopyCategory.homMk (V := (SSet.truncation 2).obj CatInftyTimes.{0}) C.toTruncated)
    obtain ⟨sw⟩ := (TwoCells.nonempty_compStruct_iff w C w').2 hw'.symm
    obtain ⟨ε, hε⟩ := hw w' ⟨sw⟩
    obtain ⟨v', hv'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (e' w).toTruncated ≫
      HomotopyCategory.homMk r₀.toTruncated)
    obtain ⟨t₁⟩ := (TwoCells.nonempty_compStruct_iff (e' w) r₀ v').2 hv'.symm
    have k₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 (h₂ w)
    have k₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 (h₃ w)
    have k₃ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨sw.map F.functor⟩
    obtain ⟨t₂⟩ := (TwoCells.nonempty_compStruct_iff (u w) (w'.map F.functor) v').2 (by
      rw [hv', he', Category.assoc, c₀, hrc, ← Category.assoc, k₁, ← k₂, Category.assoc]
      exact congrArg (_ ≫ ·) k₃.symm)
    exact ⟨w, fun z => exists_isInvertibleEdge_insertion F ε hε t₁ t₂ z⟩
  · obtain ⟨t₁⟩ := (TwoCells.nonempty_compStruct_iff (e' w) r₁ (Edge.id _)).2 (by
      rw [he', Category.assoc, c₁]
      exact (TwoCells.nonempty_compStruct_iff _ _ _).1 (h₁ w))
    have hq (y : CatInfty.{1} _⦋0⦌) : SSet.Quasicategory (CatInfty.obj y).obj :=
      (CatInfty.obj y).property
    obtain ⟨ε, hε⟩ := (CatTransfer.areNaturallyEquivalent_functor_compStruct
      (t₁.ulift.map S.categories)).symm.exists_edge z
    have e₃ : (Edge.id L.1).ulift.map S.categories = Edge.id _ :=
      Edge.ext (σ_naturality_apply S.categories 0 (ULift.up L.1))
    have hid : ∃ ε : Edge ((CatInfty.functor ((Edge.id L.1).ulift.map S.categories)).hom.app _ z) z,
        IsInvertibleEdge ε := by
      rw [e₃]
      exact exists_isInvertibleEdge_functor_id z
    obtain ⟨ε', hε'⟩ := hid
    exact exists_isInvertibleEdge_composite hε hε'
  · exact (TwoCells.nonempty_compStruct_iff _ _ _).2 (by
      rw [he', Category.assoc, c₂]
      exact (TwoCells.nonempty_compStruct_iff _ _ _).1 (h₄ w))

end PrLModel

end Supplements

end
