/-
Pairs of handlebodies that belong to no structure have no homology.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.HomologyFunctor
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatPairs
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.LimitMaps
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TotalReadings

/-!
# The structures of a pair of handlebodies

The generators of a diagram with the label of a pair of its handlebodies belong to `Spin^c`
structures with this pair. So the complex of a pair has homology only if the Floer homology of one
of its structures does not vanish. This is seen on a diagram that is admissible for all structures
at once, which exists over every side.

## Main results

* `RefinedNotions.exists_isAdmissible`: diagrams that are admissible for all structures.
* `RefinedNotions.isZero_homology`: pairs whose structures have no Floer homology.
* `RefinedNotions.exists_isDiagramPair_or_subsingleton_of_isAdmissible`: pairs with homology.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open StatementNotions
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions

variable {X : BasedThreeManifold} {f : Flavour} {s t : X.SpinClass}

/-- **Diagrams that are admissible for all structures** exist over every side. -/
theorem exists_isAdmissible (n : FloerVertex X f s) (hg : 0 < n.diagram.genus) :
    ∃ n' : FloerVertex X f s, n'.diagram.lowerBody = n.diagram.lowerBody ∧
      n'.diagram.IsAdmissible := by
  have ho := n.isOver_stage hg
  obtain ⟨B, hB, hBs, hBw⟩ := FurtherProofs.SideVertex.exists_stronglyAdmissible s
    (A := n.stage hg) (MOV.Stage.IsOver.isSide ho) (w := X.basepoint)
    (ho.basepoint_eq.trans (congrArg _ n.inclusion_basepoint))
  obtain ⟨n', hn', -⟩ := B.exists_vertex_over hB hBw f FloerTheory.GenericPaths.nonempty_genericPaths
  refine ⟨n', by rw [hn'.lowerBody_eq, hBs, ho.lowerBody_eq], ?_⟩
  have key := (Manifold3.isAdmissibleDiagram_image_iff B.placed.isEmbedding (S := univ)
    (b := range B.diagram.w) (α := B.diagram.lower) (β := B.diagram.upper)).2 hB.2.1
  have hc : ∀ {k k' : ℕ} {a : Fin k → Circle → X.carrier} {b : Fin k' → Circle → X.carrier},
      (range fun i => range (a i)) = (range fun i => range (b i)) →
        Manifold3.circleSet a = Manifold3.circleSet b := fun h => by
    rw [Manifold3.circleSet, Manifold3.circleSet, ← sUnion_range, h, sUnion_range]
  rw [image_univ, B.placed.range_eq, B.isOpen_side.frontier_eq, hn'.basepoint_eq] at key
  rw [AnalyticDiagram.IsAdmissible, Manifold3.IsAdmissibleDiagram, hc hn'.lower_eq, hc hn'.upper_eq,
    hn'.lowerBody_eq, hn'.upperBody_eq]
  exact key

/-- Such a diagram is admissible for each structure in the hat flavour. -/
theorem isAdmissibleFor_hat {D : AnalyticDiagram X.orientation} (h : D.IsAdmissible)
    (t : X.SpinClass) : D.IsAdmissibleFor .hat t :=
  ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ =>
    AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible h t⟩

/-- A structure with a diagram without generators has no Floer homology. -/
theorem subsingleton_floerLimit {n : FloerVertex X .hat s}
    (h : ¬(n.diagram.spinGenerators s).Nonempty) : Subsingleton (FloerLimit X .hat s) := by
  have : Subsingleton n.floerGroup := ModuleCat.subsingleton_of_isZero
    ((homologyFunctor (ZMod 2)).map_isZero (isZero_vertexComplex h))
  exact (bijective_floerLimit_of n).surjective.subsingleton

section Families

variable {F : BasedSurface} {E G : PointedDiagram} {m : Fin E.k} {m' : Fin G.k}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d : G.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {N : ℕ}
  {c : Fin N → CircleFamily G}

/-- **Admissible families** of circles are carried to another surface. -/
theorem exists_isAdmissibleFamily (h : AreFamilies G c) (hA : h.multi.IsAdmissible) (hG : G.k = 1)
    (hk : E.k = 1) (he : F.IsReadOn (E.w m) e) (hd : F.IsReadOn (G.w m') d) {V : Fin N → Body F}
    (hV : ∀ i, (V i).IsReadBy d (c i)) :
    ∃ c' : Fin N → CircleFamily E, IsAdmissibleFamily m (fun i => bodyCircles e m (V i)) c' id ∧
      ∀ i, (range fun k => range (d.trans e.symm ∘ c i k)) = range (range ∘ c' i) := by
  set Φ := d.trans e.symm
  have hde : ∀ x, e (Φ x) = d x := fun x => e.apply_symm_apply _
  have hΦ : IsOrientationPreservingOn Φ univ := hd.isOrientationPreservingOn he
  have hw : Φ (G.w m') = E.w m := e.injective ((hde _).trans
    (hd.map_point.trans he.map_point.symm))
  have hdE : E.d = G.d := by
    have h1 := E.isOfType.genus_unique (G.isOfType.of_homeomorph Φ.toHomeomorph)
    have h2 := E.d_add_one
    have h3 := G.d_add_one
    omega
  let c' : Fin N → CircleFamily E := fun i => imageCircles Φ hdE (c i)
  have hc₀ : ∀ i, IsDiagramFamily E (c' i) := fun i =>
    isDiagramFamily_imageCircles hdE hG hk hw (h.isDiagramFamily i)
  have hr : ∀ i, (range fun k => range (Φ ∘ c i k)) = range (range ∘ c' i) := fun i =>
    range_imageCircles hdE _
  have hc : AreFamilies E c' := areFamilies_of_range_eq h.multi
    (MOV.isOrientationPreservingOn_symm hΦ) hc₀ fun i => range_range_symm_comp Φ.toEquiv (hr i)
  refine ⟨c', ⟨hc, ?_, fun i => ?_⟩, hr⟩
  · exact (AreGuarded.of_carried (f := .minus) hdE hw (h.areGuarded_zero hG hA univ ∅)
      hr).isAdmissible hc (union_empty _)
  · obtain ⟨τ, hτ⟩ := exists_equiv_of_carried (h.isDiagramFamily i) (hc₀ i) (hr i)
    exact (Body.IsReadBy.of_carried hde (hV i) hτ).areEquivalentFamilies_bodyCircles hk he
      (hc₀ i).isSmoothEmbedding

end Families

section Pairs

variable {F : BasedSurface} {E : PointedDiagram} {m : Fin E.k}
  {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {n : FloerVertex X .hat s}
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {Q : BodyPair F}

/-- **The circles of an admissible diagram** are those of a vertex of each pair of its
handlebodies. -/
theorem exists_pairVertex (hk : E.k = 1) (he : F.IsReadOn (E.w m) e) (hn : n.diagram.IsAdmissible)
    (hd : F.IsReadOn n.diagram.basepoint d) (hl : Q.lower.IsReadBy d n.diagram.lower)
    (hu : Q.upper.IsReadBy d n.diagram.upper) :
    ∃ w : PairVertex e m .hat Q,
      IsDiagramMarking (withCircles w.isLower w.isUpper w.crosses) n.diagram (e.trans d.symm) ∧
      ∃ k : w.surface.Carrier ≃ₜ n.diagram.Surface,
        (MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm) ∧
          (∀ p, k (w.surface.map p) = e.trans d.symm p) ∧
            IntertwinesPaths k w.path.2.1 n.path := by
  have hg : 0 < n.diagram.genus + 1 - 1 := by
    obtain ⟨a, ha, -⟩ := hl
    exact ha.pos
  set G := AnalyticBridge.pointed n.diagram hg
  have h : AreFamilies G (twoFamilies G).curve :=
    areFamilies_curve (twoFamilies G) (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨c, hc, hr⟩ := exists_isAdmissibleFamily (m' := (0 : Fin 1)) h
    (isAdmissible_twoFamilies (AnalyticBridge.isAdmissible_pointed _ hg hn)) rfl hk he hd
    (V := ![Q.lower, Q.upper]) (Fin.forall_fin_two.2 ⟨hl, hu⟩)
  obtain ⟨a, b, rfl⟩ : ∃ a b, c = ![a, b] :=
    ⟨c 0, c 1, funext fun i => by fin_cases i <;> rfl⟩
  have hx := hc.choose.crosses 0 1 (by decide)
  have : Subsingleton (Fin E.k) := by
    rw [hk]
    infer_instance
  have D' : IsDiagramMarking (withCircles (hc.choose.isDiagramFamily 0)
      (hc.choose.isDiagramFamily 1) hx) n.diagram (e.trans d.symm) :=
    ⟨he.isOrientationPreservingOn hd, fun j => d.toEquiv.symm_apply_eq.2 (Subsingleton.elim m j ▸
        he.map_point.trans hd.map_point.symm),
      range_range_symm_comp (d.trans e.symm).toEquiv (hr 0),
      range_range_symm_comp (d.trans e.symm).toEquiv (hr 1)⟩
  exact ⟨⟨_, _, _, _, hx, hc.choose_spec.2 0, hc.choose_spec.2 1, isPairSetting_hat hk hc (i := 0)
      (j := 1) (by decide) rfl rfl, D'.surface, D'.vertexDatum _⟩, D', Homeomorph.refl _,
    ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl, D'.intertwinesPaths n.path⟩

/-- **Pairs of no structure.** When the Floer homology vanishes for each structure with the pair,
the complex of the pair has no homology. -/
theorem isZero_homology (hk : E.k = 1) (he : F.IsReadOn (E.w m) e) (hn : n.diagram.IsAdmissible)
    (hd : F.IsReadOn n.diagram.basepoint d) (hl : Q.lower.IsReadBy d n.diagram.lower)
    (hu : Q.upper.IsReadBy d n.diagram.upper)
    (h0 : ∀ t, IsDiagramPair t n.diagram d Q → Subsingleton (FloerLimit X .hat t))
    (w : PairVertex e m .hat Q) :
    Limits.IsZero ((homologyFunctor (ZMod 2)).obj w.complex) := by
  obtain ⟨w₁, hw, hJ⟩ := exists_pairVertex hk he hn hd hl hu
  let H := homologyFunctor (ZMod 2)
  suffices h : Limits.IsZero (H.obj w₁.complex) from h.of_iso (H.mapIso (vertexIso
    (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he) w w₁))
  have hadm := isAdmissibleFor_hat hn
  by_cases hne : Nonempty {y : (withCircles w₁.isLower w₁.isUpper w₁.crosses).Generator |
      y.1 ∈ pairTuples e m Q w₁.lower w₁.upper}
  swap
  · have : IsEmpty {y : (withCircles w₁.isLower w₁.isUpper w₁.crosses).Generator |
        y.1 ∈ pairTuples e m Q w₁.lower w₁.upper} := not_nonempty_iff.1 hne
    have : Subsingleton w₁.complex.carrier := inferInstanceAs (Subsingleton (_ →₀ ZMod 2))
    exact H.map_isZero ((Limits.IsZero.iff_id_eq_zero _).2
      (homMk_congr (C := w₁.complex) (C' := w₁.complex) (Subsingleton.elim _ _) .id .zero))
  obtain ⟨y, κ, hκ, hy⟩ := hne
  obtain ⟨g, hg⟩ := hw.exists_generatorEquiv
  have hx : Carries (e.trans d.symm) y.1 (g.symm y).1 := (hg _ _).2 (g.apply_symm_apply y).symm
  obtain ⟨t₀, ht₀, -⟩ := SpinClass.existsUnique_mem_spinGenerators n.diagram (g.symm y)
  have h₀ : IsDiagramPair t₀ n.diagram d Q := isDiagramPair_of_hasLabel hd hl hu hκ ht₀
    ((hasLabel_iff hk hw hx _).2 hy)
  let n₀ := withClass n (hadm t₀)
  have hw₀ : IsReadVertex n₀ (e.trans d.symm) w₁ := isReadVertex_of_marking (n := n₀) hk h₀ hw hJ
  obtain ⟨T, hT⟩ := exists_sum_projection (n := n₀) hadm
  let j : w₁.complex ⟶ totalComplex n₀ := VariableComplex.homMk (C := w₁.complex)
    (C' := totalComplex n₀) _ (isEquivariantChainMap_labelled hk h₀ hw₀).1
  let r : totalComplex n₀ ⟶ w₁.complex := totalPart hk h₀ hw₀
  have hj : j ≫ r = 𝟙 w₁.complex :=
    (VariableComplex.homMk_comp (C := w₁.complex) (C' := totalComplex n₀) (C'' := w₁.complex) _
      _).trans (homMk_congr (C := w₁.complex) (C' := w₁.complex)
        (partOn_comp_chainsOn (injective_labelled hw₀)) _ .id)
  let p (t) : totalComplex n₀ ⟶ vertexComplex (withClass n₀ (hadm t)) :=
    projection (withClass n₀ (hadm t))
  let i (t) : vertexComplex (withClass n₀ (hadm t)) ⟶ totalComplex n₀ :=
    inclusion (withClass n₀ (hadm t))
  have key : ∀ t ∈ T, H.map ((j ≫ p t) ≫ i t ≫ r) = 0 := fun t _ => by
    by_cases ht : IsDiagramPair t n.diagram d Q
    · have := h0 t ht
      have h1 : Subsingleton (withClass n₀ (hadm t)).floerGroup :=
        (bijective_floerLimit_of (withClass n₀ (hadm t))).injective.subsingleton
      have h2 : Limits.IsZero (H.obj (vertexComplex (withClass n₀ (hadm t)))) :=
        ModuleCat.isZero_of_iff_subsingleton.2 h1
      rw [H.map_comp, h2.eq_zero_of_src (H.map (i t ≫ r)), Limits.comp_zero]
    · have h1 : i t ≫ r = 0 := inclusion_comp_totalPart_eq_zero hk h₀ hw₀ (hadm t) ht
      rw [h1, Limits.comp_zero, Functor.map_zero]
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  have hT' : ∑ t ∈ T, p t ≫ i t = 𝟙 (totalComplex n₀) := hT
  have h1 : ∑ t ∈ T, (j ≫ p t) ≫ i t ≫ r = (j ≫ 𝟙 _) ≫ r := by
    simp only [← hT', Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [← H.map_id, ← hj, ← Category.comp_id j, ← h1, H.map_sum]
  exact Finset.sum_eq_zero key

/-- The same over a model surface. -/
theorem isZero_homology_pairModel (hn : n.diagram.IsAdmissible)
    (hd : F.IsReadOn n.diagram.basepoint d) (hl : Q.lower.IsReadBy d n.diagram.lower)
    (hu : Q.upper.IsReadBy d n.diagram.upper)
    (h0 : ∀ t, IsDiagramPair t n.diagram d Q → Subsingleton (FloerLimit X .hat t)) {g : ℕ}
    (c : Diffeo F (modelSurface g)) :
    Limits.IsZero ((homologyFunctor (ZMod 2)).obj ((pairModel .hat).obj (BodyPair.move c Q))) := by
  cases g with
  | zero => exact (isEmpty_bodyPair.false (BodyPair.move c Q)).elim
  | succ g =>
    refine isZero_homology (modelStage g).k_eq_one (modelStage g).isReadOn_chart hn (hd.trans c)
      (hl.map c) (hu.map c) (fun t ht => h0 t ?_) _
    have e : BodyPair.move c.symm (BodyPair.move c Q) = Q := bodyPairs.move_symm_eq rfl
    have e' : (d.trans c.toDiffeomorph).trans c.symm.toDiffeomorph = d :=
      Diffeomorph.ext fun x => c.toDiffeomorph.symm_apply_apply _
    exact e ▸ e' ▸ ht.map c.symm

/-- **Each pair with homology is that of a structure.** On a diagram that is admissible for all
structures, a pair of the two handlebodies is the pair of a structure whose diagrams have
generators, or its complex has no homology. -/
theorem exists_isDiagramPair_or_subsingleton_of_isAdmissible (hn : n.diagram.IsAdmissible)
    (hd : F.IsReadOn n.diagram.basepoint d) (hl : Q.lower.IsReadBy d n.diagram.lower)
    (hu : Q.upper.IsReadBy d n.diagram.upper) :
    (∃ t, (∀ k : FloerVertex X .hat t, (k.diagram.spinGenerators t).Nonempty) ∧
      IsDiagramPair t n.diagram d Q) ∨
    Subsingleton ((homologyFunctor (ZMod 2)).obj ((pairModel .hat).toBendTheory.obj Q)) := by
  refine or_iff_not_imp_left.2 fun h0 => ModuleCat.subsingleton_of_isZero
    (isZero_homology_pairModel hn hd hl hu (fun t ht => ?_) _)
  by_contra h1
  exact h0 ⟨t, fun l => by_contra fun hl => h1 (subsingleton_floerLimit hl), ht⟩

end Pairs

end RefinedNotions

end
