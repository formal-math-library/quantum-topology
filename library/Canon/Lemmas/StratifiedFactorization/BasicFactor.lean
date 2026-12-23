/-
Morphisms of families of basics factor through disjoint unions.
-/
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.TruthValuesValuation
import Canon.Lemmas.StratifiedFactorization.FamilyVertices

/-!
# Morphisms of families of basics factor through disjoint unions

A basic is connected, so an embedding of a basic in a disjoint union lands in one summand.  Hence a
morphism from a family of basics to the target of an exhaustive morphism of families of singular
manifolds factors through it.  A coCartesian edge of families of manifolds is exhaustive up to an
invertible edge, and the factorisation exists for it as well, up to homotopy.

## Main results

* `BManifold.exists_comp_edgeHom_eq`: the factorisation through an exhaustive morphism.
* `BManifold.exists_triangle_of_isCoCartesianEdge`: that through a coCartesian edge.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology InfinityCat Set
open Topology.SnglrFam (HomSimplex IsExhaustive)
open InfinityCat.PropFam (Sends)

noncomputable section

namespace BManifold

variable {e : snglrTensorNerve _⦋1⦌}

/-- An embedding of a basic in a member of the target of an exhaustive morphism lands in one
member of the source. -/
theorem exists_factor_of_isBasic (he : IsExhaustive (edgeHom e)) {A : SnglrInfty}
    (hA : A.space.IsBasic) {c : Fin (e.obj ⟨⟨1⟩⟩).card}
    (f : (embeddingSpace A.space ((e.obj ⟨⟨1⟩⟩).mem c).space) _⦋0⦌) :
    ∃ (k : Fin (e.obj ⟨⟨0⟩⟩).card) (hk : HomSimplex.index (edgeHom e) k = some c)
      (w : (embeddingSpace A.space ((e.obj ⟨⟨0⟩⟩).mem k).space) _⦋0⦌),
      (embeddingSpace.comp _ _ _).app _ (w, HomSimplex.map (edgeHom e) k c hk) = f := by
  obtain ⟨i, w, hw⟩ := (isExhaustiveEdge_of_isExhaustive he c).exists_factor A hA (op ⦋0⦌) f
  refine ⟨i.down.1, i.down.2, w, Subtype.ext (funext fun z => ?_)⟩
  refine Eq.trans ?_ (congrFun (congrArg Subtype.val hw) z)
  refine Eq.trans ?_ (sComp_toTip_edgeCone i w z).symm
  exact congrArg (fun t => (HomSimplex.map (edgeHom e) i.down.1 c i.down.2).1 (t, w.1 z))
    (Subsingleton.elim (α := Fin 0 → ℝ) _ _)

/-- A morphism of a family of basics factors through an exhaustive morphism. -/
theorem exists_comp_edgeHom_eq (he : IsExhaustive (edgeHom e)) {Z : SnglrFam}
    (hZ : ∀ i, (Z.mem i).space.IsBasic) (m : Z ⟶ e.obj ⟨⟨1⟩⟩) :
    ∃ w : Z ⟶ e.obj ⟨⟨0⟩⟩, w ≫ edgeHom e = m ∧
      ∀ i k, HomSimplex.index w i = some k → HomSimplex.index (edgeHom e) k ≠ none := by
  have key (i : Fin Z.card) : ∃ (o : Option (Fin (e.obj ⟨⟨0⟩⟩).card))
      (f : ∀ k, o = some k → (embeddingSpace (Z.mem i).space ((e.obj ⟨⟨0⟩⟩).mem k).space) _⦋0⦌),
      (o.bind (HomSimplex.index (edgeHom e)) = HomSimplex.index m i ∧
        ∀ k, o = some k → HomSimplex.index (edgeHom e) k ≠ none) ∧
      ∀ k c (h : o = some k) (h' : HomSimplex.index (edgeHom e) k = some c)
        (h'' : HomSimplex.index m i = some c), (embeddingSpace.comp _ _ _).app _
          (f k h, HomSimplex.map (edgeHom e) k c h') = HomSimplex.map m i c h'' := by
    obtain hi | ⟨c, hi⟩ := (HomSimplex.index m i).eq_none_or_eq_some
    · exact ⟨none, fun k h => by simp at h, ⟨hi.symm, fun k h => by simp at h⟩,
        fun k c h => by simp at h⟩
    · obtain ⟨k, hk, w, hw⟩ := exists_factor_of_isBasic he (hZ i) (HomSimplex.map m i c hi)
      refine ⟨some k, fun k' h => Option.some_injective _ h ▸ w, ⟨hk.trans hi.symm, fun k' h => ?_⟩,
        fun k' c' h h' h'' => ?_⟩
      · obtain rfl := Option.some_injective _ h
        rw [hk]
        exact Option.some_ne_none _
      · obtain rfl := Option.some_injective _ h
        obtain rfl := Option.some_injective _ (hi.symm.trans h'')
        exact hw
  choose o f ho hf using key
  refine ⟨⟨⟨o, f⟩, fun i i' k h h' hne t => disjoint_left.2 ?_⟩, ?_, fun i k h => (ho i).2 k h⟩
  · rintro _ ⟨x, rfl⟩ ⟨x', hx⟩
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 ((ho i).2 k h)
    have hi : HomSimplex.index m i = some c :=
      (ho i).1.symm.trans ((congrArg (Option.bind · _) h).trans hc)
    have hi' : HomSimplex.index m i' = some c :=
      (ho i').1.symm.trans ((congrArg (Option.bind · _) h').trans hc)
    refine disjoint_left.1 (HomSimplex.disjoint m i i' c hi hi' hne t) ⟨x, rfl⟩ ⟨x', ?_⟩
    dsimp only
    rw [← hf i k c h hc hi, ← hf i' k c h' hc hi']
    exact congrArg (fun y => (HomSimplex.map (edgeHom e) k c hc).1 (t, y)) hx
  · refine HomSimplex.ext' (funext fun i => (ho i).1) fun i c h h' => ?_
    obtain ⟨k, hk, hkc⟩ := SnglrFam.exists_of_bind_eq (f := ⟨⟨o, f⟩, _⟩) (g := edgeHom e) h
    exact (SnglrFam.compMap_eq _ _ h hk hkc).trans (hf i k c hk hkc h')

/-- A morphism of a family of basics into the target of an exhaustive morphism factors through it,
with members that survive. -/
theorem exists_triangle_of_isExhaustive {u m : snglrTensorNerve _⦋1⦌}
    (hu : IsExhaustive (edgeHom u)) (h : snglrTensorNerve.δ 0 m = snglrTensorNerve.δ 0 u)
    (hb : ∀ i, ((m.obj ⟨⟨0⟩⟩).mem i).space.IsBasic) :
    ∃ ρ : snglrTensorNerve _⦋2⦌, snglrTensorNerve.δ 0 ρ = u ∧ snglrTensorNerve.δ 1 ρ = m ∧
      ∀ a k, Sends (snglrTensorNerve.proj.app _ ρ) 0 1 a k →
        ∃ c, Sends (snglrTensorNerve.proj.app _ ρ) 0 2 a c := by
  obtain ⟨X, Y, g, rfl⟩ : ∃ (X Y : SnglrFam) (g : X ⟶ Y), u =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ u⟩
  obtain ⟨Z, Y', g', rfl⟩ : ∃ (X Y : SnglrFam) (g : X ⟶ Y), m =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ m⟩
  obtain rfl : Y' = Y := congrArg (fun b : snglrTensorNerve _⦋0⦌ => b.obj ⟨⟨0⟩⟩) h
  obtain ⟨w, hw, hs⟩ := exists_comp_edgeHom_eq hu hb g'
  have hg := edgeHom_ofNerve g
  have hw' : w ≫ g = g' := hg ▸ hw
  refine ⟨(CoherentNerve.ofNerve SnglrFam).app (op ⦋2⦌) (ComposableArrows.mk₂ w g), ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) 0 _).symm.trans
      (congrArg _ (nerve.δ₀_mk₂_eq w g))
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) 1 _).symm.trans
      (congrArg _ ((nerve.δ₁_mk₂_eq w g).trans (congrArg _ hw')))
  · intro a k hak
    have hρ : snglrTensorNerve.proj.app _ ((CoherentNerve.ofNerve SnglrFam).app (op ⦋2⦌)
        (ComposableArrows.mk₂ w g)) = ComposableArrows.mk₂ w g ⋙ SnglrFam.indexFunctor :=
      CoherentNerve.toNerveApp_ofOrderFunctor SnglrFam.isConstantOnEdges_indexFunctor 2 _
    rw [hρ] at hak ⊢
    obtain ⟨ha, hk, _, hak⟩ := hak
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hs ⟨a, ha⟩ ⟨k, hk⟩ hak)
    refine ⟨c, Sends.of_eq (T := ComposableArrows.mk₂ w g ⋙ SnglrFam.indexFunctor) (i := 0) (j := 2)
      (a := ⟨a, ha⟩) (Fin.zero_le _) ?_⟩
    exact (congrArg (fun o => o.bind (HomSimplex.index g)) hak).trans (hg ▸ hc)

variable {B : CategoryOfBasics} [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (sHom X Y)]

/-- A coCartesian edge of families of manifolds is an exhaustive morphism of singular manifolds up
to an invertible edge. -/
theorem exists_exhaustive_triangle {e : (mfldTensor B ⊤) _⦋1⦌}
    (he : IsCoCartesianEdge (mfldTensor.proj B ⊤) e) :
    ∃ σ : snglrTensorNerve _⦋2⦌, snglrTensorNerve.δ 1 σ = (toFamilies B).app _ e ∧
      IsExhaustive (edgeHom (snglrTensorNerve.δ 2 σ)) ∧
      snglrTensorNerve.proj.app _ σ = NFin.σ 1 ((mfldTensor.proj B ⊤).app _ e) ∧
      IsInvertibleEdge (Edge.mk' (snglrTensorNerve.δ 0 σ)) := by
  let π := mfldTensor.proj B ⊤
  have := innerFibration_mfldTensor_proj B ⊤
  obtain ⟨u, hu₁, hup, hu⟩ := exists_exhaustive_lift ((mfldTensor B ⊤).δ 1 e) (π.app _ e)
    (SSet.δ_naturality_apply π 1 e).symm
  have hc := isCoCartesianEdge_of_isExhaustive u hu
  obtain ⟨σ, h₂, h₁, hσ⟩ := hc.exists_two_simplex e hu₁.symm (NFin.σ 1 (π.app _ u))
    (δ_comp_σ_succ_apply (i := 1) _) ((δ_comp_σ_self_apply (i := 1) _).trans hup)
  have hr : IsCoCartesianEdge π ((mfldTensor B ⊤).δ 0 σ) :=
    Straightening.isCoCartesianEdge_second (isCoCartesianFibration_mfldTensor B ⊤) σ
      (h₂.symm ▸ hc) (h₁.symm ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := NFin.δ 0 (π.app _ u))
    ((SSet.δ_naturality_apply π 0 σ).trans ((congrArg (NFin.δ 0) hσ).trans
      (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)))
  have h₂' : snglrTensorNerve.δ 2 ((toFamilies B).app _ σ) = (toFamilies B).app _ u :=
    (SSet.δ_naturality_apply (toFamilies B) 2 σ).symm.trans (congrArg _ h₂)
  refine ⟨(toFamilies B).app _ σ, (SSet.δ_naturality_apply (toFamilies B) 1 σ).symm.trans
    (congrArg _ h₁), h₂' ▸ hu, hσ.trans (congrArg (NFin.σ 1) hup), ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' ((mfldTensor B ⊤).δ 0 σ)).map (toFamilies B))
    (SSet.δ_naturality_apply (toFamilies B) 0 σ)
    (CoreKan.isInvertibleEdge_of_invStruct (I.map (toFamilies B)))

/-- A morphism of a family of basics into the target of a coCartesian edge factors through it, with
members that survive. -/
theorem exists_triangle_of_isCoCartesianEdge {e : (mfldTensor B ⊤) _⦋1⦌}
    (he : IsCoCartesianEdge (mfldTensor.proj B ⊤) e) {h : snglrTensorNerve _⦋1⦌}
    (h₀ : snglrTensorNerve.δ 0 h = snglrTensorNerve.δ 0 ((toFamilies B).app _ e))
    (hb : ∀ i, ((h.obj ⟨⟨0⟩⟩).mem i).space.IsBasic) :
    ∃ t : snglrTensorNerve _⦋2⦌, snglrTensorNerve.δ 0 t = (toFamilies B).app _ e ∧
      snglrTensorNerve.δ 1 t = h ∧ ∀ a k, Sends (snglrTensorNerve.proj.app _ t) 0 1 a k →
        ∃ c, Sends (snglrTensorNerve.proj.app _ t) 0 2 a c := by
  let O := snglrTensorNerve
  let q : O ⟶ NFin.{1} := snglrTensorNerve.proj
  have : Quasicategory O := inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hq : InnerFibration q := innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  obtain ⟨σ, h₁, hu, hσ, hr⟩ := exists_exhaustive_triangle he
  have hσ₂ : q.app _ (O.δ 2 σ) = (mfldTensor.proj B ⊤).app _ e :=
    (SSet.δ_naturality_apply q 2 σ).trans ((congrArg (NFin.δ 2) hσ).trans
      (δ_comp_σ_succ_apply (i := 1) _))
  have hσ₀ : O.δ 0 h = O.δ 0 (O.δ 0 σ) := h₀.trans ((congrArg (O.δ 0) h₁.symm).trans
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ))
  obtain ⟨τ, hτ₀, rfl, hτ⟩ := IsCartesianEdge.exists_two_simplex
    (isCartesianEdge_of_isInvertibleEdge hq _ hr) h hσ₀ (NFin.σ 1 (q.app _ h)) (by
      refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans ?_
      refine Eq.trans ?_ ((SSet.δ_naturality_apply q 0 σ).trans ((congrArg (NFin.δ 0) hσ).trans
        (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _))).symm
      exact congrArg (NFin.σ 0) ((SSet.δ_naturality_apply q 0 h).symm.trans
        ((congrArg (q.app _) h₀).trans (SSet.δ_naturality_apply q 0 _))))
    (δ_comp_σ_self_apply (i := (1 : Fin 2)) _)
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ := exists_triangle_of_isExhaustive (m := O.δ 2 τ) hu
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).trans ((congrArg (O.δ 1) hτ₀).trans
      (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm)) hb
  have hρq : NFin.δ 1 (q.app _ ρ) = q.app _ (O.δ 1 τ) := by
    rw [← SSet.δ_naturality_apply, hρ₁, SSet.δ_naturality_apply]
    exact (congrArg (NFin.δ 2) hτ).trans (δ_comp_σ_succ_apply (i := 1) _)
  obtain ⟨Z, hZ₀, hZ₁, hZ₃, hZ⟩ := exists_tetrahedron_over₂ q σ τ ρ hρ₁.symm hρ₀.symm hτ₀.symm
    (NFin.σ 2 (q.app _ ρ))
    ((δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := 1) (by decide) _).trans (by
      rw [← SSet.δ_naturality_apply, hρ₀, hσ₂]
      exact hσ.symm))
    ((δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := 1) le_rfl _).trans
      ((congrArg (NFin.σ 1) hρq).trans hτ.symm))
    (δ_comp_σ_succ_apply (i := (2 : Fin 3)) _)
  have hZ₂ : q.app _ (O.δ 2 Z) = q.app _ ρ :=
    (SSet.δ_naturality_apply q 2 Z).trans ((congrArg (NFin.δ 2) hZ).trans
      (δ_comp_σ_self_apply (i := (2 : Fin 3)) _))
  refine ⟨O.δ 2 Z, ?_, ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) Z).trans
      ((congrArg (O.δ 1) hZ₀).trans h₁)
  · exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl Z).trans (congrArg (O.δ 1) hZ₁)
  · rwa [show snglrTensorNerve.proj.app _ (O.δ 2 Z) = _ from hZ₂]

end BManifold

end
