/-
The arcs of a surface in glued faces.
-/
import Canon.Lemmas.NormalSurface.Skeleton.Arrangement
import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique
import Canon.Lemmas.NormalSurface.Gluing.CellStructure
import Canon.Lemmas.Topology.TetrahedralGluing.Iso
import Mathlib.Topology.Separation.Connected

/-!
# Arcs in glued faces

A surface leaves the same arcs in two glued faces, so numbered layouts of its traces correspond.

## Main results

* `NormalSurface.IsCornerArc.exists_open_point`: a corner arc has a point inside the face.
* `TetrahedralGluing.HasPieceCoordinates.mem_glued_layout`: the arcs correspond with their numbers.
-/

open Set Equiv

namespace NormalSurface

variable {a b : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))}

/-- A corner arc is closed. -/
theorem IsCornerArc.isClosed (h : IsCornerArc a b A) : IsClosed A := by
  obtain ⟨F, hFc, hF0, -, -⟩ := h.exists_side
  have hA : A = faceSet a ∩ F ⁻¹' {0} :=
    Set.ext fun x => ⟨fun hx => ⟨h.subset_faceSet hx, (hF0 x (h.subset_faceSet hx)).2 hx⟩,
      fun hx => (hF0 x hx.1).1 hx.2⟩
  rw [hA]
  exact hFc.preimage_isClosed_of_isClosed
    (isClosed_eq ((continuous_apply a).comp continuous_subtype_val) continuous_const)
    isClosed_singleton

/-- A corner arc has a point inside its face. -/
theorem IsCornerArc.exists_open_point (h : IsCornerArc a b A) :
    ∃ w ∈ A, ∀ c, (w : Fin 4 → ℝ) c = 0 ↔ c = a := by
  by_contra! hno
  have hbd : ∀ w ∈ A, w ∈ faceBoundary a := fun w hw => by
    obtain ⟨c, hc⟩ := hno w hw
    rcases hc with ⟨h0, hne⟩ | ⟨h0, rfl⟩
    · exact ⟨h.subset_faceSet hw, c, hne, h0⟩
    · exact absurd (h.subset_faceSet hw) h0
  obtain ⟨c, d, hca, hcb, hda, hdb, hcd, hall⟩ := (by decide : ∀ a b : Fin 4, a ≠ b →
    ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧ ∀ e, e ≠ a → e ≠ b → e = c ∨ e = d) a b h.1.symm
  obtain ⟨u, hu, huu⟩ := h.existsUnique_end hca hcb
  obtain ⟨v, hv, hvu⟩ := h.existsUnique_end hda hdb
  have hfin : A.Finite := (toFinite {u, v}).subset fun w hw => by
    obtain ⟨e, hea, heb, hwe⟩ := h.exists_edge_of_mem hw (hbd w hw)
    rcases hall e hea heb with rfl | rfl
    exacts [Or.inl (huu w ⟨hw, hwe⟩), Or.inr (hvu w ⟨hw, hwe⟩)]
  have huv : u = v :=
    Set.not_nontrivial_iff.1 (fun hnt => h.isPreconnected.infinite_of_nontrivial hnt hfin) hu.1 hv.1
  obtain ⟨F, -, hF0, hFb, -⟩ := h.exists_side
  have hu' : u = cornerPoint b := (eq_cornerPoint_iff b u).2 fun i hi => by
    rcases eq_or_ne i c with rfl | hic
    · exact huv ▸ hv.2 i hi hcd
    · exact hu.2 i hi hic
  exact hFb.ne ((hF0 _ (cornerPoint_mem_faceSet h.1)).2 (hu' ▸ hu.1))

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} {g : TetrahedralGluing τ}

/-- **Layouts of the traces of a surface on glued faces correspond.** -/
theorem HasPieceCoordinates.mem_glued_layout {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) {t : τ} {a : Fin 4}
    {L L' : Fin 4 → ℕ → Set (stdSimplex ℝ (Fin 4))}
    (hL : IsArcLayout a (fun b => arcSum x (t, a) b) L)
    (hLU : layoutUnion (fun b => arcSum x (t, a) b) L = g.tetrahedronPart t S ∩ faceSet a)
    (hL' : IsArcLayout (g.partner (t, a)).2 (fun b => arcSum x (g.partner (t, a)) b) L')
    (hLU' : layoutUnion (fun b => arcSum x (g.partner (t, a)) b) L' =
      g.tetrahedronPart (g.partner (t, a)).1 S ∩ faceSet (g.partner (t, a)).2)
    {b : Fin 4} {i : ℕ} (hi : i < arcSum x (t, a) b) {w : stdSimplex ℝ (Fin 4)} (hw : w ∈ L b i) :
    relabelPoint (g.vertexMap (t, a))⁻¹ w ∈ L' (g.vertexMap (t, a) b) i := by
  set σ := g.vertexMap (t, a) with hσdef
  set R := relabelPoint σ⁻¹ with hRdef
  have hσ : σ a = (g.partner (t, a)).2 := g.vertexMap_self (t, a)
  have hR : ∀ y c, (R y : Fin 4 → ℝ) (σ c) = (y : Fin 4 → ℝ) c := fun y c => by simp [hRdef]
  have hn : ∀ c, arcSum x (g.partner (t, a)) (σ c) = arcSum x (t, a) c := fun c =>
    (g.arcSum_eq_of_hasPieceCoordinates h (t, a) c).symm
  have hmem : ∀ y ∈ faceSet a, (R y ∈ g.tetrahedronPart (g.partner (t, a)).1 S ↔
      y ∈ g.tetrahedronPart t S) := fun y hy => by
    have hq : g.Glued ⟨t, y⟩ ⟨(g.partner (t, a)).1, R y⟩ := ⟨a, hy, rfl, hR y⟩
    exact iff_of_eq (congrArg (· ∈ S) (Quot.sound hq).symm)
  have hface : ∀ y, R y ∈ faceSet (g.partner (t, a)).2 ↔ y ∈ faceSet a := fun y => by
    show (R y : Fin 4 → ℝ) _ = 0 ↔ _
    rw [← hσ, hR]
    rfl
  have hedge : ∀ y c d, R y ∈ edgeOf (σ c) (σ d) ↔ y ∈ edgeOf c d := fun y c d => by
    refine ⟨fun hy j hjc hjd => hR y j ▸ hy (σ j) (σ.injective.ne hjc) (σ.injective.ne hjd),
      fun hy j hjc hjd => ?_⟩
    obtain ⟨j, rfl⟩ := σ.surjective j
    rw [hR]
    exact hy j (fun e => hjc (e ▸ rfl)) fun e => hjd (e ▸ rfl)
  have hsurj : ∀ z, ∃ y, R y = z := fun z => ⟨relabelPoint σ z, by
    ext c
    simp [hRdef]⟩
  have hinj : Function.Injective R := fun y z e => Subtype.ext (funext fun c => by
    exact (hR y c).symm.trans (e ▸ hR z c))
  have hba := (hL.isCornerArc b i hi).1
  obtain ⟨c, hca, hcb⟩ := (by decide : ∀ a b : Fin 4, ∃ c, c ≠ a ∧ c ≠ b) a b
  obtain ⟨u, hu, -⟩ := (hL.isCornerArc b i hi).existsUnique_end hca hcb
  have huU : u ∈ g.tetrahedronPart t S ∩ faceSet a :=
    hLU.subset (mem_layoutUnion.2 ⟨b, i, hi, hu.1⟩)
  have hσba : σ b ≠ (g.partner (t, a)).2 := hσ ▸ σ.injective.ne hba
  have hσca : σ c ≠ (g.partner (t, a)).2 := hσ ▸ σ.injective.ne hca
  have hRu : R u ∈ L' (σ b) i := by
    obtain ⟨e, j, hj, hej⟩ := mem_layoutUnion.1
      (hLU'.superset ⟨(hmem u huU.2).2 huU.1, (hface u).2 huU.2⟩)
    have hue : R u ∈ edgeOf (σ b) (σ c) := (hedge u b c).2 hu.2
    have hUe : ∀ y, R y ∈ layoutUnion (fun b => arcSum x (g.partner (t, a)) b) L' ∩
        edgeOf (σ b) (σ c) ↔ y ∈ layoutUnion (fun b => arcSum x (t, a) b) L ∩ edgeOf b c :=
      fun y => by
        rw [hLU, hLU']
        simp only [mem_inter_iff, hface, hedge]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(hmem y h2).1 h1, h2⟩, h3⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(hmem y h2).2 h1, h2⟩, h3⟩⟩
    have hcount : {y ∈ layoutUnion (fun b => arcSum x (g.partner (t, a)) b) L' ∩
        edgeOf (σ b) (σ c) | (y : Fin 4 → ℝ) (σ c) < (R u : Fin 4 → ℝ) (σ c)}.ncard = i := by
      refine Eq.trans ?_ (hL.ncard_nearer hcb hca hi hu)
      refine Eq.trans (congrArg ncard ?_) (ncard_image_of_injective _ hinj)
      ext z
      obtain ⟨y, rfl⟩ := hsurj z
      rw [hinj.mem_set_image]
      simp only [mem_ofPred_eq, hUe, hR]
    rcases hL'.corner_of_mem_edgeOf hj hej hue with rfl | rfl
    · rw [hL'.ncard_nearer (σ.injective.ne hcb) hσca hj ⟨hej, hue⟩] at hcount
      exact hcount ▸ hej
    · have hle := hL'.le_ncard_nearer (σ.injective.ne hcb) hj
        (hL'.finite_inter_edgeOf hσba hσca (σ.injective.ne hcb)) ⟨hej, hue⟩
      rw [hcount, hn] at hle
      omega
  -- the image of the arc is connected and lies in the arcs of the partner face
  have hσi : i < arcSum x (g.partner (t, a)) (σ b) := (hn b).symm ▸ hi
  have hA : IsPreconnected (R '' L b i) :=
    (hL.isCornerArc b i hi).isPreconnected.image _ (continuous_relabelPoint _).continuousOn
  by_contra hne
  let others := ⋃ e, ⋃ j ∈ {j | j < arcSum x (g.partner (t, a)) e ∧ (e, j) ≠ (σ b, i)}, L' e j
  have hclosed : IsClosed others := isClosed_iUnion_of_finite fun e =>
    ((Set.finite_Iio (arcSum x (g.partner (t, a)) e)).subset fun j hj => hj.1).isClosed_biUnion
      fun j hj => (hL'.isCornerArc e j hj.1).isClosed
  have hcover : R '' L b i ⊆ L' (σ b) i ∪ others := by
    rintro _ ⟨y, hy, rfl⟩
    have hyU : y ∈ g.tetrahedronPart t S ∩ faceSet a :=
      hLU.subset (mem_layoutUnion.2 ⟨b, i, hi, hy⟩)
    obtain ⟨e, j, hj, hej⟩ := mem_layoutUnion.1
      (hLU'.superset ⟨(hmem y hyU.2).2 hyU.1, (hface y).2 hyU.2⟩)
    by_cases he : (e, j) = (σ b, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inl hej
    · exact Or.inr (mem_iUnion.2 ⟨e, mem_biUnion ⟨hj, he⟩ hej⟩)
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hA _ _
    (hL'.isCornerArc _ _ hσi).isClosed hclosed hcover ⟨R u, ⟨u, hu.1, rfl⟩, hRu⟩
    ⟨R w, ⟨w, hw, rfl⟩, (hcover ⟨w, hw, rfl⟩).resolve_left hne⟩
  obtain ⟨e, hz'⟩ := mem_iUnion.1 hz'
  obtain ⟨j, ⟨hj, hne'⟩, hz'⟩ := mem_iUnion₂.1 hz'
  exact Set.disjoint_left.1 (hL'.disjoint e j hj (σ b) i hσi hne') hz' hz

end TetrahedralGluing
