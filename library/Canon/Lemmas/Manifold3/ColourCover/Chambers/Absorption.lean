/-
The first chamber absorbs all others.
-/
import Canon.Lemmas.Manifold3.ColourCover.Chambers.Attach
import Canon.Lemmas.Manifold3.ColourCover.HalfSpace.Absorb
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Topology.MonotoneHomeomorph

/-!
# The first chamber absorbs all others

Off the boundary the quotient of the chambers by the deck group is the increasing union of the
images of the levels; the first is a copy of the interior of the manifold, and when what a step
adds is a half-space over the points it shares, each is homeomorphic to the next by a map that
fixes any compact set given in advance.  So the interior of the quotient is that of the manifold.

## Main results

* `Manifold3.ColourPattern.IsLevel.exists_homeomorph_levelImage_succ`: one step;
* `Manifold3.ColourPattern.exists_homeomorph_interior_of_halfSpaces`: the absorption.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W]

variable {P : ColourPattern N} {p : W → N} {f : (P.faceGraph p).coxeterMatrix.Group → ℕ}

/-- A point of a level is off the boundary. -/
theorem rootCover_notMem_boundary (hN : IsTopologicalManifold 3 N) {n : ℕ}
    {v : P.RootQuotient p} (hv : v ∈ P.levelImage p f n) :
    P.rootCover p v ∉ boundary 3 P.Cover := by
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell a
  rw [P.boundary_cover hN]
  exact ha.1

/-- The levels make up the interior. -/
theorem iUnion_levelImage (hN : IsTopologicalManifold 3 N) :
    ⋃ n, P.levelImage p f n = P.rootCover p ⁻¹' (boundary 3 P.Cover)ᶜ := by
  refine Subset.antisymm (iUnion_subset fun n v hv => rootCover_notMem_boundary hN hv) ?_
  intro v hv
  obtain ⟨a, rfl⟩ := Quotient.mk''_surjective v
  obtain ⟨d, w, rfl⟩ := MirrorSpace.exists_cell a
  rw [mem_preimage, mem_compl_iff, P.boundary_cover hN] at hv
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_levelSet (P := P) (f := f)).ge
    (show P.chamber p d w ∈ {a | p (MirrorSpace.point a) ∉ P.rest} from hv))
  exact mem_iUnion.2 ⟨n, _, hn, rfl⟩

variable [T2Space N] [T2Space W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
  [CompactSpace N]

/-- Points off the boundary have charts to space. -/
theorem exists_euclidean_chart_levelImage (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) (hN : IsTopologicalManifold 3 N) {n : ℕ}
    (v : P.levelImage p f n) :
    ∃ φ : OpenPartialHomeomorph (P.levelImage p f n) (EuclideanSpace ℝ (Fin 3)),
      v ∈ φ.source := by
  obtain ⟨φ, hφ, e, -, -, he, hv⟩ := exists_chart_rootQuotient hp hps hcol v.1
  have hz : ((e.trans (liftChart hφ)) v.1).1 0 ≠ 0 := fun h => by
    refine rootCover_notMem_boundary hN v.2 ((mem_boundary_iff_of_mem_source (liftChart hφ) ?_).2 ?_)
    · exact he ▸ hv.2
    · simpa [he] using h
  have hV := isTopologicalManifold_rootQuotient (P := P) hp hps hcol
  obtain ⟨ψ, hψ⟩ := (hV.mem_boundary_iff v.1).not_left.1
    (mt (mem_boundary_iff_of_mem_source (e.trans (liftChart hφ)) hv).1 hz)
  have : Nonempty (P.levelImage p f n) := ⟨v⟩
  refine ⟨ψ.subtypeRestr (s := ⟨P.levelImage p f n, isOpen_levelImage hp n⟩) ⟨v⟩, ?_⟩
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact hψ

/-- **One step**: a level is homeomorphic to the next, keeping a compact set. -/
theorem IsLevel.exists_homeomorph_levelImage_succ (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hcol : ∀ b, ∃ f, P.colour f = b)
    (hN : IsTopologicalManifold 3 N) (hf : IsLevel f) (hH : P.HasHalfSpaces p) {n : ℕ}
    {K : Set (P.RootQuotient p)} (hKn : K ⊆ P.levelImage p f n) (hK : IsCompact K) :
    ∃ e : P.levelImage p f n ≃ₜ P.levelImage p f (n + 1), ∀ v, v.1 ∈ K → (e v).1 = v.1 := by
  by_cases hex : ∃ d, f d = f 1 + (n + 1)
  swap
  · push Not at hex
    exact ⟨Homeomorph.setCongr (levelImage_succ_eq hex).symm, fun v _ => rfl⟩
  obtain ⟨d, hd⟩ := hex
  have hd1 : d ≠ 1 := fun h => by subst h; omega
  have hV2 := secondCountableTopology_rootQuotient hp hps hcol
  have hVT := t2Space_rootQuotient hp hps hcol
  set ι := P.rootChamber p d
  set T := P.descents p d
  let X := P.levelImage p f (n + 1)
  let E : Set X := Subtype.val ⁻¹' (ι '' P.wall p T)
  let A : Set X := Subtype.val ⁻¹' (ι '' P.halfChamber p T)
  let Q := ι '' {x | p x ∉ P.rest ∧ mirrorsAt (P.mirrors p) x = ∅}
  let M : Set X := Subtype.val ⁻¹' Qᶜ
  have hQA : Q ⊆ ι '' P.halfChamber p T :=
    image_mono fun x hx => ⟨hx.1, hx.2.subset.trans (empty_subset _)⟩
  have hin : ∀ w ∈ P.halfChamber p T, ι w ∈ X ∧ ι w ∉ P.levelImage p f n := fun w hw =>
    hf.rootChamber_mem hd hw
  have hXeq : X = P.levelImage p f n ∪ ι '' P.halfChamber p T := hf.levelImage_succ hd
  have hMA : M ∩ A = E := by
    ext z
    constructor
    · rintro ⟨hzQ, w, hw, hwz⟩
      exact ⟨w, ⟨hw, nonempty_iff_ne_empty.2 fun he => hzQ ⟨w, ⟨hw.1, he⟩, hwz⟩⟩, hwz⟩
    · rintro ⟨w, hw, hwz⟩
      refine ⟨fun ⟨x, hx, hxz⟩ => ?_, w, hw.1, hwz⟩
      have := hf.injOn_rootChamber hp hd1 ⟨hx.1, hx.2.subset.trans (empty_subset _)⟩ hw.1
        (hxz.trans hwz.symm)
      exact hw.2.ne_empty (this ▸ hx.2)
  have huniv : M ∪ A = univ := eq_univ_of_forall fun z => by
    by_cases h : z.1 ∈ Q
    · exact Or.inr (hQA h)
    · exact Or.inl h
  have hMc : IsClosed M :=
    (isOpen_rootChamber_image (d := d) hp).isClosed_compl.preimage continuous_subtype_val
  have hAc : IsClosed A := by
    have : A = (Subtype.val ⁻¹' P.levelImage p f n : Set X)ᶜ := by
      ext z
      constructor
      · rintro ⟨w, hw, hwz⟩ hz
        exact (hin w hw).2 (hwz ▸ hz)
      · exact fun hz => (hXeq.subset z.2).resolve_left hz
    exact this ▸ ((isOpen_levelImage hp n).preimage continuous_subtype_val).isClosed_compl
  have hME : M \ E = Subtype.val ⁻¹' P.levelImage p f n := by
    ext z
    constructor
    · rintro ⟨hzM, hzE⟩
      by_contra hz
      exact hzE (hMA.subset ⟨hzM, (hXeq.subset z.2).resolve_left hz⟩)
    · refine fun hz => ⟨fun h => ?_, ?_⟩
      · obtain ⟨w, hw, hwz⟩ := hQA h
        exact (hin w hw).2 (hwz ▸ hz)
      · rintro ⟨w, hw, hwz⟩
        exact (hin w hw.1).2 (hwz ▸ hz)
  have hflat : ∀ z ∈ E, IsFlatSideAt 2 M z := by
    rintro z ⟨w, hw, hwz⟩
    obtain ⟨φ, hφw, h0, hP⟩ := hf.isFlatSideAt_compl_chamber hp hps hcol hN hd1 hw.1 hw.2
    have : Nonempty X := ⟨z⟩
    refine ⟨φ.subtypeRestr (s := ⟨X, isOpen_levelImage hp (n + 1)⟩) ⟨z⟩, ?_, ?_, fun y hy => ?_⟩
    · rw [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]
      exact hwz ▸ hφw
    · show (φ z.1).2 = 0
      rw [← hwz]
      exact h0
    · rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
      exact hP hy
  have hfr : frontier M = E := by
    refine Subset.antisymm ?_ fun z hz => (hflat z hz).mem_frontier
    intro z hz
    by_contra hzE
    refine hz.2 (mem_interior.2 ⟨_, hME.ge.trans sdiff_subset,
      (isOpen_levelImage hp n).preimage continuous_subtype_val, ?_⟩)
    exact hME.subset ⟨hMc.frontier_subset hz, hzE⟩
  have hflat' : ∀ z ∈ frontier M, IsFlatSideAt 2 M z := hfr ▸ hflat
  have hXN := exists_euclidean_chart_levelImage (f := f) (n := n + 1) hp hps hcol hN
  have hMm : IsTopologicalManifold 3 M := isTopologicalManifold_of_flatSide hXN hflat'
  have hMb : boundary 3 M = Subtype.val ⁻¹' E := by
    rw [← hfr]
    exact boundary_of_flatSide hXN hflat'
  -- the half chamber as a half-space
  obtain ⟨H, hH0⟩ := hH d hd1
  have hemb := hf.isEmbedding_rootChamber hp hd1
  let ιA : P.halfChamber p T → X := fun w => ⟨ι w, (hin w w.2).1⟩
  have hιA : IsEmbedding ιA := IsEmbedding.subtypeVal.of_comp_iff.1 hemb
  have hrA : range ιA = A := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, rfl⟩
    · rintro ⟨w, hw, hwz⟩
      exact ⟨⟨w, hw⟩, Subtype.ext hwz⟩
  let jE : P.wall p T → P.halfChamber p T := fun w => ⟨w, w.2.1⟩
  have hjE : IsEmbedding jE := IsEmbedding.subtypeVal.of_comp_iff.1 IsEmbedding.subtypeVal
  have hrE : range (ιA ∘ jE) = E := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, rfl⟩
    · rintro ⟨w, hw, hwz⟩
      exact ⟨⟨w, hw⟩, Subtype.ext hwz⟩
  let eA : P.halfChamber p T ≃ₜ A := hιA.toHomeomorph.trans (Homeomorph.setCongr hrA)
  let eE : P.wall p T ≃ₜ E := (hιA.comp hjE).toHomeomorph.trans (Homeomorph.setCongr hrE)
  let H' : E × Ici (0 : ℝ) ≃ₜ A :=
    ((eE.symm.prodCongr (Homeomorph.refl _)).trans H).trans eA
  have hH' : ∀ x : E, (H' (x, ⟨0, self_mem_Ici⟩) : X) = x := fun x => by
    obtain ⟨w, rfl⟩ := eE.surjective x
    show ιA (H (eE.symm (eE w), ⟨0, self_mem_Ici⟩)) = ιA (jE w)
    rw [eE.symm_apply_apply]
    exact congrArg ιA (Subtype.ext (hH0 w))
  have hsub : P.levelImage p f n ⊆ X := monotone_levelImage (Nat.le_succ n)
  have hKX : IsCompact (Subtype.val ⁻¹' K : Set X) :=
    IsInducing.subtypeVal.isCompact_preimage' hK (by
      rw [Subtype.range_coe]; exact hKn.trans hsub)
  obtain ⟨e, he⟩ := exists_homeomorph_of_attached hMm hMb hMc hAc hMA huniv H' hH' hKX
    (hME.symm ▸ preimage_mono hKn)
  let c : P.levelImage p f n ≃ₜ ↥(M \ E) :=
    { toFun := fun v => ⟨⟨v.1, hsub v.2⟩, hME.ge v.2⟩
      invFun := fun z => ⟨z.1.1, hME.le z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨c.trans e, fun v hv => congrArg Subtype.val (he (c v) hv)⟩

omit [CompactSpace N] in
/-- **The first chamber** is a copy of the interior of the manifold. -/
theorem IsLevel.exists_homeomorph_levelImage_zero (hp : IsCoveringMap p)
    (hps : Function.Surjective p) (hN : IsTopologicalManifold 3 N) (hf : IsLevel f) :
    ∃ T : ↥(boundary 3 N)ᶜ ≃ₜ P.levelImage p f 0,
      ∀ w (h : p w ∉ boundary 3 N), (T ⟨p w, h⟩).1 = P.rootChamber p 1 w := by
  have hint : ∀ w, p w ∉ boundary 3 N ↔
      p w ∉ P.rest ∧ mirrorsAt (P.mirrors p) w = ∅ := fun w => by
    have hbd : IsClosed (boundary 3 N) :=
      isClosed_boundary_of_forall_exists_chart fun x => hN.exists_halfSpace_chart x
    refine ⟨fun h => ⟨fun hr => h (closure_minimal sdiff_subset hbd hr),
      eq_empty_of_forall_notMem fun u hu => h (P.face_subset _ (u.mem_face hu))⟩, fun ⟨hr, he⟩ h => ?_⟩
    by_cases hc : p w ∈ P.colourSet true ∪ P.colourSet false
    · rcases hc with hc | hc <;>
      · obtain ⟨g, -, hg⟩ := P.mem_colourSet.1 hc
        exact he.subset (show P.liftedFace g w hg ∈ mirrorsAt (P.mirrors p) w from P.mem_liftedFace hg)
    · exact hr (subset_closure ⟨h, hc⟩)
  have hmem : ∀ w, p w ∉ boundary 3 N → P.rootChamber p 1 w ∈ P.levelImage p f 0 := fun w h =>
    mem_image_of_mem _ (hf.mem_levelSet_zero_iff.2 ⟨w, (hint w).1 h |>.1, (hint w).1 h |>.2, rfl⟩)
  let pi : ↥(p ⁻¹' (boundary 3 N)ᶜ) → ↥(boundary 3 N)ᶜ := fun w => ⟨p w, w.2⟩
  have hpio : IsOpenMap pi := hp.isOpenMap.restrictPreimage _
  have hpis : Function.Surjective pi := fun x => by
    obtain ⟨w, hw⟩ := hps x.1
    exact ⟨⟨w, show p w ∉ _ from hw.symm ▸ x.2⟩, Subtype.ext hw⟩
  have hpiq : IsQuotientMap pi :=
    hpio.isQuotientMap ((hp.continuous.comp continuous_subtype_val).subtype_mk _) hpis
  have hiff : ∀ w w' : W, P.rootChamber p 1 w = P.rootChamber p 1 w' ↔ p w = p w' := by
    intro w w'
    constructor
    · intro h
      obtain ⟨δ, hδ⟩ := toRoot_eq_iff.1 h
      rw [incl_smul_chamber, map_one] at hδ
      rw [← (Development.cell_eq_cell.1 hδ).1]
      exact δ.2 w'
    · intro h
      obtain ⟨δ, hδ⟩ := Port.exists_deckTransformation_apply_eq hp h
      exact toRoot_eq_iff.2 ⟨δ, by rw [incl_smul_chamber, map_one, hδ]⟩
  let j : ↥(p ⁻¹' (boundary 3 N)ᶜ) → P.levelImage p f 0 := fun w => ⟨_, hmem w.1 w.2⟩
  have hjc : Continuous j := ((continuous_quotient_mk'.comp
    (MirrorSpace.continuous_cell 1)).comp continuous_subtype_val).subtype_mk _
  let s := Function.surjInv hpis
  have hs : ∀ x, pi (s x) = x := Function.surjInv_eq hpis
  have hjs : ∀ w, j (s (pi w)) = j w := fun w => Subtype.ext <|
    (hiff _ _).2 (congrArg Subtype.val (hs (pi w)))
  have hcont : Continuous (j ∘ s) := hpiq.continuous_iff.2 (by
    rw [show (j ∘ s) ∘ pi = j from funext hjs]
    exact hjc)
  have hopen : IsOpenMap (j ∘ s) := fun U hU => by
    have hV : IsOpen (pi ⁻¹' U) := hU.preimage hpiq.continuous
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hV
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x, hx, rfl⟩
    have hw := (hint (s x).1).1 (s x).2
    obtain ⟨O', S, hS, hwS, hO'O, hO'A, hcov⟩ := exists_sheet (d := 1) hp
      (show (s x).1 ∈ P.halfChamber p (P.descents p 1) from
        ⟨hw.1, hw.2.subset.trans (empty_subset _)⟩) hO
      (show s x ∈ Subtype.val ⁻¹' O by rw [hOeq, mem_preimage, hs]; exact hx)
    refine ⟨Subtype.val ⁻¹' S, fun y hy => ?_, hS.preimage continuous_subtype_val, hwS⟩
    obtain ⟨k, hk, z, hz, hzy⟩ := hcov y.1 hy
    rw [hw.2, setGroup, image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hk
    rw [hk, mul_one] at hzy
    have hzN : p z ∉ boundary 3 N :=
      (hint z).2 ⟨(hO'A z hz).1, eq_empty_of_subset_empty (hw.2 ▸ (hO'A z hz).2)⟩
    refine ⟨pi ⟨z, hzN⟩, hOeq.subset (show (⟨z, hzN⟩ : ↥(p ⁻¹' (boundary 3 N)ᶜ)) ∈
      Subtype.val ⁻¹' O from hO'O hz), ?_⟩
    exact (hjs ⟨z, hzN⟩).trans (Subtype.ext hzy)
  have hbij : Function.Bijective (j ∘ s) := by
    refine ⟨fun x y h => ?_, fun v => ?_⟩
    · rw [← hs x, ← hs y]
      exact Subtype.ext ((hiff _ _).1 (congrArg Subtype.val h))
    · obtain ⟨a, ha, hav⟩ := v.2
      obtain ⟨w, hw, he, rfl⟩ := hf.mem_levelSet_zero_iff.1 ha
      exact ⟨pi ⟨w, (hint w).2 ⟨hw, he⟩⟩, (hjs _).trans (Subtype.ext hav)⟩
  refine ⟨(Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen hcont hopen, fun w h => ?_⟩
  exact congrArg Subtype.val (hjs ⟨w, h⟩)

/-- **The first chamber absorbs all others**: the interior of the quotient by the deck group is
that of the manifold, the copy of a given compact set kept. -/
theorem exists_homeomorph_interior_of_halfSpaces [SecondCountableTopology W]
    [LocallyCompactSpace W] (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hcol : ∀ b, ∃ f, P.colour f = b) (hN : IsTopologicalManifold 3 N) (hH : P.HasHalfSpaces p)
    (K : Set N) (hK : IsCompact K) (hKd : Disjoint K (boundary 3 N)) :
    ∃ T : ↥(boundary 3 N)ᶜ ≃ₜ ↥(P.rootCover p ⁻¹' (boundary 3 P.Cover)ᶜ),
      ∀ w (h : p w ∉ boundary 3 N), p w ∈ K →
        (T ⟨p w, h⟩ : P.RootQuotient p) = P.toRoot p (P.chamber p 1 w) := by
  obtain ⟨f, hf⟩ := exists_isLevel (P := P) hp
  obtain ⟨T₀, hT₀⟩ := hf.exists_homeomorph_levelImage_zero hp hps hN
  have hV := isTopologicalManifold_rootQuotient (P := P) hp hps hcol
  have := hV.t2Space
  have := hV.secondCountableTopology
  let Y := P.rootCover p ⁻¹' (boundary 3 P.Cover)ᶜ
  have hYeq : ⋃ n, P.levelImage p f n = Y := iUnion_levelImage hN
  have hYo : IsOpen Y := hYeq ▸ isOpen_iUnion (isOpen_levelImage hp)
  have : LocallyCompactSpace (P.RootQuotient p) :=
    (⟨inferInstance, inferInstance, hV.exists_halfSpace_chart⟩ :
      Port.IsTopologicalManifoldWithBoundary 3 (P.RootQuotient p)).locallyCompactSpace
  have := hYo.locallyCompactSpace
  let U : ℕ → Set Y := fun n => Subtype.val ⁻¹' P.levelImage p f n
  let c : ∀ n, P.levelImage p f n ≃ₜ U n := fun n =>
    { toFun := fun v => ⟨⟨v.1, hYeq.subset (mem_iUnion.2 ⟨n, v.2⟩)⟩, v.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hK₀ : IsCompact (Subtype.val ⁻¹' K : Set ↥(boundary 3 N)ᶜ) :=
    IsInducing.subtypeVal.isCompact_preimage' hK (by
      rw [Subtype.range_coe]; exact hKd.subset_compl_right)
  set K₁ : Set Y := (fun x => (c 0 (T₀ x) : Y)) '' (Subtype.val ⁻¹' K)
  have hK₁ : IsCompact K₁ := hK₀.image (by fun_prop)
  obtain ⟨e, he⟩ := Canon.exists_homeomorph_of_iUnion_isOpen
    (fun n => (isOpen_levelImage hp n).preimage continuous_subtype_val)
    (fun m n h => preimage_mono (monotone_levelImage h))
    (eq_univ_of_forall fun z => by
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hYeq.ge z.2)
      exact mem_iUnion.2 ⟨n, hn⟩)
    (fun n L hLU hL => by
      obtain ⟨e, he⟩ := hf.exists_homeomorph_levelImage_succ hp hps hcol hN hH
        (K := Subtype.val '' L) (image_subset_iff.2 hLU) (hL.image continuous_subtype_val)
      exact ⟨((c n).symm.trans e).trans (c (n + 1)), fun z hz =>
        Subtype.ext (he ((c n).symm z) ⟨z.1, hz, rfl⟩)⟩)
    hK₁ (show K₁ ⊆ U 0 from image_subset_iff.2 fun x _ => (c 0 (T₀ x)).2)
  refine ⟨(T₀.trans (c 0)).trans e, fun w h hwK => ?_⟩
  show (e (c 0 (T₀ ⟨p w, h⟩)) : P.RootQuotient p) = _
  rw [he _ ⟨⟨p w, h⟩, hwK, rfl⟩]
  exact hT₀ w h

end Manifold3.ColourPattern

end
