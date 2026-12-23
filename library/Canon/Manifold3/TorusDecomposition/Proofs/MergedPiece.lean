/-
Two fibred pieces with one slope at a torus between them make a fibred piece.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.BoundaryFibres
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibredGluing
import Canon.Manifold3.TorusDecomposition.Proofs.BandFibration
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Merging fibred pieces along a torus

The pieces at the two sides of a torus, together with the band between them, are Seifert fibred
if the pieces are and one loop of the torus has the slope of the fibres on both sides.  The two
sides may be one piece.

Route: on each end of the band the fibres are circles `{u} × S¹` in coordinates in which the loop
has class `±(0, 1)`, so the band has a fibration with these ends; it is glued to a single piece
along closed parts, and to two pieces first separately and then along open parts.

## Main results

* `NormalSurfaces.TorusUniqueness.nonempty_seifertFibration_band_self`: one piece on both sides.
* `NormalSurfaces.TorusUniqueness.nonempty_seifertFibration_band`: two pieces.
-/

noncomputable section

open Set Topology Filter Manifold3 NormalSurfaces.TorusFamily
open scoped unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- If a loop of a boundary torus has the slope of a fibration, then it has the class `±(0, 1)` in
coordinates in which the fibres are the circles `{u} × S¹`. -/
theorem exists_coordinates_of_hasSlope [CompactSpace X] (S : SeifertFibration X)
    {e : Circle × Circle → X} (he : IsEmbedding e)
    (hbd : ∀ a, e a ∈ TopManifold.boundary 3 X ∧
      range e ∈ 𝓝[TopManifold.boundary 3 X] (e a))
    (γ : C(Circle, Circle × Circle)) (hγ : HasSlope S (e ∘ γ)) :
    ∃ h : Circle × Circle ≃ₜ Circle × Circle,
      (∀ a b, S.fibres.r (e (h a)) (e (h b)) ↔ a.1 = b.1) ∧
      (∀ a y, S.fibres.r y (e a) → y ∈ range e) ∧
        (Torus.loopClass ((h.symm : C(Circle × Circle, Circle × Circle)).comp γ) = ![0, 1] ∨
          Torus.loopClass ((h.symm : C(Circle × Circle, Circle × Circle)).comp γ) =
            -![0, 1]) := by
  have : T2Space X := S.isOrientableManifold.t2Space
  obtain ⟨-, -, hchart, -, -⟩ := S.isOrientableManifold
  have heq : Canon.manifoldBoundary 3 X = TopManifold.boundary 3 X := by
    rw [Canon.manifoldBoundary_eq_boundary, TopManifold.boundary_eq_modelBoundary]
  set x₀ := e (1, 1)
  have hclopen : IsClopen (Subtype.val ⁻¹' range e : Set ↥(TopManifold.boundary 3 X)) := by
    refine ⟨(isCompact_range he.continuous).isClosed.preimage continuous_subtype_val,
      isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨z, hz⟩ ⟨a, rfl⟩
    exact mem_nhds_subtype_iff_nhdsWithin.2 (mem_of_superset (Filter.inter_mem (hbd a).2
      self_mem_nhdsWithin) fun w hw => ⟨⟨w, hw.2⟩, hw.1, rfl⟩)
  have hF : connectedComponentIn (TopManifold.boundary 3 X) x₀ = range e := by
    refine Subset.antisymm ?_ ((isPreconnected_range he.continuous).subset_connectedComponentIn
      (mem_range_self _) (range_subset_iff.2 fun a => (hbd a).1))
    rw [connectedComponentIn_eq_image (hbd (1, 1)).1, image_subset_iff]
    exact hclopen.connectedComponent_subset (mem_range_self _)
  obtain ⟨k, hk⟩ := exists_homeomorph_fibres S (hbd (1, 1)).1
    ⟨(Homeomorph.setCongr hF).trans he.toHomeomorph.symm⟩
  let h : Circle × Circle ≃ₜ Circle × Circle :=
    (k.trans (Homeomorph.setCongr hF)).trans he.toHomeomorph.symm
  have heh : ∀ a, e (h a) = k a := fun a =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply _)
  have hsat : ∀ a y, S.fibres.r y (e a) → y ∈ range e := fun a y hy =>
    hF ▸ mem_connectedComponentIn_boundary_of_rel S (hF.symm ▸ mem_range_self a) hy
  have hrel : ∀ a b, S.fibres.r (e (h a)) (e (h b)) ↔ a.1 = b.1 := fun a b => by
    rw [heh, heh]
    exact hk a b
  refine ⟨h, hrel, hsat, ?_⟩
  obtain ⟨f, g, hf, ⟨H⟩, hginj, hgcls⟩ := hγ
  have hH : ∀ p, (H p : X) ∈ range e := fun p => by
    let H' : I × Circle → ↥(TopManifold.boundary 3 X) := fun p => ⟨H p, heq.subset (H p).2⟩
    have hH' : Continuous H' := (continuous_subtype_val.comp H.continuous).subtype_mk _
    refine (isPreconnected_range hH').subset_isClopen hclopen
      ⟨_, mem_range_self (0, 1), ?_⟩ (mem_range_self p)
    change (H (0, 1) : X) ∈ range e
    rw [H.apply_zero, hf]
    exact mem_range_self _
  let L : C(I × Circle, Circle × Circle) :=
    ⟨fun p => h.symm (he.toHomeomorph.symm ⟨(H p : X), hH p⟩), h.symm.continuous.comp
      (he.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp H.continuous).subtype_mk _))⟩
  have hL : ∀ p, e (h (L p)) = (H p : X) := fun p => by
    change e (h (h.symm _)) = _
    rw [h.apply_symm_apply]
    exact congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨(H p : X), hH p⟩)
  let g' : C(Circle, Circle × Circle) := L.comp ⟨fun z => (1, z), by fun_prop⟩
  have hg' : ∀ z, e (h (g' z)) = (g z : X) := fun z => (hL (1, z)).trans (by rw [H.apply_one])
  have hhom : ((h.symm : C(Circle × Circle, Circle × Circle)).comp γ).Homotopic g' :=
    ⟨{ toContinuousMap := L
       map_zero_left := fun z => h.injective (he.injective (by
        change e (h (L (0, z))) = e (h (h.symm (γ z)))
        rw [hL, H.apply_zero, hf, h.apply_symm_apply]
        rfl))
       map_one_left := fun z => rfl }⟩
  rw [Torus.loopClass_eq_of_homotopic hhom]
  obtain ⟨w, hw⟩ := hgcls
  have hcls : ∀ y, y ∈ range (fun z => (g z : X)) ↔ S.fibres.r y w := fun y => by rw [hw]; rfl
  have hfst : ∀ z, (g' z).1 = (g' 1).1 := fun z => (hrel _ _).1 (by
    rw [hg', hg']
    exact S.fibres.trans ((hcls _).1 (mem_range_self z))
      (S.fibres.symm ((hcls _).1 (mem_range_self 1))))
  have hbij : Function.Bijective fun z => (g' z).2 := by
    refine ⟨fun z z' hz => hginj (Subtype.ext ?_), fun v => ?_⟩
    · rw [← hg', ← hg', show g' z = g' z' from Prod.ext ((hfst z).trans (hfst z').symm) hz]
    · obtain ⟨z, hz⟩ : e (h ((g' 1).1, v)) ∈ range (fun z => (g z : X)) :=
        (hcls _).2 (S.fibres.trans ((hrel _ (g' 1)).2 rfl)
          (hg' 1 ▸ (hcls _).1 (mem_range_self 1)))
      exact ⟨z, congrArg Prod.snd (h.injective (he.injective ((hg' z).trans hz)))⟩
  let θ : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hbij) (continuous_snd.comp g'.continuous)
  let line : C(Circle, Circle × Circle) := ⟨fun v => ((g' 1).1, v), by fun_prop⟩
  have hline : Torus.loopClass line = ![0, 1] := by
    rw [Torus.loopClass, show ContinuousMap.fst.comp line = ContinuousMap.const Circle (g' 1).1
      from rfl, show ContinuousMap.snd.comp line = ContinuousMap.id Circle from rfl,
      Circle.degree_const, Circle.degree_id]
  rw [show g' = line.comp (θ : C(Circle, Circle)) from
    ContinuousMap.ext fun z => Prod.ext (hfst z) rfl, ← hline]
  exact Torus.loopClass_comp_homeomorph line θ

variable {M : Type} [TopologicalSpace M] {N P Q : Set M} {d : (Circle × Circle) × ℝ → M}

/-- Where a collar enters a set across its level one, this level is the boundary of the set. -/
theorem mem_boundary_of_collar_end (hd : IsOpenEmbedding d)
    (hdP : ∀ a t, t ∈ Ioo (0 : ℝ) 2 → (d (a, t) ∈ P ↔ 1 ≤ t)) (x : P) {a : Circle × Circle}
    (hx : (x : M) = d (a, 1)) :
    x ∈ TopManifold.boundary 3 P ∧
      Subtype.val ⁻¹' (d '' {p | p.2 = 1}) ∈ 𝓝[TopManifold.boundary 3 P] x := by
  let V : Set ((Circle × Circle) × I) := {p | (p.2 : ℝ) < 1}
  have hV : IsOpen V :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hmem : ∀ p : V, d (p.1.1, 1 + p.1.2) ∈ P := fun p =>
    (hdP _ _ ⟨by linarith [p.1.2.2.1], by have : (p.1.2 : ℝ) < 1 := p.2; linarith⟩).2
      (by linarith [p.1.2.2.1])
  let ι : V → P := fun p => ⟨d (p.1.1, 1 + p.1.2), hmem p⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk (hd.continuous.comp (by fun_prop)) hmem)
      continuous_subtype_val (hd.isEmbedding.comp ((IsEmbedding.id.prodMap
        ((Homeomorph.addLeft (1 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal)).comp
          IsEmbedding.subtypeVal)), ?_⟩
    have hr : range ι = Subtype.val ⁻¹' (d '' {p | p.2 ∈ Ioo (0 : ℝ) 2}) := by
      ext y
      refine ⟨?_, fun ⟨⟨b, t⟩, ht, hy⟩ => ?_⟩
      · rintro ⟨⟨⟨b, t⟩, ht⟩, rfl⟩
        exact ⟨(b, 1 + t), ⟨by linarith [t.2.1], by
          have : (t : ℝ) < 1 := ht
          linarith⟩, rfl⟩
      · have h1 : 1 ≤ t := (hdP b t ht).1 (hy ▸ y.2)
        refine ⟨⟨(b, ⟨t - 1, by linarith, by linarith [ht.2]⟩), show t - 1 < 1 by linarith [ht.2]⟩,
          Subtype.ext ?_⟩
        simp [ι, hy]
    rw [hr]
    exact (hd.isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).preimage continuous_subtype_val
  have hbd : ∀ p, ι p ∈ TopManifold.boundary 3 P ↔ (p.1.2 : ℝ) = 0 := fun p => by
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hι, TopManifold.boundary_subtype_of_isOpen
      hV, mem_preimage, TopManifold.boundary_torus_prod_unitInterval]
    exact ⟨fun h => h.elim (fun h => congrArg Subtype.val h) fun h =>
      absurd (congrArg Subtype.val h) (ne_of_lt p.2), fun h => Or.inl (Subtype.ext h)⟩
  let p₀ : V := ⟨(a, 0), show ((0 : I) : ℝ) < 1 by simp⟩
  have hxp : ι p₀ = x := Subtype.ext (by simp [ι, p₀, hx])
  refine ⟨hxp ▸ (hbd p₀).2 rfl, mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds
    (hι.isOpen_range.mem_nhds ⟨p₀, hxp⟩)) self_mem_nhdsWithin) ?_⟩
  rintro _ ⟨⟨p, rfl⟩, hp⟩
  exact ⟨(p.1.1, 1 + p.1.2), by simp [(hbd p).1 hp], rfl⟩

/-- A band over open levels, some of whose ends lie in a fibred piece with the same fibres, makes
a Seifert fibration of their union. -/
private theorem exists_seifertFibration_attach {W : Set M} (hW : IsOrientableManifold W)
    [T2Space M] (hP : IsCompact P) (SP : SeifertFibration P)
    {κ : (Circle × Circle) × I → M} (hκ : IsEmbedding κ)
    (SB : SeifertFibration ((Circle × Circle) × I)) (hlev : ∀ x y, SB.fibres.r x y → x.2 = y.2)
    {J : Set I} (hJ : IsOpen J) (hWeq : W = P ∪ κ '' {q | q.2 ∈ J})
    (hκJ : ∀ q, κ q ∈ W → q.2 ∈ J) (hend : ∀ q, q.2 ∈ J → (κ q ∈ P ↔ q.2 = 0 ∨ q.2 = 1))
    (hbd : ∀ (x : P) q, (x : M) = κ q → x ∈ TopManifold.boundary 3 P ∧
      Subtype.val ⁻¹' range κ ∈ 𝓝[TopManifold.boundary 3 P] x)
    (hagree : ∀ (x y : P) q q', (x : M) = κ q → (y : M) = κ q' →
      (SP.fibres.r x y ↔ SB.fibres.r q q')) :
    ∃ S : SeifertFibration W,
      (∀ (a b : W) q q', (a : M) = κ q → (b : M) = κ q' →
        (S.fibres.r a b ↔ SB.fibres.r q q')) ∧
      ∀ a b : W, S.fibres.r a b → (a : M) ∈ P → (b : M) ∈ P := by
  have hPW : P ⊆ W := hWeq ▸ subset_union_left
  have hKW : ∀ q : (Circle × Circle) × I, q.2 ∈ J → κ q ∈ W := fun q hq =>
    hWeq.symm.subset (.inr ⟨q, hq, rfl⟩)
  let A : Set W := Subtype.val ⁻¹' P
  let B : Set W := Subtype.val ⁻¹' range κ
  have hA : IsClosed A := hP.isClosed.preimage continuous_subtype_val
  have hB : IsClosed B :=
    (isCompact_range hκ.continuous).isClosed.preimage continuous_subtype_val
  let eA : P ≃ₜ A :=
    { toFun := fun x => ⟨⟨x, hPW x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let K : Set ((Circle × Circle) × I) := {q | q.2 ∈ J}
  have hK : IsOpen K := hJ.preimage continuous_snd
  have hKsat : ∀ x ∈ K, ∀ y, SB.fibres.r x y → y ∈ K := fun x hx y hxy => by
    change y.2 ∈ J
    rw [← hlev x y hxy]
    exact hx
  let e₀ : K → B := fun q => ⟨⟨κ q, hKW q q.2⟩, mem_range_self _⟩
  have he₀ : IsEmbedding e₀ :=
    IsEmbedding.of_comp (((hκ.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val) (hκ.comp IsEmbedding.subtypeVal)
  have hsurj : range e₀ = univ := eq_univ_of_forall fun ⟨⟨y, hy⟩, q, hq⟩ => by
    have hq' : κ q = y := hq
    exact ⟨⟨q, hκJ q (hq' ▸ hy)⟩, Subtype.ext (Subtype.ext hq')⟩
  let eB : K ≃ₜ B := he₀.toHomeomorph.trans ((Homeomorph.setCongr hsurj).trans
    (Homeomorph.Set.univ B))
  have heB : ∀ y : B, κ (eB.symm y : (Circle × Circle) × I) = ((y : W) : M) := fun y =>
    congrArg (fun z : B => ((z : W) : M)) (eB.apply_symm_apply y)
  have hbdK : ∀ q : K, q ∈ TopManifold.boundary 3 K ↔ κ q ∈ P := fun q => by
    rw [TopManifold.boundary_subtype_of_isOpen hK, mem_preimage,
      TopManifold.boundary_torus_prod_unitInterval, hend _ q.2]
    rfl
  obtain ⟨S, hSA, hSB, hsat⟩ := exists_seifertFibration_union (A := A) (B := B) hW hA hB
    (eq_univ_of_forall fun w => (hWeq.subset w.2).imp id fun ⟨q, _, hq⟩ => ⟨q, hq⟩)
    (SP.map eA) ((SB.restrict K hK hKsat).map eB)
    (fun x y x' y' hx hy => hagree (eA.symm x) (eA.symm y) _ _
      ((congrArg Subtype.val hx).trans (heB x').symm)
      ((congrArg Subtype.val hy).trans (heB y').symm))
    (fun x hx => by
      obtain ⟨q, hq⟩ := hx
      obtain ⟨h1, h2⟩ := hbd (eA.symm x) q hq.symm
      have hpre := TopManifold.preimage_boundary (n := 3) eA.symm
      exact ⟨hpre ▸ h1, (eA.symm.continuous.continuousWithinAt.tendsto_nhdsWithin
        fun w hw => by rwa [← hpre] at hw) h2⟩)
    (fun x hx => by
      have hpre := TopManifold.preimage_boundary (n := 3) eB.symm
      refine ⟨hpre ▸ (hbdK _).2 (heB x ▸ hx), mem_of_superset self_mem_nhdsWithin fun w hw => ?_⟩
      rw [← hpre] at hw
      have hwP := (hbdK _).1 hw
      rw [heB] at hwP
      exact hwP)
  refine ⟨S, fun a b q q' ha hb => ?_, fun a b hab => (hsat a b hab).1⟩
  have h := hSB ⟨a, q, ha.symm⟩ ⟨b, q', hb.symm⟩
  have hq : (eB.symm ⟨a, q, ha.symm⟩ : (Circle × Circle) × I) = q :=
    hκ.injective ((heB _).trans ha)
  have hq' : (eB.symm ⟨b, q', hb.symm⟩ : (Circle × Circle) × I) = q' :=
    hκ.injective ((heB _).trans hb)
  refine h.trans ?_
  change SB.fibres.r _ _ ↔ _
  rw [hq, hq']

/-- The band of a collar with levels in `[-1, 1]`, parametrised by the unit interval. -/
private def bandMap (d : (Circle × Circle) × ℝ → M) (q : (Circle × Circle) × I) : M :=
  d (q.1, 2 * (q.2 : ℝ) - 1)

private theorem isEmbedding_bandMap (hd : IsOpenEmbedding d) : IsEmbedding (bandMap d) :=
  hd.isEmbedding.comp (IsEmbedding.id.prodMap
    (((Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans
      (Homeomorph.subRight 1)).isEmbedding.comp IsEmbedding.subtypeVal))

omit [TopologicalSpace M] in
private theorem image_Ioo_subset_range_bandMap :
    d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} ⊆ range (bandMap d) := by
  rintro _ ⟨⟨a, t⟩, ht, rfl⟩
  exact ⟨(a, ⟨(t + 1) / 2, by linarith [ht.1], by linarith [ht.2]⟩), by
    simp only [bandMap]; ring_nf⟩

/-- The coordinates of the fibres on the level one of a collar that enters a fibred piece. -/
private theorem exists_coordinates_collar_end (hd : IsOpenEmbedding d)
    (hP : IsCompact P) (hdP : ∀ a t, t ∈ Ioo (0 : ℝ) 2 → (d (a, t) ∈ P ↔ 1 ≤ t))
    (SP : SeifertFibration P) (γ : C(Circle, Circle × Circle))
    (hγ : ∀ f : Circle → P, (∀ z, (f z : M) = d (γ z, 1)) → HasSlope SP f) :
    ∃ h : Circle × Circle ≃ₜ Circle × Circle,
      (∀ (x y : P) a b, (x : M) = d (a, 1) → (y : M) = d (b, 1) →
        (SP.fibres.r x y ↔ (h.symm a).1 = (h.symm b).1)) ∧
      (∀ (x y : P) a, (x : M) = d (a, 1) → SP.fibres.r y x → ∃ b, (y : M) = d (b, 1)) ∧
        (Torus.loopClass ((h.symm : C(Circle × Circle, Circle × Circle)).comp γ) = ![0, 1] ∨
          Torus.loopClass ((h.symm : C(Circle × Circle, Circle × Circle)).comp γ) =
            -![0, 1]) := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  let e : Circle × Circle → P := fun a => ⟨d (a, 1), (hdP a 1 (by norm_num)).2 le_rfl⟩
  have hec : Continuous e := (hd.continuous.comp (by fun_prop)).subtype_mk _
  have he : IsEmbedding e := .of_comp hec continuous_subtype_val
    (hd.isEmbedding.comp (isEmbedding_prodMkLeft 1))
  have hbd : ∀ a, e a ∈ TopManifold.boundary 3 P ∧
      range e ∈ 𝓝[TopManifold.boundary 3 P] (e a) := fun a => by
    obtain ⟨h1, h2⟩ := mem_boundary_of_collar_end hd hdP (e a) (a := a) rfl
    refine ⟨h1, mem_of_superset h2 ?_⟩
    rintro y ⟨⟨b, t⟩, ht, hy⟩
    obtain rfl : t = 1 := ht
    exact ⟨b, Subtype.ext hy⟩
  obtain ⟨h, hrel, hsat, hclass⟩ := exists_coordinates_of_hasSlope SP he hbd γ
    (hγ _ fun z => rfl)
  refine ⟨h, fun x y a b hx hy => ?_, fun x y a hx hxy => ?_, hclass⟩
  · rw [← hrel, h.apply_symm_apply, h.apply_symm_apply]
    rw [show e a = x from Subtype.ext hx.symm, show e b = y from Subtype.ext hy.symm]
  · obtain ⟨b, rfl⟩ := hsat a y (by rwa [show e a = x from Subtype.ext hx.symm])
    exact ⟨b, rfl⟩

/-- The fibration of the band with prescribed fibres on both ends. -/
private theorem exists_bandFibration (h₀ h₁ : Circle × Circle ≃ₜ Circle × Circle)
    (γ : C(Circle, Circle × Circle))
    (hγ₀ : Torus.loopClass ((h₀.symm : C(Circle × Circle, Circle × Circle)).comp γ) = ![0, 1] ∨
      Torus.loopClass ((h₀.symm : C(Circle × Circle, Circle × Circle)).comp γ) = -![0, 1])
    (hγ₁ : Torus.loopClass ((h₁.symm : C(Circle × Circle, Circle × Circle)).comp γ) = ![0, 1] ∨
      Torus.loopClass ((h₁.symm : C(Circle × Circle, Circle × Circle)).comp γ) = -![0, 1]) :
    ∃ SB : SeifertFibration ((Circle × Circle) × I), (∀ x y, SB.fibres.r x y → x.2 = y.2) ∧
      (∀ a b, SB.fibres.r (a, 0) (b, 0) ↔ (h₀.symm a).1 = (h₀.symm b).1) ∧
        ∀ a b, SB.fibres.r (a, 1) (b, 1) ↔ (h₁.symm a).1 = (h₁.symm b).1 := by
  obtain ⟨S, h0, h1, hlev⟩ := exists_seifertFibration_band h₀ h₁ γ hγ₀ hγ₁
  refine ⟨S.map (Homeomorph.prodComm I (Circle × Circle)), fun x y h => hlev _ _ h,
    fun a b => ?_, fun a b => ?_⟩
  · rw [← h0, h₀.apply_symm_apply, h₀.apply_symm_apply]
    rfl
  · rw [← h1, h₁.apply_symm_apply, h₁.apply_symm_apply]
    rfl

/-- The ends of the band lie in the boundary of a piece that its collar enters. -/
private theorem mem_boundary_bandMap (hd : IsOpenEmbedding d)
    (hdP : ∀ a t, t ∈ Ioo (0 : ℝ) 2 → (d (a, t) ∈ P ↔ 1 ≤ t)) (x : P) {a : Circle × Circle}
    (hx : (x : M) = d (a, 1)) :
    x ∈ TopManifold.boundary 3 P ∧
      Subtype.val ⁻¹' range (bandMap d) ∈ 𝓝[TopManifold.boundary 3 P] x := by
  refine (mem_boundary_of_collar_end hd hdP x hx).imp id fun h => mem_of_superset h ?_
  rintro y ⟨⟨b, t⟩, ht, hy⟩
  obtain rfl : t = 1 := ht
  exact ⟨(b, 1), (by norm_num [bandMap] : bandMap d (b, 1) = d (b, 1)).trans hy⟩

/-- **One piece on both sides.** A Seifert fibred piece and a band with both ends on it make a
Seifert fibred space when one loop has the slope of the fibres on both ends. -/
theorem nonempty_seifertFibration_band_self [T2Space M] (hd : IsOpenEmbedding d)
    (hN : N = P ∪ d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) (hNo : IsOrientableManifold N)
    (hP : IsCompact P) (hdP : ∀ a t, t ∈ Ioo (-2 : ℝ) 2 → (d (a, t) ∈ P ↔ 1 ≤ |t|))
    (SP : SeifertFibration P) (γ : C(Circle, Circle × Circle))
    (hγ : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ f : Circle → P, (∀ z, (f z : M) = d (γ z, s)) → HasSlope SP f) :
    Nonempty (SeifertFibration N) := by
  let d' : (Circle × Circle) × ℝ → M := fun p => d (p.1, -p.2)
  have hd' : IsOpenEmbedding d' :=
    hd.comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
  have hd1 : ∀ a t, t ∈ Ioo (0 : ℝ) 2 → (d (a, t) ∈ P ↔ 1 ≤ t) := fun a t ht => by
    rw [hdP a t ⟨by linarith [ht.1], ht.2⟩, abs_of_pos ht.1]
  have hd1' : ∀ a t, t ∈ Ioo (0 : ℝ) 2 → (d' (a, t) ∈ P ↔ 1 ≤ t) := fun a t ht => by
    rw [hdP a (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, abs_neg, abs_of_pos ht.1]
  obtain ⟨h₁, hr₁, hs₁, hc₁⟩ := exists_coordinates_collar_end hd hP hd1 SP γ (hγ 1 (.inl rfl))
  obtain ⟨h₀, hr₀, hs₀, hc₀⟩ := exists_coordinates_collar_end hd' hP hd1' SP γ
    (hγ (-1) (.inr rfl))
  obtain ⟨SB, hlev, hB₀, hB₁⟩ := exists_bandFibration h₀ h₁ γ hc₀ hc₁
  have hend : ∀ q : (Circle × Circle) × I, bandMap d q ∈ P ↔ q.2 = 0 ∨ q.2 = 1 := fun q => by
    rw [bandMap, hdP _ _ ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩, le_abs']
    refine or_congr ⟨fun h => Subtype.ext ?_, fun h => by simp [h]⟩
      ⟨fun h => Subtype.ext ?_, fun h => by norm_num [h]⟩ <;>
      simp only [Icc.coe_zero, Icc.coe_one] <;> linarith [q.2.2.1, q.2.2.2]
  have h0 : ∀ a, bandMap d (a, 0) = d' (a, 1) := fun a => by simp [bandMap, d']
  have h1 : ∀ a, bandMap d (a, 1) = d (a, 1) := fun a => by norm_num [bandMap]
  have hdd : ∀ a b, d (a, 1) ≠ d' (b, 1) := fun a b h => by
    have h' : (1 : ℝ) = -1 := congrArg Prod.snd (hd.injective h)
    norm_num at h'
  refine (exists_seifertFibration_attach hNo hP SP (isEmbedding_bandMap hd) SB hlev
    (J := univ) isOpen_univ ?_ (fun _ _ => trivial) (fun q _ => hend q) ?_ ?_).elim
      fun S _ => ⟨S⟩
  · rw [hN]
    refine Subset.antisymm (union_subset_union_right _ fun y hy => ?_)
      (union_subset subset_union_left ?_)
    · obtain ⟨q, hq⟩ := image_Ioo_subset_range_bandMap hy
      exact ⟨q, trivial, hq⟩
    rintro _ ⟨q, -, rfl⟩
    by_cases hq : q.2 = 0 ∨ q.2 = 1
    · exact .inl ((hend q).2 hq)
    · push Not at hq
      exact .inr ⟨_, ⟨by linarith [q.2.2.1.lt_of_ne fun h => hq.1 (Subtype.ext h.symm)],
        by linarith [q.2.2.2.lt_of_ne fun h => hq.2 (Subtype.ext h)]⟩, rfl⟩
  · rintro x ⟨a, t⟩ hx
    obtain rfl | rfl := (hend (a, t)).1 (hx ▸ x.2)
    · refine (mem_boundary_bandMap hd' hd1' x (hx.trans (h0 a))).imp id fun h =>
        mem_of_superset h (preimage_mono ?_)
      rintro _ ⟨⟨b, s⟩, rfl⟩
      exact ⟨(b, unitInterval.symm s), by simp [bandMap, d']; ring_nf⟩
    · exact mem_boundary_bandMap hd hd1 x (hx.trans (h1 a))
  · rintro x y ⟨a, t⟩ ⟨b, t'⟩ hx hy
    obtain rfl | rfl := (hend (a, t)).1 (hx ▸ x.2) <;>
      obtain rfl | rfl := (hend (b, t')).1 (hy ▸ y.2)
    · rw [hr₀ x y a b (hx.trans (h0 a)) (hy.trans (h0 b)), hB₀]
    · refine iff_of_false (fun h => ?_) fun h => zero_ne_one (hlev _ _ h)
      obtain ⟨c, hc⟩ := hs₀ x y a (hx.trans (h0 a)) (SP.fibres.symm h)
      exact hdd b c ((h1 b).symm.trans (hy.symm.trans hc))
    · refine iff_of_false (fun h => ?_) fun h => one_ne_zero (hlev _ _ h)
      obtain ⟨c, hc⟩ := hs₁ x y a (hx.trans (h1 a)) (SP.fibres.symm h)
      exact hdd c b (hc.symm.trans (hy.trans (h0 b)))
    · rw [hr₁ x y a b (hx.trans (h1 a)) (hy.trans (h1 b)), hB₁]

/-- One side of a band between two pieces: the piece and the band without its other end. -/
private theorem exists_seifertFibration_side [T2Space M] (hNo : IsOrientableManifold N)
    (hP : IsCompact P) (hQ : IsCompact Q) (hPQ : Disjoint P Q)
    {κ : (Circle × Circle) × I → M} (hκ : IsEmbedding κ) (hN : N = P ∪ Q ∪ range κ)
    {i j : I} (hij : ∀ t : I, t ≠ j → (t = 0 ∨ t = 1 ↔ t = i))
    (hκP : ∀ q, κ q ∈ P ↔ q.2 = i) (hκQ : ∀ q, κ q ∈ Q ↔ q.2 = j)
    (SP : SeifertFibration P) (SB : SeifertFibration ((Circle × Circle) × I))
    (hlev : ∀ x y, SB.fibres.r x y → x.2 = y.2)
    (hbd : ∀ (x : P) q, (x : M) = κ q → x ∈ TopManifold.boundary 3 P ∧
      Subtype.val ⁻¹' range κ ∈ 𝓝[TopManifold.boundary 3 P] x)
    (hagree : ∀ (x y : P) a b, (x : M) = κ (a, i) → (y : M) = κ (b, i) →
      (SP.fibres.r x y ↔ SB.fibres.r (a, i) (b, i))) :
    ∃ S : SeifertFibration ↥(Subtype.val ⁻¹' Qᶜ : Set N),
      (∀ (a b : ↥(Subtype.val ⁻¹' Qᶜ : Set N)) q q', ((a : N) : M) = κ q → ((b : N) : M) = κ q' →
        (S.fibres.r a b ↔ SB.fibres.r q q')) ∧
      ∀ a b, S.fibres.r a b → ((a : N) : M) ∈ P → ((b : N) : M) ∈ P := by
  set O : Set N := Subtype.val ⁻¹' Qᶜ
  have hO : IsOpen O := hQ.isClosed.isOpen_compl.preimage continuous_subtype_val
  let ε : O ≃ₜ ↥(N ∩ Qᶜ) :=
    { toFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
      invFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine (exists_seifertFibration_attach ((hNo.of_isOpen hO).of_homeomorph ε) hP SP hκ SB hlev
    (J := {j}ᶜ) isClosed_singleton.isOpen_compl ?_ (fun q hq hqj => hq.2 ((hκQ q).2 hqj))
    (fun q hq => (hκP q).trans (hij q.2 hq).symm) hbd ?_).elim fun S hS =>
      ⟨S.map ε.symm, fun a b q q' ha hb => hS.1 (ε a) (ε b) q q' ha hb,
        fun a b h => hS.2 (ε a) (ε b) h⟩
  · ext y
    constructor
    · rintro ⟨hy, hyQ⟩
      rcases hN.subset hy with (h | h) | ⟨q, rfl⟩
      exacts [.inl h, absurd h hyQ, .inr ⟨q, fun hq => hyQ ((hκQ q).2 hq), rfl⟩]
    · rintro (h | ⟨q, hq, rfl⟩)
      · exact ⟨hN.symm.subset (.inl (.inl h)), disjoint_left.1 hPQ h⟩
      · exact ⟨hN.symm.subset (.inr (mem_range_self q)), fun h => hq ((hκQ q).1 h)⟩
  · rintro x y ⟨a, t⟩ ⟨b, t'⟩ hx hy
    obtain rfl : t = i := (hκP (a, t)).1 (hx ▸ x.2)
    obtain rfl : t' = t := (hκP (b, t')).1 (hy ▸ y.2)
    exact hagree x y a b hx hy

/-- **Two pieces.** Two disjoint Seifert fibred pieces and a band between them make a Seifert
fibred space when one loop has the slope of the fibres on both ends. -/
theorem nonempty_seifertFibration_band [T2Space M] (hd : IsOpenEmbedding d)
    (hN : N = P ∪ Q ∪ d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) (hNo : IsOrientableManifold N)
    (hP : IsCompact P) (hQ : IsCompact Q) (hPQ : Disjoint P Q)
    (hdP : ∀ a t, t ∈ Ioo (-2 : ℝ) 2 → (d (a, t) ∈ P ↔ 1 ≤ t))
    (hdQ : ∀ a t, t ∈ Ioo (-2 : ℝ) 2 → (d (a, t) ∈ Q ↔ t ≤ -1))
    (SP : SeifertFibration P) (SQ : SeifertFibration Q) (γ : C(Circle, Circle × Circle))
    (hγP : ∀ f : Circle → P, (∀ z, (f z : M) = d (γ z, 1)) → HasSlope SP f)
    (hγQ : ∀ f : Circle → Q, (∀ z, (f z : M) = d (γ z, -1)) → HasSlope SQ f) :
    Nonempty (SeifertFibration N) := by
  let d' : (Circle × Circle) × ℝ → M := fun p => d (p.1, -p.2)
  have hd' : IsOpenEmbedding d' :=
    hd.comp (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)
  have hd1 : ∀ a t, t ∈ Ioo (0 : ℝ) 2 → (d (a, t) ∈ P ↔ 1 ≤ t) := fun a t ht =>
    hdP a t ⟨by linarith [ht.1], ht.2⟩
  have hd1' : ∀ a t, t ∈ Ioo (0 : ℝ) 2 → (d' (a, t) ∈ Q ↔ 1 ≤ t) := fun a t ht => by
    rw [hdQ a (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    exact neg_le_neg_iff
  obtain ⟨h₁, hr₁, -, hc₁⟩ := exists_coordinates_collar_end hd hP hd1 SP γ hγP
  obtain ⟨h₀, hr₀, -, hc₀⟩ := exists_coordinates_collar_end hd' hQ hd1' SQ γ hγQ
  obtain ⟨SB, hlev, hB₀, hB₁⟩ := exists_bandFibration h₀ h₁ γ hc₀ hc₁
  have hκP : ∀ q : (Circle × Circle) × I, bandMap d q ∈ P ↔ q.2 = 1 := fun q => by
    rw [bandMap, hdP _ _ ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩]
    refine ⟨fun h => Subtype.ext ?_, fun h => by norm_num [h]⟩
    simp only [Icc.coe_one]
    linarith [q.2.2.2]
  have hκQ : ∀ q : (Circle × Circle) × I, bandMap d q ∈ Q ↔ q.2 = 0 := fun q => by
    rw [bandMap, hdQ _ _ ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩]
    refine ⟨fun h => Subtype.ext ?_, fun h => by simp [h]⟩
    simp only [Icc.coe_zero]
    linarith [q.2.2.1]
  have h0 : ∀ a, bandMap d (a, 0) = d' (a, 1) := fun a => by simp [bandMap, d']
  have h1 : ∀ a, bandMap d (a, 1) = d (a, 1) := fun a => by norm_num [bandMap]
  have hrange : N = P ∪ Q ∪ range (bandMap d) := by
    rw [hN]
    refine Subset.antisymm (union_subset_union_right _ image_Ioo_subset_range_bandMap)
      (union_subset subset_union_left ?_)
    rintro _ ⟨q, rfl⟩
    by_cases hq1 : q.2 = 1
    · exact .inl (.inl ((hκP q).2 hq1))
    by_cases hq0 : q.2 = 0
    · exact .inl (.inr ((hκQ q).2 hq0))
    exact .inr ⟨_, ⟨by linarith [q.2.2.1.lt_of_ne fun h => hq0 (Subtype.ext h.symm)],
      by linarith [q.2.2.2.lt_of_ne fun h => hq1 (Subtype.ext h)]⟩, rfl⟩
  obtain ⟨SU, hU, hUsat⟩ := exists_seifertFibration_side hNo hP hQ hPQ
    (isEmbedding_bandMap hd) hrange (i := 1) (j := 0)
    (fun t ht => or_iff_right ht) hκP hκQ SP SB hlev
    (fun x q hx => by
      obtain ⟨a, t⟩ := q
      obtain rfl : t = 1 := (hκP (a, t)).1 (hx ▸ x.2)
      exact mem_boundary_bandMap hd hd1 x (hx.trans (h1 a)))
    (fun x y a b hx hy => by rw [hr₁ x y a b (hx.trans (h1 a)) (hy.trans (h1 b)), hB₁])
  obtain ⟨SV, hV, hVsat⟩ := exists_seifertFibration_side hNo hQ hP hPQ.symm
    (isEmbedding_bandMap hd) (hrange.trans (by rw [union_comm P Q])) (i := 0) (j := 1)
    (fun t ht => or_iff_left ht) hκQ hκP SQ SB hlev
    (fun x q hx => by
      obtain ⟨a, t⟩ := q
      obtain rfl : t = 0 := (hκQ (a, t)).1 (hx ▸ x.2)
      refine (mem_boundary_bandMap hd' hd1' x (hx.trans (h0 a))).imp id fun h =>
        mem_of_superset h (preimage_mono ?_)
      rintro _ ⟨⟨b, s⟩, rfl⟩
      exact ⟨(b, unitInterval.symm s), by simp [bandMap, d']; ring_nf⟩)
    (fun x y a b hx hy => by rw [hr₀ x y a b (hx.trans (h0 a)) (hy.trans (h0 b)), hB₀])
  refine (exists_seifertFibration_openUnion hNo
    (A := Subtype.val ⁻¹' Qᶜ) (B := Subtype.val ⁻¹' Pᶜ)
    (hQ.isClosed.isOpen_compl.preimage continuous_subtype_val)
    (hP.isClosed.isOpen_compl.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => (em ((y : M) ∈ Q)).elim
      (fun h => .inr (disjoint_right.1 hPQ h)) .inl)
    SU SV (fun x y x' y' hx hy => ?_)
    (fun a b ha hab hb => ha (hUsat b a (SU.fibres.symm hab) hb))
    fun a b ha hab hb => ha (hVsat b a (SV.fibres.symm hab) hb)).elim fun S _ => ⟨S⟩
  have hband : ∀ w : N, (w : M) ∉ Q → (w : M) ∉ P → ∃ q, (w : M) = bandMap d q :=
    fun w hQw hPw => by
      rcases hrange.subset w.2 with (h | h) | ⟨q, hq⟩
      exacts [absurd h hPw, absurd h hQw, ⟨q, hq.symm⟩]
  obtain ⟨q, hq⟩ := hband x x.2 fun h => x'.2 (by rwa [← hx])
  obtain ⟨q', hq'⟩ := hband y y.2 fun h => y'.2 (by rwa [← hy])
  rw [hU x y q q' hq hq', hV x' y' q q' (hx ▸ hq) (hy ▸ hq')]

end NormalSurfaces.TorusUniqueness
