import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Sets.Opens

/-!
# The parts of a gluing of tetrahedra

A set of tetrahedra closed under the face gluings is a gluing, and the simplices of a gluing are
those of the part and of the complementary part together. A triangulation of `M` restricts to
every open and closed part of `M`: each truncated tetrahedron is connected, so its image lies in
the part or outside it.

## Main definitions

* `Canon.TetrahedralGluing.restrict`: a part of a gluing;
* `Canon.TetrahedralGluing.edgeSplit` and its analogues for the other simplices;
* `Canon.GluedTriangulation.restrict`: the triangulation of an open and closed part.
-/

noncomputable section

open Set Topology TopologicalSpace Function

namespace Canon

/-- If a type with a relation is the disjoint union of two parts which no relation joins, then so
is its quotient. -/
theorem bijective_sumElim_quotMap {α α₁ α₂ : Type*} {r : α → α → Prop} {r₁ : α₁ → α₁ → Prop}
    {r₂ : α₂ → α₂ → Prop} {f₁ : α₁ → α} {f₂ : α₂ → α} (h₁ : ∀ a b, r₁ a b ↔ r (f₁ a) (f₁ b))
    (h₂ : ∀ a b, r₂ a b ↔ r (f₂ a) (f₂ b)) (h₁₂ : ∀ a b, ¬ r (f₁ a) (f₂ b))
    (h₂₁ : ∀ a b, ¬ r (f₂ a) (f₁ b)) (hf : Bijective (Sum.elim f₁ f₂)) :
    Bijective (Sum.elim (Quot.map f₁ fun a b => (h₁ a b).1) (Quot.map f₂ fun a b => (h₂ a b).1)) := by
  let e := Equiv.ofBijective _ hf
  let g : Quot r → Quot r₁ ⊕ Quot r₂ :=
    Quot.lift (fun a => (e.symm a).map (Quot.mk r₁) (Quot.mk r₂)) fun a b hab => by
      obtain ⟨u, rfl⟩ := e.surjective a
      obtain ⟨v, rfl⟩ := e.surjective b
      rw [e.symm_apply_apply, e.symm_apply_apply]
      rcases u with u | u <;> rcases v with v | v
      · exact congrArg Sum.inl (Quot.sound ((h₁ u v).2 hab))
      · exact (h₁₂ u v hab).elim
      · exact (h₂₁ u v hab).elim
      · exact congrArg Sum.inr (Quot.sound ((h₂ u v).2 hab))
  refine ⟨LeftInverse.injective (g := g) ?_, fun x => ?_⟩
  · rintro (⟨⟨a⟩⟩ | ⟨⟨a⟩⟩)
    · show (e.symm (e (Sum.inl a))).map _ _ = _
      rw [e.symm_apply_apply]; rfl
    · show (e.symm (e (Sum.inr a))).map _ _ = _
      rw [e.symm_apply_apply]; rfl
  · induction x using Quot.ind with
    | mk a => obtain ⟨u | u, rfl⟩ := hf.2 a; exacts
      [⟨.inl (Quot.mk _ u), rfl⟩, ⟨.inr (Quot.mk _ u), rfl⟩]

namespace TetrahedralGluing

variable (T : TetrahedralGluing) (p q : T.Tetrahedron → Prop)
  (hp : ∀ f, p (T.partner f).1 ↔ p f.1) (hq : ∀ f, q (T.partner f).1 ↔ q f.1)
  (hpq : ∀ t, q t ↔ ¬ p t)

/-- The part of a gluing formed by a set of tetrahedra that the face gluings respect. -/
@[reducible]
def restrict : TetrahedralGluing where
  Tetrahedron := {t // p t}
  fintype := Fintype.ofFinite _
  partner f := (⟨(T.partner (f.1, f.2)).1, (hp _).2 f.1.2⟩, (T.partner (f.1, f.2)).2)
  vertexMap f := T.vertexMap (f.1, f.2)
  partner_partner f := Prod.ext (Subtype.ext (congrArg Prod.fst (T.partner_partner (f.1, f.2))))
    (congrArg Prod.snd (T.partner_partner (f.1.1, f.2)) :)
  partner_ne f h := T.partner_ne (f.1, f.2) <| Prod.ext
    (congrArg (fun g : {t // p t} × Fin 4 => (g.1 : T.Tetrahedron)) h) (congrArg Prod.snd h :)
  vertexMap_opposite _ := T.vertexMap_opposite _
  vertexMap_partner f := T.vertexMap_partner (f.1.1, f.2)
  IsIdealCorner t := T.IsIdealCorner t
  isIdealCorner_glue f := T.isIdealCorner_glue (f.1, f.2)

include hpq in
/-- Pairs of a tetrahedron of either part and anything are pairs of a tetrahedron and that. -/
theorem bijective_sumElim_restrict (X : Type*) :
    Bijective (Sum.elim (Prod.map Subtype.val id : {t // p t} × X → T.Tetrahedron × X)
      (Prod.map Subtype.val id : {t // q t} × X → T.Tetrahedron × X)) := by
  refine ⟨(Subtype.val_injective.prodMap injective_id).sumElim
    (Subtype.val_injective.prodMap injective_id) fun a b h => ?_, fun ⟨t, x⟩ => ?_⟩
  · exact (hpq _).1 b.1.2 (Eq.subst (motive := p) (congrArg Prod.fst h) a.1.2)
  · by_cases h : p t
    exacts [⟨.inl (⟨t, h⟩, x), rfl⟩, ⟨.inr (⟨t, (hpq t).2 h⟩, x), rfl⟩]

/-- The tetrahedra are those of the two parts. -/
def tetrahedronSplit : (T.restrict p hp).Tetrahedron ⊕ (T.restrict q hq).Tetrahedron ≃ T.Tetrahedron :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val)
    ⟨Subtype.val_injective.sumElim Subtype.val_injective fun a b h => (hpq _).1 b.2 (h ▸ a.2),
      fun t => (em (p t)).elim (fun h => ⟨.inl ⟨t, h⟩, rfl⟩) fun h => ⟨.inr ⟨t, (hpq t).2 h⟩, rfl⟩⟩

/-- An edge of a part, as an edge of the gluing. -/
def edgeIncl : (T.restrict p hp).Edge → T.Edge :=
  Quot.map (Prod.map Subtype.val id) fun _ _ ⟨i, hi, h, h'⟩ =>
    ⟨i, hi, congrArg Subtype.val h, h'⟩

/-- A face of a part, as a face of the gluing. -/
def faceIncl : (T.restrict p hp).Face → T.Face :=
  Quot.map (Prod.map Subtype.val id) fun _ _ h => h ▸ rfl

/-- A vertex of a part, as a vertex of the gluing. -/
def vertexIncl : (T.restrict p hp).Vertex → T.Vertex :=
  Quot.map (Prod.map Subtype.val id) fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h ▸ rfl⟩

include hp hq hpq in
theorem bijective_edgeIncl : Bijective (Sum.elim (T.edgeIncl p hp) (T.edgeIncl q hq)) := by
  refine bijective_sumElim_quotMap (r := T.EdgeRel) (fun a b => ?_) (fun a b => ?_)
    (fun a b h => ?_) (fun a b h => ?_) (T.bijective_sumElim_restrict p q hpq _)
  · exact exists_congr fun i => and_congr_right' (and_congr_left' Subtype.ext_iff)
  · exact exists_congr fun i => and_congr_right' (and_congr_left' Subtype.ext_iff)
  · obtain ⟨i, -, h, -⟩ := h
    exact (hpq _).1 ((hq _).1 (Eq.subst (motive := q) h b.1.2)) a.1.2
  · obtain ⟨i, -, h, -⟩ := h
    exact (hpq _).1 a.1.2 ((hp _).1 (Eq.subst (motive := p) h b.1.2))

include hp hq hpq in
theorem bijective_faceIncl : Bijective (Sum.elim (T.faceIncl p hp) (T.faceIncl q hq)) := by
  refine bijective_sumElim_quotMap (r := fun f g => g = T.partner f) (fun a b => ?_)
    (fun a b => ?_) (fun a b h => ?_) (fun a b h => ?_) (T.bijective_sumElim_restrict p q hpq _)
  · exact ⟨fun h => h ▸ rfl, fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)⟩
  · exact ⟨fun h => h ▸ rfl, fun h => Prod.ext (Subtype.ext (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)⟩
  · exact (hpq _).1 ((hq _).1 (Eq.subst (motive := q) (congrArg Prod.fst h) b.1.2)) a.1.2
  · exact (hpq _).1 a.1.2 ((hp _).1 (Eq.subst (motive := p) (congrArg Prod.fst h) b.1.2))

include hp hq hpq in
theorem bijective_vertexIncl : Bijective (Sum.elim (T.vertexIncl p hp) (T.vertexIncl q hq)) := by
  refine bijective_sumElim_quotMap (r := T.VertexRel) (fun a b => ?_) (fun a b => ?_)
    (fun a b h => ?_) (fun a b h => ?_) (T.bijective_sumElim_restrict p q hpq _)
  · exact exists_congr fun i => and_congr_right' ⟨fun h => h ▸ rfl, fun h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)⟩
  · exact exists_congr fun i => and_congr_right' ⟨fun h => h ▸ rfl, fun h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)⟩
  · obtain ⟨i, -, h⟩ := h
    have h' : b.1.1 = (T.partner (a.1.1, i)).1 := congrArg Prod.fst h
    exact (hpq _).1 ((hq _).1 (Eq.subst (motive := q) h' b.1.2)) a.1.2
  · obtain ⟨i, -, h⟩ := h
    have h' : b.1.1 = (T.partner (a.1.1, i)).1 := congrArg Prod.fst h
    exact (hpq _).1 a.1.2 ((hp _).1 (Eq.subst (motive := p) h' b.1.2))

/-- The edges are those of the two parts. -/
def edgeSplit : (T.restrict p hp).Edge ⊕ (T.restrict q hq).Edge ≃ T.Edge :=
  Equiv.ofBijective _ (T.bijective_edgeIncl p q hp hq hpq)

/-- The faces are those of the two parts. -/
def faceSplit : (T.restrict p hp).Face ⊕ (T.restrict q hq).Face ≃ T.Face :=
  Equiv.ofBijective _ (T.bijective_faceIncl p q hp hq hpq)

theorem isIdeal_vertexIncl_iff (x : (T.restrict p hp).Vertex) :
    (T.vertexIncl p hp x).IsIdeal ↔ x.IsIdeal := by
  induction x using Quot.ind with
  | mk a =>
    show (T.vertex a.1 a.2).IsIdeal ↔ ((T.restrict p hp).vertex a.1 a.2).IsIdeal
    rw [T.isIdeal_vertex_iff, (T.restrict p hp).isIdeal_vertex_iff]

/-- The interior vertices are those of the two parts. -/
def interiorVertexSplit :
    (T.restrict p hp).InteriorVertex ⊕ (T.restrict q hq).InteriorVertex ≃ T.InteriorVertex :=
  ((Equiv.subtypeEquivRight fun x => not_congr (T.isIdeal_vertexIncl_iff p hp x).symm).sumCongr
    (Equiv.subtypeEquivRight fun x => not_congr (T.isIdeal_vertexIncl_iff q hq x).symm)).trans
  ((Equiv.subtypeSum
      (p := fun x => ¬ (Sum.elim (T.vertexIncl p hp) (T.vertexIncl q hq) x).IsIdeal)).symm.trans
    ((Equiv.ofBijective _ (T.bijective_vertexIncl p q hp hq hpq)).subtypeEquiv fun _ => Iff.rfl))

/-- A piece of a part, as a piece of the gluing. -/
def pieceIncl (a : (T.restrict p hp).TruncatedPieces) : T.TruncatedPieces :=
  ⟨⟨a.1.1.1, a.1.2⟩, a.2⟩

theorem pointRel_pieceIncl_iff (a b : (T.restrict p hp).TruncatedPieces) :
    (T.restrict p hp).PointRel a b ↔ T.PointRel (T.pieceIncl p hp a) (T.pieceIncl p hp b) :=
  exists_congr fun _ => and_congr_right' (and_congr_left' Subtype.ext_iff)

/-- The glued space of a part, mapped to that of the gluing. -/
def spaceIncl : (T.restrict p hp).GluedSpace → T.GluedSpace :=
  Quot.map (T.pieceIncl p hp) fun a b => (T.pointRel_pieceIncl_iff p hp a b).1

theorem continuous_spaceIncl : Continuous (T.spaceIncl p hp) := by
  refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
  have h : Continuous fun s : Σ _ : {t // p t}, stdSimplex ℝ (Fin 4) =>
      (⟨s.1.1, s.2⟩ : Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4)) :=
    continuous_sigma fun i =>
      (continuous_sigmaMk (σ := fun _ : T.Tetrahedron => stdSimplex ℝ (Fin 4))
      (i := i.1) :)
  exact (h.comp continuous_subtype_val).subtype_mk _

include hp hq hpq in
theorem bijective_spaceIncl : Bijective (Sum.elim (T.spaceIncl p hp) (T.spaceIncl q hq)) := by
  refine bijective_sumElim_quotMap (r := T.PointRel) (T.pointRel_pieceIncl_iff p hp)
    (T.pointRel_pieceIncl_iff q hq) (fun a b h => ?_) (fun a b h => ?_) ⟨?_, fun a => ?_⟩
  · obtain ⟨i, -, h, -⟩ := h
    exact (hpq _).1 ((hq _).1 (Eq.subst (motive := q) h b.1.1.2)) a.1.1.2
  · obtain ⟨i, -, h, -⟩ := h
    exact (hpq _).1 a.1.1.2 ((hp _).1 (Eq.subst (motive := p) h b.1.1.2))
  · refine Injective.sumElim (fun a b h => ?_) (fun a b h => ?_) fun a b h => ?_
    · obtain ⟨⟨⟨t, ht⟩, x⟩, hx⟩ := a
      obtain ⟨⟨⟨t', ht'⟩, x'⟩, hx'⟩ := b
      cases h
      rfl
    · obtain ⟨⟨⟨t, ht⟩, x⟩, hx⟩ := a
      obtain ⟨⟨⟨t', ht'⟩, x'⟩, hx'⟩ := b
      cases h
      rfl
    · exact (hpq _).1 b.1.1.2
        (Eq.subst (motive := p) (congrArg (fun c : T.TruncatedPieces => c.1.1) h) a.1.1.2)
  · by_cases h : p a.1.1
    · exact ⟨.inl ⟨⟨⟨a.1.1, h⟩, a.1.2⟩, a.2⟩, rfl⟩
    · exact ⟨.inr ⟨⟨⟨a.1.1, (hpq _).2 h⟩, a.1.2⟩, a.2⟩, rfl⟩

/-- The barycentre of a tetrahedron. -/
def barycentre (t : T.Tetrahedron) : T.TruncatedPieces :=
  ⟨⟨t, ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩⟩,
    fun _ _ => show (1 / 4 : ℝ) ≤ 2 / 3 by norm_num⟩

end TetrahedralGluing

namespace GluedTriangulation

open TetrahedralGluing (barycentre)

variable {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M) (U : Opens M)
  (hU : IsClosed (U : Set M))

/-- A tetrahedron lies in `U` when its barycentre does. -/
def MapsInto (t : T.Tetrahedron) : Prop :=
  T.homeomorph (Quot.mk _ (barycentre _ t)) ∈ U

include hU in
/-- A truncated tetrahedron lies in an open and closed part or misses it. -/
theorem mapsInto_iff (a : T.TruncatedPieces) :
    T.MapsInto U a.1.1 ↔ T.homeomorph (Quot.mk _ a) ∈ U := by
  let K : Set (Fin 4 → ℝ) := stdSimplex ℝ (Fin 4) ∩ {x | T.IsUntruncated a.1.1 x}
  have hK : Convex ℝ K := by
    refine (convex_stdSimplex ℝ (Fin 4)).inter fun x hx y hy s t hs ht hst v hv => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc s * x v + t * y v ≤ s * (2 / 3) + t * (2 / 3) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx v hv) hs)
            (mul_le_mul_of_nonneg_left (hy v hv) ht)
      _ = 2 / 3 := by rw [← add_mul, hst, one_mul]
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK.isPreconnected
  let g : K → M := fun x => T.homeomorph (Quot.mk _ ⟨⟨a.1.1, ⟨x.1, x.2.1⟩⟩, x.2.2⟩)
  have hg : Continuous g := T.homeomorph.continuous.comp <| continuous_quot_mk.comp <|
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hc : IsClopen (g ⁻¹' U) := ⟨hU.preimage hg, U.isOpen.preimage hg⟩
  let x₀ : K := ⟨(barycentre _ a.1.1).1.2, (barycentre _ a.1.1).1.2.2, (barycentre _ a.1.1).2⟩
  let x₁ : K := ⟨a.1.2, a.1.2.2, a.2⟩
  show x₀ ∈ g ⁻¹' U ↔ x₁ ∈ g ⁻¹' U
  rcases isClopen_iff.1 hc with h | h <;> simp [h]

include hU in
/-- Glued tetrahedra lie in the same open and closed part. -/
theorem mapsInto_partner (f : T.Tetrahedron × Fin 4) :
    T.MapsInto U (T.partner f).1 ↔ T.MapsInto U f.1 := by
  classical
  let x : Fin 4 → ℝ := fun v => if v = f.2 then 0 else 1 / 3
  have hx : ∀ v, 0 ≤ x v ∧ x v ≤ 2 / 3 := fun v => by
    dsimp only [x]; split_ifs <;> norm_num
  have hsum : ∀ i : Fin 4, ∑ v, (if v = i then 0 else (1 / 3 : ℝ)) = 1 := fun i => by
    fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  let a : T.TruncatedPieces :=
    ⟨⟨f.1, ⟨x, fun v => (hx v).1, hsum _⟩⟩, fun v _ => (hx v).2⟩
  let b : T.TruncatedPieces :=
    ⟨⟨(T.partner f).1, ⟨x ∘ (T.vertexMap f).symm, fun v => (hx _).1,
      (Equiv.sum_comp (T.vertexMap f).symm x).trans (hsum _)⟩⟩, fun v _ => (hx _).2⟩
  have hab : T.PointRel a b := ⟨f.2, if_pos rfl, rfl, fun v => by
    show x ((T.vertexMap f).symm (T.vertexMap f v)) = x v
    rw [Equiv.symm_apply_apply]⟩
  have h : (Quot.mk _ a : T.GluedSpace) = Quot.mk _ b := Quot.sound hab
  have hiff : T.homeomorph (Quot.mk _ b) ∈ U ↔ T.homeomorph (Quot.mk _ a) ∈ U := by rw [h]
  exact (T.mapsInto_iff U hU b).trans (hiff.trans (T.mapsInto_iff U hU a).symm)

/-- The part of the gluing which lies in `U`. -/
abbrev partGluing : TetrahedralGluing :=
  T.toTetrahedralGluing.restrict (T.MapsInto U) (T.mapsInto_partner U hU)

/-- The homeomorphism of the glued space of a part of the gluing with the part of `M`. -/
theorem exists_homeomorph_part [T2Space M] :
    ∃ e : (T.partGluing U hU).GluedSpace ≃ₜ U,
      ∀ x, (e x : M) = T.homeomorph (T.spaceIncl _ (T.mapsInto_partner U hU) x) := by
  have hmem : ∀ x, T.homeomorph (T.spaceIncl _ (T.mapsInto_partner U hU) x) ∈ U := by
    intro x
    induction x using Quot.ind with
    | mk a => exact (T.mapsInto_iff U hU (T.pieceIncl _ (T.mapsInto_partner U hU) a)).1 a.1.1.2
  let q : T.Tetrahedron → Prop := fun t => ¬ T.MapsInto U t
  have hb := T.bijective_spaceIncl (T.MapsInto U) q (T.mapsInto_partner U hU)
    (fun f => not_congr (T.mapsInto_partner U hU f)) fun _ => Iff.rfl
  let g : (T.partGluing U hU).GluedSpace → U := fun x => ⟨_, hmem x⟩
  have hg : Bijective g := by
    refine ⟨fun x y h => Sum.inl_injective (hb.1 (T.homeomorph.injective (congrArg Subtype.val h))),
      fun y => ?_⟩
    obtain ⟨z | z, hz⟩ := hb.2 (T.homeomorph.symm y)
    · exact ⟨z, Subtype.ext ((congrArg T.homeomorph hz).trans (T.homeomorph.apply_symm_apply _))⟩
    · induction z using Quot.ind with
      | mk a =>
        refine absurd ((T.mapsInto_iff U hU (T.pieceIncl q _ a)).2 ?_) a.1.1.2
        have := congrArg T.homeomorph hz
        rw [T.homeomorph.apply_symm_apply] at this
        exact this ▸ y.2
  have := (T.partGluing U hU).compactSpace_gluedSpace
  exact ⟨((T.homeomorph.continuous.comp (T.continuous_spaceIncl _ _)).subtype_mk
    hmem).homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg), fun _ => rfl⟩

/-- The triangulation of an open and closed part of `M`. -/
@[reducible]
def restrict [T2Space M] : GluedTriangulation U :=
  { T.partGluing U hU with
    boundaryHomeomorph := by
      refine ⟨Classical.choose (T.exists_homeomorph_part U hU),
        T.boundaryHomeomorph.2.1.of_isOpenEmbedding U.isOpen.isOpenEmbedding_subtypeVal, ?_⟩
      set e := Classical.choose (T.exists_homeomorph_part U hU)
      have he := Classical.choose_spec (T.exists_homeomorph_part U hU)
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      have hbd : ((e x : U) : M) ∈ manifoldBoundary 3 M ↔ e x ∈ manifoldBoundary 3 U :=
        mem_manifoldBoundary_iff_of_isOpenEmbedding U.isOpenEmbedding' (e x)
      rw [← hbd,
        ← T.image_truncationTriangles, he, T.homeomorph.injective.mem_set_image,
        e.injective.mem_set_image]
      constructor
      · rintro ⟨a, rfl, v, hv, hv'⟩
        exact ⟨T.pieceIncl _ (T.mapsInto_partner U hU) a, rfl, v, hv, hv'⟩
      · rintro ⟨b, hb, v, hv, hv'⟩
        have hbU : T.MapsInto U b.1.1 := (T.mapsInto_iff U hU b).2 (by rw [hb, ← he]; exact (e x).2)
        let b' : (T.partGluing U hU).TruncatedPieces := ⟨⟨⟨b.1.1, hbU⟩, b.1.2⟩, b.2⟩
        refine ⟨b', ?_, v, hv, hv'⟩
        have hbij := T.bijective_spaceIncl (T.MapsInto U) (fun t => ¬ T.MapsInto U t)
          (T.mapsInto_partner U hU) (fun f => not_congr (T.mapsInto_partner U hU f)) fun _ =>
            Iff.rfl
        exact Sum.inl_injective (hbij.1 hb) }

end GluedTriangulation

end Canon

end
