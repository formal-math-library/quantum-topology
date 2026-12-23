/-
The class step for two surfaces with one spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutClosure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutReach
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.ClassValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SpineTransport

/-!
# The class step along a spine

A triangulated surface whose closure is a sphere, cut along a full spine of that sphere, is the
image of a disc in the way the class step asks for: consecutive sides of the rim do not turn back,
a side beside a disc occurs once, the circles lie on the rim and the faces are the subsets of the
images of the triangles.  So the value of a band passes between two surfaces with a map of such
spines that keeps the labels and the points.

## Main results

* `IsCutRim.cutBelow_ne_of_sides`, `IsCutRim.exists_side_once`: the sides of the rim.
* `IsCutRim.mem_faces_iff_cutTriangles`, `IsCutRim.exists_side_outCollar`: faces and circles.
* `IsCutRim.map_cutRimList_map_spine`: the rims of equal spines have one word.
* `hasBandValue_of_isotopic_spineMap`: the class step for two surfaces with isotopic spines.
* `hasBandValue_of_spineMap`: the class step for two surfaces with one spine.
-/

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StateSum StringNet PreAbstractSimplicialComplex
open TuraevViro BordismB TriangulationB AbstractSimplicialComplex
open Set TuraevViro.Surfaces
open scoped Manifold

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

open scoped Classical

namespace IsCutRim

section Map

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}
  {j : Rm → D} {ν : Equiv.Perm Rm} [Finite Rm] (h : IsCutRim M A Γ j ν)

/-- The ends of a side of the rim lie over the ends of its dart. -/
theorem cutBelow_rim_ends (b : Rm) :
    h.cutBelow (h.cutMap.vert (.inr (ν b))) = M.vert (j b) ∧
      h.cutBelow (h.cutMap.vert (.inr b)) = M.vert (M.flip (j b)) :=
  ⟨by rw [← h.vert_inl_rim, cutBelow_vert, cutProj_inl], by rw [cutBelow_vert, cutProj_inr]⟩

/-- The ends of a spine dart are those of a side of the rim, in one of the two orders. -/
theorem exists_side_of_dart [DecidableEq V] (hf : IsFullSpine M A Γ) (hs : IsSphereSpine M A Γ)
    (b₀ : Rm) {d : D}
    (hd : M.edge d ∈ Γ) : ∃ q ∈ sides (h.cutRimList b₀),
      ({h.cutBelow q.1, h.cutBelow q.2} : Finset V) = {M.vert d, M.vert (M.flip d)} := by
  rcases hf.face_or d hd with hA | hA
  · obtain ⟨b, rfl⟩ := h.mem_range.2 ⟨hA, hd⟩
    exact ⟨_, (h.mem_sides_cutRimList hs).2 ⟨b, rfl⟩, by
      rw [(h.cutBelow_rim_ends b).1, (h.cutBelow_rim_ends b).2]⟩
  · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨hA, by rwa [M.edge_flip_eq]⟩
    exact ⟨_, (h.mem_sides_cutRimList hs).2 ⟨b, rfl⟩, by
      rw [(h.cutBelow_rim_ends b).1, (h.cutBelow_rim_ends b).2, hb, M.flip_flip,
        Finset.pair_comm]⟩

/-- **Consecutive sides of the rim do not turn back**: no vertex of the spine has one dart on
it. -/
theorem cutBelow_ne_of_sides (hf : IsFullSpine M A Γ) (hs : IsSphereSpine M A Γ) (b₀ : Rm)
    {a b c} (hab : (a, b) ∈ sides (h.cutRimList b₀)) (hbc : (b, c) ∈ sides (h.cutRimList b₀)) :
    h.cutBelow a ≠ h.cutBelow c := by
  obtain ⟨x, hx⟩ := (h.mem_sides_cutRimList hs).1 hab
  obtain ⟨y, hy⟩ := (h.mem_sides_cutRimList hs).1 hbc
  simp only [Prod.mk.injEq] at hx hy
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨hxy, rfl⟩ := hy
  obtain rfl : x = ν y := h.vert_inr_injective hxy
  intro e
  rw [(h.cutBelow_rim_ends (ν y)).1, (h.cutBelow_rim_ends y).2] at e
  have hv : M.vert (M.flip (j (ν y))) = M.vert (j y) :=
    (h.cutBelow_rim_ends (ν y)).2.symm.trans (h.cutBelow_rim_ends y).1
  have hd : M.flip (j (ν y)) = j y := hf.eq_of_ends _ _ hv (by rw [M.flip_flip, e])
  obtain ⟨n, hn, hmin⟩ := h.next y
  rw [hd] at hn
  obtain ⟨d', hd', hdv, hdΓ⟩ := hf.exists_ne (j y) (h.edge_rim y)
  obtain ⟨k, hk⟩ := ((M.vert_eq_iff (j y) d').1 hdv.symm).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hk
  have hper : Function.IsPeriodicPt M.rot (n + 1) (j y) := hn.symm
  rw [← hper.iterate_mod_apply] at hk
  obtain hr | hr := Nat.eq_zero_or_pos (k % (n + 1))
  · rw [hr] at hk
    exact hd' hk.symm
  · refine hmin (k % (n + 1) - 1) (by have := Nat.mod_lt k (show n + 1 > 0 by omega); omega) ?_
    rw [Nat.sub_add_cancel hr, hk]
    exact hdΓ

/-- **A side of the rim beside an outside cell occurs once.** -/
theorem exists_side_once [DecidableEq V] (hf : IsFullSpine M A Γ) (hs : IsSphereSpine M A Γ)
    (b₀ : Rm) {d : D}
    (hd : M.face d ∉ A) : ∃ q ∈ sides (h.cutRimList b₀), ∀ q' ∈ sides (h.cutRimList b₀),
      ({h.cutBelow q'.1, h.cutBelow q'.2} : Finset V) = {h.cutBelow q.1, h.cutBelow q.2} →
        q' = q := by
  have hdΓ := h.edge_mem_of_face_notMem hd
  obtain ⟨b, hb⟩ := h.mem_range.2 ⟨(hf.face_or d hdΓ).resolve_left hd, by rwa [M.edge_flip_eq]⟩
  refine ⟨_, (h.mem_sides_cutRimList hs).2 ⟨b, rfl⟩, fun q' hq' e => ?_⟩
  obtain ⟨c, rfl⟩ := (h.mem_sides_cutRimList hs).1 hq'
  simp only [(h.cutBelow_rim_ends c).1, (h.cutBelow_rim_ends c).2, (h.cutBelow_rim_ends b).1,
    (h.cutBelow_rim_ends b).2] at e
  have hc₁ : M.vert (j c) ∈ ({M.vert (j b), M.vert (M.flip (j b))} : Finset V) := e ▸ by simp
  have hc₂ : M.vert (M.flip (j c)) ∈ ({M.vert (j b), M.vert (M.flip (j b))} : Finset V) :=
    e ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
  have hne := hf.vert_flip_ne (j c)
  rcases hc₁ with h₁ | h₁
  · rw [h.injective (hf.eq_of_ends _ _ h₁ (hc₂.resolve_left fun h₂ => hne (h₂.trans h₁.symm)))]
  · have hjc : j c = d := hf.eq_of_ends _ _ (by rw [h₁, hb, M.flip_flip])
      (by rw [hc₂.resolve_right fun h₂ => hne (h₂.trans h₁.symm), hb])
    exact absurd (hjc ▸ h.face_rim c) hd

variable {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'} {A' : Set F'}
  {Γ' : Set E'} {g : D → D'} {W : Type*} {φ : V → W} {φ' : V' → W}

/-- **The rims of equal spines have one word.** -/
theorem map_cutRimList_map_spine (hg : IsSpineMap M A Γ M' A' Γ' g)
    (hA' : ∀ d, M'.edge d ∉ Γ' → M'.face d ∈ A')
    (hv : ∀ d, M.edge d ∈ Γ → φ' (M'.vert (g d)) = φ (M.vert d)) (b₀ : Rm) :
    (h.cutRimList b₀).map (φ ∘ h.cutBelow) =
      ((h.map_spine hg hA').cutRimList b₀).map (φ' ∘ (h.map_spine hg hA').cutBelow) :=
  h.map_cutRimList_eq (h.map_spine hg hA') (Equiv.refl Rm) (fun _ => rfl) (fun b => by
    rw [Equiv.refl_apply, Function.comp_apply, ← hg.flip_eq _ (h.edge_rim b)]
    exact hv _ (by rw [M.edge_flip_eq]; exact h.edge_rim b)) b₀

end Map

section Closure

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {S : DiscClosure K P v} {Γ : Set K.OrdEdge}
  {Rm : Type} [Finite Rm] {j : Rm → K.Dart} {ν : Equiv.Perm Rm}
  (h : IsCutRim S.toMap (range Sum.inl) Γ j ν)

/-- **The faces of a surface cut along a spine** are the subsets of the images of the lifted
triangles. -/
theorem mem_faces_iff_cutTriangles {s : Finset (Fin n)} :
    s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ h.cutTriangles, s ⊆ t.image h.cutBelow := by
  have himage : ∀ (x : {d // S.toMap.face d ∈ range Sum.inl}) (t : K.OrdTriangle),
      S.face x.1 = Sum.inl t → (h.cutTriangle x).image h.cutBelow = triangleVertices t :=
    fun x t hx => by
      rw [h.image_cutTriangle]
      convert (corners_eq_of_face S hx).1
      · simp only [corners]
        congr!
      · rfl
  have hcorner : ∀ {d : K.Dart} {t : K.OrdTriangle}, S.face d = Sum.inl t →
      ∃ t' ∈ h.cutTriangles, t'.image h.cutBelow = triangleVertices t := fun {d t} hd =>
    ⟨_, h.mem_cutTriangles.2 ⟨⟨d, t, hd.symm⟩, rfl⟩, himage _ t hd⟩
  constructor
  · intro hs
    refine ⟨K.nonempty_of_mem hs, ?_⟩
    have hcard := Finset.card_pos.2 (K.nonempty_of_mem hs)
    have := S.card_le_three s hs
    obtain h3 | h2 : s.card = 3 ∨ s.card ≤ 2 := by omega
    · obtain ⟨t, rfl⟩ := exists_triangleVertices_eq hs h3
      obtain ⟨t', ht', e⟩ := hcorner (S.face_side t)
      exact ⟨t', ht', e.symm.subset⟩
    · obtain ⟨d, hd⟩ : ∃ d : K.Dart, s ⊆ {d.1.1, d.1.2} := by
        obtain h1 | h2 : s.card = 1 ∨ s.card = 2 := by omega
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
          obtain ⟨d, rfl⟩ := S.vert_surjective x
          exact ⟨d, by simp⟩
        · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
          exact ⟨⟨(x, y), hxy, hs⟩, subset_rfl⟩
      rcases hf : S.face d with t | i
      · obtain ⟨t', ht', e⟩ := hcorner hf
        exact ⟨t', ht', e ▸ hd.trans (pair_subset_of_face S hf)⟩
      · obtain ⟨t, ht⟩ := S.disc_opposite d i hf
        obtain ⟨t', ht', e⟩ := hcorner ht
        exact ⟨t', ht', e ▸ hd.trans ((Finset.pair_comm _ _).le.trans (pair_subset_of_face S ht))⟩
  · rintro ⟨hne, t, ht, hsub⟩
    obtain ⟨⟨d, o, ho⟩, rfl⟩ := h.mem_cutTriangles.1 ht
    exact (K.isRelLowerSet_faces (triangleVertices_mem o).1).2
      (hsub.trans (himage ⟨d, o, ho⟩ o ho.symm).le) hne

end Closure

section Surface

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N} {T : SurfaceTriangulation reversed S p}
  {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
  {Rm : Type} [Finite Rm]
  {j : Rm → T.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {ν : Equiv.Perm Rm}
  (h : IsCutRim T.closure.toMap (range Sum.inl) Γ j ν)

/-- **The circles lie on the rim.** -/
theorem exists_side_outCollar (hf : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ) (b₀ : Rm) (y : N.carrier) :
    ∃ q ∈ sides (h.cutRimList b₀),
      S.outCollar (⟨0, le_rfl⟩, y) ∈ T.triangulation.simplex {h.cutBelow q.1, h.cutBelow q.2} := by
  set x := T.triangulation.toHomeomorph.symm (S.outCollar (⟨0, le_rfl⟩, y))
  obtain ⟨s, hs', hxs⟩ := mem_iUnion₂.1 x.2
  let a := s.filter fun i => (x : Fin T.triangulation.numVertices → ℝ) i ≠ 0
  have hzero : ∀ i, i ∉ a → (x : Fin T.triangulation.numVertices → ℝ) i = 0 := fun i hi => by
    by_contra hne
    exact hi (Finset.mem_filter.2 ⟨by_contra fun hn => hne (hxs.2 i hn), hne⟩)
  have ha : a ∈ T.triangulation.faces := by
    refine T.triangulation.down_closed s hs' _ (Finset.filter_subset _ _) ?_
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 := hxs.1.2
    rw [Finset.sum_eq_zero fun i _ => hzero i (by rw [show a = ∅ from hempty]; simp)] at h1
    exact zero_ne_one h1
  have hon : T.OnCircles a :=
    ⟨⟨_, hxs.1⟩, y, ⟨x.2, T.triangulation.toHomeomorph.apply_symm_apply _⟩,
    fun i hi => (hxs.1.1 i).lt_of_ne' (Finset.mem_filter.1 hi).2⟩
  obtain ⟨i, d, hd, hsub⟩ := exists_discDart_of_onCircles ha hon
  have hdΓ : T.closure.toMap.edge d ∈ Γ := h.edge_mem_of_face_notMem (by
    rintro ⟨t, ht⟩
    exact Sum.inl_ne_inr (ht.trans hd))
  obtain ⟨q, hq, e⟩ := h.exists_side_of_dart hf hs b₀ hdΓ
  refine ⟨q, hq, x, ⟨hxs.1, fun i hi => hzero i fun hia => hi ?_⟩,
    T.triangulation.toHomeomorph.apply_symm_apply _⟩
  exact e.symm.subset (hsub hia)

end Surface

end IsCutRim

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] {ι : Type} [Fintype ι]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι''] {σ : ι'' → ι}
  {V : Type*} {ΓV : Set (V × V)}
  {N : ClosedOrientedManifold 1} {reversed : Bool} {p : ι → N.carrier}
  {S₀ S : BordismB (ClosedOrientedManifold.empty 1) N} {W : TwoBordism S₀ S}
  {T₀ : SurfaceTriangulation reversed S₀ p} {jV : Rm → V × V}
  {F₀ : (∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k) → (T₀.closure.space k Y →ₗ[k] k)}

/-- **The class step for two surfaces with isotopic spines.**  The closures are spheres cut along
full spines, `g` maps the one spine onto the other with the labels kept, and the isotopy `G₀`,
fixed on the circles, carries the points of the one spine to those of the other. -/
theorem hasBandValue_of_isotopic_spineMap [Nonempty ι] [LinearOrder V] [Infinite V]
    [PreconnectedSpace S.carrier]
    (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Function.Injective f)
    (hfd : ∀ z, Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {T T₂ : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    {ρ₂ : Fin T₂.triangulation.numVertices → V} (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {Γ₂ : Set T₂.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    (hfull₂ : IsFullSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    (hs₂ : IsSphereSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    {g : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
      T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hg : IsSpineMap T.closure.toMap (range Sum.inl) Γ T₂.closure.toMap (range Sum.inl) Γ₂ g)
    (hlabel : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ →
      ρ₂ (g d).1.1 = ρ d.1.1)
    {G₀ : unitInterval → S.carrier → S.carrier}
    (hG₀ : Continuous fun q : unitInterval × S.carrier => G₀ q.1 q.2)
    (hG₀b : ∀ t, Function.Bijective (G₀ t)) (hG₀0 : ∀ x, G₀ 0 x = x)
    (hG₀circ : ∀ t y, G₀ t (S.outCollar (⟨0, le_rfl⟩, y)) = S.outCollar (⟨0, le_rfl⟩, y))
    (hspine : ∀ a b a' b', ρ a = ρ₂ a' → ρ b = ρ₂ b' → ({ρ a, ρ b} : Finset V) ∈
        {e | ∃ d : T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.edge ∈ Γ₂ ∧ e = {ρ₂ d.1.1, ρ₂ d.1.2}} →
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![a, b] z : _ → ℝ) ∈ T.triangulation.complex.stdRealization)
        (hz' : (stdSimplex.map ![a', b'] z : _ → ℝ) ∈ T₂.triangulation.complex.stdRealization),
        G₀ 1 (T.triangulation.toHomeomorph ⟨_, hz⟩) = T₂.triangulation.toHomeomorph ⟨_, hz'⟩)
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x} ∧
      e.2 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x})
    (h : HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T₂ ρ₂ := by
  obtain ⟨ν, hcut⟩ := hs.exists_isCutRim
  have hcut₂ := hcut.map_spine hg hs₂.face_mem
  obtain ⟨b₀⟩ := hcut.nonempty_of_spine hs
  let := Fintype.ofFinite (Quotient (Equiv.Perm.SameCycle.setoid (hcut₂.cutFlip *
    (cutStep T₂.closure.toMap (range Sum.inl) ν)⁻¹)))
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hdisc : T₂.closure.toMap.face (T₂.closure.discBase i) ∉
      range (Sum.inl (β := ι)) := by
    rintro ⟨t, ht⟩
    exact Sum.inl_ne_inr (ht.trans (T₂.closure.face_discBase i))
  have hrim : rimImage (ρ₂ ∘ hcut₂.cutBelow) (hcut₂.cutRimList b₀) =
      ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x} := by
    rw [← hcut₂.rimImage_cut hfull₂ hs₂ b₀]
    ext x
    simp [rimImage]
  refine hasBandValue_of_isotopic_class Y r D hD hT₀ hf hfi hfd hρ hρ₂ (hcut.disc_cut hfull hs b₀)
    (hcut.isImmersed_cut hfull hs b₀) (fun s => hcut.mem_faces_iff_cutTriangles)
    (hcut₂.disc_cut hfull₂ hs₂ b₀) (hcut₂.isImmersed_cut hfull₂ hs₂ b₀)
    (fun s => hcut₂.mem_faces_iff_cutTriangles)
    (hcut.map_cutRimList_map_spine hg hs₂.face_mem hlabel b₀)
    (fun a b c hab hbc => hcut₂.cutBelow_ne_of_sides hfull₂ hs₂ b₀ hab hbc)
    (hcut₂.exists_side_once hfull₂ hs₂ b₀ hdisc) (hcut₂.exists_side_outCollar hfull₂ hs₂ b₀)
    hG₀ hG₀b hG₀0 hG₀circ ?_ (fun e he => hrim ▸ hΓV e he) h
  intro a b a' b' ha hb hmem
  refine hspine a b a' b' ha hb ?_
  obtain ⟨q', hq', e⟩ := hmem
  rw [sides_map] at hq'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
  obtain ⟨c, rfl⟩ := (hcut₂.mem_sides_cutRimList hs₂).1 hq
  exact ⟨g c.1, hcut₂.edge_rim c, by
    simp only [e, Function.comp_apply, (hcut₂.cutBelow_rim_ends c).1,
      (hcut₂.cutBelow_rim_ends c).2]
    rfl⟩

/-- **The class step for two surfaces with one spine.**  The closures are spheres cut along full
spines, `g` maps the one spine onto the other with the labels kept, and the edges of the spine
have the same points. -/
theorem hasBandValue_of_spineMap [Nonempty ι] [LinearOrder V] [Infinite V]
    [PreconnectedSpace S.carrier]
    (hD : D.1 ≠ 0) (hT₀ : T₀.IsChordFree)
    {f : S.carrier → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 f) (hfi : Function.Injective f)
    (hfd : ∀ z, Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f z))
    {T T₂ : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
    {ρ₂ : Fin T₂.triangulation.numVertices → V} (hρ : StrictMono ρ) (hρ₂ : StrictMono ρ₂)
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {Γ₂ : Set T₂.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hfull : IsFullSpine T.closure.toMap (range Sum.inl) Γ)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    (hfull₂ : IsFullSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    (hs₂ : IsSphereSpine T₂.closure.toMap (range Sum.inl) Γ₂)
    {g : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
      T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (hg : IsSpineMap T.closure.toMap (range Sum.inl) Γ T₂.closure.toMap (range Sum.inl) Γ₂ g)
    (hlabel : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge ∈ Γ →
      ρ₂ (g d).1.1 = ρ d.1.1)
    (hspine : SamePoints T.triangulation T₂.triangulation ρ ρ₂
      {e | ∃ d : T₂.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ Γ₂ ∧ e = {ρ₂ d.1.1, ρ₂ d.1.2}})
    (hΓV : ∀ e ∈ ΓV, e.1 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x} ∧
      e.2 ∈ ρ₂ '' {x | OnSpine T₂.closure.toMap Γ₂ x})
    (h : HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T ρ) :
    HasBandValue W T₀ Y r D Sh σ ΓV jV F₀ T₂ ρ₂ :=
  hasBandValue_of_isotopic_spineMap Y r D hD hT₀ hf hfi hfd hρ hρ₂ hfull hs hfull₂ hs₂ hg hlabel
    (G₀ := fun _ x => x) continuous_snd (fun _ => Function.bijective_id) (fun _ => rfl)
    (fun _ _ => rfl) hspine hΓV h

end ShortProofs.TuraevViroExtended
