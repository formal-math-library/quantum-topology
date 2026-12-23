/-
Two ideal triangulations with the same lift are isotopic.
-/
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.LiftRigid
import Canon.Lemmas.FareySet.LiftedCover
import Canon.Lemmas.FareySet.LiftedDisc
import Canon.Lemmas.QuantumTrace.Isotopy.KeepSides
import Canon.Lemmas.QuantumTrace.Isotopy.ModelCover
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.FaceStep
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Topology.Isotopy

/-!
# Ideal triangulations with the same lift are isotopic

Let `p : E → S` be the quotient covering map of an action of a group `G` on a simply connected
space `E`, with a filter `cusp c` on `E` for every point `c` of a cyclically ordered set `C` on
which `G` acts.  Let two labellings `label` and `label'` of the pairs of points of `C` be lifts
through `p` of two ideal triangulations `T₀` and `T₀'` of `S`, in the sense of
`FareySet.HasFaceLifts`, and let `label'` be `label` re-indexed through a bijection `τ` of the
indices.  The converse of `FareySet.label_eq_map_of_isIsotopic` says that `T₀` and `T₀'` are
then isotopic, the edge `e` of `T₀` corresponding to the edge `τ e` of `T₀'`.

The proof goes through the *model cover* of `T₀`: the space `X` glued from the translates of
lifts of the faces of `T₀` (`FareySet.IdealTriangulation.exists_cover_of_corner_map`), a tree
of ideal triangles whose sides are the lifted edges of `T₀`.  By the rigidity of lifts
(`FareySet.exists_homeomorph_lift_faceMap_of_corner_maps`) the model cover is identified with
`E` over the identity of `S`, and the two triangulations give a homeomorphism `Φ` of `S`
carrying every face of `T₀` onto a face of `T₀'`, by a rotation of the ideal triangle, with a
lift to `X` which commutes with the group and keeps the neighbourhoods of every cusp.  Such a
lift becomes, after composition with the lift of a homeomorphism `ψ` of `S` isotopic to the
identity, a map that carries every side of every triangle of `X` onto itself
(`Surface.IdealRealization.exists_homeomorph_image_sideSet`), hence every triangle onto itself
(`Surface.IsTreeLabelling.exists_homeomorph_face_of_image_sideSet`); the isotopy from `T₀` to
`T₀'` ends at the inverse of `ψ`.

## Main statements

* `FareySet.isCorner_iff_of_label_eq_map`: two labellings that differ by a bijection of the
  indices have the same corners.
* `FareySet.exists_homeomorph_image_sideSet_liftedSide`: the statement about the model cover.
* `FareySet.exists_homeomorph_faceMap_of_label_eq_map`: two ideal triangulations with the same
  lift are isotopic by a homeomorphism that carries faces onto faces, sides onto sides.
-/

open Surface Surface.IdealRealization Filter Topology Set

namespace FareySet

open IdealTriangulation

variable {G : Type*} [Group G] {C : Type*} [CircularOrder C] [MulAction G C]
  {ι ι' : Type*} {label : Sym2 C → Option ι} {label' : Sym2 C → Option ι'}

/-- Two labellings that differ by a map of the indices have the same corners. -/
theorem isCorner_iff_of_label_eq_map {τ : ι → ι'} (h : ∀ s, label' s = (label s).map τ)
    (v x y : C) : IsCorner label' v x y ↔ IsCorner label v x y := by
  unfold IdealTriangulation.IsCorner
  simp only [h, Option.isSome_map]

variable [IsFareyAction G C] {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]
  [MulAction G E] {p : E → S} {cusp : C → Filter E} {n n' : ℕ}
  {T₀ : Surface.IdealTriangulation S (Fin n) ι} {T₀' : Surface.IdealTriangulation S (Fin n') ι'}
  {π : C × C × C → Fin n × Fin 3} {π' : C × C × C → Fin n' × Fin 3}

/-- **A homeomorphism of the model cover that keeps the cusps keeps the lifted edges, up to
isotopy.**  Let `X` be the model cover of an ideal triangulation `T₀` of a Hausdorff space,
glued from the translates of lifts `c0 f` of its faces.  For every homeomorphism `Φ'` of `X`
that commutes with the group and keeps the neighbourhoods of every cusp there are a
homeomorphism `Ψ` of `X` and a homeomorphism `ψ` of the base, isotopic to the identity and
covered by `Ψ`, such that `Ψ ∘ Φ'` maps every side of every triangle of `X` onto itself. -/
theorem exists_homeomorph_image_sideSet_liftedSide [T2Space S] (hT : IsLabelling G label)
    {c0 : Fin n → C × C × C} (hsec : IsFaceSection G label c0)
    (hcov : IsTranslateCover T₀.side (liftedSide G c0))
    (huniq : ∀ v x y : C, IdealTriangulation.IsCorner label v x y →
      ∃! q : G × Fin n × Fin 3, cornerAt (q.1 • c0 q.2.1) q.2.2 = (v, x, y))
    (Φ' : IdealRealization (liftedSide G c0) ≃ₜ IdealRealization (liftedSide G c0))
    (hΦ'G : ∀ (g : G) (x : IdealRealization (liftedSide G c0)), Φ' (g • x) = g • Φ' x)
    (hΦ' : ∀ v : C,
      Tendsto Φ' (hsec.isVertexLabelling.cusp v) (hsec.isVertexLabelling.cusp v)) :
    ∃ (Ψ : IdealRealization (liftedSide G c0) ≃ₜ IdealRealization (liftedSide G c0))
      (ψ : S ≃ₜ S),
      (∀ x, ψ (T₀.toHomeomorph (hcov.proj x)) = T₀.toHomeomorph (hcov.proj (Ψ x))) ∧
      (Homeomorph.refl S).IsotopicB ψ ∧
      ∀ (a : G × Fin n) (m : Fin 3),
        Ψ '' (Φ' '' sideSet (liftedSide G c0) a m) = sideSet (liftedSide G c0) a m := by
  have hsurj : ∀ v x y : C, IdealTriangulation.IsCorner label v x y →
      ∃ (q : G × Fin n) (k : Fin 3), cornerAt (q.1 • c0 q.2) k = (v, x, y) := by
    intro v x y hc
    obtain ⟨⟨g, f, k⟩, hq, -⟩ := huniq v x y hc
    exact ⟨(g, f), k, hq⟩
  have hpXq : IsQuotientCoveringMap (T₀.toHomeomorph ∘ hcov.proj) G :=
    (hcov.isQuotientCoveringMap (smul_mk_liftedSide c0) T₀.sideLeTwo).homeomorph_comp
      T₀.toHomeomorph
  obtain ⟨Ψ, ψ, -, hψ, hiso, hsides⟩ :=
    exists_homeomorph_image_sideSet (p := T₀.toHomeomorph ∘ hcov.proj)
      (isTreeLabelling_liftedSide hT.label_eq_none_of_isDiag hT.not_crosses hT.finite_crosses
        hT.exists_crosses (fun g f => isCorner_smul hT.label_smul g (hsec.isCorner f)) huniq)
      hsec.isVertexLabelling (fun g q x => smul_mk_liftedSide c0 g q x)
      (fun g q q' k l e => by rw [liftedSide_mul, liftedSide_mul, e])
      (fun g q j => by rw [mul_smul, cornerVertex_smul])
      hcov.eq_of_side_eq (fun c c' m m' e => e)
      (fun _ _ _ e e' => hsec.reflTransGen_fanAdj hT.finite_crosses hT.exists_crosses hsurj e e')
      hpXq Φ' hΦ'G hΦ'
  exact ⟨Ψ, ψ, hψ, hiso, hsides⟩

/-- **Two ideal triangulations with the same lift are isotopic, face by face.**  Let
`p : E → S` be the quotient covering map of an action of the group `G` on a simply connected
space `E`, onto a Hausdorff space, with the filters `cusp c` of the neighbourhoods of the
cusps: pairwise disjoint, permuted by the group, and containing every connected end of `E`
over an end of `S`.  Let the labellings `label` and `label'` of the pairs of cusps be lifts
through `p` of the ideal triangulations `T₀` and `T₀'` of `S`, with corner maps `π` and `π'`,
and let `label'` be `label` re-indexed through the bijection `τ`.  Then there are a bijection
`φ` of the faces, a rotation `r f` of every face and a homeomorphism `k` of `S` isotopic to the
identity such that: a corner over the vertex `j` of the face `f` of `T₀` lies over the vertex
`j + r f` of the face `φ f` of `T₀'`; the side `j + r f` of `φ f` is the edge `τ e` when the
side `j` of `f` is the edge `e`; `k` carries every edge `e` of `T₀` onto the edge `τ e` of
`T₀'`; and `k` carries the face `f` of `T₀` onto the face `φ f` of `T₀'` by a homeomorphism of
the ideal triangle that sends the side opposite to the vertex `j` into the side opposite to
the vertex `j + r f`. -/
theorem exists_homeomorph_faceMap_of_label_eq_map [T2Space S] [SimplyConnectedSpace E]
    (hp : IsQuotientCoveringMap p G)
    (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hsmul : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c))
    (hend : ∀ l : Filter E, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c)
    (hT : IsLabelling G label)
    (hπ : IsCornerMap G label T₀.side π) (hπ' : IsCornerMap G label' T₀'.side π')
    (hL : HasFaceLifts p cusp label T₀ π) (hL' : HasFaceLifts p cusp label' T₀' π')
    (τ : ι ≃ ι') (h : ∀ s, label' s = (label s).map τ) :
    ∃ (φ : Fin n ≃ Fin n') (r : Fin n → Fin 3) (k : S ≃ₜ S),
      (∀ v x y : C, IdealTriangulation.IsCorner label v x y →
        π' (v, x, y) = (φ (π (v, x, y)).1, (π (v, x, y)).2 + r (π (v, x, y)).1)) ∧
      (∀ f j, T₀'.side (φ f) (j + r f) = τ (T₀.side f j)) ∧
      (Homeomorph.refl S).IsotopicB k ∧
      (∀ e, k '' T₀.edgeSet e = T₀'.edgeSet (τ e)) ∧
      ∀ f, ∃ ψ : idealTriangle ≃ₜ idealTriangle,
        (∀ x, k (T₀.faceMap f x) = T₀'.faceMap (φ f) (ψ x)) ∧
        ∀ (j : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) j = 0 →
          ((ψ x : idealTriangle) : Fin 3 → ℝ) (j + r f) = 0 := by
  -- the second triangulation, with its edges indexed as those of the first
  set T₁ : Surface.IdealTriangulation S (Fin n') ι := T₀'.relabel τ.symm with hT₁
  have hcorner' : ∀ v x y : C, IsCorner label' v x y ↔ IsCorner label v x y :=
    isCorner_iff_of_label_eq_map h
  have g1 : ∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (T₁.side (π' (v, x, y)).1 (π' (v, x, y)).2) := by
    intro v x y hc
    have h1 := hπ'.label_eq v x y ((hcorner' v x y).2 hc)
    rw [h] at h1
    obtain ⟨i, hi, hi'⟩ := Option.map_eq_some_iff.1 h1
    rw [hi, hT₁, Surface.IdealTriangulation.relabel_side, ← hi', Equiv.symm_apply_apply]
  have g2 : ∀ v x y : C, IsCorner label v x y →
      π' (x, y, v) = ((π' (v, x, y)).1, (π' (v, x, y)).2 + 1) := fun v x y hc =>
    hπ'.rotate v x y ((hcorner' v x y).2 hc)
  have g3 : ∀ c : Fin n' × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π' (v, x, y) = c := by
    intro c
    obtain ⟨v, x, y, hc, e⟩ := hπ'.surj c
    exact ⟨v, x, y, (hcorner' v x y).1 hc, e⟩
  have g4 : ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π' (v, x, y) = π' (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y')) :=
    fun v x y v' x' y' hc hc' =>
      hπ'.eq_iff v x y v' x' y' ((hcorner' v x y).2 hc) ((hcorner' v' x' y').2 hc')
  have g5 : HasFaceLifts p cusp label T₁ π' := fun v x y hc =>
    hL' v x y ((hcorner' v x y).2 hc)
  -- the model cover of the first triangulation
  obtain ⟨c0, hcorner, hat, hside, huniq⟩ :=
    exists_section_of_corner_map (G := G) π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff
  have hsec : IsFaceSection G label c0 :=
    { label_smul := hT.label_smul
      not_crosses := hT.not_crosses
      isCorner := hcorner
      injective := fun g g' f f' k k' e => by
        have hc : IsCorner label (cornerAt (g • c0 f) k).1 (cornerAt (g • c0 f) k).2.1
            (cornerAt (g • c0 f) k).2.2 :=
          isCorner_cornerAt (p := g • c0 f) (isCorner_smul hT.label_smul g (hcorner f)) k
        obtain ⟨q, -, hq⟩ := huniq _ _ _ hc
        have e1 := hq (g, f, k) rfl
        have e2 := hq (g', f', k') e.symm
        have e3 : (g, f, k) = (g', f', k') := e1.trans e2.symm
        simp only [Prod.mk.injEq] at e3
        exact e3 }
  have hcov : IsTranslateCover T₀.side (liftedSide G c0) :=
    isTranslateCover_liftedSide hT.label_smul hT.exists_smul_eq hT.label_eq_none_of_isDiag hside
  have hV := hsec.isVertexLabelling
  have hsurj : ∀ v x y : C, IsCorner label v x y →
      ∃ (q : G × Fin n) (k : Fin 3), cornerAt (q.1 • c0 q.2) k = (v, x, y) := by
    intro v x y hc
    obtain ⟨⟨g, f, k⟩, hq, -⟩ := huniq v x y hc
    exact ⟨(g, f), k, hq⟩
  have hproj : ∀ (q : G × Fin n) (x : idealTriangle), ∃ f : Fin n,
      hcov.proj (IdealRealization.mk (liftedSide G c0) q x) = IdealRealization.mk T₀.side f x :=
    fun q _ => ⟨q.2, rfl⟩
  set pX : IdealRealization (liftedSide G c0) → S := T₀.toHomeomorph ∘ hcov.proj with hpX
  have hpXq : IsQuotientCoveringMap pX G :=
    (hcov.isQuotientCoveringMap (smul_mk_liftedSide c0) T₀.sideLeTwo).homeomorph_comp
      T₀.toHomeomorph
  have hcoX : ∀ c : C, Tendsto pX (hV.cusp c) (cocompact S) := fun c =>
    T₀.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp (hV.tendsto_cusp hproj c)
  have hendX : ∀ l : Filter (IdealRealization (liftedSide G c0)), l.NeBot →
      (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) → Tendsto pX l (cocompact S) →
      ∃ c : C, l ≤ hV.cusp c := by
    intro l hl hconn hlim
    refine hV.exists_le_cusp hproj hconn ?_
    have hcomp := T₀.toHomeomorph.symm.isClosedEmbedding.tendsto_cocompact.comp hlim
    have e : (T₀.toHomeomorph.symm ∘ pX) = hcov.proj := by
      funext z
      simp [hpX]
    rwa [e] at hcomp
  have hconnX : ∀ c : C, ∀ A ∈ hV.cusp c, ∃ B ∈ hV.cusp c, B ⊆ A ∧ IsPreconnected B :=
    fun c => hsec.exists_isPreconnected_mem_cusp hT.finite_crosses hT.exists_crosses hsurj c
  -- the lifts of the faces in the model cover
  have hmodel : ∀ v x y : C, IsCorner label v x y → ∃ (q : G × Fin n) (k : Fin 3),
      π (v, x, y) = (q.2, k) ∧ cornerAt (q.1 • c0 q.2) k = (v, x, y) := by
    intro v x y hc
    obtain ⟨⟨g, f, k⟩, hq, -⟩ := huniq v x y hc
    simp only at hq
    refine ⟨(g, f), k, ?_, hq⟩
    rw [← hat f k]
    refine ((hπ.eq_iff _ _ _ v x y (isCorner_cornerAt (hcorner f) k) hc).2 ⟨g, ?_⟩).symm
    rw [← cornerAt_smul]
    exact hq
  have hLX : HasFaceLifts pX hV.cusp label T₀ π := by
    intro v x y hc
    obtain ⟨q, k, hπq, hq⟩ := hmodel v x y hc
    rw [hπq]
    exact ⟨IdealRealization.mk (liftedSide G c0) q, continuous_mk _ _, fun z => rfl,
      hV.tendsto_mk_cusp (f := q) (congrArg Prod.fst hq),
      hV.tendsto_mk_cusp (f := q) (congrArg (fun q : C × C × C => q.2.1) hq),
      hV.tendsto_mk_cusp (f := q) (congrArg (fun q : C × C × C => q.2.2) hq)⟩
  have hneX : ∀ c : C, (hV.cusp c).NeBot := by
    intro c
    obtain ⟨v, x, y, hvxy, hc⟩ := exists_isCorner_of_cusp hT.not_crosses hT.finite_crosses
      hT.exists_crosses hT.exists_three c
    obtain ⟨q, k, hq⟩ := hsurj v x y hvxy
    refine hV.cusp_neBot ?_
    rcases hc with rfl | rfl | rfl
    · exact ⟨q, k, congrArg Prod.fst hq⟩
    · exact ⟨q, k + 1, congrArg (fun q : C × C × C => q.2.1) hq⟩
    · exact ⟨q, k + 2, congrArg (fun q : C × C × C => q.2.2) hq⟩
  -- a corner at every cusp
  have hcornerAt : ∀ c : C, ∃ x y : C, IsCorner label c x y := by
    intro c
    obtain ⟨v, x, y, hvxy, hc⟩ := exists_isCorner_of_cusp hT.not_crosses hT.finite_crosses
      hT.exists_crosses hT.exists_three c
    rcases hc with rfl | rfl | rfl
    · exact ⟨x, y, hvxy⟩
    · exact ⟨y, v, isCorner_next hvxy⟩
    · exact ⟨v, x, isCorner_next (isCorner_next hvxy)⟩
  have hE : Nonempty E := inferInstance
  have hn : Nonempty (Fin n) := by
    obtain ⟨e⟩ := hE
    obtain ⟨⟨f₀, -⟩, -⟩ := Quot.exists_rep (T₀.toHomeomorph.symm (p e))
    exact ⟨f₀⟩
  have : SimplyConnectedSpace (IdealRealization (liftedSide G c0)) :=
    simplyConnectedSpace_liftedSide hT.label_eq_none_of_isDiag hT.not_crosses hT.finite_crosses
      hT.exists_crosses (fun g f => isCorner_smul hT.label_smul g (hcorner f)) huniq
  -- the model cover is the given cover: a homeomorphism over the identity of `S`
  obtain ⟨φ, r, Φ₂, Θ, hφπ, -, hΦ₂, hΘp, hΘG, -, hΘL⟩ :=
    exists_homeomorph_lift_faceMap_of_corner_maps hpXq (fun c d hcd => hV.disjoint_cusp hcd)
      (fun g c => hsec.map_smul_cusp g c) hp hdis hsmul hT.label_smul hT.label_eq_none_of_isDiag
      hT.not_crosses hT.finite_crosses hT.exists_crosses T₀ T₀ π π hπ.label_eq hπ.rotate hπ.surj
      hπ.eq_iff hLX hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff hL
  have hΦ₂id : ∀ s : S, Φ₂ s = s := by
    intro s
    obtain ⟨⟨f, z⟩, hz⟩ := Quot.exists_rep (T₀.toHomeomorph.symm s)
    have hs : s = T₀.faceMap f z := by
      have : T₀.toHomeomorph (T₀.toHomeomorph.symm s) = T₀.faceMap f z := by
        rw [← hz]
        rfl
      rwa [Homeomorph.apply_symm_apply] at this
    obtain ⟨v, x, y, hc, e⟩ := hπ.surj (f, 0)
    have h1 := hφπ v x y hc
    rw [e] at h1
    simp only [Prod.mk.injEq] at h1
    have hφf : φ f = f := h1.1.symm
    have hrf : r f = 0 := by
      have := h1.2
      have h2 : (0 : Fin 3) + r f = 0 := this.symm
      simpa using h2
    rw [hs, hΦ₂, hφf, hrf]
    congr 1
    apply Subtype.ext
    funext i
    rw [rotateTriangle_apply, sub_zero]
  have hΘp' : ∀ e, p (Θ e) = pX e := fun e => by rw [hΘp, hΦ₂id]
  -- the homeomorphism between the two triangulations, lifted to the model cover
  obtain ⟨φ₁, r₁, Φ, Φ₁, hφ₁π, hside₁, hΦface, hΦ₁p, hΦ₁G, hΦedge, hΦL⟩ :=
    exists_homeomorph_lift_faceMap_of_corner_maps hpXq (fun c d hcd => hV.disjoint_cusp hcd)
      (fun g c => hsec.map_smul_cusp g c) hp hdis hsmul hT.label_smul hT.label_eq_none_of_isDiag
      hT.not_crosses hT.finite_crosses hT.exists_crosses T₀ T₁ π π' hπ.label_eq hπ.rotate hπ.surj
      hπ.eq_iff hLX g1 g2 g3 g4 g5
  -- two limits along a proper filter are not in disjoint filters
  have hlim : ∀ {A : Type _} {f : A → E} {a : Filter A} [a.NeBot] {c d : C},
      Tendsto f a (cusp c) → Tendsto f a (cusp d) → c = d := by
    intro A f a _ c d h1 h2
    by_contra hcd
    have hle : map f a ≤ cusp c ⊓ cusp d := le_inf h1 h2
    rw [(hdis c d hcd).eq_bot] at hle
    exact (‹a.NeBot›.map f).ne (le_bot_iff.1 hle)
  have hvert : ∀ j : Fin 3,
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ))).NeBot :=
    neBot_comap_coord
  -- the identification of the covers keeps the cusps
  have hΘcusp : ∀ c : C, Tendsto Θ (hV.cusp c) (cusp c) := by
    intro c
    have := hneX c
    obtain ⟨d, hd⟩ := hend (map Θ (hV.cusp c)) (map_neBot) (by
      intro s hs
      obtain ⟨B, hB, hBs, hBc⟩ := hconnX c _ hs
      exact ⟨Θ '' B, image_mem_map hB, image_subset_iff.2 hBs,
        hBc.image _ Θ.continuous.continuousOn⟩) (by
      rw [tendsto_map'_iff]
      exact (hcoX c).congr fun e => (hΘp' e).symm)
    obtain ⟨x, y, hc⟩ := hcornerAt c
    obtain ⟨q, k, hπq, hq⟩ := hmodel c x y hc
    have hLq := (hΘL c x y hc).2 (IdealRealization.mk (liftedSide G c0) q) (continuous_mk _ _)
      (fun z => by rw [hπq]; rfl)
      (by rw [hπq]; exact hV.tendsto_mk_cusp (f := q) (congrArg Prod.fst hq))
      (by rw [hπq]; exact hV.tendsto_mk_cusp (f := q) (congrArg (fun q : C × C × C => q.2.1) hq))
    have h1 : Tendsto (fun z => Θ (IdealRealization.mk (liftedSide G c0) q z))
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 (1 : ℝ))) (cusp c) := by
      have := hLq.1
      rwa [hπq] at this
    have h2 : Tendsto (fun z => Θ (IdealRealization.mk (liftedSide G c0) q z))
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 (1 : ℝ))) (cusp d) :=
      (tendsto_map.mono_right hd).comp
        (hV.tendsto_mk_cusp (f := q) (congrArg Prod.fst hq))
    have := hvert k
    have hcd : c = d := hlim h1 h2
    rw [← hcd] at hd
    exact hd
  -- the lift of the homeomorphism to the model cover
  set ΦX : IdealRealization (liftedSide G c0) ≃ₜ IdealRealization (liftedSide G c0) :=
    Φ₁.trans Θ.symm with hΦX
  have hΘΦX : ∀ e, Θ (ΦX e) = Φ₁ e := fun e => by simp [hΦX]
  have hΦXp : ∀ e, pX (ΦX e) = Φ (pX e) := fun e => by
    rw [← hΘp', hΘΦX, hΦ₁p]
  have hΦXG : ∀ (g : G) (e : IdealRealization (liftedSide G c0)), ΦX (g • e) = g • ΦX e := by
    intro g e
    apply Θ.injective
    rw [hΘΦX, hΘG, hΘΦX, hΦ₁G]
  have hΦXcusp : ∀ v : C, Tendsto ΦX (hV.cusp v) (hV.cusp v) := by
    intro v
    have := hneX v
    obtain ⟨c, hc⟩ := hendX (map ΦX (hV.cusp v)) (map_neBot) (by
      intro s hs
      obtain ⟨B, hB, hBs, hBc⟩ := hconnX v _ hs
      exact ⟨ΦX '' B, image_mem_map hB, image_subset_iff.2 hBs,
        hBc.image _ ΦX.continuous.continuousOn⟩) (by
      rw [tendsto_map'_iff]
      have h1 : Tendsto (fun e => Φ (pX e)) (hV.cusp v) (cocompact S) :=
        Φ.isClosedEmbedding.tendsto_cocompact.comp (hcoX v)
      exact h1.congr fun e => (hΦXp e).symm)
    obtain ⟨x, y, hcor⟩ := hcornerAt v
    obtain ⟨q, k, hπq, hq⟩ := hmodel v x y hcor
    have hLq := (hΦL v x y hcor).2 (IdealRealization.mk (liftedSide G c0) q) (continuous_mk _ _)
      (fun z => by rw [hπq]; rfl)
      (by rw [hπq]; exact hV.tendsto_mk_cusp (f := q) (congrArg Prod.fst hq))
      (by rw [hπq]; exact hV.tendsto_mk_cusp (f := q) (congrArg (fun q : C × C × C => q.2.1) hq))
    have h1 : Tendsto (fun z => Φ₁ (IdealRealization.mk (liftedSide G c0) q z))
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 (1 : ℝ))) (cusp v) := by
      have := hLq.1
      rwa [hπq] at this
    have h2 : Tendsto (fun z => Φ₁ (IdealRealization.mk (liftedSide G c0) q z))
        (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 (1 : ℝ))) (cusp c) := by
      have h3 : Tendsto (fun z => ΦX (IdealRealization.mk (liftedSide G c0) q z))
          (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 (1 : ℝ))) (hV.cusp c) :=
        (tendsto_map.mono_right hc).comp
          (hV.tendsto_mk_cusp (f := q) (congrArg Prod.fst hq))
      exact ((hΘcusp c).comp h3).congr fun z => hΘΦX _
    have := hvert k
    have hvc : v = c := hlim h1 h2
    rw [← hvc] at hc
    exact hc
  -- the model statement
  obtain ⟨Ψ, ψ, hψp, hψ, hside'⟩ :=
    exists_homeomorph_image_sideSet_liftedSide hT hsec hcov huniq ΦX hΦXG hΦXcusp
  have hψp' : ∀ x, ψ (pX x) = pX (Ψ x) := hψp
  -- the composite keeps every side, hence every face
  have htreeX : IsTreeLabelling (liftedSide G c0) :=
    isTreeLabelling_liftedSide hT.label_eq_none_of_isDiag hT.not_crosses hT.finite_crosses
      hT.exists_crosses (fun g f => isCorner_smul hT.label_smul g (hcorner f)) huniq
  set K : IdealRealization (liftedSide G c0) ≃ₜ IdealRealization (liftedSide G c0) :=
    ΦX.trans Ψ with hK
  have hKside : ∀ (a : G × Fin n) (m : Fin 3),
      K '' sideSet (liftedSide G c0) a m = sideSet (liftedSide G c0) a m := by
    intro a m
    refine Eq.trans ?_ (hside' a m)
    rw [image_image]
    rfl
  have hKsymm : ∀ (a : G × Fin n) (m : Fin 3),
      K.symm '' sideSet (liftedSide G c0) a m = sideSet (liftedSide G c0) a m := by
    intro a m
    conv_lhs => rw [← hKside a m]
    rw [← image_comp, Homeomorph.symm_comp_self, image_id]
  refine ⟨φ₁, r₁, ψ.symm, hφ₁π, fun f j => ?_, ?_, fun i => ?_, fun f => ?_⟩
  · have h1 := hside₁ f j
    rw [hT₁, Surface.IdealTriangulation.relabel_side] at h1
    rw [← h1, Equiv.apply_symm_apply]
  · have h1 : (ψ.trans ψ.symm).IsotopicB ((Homeomorph.refl S).trans ψ.symm) :=
      hψ.symm.trans_homeomorph (Homeomorph.IsotopicB.refl ψ.symm)
    have e : (Homeomorph.refl S).trans ψ.symm = ψ.symm := Homeomorph.ext fun _ => rfl
    rwa [Homeomorph.self_trans_symm, e] at h1
  · obtain ⟨f, k, rfl⟩ := T₀.side_surjective i
    have hedge : T₀.edgeSet (T₀.side f k) = pX '' sideSet (liftedSide G c0) ((1 : G), f) k := by
      rw [T₀.edgeSet_side, sideSet, image_image]
      rfl
    have h1 : T₀'.edgeSet (τ (T₀.side f k)) = Φ '' T₀.edgeSet (T₀.side f k) := by
      rw [hΦedge, hT₁]
      have := T₀'.relabel_edgeSet τ.symm (τ (T₀.side f k))
      rw [Equiv.symm_apply_apply] at this
      exact this.symm
    rw [h1]
    have h2 : ψ '' (Φ '' T₀.edgeSet (T₀.side f k)) = T₀.edgeSet (T₀.side f k) := by
      rw [hedge]
      have h3 : Φ '' (pX '' sideSet (liftedSide G c0) ((1 : G), f) k) =
          pX '' (ΦX '' sideSet (liftedSide G c0) ((1 : G), f) k) := by
        rw [image_image, image_image]
        exact image_congr fun e _ => (hΦXp e).symm
      rw [h3]
      have h4 : ∀ A : Set (IdealRealization (liftedSide G c0)),
          ψ '' (pX '' A) = pX '' (Ψ '' A) := by
        intro A
        rw [image_image, image_image]
        exact image_congr fun e _ => hψp' e
      rw [h4, hside']
    conv_lhs => rw [← h2]
    rw [← image_comp, Homeomorph.symm_comp_self, image_id]
  · -- the homeomorphism of the face, and its inverse
    obtain ⟨ψf, hKf, -⟩ := htreeX.exists_homeomorph_face_of_image_sideSet K hKside ((1 : G), f)
    obtain ⟨ψf', hKf', hsf'⟩ :=
      htreeX.exists_homeomorph_face_of_image_sideSet K.symm hKsymm ((1 : G), f)
    have hinv : ∀ x, ψf (ψf' x) = x := by
      intro x
      apply htreeX.injective_mk ((1 : G), f)
      rw [← hKf, ← hKf', Homeomorph.apply_symm_apply]
    refine ⟨ψf'.trans (rotateTriangle (r₁ f)), fun x => ?_, fun j x hx => ?_⟩
    · have h1 : ψ (T₀'.faceMap (φ₁ f) (rotateTriangle (r₁ f) (ψf' x))) = T₀.faceMap f x := by
        have h2 : T₀'.faceMap (φ₁ f) (rotateTriangle (r₁ f) (ψf' x)) =
            Φ (pX (IdealRealization.mk (liftedSide G c0) ((1 : G), f) (ψf' x))) :=
          (hΦface f (ψf' x)).symm
        have h3 : Ψ (ΦX (IdealRealization.mk (liftedSide G c0) ((1 : G), f) (ψf' x))) =
            IdealRealization.mk (liftedSide G c0) ((1 : G), f) x := by
          have := hKf (ψf' x)
          rw [hinv] at this
          exact this
        rw [h2, ← hΦXp, hψp', h3]
        rfl
      change ψ.symm (T₀.faceMap f x) = T₀'.faceMap (φ₁ f) (rotateTriangle (r₁ f) (ψf' x))
      rw [← h1, Homeomorph.symm_apply_apply]
    · change ((rotateTriangle (r₁ f) (ψf' x) : idealTriangle) : Fin 3 → ℝ) (j + r₁ f) = 0
      rw [rotateTriangle_apply, add_sub_cancel_right]
      exact hsf' j x hx

end FareySet
