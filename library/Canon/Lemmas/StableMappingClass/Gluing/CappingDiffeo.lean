/-
Two closed surfaces obtained by gluing on the same kind of surface are diffeomorphic.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.Bordism.CutBoth
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.StableMappingClass.Gluing.EndDiffeomorph
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.StableMappingClass.Gluing.HeightFunction
import Canon.Lemmas.Surface.ClosedBordism

/-!
# Comparing two gluings onto closed surfaces

Let `e : S → S'` and `e' : S → S''` exhibit two closed oriented surfaces as one surface with
boundary with a surface of the same genus glued on.  Each closed surface is cut along a height
function of the image into two bordisms, the image and the glued piece.  The images are both
diffeomorphic to `S`, and this carries the parametrisation of one seam to the other; the glued
pieces are then equivalent by the classification of connected surfaces, and the comparison of
gluings gives the diffeomorphism.

## Main results

* `StableMappingClass.exists_diffeomorph_of_range_eq`: embedded surfaces with the same image.
* `StableMappingClass.exists_isGluing_range`: the cut along the image.
* `StableMappingClass.exists_diffeomorph_of_isGluing`: the comparison of the cuts.
* `StableMappingClass.exists_diffeomorph_comp_eq_of_isGluingOn`: the comparison of the gluings.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open BordismB in
/-- **Gluings with diffeomorphic first pieces and second pieces of the same genus.**  A
diffeomorphism of the first pieces extends, from the seam, to a diffeomorphism of the glued
surfaces which carries the first piece to the first piece. -/
theorem exists_diffeomorph_of_isGluing {L L'' : ClosedOrientedManifold 1}
    {W : BordismB (ClosedOrientedManifold.empty 1) L}
    {D : BordismB L (ClosedOrientedManifold.empty 1)}
    {W'' : BordismB (ClosedOrientedManifold.empty 1) L''}
    {D'' : BordismB L'' (ClosedOrientedManifold.empty 1)}
    {X X'' : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    {j₁ : W.carrier → X.carrier} {j₂ : D.carrier → X.carrier}
    {j₁'' : W''.carrier → X''.carrier} {j₂'' : D''.carrier → X''.carrier}
    (h : IsGluing W D X j₁ j₂) (h'' : IsGluing W'' D'' X'' j₁'' j₂'')
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W''.carrier)
    (hψ : W.orientation.Preserves W''.orientation ψ) {m n n'' : ℕ}
    (hD : Surface.IsOfType D.carrier m n 0) (hD'' : Surface.IsOfType D''.carrier m n'' 0) :
    ∃ H : X.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ X''.carrier,
      X.orientation.Preserves X''.orientation H ∧ H '' range j₁ = range j₁'' ∧
      ∀ y, H (j₁ (W.outCollar (Manifold.halfLineMk 0, y))) =
        j₁'' (ψ (W.outCollar (Manifold.halfLineMk 0, y))) := by
  obtain ⟨φ, hφ, hend⟩ := exists_endDiffeomorph ψ hψ
  have hφs : L''.orientation.Preserves L.orientation φ.symm := hφ.diffeomorph_symm
  let W₁ := W''.relabelOut φ.symm hφs
  let D₁ := D''.relabelIn φ hφ
  -- the second gluing, with the seam parametrised by `L`
  have hR : IsGluing W'' (D₁.relabelIn φ.symm hφs) X'' j₁'' j₂'' :=
    IsGluing.of_equiv_source (W₁' := W'') (W₂' := D₁.relabelIn φ.symm hφs) h''
      (Diffeomorph.refl (𝓡∂ 2) W''.carrier ∞)
      (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
      ⟨1, one_pos, fun _ _ => rfl⟩ (Diffeomorph.refl (𝓡∂ 2) D''.carrier ∞)
      (Manifold.Orientation.Preserves.id _)
      ⟨1, one_pos, fun p _ => by
        change D''.inCollar p = D''.inCollar (p.1, φ (φ.symm p.2))
        rw [φ.apply_symm_apply]⟩
      ⟨1, one_pos, fun _ _ => rfl⟩
  have h₁'' : IsGluing W₁ D₁ X'' j₁'' j₂'' := (IsGluing.relabelOut_left_iff φ.symm hφs).2 hR
  -- the pieces are equivalent
  have hW : W.Equiv W₁ := equiv_of_boundary ψ hψ (fun x => isEmptyElim x) fun y =>
    hend y
  have hD₁ : D.Equiv D₁ := by
    have hc : ConnectedSpace D.reverse.carrier := hD.connectedSpace
    have hc₁ : ConnectedSpace D₁.reverse.carrier := hD''.connectedSpace
    refine reverse_equiv_reverse_iff.1 (equiv_of_genus_eq D.reverse D₁.reverse fun c c' => ?_)
    exact ((isOfType_carrier_of_connectedSpace D.reverse c).genus_unique hD).trans
      (hD''.genus_unique (isOfType_carrier_of_connectedSpace D₁.reverse c'))
  obtain ⟨φ₁, hφ₁, hin₁, ε, hε, hout₁⟩ := hW
  obtain ⟨φ₂, hφ₂, hin₂, hout₂⟩ := hD₁
  have h₁ := h.of_equiv_source φ₁ hφ₁ hin₁ ⟨ε, hε, hout₁⟩ φ₂ hφ₂ hin₂ hout₂
  obtain ⟨η, hη₁, hη₂⟩ := h₁.exists_comparison h₁''
  have hj : ∀ w, η (j₁ w) = j₁'' (φ₁ w) := fun w => by
    rw [← hη₁ (φ₁ w), comp_apply, φ₁.symm_apply_apply]
  refine ⟨(h₁.isLocalDiffeomorph_comparison h₁'' hη₁ hη₂).diffeomorphOfBijective
    (h₁.bijective_comparison h₁'' hη₁ hη₂), h₁.preserves_comparison h₁'' hη₁ hη₂, ?_,
    fun y => (hj _).trans (congrArg j₁'' ?_)⟩
  · change η '' range j₁ = range j₁''
    rw [← range_comp, funext hj (f := η ∘ j₁) (g := j₁'' ∘ φ₁)]
    exact φ₁.surjective.range_comp j₁''
  · have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact hε
    exact (hout₁ (Manifold.halfLineMk 0, y) h0).trans (hend y).symm

section Image

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- Two embedded surfaces with boundary with the same image differ by a diffeomorphism, which
preserves orientation when both embeddings do. -/
theorem exists_diffeomorph_of_range_eq {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [ChartedSpace (EuclideanHalfSpace 2) A] [IsManifold (𝓡∂ 2) ∞ A]
    {a : Manifold.Orientation (𝓡∂ 2) A} [Nonempty S] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'} {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace H' X] [IsManifold I' ∞ X] {o' : Manifold.Orientation I' X}
    {j : A → X} {e : S → X} (hjs : ContMDiff (𝓡∂ 2) I' ∞ j) (hji : Injective j)
    (hjo : a.Preserves o' j) (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (hei : Injective e)
    (heo : o.Preserves o' e) (hr : range j = range e) :
    ∃ d : A ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, a.Preserves o d ∧ ∀ x, e (d x) = j x := by
  obtain ⟨s⟩ : Nonempty S := inferInstance
  obtain ⟨x₀, -⟩ := hr.ge (mem_range_self s)
  have : Nonempty A := ⟨x₀⟩
  have h1 : ∀ x, e (invFun e (j x)) = j x := fun x => invFun_eq (hr.le (mem_range_self x))
  have h2 : ∀ x, j (invFun j (e x)) = e x := fun x => invFun_eq (hr.ge (mem_range_self x))
  let d : A ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
    { toFun := fun x => invFun e (j x)
      invFun := fun x => invFun j (e x)
      left_inv := fun x => hji (by rw [h2, h1])
      right_inv := fun x => hei (by rw [h1, h2])
      contMDiff_toFun := (contMDiffOn_invFun hes hei
        (bijective_mfderiv_of_preserves heo)).comp_contMDiff hjs fun x => hr.le (mem_range_self x)
      contMDiff_invFun := (contMDiffOn_invFun hjs hji
        (bijective_mfderiv_of_preserves hjo)).comp_contMDiff hes fun x => hr.ge (mem_range_self x) }
  refine ⟨d, fun x => ?_, h1⟩
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := e) (heo (d x)) ?_
    (hes.mdifferentiable (by simp) _) (d.mdifferentiable (by simp) x)
  rw [show e ∘ d = j from funext h1]
  exact hjo x

/-- **The cut along the image.**  A closed surface is glued from two bordisms of which the first
has the image of an embedded surface as its image. -/
theorem exists_isGluing_range {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    [BoundarylessManifold (𝓡∂ 2) X] {o' : Manifold.Orientation (𝓡∂ 2) X} {e : S → X}
    (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e) (heo : o.Preserves o' e) :
    ∃ (L : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) L)
      (D : BordismB L (BordismB.ClosedOrientedManifold.empty 1))
      (j₁ : W.carrier → X) (j₂ : D.carrier → X),
      BordismB.IsGluing W D (BordismB.ofClosed X o') j₁ j₂ ∧ range j₁ = range e := by
  have hd : Disjoint (range e) ((𝓡∂ 2).boundary X) := by
    rw [(ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 2))]
    exact disjoint_empty _
  obtain ⟨f, hfs, -, hge, -, hreg⟩ := exists_heightFunction hcl hes heo hd
  set F : X → ℝ := fun y => -f y with hF
  have hFs : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ F := hfs.neg
  have hFreg : ∀ y, F y = 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ) F y ≠ 0 := fun y hy h => by
    refine hreg y (neg_eq_zero.1 hy) ?_
    rw [hF, show (fun y => -f y) = -f from rfl, mfderiv_neg] at h
    exact neg_eq_zero.1 h
  obtain ⟨δ, ΘY, ΘT, hδ, -, hY, hT, hY0, hT0, hYadd, hTadd, hfY, hfT, hbox⟩ :=
    Manifold.exists_level_flows (finrank_euclideanSpace_fin (n := 2))
      (fun _ => BoundarylessManifold.isInteriorPoint) o' hFs one_pos
      (isClosed_Icc.preimage hFs.continuous).isCompact hFreg
  obtain ⟨L, β, hβs, hβ, hβi, hFβ, hcover, hpos, -⟩ :=
    Manifold.exists_bicollar_of_level_flows o' hδ
      (isClosed_singleton.preimage hFs.continuous).isCompact hY hT hY0 hT0 hYadd hTadd hfY hfT
      (fun x hx => (hbox x hx).1) (fun x hx => (hbox x hx).2)
  -- the bicollar preserves orientation
  have hβo : ∀ p : ℝ × L.carrier,
      (Manifold.lineOrientation.prod L.orientation).PreservesAt o' β p := by
    rintro ⟨s, y⟩
    have h0 : (Manifold.lineOrientation.prod L.orientation).PreservesAt o' β (0, y) := by
      have hd0 := (Manifold.hasMFDerivAt_halfLineCoord
        (Manifold.halfLineMk 0)).mdifferentiableAt
      have h : (Manifold.lineOrientation.prod L.orientation).PreservesAt o' β
          (Prod.map Manifold.halfLineCoord id (Manifold.halfLineMk 0, y)) :=
        Manifold.Orientation.PreservesAt.of_comp_right
        (Manifold.Orientation.PreservesAt.prodMap (p := (Manifold.halfLineMk 0, y))
          (Manifold.preservesAt_halfLineCoord _) (Manifold.Orientation.preservesAt_id _ _) hd0
          mdifferentiableAt_id)
        (hpos (Manifold.halfLineMk 0, y)) ((hβs _).mdifferentiableAt (by simp))
        (hd0.prodMap mdifferentiableAt_id)
      rwa [Prod.map_apply, id, Manifold.halfLineCoord_mk_of_nonneg le_rfl] at h
    exact h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_univ.image (fun t : ℝ => (t, y))
        (continuous_id.prodMk continuous_const).continuousOn)
      (fun z _ => hβ z) ⟨0, mem_univ _, rfl⟩ ⟨s, mem_univ _, rfl⟩
  obtain ⟨W, D, j₁, j₂, hglue, -, -, hr₁, -⟩ :=
    BordismB.exists_isGluing_both_of_bicollar
      (BordismB.ofClosed (M := BordismB.ClosedOrientedManifold.empty 1)
        (N := BordismB.ClosedOrientedManifold.empty 1) X o') β F hδ hFs.continuous
      (fun p _ => hβ p) hβi (fun p _ => hβo p)
      (fun p hp => (hFβ p hp).trans (zero_add _))
      (fun x hx => hcover x (by rwa [sub_zero]))
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  refine ⟨L, W, D, j₁, j₂, hglue, hr₁.trans ?_⟩
  rw [← hge]
  ext y
  exact neg_nonpos (a := f y)

end Image

/-- The piece glued on, in a cut along the image, has the type of the piece of the gluing. -/
private theorem isOfType_of_range_eq {S S' : Type*} {X : Type} [TopologicalSpace X]
    [TopologicalSpace S'] (T : S' ≃ₜ X) {e : S → S'} {D : Type*} [TopologicalSpace D] {j : D → X}
    (hj : IsEmbedding j) (hr : range j = closure (range (T ∘ e))ᶜ) {m n : ℕ}
    (h : Surface.IsOfType ↥(closure (range e)ᶜ) m n 0) : Surface.IsOfType D m n 0 := by
  have hc : range j = T '' closure (range e)ᶜ := by
    rw [hr, range_comp, ← image_compl_eq T.bijective, T.image_closure]
  exact h.of_homeomorph
    (hj.toHomeomorph.trans ((Homeomorph.setCongr hc).trans (T.image _).symm)).symm

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o' : Manifold.Orientation (𝓡 2) S'}
  {S'' : Type} [TopologicalSpace S''] [T2Space S''] [CompactSpace S'']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S''] [IsManifold (𝓡 2) ∞ S'']
  {o'' : Manifold.Orientation (𝓡 2) S''}

/-- **Two gluings onto closed surfaces are diffeomorphic.**  If closed oriented surfaces `S'` and
`S''` are obtained from `S` by gluing on surfaces of the same type, an orientation-preserving
diffeomorphism between them carries the one embedding of `S` to the other, up to a diffeomorphism
of `S` which fixes the boundary. -/
theorem exists_diffeomorph_comp_eq_of_isGluingOn {e : S → S'} {e' : S → S''} {m n : ℕ}
    (he : IsGluingOn o o' e m n) (he' : IsGluingOn o o'' e' m n) :
    ∃ (h : S' ≃ₜ S'') (k : Surface.diffeoGroup o (∅ : Set S)),
      ContMDiff (𝓡 2) (𝓡 2) ∞ h ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ h.symm ∧ o'.Preserves o'' h ∧
      ∀ p, h (e p) = e' ((k : S ≃ₜ S) p) := by
  obtain ⟨b₀, -⟩ := he.2.2.2.2.1
  have : Nonempty S := ⟨b₀⟩
  -- read the closed surfaces over the half-plane
  let X := Manifold.OverHalfSpace 2 S'
  let X'' := Manifold.OverHalfSpace 2 S''
  let T := Manifold.OverHalfSpace.diffeomorph 2 S' ∞
  let T'' := Manifold.OverHalfSpace.diffeomorph 2 S'' ∞
  have : CompactSpace X := T.toHomeomorph.compactSpace
  have : CompactSpace X'' := T''.toHomeomorph.compactSpace
  have : T2Space X := T.toHomeomorph.t2Space
  have : T2Space X'' := T''.toHomeomorph.t2Space
  let oX : Manifold.Orientation (𝓡∂ 2) X := Manifold.OverHalfSpace.orientation 2 o'
  let oX'' : Manifold.Orientation (𝓡∂ 2) X'' := Manifold.OverHalfSpace.orientation 2 o''
  have hT : o'.Preserves oX T := Manifold.ModelChange.preserves_equiv _ _ o'
  have hT'' : o''.Preserves oX'' T'' := Manifold.ModelChange.preserves_equiv _ _ o''
  have hu : o.Preserves oX (T ∘ e) := fun p => (hT (e p)).comp (he.preserves p)
    (T.mdifferentiable (by simp) _) (he.contMDiff.mdifferentiable (by simp) p)
  have hu'' : o.Preserves oX'' (T'' ∘ e') := fun p => (hT'' (e' p)).comp
    (he'.preserves p) (T''.mdifferentiable (by simp) _)
    (he'.contMDiff.mdifferentiable (by simp) p)
  have hcl := T.toHomeomorph.isClosedEmbedding.comp he.isClosedEmbedding
  have hcl'' := T''.toHomeomorph.isClosedEmbedding.comp he'.isClosedEmbedding
  have hus := T.contMDiff.comp he.contMDiff
  have hus'' := T''.contMDiff.comp he'.contMDiff
  obtain ⟨L, W, D, j₁, j₂, hg, hr⟩ := exists_isGluing_range hcl hus hu
  obtain ⟨L'', W'', D'', j₁'', j₂'', hg'', hr''⟩ := exists_isGluing_range hcl'' hus'' hu''
  -- the images are diffeomorphic to `S`, the glued pieces have the same type
  obtain ⟨d, hdo, hd⟩ := exists_diffeomorph_of_range_eq hg.contMDiff_left hg.injective_left
    (preserves_left_of_isGluing hg) hus hcl.injective hu hr
  obtain ⟨d'', hdo'', hd''⟩ := exists_diffeomorph_of_range_eq hg''.contMDiff_left
    hg''.injective_left (preserves_left_of_isGluing hg'') hus'' hcl''.injective hu'' hr''
  have hD : Surface.IsOfType D.carrier m n 0 := isOfType_of_range_eq T.toHomeomorph
    hg.isClosedEmbedding_right.isEmbedding
    ((closure_compl_range_left hg).symm.trans (congrArg (fun s : Set X => closure sᶜ) hr))
    he.isOfType
  have hD'' : Surface.IsOfType D''.carrier m n 0 := isOfType_of_range_eq T''.toHomeomorph
    hg''.isClosedEmbedding_right.isEmbedding
    ((closure_compl_range_left hg'').symm.trans (congrArg (fun s : Set X'' => closure sᶜ) hr''))
    he'.isOfType
  obtain ⟨H, hH, hHr, hHb⟩ := exists_diffeomorph_of_isGluing hg hg'' (d.trans d''.symm)
    (hdo.diffeomorph_trans hdo''.diffeomorph_symm) hD hD''
  -- the diffeomorphism of `S`
  let h : S' ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'' := T.trans (H.trans T''.symm)
  have ho : o'.Preserves o'' h :=
    hT.diffeomorph_trans (hH.diffeomorph_trans hT''.diffeomorph_symm)
  have hTh : ∀ y, T'' (h y) = H (T y) := fun y => T''.apply_symm_apply _
  have hrange : range (h ∘ e) = range e' := by
    refine T''.injective.image_injective ?_
    change T'' '' range (h ∘ e) = T'' '' range e'
    rw [← range_comp, ← range_comp]
    refine (congrArg range (funext fun p => hTh (e p) : ⇑T'' ∘ ⇑h ∘ e = ⇑H ∘ (⇑T ∘ e))).trans ?_
    exact (range_comp H (T ∘ e)).trans ((congrArg (H '' ·) hr.symm).trans (hHr.trans hr''))
  obtain ⟨k, hko, hk⟩ := exists_diffeomorph_of_range_eq (h.contMDiff.comp he.contMDiff)
    (h.injective.comp he.isClosedEmbedding.injective)
    (fun p => (ho (e p)).comp (he.preserves p) (h.mdifferentiable (by simp) _)
      (he.contMDiff.mdifferentiable (by simp) p))
    he'.contMDiff he'.isClosedEmbedding.injective he'.preserves hrange
  have hkb : ∀ b ∈ (𝓡∂ 2).boundary S, k b = b := fun b hb => by
    have hw : d.symm b ∈ (𝓡∂ 2).boundary W.carrier :=
      (d.symm.image_boundary (by simp)).le (mem_image_of_mem _ hb)
    rw [W.boundary_eq] at hw
    rcases hw with ⟨p, -, -⟩ | hw
    · exact isEmptyElim p.2
    obtain ⟨y, hy⟩ := (BordismB.IsGluing.mem_outSeam_iff W _).1 hw
    refine he'.isClosedEmbedding.injective (T''.injective ?_)
    change T'' (e' (k b)) = T'' (e' b)
    rw [hk, comp_apply, hTh, show T (e b) = j₁ (d.symm b) by
      rw [← hd, d.apply_symm_apply]; rfl, hy, hHb, ← hy, Diffeomorph.coe_trans, comp_apply,
      d.apply_symm_apply, ← hd'', d''.apply_symm_apply]
    rfl
  exact ⟨h.toHomeomorph, ⟨k.toHomeomorph,
      ⟨⟨k.contMDiff, k.symm.contMDiff, hko⟩, hkb⟩, image_empty _⟩,
    h.contMDiff, h.symm.contMDiff, ho, fun p => (hk p).symm⟩

end StableMappingClass
